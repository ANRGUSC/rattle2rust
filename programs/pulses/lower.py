"""Recognize the preprocessed RMT subset and emit structured Rattle calls."""

import ast
import re


def tag(s):
    v = 2166136261
    for byte in s.encode():
        v = ((v ^ byte) * 16777619) & 0xFFFFFFFF
    return v


def translate(text):
    tokens = set()

    def token(s):
        tokens.add(s)
        if len({tag(k) for k in tokens}) != len(tokens):
            raise ValueError("literal collision")
        return tag(s)

    arrays = {}

    def array(m):
        vals = ast.literal_eval(m[2].translate(str.maketrans("{}", "[]")))
        if m[1] in arrays or not vals:
            raise ValueError(m[0])
        arrays[m[1]] = []
        for a, b, c, d in vals:
            if not (0 <= a < 32768 and 0 <= c < 32768 and b in (0, 1) and d in (0, 1)):
                raise ValueError(m[0])
            arrays[m[1]].append((a + b * 32768, c + d * 32768))
        return ""

    text = re.sub(r"rmt_data_t (\w+)\[\] = (\{[\d,\s{}]*\});", array, text)
    out = []
    serial = 0
    freqs = None

    def emit(line):
        out.append(line)

    for raw in text.splitlines():
        s = raw.strip()
        if not s:
            continue
        if m := re.fullmatch(r"void (\w+)\(\) \{(}?)", s):
            emit(f"fn call_{m[1]}(s: &mut [u32],io: fn(u32,u32,u32) -> u32) {{" + m[2])
        elif s in ("}", "} else {"):
            emit(s)
        elif m := re.fullmatch(
            r"(Serial.begin|delay|Serial.updateBaudRate)\((\d+)\);", s
        ):
            op = {"Serial.begin": 1, "delay": 2, "Serial.updateBaudRate": 965}[m[1]]
            emit(f"io({op},{m[2]},0);")
        elif m := re.fullmatch(r'Serial.println\((".*")\);', s):
            emit(f"io(960,{token(ast.literal_eval(m[1]))},0);")
        elif s == "Serial.flush();":
            emit("io(961,0,0);")
        elif m := re.fullmatch(r'Serial\.printf\(("[^"]*"), (.*)\);', s):
            label = token(ast.literal_eval(m[1]))
            args = m[2]
            if args.endswith(', 1 == 0 ? "LOW" : "HIGH"'):
                emit(f'io(963,{label},{int(args.split(",")[0])});')
                emit(f'io(964,{token("HIGH")},0);')
            else:
                vals = {
                    "getCpuFrequencyMhz()": "io(980,0,0)",
                    "getXtalFrequencyMhz()": "io(981,0,0)",
                    "getApbFrequency()": "io(982,0,0)",
                }
                v = vals[args] if args in vals else str(int(args))
                emit(f"io(962,{label},{v});")
        elif m := re.fullmatch(r"rmtSetEOT\((\d+), (\d+)\);", s):
            emit(f"io(971,{m[1]},{m[2]});")
        elif m := re.fullmatch(r"for \(uint8_t i = 0; i < (\d+); i\+\+\) \{", s):
            serial += 1
            emit(
                f"let mut t{serial} = 0;\nwhile t{serial} < {m[1]} {{\nt{serial} = t{serial} + 1;"
            )
        elif m := re.fullmatch(r"while \(!rmtTransmitCompleted\((\d+)\)\);", s):
            emit(f"while io(977,{m[1]},0) == 0 {{}}")
        elif s.startswith(("if (!rmt", "rmtInit(", "rmtWrite(")):
            branch = s.startswith("if (!")
            if branch and not s.endswith(") {"):
                raise ValueError(s)
            call = s[5:-3] if branch else s.removesuffix(";")
            if m := re.fullmatch(
                r"rmtInit\((\d+), RMT_TX_MODE, RMT_MEM_NUM_BLOCKS_1, (\d+)\)", call
            ):
                op = f"io(970,{m[1]},{m[2]})"
            elif m := re.fullmatch(
                r"rmtWrite(Looping|Async|)\((\d+), (\w+), RMT_SYMBOLS_OF\(\3\)(?: - (\d+))?(, RMT_WAIT_FOR_EVER)?\)",
                call,
            ):
                if bool(m[1]) == bool(m[5]):
                    raise ValueError(s)
                pin, symbols = int(m[2]), arrays[m[3]]
                n = len(symbols) - int(m[4] or 0)
                if n <= 0:
                    raise ValueError(s)
                emit(f"io(972,{pin},{n});")
                for a, b in symbols[:n]:
                    emit(f"io(973,{a},{b});")
                code = {"": 974, "Looping": 975, "Async": 976}[m[1]]
                op = f"io({code},{pin},{4294967295 if m[5] else 0})"
            else:
                raise ValueError(call)
            emit("if " + op + " == 0 {" if branch else op + ";")
        elif m := re.fullmatch(r"(RMT_\w+)\(\);", s):
            emit(f"call_{m[1]}(s,io);")
        elif m := re.fullmatch(r"const uint8_t cpufreqs\[\] = \{([0-9, ]+)\};", s):
            freqs = list(map(int, m[1].split(",")))
        elif s == "static uint8_t i = 0;":
            if not freqs:
                raise ValueError(s)
        elif s == "setCpuFrequencyMhz(cpufreqs[i]);":
            for i, f in enumerate(freqs):
                emit(f"if s[0] == {i} {{ io(983,{f},0); }}")
        elif s == "i = (i + 1) % sizeof(cpufreqs);":
            emit(f"s[0] = (s[0]+1) % {len(freqs)};")
        elif m := re.fullmatch(r"rgbLedWrite\((\d+), (\d+), (\d+), (\d+)\);", s):
            p, r, g, b = map(int, m.groups())
            emit(f"io(984,{p},{(r<<16)+(g<<8)+b});")
        else:
            raise ValueError(s)
    emit(
        "pub fn program(s: &mut [u32], event: u32, arg: u32, io: fn(u32,u32,u32) -> u32) {"
    )
    emit("if event == 0 { call_setup(s,io); } else if event == 1 { call_loop(s,io); }")
    emit("}")
    indent = 0
    result = []
    for line in "\n".join(out).splitlines():
        result.append("    " * (indent - int(line.startswith("}"))) + line)
        indent += line.count("{") - line.count("}")
    if indent:
        raise ValueError("unbalanced")
    return "\n".join(result) + "\n"
