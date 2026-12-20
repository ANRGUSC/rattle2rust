"""Direct application ports. Extract literal tables from pinned source data."""

import re, struct
from pathlib import Path

header = (
    "pub fn program(s: &mut [u32], event: u32, arg: u32, io: fn(u32,u32,u32) -> u32) {"
)
seen = {}


def token(s):
    v = 2166136261
    for b in s.encode():
        v = ((v ^ b) * 16777619) & 0xFFFFFFFF
    if seen.setdefault(v, s) != s:
        raise ValueError("token collision")
    return v


def say(s):
    return f"io(960,{token(s)},0);"


def reset(raw):
    out = []
    for fn in ["print_reset_reason", "verbose_print_reset_reason"]:
        body = raw.split("void " + fn + "(", 1)[1].split("\n}", 1)[0]
        items = re.findall(r'case (\d+):\s+Serial\.println\("([^"]+)"\)', body)
        if len(items) != 15:
            raise ValueError(fn)
        out.append(f"fn {fn}(r: u32, io: fn(u32,u32,u32) -> u32) {{")
        for code, text in items:
            out.append(f"if r == {code} {{ {say(text)} return; }}")
        out.extend([say("NO_MEAN"), "}"])
    out.extend([header, "if event == 0 {", "io(1,115200,0);", "io(2,2000,0);"])
    for cpu in [0, 1]:
        out.extend(
            [
                say(f"CPU{cpu} reset reason:"),
                f"print_reset_reason(io(1000,{cpu},0),io);",
                f"verbose_print_reset_reason(io(1000,{cpu},0),io);",
            ]
        )
    return out + [
        "io(1001,1,0);",
        say("Going to sleep"),
        "io(1002,5000000,0);",
        "}",
        "}",
    ]


def fade(raw):
    values = re.findall(
        r"\d+\.\d+", raw.split("ledcGammaLUT[101] = {")[1].split("};")[0]
    )
    if len(values) != 101:
        raise ValueError("lookup table")
    out = [header, "if event == 0 {", "s[1] = 1;", "io(1,115200,0);"]
    for pin in (4, 5, 6):
        out.append(f"io(1003,{pin},1280012);")
    out.append("io(1004,101,0);")
    for j, v in enumerate(values):
        word = struct.unpack("<I", struct.pack("<f", float(v)))[0]
        out.append(f"io(1005,{j},{word});")

    def fades(n, a, b):
        for pin in (4, 5, 6):
            out.extend([f"io({n},{pin},2000);", f"io(1007,{a},{b});"])

    fades(1006, 0, 4095)
    out.extend([say("LED Gamma Fade on started."), "io(2,2000,0);"])
    fades(1008, 4095, 0)
    out.extend(
        [
            say("LED Gamma Fade off started."),
            "} else if event == 2 {",
            "s[0] = (s[0]+1) % 256;",
            "} else if event == 1 && s[0] == 3 {",
            say("LED gamma fade ended"),
            "s[0] = 0;",
            "if s[1] != 0 {",
        ]
    )
    fades(1008, 0, 4095)
    out.extend([say("LED Gamma Fade in started."), "s[1] = 0;", "} else {"])
    fades(1008, 4095, 0)
    return out + [say("LED Gamma Fade out started."), "s[1] = 1;", "}", "}", "}"]


def speech(raw):
    phrases = re.findall(r'\{(\d), "([^"]+)", "([^"]+)"\}', raw)
    if len(phrases) != 7:
        raise ValueError("phrase table")
    out = [
        header,
        "if event == 0 {",
        "io(1,115200,0);",
        "io(841,40,3);",
        "io(1010,40,0);",
        "io(841,41,3);",
        "io(1010,41,0);",
        "io(1011,17,47);",
        "io(1012,4294967295,16);",
        "io(1013,1000,0);",
        "io(1014,0,16000);",
        "io(1016,16,2);",
        "io(1015,0,0);",
        "io(1018,7,131072);",
    ]
    for i, (cmd, text, sounds) in enumerate(phrases):
        out.extend([f"io(1019,{i},{cmd});", f"io(1020,{token(text)},{token(sounds)});"])
    channel = token("WakeWord Channel %d Verified!\n")
    command = token("Command %d Detected! %s\n")
    out.extend(
        [
            "} else if event == 2 {",
            "if arg == 0 {",
            say("WakeWord Detected!"),
            "} else if arg <= 4 {",
            f"io(962,{channel},arg-1);",
            "io(1017,1,0);",
            "} else if arg == 5 {",
            say("Timeout Detected!"),
            "io(1017,0,0);",
            "} else if arg < 41 {",
            "let cmd = (arg-6)/7;",
            "let phrase = (arg-6)%7;",
            f"io(963,{command},cmd);",
        ]
    )
    for i, (_, text, _) in enumerate(phrases):
        out.append(f"if phrase == {i} {{ io(964,{token(text)},0); }}")
    for cmd, (pin, level) in enumerate([(40, 1), (40, 0), (41, 1), (41, 0)]):
        out.append(f"if cmd == {cmd} {{ io(1010,{pin},{level}); }}")
    return out + [
        "if cmd >= 4 {",
        say("Unknown Command!"),
        "}",
        "io(1017,1,0);",
        "} else {",
        say("Unknown Event!"),
        "}",
        "}",
        "}",
    ]


def port(i, raw):
    lines = {9: lambda s: [header, "}"], 16: reset, 18: fade, 28: speech}[i](raw)
    indent = 0
    result = []
    for line in lines:
        result.append("    " * (indent - int(line.startswith("}"))) + line)
        indent += line.count("{") - line.count("}")
    if indent:
        raise ValueError("braces")
    return ("\n".join(result) + "\n").encode()
