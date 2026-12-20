"""Specialize the frozen filesystem examples to the 32-bit storage device ABI.

The frontend accepts the selected preprocessor configuration only. Checks on
the pinned input and the independent C++ fixture are part of this experiment.
"""

import ast
import re
from tree_sitter import Language, Parser
import tree_sitter_cpp

PARSER = Parser(Language(tree_sitter_cpp.language()))
DEVICES = {"SPIFFS": 1, "LittleFS": 2, "SD": 3, "SD_MMC": 4, "FFat": 5}
DEVICE = "io: fn(u32,u32,u32) -> u32"
METHODS = {
    "Serial.begin": 901,
    "Serial.print": 902,
    "Serial.println": 903,
    "Serial.write": 906,
    "Serial.setDebugOutput": 907,
    "millis": 908,
    "delay": 909,
    "WiFi.begin": 910,
    "WiFi.status": 911,
    "WiFi.localIP": 912,
    "fs.open": 942,
    "fs.mkdir": 943,
    "fs.rmdir": 944,
    "fs.remove": 945,
    "fs.rename": 946,
    "fs.exists": 947,
}
FILES = {
    "isDirectory": 930,
    "openNextFile": 931,
    "name": 932,
    "path": 933,
    "size": 934,
    "getLastWrite": 935,
    "close": 936,
    "available": 937,
    "read": 938,
    "print": 939,
    "write": 941,
}
VOLUMES = {
    "begin": 920,
    "format": 921,
    "cardType": 922,
    "cardSize": 923,
    "totalBytes": 924,
    "usedBytes": 925,
    "freeBytes": 926,
}


def txt(n):
    return n.text.decode()


def field(n, k):
    return n.child_by_field_name(k)


def io(op, *xs):
    if len(xs) > 2:
        raise ValueError(xs)
    return "io(" + ",".join([str(op), *xs, *["0"] * (2 - len(xs))]) + ")"


def tag(text):
    v = 2166136261
    for b in text.encode():
        v = ((v ^ b) * 16777619) & 0xFFFFFFFF
    return str(v)


def args(n):
    return field(n, "arguments").named_children


class Frontend:
    def __init__(self, data):
        self.globals = {
            "CARD_NONE": "0",
            "CARD_MMC": "1",
            "CARD_SD": "2",
            "CARD_SDHC": "3",
            "WL_CONNECTED": "3",
            "FILE_WRITE": "1",
            "FILE_APPEND": "2",
            "true": "1",
            "false": "0",
        }
        self.funcs = {}
        self.depth = 0
        self.vars = set()
        self.path = None
        root = PARSER.parse(data).root_node
        if root.has_error:
            raise ValueError("C++ parse")
        for n in root.named_children:
            if n.type == "declaration":
                d = field(n, "declarator")
                name = txt(field(d, "declarator")).lstrip("*")
                self.globals[name] = self.expr(field(d, "value"))
            elif n.type == "function_definition":
                dec = field(n, "declarator")
                label = txt(field(dec, "declarator"))
                ps = field(dec, "parameters").named_children
                if ps and "fs::FS &fs" != txt(ps[0]):
                    raise ValueError(label)
                self.funcs[label] = (
                    [txt(field(p, "declarator")).lstrip("*") for p in ps[1:]],
                    field(n, "body"),
                )
            else:
                raise ValueError(txt(n))
        setup = txt(self.funcs["setup"][1])
        self.depths = {int(i) for i in re.findall(r'listDir\(\w+, "/", (\d+)\)', setup)}
        paths = set(re.findall(r'(?:writeFile2|deleteFile2)\(\w+, "([^"]+)"', setup))
        if paths:
            (self.path,) = paths
            if not self.path.startswith("/"):
                raise ValueError(self.path)

    def expr(self, n):
        t = n.type
        s = txt(n)
        if s in self.globals:
            return self.globals[s]
        if t == "identifier" and s in self.vars:
            return s
        if t == "number_literal":
            return str(int(s, 0))
        if t == "string_literal":
            return tag(ast.literal_eval(s))
        if t == "parenthesized_expression":
            return "(" + self.expr(n.named_children[0]) + ")"
        if t == "field_expression" and re.fullmatch(r"tmstruct(->|\.)tm_\w+", s):
            return {
                "tm_year": "year",
                "tm_mon": "0",
                "tm_mday": "1",
                "tm_hour": "0",
                "tm_min": "0",
                "tm_sec": "0",
            }[txt(field(n, "field"))]
        if t == "binary_expression":
            op = txt(field(n, "operator"))
            if op in ("&&", "||"):
                return (
                    self.test(field(n, "left"))
                    + " "
                    + op
                    + " "
                    + self.test(field(n, "right"))
                )
            left, right = map(self.expr, n.named_children)
            if s == "millis() - start":
                return f"{left}.wrapping_sub({right})"
            if op not in ("<", ">", "==", "!=", "+", "-", "*", "/", "&"):
                raise ValueError(s)
            return f"({left} {op} {right})"
        if t == "update_expression" and s == "i++":
            return "i"
        if t == "call_expression":
            fn = txt(field(n, "function"))
            xs = args(n)
            if fn in METHODS:
                actual = list(map(self.expr, xs))
                if fn == "Serial.println" and not actual:
                    actual = [tag("")]
                return io(METHODS[fn], *actual)
            if fn == "localtime" and s == "localtime(&t)":
                return io(917, "t")
            owner, _, method = fn.partition(".")
            if owner in DEVICES:
                params = list(map(self.expr, xs))
                if len(params) == 2 and fn == "SD_MMC.begin":
                    params = params[1:]
                return io(VOLUMES[method], str(DEVICES[owner]), *params)
            if owner in ("root", "file"):
                if method in ("read", "write") and len(xs) == 2 and txt(xs[0]) == "buf":
                    return io(940 if method == "read" else 941, owner, self.expr(xs[1]))
                return io(FILES[method], owner, *map(self.expr, xs))
        raise ValueError((t, s))

    def test(self, n):
        if n.type in ("condition_clause", "parenthesized_expression"):
            return self.test(n.named_children[0])
        if n.type == "unary_expression" and txt(n).startswith("!"):
            return self.expr(n.named_children[0]) + " == 0"
        if n.type == "binary_expression" and txt(field(n, "operator")) in (
            "==",
            "!=",
            "<",
            ">",
            "&&",
            "||",
        ):
            return self.expr(n)
        return self.expr(n) + " != 0"

    def call(self, n):
        fn = txt(field(n, "function"))
        xs = args(n)
        if fn == "Serial.printf":
            terms = list(map(self.expr, xs))
            # Evaluate effectful arguments before entering the output method.
            if sum("io(" in e for e in terms) > 1:
                raise ValueError("argument order")
            lines = [f"let arg{i} = {x};" for i, x in enumerate(terms[1:])]
            lines.append(io(904, terms[0], str(len(terms) - 1)) + ";")
            lines += [io(905, f"arg{i}") + ";" for i in range(len(terms) - 1)]
            return "\n".join(lines)
        if fn == "configTime":
            a, b, c, d, e = map(self.expr, xs)
            return f"{io(913,a,b)};\n{io(914,c,d)};\n{io(915,e)};"
        if fn == "getLocalTime" and txt(xs[0]) == "&tmstruct":
            return f"let year = {io(916,self.expr(xs[1]))};"
        if fn in self.funcs:
            if txt(xs[0]) not in (*DEVICES, "fs"):
                raise ValueError(txt(n))
            terms = list(map(self.expr, xs[1:]))
            if fn == "listDir":
                depth = (
                    self.depth - 1 if txt(xs[-1]) == "levels - 1" else int(terms[-1])
                )
                if not 0 <= depth <= 3:
                    raise ValueError(depth)
                fn += str(depth)
                terms = terms[:-1]
            return fn + "(" + ",".join(terms + ["io"]) + ");"
        return self.expr(n) + ";"

    def block(self, n):
        xs = n.named_children
        return "\n".join(self.stmt(x) for x in xs)

    def stmt(self, n):
        s = txt(n)
        t = n.type
        if t == "return_statement" and s == "return;":
            return s
        if t == "declaration":
            if s in ("static uint8_t buf[512];", "struct tm tmstruct;"):
                return ""
            if s == "struct tm *tmstruct = localtime(&t);":
                return "let year = io(917,t,0);"
            d = field(n, "declarator")
            if s == "size_t i;":
                name, value = "i", "0u32"
            else:
                name = txt(field(d, "declarator"))
                if not re.fullmatch(r"\w+", name):
                    raise ValueError(s)
                value = self.expr(field(d, "value"))
            self.vars.add(name)
            return f"let mut {name} = {value};"
        if t == "expression_statement":
            x = n.named_children[0]
            if x.type == "call_expression":
                return self.call(x)
            if s == "tmstruct.tm_year = 0;":
                return ""
            if x.type == "assignment_expression":
                lhs, rhs = x.named_children
                if txt(lhs) not in self.vars:
                    raise ValueError(s)
                return f"{txt(lhs)} {txt(x.children[1])} {self.expr(rhs)};"
        if t == "if_statement":
            c = field(n, "condition")
            if txt(c) == "(levels)":
                return self.block(field(n, "consequence")) if self.depth else ""
            body = self.block(field(n, "consequence"))
            yes = "if " + self.test(c) + " {\n" + body + "\n}"
            alt = field(n, "alternative")
            if alt:
                other = alt.named_children[0]
                no = (
                    self.block(other)
                    if other.type == "compound_statement"
                    else self.stmt(other)
                )
                yes += " else {\n" + no + "\n}"
            if "i++" in txt(c):
                if txt(c) != "((i++ & 0x001F) == 0x001F)":
                    raise ValueError(s)
                yes += "\ni += 1;"
            if txt(c).startswith("(!SD_MMC.begin("):
                call = c.named_children[0].named_children[0]
                if len(args(call)) == 2:
                    yes = io(928, self.expr(args(call)[0])) + ";\n" + yes
            return yes
        if t == "for_statement" and s.startswith("for (i = 0; i < 2048; i++)"):
            return (
                "i = 0;\nwhile i < 2048 {\n"
                + self.block(field(n, "body"))
                + "\ni += 1;\n}"
            )
        if t == "while_statement":
            return (
                "while "
                + self.test(field(n, "condition"))
                + " {\n"
                + self.block(field(n, "body"))
                + "\n}"
            )
        raise ValueError((t, s))

    def body(self, label):
        ps, n = self.funcs[label]
        self.vars = set(ps)
        # The regular stream in these helpers is the sole owner. The only
        # early exit allowed here is an unsuccessful open (no owner).
        if label in (
            "readFile",
            "writeFile",
            "appendFile",
        ) and "file.close();" not in txt(n):
            if (
                txt(n).count("return;") != 1
                or "if (!file) {" not in txt(n)
                or txt(n).count("fs.open(") != 1
            ):
                raise ValueError("unhandled File lifetime")
            return self.block(n) + "\nio(948,file,0);"
        if label not in ("writeFile2", "deleteFile2"):
            return self.block(n)
        # Both helpers receive the same literal. Specialize the strchr/strrchr
        # loops to its slash positions under successful strdup.
        parts = [tag(self.path[:i]) for i, c in enumerate(self.path) if c == "/"]
        xs = n.named_children
        if label == "writeFile2":
            if "fs.mkdir(pathStr)" not in txt(xs[0]):
                raise ValueError(label)
            msg = field(
                field(xs[0], "consequence").named_children[0], "consequence"
            ).named_children[0]
            return "\n".join(
                [
                    "if io(947,path,0) == 0 {",
                    self.stmt(msg),
                    *[io(943, v) + ";" for v in parts],
                    "}",
                    *map(self.stmt, xs[1:]),
                ]
            )
        if "fs.rmdir(pathStr)" not in txt(xs[-1]):
            raise ValueError(label)
        msg = field(
            field(xs[-1], "consequence").named_children[1], "consequence"
        ).named_children[0]
        return "\n".join(
            [
                *map(self.stmt, xs[:2]),
                self.stmt(msg),
                *[io(944, v) + ";" for v in reversed(parts)],
            ]
        )

    def emit(self):
        result = []
        for label, (ps, _) in self.funcs.items():
            if label in ("setup", "loop"):
                continue
            for depth in (range(max(self.depths) + 1) if label == "listDir" else [0]):
                self.depth = depth
                name = label + str(depth) if label == "listDir" else label
                pars = [x + ": u32" for x in ps if x != "levels"] + [DEVICE]
                result += [
                    "fn " + name + "(" + ", ".join(pars) + ") {",
                    self.body(label),
                    "}",
                ]
        result += [
            "pub fn program(s: &mut [u32], event: u32, arg: u32, " + DEVICE + ") {",
            "if event == 0 {",
            self.body("setup"),
            "} else if event == 1 {",
            self.body("loop"),
            "}",
            "}",
        ]
        lines = []
        indent = 0
        for line in "\n".join(result).splitlines():
            if not line:
                continue
            if line.startswith("}"):
                indent -= 1
            lines.append("    " * indent + line)
            if line.endswith("{"):
                indent += 1
        return "\n".join(lines) + "\n"
