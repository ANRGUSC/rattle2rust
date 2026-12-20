"""Typed SSA → separate compatible Rattle functions and an open device ABI."""

import struct
import ir as L

DEV = "io: fn(u32,u32,u32) -> u32"
FP = ["uitofp", "sitofp", "fptoui", "fptosi", "fmul", "fdiv", "fsub", "fadd", "fpext"]
MEM = ["memcpy", "memmove", "memset", "strlen"]


def abi_layout(types, nfixed):
    # Little-endian ILP32. Alignment matters for variadic double arguments.
    slots = []
    for i, t in enumerate(types):
        bits = L.bits(t)
        if i >= nfixed and bits == 64 and len(slots) % 2:
            slots.append(0)
        slots.extend([32, 32] if bits == 64 else [bits])
    if len(slots) > 16:
        raise ValueError("large call")
    return slots


def packed(values, nfixed):
    result = []
    for i, (a, bits) in enumerate(values):
        if i >= nfixed and bits == 64 and len(result) % 2:
            result.append("0")
        result.append(f"({a}) as u32")
        if bits == 64:
            result.append(f"(({a}) >> 32) as u32")
    if len(result) > 16:
        raise ValueError("large call")
    return result


def extend(x, n):
    if n == 64:
        return x
    return f"((({x}) << {64-n}) as i64 >> {64-n}) as u64"


def mask(x, n):
    return f"({x}) & {(1<<n)-1}u64" if 0 < n < 64 else x


class Lower:
    def __init__(self, m, syms, aliases):
        self.m = m
        self.dl = L.layout(m)
        self.ids = {s: i for i, s in enumerate(syms)}
        self.names = syms
        self.funcs = {
            L.name(f): f for f in L.functions(m) if not L.name(f).startswith("llvm.")
        }
        self.defined = {k: f for k, f in self.funcs.items() if not L.is_decl(f)}
        self.ports = {}
        self.globals = {}
        self.observed = {}
        self.stats = dict(
            functions=len(self.defined),
            blocks=0,
            operations=0,
            indirect=0,
            unwind=0,
            branches=0,
        )
        self.ctors = []
        for g in L.globals_of(m):
            sym = L.name(g)
            if sym == "llvm.global_ctors":
                self.ctors = [L.name(L.op(r, 1)) for r in L.args(L.get_init(g))]
            if sym in self.ids and not L.is_const(g):
                self.observed[sym] = L.size(self.dl, L.gty(g))
            if sym in self.ids and L.is_decl(g):
                self.globals[sym] = L.size(self.dl, L.gty(g))
        for sym, f in self.funcs.items():
            if L.is_decl(f):
                n = len(list(L.params(f)))
                self.ports[sym] = dict(
                    name=aliases.get(sym, sym),
                    id=self.ids[sym],
                    fixed=n,
                    output=L.result_size(self.dl, f),
                    slots=abi_layout(map(L.ty, L.params(f)), n),
                )
        for f in self.defined.values():
            for b in L.blocks(f):
                for v in L.instructions(b):
                    if L.opcode(v) in ("call", "invoke"):
                        k = L.name(L.callee(v))
                        if k in aliases:
                            self.ports[k]["slots"] = abi_layout(
                                [L.ty(L.op(v, i)) for i in range(L.argc(v))],
                                self.ports[k]["fixed"],
                            )

    def gep(self, v):
        args = L.args(v)
        t = L.gep_ty(v)
        parts = [self.val(args[0])]
        for j, x in enumerate(args[1:]):
            if j and L.tk(t) == 10:
                if L.kind(x) != 18:
                    raise ValueError("variable field")
                field = L.constant(x)
                parts.append(str(L.offset(self.dl, t, field)))
                t = L.element(t, field)
            else:
                if j:
                    t = L.elem(t)
                factor = L.size(self.dl, t)
                if L.kind(x) == 18:
                    parts.append(str((L.constant(x) * factor) & 0xFFFFFFFF))
                else:
                    parts.append(
                        f"({extend(self.val(x),L.bits(L.ty(x)))}).wrapping_mul({factor})"
                    )
        out = parts[0]
        for a in parts[1:]:
            if a != "0":
                out = f"({out}).wrapping_add({a})"
        return mask(out, 32)

    def val(self, v):
        if v in self.vars:
            return self.vars[v]
        k = L.kind(v)
        if k == 18:
            return str(L.constant(v)) + "u64"
        if k == 19:
            fp = L.get_fp(v, L.byref(L.I()))
            return (
                str(
                    int.from_bytes(
                        struct.pack("<f" if L.bits(L.ty(v)) == 32 else "<d", fp),
                        "little",
                    )
                )
                + "u64"
            )
        if k == 20:
            return "0u64"
        if k in (5, 8):
            return f"(io(1,{self.ids[L.name(v)]},0) as u64)"
        if k == 10:
            c = L.const_op(v)
            if c == 29:
                return self.gep(v)
            if c in (39, 40, 41):
                return self.val(L.op(v, 0))
        raise ValueError(("value", k, L.show(v)[:150]))

    def call(self, v):
        k = L.name(L.callee(v))
        if k.startswith(("llvm.lifetime", "llvm.experimental.noalias", "llvm.assume")):
            return [], None
        argv = [L.op(v, j) for j in range(L.argc(v))]
        xs = [self.val(a) for a in argv]
        if k in self.defined:
            return [], f"fun{self.ids[k]}(io" + "".join("," + x for x in xs) + ")"
        if k.startswith("llvm."):
            tag = k.split(".")[1]
            if tag in ("umin", "umax"):
                a, b = xs
                return (
                    [],
                    f"if {a} {'<' if tag=='umin' else '>'} {b} {{ {a} }} else {{ {b} }}",
                )
            if tag == "fshl":
                a, b, c = xs
                n = L.bits(L.ty(v))
                return [], f"(({a}) << ({c}%{n})) | (({b}) >> ({n}-({c}%{n})))"
            if tag == "stacksave":
                return [], "io(3,0,0) as u64"
            if tag == "stackrestore":
                return [f"io(4,({xs[0]}) as u32,0);"], None
            if tag not in MEM:
                raise ValueError(("intrinsic", k))
            k = tag
        if k in MEM:
            xs = xs[:1] if k == "strlen" else xs[:3]
            pre = [f"io(6,{j},({a}) as u32);" for j, a in enumerate(xs)]
            return pre, f"io(20,{MEM.index(k)},0) as u64"
        if k:
            n = self.ports[k]["fixed"]
            dest = str(self.ids[k])
            action = 7
        else:
            self.stats["indirect"] += 1
            n = len(xs)
            dest = f"({self.val(L.callee(v))}) as u32"
            action = 21
        words = packed([(x, L.bits(L.ty(a))) for a, x in zip(argv, xs, strict=True)], n)
        pre = [f"io(6,{j},{a});" for j, a in enumerate(words)]
        code = f"io({action},{dest},{len(words)}) as u64"
        if L.bits(L.ty(v)) == 64:
            code = f"({code}) | ((io(5,0,0) as u64) << 32)"
        if not k:
            candidates = [
                sym for sym, f in self.defined.items() if len(list(L.params(f))) == n
            ]
            # Only exact code addresses name internal methods. The fallback
            # resolves a declared device or the known empty virtual handler.
            for sym in candidates:
                fn = f"fun{self.ids[sym]}(io" + "".join("," + x for x in xs) + ")"
                code = (
                    f"if {dest} == io(1,{self.ids[sym]},0) {{ {fn} }} else {{ {code} }}"
                )
        return pre, code

    def expr(self, v, inst):
        if inst in ("call", "invoke"):
            return self.call(v)
        if inst == "gep":
            return [], self.gep(v)
        if inst in ("landingpad", "unreachable", "resume"):
            return ["io(99,1,0);"], "0u64"
        if inst == "fence":
            return [], None
        args = L.args(v)
        vals = [self.val(a) for a in args]
        x = vals[0]
        y = vals[1] if len(vals) > 1 else None
        w = L.bits(L.ty(args[0]))
        n = L.bits(L.ty(v))
        arith = {"add": "wrapping_add", "sub": "wrapping_sub", "mul": "wrapping_mul"}
        basic = {
            "lshr": ">>",
            "shl": "<<",
            "udiv": "/",
            "urem": "%",
            "and": "&",
            "or": "|",
            "xor": "^",
        }
        if inst == "alloca":
            a = L.size(self.dl, L.alloc_ty(v))
            r = f"io(2,(({x}) as u32)*{a},{L.get_align(v) or 1}) as u64"
        elif inst == "load":
            num = (n + 7) // 8
            r = f"io(8,({x}) as u32,{min(num,4)}) as u64"
            if num == 8:
                r = f"({r}) | ((io(8,({x}) as u32+4,4) as u64) << 32)"
        elif inst == "store":
            num = (w + 7) // 8
            lines = [f"io({10+min(num,4)},({y}) as u32,({x}) as u32);"]
            if num == 8:
                lines.append(f"io(14,({y}) as u32+4,(({x}) >> 32) as u32);")
            return lines, None
        elif inst in ("trunc", "ptrtoint", "inttoptr", "zext", "bitcast", "freeze"):
            r = x
        elif inst == "sext":
            r = extend(x, w)
        elif inst in arith:
            r = f"({x}).{arith[inst]}({y})"
        elif inst in basic:
            r = f"({x}) {basic[inst]} ({y})"
        elif inst in ("ashr", "sdiv", "srem"):
            sym = {"ashr": ">>", "sdiv": "/", "srem": "%"}[inst]
            right = f"({extend(y,w)}) as i64" if inst != "ashr" else y
            r = f"((({extend(x,w)}) as i64) {sym} ({right})) as u64"
        elif inst == "icmp":
            p = L.pred(v) - 32
            sym = ["==", "!=", ">", ">=", "<", "<=", ">", ">=", "<", "<="][p]
            if p >= 6:
                x, y = [f"({extend(a,w)}) as i64" for a in (x, y)]
            r = f"if ({x}) {sym} ({y}) {{ 1u64 }} else {{ 0u64 }}"
        elif inst == "select":
            r = f"if {x} != 0 {{ {y} }} else {{ {vals[2]} }}"
        elif inst == "extractvalue":
            r = f"({x}) >> {32*L.get_index(v)[0]}"
        elif inst == "extractelement":
            r = f"({x}) >> ({y}*{n})"
        elif inst in FP:
            pre = [
                f"io(6,{j},{z});"
                for j, z in enumerate(
                    packed(list(zip(vals, [L.bits(L.ty(a)) for a in args])), len(args))
                )
            ]
            r = f"io(22,{FP.index(inst)},{w*256+n}) as u64"
            if n == 64:
                r = f"({r}) | ((io(5,0,0) as u64) << 32)"
            return pre, r
        else:
            raise ValueError(("instruction", inst, L.show(v)[:100]))
        return [], r

    def edge(self, b, nxt):
        # Bind all phi inputs before overwriting any old value.
        temps = []
        writes = []
        for v in L.instructions(nxt):
            if L.opcode(v) != "phi":
                break
            choices = [
                self.val(L.phi_value(v, j))
                for j in range(L.phi_count(v))
                if L.phi_block(v, j) == b
            ]
            if len(set(choices)) != 1:
                raise ValueError("ambiguous phi")
            x = self.vars[v]
            temps.append(f"let t{x} = {choices[0]};")
            writes.append(f"{x} = t{x};")
        return temps + writes + [f"bb = {self.labels[nxt]};"]

    def block(self, b):
        code = []
        for v in L.instructions(b):
            inst = L.opcode(v)
            self.stats["operations"] += 1
            if inst == "phi":
                continue
            if inst == "ret":
                if L.count(v):
                    code.append(f"let result = {self.val(L.op(v,0))};")
                code += [
                    "io(4,frame,0);",
                    "return " + ("result" if L.count(v) else "0u64") + ";",
                ]
            elif inst == "br":
                if L.targets(v) == 1:
                    code += self.edge(b, L.target(v, 0))
                else:
                    self.stats["branches"] += 1
                    code += (
                        [f"if {self.val(L.op(v,0))} != 0 {{"]
                        + self.edge(b, L.target(v, 0))
                        + ["} else {"]
                        + self.edge(b, L.target(v, 1))
                        + ["}"]
                    )
            elif inst == "switch":
                self.stats["branches"] += 1
                x = self.val(L.op(v, 0))
                for j in range(1, L.targets(v)):
                    code += [
                        ("if " if j == 1 else "} else if ")
                        + x
                        + " == "
                        + self.val(L.op(v, 2 * j))
                        + " {"
                    ] + self.edge(b, L.target(v, j))
                if L.targets(v) > 1:
                    code += ["} else {"]
                code += self.edge(b, L.target(v, 0))
                if L.targets(v) > 1:
                    code += ["}"]
            else:
                pre, r = self.expr(v, inst)
                code.extend(pre)
                if r is not None:
                    if v in self.vars:
                        code.append(f"{self.vars[v]} = {mask(r,L.bits(L.ty(v)))};")
                    else:
                        code.append(r + ";")
                if inst == "invoke":
                    self.stats["unwind"] += 1
                    code += self.edge(b, L.target(v, 0))
                if inst in ("resume", "unreachable"):
                    code.append("return 0u64;")
        return code

    def function(self, k, f):
        bs = list(L.blocks(f))
        self.labels = {b: i for i, b in enumerate(bs)}
        self.stats["blocks"] += len(bs)
        self.vars = {v: f"a{i}" for i, v in enumerate(L.params(f))}
        header = (
            f"fn fun{self.ids[k]}({DEV}"
            + "".join(", " + x + ": u64" for x in self.vars.values())
            + ") -> u64 {"
        )
        lines = ["// " + k, header, "let frame = io(3,0,0);", "let mut bb = 0u32;"]
        for b in bs:
            for v in L.instructions(b):
                if L.tk(L.ty(v)):
                    x = "v" + str(len(self.vars))
                    self.vars[v] = x
                    lines.append(f"let mut {x} = 0u64;")
        lines += ["loop {"]
        for j, b in enumerate(bs):
            lines += [
                ("if " if j == 0 else "} else if ") + f"bb == {j} {{"
            ] + self.block(b)
        lines += ["} else {", "io(99,2,bb);", "return 0u64;", "}", "}", "}"]
        return render(lines)

    def emit(self):
        fn = lambda k: f"fun{self.ids[k]}(io);"
        rx = []
        if "_Z17onReceiveFunctionv" in self.defined:
            rx = ["} else if event == 3 {", fn("_Z17onReceiveFunctionv")]
        entry = render(
            [
                f"pub fn program(s: &mut [u32], event: u32, arg: u32, {DEV}) {{",
                "if event == 0 {",
                *[fn(k) for k in self.ctors],
                "} else if event == 1 {",
                fn("_Z5setupv"),
                "} else if event == 2 {",
                fn("_Z4loopv"),
                *rx,
                "} else {",
                "io(99,3,event);",
                "}",
                "}",
            ]
        )
        funcs = [self.function(k, f) for k, f in self.defined.items()]
        return [entry, *funcs], dict(
            symbols=self.names,
            services=self.ports,
            objects=self.globals,
            observed=self.observed,
            stats=self.stats,
        )


def render(lines):
    out = []
    level = 0
    for line in lines:
        out.append("    " * (level - int(line.startswith("}"))) + line)
        level += line.count("{") - line.count("}")
    if level:
        raise ValueError("braces")
    return "\n".join(out) + "\n"
