"""Minimal typed interface to the system LLVM 19 C API. No assembly input."""

from ctypes import (
    CDLL,
    byref,
    c_char_p as S,
    c_void_p as P,
    c_uint as U,
    c_int as I,
    c_uint64 as N,
    c_double as D,
    POINTER,
)
import re

lib = CDLL("libLLVM-19.so")


def bind(name, ret, *types):
    f = getattr(lib, "LLVM" + name)
    f.restype = ret
    f.argtypes = types
    return f


def walk(first, nxt):
    start, step = bind("GetFirst" + first, P, P), bind("GetNext" + nxt, P, P)

    def gen(node):
        x = start(node)
        while x:
            yield x
            x = step(x)

    return gen


functions = walk("Function", "Function")
globals_of = walk("Global", "Global")
blocks = walk("BasicBlock", "BasicBlock")
instructions = walk("Instruction", "Instruction")
params = walk("Param", "Param")
name_of = bind("GetValueName", S, P)


def name(v):
    return name_of(v).decode()


ty = bind("TypeOf", P, P)
gty = bind("GlobalGetValueType", P, P)
tk = bind("GetTypeKind", U, P)
width = bind("GetIntTypeWidth", U, P)
elem = bind("GetElementType", P, P)
element = bind("StructGetTypeAtIndex", P, P, U)
size = bind("ABISizeOfType", N, P, P)
offset = bind("OffsetOfElement", N, P, P, U)
alloc_ty = bind("GetAllocatedType", P, P)
gep_ty = bind("GetGEPSourceElementType", P, P)
get_align = bind("GetAlignment", U, P)
constant = bind("ConstIntGetZExtValue", N, P)
get_fp = bind("ConstRealGetDouble", D, P, POINTER(I))
kind = bind("GetValueKind", U, P)
op = bind("GetOperand", P, P, U)
count = bind("GetNumOperands", I, P)


def args(v):
    return [op(v, j) for j in range(count(v))]


callee = bind("GetCalledValue", P, P)
argc = bind("GetNumArgOperands", U, P)
pred = bind("GetICmpPredicate", U, P)
targets = bind("GetNumSuccessors", U, P)
target = bind("GetSuccessor", P, P, U)
phi_count = bind("CountIncoming", U, P)
phi_value = bind("GetIncomingValue", P, P, U)
phi_block = bind("GetIncomingBlock", P, P, U)
text = bind("PrintValueToString", P, P)
type_text = bind("PrintTypeToString", P, P)
free = bind("DisposeMessage", None, P)
get_init = bind("GetInitializer", P, P)
is_const = bind("IsGlobalConstant", I, P)
const_op = bind("GetConstOpcode", U, P)
get_index = bind("GetIndices", POINTER(U), P)
is_decl = bind("IsDeclaration", I, P)
layout = bind("GetModuleDataLayout", P, P)


def show(v, printer=text):
    p = printer(v)
    try:
        return S(p).value.decode()
    finally:
        free(p)


def opcode(v):
    return {
        1: "ret",
        2: "br",
        3: "switch",
        5: "invoke",
        7: "unreachable",
        8: "add",
        9: "fadd",
        10: "sub",
        11: "fsub",
        12: "mul",
        13: "fmul",
        14: "udiv",
        15: "sdiv",
        16: "fdiv",
        17: "urem",
        18: "srem",
        20: "shl",
        21: "lshr",
        22: "ashr",
        23: "and",
        24: "or",
        25: "xor",
        26: "alloca",
        27: "load",
        28: "store",
        29: "gep",
        30: "trunc",
        31: "zext",
        32: "sext",
        33: "fptoui",
        34: "fptosi",
        35: "uitofp",
        36: "sitofp",
        38: "fpext",
        39: "ptrtoint",
        40: "inttoptr",
        41: "bitcast",
        42: "icmp",
        44: "phi",
        45: "call",
        46: "select",
        50: "extractelement",
        51: "insertelement",
        52: "shufflevector",
        53: "extractvalue",
        55: "fence",
        58: "resume",
        59: "landingpad",
        68: "freeze",
    }.get(inst_op(v), "unknown")


inst_op = bind("GetInstructionOpcode", U, P)


def bits(t):
    k = tk(t)
    if k == 8:
        return width(t)
    if k in (2, 12):
        return 32
    if k == 3:
        return 64
    if k == 0:
        return 0
    if k == 13 and show(t, type_text) == "<2 x i8>":
        return 16
    if k in (10, 11) and show(t, type_text) in ("[2 x i32]", "{ ptr, i32 }"):
        return 64
    raise ValueError("unsupported type " + show(t, type_text))


def check(status, err):
    if status:
        raise ValueError(err.value.decode()[:1000])


for part in ["TargetInfo", "Target", "TargetMC", "AsmPrinter", "AsmParser"]:
    bind("InitializeRISCV" + part, None)()
triple = b"riscv32-unknown-unknown-elf"


def machine():
    err = S()
    dest = P()
    check(bind("GetTargetFromTriple", I, S, P, P)(triple, byref(dest), byref(err)), err)
    return bind("CreateTargetMachine", P, P, S, S, S, I, I, I)(
        dest, triple, b"generic-rv32", b"+m,-c", 2, 1, 0
    )


tm = machine()


def parse(src):
    # LLVM 19 moved the optional inrange annotation. Drop this optimizer
    # promise on GEP indices only, leaving literal bytes untouched.
    chunks = re.split(rb'("[^"]*")', src)
    chunks[::2] = [s.replace(b"inrange i32 ", b"i32 ") for s in chunks[::2]]
    src = b"".join(chunks)
    ctx = bind("ContextCreate", P)()
    mem = bind("CreateMemoryBufferWithMemoryRangeCopy", P, S, N, S)(
        src, len(src), b"source"
    )
    mod = P()
    err = S()
    check(
        bind("ParseIRInContext", I, P, P, P, P)(ctx, mem, byref(mod), byref(err)), err
    )
    return ctx, mod.value


def scalarize(mod):
    opts = bind("CreatePassBuilderOptions", P)()
    e = bind("RunPasses", P, P, S, P, P)(
        mod, b"function(scalarizer,instcombine)", tm, opts
    )
    if e:
        raise ValueError("LLVM scalarization failed")
    bind("DisposePassBuilderOptions", None, P)(opts)


def compile_native(mod, path):
    err = S()
    check(bind("VerifyModule", I, P, I, P)(mod, 2, byref(err)), err)
    check(
        bind("TargetMachineEmitToFile", I, P, P, S, I, P)(
            tm, mod, str(path).encode(), 1, byref(err)
        ),
        err,
    )


def close(ctx, mod):
    bind("DisposeModule", None, P)(mod)
    bind("ContextDispose", None, P)(ctx)


def prepare(raw):
    """Give each variadic call a prototype-identical alias to observe extra words."""
    text = raw.decode()
    decl = {
        m[2]: (m[1], m[3])
        for m in re.finditer(
            r"^declare (.*?)@([\w.$]+)(\([^\n]*?\.\.\.\).*)$", text, re.M
        )
    }
    aliases = {}
    out = []
    for line in text.splitlines():
        match = re.search(r"\b(?:call|invoke) .*?@([\w.$]+)\(", line)
        if match and match[1] in decl:
            original = match[1]
            repl = "r2r_var_" + str(len(aliases))
            aliases[repl] = original
            line = line.replace("@" + original + "(", "@" + repl + "(", 1)
        out.append(line)
    for repl, original in aliases.items():
        a, b = decl[original]
        out.append("declare " + a + "@" + repl + b)
    text = "\n".join(out) + "\n"
    ctx, m = parse(text.encode())
    try:
        syms = [
            name(x)
            for x in [*globals_of(m), *functions(m)]
            if not name(x).startswith("llvm.")
        ]
        if not all(re.fullmatch(r"[\w.$]+", s) for s in syms):
            raise ValueError("unprintable symbol")
        text += (
            f"@r2r_symbols = constant [{len(syms)} x ptr] ["
            + ",".join("ptr @" + s for s in syms)
            + "]\n"
        )
    finally:
        close(ctx, m)
    return text.encode(), syms, aliases


def result_size(dl, f):
    """Size of the implicit out-parameter for an LLVM indirect object return."""
    kind = bind("GetEnumAttributeKindForName", U, S, N)(b"sret", 4)
    attr = bind("GetEnumAttributeAtIndex", P, P, U, U)(f, 1, kind)
    return size(dl, bind("GetTypeAttributeValue", P, P)(attr)) if attr else 0
