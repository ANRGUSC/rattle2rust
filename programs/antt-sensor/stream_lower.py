"""Lower the supported Rattle slice loop onto the fixed C3 UART harness."""
from pathlib import Path
import re

STREAM = Path(__file__).with_name("application") / "stream.rt"
# The order of struct fields is also the layout used for each three-word input.
FIELDS = {"left": "left", "right": "right", "ticks": "count"}
SHAPE = """
pub struct Reading {
    pub left: u32,
    pub right: u32,
    pub ticks: u32,
}

#[total]
pub fn integrate(start: u32, readings: &[Reading]) -> u32 {
    let mut total = start;
    for sample in readings {
        let amount = weighted(ARGS);
        total = advance(total, amount);
    }
    total
}
"""


def lower_loop(source):
    before, after = SHAPE.split("ARGS")
    fields = r"sample\.(left|right|ticks)"
    match = re.fullmatch(re.escape(before) + ", ".join([fields] * 3) + re.escape(after), source)
    if not match:
        raise ValueError("outside the supported integrate slice fold")
    args = ", ".join(FIELDS[k] for k in match.groups())
    return ("    let mut total = START;\n"
            "    for &(left, right, count) in READINGS {\n"
            f"        total = unsafe {{ r2r_advance(total, r2r_weighted({args})) }};\n")


def emit(harness):
    head, marker, tail = harness.partition('extern "C" fn firmware_main() -> ! {\n')
    original, print_start, trailer = tail.partition('        for &b in b"SUM "')
    if not marker or not print_start:
        raise ValueError("missing UART instrumentation")
    source = STREAM.read_bytes().decode()
    emitted = lower_loop(source)
    if emitted != original:
        raise ValueError("regenerated caller differs from the pinned firmware reference")
    if lower_loop(source.replace("sample.right", "sample.left")) == emitted:
        raise ValueError("field change ignored")
    return head + marker + emitted + print_start + trailer
