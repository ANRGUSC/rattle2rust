"""A strict lowering for the energy meter's Rattle interface."""
from pathlib import Path

HERE = Path(__file__).resolve().parent

# Use a complete byte comparison for this supported program. The kernel checks
# the source against its separate specification and the actual machine bytes.
EXPECTED = """#[total]
pub fn energy_step(total: u64, left: u32, right: u32, millis: u32) -> u64
    ensures { total ≤ result }
{
    if left > 25000 || right > 25000 || millis == 0 || millis > 1000 {
        total
    } else {
        let amount = left.wrapping_add(right).wrapping_mul(millis);
        total.saturating_add(amount as u64)
    }
}
""".encode("utf-8")

def lower(source: bytes) -> str:
    if source != EXPECTED:
        raise ValueError("unsupported energy meter program")
    return "#![no_std]\n" + source.decode().replace("    ensures { total ≤ result }\n", "").replace(
        "#[total]\npub fn", '#[unsafe(no_mangle)]\npub extern "C" fn', 1
    )

if __name__ == "__main__":
    print(lower((HERE / "meter.rt").read_bytes()), end="")
