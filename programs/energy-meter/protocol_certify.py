"""Check protocol/ELF composition against a live image from replay.py.

This preserves the previous machine-level certificate and audit manifest.
The parser and reporting are modeled, not proved against all machine paths.
"""
import json
from pathlib import Path
import shutil
import sys
from replay import lean, HERE
from protocol_stress import stress

EXPECTED = {"Energy.Protocol." + name for name in (
    "nibble_accepts decodeWord_accepts complete_frame run_append stream_bounded "
    "stream_monotonic feed_payload run_frame stream_exact installed_eq byte_iff "
    "certified_stream certified_monotonic certified_bounded certified_exact"
).split()}

def certify(out):
    for name in ("Protocol", "ProtocolLeaf"):
        shutil.copyfile(HERE/(name+".lean"), out/(name+".lean"))
    audits = lean(out,"Protocol")
    audits.update(lean(out,"ProtocolLeaf"))
    if set(audits) != EXPECTED:
        raise ValueError(set(audits)^EXPECTED)
    result = stress(out/"firmware.elf")
    expected = {"frames":645, "total_uj":5645646354,
                "output_sha256":"e138204aba5be8406d18f8ae5b0ea9e129e9a5a9976d12f76d075c92d1a72589"}
    if result != expected:
        raise ValueError((result,expected))
    return {"audits":audits,"qemu":result}

if __name__ == "__main__":
    print(json.dumps(certify(Path(sys.argv[1]).resolve()),indent=2))
