"""Run two distinctly labeled checks without changing the benchmark score."""

from replay import ROOT, dev, fetch, record, compare, demand
import hashlib, json

(row,) = [r for r in dev if r["path"].endswith("/Prefs2Struct.ino")]
original = fetch(row).read_text()
port = (ROOT / "partial/Prefs2Struct.rt").read_text()
reports = []
for repaired in (False, True):
    text = original
    label = "original_size_error_only"
    if repaired:
        label = "repaired_three_records"
        for old, new in [
            (
                "schedule_t *schedule = (schedule_t *)buffer;",
                "schedule_t schedule[3]{}; memcpy(schedule, buffer, schLen);",
            ),
            ("buffer[x]", "buffer2[x]"),
        ]:
            demand(text.count(old) == 1, "repair no longer matches")
            text = text.replace(old, new)
    folder = ROOT.parent / "build/espbench/Prefs2Struct" / label
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "Preferences.h").touch()
    (folder / "original.cpp").write_text(
        ("#define REPAIRED 1\n" if repaired else "")
        + '#include "device.hpp"\n#include "partial/preferences.hpp"\n'
        + text
        + "\nint main(){emit(0,0);setup();emit(0,1);loop();}\n"
    )
    _, report = record(folder, "Prefs2Struct", row["blob"])
    report.update(
        reference=label, reference_sha256=hashlib.sha256(text.encode()).hexdigest()
    )
    reports.append(compare(folder, report, port))
(ROOT / "partial/results.json").write_text(json.dumps(reports, indent=2) + "\n")
