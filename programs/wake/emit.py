from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from button import lift, term

print("import Exec\nnamespace Wake\nopen Embedded")
for f in sorted(HERE.glob("*.rt")):
    print(
        "def "
        + f.stem
        + " : Cmd :=\n  "
        + term(lift(f.read_bytes())["body"]).replace(" (.seq ", "\n  (.seq ")
    )
print("end Wake")
