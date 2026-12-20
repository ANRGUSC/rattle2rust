from prepare import *
from lower import Frontend

sys.path.insert(0, str(HERE.parent))
from compare import check
from lift import lift


def cases(indices):
    for i in indices:
        name = Path(ROWS[i - 1]["path"]).stem
        d = OUT / name
        src = Frontend((d / "input.cpp").read_bytes()).emit().encode()
        (d / "program.rt").write_bytes(src)
        data = lift(src)
        trace = []
        expected = []
        for e, line in zip(
            [0, 1, 1] * 7, (d / "calls").read_text().splitlines(), strict=True
        ):
            words = list(map(int, line.split()))
            if len(words) % 4:
                raise ValueError("partial record")
            trace.append((0, e, 0, 0))
            trace.extend(words[j : j + 4] for j in range(0, len(words), 4))
            expected.append([0] * 128)
        print(i, name, len(src), len(trace), flush=True)
        yield dict(name=name, **data, trace=trace, expected=expected)


if __name__ == "__main__":
    indices = {"dev": DEV, "held": HELD, "all": DEV + HELD}[sys.argv[1]]
    rows = list(cases(indices))
    if "--emit" not in sys.argv:
        check((OUT, rows, len(indices)))
