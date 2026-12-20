from collect import *


def replay(group):
    paths = [OUT / f"{i:03}" / f"ref{m}" for i in group for m in (0, 1)]
    subprocess.run(
        ["lean", "--run", HERE / "Replay.lean", *paths], cwd=ROOT, check=True
    )


if __name__ == "__main__":
    rows = select(sys.argv[1])
    with cf.ThreadPoolExecutor(4) as pool:
        list(pool.map(replay, [rows[i::4] for i in range(4) if rows[i::4]]))
