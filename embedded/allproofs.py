from prove import batch
from concurrent.futures import ProcessPoolExecutor

if __name__ == "__main__":
    with ProcessPoolExecutor(max_workers=2) as executor:
        fs = [
            executor.submit(batch, arch, i, 20)
            for i in range(0, 100, 20)
            for arch in ("rv32im", "rv32imc")
        ]
        for f in fs:
            f.result()
