import unittest
from c3.bench import EXPECTED, validate


class TestC3(unittest.TestCase):
    def test_stimulus(self):
        name = "FunctionalInterruptStruct"
        rows = [f"R2R boot {name}", *EXPECTED]
        rows.extend(f"R2R live {name} {i} 37 0 8 19 18" for i in (25, 64))
        transcript = "\n".join(rows)
        validate(transcript, name, True)
        with self.assertRaises(ValueError):
            validate(transcript, name, True, physical=True)
        wired = transcript.replace(
            EXPECTED[0], "R2R fixture GPIO6-4 GPIO7-5\n" + EXPECTED[0]
        )
        validate(wired, name, True, physical=True)
        with self.assertRaises(ValueError):
            validate(wired, name, True)
        for bad in (
            transcript.replace(" 37 ", " 36 "),
            transcript.replace(" 8 ", " 7 "),
            transcript.replace(" 64 ", " 25 "),
            transcript.replace(EXPECTED[1], ""),
            transcript + "\n" + EXPECTED[0],
            transcript + "\nR2R boot Other",
            transcript + "\nGuru Meditation",
            "\n".join(rows[:-1]),
        ):
            with self.assertRaises(ValueError):
                validate(bad, name, True)

    def test_reset(self):
        rows = [
            f"R2R boot StartCounter\nR2R value 7 {i}\nR2R message 9 4\n"
            for i in (1, 2, 3)
        ]
        validate("".join(rows), "StartCounter", False)
        for bad in (rows[:2], rows[::-1], rows * 2, rows[:1] * 3):
            with self.assertRaises(ValueError):
                validate("".join(bad), "StartCounter", False)

    def test_fade(self):
        name = "LEDCSoftwareFade"
        sample = f"R2R boot {name}\nR2R live {name} 51 0 0 0 255 1\nR2R live {name} 102 0 0 0 0 0"
        validate(sample, name, False)
        with self.assertRaises(ValueError):
            validate(sample.replace("255 1", "255 0"), name, False)
