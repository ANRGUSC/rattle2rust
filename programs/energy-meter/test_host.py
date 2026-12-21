import unittest
from ina226_host import power_mw
from serial_protocol import frame,parse,update,MAX

class Host(unittest.TestCase):
    def test_conversion(self):
        # 5 V, 10 mV shunt drop, 10 mOhm -> 5 W.
        self.assertEqual(power_mw(4000,4000,10000),5000)
        self.assertEqual(power_mw(4000,0,10000),0)
        with self.assertRaises(ValueError):power_mw(4000,0xffff,10000)
        with self.assertRaises(ValueError):power_mw(4000,4000,0)
    def test_protocol(self):
        self.assertEqual(frame(1,2,5),b"000000010000000200000005\n")
        self.assertEqual(parse(b"ENERGY 000000000000000f\n"),15)
        with self.assertRaises(ValueError):parse(b"ENERGY 0000000000g0000f\n")
        with self.assertRaises(ValueError):frame(-1,2,5)
        self.assertEqual(update(MAX-2,1,2,5),MAX)
        self.assertEqual(update(12,25001,1,1),12)
if __name__=="__main__":unittest.main()
