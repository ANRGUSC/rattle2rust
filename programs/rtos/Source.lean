import Exec
open Embedded
namespace QueueBridge
-- TaskReadFromSerial optimized LLVM SHA256 aed1dc62ba2b01ea0a558396d42ca50966a5395ccb5ec975dac7b0394376205e
def idle (n : Nat) : Bool := (n &&& 255) == 0
def payload (n : Nat) := min (n % (2^8)) 63
def delayMs : Nat := 100
def port : Case := { name := "Queue", trace := #[], slots := 8, body :=
  (.seq (.cond (.bin "==" (.localVar 0) (.val 0))
  (.seq (.effect (.device (.val 1) (.val 115200) (.val 0)))
  (.seq (.cond (.bin "==" (.device (.val 860) (.val 10) (.val 65)) (.val 0))
  (.seq (.effect (.device (.val 870) (.val 0) (.val 0)))
  (.seq (.cycle (.val 1)
  (.seq (.effect (.device (.val 2) (.val 1000) (.val 0))) .skip)) .skip)) .skip)
  (.seq (.effect (.device (.val 861) (.val 2048) (.val 2)))
  (.seq (.effect (.device (.val 861) (.val 2048) (.val 1)))
  (.seq (.effect (.device (.val 862) (.val 63) (.val 0))) .skip))))) (.cond (.bin "==" (.localVar 0) (.val 1))
  (.seq (.effect (.device (.val 2) (.val 1000) (.val 0))) .skip) (.cond (.bin "==" (.localVar 0) (.val 2))
  (.seq (.assign 2 (.bin "&" (.device (.val 822) (.val 0) (.val 0)) (.val 255)))
  (.seq (.cond (.bin "==" (.localVar 2) (.val 0))
  (.seq (.effect (.device (.val 2) (.val 100) (.val 0))) .skip) (.cond (.bin "!=" (.device (.val 863) (.val 0) (.val 0)) (.val 0))
  (.seq (.assign 3 (.bin "min" (.localVar 2) (.val 63)))
  (.seq (.assign 4 (.val 0))
  (.seq (.cycle (.bin "<" (.localVar 4) (.localVar 3))
  (.seq (.store (.localVar 4) (.bin "&" (.device (.val 823) (.val 0) (.val 0)) (.val 255)))
  (.seq (.assign 4 (.bin "+" (.localVar 4) (.val 1))) .skip)))
  (.seq (.assign 4 (.val 0))
  (.seq (.cycle (.bin "<" (.localVar 4) (.localVar 3))
  (.seq (.effect (.device (.val 864) (.localVar 4) (.load (.localVar 4))))
  (.seq (.store (.localVar 4) (.val 0))
  (.seq (.assign 4 (.bin "+" (.localVar 4) (.val 1))) .skip))))
  (.seq (.cond (.bin "==" (.device (.val 865) (.localVar 3) (.val 0)) (.val 0))
  (.seq (.effect (.device (.val 870) (.val 1) (.val 0))) .skip) .skip) .skip)))))) .skip)) .skip)) (.cond (.bin "==" (.localVar 0) (.val 3))
  (.seq (.assign 5 (.device (.val 866) (.val 0) (.val 0)))
  (.seq (.cond (.bin "==" (.localVar 5) (.val 255))
  (.seq (.effect (.device (.val 870) (.val 2) (.val 0))) .skip) (.cond (.bin "!=" (.localVar 5) (.val 0))
  (.seq (.effect (.device (.val 867) (.localVar 5) (.val 0)))
  (.seq (.assign 6 (.val 0))
  (.seq (.cycle (.bin "<" (.localVar 6) (.localVar 5))
  (.seq (.assign 7 (.device (.val 868) (.localVar 6) (.val 0)))
  (.seq (.cond (.bin "==" (.localVar 7) (.val 0))
  (.seq .stop .skip) .skip)
  (.seq (.effect (.device (.val 869) (.localVar 6) (.localVar 7)))
  (.seq (.assign 6 (.bin "+" (.localVar 6) (.val 1))) .skip))))) .skip))) .skip)) .skip)) .skip)))) .skip) }
end QueueBridge
