import Exec
namespace Embedded
-- FunctionalInterruptStruct SHA256 29bed464e49387b020b4d09da4043cca7a1ab79382b30ba736a9824a562549c8
def button : Cmd :=
  (.seq (.cond (.bin "==" (.localVar 0) (.val 0))
  (.seq (.effect (.device (.val 1) (.val 115200) (.val 0)))
  (.seq (.effect (.device (.val 36) (.val 16) (.val 2)))
  (.seq (.effect (.device (.val 36) (.val 17) (.val 2)))
  (.seq (.effect (.device (.val 600) (.val 16) (.val 2)))
  (.seq (.effect (.device (.val 600) (.val 17) (.val 2))) .skip))))) (.cond (.bin "&&" (.bin "==" (.localVar 0) (.val 2)) (.bin "<" (.localVar 1) (.val 2)))
  (.seq (.assign 2 (.localVar 1))
  (.seq (.store (.localVar 2) (.bin "wrapping_add" (.load (.localVar 2)) (.val 1)))
  (.seq (.store (.bin "+" (.localVar 2) (.val 2)) (.val 1)) .skip))) (.cond (.bin "==" (.localVar 0) (.val 1))
  (.seq (.cond (.bin "!=" (.load (.val 2)) (.val 0))
  (.seq (.effect (.device (.val 605) (.val 16) (.load (.val 0))))
  (.seq (.store (.val 2) (.val 0)) .skip)) .skip)
  (.seq (.cond (.bin "!=" (.load (.val 3)) (.val 0))
  (.seq (.effect (.device (.val 605) (.val 17) (.load (.val 1))))
  (.seq (.store (.val 3) (.val 0)) .skip)) .skip) .skip)) .skip))) .skip)
-- StartCounter SHA256 4716644aa8d1d0d842efc768093d56c99021f3cb6f28977998268bc1c0cbac57
def counter : Cmd :=
  (.seq (.cond (.bin "==" (.localVar 0) (.val 0))
  (.seq (.effect (.device (.val 1) (.val 115200) (.val 0)))
  (.seq (.effect (.device (.val 7) (.val 0) (.val 0)))
  (.seq (.effect (.device (.val 19) (.val 0) (.val 0)))
  (.seq (.assign 2 (.bin "wrapping_add" (.device (.val 20) (.val 0) (.val 0)) (.val 1)))
  (.seq (.effect (.device (.val 3) (.val 7) (.localVar 2)))
  (.seq (.effect (.device (.val 21) (.localVar 2) (.val 0)))
  (.seq (.effect (.device (.val 22) (.val 0) (.val 0)))
  (.seq (.effect (.device (.val 9) (.val 4) (.val 0)))
  (.seq (.effect (.device (.val 2) (.val 10000) (.val 0)))
  (.seq (.effect (.device (.val 23) (.val 0) (.val 0))) .skip)))))))))) .skip) .skip)
-- LEDCSingleChannel SHA256 159bf2e4db4c5fb0771fb07ebae34b2fbc437fdba462be9db3295bfdc1d88220
def single : Cmd :=
  (.seq (.cond (.bin "==" (.localVar 0) (.val 0))
  (.seq (.effect (.device (.val 612) (.val 4) (.val 5000)))
  (.seq (.effect (.device (.val 612) (.val 5) (.val 5000))) .skip)) (.cond (.bin "==" (.localVar 0) (.val 1))
  (.seq (.effect (.device (.val 615) (.val 0) (.load (.val 0))))
  (.seq (.cond (.bin "==" (.load (.val 1)) (.val 0))
  (.seq (.store (.val 0) (.bin "+" (.load (.val 0)) (.val 5))) .skip)
  (.seq (.store (.val 0) (.bin "-" (.load (.val 0)) (.val 5))) .skip))
  (.seq (.cond (.bin "||" (.bin "==" (.load (.val 0)) (.val 0)) (.bin ">=" (.load (.val 0)) (.val 255)))
  (.seq (.store (.val 1) (.bin "-" (.val 1) (.load (.val 1)))) .skip) .skip)
  (.seq (.effect (.device (.val 2) (.val 30) (.val 0))) .skip)))) .skip)) .skip)
-- LEDCSoftwareFade SHA256 aba39ee04506402d24834999e9b410e33220e34a39d9ef803a0b9b32f6587d6d
def software : Cmd :=
  (.seq (.cond (.bin "==" (.localVar 0) (.val 0))
  (.seq (.effect (.device (.val 613) (.val 5) (.val 5000))) .skip) (.cond (.bin "==" (.localVar 0) (.val 1))
  (.seq (.effect (.device (.val 614) (.val 5) (.bin "*" (.val 16) (.load (.val 0)))))
  (.seq (.cond (.bin "==" (.load (.val 1)) (.val 0))
  (.seq (.store (.val 0) (.bin "+" (.load (.val 0)) (.val 5))) .skip)
  (.seq (.store (.val 0) (.bin "-" (.load (.val 0)) (.val 5))) .skip))
  (.seq (.cond (.bin "||" (.bin "==" (.load (.val 0)) (.val 0)) (.bin ">=" (.load (.val 0)) (.val 255)))
  (.seq (.store (.val 1) (.bin "-" (.val 1) (.load (.val 1)))) .skip) .skip)
  (.seq (.effect (.device (.val 2) (.val 30) (.val 0))) .skip)))) .skip)) .skip)
-- SigmaDelta SHA256 512f0f0a21900853320df1e94feb20e5ab75489d3aae5108c56a65eb122497c3
def delta : Cmd :=
  (.seq (.cond (.bin "==" (.localVar 0) (.val 0))
  (.seq (.effect (.device (.val 619) (.val 18) (.val 312500)))
  (.seq (.effect (.device (.val 620) (.val 18) (.val 0))) .skip)) (.cond (.bin "==" (.localVar 0) (.val 1))
  (.seq (.effect (.device (.val 620) (.val 18) (.load (.val 0))))
  (.seq (.store (.val 0) (.bin "&" (.bin "+" (.load (.val 0)) (.val 1)) (.val 255)))
  (.seq (.effect (.device (.val 2) (.val 100) (.val 0))) .skip))) .skip)) .skip)
end Embedded
