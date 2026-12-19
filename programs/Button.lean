import Exec
namespace Embedded
-- SHA256 29bed464e49387b020b4d09da4043cca7a1ab79382b30ba736a9824a562549c8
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
end Embedded
