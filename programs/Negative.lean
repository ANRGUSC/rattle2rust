import Closure
import Trace
import Segments
namespace Embedded

def wrongEdge : Graph :=
  { slots := 2
    body := .skip
    edges := #[⟨0,0⟩,⟨0,1⟩] }

def failed {α} : Except String α → Bool
  | .ok _ => false
  | .error _ => true

def evalFail (e : Expr) : Bool := failed (eval e {})
def runFail (p : Cmd) : Bool := failed (compiled 16 p {})

def mainChecks : Bool :=
  !(closed wrongEdge) &&
  runFail (.store (.val 128) (.val 1)) &&
  runFail (.cycle (.val 1) .skip) &&
  runFail (.scope .stop) &&
  evalFail (.bin "+" (.val 4294967295) (.val 1)) &&
  evalFail (.bin "-" (.val 0) (.val 1)) &&
  evalFail (.bin "<<" (.val 1) (.val 32)) &&
  evalFail (.bin "/" (.val 1) (.val 0)) &&
  !(evalFail (.bin "&&" (.val 0) (.load (.val 128)))) &&
  !(evalFail (.bin "wrapping_add" (.val 4294967295) (.val 1))) &&
  failed (call 3 7 4 {trace := #[#[3,7,5,0]]}) &&
  failed (replay ⟨"missing",2,.skip,#[#[0,1,0,0],#[1,2,3,0]]⟩ (compiled 16)) &&
  !(validSegment ⟨"stale",2,.skip,#[]⟩ ⟨words 0,words 1,1,0,#[]⟩)

example : mainChecks = true := by native_decide
end Embedded
