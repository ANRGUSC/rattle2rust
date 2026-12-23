import Source
namespace Campaign6

-- Unsupported instruction encodings, memory writes, writes to ra/sp,
-- malformed branch destinations and executable-window escape are rejected.
example : decode 0 0x00000073 = none := by rfl -- ECALL
example : decode 0 0x00212023 = none := by rfl -- sw
example : decode 0 0x00108093 = none := by rfl -- addi ra,ra,1
example : decode 0 0x00110113 = none := by rfl -- addi sp,sp,1
example : decode 0 0x00000163 = none := by rfl -- non-word-aligned branch
example : symbolic [.jump 99] 3 0 Expr.input = none := by rfl
example : symbolic [.jump 0] 20 0 Expr.input = none := by rfl
example : symbolic [.branch .eq 10 11 0, .ret] 20 0 Expr.input = none := by rfl

-- A branch chooses between two independent mathematical values; all paths
-- terminate. An accepted model is correct for arbitrary registers.
def branchProgram : List Inst :=
  [.branch .ltu 10 11 2, .ret, .alu .add 10 12 (.imm 1), .ret]

example (regs : RegFile) : run branchProgram 4 0 regs =
    some (if cmp .ltu (regs 10) (regs 11) then regs 12 + 1 else regs 10) := by
  have h := symbolic_correct branchProgram 4 0 Expr.input
    (.ite .ltu (.input 10) (.input 11) (.op .add (.input 12) (.lit 1)) (.input 10)) rfl regs
  by_cases hlt : regs 10 < regs 11 <;> simpa [cmp, eval, bin, hlt] using h
end Campaign6
