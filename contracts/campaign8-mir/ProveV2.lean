import TranslateV2
import DivMagic

/-! Tactics for the two per-program obligations. They only search: Lean's
kernel checks the resulting proofs, and the evaluator audits their axioms. -/
namespace Campaign8.Mir
open Campaign6

open Lean Elab Tactic Meta in
/-- Close `a = b` by `Eq.refl a`, leaving the whole check to the kernel. -/
elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  let some (_, a, _) := (← instantiateMVars (← goal.getType)).eq? | throwError "not an equation"
  goal.assign (← mkEqRefl a)

theorem amount32 (b : BitVec 32) (w : Nat) : (num false b % (w : Int)).toNat = b.toNat % w := by
  rw [num_false]; exact_mod_cast Int.toNat_natCast _

theorem amount32' (b : BitVec 32) : (num false b % (32 : Int)).toNat = b.toNat % 32 := amount32 b 32

theorem amountLt (b : BitVec 32) : (decide (0 ≤ num false b ∧ num false b < ((32 : Nat) : Int))) = decide (b < 32#32) := by
  rw [num_false]; congr 1; apply propext; rw [BitVec.lt_def]; simp only [BitVec.toNat_ofNat]; omega

theorem amountLt' (b : BitVec 32) : (decide (0 ≤ num false b ∧ num false b < (32 : Int))) = decide (b < 32#32) := amountLt b

theorem ifw (c : Bool) (a b : W) : (if c = true then a else b) = bif c then a else b := by cases c <;> rfl

/-! Machine expressions, one constructor at a time, as plain operations. -/
theorem cInput (r : RegFile) (n) : Campaign6.eval r (.input n) = r n := rfl
theorem cLit (r : RegFile) (n) : Campaign6.eval r (.lit n) = n := rfl
theorem cOp (r : RegFile) (op x y) : Campaign6.eval r (.op op x y) = bin op (eval r x) (eval r y) := rfl
theorem cIte (r : RegFile) (c x y a b) : Campaign6.eval r (.ite c x y a b) =
    bif cmp c (eval r x) (eval r y) then eval r a else eval r b := ifw _ _ _
theorem bifw {α} (c : Bool) (a b : α) : (if c = true then a else b) = bif c then a else b := by cases c <;> rfl
theorem bAdd (x y : W) : bin .add x y = x + y := rfl
theorem bSub (x y : W) : bin .sub x y = x - y := rfl
theorem bMul (x y : W) : bin .mul x y = x * y := rfl
theorem bXor (x y : W) : bin .xor x y = x ^^^ y := rfl
theorem bAnd (x y : W) : bin .band x y = x &&& y := rfl
theorem bOr (x y : W) : bin .bor x y = x ||| y := rfl
theorem bShl (x y : W) : bin .shl x y = x <<< (y &&& 31#32) := BVK.shl_toNat_mod x y
theorem bShr (x y : W) : bin .shr x y = x >>> (y &&& 31#32) := BVK.shr_toNat_mod x y
theorem bSra (x y : W) : bin .sra x y = x.sshiftRight' (y &&& 31#32) := BVK.sshr_toNat_mod x y
theorem bSltu (x y : W) : bin .sltu x y = bif x.ult y then 1#32 else 0#32 := by
  simp only [bin, BitVec.ult, BitVec.lt_def]; by_cases h : x.toNat < y.toNat <;> simp [h]
theorem bSlt (x y : W) : bin .slt x y = bif x.slt y then 1#32 else 0#32 := bifw _ _ _
/-- The high word of an unsigned product. -/
def mulhu (x y : W) : W := (x.zeroExtend 64 * y.zeroExtend 64).extractLsb' 32 32
theorem bMulhu (x y : W) : bin .mulhu x y = mulhu x y := rfl
theorem mulhu_toNat (x y : W) : (mulhu x y).toNat = x.toNat * y.toNat / 4294967296 := by
  have hx := x.isLt; have hy := y.isLt
  have h : x.toNat * y.toNat < 2^32 * 2^32 := Nat.mul_lt_mul'' hx hy
  simp only [mulhu, BitVec.extractLsb'_toNat, BitVec.toNat_mul, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt (a := y.toNat) (by omega),
    Nat.mod_eq_of_lt (a := x.toNat * y.toNat) (by omega), Nat.mod_eq_of_lt (by omega)]
theorem bMulh (x y : W) : bin .mulh x y = (x.signExtend 64 * y.signExtend 64).extractLsb' 32 32 := rfl
theorem bMulhsu (x y : W) : bin .mulhsu x y = (x.signExtend 64 * y.zeroExtend 64).extractLsb' 32 32 := rfl
theorem bDivu (x y : W) : bin .divu x y = bif y == 0#32 then 0xffffffff#32 else x / y := bifw _ _ _
theorem bRemu (x y : W) : bin .remu x y = bif y == 0#32 then x else x % y := bifw _ _ _
theorem bDiv (x y : W) : bin .div x y = bif y == 0#32 then 0xffffffff#32 else x.sdiv y := bifw _ _ _
theorem bRem (x y : W) : bin .rem x y = bif y == 0#32 then x else x.srem y := bifw _ _ _
theorem cEq (x y : W) : cmp .eq x y = (x == y) := rfl
theorem cNe (x y : W) : cmp .ne x y = !(x == y) := rfl
theorem cLt (x y : W) : cmp .lt x y = x.slt y := rfl
theorem cGe (x y : W) : cmp .ge x y = !x.slt y := rfl
theorem cLtu (x y : W) : cmp .ltu x y = x.ult y := rfl
theorem cGeu (x y : W) : cmp .geu x y = y.ule x := rfl
theorem udivPow (x : W) (k : Nat) (h : k < 32) : x / BitVec.ofNat 32 (2^k) = x >>> k := by
  have : 2^k < 2^32 := Nat.pow_lt_pow_right (by decide) h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
theorem udiv2 (x : W) : x / 2#32 = x >>> 1 := udivPow x 1 (by decide)
theorem udiv4 (x : W) : x / 4#32 = x >>> 2 := udivPow x 2 (by decide)
theorem udiv8 (x : W) : x / 8#32 = x >>> 3 := udivPow x 3 (by decide)
theorem udiv16 (x : W) : x / 16#32 = x >>> 4 := udivPow x 4 (by decide)
theorem umodPow (x : W) : x % 16#32 = x &&& 15#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_and]; exact (Nat.and_two_pow_sub_one_eq_mod _ 4).symm

theorem shl32 (a b : W) : a <<< (b.toNat % 32) = a <<< (b &&& 31#32) := BVK.shl_toNat_mod a b
theorem shr32 (a b : W) : a >>> (b.toNat % 32) = a >>> (b &&& 31#32) := BVK.shr_toNat_mod a b

theorem shlLit (x : W) (k : Nat) : x <<< BitVec.ofNat 32 k = x <<< (k % 4294967296) := rfl
theorem shrLit (x : W) (k : Nat) : x >>> BitVec.ofNat 32 k = x >>> (k % 4294967296) := rfl
theorem sraLit (x : W) (k : Nat) : x.sshiftRight' (BitVec.ofNat 32 k) = x.sshiftRight (k % 4294967296) := rfl

theorem or_self_shift (a : W) : a >>> 0 ||| a <<< 32 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]
theorem and31 (x : W) : (x &&& 31#32).toNat = x.toNat % 32 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 5
/-- Rotation as the two shifts that RV32IM uses. -/
theorem rotrShifts (a : W) (k : Nat) (hk : k < 32) :
    a.rotateRight k = a >>> k ||| a <<< ((32 - k) % 32) := by
  rw [BitVec.rotateRight_def, Nat.mod_eq_of_lt hk]
  rcases Nat.eq_zero_or_pos k with rfl | h
  · rw [or_self_shift]; simp
  · rw [Nat.mod_eq_of_lt (show 32 - k < 32 by omega)]
theorem negAmount (b : W) : ((0#32 - b) &&& 31#32).toNat = (32 - b.toNat % 32) % 32 := by
  have := b.isLt
  rw [and31, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
theorem rotr32 (a b : W) : a.rotateRight (b.toNat % 32) =
    a >>> (b &&& 31#32) ||| a <<< ((0#32 - b) &&& 31#32) := by
  rw [rotrShifts a _ (Nat.mod_lt _ (by decide)), BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', negAmount, and31]
theorem rotl32 (a b : W) : a.rotateRight ((-(num false b)) % (32 : Int)).toNat =
    a <<< (b &&& 31#32) ||| a >>> ((0#32 - b) &&& 31#32) := by
  have e : ((-(num false b)) % (32 : Int)).toNat = (32 - b.toNat % 32) % 32 := by rw [num_false]; omega
  rw [e, rotrShifts a _ (Nat.mod_lt _ (by decide)), BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', negAmount, and31,
    BitVec.or_comm]
  congr 2; omega

/-- Compilers clear high bits with a pair of shifts. -/
theorem clearHigh (x : W) (k : Nat) : x <<< k >>> k = x &&& (4294967295#32 >>> k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : (4294967295#32 : W) = BitVec.allOnes 32 := rfl
  simp only [h1, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_allOnes]
  by_cases h : k + i < 32 <;> simp [h]

/-- Unfold both total expressions to plain bit-vector operations on registers. -/
macro "mir_unfold" "[" ids:ident,* "]" : tactic => `(tactic|
  (simp only [$[$ids:ident],*, TE.eval, TBin.run, TCmp.run, TShift.run, regInputs, BitVec.setWidth_eq,
    amount32, amount32', amountLt, amountLt', cInput, cLit, cOp, cIte, bAdd, bSub, bMul, bXor, bAnd, bOr, bShl, bShr, bSra, bSltu, bSlt,
    bMulhu, bMulh, bMulhsu, bDivu, bRemu, bDiv, bRem, cEq, cNe, cLt, cGe, cLtu, cGeu, Nat.add_zero, Nat.reduceAdd,
    num_true, BitVec.reduceToInt, Int.reduceMod, Int.reduceToNat, Int.cast_ofNat_Int,
    BitVec.reduceToNat, Nat.reduceMod]
   try simp only [shl32, shr32, rotr32, rotl32]
   try simp only [shlLit, shrLit, sraLit, Nat.reduceMod, BitVec.zero_add, BitVec.add_zero, BitVec.sub_self, BitVec.sub_zero, BitVec.reduceAdd, BitVec.reduceSub,
    BitVec.reduceXOr, BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceNot, BitVec.reduceMul, BitVec.reduceULT,
    BitVec.reduceULE, BitVec.reduceShiftLeft, BitVec.reduceUShiftRight, BitVec.reduceHShiftLeft,
    BitVec.reduceHShiftRight, clearHigh, Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false,
    Bool.true_and, Bool.and_true, umodPow, udiv2, udiv4, udiv8, udiv16]))

/-! Linear arithmetic, for constant divisors and clamps. -/
theorem toNat_mask (x : W) (k : Nat) (h : k ≤ 32) : (x &&& (BitVec.ofNat 32 (2^k-1))).toNat = x.toNat % 2^k := by
  have : 2^k ≤ 2^32 := Nat.pow_le_pow_right (by decide) h
  have p := Nat.two_pow_pos k
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]
theorem m1 (x : W) : (x &&& 1#32).toNat = x.toNat % 2 := toNat_mask x 1 (by decide)
theorem m8 (x : W) : (x &&& 255#32).toNat = x.toNat % 256 := toNat_mask x 8 (by decide)
theorem m10 (x : W) : (x &&& 1023#32).toNat = x.toNat % 1024 := toNat_mask x 10 (by decide)
theorem m12 (x : W) : (x &&& 4095#32).toNat = x.toNat % 4096 := toNat_mask x 12 (by decide)
theorem m16 (x : W) : (x &&& 65535#32).toNat = x.toNat % 65536 := toNat_mask x 16 (by decide)
theorem bToNat (c : Bool) (a b : W) : (bif c then a else b).toNat = if c = true then a.toNat else b.toNat := by
  cases c <;> rfl
theorem bTrue (c a b : Bool) : ((bif c then a else b) = true) = if c = true then a = true else b = true := by
  cases c <;> rfl

macro "mir_arith" : tactic => `(tactic|
  ((try apply BitVec.eq_of_toNat_eq)
   simp only [BitVec.uaddOverflow, BitVec.usubOverflow, BitVec.umulOverflow, BitVec.ult, BitVec.ule, bToNat, bTrue,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne, ne_eq,
    BitVec.toNat_eq, BitVec.lt_def, BitVec.le_def, m1, m8, m10, m12, m16, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_umod,
    BitVec.toNat_ofNat, BitVec.reduceToNat, Nat.reducePow, Nat.reduceMod, Nat.shiftRight_eq_div_pow, BitVec.toNat_ushiftRight,
    BitVec.ushiftRight_eq', mulhu_toNat, Bool.false_eq_true, ite_false, ite_true, eq_self] at *
   first | omega | (repeat' split) <;> omega))

/-! Division by a constant compiled to a high product. -/
def magicOk (C s d N : Nat) : Bool :=
  decide (0 < d ∧ d < 2^32 ∧ C < 2^32 ∧ N < 2^32 ∧ 2^(32+s) ≤ d*C ∧ (d*C - 2^(32+s)) * N ≤ 2^(32+s))

theorem magic_nat (n C p d N : Nat) (hd : 0 < d) (hp : 0 < p) (h1 : p ≤ d*C) (h2 : (d*C - p)*N ≤ p) (hn : n < N) :
    n * C / p = n / d := by
  obtain ⟨e, he⟩ : ∃ e, d*C = p + e := ⟨d*C - p, by omega⟩
  rw [he, Nat.add_sub_cancel_left] at h2
  have hne : e * n < p := by
    rcases Nat.eq_zero_or_pos e with rfl | h
    · simpa using hp
    · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hn h) h2
  have key : d * (n * C) = n * p + e * n := by
    rw [Nat.mul_left_comm, he, Nat.mul_add, Nat.mul_comm n e]
  have hq := Nat.div_add_mod n d
  have hr := Nat.mod_lt n hd
  generalize n / d = q at *
  generalize n % d = r at *
  apply Nat.div_eq_of_lt_le
  · apply Nat.le_of_mul_le_mul_left _ hd
    rw [key, ← hq, Nat.add_mul, Nat.mul_assoc]; omega
  · apply Nat.lt_of_mul_lt_mul_left (a := d)
    have : r * p + p ≤ d * p := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
    have e1 : d * ((q + 1) * p) = d * (q * p) + d * p := by rw [Nat.succ_mul, Nat.mul_add]
    have e2 : n * p = d * (q * p) + r * p := by rw [← hq, Nat.add_mul, Nat.mul_assoc]
    rw [key, e1, e2]; omega

theorem magic (y : W) (C s d N : Nat) (h : magicOk C s d N = true) (hb : y.ult (BitVec.ofNat 32 N) = true) :
    mulhu y (BitVec.ofNat 32 C) >>> s = y / BitVec.ofNat 32 d := by
  simp only [magicOk, decide_eq_true_eq] at h
  obtain ⟨hd, hd', hC, hN, h1, h2⟩ := h
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hb
  rw [Nat.mod_eq_of_lt hN] at hb
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, mulhu_toNat, BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hC, Nat.mod_eq_of_lt hd', Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
    show 4294967296 * 2^s = 2^(32+s) by rw [Nat.pow_add]]
  exact magic_nat _ _ _ _ _ hd (Nat.two_pow_pos _) h1 h2 hb

theorem magic0 (y : W) (C d N : Nat) (h : magicOk C 0 d N = true) (hb : y.ult (BitVec.ofNat 32 N) = true) :
    mulhu y (BitVec.ofNat 32 C) = y / BitVec.ofNat 32 d := by
  have := magic y C 0 d N h hb; simpa using this

def subterms (t : Lean.Expr) : Array Lean.Expr := Id.run do
  let mut seen : Std.HashSet Lean.Expr := {}
  let mut todo := #[t]
  let mut out := #[]
  while !todo.isEmpty do
    let e := todo.back!
    todo := todo.pop
    if seen.contains e then continue
    seen := seen.insert e
    out := out.push e
    todo := todo ++ e.getAppArgs
  return out

open Lean Elab Tactic Meta in
/-- Rewrite each high product by a constant into the division it implements,
after proving the range of its argument, and name both orders of each product
of two unknowns. This only guides the search. -/
elab "mir_facts" : tactic => withMainContext do
  let word (e : Lean.Expr) : Option Nat :=
    if e.isAppOfArity ``BitVec.ofNat 2 then e.appArg!.rawNatLit? <|> e.appArg!.nat? else none
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let mut divs : Array Nat := #[]
  let mut highs : Array (Lean.Expr × Nat × Nat) := #[]
  let mut muls : Array (Lean.Expr × Lean.Expr) := #[]
  for e in subterms t do
    if e.isAppOfArity ``HDiv.hDiv 6 then
      if let some d := word e.appArg! then unless divs.contains d do divs := divs.push d
    if e.isAppOfArity ``HMul.hMul 6 then
      let (a, b) := (e.appFn!.appArg!, e.appArg!)
      if (word a).isNone && (word b).isNone && !muls.contains (a, b) then muls := muls.push (a, b)
    if e.isAppOfArity ``HShiftRight.hShiftRight 6 && e.appFn!.appArg!.isAppOfArity ``mulhu 2 then
      let m := e.appFn!.appArg!
      if let (some C, some s) := (word m.appArg!, e.appArg!.nat?) then
        highs := highs.push (m.appFn!.appArg!, C, s)
    if e.isAppOfArity ``mulhu 2 then
      if let some C := word e.appArg! then highs := highs.push (e.appFn!.appArg!, C, 0)
  for (y, C, s) in highs do
    for d in divs do
      let p := 2^(32+s)
      if p ≤ d*C then
        let e := d*C - p
        let N := if e == 0 then 2^32-1 else min (2^32-1) (p/e)
        if N > 1 then
          let y ← PrettyPrinter.delab y
          let (C, s, d, N) := (quote C, quote s, quote d, quote N)
          try
            if s.raw.isNatLit? == some 0 then
              evalTactic (← `(tactic| (rw [magic0 $y $C $d $N (by decide) (by first | decide | bv_kernel | mir_arith)])))
            else
              evalTactic (← `(tactic| (rw [magic $y $C $s $d $N (by decide) (by first | decide | bv_kernel | mir_arith)])))
          catch _ => pure ()
  for (a, b) in muls do
    let g ← getMainGoal
    let pf ← mkAppM ``BitVec.mul_comm #[a, b]
    let g ← g.assert `h (← inferType pf) pf
    let (_, g) ← g.intro1
    replaceMainGoal [g]

/-- Split on the conditions of the goal, outermost first. -/
syntax "mir_split" : tactic
syntax "mir_split_all" : tactic
open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| mir_split) => do
    let t ← instantiateMVars (← (← getMainGoal).getType)
    unless (subterms t).any (·.isAppOf ``mulhu) do throwError "no high product to split for"
    evalTactic (← `(tactic| mir_split_all))
  | `(tactic| mir_split_all) => do
    for _ in [0:12] do
      let gs ← getGoals
      let mut out := []
      let mut changed := false
      for g in gs do
        setGoals [g]
        let t ← instantiateMVars (← g.getType)
        let c? := (subterms t).findSome? fun e =>
          if e.isAppOfArity ``cond 4 && !(e.getArg! 1).isConst && ((subterms (e.getArg! 1)).all fun x => !x.isAppOf ``cond)
          then some (e.getArg! 1) else none
        if let some c := c? then
          changed := true
          g.withContext do
            let c ← PrettyPrinter.delab c
            evalTactic (← `(tactic| (rcases Bool.eq_false_or_eq_true ($c) with h | h <;> simp only [h, Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false])))
        out := out ++ (← getGoals)
      setGoals out
      unless changed do break

/-! Sweeping: subterms of the two sides that agree on sample inputs are proved
equal smallest first, so that a large goal becomes a chain of small ones. -/
namespace Sweep
open Lean Elab Tactic Meta

def samples : Nat := 32

/-- Sample values of an unknown: edges, small numbers and full-range words. -/
def sample (seed : UInt64) (i : Nat) : Nat :=
  let h := (mixHash seed (hash (i * 7919 + 13))).toNat
  let edges := #[0, 1, 127, 128, 255, 256, 32767, 32768, 65535, 2^31-1, 2^31, 2^32-1]
  if i % 4 == 0 then edges[h % 12]! else if i % 4 == 1 then h % 512 else h / 7 % 2^32

def signed (x : Nat) : Int := if x < 2^31 then x else (x : Int) - 2^32
def wrap (x : Int) : Nat := (x % (2^32 : Int)).toNat

/-- Values of a 32-bit or Boolean term on the samples; only used to guess. -/
partial def value (e : Lean.Expr) : StateM (Std.HashMap Lean.Expr (Array Nat)) (Array Nat) := do
  if let some v := (← get)[e]? then return v
  let args := e.getAppArgs
  let two (i j : Nat) (f : Nat → Nat → Nat) := do
    let a ← value args[i]!; let b ← value args[j]!
    return (Array.range samples).map fun k => f a[k]! b[k]!
  let bit (b : Bool) := if b then 1 else 0
  let amount (i : Nat) : StateM (Std.HashMap Lean.Expr (Array Nat)) (Array Nat) := do
    match args[i]!.nat? with
    | some n => return Array.replicate samples n
    | none => value args[i]!
  let shift (i j : Nat) (f : Nat → Nat → Nat) := do
    let a ← value args[i]!; let b ← amount j
    return (Array.range samples).map fun k => f a[k]! b[k]!
  let v ← match e.getAppFn.constName?, args.size with
    | some ``BitVec.ofNat, 2 => pure (Array.replicate samples ((args[1]!.nat? <|> args[1]!.rawNatLit?).getD 0 % 2^32))
    | some ``HAdd.hAdd, 6 => two 4 5 fun a b => (a + b) % 2^32
    | some ``HSub.hSub, 6 => two 4 5 fun a b => (a + 2^32 - b) % 2^32
    | some ``HMul.hMul, 6 => two 4 5 fun a b => (a * b) % 2^32
    | some ``HDiv.hDiv, 6 => two 4 5 fun a b => a / b
    | some ``HMod.hMod, 6 => two 4 5 fun a b => a % b
    | some ``HAnd.hAnd, 6 => two 4 5 (· &&& ·)
    | some ``HOr.hOr, 6 => two 4 5 (· ||| ·)
    | some ``HXor.hXor, 6 => two 4 5 (· ^^^ ·)
    | some ``HShiftLeft.hShiftLeft, 6 => shift 4 5 fun a n => if n ≥ 32 then 0 else (a <<< n) % 2^32
    | some ``HShiftRight.hShiftRight, 6 => shift 4 5 fun a n => if n ≥ 32 then 0 else a >>> n
    | some ``BitVec.sshiftRight, 3 => shift 1 2 fun a n => wrap (signed a / (2^(min n 32) : Int))
    | some ``BitVec.sshiftRight', 4 => shift 2 3 fun a n => wrap (signed a / (2^(min n 32) : Int))
    | some ``Complement.complement, 3 => return (← value args[2]!).map (2^32 - 1 - ·)
    | some ``mulhu, 2 => two 0 1 fun a b => a * b / 2^32
    | some ``cond, 4 => do
      let c ← value args[1]!; let a ← value args[2]!; let b ← value args[3]!
      return (Array.range samples).map fun k => if c[k]! == 1 then a[k]! else b[k]!
    | some ``BitVec.ult, 3 => two 1 2 fun a b => bit (a < b)
    | some ``BitVec.ule, 3 => two 1 2 fun a b => bit (a ≤ b)
    | some ``BitVec.slt, 3 => two 1 2 fun a b => bit (signed a < signed b)
    | some ``BitVec.sle, 3 => two 1 2 fun a b => bit (signed a ≤ signed b)
    | some ``BEq.beq, 4 => two 2 3 fun a b => bit (a == b)
    | some ``Bool.not, 1 => return (← value args[0]!).map (1 - ·)
    | some ``Bool.and, 2 => two 0 1 (· * ·)
    | some ``Bool.or, 2 => two 0 1 max
    | some ``Bool.true, 0 => pure (Array.replicate samples 1)
    | some ``Bool.false, 0 => pure (Array.replicate samples 0)
    | _, _ => pure ((Array.range samples).map (sample (hash e)))
  modify (·.insert e v)
  return v

/-- Terms worth matching: words and conditions that compute something. -/
def candidate (e : Lean.Expr) : MetaM Bool := do
  if e.hasLooseBVars || !e.isApp || e.isAppOf ``BitVec.ofNat || e.getAppFn.isFVar || e.getAppFn.isLambda then return false
  let some n := e.getAppFn.constName? | return false
  return #[``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``HAnd.hAnd, ``HOr.hOr, ``HXor.hXor,
    ``HShiftLeft.hShiftLeft, ``HShiftRight.hShiftRight, ``BitVec.sshiftRight, ``BitVec.sshiftRight',
    ``Complement.complement, ``mulhu, ``cond, ``BitVec.ult, ``BitVec.ule, ``BitVec.slt, ``BitVec.sle, ``BEq.beq].contains n

def candidates (t : Lean.Expr) : MetaM (Array Lean.Expr) := do
  return (← (subterms t).filterM candidate).qsort fun a b => a.approxDepth < b.approxDepth

/-- Replace the largest subterms that both sides share by unknowns. -/
def cut (g : MVarId) : MetaM MVarId := g.withContext do
  let some (_, l, r) := (← instantiateMVars (← g.getType)).eq? | return g
  let rs := subterms r
  let mut g := g
  for e in ((← candidates l).filter rs.contains).reverse do
    let t ← instantiateMVars (← g.getType)
    let some (_, l', r') := t.eq? | return g
    if (subterms l').contains e && (subterms r').contains e then
      let (_, g') ← g.generalize #[{ expr := e }]
      g := g'
  return g

def bv_kernel_timeout (o : Options) : Options := BVK.bv_kernel.timeout.set o 15

def prove (l r : Lean.Expr) : TacticM (Option Lean.Expr) := do
  let saved ← saveState
  let m ← mkFreshExprMVar (← mkEq l r)
  let gs ← getGoals
  let attempt (tac : TSyntax `tactic) (cutting : Bool) : TacticM Bool := do
    let s ← saveState
    tryCatchRuntimeEx (do
      setGoals [← if cutting then cut m.mvarId! else pure m.mvarId!]
      withOptions (fun o => bv_kernel_timeout o) do evalTactic tac
      return (← getGoals).isEmpty)
      fun _ => do s.restore; return false
  let comm ← `(tactic| first | with_reducible rfl | with_reducible exact BitVec.mul_comm _ _)
  let bv ← `(tactic| bv_kernel)
  let opaque' ← `(tactic| set_option bv_kernel.expand false in bv_kernel)
  let ranges ← `(tactic| (bv_product_ranges; set_option bv_kernel.expand false in bv_kernel))
  if ← (attempt comm false <||> attempt opaque' true <||> attempt ranges false <||> attempt bv false) then
    setGoals gs
    return some (← instantiateMVars m)
  saved.restore
  return none

/-- One spelling of each type, so that equal terms are syntactically equal. -/
elab "mir_types" : tactic => do
  let g ← getMainGoal
  let t ← g.withContext do
    Meta.transform (← instantiateMVars (← g.getType)) (post := fun e => do
      let some n := e.getAppFn.constName? | return .done e
      if #[``Campaign5.W, ``Campaign6.W, ``Val].contains n then return .done (← whnf e) else return .done e)
  replaceMainGoal [← g.replaceTargetDefEq t]

elab "mir_sweep" : tactic => do
  evalTactic (← `(tactic| mir_types))
  let failed ← IO.mkRef ({} : Std.HashSet (Lean.Expr × Lean.Expr))
  for _ in [0:200] do
    let g ← getMainGoal
    let step ← g.withContext do
      let some (_, l, r) := (← instantiateMVars (← g.getType)).eq? | return none
      let rs ← candidates r
      let shared := subterms r
      let ls ← candidates l
      let sharedSet := Std.HashSet.ofArray shared
      let ls := ls.filter (!sharedSet.contains ·)
      let (vs, memo) := (rs.mapM value).run {}
      let (us, _) := (ls.mapM value).run memo
      let mut byValue : Std.HashMap (Array Nat) (Array Lean.Expr) := {}
      for (b, v) in rs.zip vs do byValue := byValue.insert v ((byValue.getD v #[]).push b)
      for (a, v) in ls.zip us do
        for b in byValue.getD v #[] do
          if (← failed.get).contains (a, b) then continue
          unless ← isDefEq (← inferType a) (← inferType b) do continue
          if let some h ← prove a b then return some (a, b, h)
          failed.modify (·.insert (a, b))
          break
      return none
    let some (a, b, h) := step | break
    trace[bv_kernel] "sweep: {a} = {b}"
    let g ← getMainGoal
    let r ← g.rewrite (← g.getType) h
    let g ← g.replaceTargetEq r.eNew r.eqProof
    replaceMainGoal (g :: r.mvarIds)
  let g ← getMainGoal
  if ← (do try withReducible g.refl; return true catch _ => return false) then
    replaceMainGoal []

elab "mir_cut" : tactic => do
  replaceMainGoal [← cut (← getMainGoal)]
end Sweep

set_option linter.unusedSimpArgs false

theorem mulLeft (x y z : W) : x * (y * z) = y * (x * z) := by
  rw [← BitVec.mul_assoc, BitVec.mul_comm x y, BitVec.mul_assoc]

macro "mir_total" nf:ident : tactic => `(tactic|
  (mir_unfold [$nf]
   first | done | with_reducible rfl | bv_kernel | mir_arith))

/-- Fails when a high product needs its division fact first. -/
elab "mir_no_high" : tactic => do
  if (subterms (← Lean.instantiateMVars (← (← Lean.Elab.Tactic.getMainGoal).getType))).any (·.isAppOf ``mulhu) then
    throwError "high product"

macro "mir_equal" cert:ident nf:ident : tactic => `(tactic|
  (mir_unfold [$cert, $nf]
   first
   | done
   | with_reducible rfl
   | (simp only [BitVec.mul_comm, mulLeft, BitVec.mul_assoc]; done)
   | (set_option bv_kernel.timeout 3 in bv_kernel)
   | (mir_no_high; mir_sweep; first | done | (mir_cut; bv_kernel) | (bv_product_ranges; bv_kernel) | bv_kernel)
   | (mir_facts; set_option bv_kernel.timeout 8 in bv_kernel)
   | (mir_split <;> first | (mir_facts; set_option bv_kernel.timeout 8 in bv_kernel) | mir_arith)
   | (mir_facts; mir_sweep; first | done | (mir_cut; bv_kernel) | (bv_product_ranges; bv_kernel) | bv_kernel)))

-- Rotates by an unknown and by a literal amount open to the machine's shifts.
example (a b : W) : TShift.run .rotl false a b = a <<< (b &&& 31#32) ||| a >>> ((0#32 - b) &&& 31#32) := by
  simp only [TShift.run, Int.cast_ofNat_Int, rotl32]
example (a : W) : TShift.run .rotl false a 7#32 = a <<< 7#32 ||| a >>> 25#32 := by
  simp only [TShift.run, Int.cast_ofNat_Int, rotl32]; bv_kernel
example (a b : W) : TShift.run .rotr false a b = a >>> (b &&& 31#32) ||| a <<< ((0#32 - b) &&& 31#32) := by
  simp only [TShift.run, Int.cast_ofNat_Int, amount32', rotr32]
end Campaign8.Mir
