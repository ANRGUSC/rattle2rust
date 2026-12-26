import BvKernel
import Linear

/-! Division by constants. Compilers turn `x / d` into a high product with a
"magic" constant; `bv_divs` recognizes such products, proves the bound that
makes them exact and rewrites them back to a division, and then states the
quotient/remainder facts for every remaining division by a constant. -/
namespace BVK
open Lean Meta Elab Tactic

theorem mulhu_toNat (x y : BitVec 32) : (mulhu x y).toNat = x.toNat * y.toNat / 2 ^ 32 := by
  have h1 := x.isLt; have h2 := y.isLt
  have h : x.toNat * y.toNat < 2 ^ 64 := by
    calc x.toNat * y.toNat ≤ (2^32-1) * (2^32-1) := Nat.mul_le_mul (by omega) (by omega)
      _ < 2^64 := by decide
  have hd : x.toNat * y.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  simp only [mulhu, BitVec.extractLsb'_toNat, BitVec.toNat_mul, BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2^64), Nat.mod_eq_of_lt (by omega : y.toNat < 2^64),
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt hd]

theorem mulhu_comm (x y : BitVec 32) : mulhu x y = mulhu y x := by
  unfold mulhu; rw [BitVec.mul_comm]

/-- A product with `M` exceeding `2^s/d` by a small excess divides exactly. -/
theorem magic_nat (a M d s : Nat) (hd : 0 < d) (h1 : 2 ^ s ≤ M * d) (h2 : a * (M * d - 2 ^ s) < 2 ^ s) :
    a * M / 2 ^ s = a / d := by
  have hp : 0 < 2 ^ s := Nat.two_pow_pos s
  generalize hP : 2 ^ s = P at *
  obtain ⟨e, he⟩ : ∃ e, M * d = P + e := ⟨M * d - P, by omega⟩
  have h2 : a * e < P := by have : M * d - P = e := by omega
                            rwa [this] at h2
  have hq : d * (a / d) + a % d = a := Nat.div_add_mod a d
  have hr : a % d < d := Nat.mod_lt _ hd
  generalize a / d = q at *
  generalize a % d = r at *
  have key : a * M * d = a * P + a * e := by rw [Nat.mul_assoc, he, Nat.mul_add]
  apply Nat.div_eq_of_lt_le
  · apply Nat.le_of_mul_le_mul_right _ hd
    rw [key, ← hq]
    calc q * P * d = d * q * P := by rw [Nat.mul_comm (q*P) d, Nat.mul_assoc]
      _ ≤ (d * q + r) * P + (d * q + r) * e := by
        rw [Nat.add_mul (d*q) r P]; omega
  · apply Nat.lt_of_mul_lt_mul_right (a := d)
    rw [key]
    have h3 : (a + 1) * P ≤ (q + 1) * P * d := by
      have : a + 1 ≤ (q + 1) * d := by rw [Nat.add_mul, Nat.mul_comm q d]; omega
      calc (a + 1) * P ≤ (q + 1) * d * P := Nat.mul_le_mul_right _ this
        _ = (q + 1) * P * d := by rw [Nat.mul_assoc, Nat.mul_comm d P, ← Nat.mul_assoc]
    rw [Nat.add_mul] at h3; omega

/-- Arithmetic side condition, evaluated on literals. -/
def magicOk (M d k B : Nat) : Bool :=
  Nat.ble 1 d && Nat.blt d (2^32) && Nat.blt M (2^32) && Nat.blt k 32 && Nat.ble (2^(32+k)) (M*d) &&
    Nat.ble (B * (M * d - 2^(32+k))) (2^(32+k)) && Nat.ble 1 B

theorem mulhu_div (a : BitVec 32) (M d k B : Nat) (ok : magicOk M d k B = true)
    (hb : Nat.blt a.toNat B = true) :
    mulhu a (BitVec.ofNat 32 M) >>> BitVec.ofNat 32 k = a / BitVec.ofNat 32 d := by
  simp only [magicOk, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ok hb
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := ok
  apply BitVec.eq_of_toNat_eq
  have e1 : (BitVec.ofNat 32 M).toNat = M := by simp; omega
  have e2 : (BitVec.ofNat 32 d).toNat = d := by simp; omega
  have e3 : (BitVec.ofNat 32 k).toNat = k := by simp; omega
  show (mulhu a (BitVec.ofNat 32 M) >>> (BitVec.ofNat 32 k).toNat).toNat = _
  rw [BitVec.toNat_ushiftRight, mulhu_toNat, BitVec.toNat_udiv, e1, e2, e3,
    Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  apply magic_nat _ _ _ _ h1 h5
  rcases Nat.eq_zero_or_pos (M * d - 2^(32+k)) with e | e
  · rw [e, Nat.mul_zero]; exact Nat.two_pow_pos _
  · exact Nat.lt_of_lt_of_le ((Nat.mul_lt_mul_right e).mpr hb) h6

theorem mulhu_div0 (a : BitVec 32) (M d B : Nat) (ok : magicOk M d 0 B = true)
    (hb : Nat.blt a.toNat B = true) :
    mulhu a (BitVec.ofNat 32 M) = a / BitVec.ofNat 32 d := by
  rw [← mulhu_div a M d 0 B ok hb]; exact (BitVec.ushiftRight_zero _).symm

/-- Divisors whose magic constant needs 33 bits: `2^32 + M`. -/
def magicAddOk (M d k : Nat) : Bool :=
  Nat.ble 1 d && Nat.blt d (2^32) && Nat.blt M (2^32) && Nat.blt k 31 && Nat.ble (2^(33+k)) ((2^32 + M)*d) &&
    Nat.ble (2^32 * ((2^32 + M) * d - 2^(33+k))) (2^(33+k))

theorem mulhu_add_div (x : BitVec 32) (M d k : Nat) (ok : magicAddOk M d k = true) :
    ((x - mulhu x (BitVec.ofNat 32 M)) >>> 1#32 + mulhu x (BitVec.ofNat 32 M)) >>> BitVec.ofNat 32 k =
      x / BitVec.ofNat 32 d := by
  simp only [magicAddOk, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ok
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := ok
  have hx := x.isLt
  have e1 : (BitVec.ofNat 32 M).toNat = M := by simp; omega
  have e2 : (BitVec.ofNat 32 d).toNat = d := by simp; omega
  have e3 : (BitVec.ofNat 32 k).toNat = k := by simp; omega
  have ht : (mulhu x (BitVec.ofNat 32 M)).toNat = x.toNat * M / 2^32 := by rw [mulhu_toNat, e1]
  generalize mulhu x (BitVec.ofNat 32 M) = t at ht
  have hle : t.toNat ≤ x.toNat := by
    rw [ht]; apply Nat.div_le_of_le_mul; rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  have hs : ((x - t) >>> 1#32 + t).toNat = (x.toNat + t.toNat) / 2 := by
    have : ((x - t) >>> 1#32).toNat = (x.toNat - t.toNat) / 2 := by
      show ((x - t) >>> 1).toNat = _
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le hle, Nat.shiftRight_eq_div_pow]
    rw [BitVec.toNat_add, this, Nat.mod_eq_of_lt (by omega)]; omega
  apply BitVec.eq_of_toNat_eq
  show (((x - t) >>> 1#32 + t) >>> (BitVec.ofNat 32 k).toNat).toNat = _
  rw [BitVec.toNat_ushiftRight, hs, e3, BitVec.toNat_udiv, e2, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, ← Nat.pow_succ', ht]
  have e : x.toNat + x.toNat * M / 2^32 = x.toNat * (2^32 + M) / 2^32 := by
    rw [Nat.mul_add, Nat.add_comm (x.toNat * 2^32), Nat.add_mul_div_right _ _ (by decide), Nat.add_comm]
  rw [e, Nat.div_div_eq_div_mul, ← Nat.pow_add, show 32 + (k+1) = 33 + k by omega]
  apply magic_nat _ _ _ _ h1 h5
  rcases Nat.eq_zero_or_pos ((2^32 + M) * d - 2^(33+k)) with e | e
  · rw [e, Nat.mul_zero]; exact Nat.two_pow_pos _
  · exact Nat.lt_of_lt_of_le ((Nat.mul_lt_mul_right e).mpr hx) h6

theorem bound_all (a : BitVec 32) (B : Nat) (h : Nat.ble (2^32) B = true) : Nat.blt a.toNat B = true := by
  have := a.isLt; have := Nat.ble_eq.mp h; exact Nat.blt_eq.mpr (by omega)
theorem bound_ult (a : BitVec 32) (B : Nat) (hB : Nat.blt B (2^32) = true) (h : a.ult (BitVec.ofNat 32 B) = true) :
    Nat.blt a.toNat B = true := by
  have hB := Nat.blt_eq.mp hB
  rw [BitVec.ult_eq_decide, decide_eq_true_eq] at h
  have e1 : (BitVec.ofNat 32 B).toNat = B := by simp; omega
  exact Nat.blt_eq.mpr (by rwa [e1] at h)

/-- Quotient and remainder facts for a nonzero constant divisor. -/
theorem div_facts {w} (a d m : BitVec w) (hd : (d == 0#w) = false) (hm : (-1#w) / d = m) :
    (!(a.ult (a / d * d)) && (a - a / d * d).ult d && !(BitVec.ult m (a / d)) &&
      (a % d == a - a / d * d)) = true := by
  subst hm
  have h0 : 0 < d.toNat := by
    rcases Nat.eq_zero_or_pos d.toNat with e | e
    · have : d = 0#w := BitVec.eq_of_toNat_eq (by simpa using e)
      simp [this] at hd
    · exact e
  have hlt := a.isLt
  have hdm := Nat.div_add_mod a.toNat d.toNat
  have hr := Nat.mod_lt a.toNat h0
  have em : (a / d * d).toNat = d.toNat * (a.toNat / d.toNat) := by
    rw [BitVec.toNat_mul, BitVec.toNat_udiv, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have es : (a - a / d * d).toNat = a.toNat % d.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, em]; omega), em]; omega
  have e3 : BitVec.ult ((-1#w) / d) (a / d) = false := by
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_udiv, BitVec.toNat_udiv, Nat.not_lt]
    apply Nat.div_le_div_right
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · have := Nat.lt_one_iff.mp hlt; omega
    · simp only [BitVec.toNat_neg, BitVec.toNat_ofNat]
      have : 2 ≤ 2 ^ w := by calc 2 = 2^1 := rfl
                                  _ ≤ 2^w := Nat.pow_le_pow_right (by decide) hw
      rw [Nat.mod_eq_of_lt (by omega : 1 < 2^w), Nat.mod_eq_of_lt (by omega)]; omega
  have e4 : a % d = a - a / d * d := by
    apply BitVec.eq_of_toNat_eq; rw [es, BitVec.toNat_umod]
  rw [e3, ← e4]
  simp only [BitVec.ult_eq_decide, em, BitVec.toNat_umod, beq_self_eq_true, Bool.and_true, Bool.not_false,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-! ### The tactic -/
private def lit32? (e : Expr) : MetaM (Option Nat) := do
  let some ⟨w, n⟩ ← getBitVecValue? e | return e.nat?
  if w == 32 then return some n.toNat else return none

private def bv32 (n : Nat) : Expr := toExpr (BitVec.ofNat 32 n)

/-- All subterms satisfying `p`, outermost first. -/
private def occs (e : Expr) (p : Expr → Bool) : Array Expr := Id.run do
  let mut out := #[]
  let mut todo := #[e]
  let mut seen : Std.HashSet Expr := {}
  while !todo.isEmpty do
    let t := todo.back!
    todo := todo.pop
    if seen.contains t then continue
    seen := seen.insert t
    if p t && !t.hasLooseBVars then out := out.push t
    for a in t.getAppArgs do if a.isApp then todo := todo.push a
  return out

/-- Prove `a.toNat < B`, by the SAT route when `B` does not cover the word. -/
private def proveBound (a : Expr) (B : Nat) : TacticM (Option Expr) := do
  let tt := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  if B ≥ 2^32 then return some (mkApp3 (mkConst ``bound_all) a (mkNatLit B) tt)
  let goal ← mkEq (mkApp3 (mkConst ``BitVec.ult) (mkNatLit 32) a (bv32 B)) (mkConst ``Bool.true)
  let g ← mkFreshExprMVar goal
  let saved ← saveState
  try
    let rest ← Tactic.run g.mvarId! (Tactic.withoutRecover <| evalTactic (← `(tactic| bv_kernel)))
    if rest.isEmpty then
      return some (mkApp4 (mkConst ``bound_ult) a (mkNatLit B) tt (← instantiateMVars g))
    else saved.restore; return none
  catch e => saved.restore; trace[bv_kernel] "bound {B} not proved: {e.toMessageData}"; return none

/-- Equation turning one high product (shifted by `k`) into a division. -/
private def magicEq (a : Expr) (M k : Nat) : TacticM (Option Expr) := do
  if M == 0 || k ≥ 32 then return none
  let P := 2^(32+k)
  let d := (P + M - 1) / M
  if d < 2 || d ≥ 2^32 then return none
  let e := M*d - P
  let B := if e == 0 then 2^32 else min (2^32) (P / e)
  if B == 0 then return none
  let tt := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let some hb ← proveBound a B | return none
  let n := mkNatLit
  if k == 0 then return some (mkAppN (mkConst ``mulhu_div0) #[a, n M, n d, n B, tt, hb])
  return some (mkAppN (mkConst ``mulhu_div) #[a, n M, n d, n k, n B, tt, hb])

private def constArg? (e : Expr) : MetaM (Option (Expr × Nat × Bool)) := do
  let_expr mulhu x y := e | return none
  if let some n ← lit32? y then return some (x, n, false)
  if let some n ← lit32? x then return some (y, n, true)
  return none

/-- `fun z => t[z/e]`, by syntactic occurrence (unification would unfold literals). -/
private def abstractOcc (t e : Expr) : MetaM Expr := do
  withLocalDeclD `z (← inferType e) fun z => do
    mkLambdaFVars #[z] (t.replace fun s => if s == e then some z else none)

/-- Rewrite every occurrence of `e` in the target along `h : e = rhs`. -/
private def rewriteTarget (g : MVarId) (e rhs h : Expr) : MetaM (Option MVarId) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let mot ← abstractOcc t e
  let t' := mot.beta #[rhs]
  if t' == t then return none
  some <$> g.replaceTargetEq t' (← mkCongrArg mot (← mkExpectedTypeHint h (← mkEq e rhs)))

/-- Products of two non-constant 32-bit terms in `t`. -/
private def varProducts (t : Expr) : MetaM (Array (Expr × Expr × Expr)) := do
  let mut ps := #[]
  for e in occs t (·.isAppOfArity ``HMul.hMul 6) do
    let a := e.appFn!.appArg!; let b := e.appArg!
    if (← getBitVecValue? a).isSome || (← getBitVecValue? b).isSome then continue
    unless ← isDefEq (← inferType e) (mkApp (mkConst ``BitVec) (mkNatLit 32)) do continue
    ps := ps.push (e, a, b)
  return ps

/-- Signed range of a product: `|a| ≤ A` and `|b| ≤ B` give `|a*b| ≤ A*B`. -/
theorem mul_range (a b : BitVec 32) (A B : Nat) (h : Nat.ble (2 * (A * B) + 1) (2^32 - 1) = true)
    (hs : (Nat.ble (2 * A + 1) (2^32 - 1) && Nat.ble (2 * B + 1) (2^32 - 1)) = true)
    (ha : (a + BitVec.ofNat 32 A).ult (BitVec.ofNat 32 (2 * A + 1)) = true)
    (hb : (b + BitVec.ofNat 32 B).ult (BitVec.ofNat 32 (2 * B + 1)) = true) :
    (a * b + BitVec.ofNat 32 (A * B)).ult (BitVec.ofNat 32 (2 * (A * B) + 1)) = true := by
  simp only [Bool.and_eq_true, Nat.ble_eq] at h hs
  have lit : ∀ n : Nat, n ≤ 2^32 - 1 → (BitVec.ofNat 32 n).toNat = n := by intro n hn; simp; omega
  rw [BitVec.ult_eq_decide, decide_eq_true_eq, lit _ (by omega)] at ha hb ⊢
  have form : ∀ (x : BitVec 32) (N : Nat), x = BitVec.ofInt 32 (((x + BitVec.ofNat 32 N).toNat : Int) - N) := by
    intro x N
    rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.ofInt_neg, BitVec.ofInt_natCast, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]
  generalize hu : (a + BitVec.ofNat 32 A).toNat = u at ha
  generalize hv : (b + BitVec.ofNat 32 B).toNat = v at hb
  have ea := form a A; have eb := form b B
  rw [hu] at ea; rw [hv] at eb
  have hp : a * b + BitVec.ofNat 32 (A * B) =
      BitVec.ofInt 32 (((u : Int) - A) * ((v : Int) - B) + (A * B : Nat)) := by
    rw [BitVec.ofInt_add, BitVec.ofInt_mul, ← ea, ← eb, BitVec.ofInt_natCast]
  have r1 : -((A : Int) * B) ≤ ((u : Int) - A) * ((v : Int) - B) ∧
      ((u : Int) - A) * ((v : Int) - B) ≤ (A : Int) * B := by
    have hx : (((u : Int) - A) * ((v : Int) - B)).natAbs ≤ A * B := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
    have e : ((A * B : Nat) : Int) = (A : Int) * B := by simp
    omega
  have e : ((A * B : Nat) : Int) = (A : Int) * B := by simp
  obtain ⟨n, hn⟩ : ∃ n : Nat, ((u : Int) - A) * ((v : Int) - B) + (A * B : Nat) = n :=
    ⟨(((u : Int) - A) * ((v : Int) - B) + (A * B : Nat)).toNat, by omega⟩
  rw [hp, hn, BitVec.ofInt_natCast, lit n (by omega)]
  omega

/-- Run `bv_kernel` without expanding products; `none` if it fails. -/
private def tryProve (goal : Expr) : TacticM (Option Expr) := do
  let m ← mkFreshExprMVar goal
  let saved ← saveState
  try
    let rest ← Tactic.run m.mvarId! (Tactic.withoutRecover <| evalTactic (← `(tactic| set_option bv_kernel.expand false in bv_kernel)))
    if rest.isEmpty then return some (← instantiateMVars m) else saved.restore; return none
  catch _ => saved.restore; return none

/-- Smallest listed `A` with `|a| ≤ A`, with its proof. -/
private def signedBound (a : Expr) : TacticM (Option (Nat × Expr)) := do
  for A in [128, 256, 32768, 65536] do
    let sum ← mkAppM ``HAdd.hAdd #[a, bv32 A]
    let goal ← mkEq (mkApp3 (mkConst ``BitVec.ult) (mkNatLit 32) sum (bv32 (2*A+1))) (mkConst ``Bool.true)
    if let some h ← tryProve goal then return some (A, h)
  return none

/-- Make provably equal operands of products identical, put factors in one
    order and abstract each product. Slicing a product differently on the two
    sides then no longer matters. With `ranges`, keep the signed range of each. -/
private def products (ranges : Bool) : TacticM Unit := do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let ps ← g.withContext <| varProducts t
  if ps.isEmpty then throwError "bv_products: no variable product"
  let ops := ps.foldl (fun s (_, a, b) => (if s.contains a then s else s.push a) |> fun s => if s.contains b then s else s.push b) (#[] : Array Expr)
  let mut reps : Array Expr := #[]
  let mut g := g
  for o in ops do
    let mut hit := false
    for r in reps do
      let some h ← g.withContext do tryProve (← mkEq o r) | continue
      hit := true
      if let some g' ← rewriteTarget g o r h then g := g'
      break
    unless hit do reps := reps.push o
  -- one order of factors, then a fresh name for each product
  let ps ← g.withContext do varProducts (← instantiateMVars (← g.getType))
  for (e, a, b) in ps do
    if b.quickLt a then
      let rhs ← g.withContext <| mkAppM ``HMul.hMul #[b, a]
      if let some g' ← rewriteTarget g e rhs (mkApp3 (mkConst ``BitVec.mul_comm) (mkNatLit 32) a b) then g := g'
  let mut known := 0
  if ranges then
    let ps ← g.withContext do varProducts (← instantiateMVars (← g.getType))
    let tt := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
    for (_, a, b) in ps do
      let some (A, ha) ← g.withContext <| signedBound a | continue
      let some (B, hb) ← g.withContext <| signedBound b | continue
      if 2 * (A * B) + 1 > 2^32 - 1 then continue
      let h := mkAppN (mkConst ``mul_range) #[a, b, mkNatLit A, mkNatLit B, tt, tt, ha, hb]
      let ty ← g.withContext do
        let sum ← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[a, b], bv32 (A*B)]
        mkEq (mkApp3 (mkConst ``BitVec.ult) (mkNatLit 32) sum (bv32 (2*(A*B)+1))) (mkConst ``Bool.true)
      g ← g.assert `hrange ty h
      known := known + 1
    if known == 0 then throwError "bv_products: no range found"
  for _ in [0:16] do
    let ps ← g.withContext do varProducts (← instantiateMVars (← g.getType))
    let some (e, _, _) := ps.back? | break
    let (_, g') ← g.generalize #[{ expr := e, xName? := `p }]
    g := g'
  let (_, g') ← g.introNP known
  replaceMainGoal [g']

elab "bv_products" : tactic => products false
elab "bv_product_ranges" : tactic => products true

/-- `((x - t) >> 1 + t) >> k` with `t = mulhu x M`: divisor and equation. -/
private def magicAdd? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let_expr HShiftRight.hShiftRight _ _ _ _ s k := e | return none
  let some k ← lit32? k | return none
  let_expr HAdd.hAdd _ _ _ _ u v := s | return none
  let try' (h t : Expr) (swap : Bool) : MetaM (Option (Expr × Expr)) := do
    let_expr HShiftRight.hShiftRight _ _ _ _ dif one := h | return none
    unless (← lit32? one) == some 1 do return none
    let_expr HSub.hSub _ _ _ _ x t' := dif | return none
    let_expr mulhu a b := t | return none
    unless t' == t do return none
    let some M ← lit32? (if a == x then b else a) | return none
    unless a == x || b == x do return none
    let P := 2^(33+k)
    let d := (P + 2^32 + M - 1) / (2^32 + M)
    unless magicAddOk M d k do return none
    let tt := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
    let eq := mkAppN (mkConst ``mulhu_add_div) #[x, mkNatLit M, mkNatLit d, mkNatLit k, tt]
    let rhs := (← instantiateMVars (← inferType eq)).appArg!
    -- restate for the order of factors and summands found in the goal
    let bv := mkApp (mkConst ``BitVec) (mkNatLit 32)
    let eq ← if b == x && a != x then
        let q := mkApp2 (mkConst ``mulhu) x a
        let mot ← abstractOcc (← instantiateMVars (← inferType eq)) q
        mkEqMP (← mkCongrArg mot (mkApp2 (mkConst ``mulhu_comm) x a)) eq
      else pure eq
    let eq ← if swap then
        let c := mkApp3 (mkConst ``BitVec.add_comm) (mkNatLit 32) t h
        let f ← withLocalDeclD `z bv fun z => do mkLambdaFVars #[z] (← mkAppM ``HShiftRight.hShiftRight #[z, bv32 k])
        mkEqTrans (← mkCongrArg f c) eq
      else pure eq
    return some (rhs, eq)
  if let some r ← try' u v false then return some r
  try' v u true

elab "bv_magic" : tactic => do
  for _ in [0:8] do
    let g ← getMainGoal
    let step ← g.withContext do
      let t ← instantiateMVars (← g.getType)
      for e in occs t (·.isAppOf ``HShiftRight.hShiftRight) do
        let some (rhs, h) ← magicAdd? e | continue
        if let some g' ← rewriteTarget g e rhs h then return some g'
      return none
    let some g' := step | break
    replaceMainGoal [g']
  for _ in [0:8] do
    let g ← getMainGoal
    let more ← g.withContext do
      let t ← instantiateMVars (← g.getType)
      -- shifted products first, so that the full shift is used
      for e in occs t (·.isAppOf ``HShiftRight.hShiftRight) ++ occs t (·.isAppOf ``mulhu) do
        let (p, k) ← match_expr e with
          | HShiftRight.hShiftRight _ _ _ _ p k =>
            let some k ← lit32? k | continue
            pure (p, k)
          | _ => pure (e, 0)
        let some (a, M, swap) ← constArg? p | continue
        let some h ← magicEq a M k | continue
        let rhs := (← instantiateMVars (← inferType h)).appArg!
        -- `h` states the product with the constant on the right
        let h ← if swap then
            let c := mkApp2 (mkConst ``mulhu_comm) p.appFn!.appArg! p.appArg!
            if k == 0 then mkEqTrans c h
            else
              let f ← withLocalDeclD `z (mkApp (mkConst ``BitVec) (mkNatLit 32)) fun z => do
                mkLambdaFVars #[z] (e.replace fun s => if s == p then some z else none)
              mkEqTrans (← mkCongrArg f c) h
          else pure h
        let some g' ← rewriteTarget g e rhs h | continue
        replaceMainGoal [g']
        return true
      return false
    unless more do return

theorem magic_fact (a : BitVec 32) (M d k B : Nat) (ok : magicOk M d k B = true) (hB : Nat.blt B (2^32) = true) :
    (!(a.ult (BitVec.ofNat 32 B)) || (mulhu a (BitVec.ofNat 32 M) >>> BitVec.ofNat 32 k == a / BitVec.ofNat 32 d)) = true := by
  cases h : a.ult (BitVec.ofNat 32 B)
  · rfl
  · rw [mulhu_div a M d k B ok (bound_ult a B hB h)]; simp
theorem magic_fact0 (a : BitVec 32) (M d B : Nat) (ok : magicOk M d 0 B = true) (hB : Nat.blt B (2^32) = true) :
    (!(a.ult (BitVec.ofNat 32 B)) || (mulhu a (BitVec.ofNat 32 M) == a / BitVec.ofNat 32 d)) = true := by
  cases h : a.ult (BitVec.ofNat 32 B)
  · rfl
  · rw [mulhu_div0 a M d B ok (bound_ult a B hB h)]; simp

/-- State, without proving its bound, that a magic product is a division below
    that bound. The solver can then use the path condition of the product. -/
elab "bv_magic_facts" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let mut g := g
    let mut found := false
    let mut inner : Std.HashSet Expr := {}
    let tt := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
    for e in occs t (·.isAppOf ``HShiftRight.hShiftRight) ++ occs t (·.isAppOf ``mulhu) do
      let (p, k) ← match_expr e with
        | HShiftRight.hShiftRight _ _ _ _ p k =>
          let some k ← lit32? k | continue
          pure (p, k)
        | _ => pure (e, 0)
      let some (a, M, swap) ← constArg? p | continue
      if k == 0 && inner.contains p then continue
      inner := inner.insert p
      if M == 0 || k ≥ 32 then continue
      let P := 2^(32+k)
      let d := (P + M - 1) / M
      let ex := M*d - P
      if d < 2 || d ≥ 2^32 || ex == 0 then continue
      let B := min (2^32 - 1) (P / ex)
      if B == 0 then continue
      let n := mkNatLit
      let h := if k == 0 then mkAppN (mkConst ``magic_fact0) #[a, n M, n d, n B, tt, tt]
        else mkAppN (mkConst ``magic_fact) #[a, n M, n d, n k, n B, tt, tt]
      let ty := (← instantiateMVars (← inferType h))
      -- restate for a product written with the constant on the left
      let (ty, h) ← if swap then
          let q := mkApp2 (mkConst ``mulhu) a p.appFn!.appArg!
          let ty ← instantiateMVars ty
          let mot ← abstractOcc ty q
          let eq := mkApp2 (mkConst ``mulhu_comm) a p.appFn!.appArg!
          pure ((mkApp mot p).headBeta, ← mkEqMP (← mkCongrArg mot eq) h)
        else pure (ty, h)
      let (_, g') ← (← g.assert `hmagic ty h).intro1P
      g := g'
      found := true
    unless found do throwError "bv_magic_facts: no high product with a constant"
    replaceMainGoal [g]

/-- Remainder through quotient, for any divisor (zero included). -/
theorem umod_fact {w} (a d : BitVec w) : (a % d == a - a / d * d) = true := by
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  have hdm := Nat.div_add_mod a.toNat d.toNat
  have hlt := a.isLt
  have em : (a / d * d).toNat = d.toNat * (a.toNat / d.toNat) := by
    rw [BitVec.toNat_mul, BitVec.toNat_udiv, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_umod, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, em]; omega), em]; omega

elab "bv_div_facts" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let mut seen : Std.HashSet (Expr × Expr) := {}
    let mut g := g
    for e in occs t (fun e => (e.isAppOf ``HDiv.hDiv || e.isAppOf ``HMod.hMod) && e.getAppNumArgs == 6) do
      let a := e.appFn!.appArg!; let d := e.appArg!
      let some ⟨w, n⟩ ← getBitVecValue? d | do
        if seen.contains (a, d) then continue
        seen := seen.insert (a, d)
        let h ← mkAppM ``umod_fact #[a, d]
        let (_, g') ← (← g.assert `hmod (← instantiateMVars (← inferType h)) h).intro1P
        g := g'
        continue
      if n.toNat == 0 || n.toNat &&& (n.toNat - 1) == 0 || seen.contains (a, d) then continue
      seen := seen.insert (a, d)
      let m := BitVec.ofNat w ((2^w - 1) / n.toNat)
      let hd := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false)
      let bw := mkApp (mkConst ``BitVec) (toExpr w)
      let hm := mkApp2 (mkConst ``Eq.refl [1]) bw (toExpr m)
      let h := mkAppN (mkConst ``div_facts) #[toExpr w, a, toExpr n, toExpr m, hd, hm]
      let g' ← g.assert `hdiv (← inferType h) h
      let (_, g') ← g'.intro1P
      g := g'
    if seen.isEmpty then throwError "bv_div_facts: no division"
    replaceMainGoal [g]

theorem mul_neg_fact {w} (a b c d : BitVec w) :
    (!(a + c == 0#w && b == d) || (a * b + c * d == 0#w)) = true := by
  by_cases h1 : a + c = 0#w
  · by_cases h2 : b = d
    · subst h2
      have : a * b + c * b = 0#w := by rw [← BitVec.add_mul, h1, BitVec.zero_mul]
      simp [this]
    · simp [h2]
  · simp [h1]

theorem mul_bound_fact (a b : BitVec 32) (A B : Nat) (h : Nat.blt (A * B) (2^32) = true)
    (hA : (Nat.ble 1 A && Nat.ble 1 B) = true) :
    (!(a.ult (BitVec.ofNat 32 A) && b.ult (BitVec.ofNat 32 B)) ||
      (a * b).ult (BitVec.ofNat 32 (A * B))) = true := by
  have h := Nat.blt_eq.mp h
  simp only [Bool.and_eq_true, Nat.ble_eq] at hA
  have a1 : A ≤ A * B := Nat.le_mul_of_pos_right _ hA.2
  have b1 : B ≤ A * B := Nat.le_mul_of_pos_left _ hA.1
  have eA : (BitVec.ofNat 32 A).toNat = A := by simp; omega
  have eB : (BitVec.ofNat 32 B).toNat = B := by simp; omega
  have eP : (BitVec.ofNat 32 (A * B)).toNat = A * B := by simp; omega
  by_cases h1 : a.toNat < A
  · by_cases h2 : b.toNat < B
    · have : a.toNat * b.toNat < A * B := Nat.mul_lt_mul'' h1 h2
      have e : (a * b).toNat = a.toNat * b.toNat := by
        rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
      simp only [BitVec.ult_eq_decide, eP, e]; simp [this]
    · simp only [BitVec.ult_eq_decide, eB]; simp [h2]
  · simp only [BitVec.ult_eq_decide, eA]; simp [h1]

/-- State sign and range facts about products of two variable terms. -/
elab "bv_mul_facts" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let mut ps := #[]
    for e in occs t (fun e => e.isAppOfArity ``HMul.hMul 6) do
      let a := e.appFn!.appArg!; let b := e.appArg!
      if (← getBitVecValue? a).isSome || (← getBitVecValue? b).isSome then continue
      unless (← whnfR (← inferType e)).isAppOfArity ``BitVec 1 do continue
      unless (← whnfR (← inferType e)).appArg!.nat? == some 32 || (← isDefEq (← inferType e) (mkApp (mkConst ``BitVec) (mkNatLit 32))) do continue
      ps := ps.push (a, b)
    if ps.isEmpty then throwError "bv_mul_facts: no variable product"
    let tt := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
    let n := mkNatLit
    let mut facts := #[]
    for (a, b) in ps do
      for (i, j) in [(8, 8), (8, 9), (9, 8), (16, 15), (15, 16)] do
        facts := facts.push (mkAppN (mkConst ``mul_bound_fact) #[a, b, n (2^i), n (2^j), tt, tt])
    for i in [0:ps.size] do
      for j in [0:i] do
        let (a, b) := ps[i]!; let (c, d) := ps[j]!
        facts := facts.push (mkAppN (mkConst ``mul_neg_fact) #[n 32, a, b, c, d])
        facts := facts.push (mkAppN (mkConst ``mul_neg_fact) #[n 32, a, b, d, c])
    let mut g := g
    for f in facts do
      let (_, g') ← (← g.assert `hmul (← inferType f) f).intro1P
      g := g'
    replaceMainGoal [g]

/-- Fail unless the goal still divides by a constant. -/
elab "bv_has_div" : tactic => do
  let g ← getMainGoal
  g.withContext do
    for e in occs (← instantiateMVars (← g.getType)) (fun e =>
        (e.isAppOf ``HDiv.hDiv || e.isAppOf ``HMod.hMod) && e.getAppNumArgs == 6) do
      if (← getBitVecValue? e.appArg!).isSome then return
    throwError "no division by a constant"

theorem mulhu_def (x y : BitVec 32) :
    (x.zeroExtend 64 * y.zeroExtend 64).extractLsb' 32 32 = mulhu x y := rfl
theorem smtUDiv_ne {w} (x y : BitVec w) (h : (y == 0#w) = false) : x.smtUDiv y = x / y := by
  rw [BitVec.smtUDiv_eq]; simp at h; simp [h]
theorem shr_nat (x : BitVec 32) (k : Nat) (h : Nat.blt k (2^32) = true) : x >>> k = x >>> BitVec.ofNat 32 k := by
  show _ = x >>> (BitVec.ofNat 32 k).toNat
  have := Nat.blt_eq.mp h
  rw [show (BitVec.ofNat 32 k).toNat = k by simp; omega]

macro "bv_kernel_div_rest" : tactic => `(tactic| (
  (try simp only [BVK.mulhu] at *) <;> first
    | (bv_has_div; set_option maxHeartbeats 200000 in grind)
    | (bv_products; bv_kernel_core)
    | (bv_product_ranges; bv_kernel_core)
    | bv_kernel_core
    | (bv_div_facts; bv_kernel_core)
    | (bv_mul_facts; bv_kernel_core)))
theorem mulhu_lit (x y : BitVec 32) (n : Nat) (h : Nat.beq (x.toNat * y.toNat / 2^32) n = true) :
    mulhu x y = BitVec.ofNat 32 n := by
  have h := Nat.eq_of_beq_eq_true h
  apply BitVec.eq_of_toNat_eq
  have := (mulhu x y).isLt
  rw [mulhu_toNat] at this ⊢
  rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt this]

simproc reduceMulhu (mulhu _ _) := fun e => do
  let_expr mulhu x y := e | return .continue
  let some a ← lit32? x | return .continue
  let some b ← lit32? y | return .continue
  let n := a * b / 2^32
  let tt := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  return .done { expr := bv32 n, proof? := some (mkApp4 (mkConst ``mulhu_lit) x y (mkNatLit n) tt) }

/-- The branch-free absolute value `(x ^ s) - s` with `s = x >> 31`. -/
theorem xor_sign (x : BitVec 32) : x ^^^ x.sshiftRight' 31#32 =
    (bif x.slt 0#32 then -x else x) + x.sshiftRight' 31#32 := by bv_kernel
theorem xor_sign' (x : BitVec 32) : x.sshiftRight' 31#32 ^^^ x =
    (bif x.slt 0#32 then -x else x) + x.sshiftRight' 31#32 := by bv_kernel

/-- Fold constants, so that divisors and magic numbers become literals. -/
macro "bv_fold" : tactic => `(tactic| (
  (try simp (disch := decide) only [BVK.smtUDiv_ne, BVK.reduceMulhu, BVK.xor_sign, BVK.xor_sign', BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceAnd,
    BitVec.reduceXOr, BitVec.reduceShiftLeft, BitVec.reduceOfNat, BitVec.ofNat_eq_ofNat, BitVec.reduceMul])))

/-- Prepare constant divisions, then decide with `bv_kernel`. Each step may
    already close the goal, hence `<;>`. -/
macro "bv_kernel_div" : tactic => `(tactic| (
  bv_kernel_shifts <;> bv_fold <;> bv_linear <;> bv_magic <;> first
    | (bv_magic_facts; bv_kernel_core)
    | (bv_magic_facts; bv_div_facts; bv_kernel_core)
    | bv_kernel_div_rest))

end BVK
