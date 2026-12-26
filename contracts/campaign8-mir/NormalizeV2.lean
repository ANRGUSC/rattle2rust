import MirV2

/-! Normalization is correct for every program and every input. -/
namespace Campaign8.Mir

theorem ofInt_toNat {w} (x : BitVec w) : BitVec.ofInt w (x.toNat : Int) = x := by
  simp

theorem ofInt_num {w} (s : Bool) (x : BitVec w) : BitVec.ofInt w (num s x) = x := by
  cases s
  · exact ofInt_toNat x
  · simp [num]

theorem ofInt_natCast {w} (n : Nat) : BitVec.ofInt w (n : Int) = BitVec.ofNat w n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

theorem fits_false (w : Nat) (n : Nat) : fits false w n = decide (n < 2 ^ w) := by
  simp only [fits, Bool.false_eq_true, ite_false]
  congr 1; apply propext; constructor <;> intro h <;> omega

theorem fits_false_neg (w : Nat) (n : Int) (h : n < 0) : fits false w n = false := by
  simp only [fits, Bool.false_eq_true, ite_false, decide_eq_false_iff_not]; omega

theorem add_mod_ofInt {w} (s : Bool) (a b : BitVec w) :
    BitVec.ofInt w (num s a + num s b) = a + b := by
  rw [BitVec.ofInt_add, ofInt_num, ofInt_num]
theorem mul_mod_ofInt {w} (s : Bool) (a b : BitVec w) :
    BitVec.ofInt w (num s a * num s b) = a * b := by
  rw [BitVec.ofInt_mul, ofInt_num, ofInt_num]
theorem sub_mod_ofInt {w} (s : Bool) (a b : BitVec w) :
    BitVec.ofInt w (num s a - num s b) = a - b := by
  have h : BitVec.ofInt w (num s a - num s b) + b = a := by
    conv => lhs; rhs; rw [← ofInt_num s b]
    rw [← BitVec.ofInt_add, Int.sub_add_cancel, ofInt_num]
  exact (BitVec.eq_sub_iff_add_eq).mpr h

theorem addOk {w} (a b : BitVec w) :
    fits false w (num false a + num false b) = !a.uaddOverflow b := by
  simp only [num, Bool.false_eq_true, ite_false]
  rw [← Int.natCast_add, fits_false]
  simp only [BitVec.uaddOverflow]
  by_cases h : a.toNat + b.toNat < 2 ^ w <;> simp [h] <;> omega
theorem mulOk {w} (a b : BitVec w) :
    fits false w (num false a * num false b) = !a.umulOverflow b := by
  simp only [num, Bool.false_eq_true, ite_false]
  rw [← Int.natCast_mul, fits_false]
  simp only [BitVec.umulOverflow]
  by_cases h : a.toNat * b.toNat < 2 ^ w <;> simp [h] <;> omega
theorem subOk {w} (a b : BitVec w) :
    fits false w (num false a - num false b) = !a.usubOverflow b := by
  have := a.isLt
  simp only [num, Bool.false_eq_true, ite_false, fits, BitVec.usubOverflow]
  have hb : ((2 ^ w : Nat) : Int) = 2 ^ w := by simp
  by_cases h : a.toNat < b.toNat <;> simp [h] <;> omega

theorem num_false {w} (a : BitVec w) : num false a = (a.toNat : Int) := by simp [num]
theorem num_true {w} (a : BitVec w) : num true a = a.toInt := by simp [num]

theorem num_inj {w} (s : Bool) (a b : BitVec w) : (num s a = num s b) ↔ a = b :=
  ⟨fun h => by rw [← ofInt_num s a, h, ofInt_num], fun h => by rw [h]⟩

theorem ult_num {w} (a b : BitVec w) : a.ult b = decide (num false a < num false b) := by
  simp [BitVec.ult, num]
theorem ule_num {w} (a b : BitVec w) : a.ule b = decide (num false a ≤ num false b) := by
  simp [BitVec.ule, num]
theorem slt_num {w} (a b : BitVec w) : a.slt b = decide (num true a < num true b) := by
  simp [BitVec.slt, num]
theorem sle_num {w} (a b : BitVec w) : a.sle b = decide (num true a ≤ num true b) := by
  simp [BitVec.sle, num]

theorem zero_iff {w} (b : BitVec w) : num false b = 0 ↔ b = 0#w := by
  rw [num_false]
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq; simpa using h
  · intro h; simp [h]

theorem div_eq {w} (a b : BitVec w) (m : Mode) :
    result m false w ((num false a).tdiv (num false b)) = some (a / b) := by
  have e : (num false a).tdiv (num false b) = ((a.toNat / b.toNat : Nat) : Int) := by
    rw [num_false, num_false]; rfl
  have hl : a.toNat / b.toNat < 2 ^ w := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt
  have ev : BitVec.ofInt w ((a.toNat / b.toNat : Nat) : Int) = a / b := by
    apply BitVec.eq_of_toNat_eq
    rw [ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_udiv, Nat.mod_eq_of_lt hl]
  rw [e]
  cases m <;> simp only [result, fits_false, hl, decide_true, ite_true, ev]

theorem rem_eq {w} (a b : BitVec w) :
    BitVec.ofInt w ((num false a).tmod (num false b)) = a % b := by
  have e : (num false a).tmod (num false b) = ((a.toNat % b.toNat : Nat) : Int) := by
    rw [num_false, num_false]; rfl
  rw [e, ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_umod]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.isLt)

theorem allOnes_eq (w : Nat) : BitVec.ofInt w (((2 ^ w : Nat) : Int) - 1) = BitVec.allOnes w := by
  have : (((2 ^ w : Nat) : Int) - 1) = ((2 ^ w - 1 : Nat) : Int) := by
    have := Nat.two_pow_pos w; omega
  rw [this, ofInt_natCast]; apply BitVec.eq_of_toNat_eq; simp

theorem opt_bif {α} (b : Bool) (v : α) :
    (if b = true then some v else none) = bif b then some v else none := by cases b <;> rfl

theorem symBin_correct {s w} (op : Bin) (a b : TE (.int s w)) (x : Sym (.int s w))
    (h : symBin op a b = some x) (ρ : Inputs) :
    op.run s (a.eval ρ) (b.eval ρ) = x.run ρ := by
  have nn : ∀ x y : BitVec w, ¬ (num false x + num false y < 0) := by
    intro x y; rw [num_false, num_false]; omega
  have nm : ∀ x y : BitVec w, ¬ (num false x * num false y < 0) := by
    intro x y; rw [num_false, num_false, ← Int.natCast_mul]; omega
  have dv : ∀ (m : Mode) (x y : BitVec w), (if num false y = 0 then none else
      result m false w ((num false x).tdiv (num false y))) =
      bif !(y == 0#w) then some (x / y) else none := by
    intro m x y
    by_cases hz : y = 0#w
    · simp [hz, num_false]
    · rw [ite_eq_right (fun q => hz ((zero_iff _).mp q)), div_eq]; simp [hz]
  have rm : ∀ (m : Mode) (x y : BitVec w), (if num false y = 0 then none else
      (result m false w ((num false x).tdiv (num false y))).map
        fun _ => BitVec.ofInt w ((num false x).tmod (num false y))) =
      bif !(y == 0#w) then some (x % y) else none := by
    intro m x y
    by_cases hz : y = 0#w
    · simp [hz, num_false]
    · rw [ite_eq_right (fun q => hz ((zero_iff _).mp q)), div_eq, rem_eq]; simp [hz]
  have ss : ∀ x y : BitVec w, result .saturating false w (num false x - num false y) =
      some (bif x.ult y then 0#w else x - y) := by
    intro x y
    rw [result, subOk, sub_mod_ofInt, ult_num]
    simp only [BitVec.usubOverflow, num_false, Int.ofNat_lt]
    by_cases hl : x.toNat < y.toNat
    · have : ((x.toNat : Int) - (y.toNat : Int)) < 0 := by omega
      simp [hl, this]
    · simp [hl]
  have mm : ∀ (c : Prop) [Decidable c] (x y : BitVec w), (if c then x else y) = bif decide c then x else y := by
    intro c _ x y; by_cases hc : c <;> simp [hc]
  cases op
  case add m =>
    cases m <;> cases s <;> simp only [symBin, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      simp only [Bin.run, Sym.run, mkBin_eval, mkCmp_eval, mkIte_eval, TBin.run, TCmp.run, TE.eval,
        Bool.cond_true, result, addOk, add_mod_ofInt, opt_bif]
    simp only [nn, ite_false, Bool.false_eq_true, allOnes_eq]
    cases BitVec.uaddOverflow (a.eval ρ) (b.eval ρ) <;> rfl
  case mul m =>
    cases m <;> cases s <;> simp only [symBin, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      simp only [Bin.run, Sym.run, mkBin_eval, mkCmp_eval, mkIte_eval, TBin.run, TCmp.run, TE.eval,
        Bool.cond_true, result, mulOk, mul_mod_ofInt, opt_bif]
    simp only [nm, ite_false, Bool.false_eq_true, allOnes_eq]
    cases BitVec.umulOverflow (a.eval ρ) (b.eval ρ) <;> rfl
  case sub m =>
    cases m <;> cases s <;> simp only [symBin, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      simp only [Bin.run, Sym.run, mkBin_eval, mkCmp_eval, mkIte_eval, TBin.run, TCmp.run, TE.eval,
        Bool.cond_true, ss] <;>
      simp only [result, subOk, sub_mod_ofInt, opt_bif]
  case div m =>
    cases s <;> simp only [symBin, Option.some.injEq, reduceCtorEq] at h <;> subst h
    simp only [Bin.run, Sym.run, mkBin_eval, mkCmp_eval, mkNotF_eval, TBin.run, TCmp.run, TE.eval, dv]
  case rem m =>
    cases s <;> simp only [symBin, Option.some.injEq, reduceCtorEq] at h <;> subst h
    simp only [Bin.run, Sym.run, mkBin_eval, mkCmp_eval, mkNotF_eval, TBin.run, TCmp.run, TE.eval, rm]
  case min | max =>
    cases s <;> simp only [symBin, Option.some.injEq] at h <;> subst h <;>
      simp only [Bin.run, Sym.run, mkCmp_eval, mkIte_eval, TCmp.run, TE.eval, Bool.cond_true, mm,
        ult_num, slt_num]
  all_goals
    simp only [symBin, Option.some.injEq] at h
    subst h
    simp only [Bin.run, Sym.run, mkBin_eval, TBin.run, TE.eval, Bool.cond_true]

theorem symCmp_correct {s w} (op : Cmp) (a b : TE (.int s w)) (ρ : Inputs) :
    (symCmp op a b).eval ρ = op.run s (a.eval ρ) (b.eval ρ) := by
  have he : ∀ x y : BitVec w, (x == y) = decide (num s x = num s y) := by
    intro x y; rw [Bool.eq_iff_iff]; simp [num_inj]
  cases op <;> cases s <;>
    simp [symCmp, mkCmp_eval, mkNotF_eval, TCmp.run, Cmp.run, he, ult_num, ule_num, slt_num, sle_num]

theorem symShift_correct {s w s' w'} (op : Sh) (strict : Bool) (a : TE (.int s w))
    (b : TE (.int s' w')) (ρ : Inputs) :
    op.run strict s s' (a.eval ρ) (b.eval ρ) = (symShift op strict a b).run ρ := by
  cases op <;> cases strict <;> cases s <;>
    simp only [Sh.run, symShift, Sym.run, mkShift_eval, mkAmountOk_eval, TShift.run, TE.eval, yes,
      ite_true, ite_false, Bool.false_and, Bool.true_and, Bool.cond_true, Bool.false_eq_true] <;>
    first | rfl | (cases decide (0 ≤ num s' (b.eval ρ) ∧ num s' (b.eval ρ) < (w : Int)) <;> rfl)

def Agree (σ : Sub) (env : Env) (ρ : Inputs) : Prop :=
  ∀ t n e, σ t n = some e → env t n = some (e.eval ρ)

theorem Operand.sym_correct {t} (a : Operand t) (σ env ρ) (h : Agree σ env ρ) (e : TE t)
    (he : a.sym σ = some e) : a.eval env = some (e.eval ρ) := by
  cases a with
  | copy n => exact h t n e he
  | const v => simp [Operand.sym] at he; subst he; rfl

theorem Rvalue.sym_correct {t} (a : Rvalue t) (σ env ρ) (h : Agree σ env ρ) (x : Sym t)
    (hx : a.sym σ = some x) : a.eval env = x.run ρ := by
  have O := fun {t} (a : Operand t) (e) he => Operand.sym_correct a σ env ρ h e he
  cases a with
  | use a =>
    cases ha : a.sym σ with
    | none => simp [Rvalue.sym, ha] at hx
    | some e =>
      simp [Rvalue.sym, ha] at hx; subst hx
      simp [Rvalue.eval, O a e ha, Sym.run, TE.eval]
  | not a | notFlag a =>
    cases ha : a.sym σ with
    | none => simp [Rvalue.sym, ha] at hx
    | some e =>
      simp [Rvalue.sym, ha] at hx; subst hx
      simp [Rvalue.eval, O a e ha, Sym.run, TE.eval, mkNotF_eval]
  | neg a => simp [Rvalue.sym] at hx
  | castFlag a =>
    rename_i s w
    cases ha : a.sym σ with
    | none => simp [Rvalue.sym, ha] at hx
    | some e =>
      simp only [Rvalue.sym, ha] at hx
      split at hx
      · rename_i hf
        simp only [Bool.and_eq_true] at hf
        simp at hx; subst hx
        simp only [Rvalue.eval, O a e ha, Sym.run, TE.eval, mkIte_eval, Bool.cond_true, Option.bind_eq_bind, Option.bind_some]
        cases e.eval ρ <;> simp [result, hf.1, hf.2]
      · simp at hx
  | cast m a =>
    cases ha : a.sym σ with
    | none => simp [Rvalue.sym, ha] at hx
    | some e =>
      simp only [Rvalue.sym, ha, Option.bind_eq_bind, Option.bind_some] at hx
      injection hx with hx
      subst hx
      simp only [Rvalue.eval, O a e ha, Option.bind_eq_bind, Option.bind_some]
      cases m <;> simp only [result, Sym.run, TE.eval, Bool.cond_true]
      rename_i s w s' w'
      cases fits s' w' (num s (e.eval ρ)) <;> rfl
  | bin op a b | shift op strict a b | cmp op a b | cmpFlag op a b | bool op a b =>
    cases ha : a.sym σ with
    | none => simp [Rvalue.sym, ha] at hx
    | some e =>
      cases hb : b.sym σ with
      | none => simp [Rvalue.sym, ha, hb] at hx
      | some f =>
        simp only [Rvalue.sym, ha, hb, Option.bind_eq_bind, Option.bind_some] at hx
        simp only [Rvalue.eval, O a e ha, O b f hb, Option.bind_eq_bind, Option.bind_some]
        first
        | exact symBin_correct op e f x hx ρ
        | (injection hx with hx; subst hx; exact symShift_correct op strict e f ρ)
        | (injection hx with hx; subst hx
           simp only [Sym.run, TE.eval, Bool.cond_true, symCmp_correct]; rfl)
        | (injection hx with hx; subst hx
           cases op <;> simp only [Sym.run, TE.eval, Bool.cond_true, mkIte_eval, mkNotF_eval, mkAnd_eval,
             Cmp.runFlag, BoolOp.run] <;>
             cases e.eval ρ <;> cases f.eval ρ <;> rfl)

theorem agree_update {t} (σ env ρ) (h : Agree σ env ρ) (dst : Nat) (e : TE t) :
    Agree (update σ t dst (some e)) (update env t dst (some (e.eval ρ))) ρ := by
  intro s n f hf
  unfold update at hf ⊢
  by_cases hs : s = t
  · subst hs
    by_cases hn : n = dst
    · simp [hn] at hf ⊢; rw [hf]
    · simp [hn] at hf ⊢; exact h s n f hf
  · simp [hs] at hf ⊢; exact h s n f hf

def evalSArgs (ρ : Inputs) (args : List SArg) : List Arg := args.map fun a => ⟨a.1, a.2.eval ρ⟩

theorem symArgs_correct (args) (σ env ρ) (h : Agree σ env ρ) (vs : List SArg)
    (hv : symArgs σ args = some vs) : evalArgs env args = some (evalSArgs ρ vs) := by
  induction args generalizing vs with
  | nil => simp [symArgs] at hv; subst hv; rfl
  | cons a rest ih =>
    obtain ⟨t, a⟩ := a
    cases ha : a.sym σ with
    | none => simp [symArgs, ha] at hv
    | some e =>
      cases hr : symArgs σ rest with
      | none => simp [symArgs, ha, hr] at hv
      | some es =>
        simp [symArgs, ha, hr] at hv; subst hv
        simp [evalArgs, Operand.sym_correct a σ env ρ h e ha, ih es hr, evalSArgs]

def CallsAgree (κ : SymCalls) (ι : Calls) (ρ : Inputs) : Prop :=
  ∀ n t args x, κ n t args = some x → ι n t (evalSArgs ρ args) = x.run ρ

theorem Sym.after_run {t r} (x : Sym t) (y : Sym r) (ρ) :
    (x.after y).run ρ = (x.run ρ).bind fun _ => y.run ρ := by
  simp only [Sym.after, Sym.run, mkAnd_eval]
  cases x.ok.eval ρ <;> rfl

theorem symBranch_correct {r} (c : TE .flag) (a b : Option (Sym r)) (x : Sym r) (ρ)
    (h : symBranch c a b = some x) :
    (c.eval ρ = true ∧ ∃ y, a = some y ∧ x.run ρ = y.run ρ) ∨
    (c.eval ρ = false ∧ ∃ y, b = some y ∧ x.run ρ = y.run ρ) := by
  unfold symBranch at h
  split at h
  · exact .inl ⟨rfl, x, h, rfl⟩
  · exact .inr ⟨rfl, x, h, rfl⟩
  · cases ha : a with
    | none => simp [ha] at h
    | some y =>
      cases hb : b with
      | none => simp [ha, hb] at h
      | some z =>
        simp [ha, hb] at h
        subst h
        cases hc : c.eval ρ
        · exact .inr ⟨rfl, z, rfl, by simp [Sym.run, mkIteOk_eval, mkIte_eval, hc]⟩
        · exact .inl ⟨rfl, y, rfl, by simp [Sym.run, mkIteOk_eval, mkIte_eval, hc]⟩

theorem keyTest_correct {s w} (x : TE (.int s w)) (keys : List Nat) (ρ) :
    (keyTest x keys).eval ρ = keys.contains (BitVec.toNat (x.eval ρ)) := by
  induction keys with
  | nil => rfl
  | cons k rest ih =>
    have hl := (show BitVec w from x.eval ρ).isLt
    unfold keyTest
    split
    · rename_i hk
      rw [mkIte_eval, mkCmp_eval, ih]
      simp only [TE.eval, TCmp.run, List.contains_cons]
      have : ((x.eval ρ : BitVec w) == BitVec.ofNat w k) = (BitVec.toNat (x.eval ρ) == k) := by
        rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
        constructor
        · intro h; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
        · intro h; apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
      rw [this]
      cases BitVec.toNat (x.eval ρ) == k <;> rfl
    · rename_i hk
      rw [ih, List.contains_cons]
      have : (BitVec.toNat (x.eval ρ) == k) = false := by
        simp only [beq_eq_false_iff_ne]
        exact fun q => hk (q ▸ hl)
      rw [this]; rfl

/-- What a flow gives to the rest of the function. -/
def Flow.finish {r} (k : Env → Option (Val r)) (exits : Nat → Env → Option (Val r)) :
    Flow r → Option (Val r)
  | .next env => k env
  | .exit d env => exits d env
  | .ret v => some v

def ContAgree {r} (k : Cont r) (c : Env → Option (Val r)) (ρ : Inputs) : Prop :=
  ∀ σ env x, Agree σ env ρ → k σ = some x → c env = x.run ρ

theorem Stmt.sym_correct {r} (st : Stmt r) (κ ι ρ) (hc : CallsAgree κ ι ρ) (σ env)
    (h : Agree σ env ρ) (k : Cont r) (exits : Nat → Cont r) (ck : Env → Option (Val r))
    (cx : Nat → Env → Option (Val r)) (hk : ContAgree k ck ρ) (hx : ∀ d, ContAgree (exits d) (cx d) ρ)
    (x : Sym r) (hs : st.sym κ σ k exits = some x) :
    (st.exec ι env).bind (Flow.finish ck cx) = x.run ρ := by
  induction st generalizing σ env k exits ck cx x with
  | skip => exact hk σ env x h hs
  | exit d => exact hx d σ env x h hs
  | ret e =>
    cases he : e.sym σ with
    | none => simp [Stmt.sym, he] at hs
    | some v =>
      simp [Stmt.sym, he] at hs; subst hs
      simp [Stmt.exec, Operand.sym_correct e σ env ρ h v he, Flow.finish, Sym.run, TE.eval]
  | assign dst e =>
    cases he : e.sym σ with
    | none => simp [Stmt.sym, he] at hs
    | some v =>
      cases hr : k (update σ _ dst (some v.val)) with
      | none => simp [Stmt.sym, he, hr] at hs
      | some y =>
        simp [Stmt.sym, he, hr] at hs; subst hs
        rw [Sym.after_run]
        simp only [Stmt.exec, Rvalue.sym_correct e σ env ρ h v he, Sym.run]
        cases v.ok.eval ρ with
        | false => rfl
        | true =>
          simp only [Bool.cond_true, Option.bind_eq_bind, Option.bind_some, Flow.finish]
          exact hk _ _ y (agree_update σ env ρ h dst v.val) hr
  | call dst f args =>
    rename_i t
    cases ha : symArgs σ args with
    | none => simp [Stmt.sym, ha] at hs
    | some vs =>
      cases he : κ f t vs with
      | none => simp [Stmt.sym, ha, he] at hs
      | some v =>
        cases hr : k (update σ t dst (some v.val)) with
        | none => simp [Stmt.sym, ha, he, hr] at hs
        | some y =>
          simp [Stmt.sym, ha, he, hr] at hs; subst hs
          rw [Sym.after_run]
          simp only [Stmt.exec, symArgs_correct args σ env ρ h vs ha, Option.bind_eq_bind,
            Option.bind_some, hc f t vs v he, Sym.run]
          cases v.ok.eval ρ with
          | false => rfl
          | true =>
            simp only [Bool.cond_true, Option.bind_some, Flow.finish]
            exact hk _ _ y (agree_update σ env ρ h dst v.val) hr
  | seq a b iha ihb =>
    have := iha σ env h (fun σ' => b.sym κ σ' k exits) exits
      (fun env' => (b.exec ι env').bind (Flow.finish ck cx)) cx
      (fun σ' env' y h' hy => ihb σ' env' h' k exits ck cx hk hx y hy) hx x hs
    rw [← this, Stmt.exec]
    cases a.exec ι env with
    | none => rfl
    | some f => cases f <;> rfl
  | cond p a b iha ihb =>
    cases hp : p.sym σ with
    | none => simp [Stmt.sym, hp] at hs
    | some c =>
      simp only [Stmt.sym, hp, Option.bind_eq_bind, Option.bind_some] at hs
      simp only [Stmt.exec, Operand.sym_correct p σ env ρ h c hp, Option.bind_eq_bind, Option.bind_some]
      rcases symBranch_correct _ _ _ x ρ hs with ⟨hv, y, hy, e⟩ | ⟨hv, y, hy, e⟩ <;>
        rw [e] <;> simp only [hv, ite_true, ite_false, Bool.false_eq_true]
      · exact iha σ env h k exits ck cx hk hx y hy
      · exact ihb σ env h k exits ck cx hk hx y hy
  | testKeys p keys a b iha ihb =>
    cases hp : p.sym σ with
    | none => simp [Stmt.sym, hp] at hs
    | some c =>
      simp only [Stmt.sym, hp, Option.bind_eq_bind, Option.bind_some] at hs
      simp only [Stmt.exec, Operand.sym_correct p σ env ρ h c hp, Option.bind_eq_bind, Option.bind_some]
      rcases symBranch_correct _ _ _ x ρ hs with ⟨hv, y, hy, e⟩ | ⟨hv, y, hy, e⟩ <;>
        rw [e] <;> rw [keyTest_correct] at hv <;> simp only [hv, ite_true, ite_false, Bool.false_eq_true]
      · exact iha σ env h k exits ck cx hk hx y hy
      · exact ihb σ env h k exits ck cx hk hx y hy
  | block body ih =>
    have := ih σ env h k (pushExit k exits) ck (fun d => match d with | 0 => ck | d+1 => cx d) hk
      (fun d => by cases d with | zero => exact hk | succ d => exact hx d) x hs
    rw [← this, Stmt.exec]
    cases body.exec ι env with
    | none => rfl
    | some f =>
      cases f with
      | next | ret => rfl
      | exit d env' => cases d <;> rfl

theorem argSub_agree (args : List SArg) (ρ) : Agree (argSub args) (argEnv (evalSArgs ρ args)) ρ := by
  intro t n e he
  unfold argSub at he
  unfold argEnv evalSArgs
  rw [List.getElem?_map]
  cases ha : args[n]? with
  | none => simp [ha] at he
  | some a =>
    obtain ⟨s, a⟩ := a
    simp only [ha] at he
    simp only [Option.map_some]
    by_cases hs : s = t
    · subst hs; simp at he ⊢; rw [he]
    · simp [hs] at he

theorem Fn.sym_correct (f : Fn) (κ ι ρ) (hc : CallsAgree κ ι ρ) (t) (args : List SArg) (x : Sym t)
    (hs : f.sym κ t args = some x) : f.run ι t (evalSArgs ρ args) = x.run ρ := by
  unfold Fn.sym at hs
  unfold Fn.run
  have hm : (evalSArgs ρ args).map (·.1) = args.map (·.1) := by simp [evalSArgs]
  rw [hm]
  split at hs
  · rename_i hp
    rw [ite_eq_left hp]
    split at hs
    · rename_i ht
      subst ht
      simp only [dite_true]
      have := Stmt.sym_correct f.body κ ι ρ hc _ _ (argSub_agree args ρ) (fun _ => none) (fun _ _ => none)
        (fun _ => none) (fun _ _ => none) (fun _ _ _ _ h => by simp at h) (fun _ _ _ _ _ h => by simp at h) x hs
      rw [← this]
      congr 1
      funext fl; cases fl <;> rfl
    · simp at hs
  · simp at hs

theorem symCallsOf_correct (p : List Fn) (ρ) : CallsAgree (symCallsOf p) (callsOf p) ρ := by
  induction p with
  | nil => intro n t args x h; simp [symCallsOf] at h
  | cons f rest ih =>
    intro n t args x h
    unfold symCallsOf at h
    unfold callsOf
    split at h
    · rename_i hn; rw [ite_eq_left hn]; exact Fn.sym_correct f _ _ ρ ih t args x h
    · rename_i hn; rw [ite_eq_right hn]; exact ih n t args x h

/-- The normal form has exactly the faults and the value of the structured
program, for all inputs. -/
theorem normalize_correct (p : List Fn) (params : List Ty) (t : Ty) (x : Sym t)
    (h : normalize p params t = some x) (ρ : Inputs) :
    runProgram p t (evalSArgs ρ (inputArgs params)) = x.run ρ :=
  symCallsOf_correct p ρ _ t _ x h

/-! Controls: every fault stays a fault, even in a dead assignment. -/

def one (params : List Ty) (body : Stmt u32) : List Fn := [⟨params, u32, body⟩]
def c32 (n : Nat) : Operand u32 := .const (BitVec.ofNat 32 n)
def dead (e : Rvalue u32) : List Fn :=
  one [] (.seq (.assign (t := u32) 0 e) (.ret (c32 7)))
example : runProgram (dead (.bin (.add .strict) (c32 0xffffffff) (c32 1))) u32 [] = none := by decide
example : runProgram (dead (.bin (.add .wrapping) (c32 0xffffffff) (c32 1))) u32 [] = some 7#32 := by decide
example : runProgram (dead (.bin (.div .strict) (c32 1) (c32 0))) u32 [] = none := by decide
example : runProgram (dead (.bin (.div .wrapping) (c32 1) (c32 0))) u32 [] = none := by decide
example : runProgram (dead (.shift .shl true (c32 1) (c32 32))) u32 [] = none := by decide
example : runProgram (dead (.shift .shr true (c32 1) (.const (t := .int true 32) (-1)))) u32 [] = none := by decide
example : runProgram (dead (.shift .shl false (c32 1) (c32 33))) u32 [] = some 7#32 := by decide
-- An unassigned local, a missing callee and a body without a return are faults and are not normalized.
example : runProgram (dead (.use (.copy 5))) u32 [] = none := by decide
example : (normalize (dead (.use (.copy 5))) [] u32).isNone := by decide
example : runProgram (one [] (.call (t := u32) 0 0 [])) u32 [] = none := by decide
example : (normalize (one [] (.call (t := u32) 0 0 [])) [] u32).isNone := by decide
example : (normalize (one [] .skip) [] u32).isNone := by decide

#print axioms normalize_correct
end Campaign8.Mir
