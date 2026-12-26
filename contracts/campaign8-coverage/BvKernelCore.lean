import Std.Tactic.BVDecide

/-! Kernel-only bit-blasting for `BVLogicalExpr` goals.

The functions here are run by Lean's kernel, never by compiled code: they are
in continuation-passing style over raw recursors and `Nat` primitives so that
every state is forced as it is produced. `unsat_of_check` turns the kernel's
own evaluation of the blaster plus a refutation of the selected clauses into
`BVLogicalExpr.Unsat`. No axiom beyond the three standard ones is used. -/
namespace BVK
open Std.Tactic.BVDecide

/-! ## Recursors that both the compiler and the kernel can run -/
def lrecImpl {A R : Type} (z : R) (f : A → List A → R → R) : List A → R
  | [] => z
  | a :: as => f a as (lrecImpl z f as)
@[implemented_by lrecImpl]
def lrec {A R : Type} (z : R) (f : A → List A → R → R) (xs : List A) : R :=
  List.rec z f xs
@[simp] theorem lrec_nil {A R} (z : R) (f : A → List A → R → R) : lrec z f [] = z := rfl
@[simp] theorem lrec_cons {A R} (z : R) (f : A → List A → R → R) (a as) :
    lrec z f (a :: as) = f a as (lrec z f as) := rfl

def nrecImpl {R : Type} (z : R) (f : Nat → R → R) : Nat → R
  | 0 => z
  | n+1 => f n (nrecImpl z f n)
@[implemented_by nrecImpl]
def nrec {R : Type} (z : R) (f : Nat → R → R) (n : Nat) : R := Nat.rec z f n
@[simp] theorem nrec_zero {R} (z : R) (f : Nat → R → R) : nrec z f 0 = z := rfl
@[simp] theorem nrec_succ {R} (z : R) (f : Nat → R → R) (n) :
    nrec z f (n+1) = f n (nrec z f n) := rfl

/-- Force a number before passing it on. -/
def force {R : Type} (n : Nat) (k : Nat → R) : R := Nat.casesOn n (k 0) (fun m => k (Nat.succ m))
@[simp] theorem force_eq {R} (n) (k : Nat → R) : force n k = k n := by cases n <;> rfl

/-! ## Literals, clauses and states
Literal `2v` is variable `v`, `2v+1` its negation. Variable 0 is true. -/
def neg (l : Nat) : Nat := Nat.xor l 1

structure Ent where
  tag : Nat
  xs : List Nat
  ys : List Nat
  zs : List Nat

structure St where
  n : Nat
  cs : List (List (List Nat))
  tb : List Ent

def ev (α : Nat → Bool) (l : Nat) : Bool := α (l/2) ^^ (l % 2 == 1)

/-- Clause truth as the implication "not all literals are false". -/
def Cl (α : Nat → Bool) : List Nat → Prop
  | [] => False
  | l :: ls => α (Nat.div l 2) = Nat.beq (Nat.mod l 2) 1 → Cl α ls

theorem neg_div (l) : neg l / 2 = l / 2 := by
  show (l ^^^ 1) / 2 = _
  rw [Nat.xor_div_two]; simp
theorem neg_mod (l) : neg l % 2 = 1 - l % 2 := by
  show (l ^^^ 1) % 2 = _
  have h : (l ^^^ 1).testBit 0 = (l.testBit 0 ^^ Nat.testBit 1 0) := Nat.testBit_xor ..
  rw [Nat.testBit_zero, Nat.testBit_zero] at h
  rcases Nat.mod_two_eq_zero_or_one l with e | e <;>
    rcases Nat.mod_two_eq_zero_or_one (l ^^^ 1) with e' | e' <;> simp_all
theorem ev_neg (α l) : ev α (neg l) = !ev α l := by
  unfold ev; rw [neg_div, neg_mod]
  rcases Nat.mod_two_eq_zero_or_one l with h | h <;> simp [h]

theorem Cl_iff (α ls) : Cl α ls ↔ ∃ l ∈ ls, ev α l = true := by
  induction ls with
  | nil => simp [Cl]
  | cons l ls ih =>
    have e : (α (Nat.div l 2) = Nat.beq (Nat.mod l 2) 1) ↔ ev α l = false := by
      show (α (l/2) = Nat.beq (l%2) 1) ↔ _
      unfold ev
      rcases Nat.mod_two_eq_zero_or_one l with h | h <;> rw [h] <;> cases α (l/2) <;> decide
    simp only [Cl, e, ih, List.mem_cons, exists_eq_or_imp]
    cases ev α l <;> simp

def Rep (α : Nat → Bool) (n l : Nat) (b : Bool) : Prop := l / 2 < n ∧ ev α l = b
def Agree (α β : Nat → Bool) (n : Nat) : Prop := ∀ v, v < n → β v = α v

inductive RepL (α : Nat → Bool) (n : Nat) : List Nat → List Bool → Prop
  | nil : RepL α n [] []
  | cons {l b ls bs} : Rep α n l b → RepL α n ls bs → RepL α n (l :: ls) (b :: bs)

theorem Rep.mono {α β n m l b} (h : Rep α n l b) (hn : n ≤ m) (ha : Agree α β n) : Rep β m l b :=
  ⟨Nat.lt_of_lt_of_le h.1 hn, by unfold ev; rw [ha _ h.1]; exact h.2⟩
theorem RepL.mono {α β n m ls bs} (h : RepL α n ls bs) (hn : n ≤ m) (ha : Agree α β n) :
    RepL β m ls bs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h.mono hn ha) ih
theorem Rep.neg {α n l b} (h : Rep α n l b) : Rep α n (neg l) (!b) :=
  ⟨by rw [neg_div]; exact h.1, by rw [ev_neg, h.2]⟩
theorem RepL.length {α n ls bs} (h : RepL α n ls bs) : ls.length = bs.length := by
  induction h <;> simp_all

/-! ## Words as bit lists, least significant first -/
def val : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * val bs
def bitsN : Nat → Nat → List Bool
  | 0, _ => []
  | w+1, x => (x % 2 == 1) :: bitsN w (x / 2)
def bits {w} (x : BitVec w) : List Bool := bitsN w x.toNat

@[simp] theorem bitsN_length (w x) : (bitsN w x).length = w := by
  induction w generalizing x <;> simp_all [bitsN]
@[simp] theorem bits_length {w} (x : BitVec w) : (bits x).length = w := bitsN_length ..
theorem val_lt (bs) : val bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [val]
  | cons b bs ih => simp only [val, List.length_cons, Nat.pow_succ]; cases b <;> simp <;> omega
theorem bitsN_val (bs) : bitsN bs.length (val bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have h1 : (b.toNat + 2 * val bs) / 2 = val bs := by cases b <;> simp <;> omega
    have h2 : (b.toNat + 2 * val bs) % 2 = b.toNat := by cases b <;> simp <;> omega
    simp only [List.length_cons, val, bitsN, h1, h2, ih]; cases b <;> rfl
theorem val_bitsN (w x) : val (bitsN w x) = x % 2 ^ w := by
  induction w generalizing x with
  | zero => simp [bitsN, val, Nat.mod_one]
  | succ w ih =>
    simp only [bitsN, val, ih, Nat.pow_succ]
    rw [Nat.mul_comm (2^w) 2, Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
@[simp] theorem val_bits {w} (x : BitVec w) : val (bits x) = x.toNat := by
  rw [bits, val_bitsN, Nat.mod_eq_of_lt x.isLt]
theorem bits_eq {w} (x : BitVec w) (bs : List Bool) (hl : bs.length = w) (hv : val bs = x.toNat) :
    bs = bits x := by
  rw [bits, ← hv, ← hl, bitsN_val]
theorem bitsN_get (w x i) : (bitsN w x)[i]? = if i < w then some (x.testBit i) else none := by
  induction w generalizing x i with
  | zero => simp [bitsN]
  | succ w ih =>
    cases i with
    | zero => simp [bitsN, Nat.testBit_zero, Bool.beq_eq_decide_eq]
    | succ i => simp [bitsN, ih, Nat.testBit_succ]
theorem bits_get {w} (x : BitVec w) (i) :
    (bits x)[i]? = if i < w then some (x.getLsbD i) else none := by
  rw [bits, bitsN_get]; rfl
theorem bits_ext {w} (x : BitVec w) (bs : List Bool) (hl : bs.length = w)
    (h : ∀ i, i < w → bs[i]? = some (x.getLsbD i)) : bs = bits x := by
  apply List.ext_getElem?
  intro i
  rw [bits_get]
  split
  · exact h i ‹_›
  · exact List.getElem?_eq_none (by omega)

/-! ## Specifications of state transformers -/
def EntOk (α : Nat → Bool) (n : Nat) (sem : Nat → (w : Nat) → BitVec w → BitVec w → BitVec w)
    (e : Ent) : Prop :=
  ∃ (w : Nat) (x y : BitVec w), RepL α n e.xs (bits x) ∧ RepL α n e.ys (bits y) ∧
    RepL α n e.zs (bits (sem e.tag w x y))

/-- Word operations that may be left opaque; equal inputs give equal outputs. -/
def sem : Nat → (w : Nat) → BitVec w → BitVec w → BitVec w
  | 0, _ => fun x y => x * y
  | 1, _ => fun x y => x / y
  | _, _ => fun x y => x % y

structure Inv (α : Nat → Bool) (s : St) : Prop where
  pos : 0 < s.n
  tt : α 0 = true
  lt : ∀ g ∈ s.cs, ∀ c ∈ g, ∀ l ∈ c, l / 2 < s.n
  ok : ∀ g ∈ s.cs, ∀ c ∈ g, ∃ l ∈ c, ev α l = true
  tb : ∀ e ∈ s.tb, EntOk α s.n sem e

abbrev M (β : Type) := {R : Type} → St → (β → St → R) → R

def Spec {β} (m : M β) (P : (Nat → Bool) → Nat → Prop) (Q : (Nat → Bool) → Nat → β → Prop) : Prop :=
  ∀ s : St, ∃ r s', (∀ R k, @m R s k = k r s') ∧ s.n ≤ s'.n ∧
    ∀ α, Inv α s → P α s.n → ∃ β, Inv β s' ∧ Agree α β s.n ∧ Q β s'.n r

def Stable (P : (Nat → Bool) → Nat → Prop) : Prop :=
  ∀ α β n m, n ≤ m → Agree α β n → P α n → P β m

theorem Stable.rep {l b} : Stable (fun α n => Rep α n l b) := fun _ _ _ _ hn ha h => h.mono hn ha
theorem Stable.repL {l b} : Stable (fun α n => RepL α n l b) := fun _ _ _ _ hn ha h => h.mono hn ha
theorem Stable.and {P Q} (hp : Stable P) (hq : Stable Q) : Stable (fun α n => P α n ∧ Q α n) :=
  fun _ _ _ _ hn ha h => ⟨hp _ _ _ _ hn ha h.1, hq _ _ _ _ hn ha h.2⟩
theorem Stable.triv : Stable (fun _ _ => True) := fun _ _ _ _ _ _ _ => trivial

theorem Agree.refl (α n) : Agree α α n := fun _ _ => rfl

theorem Spec.ret {β} (r : β) {P Q} (h : ∀ α n, 0 < n → α 0 = true → P α n → Q α n r) :
    Spec (fun s k => k r s) P Q := fun s =>
  ⟨r, s, fun _ _ => rfl, Nat.le_refl _, fun α hi hp => ⟨α, hi, Agree.refl _ _, h α s.n hi.pos hi.tt hp⟩⟩

theorem Spec.bind {β γ} {m : M β} {f : β → M γ} {P Q Q'} (hP : Stable P) (h : Spec m P Q)
    (hf : ∀ r, Spec (f r) (fun α n => P α n ∧ Q α n r) Q') :
    Spec (fun s k => m s (fun r s => f r s k)) P Q' := by
  intro s
  obtain ⟨r, s1, e1, n1, h1⟩ := h s
  obtain ⟨r2, s2, e2, n2, h2⟩ := hf r s1
  refine ⟨r2, s2, fun R k => (e1 R _).trans (e2 R k), Nat.le_trans n1 n2, fun α hi hp => ?_⟩
  obtain ⟨β, ib, ab, qb⟩ := h1 α hi hp
  obtain ⟨γ, ig, ag, qg⟩ := h2 β ib ⟨hP _ _ _ _ n1 ab hp, qb⟩
  exact ⟨γ, ig, fun v hv => by rw [ag v (Nat.lt_of_lt_of_le hv n1), ab v hv], qg⟩

theorem Spec.mono {β} {m : M β} {P P' Q Q'} (h : Spec m P Q) (hp : ∀ α n, P' α n → P α n)
    (hq : ∀ α n r, P' α n → Q α n r → Q' α n r) (hs : Stable P') : Spec m P' Q' := by
  intro s
  obtain ⟨r, s1, e1, n1, h1⟩ := h s
  refine ⟨r, s1, e1, n1, fun α hi hpp => ?_⟩
  obtain ⟨β, ib, ab, qb⟩ := h1 α hi (hp _ _ hpp)
  exact ⟨β, ib, ab, hq _ _ _ (hs _ _ _ _ n1 ab hpp) qb⟩

theorem Spec.ite {β} {c : Bool} {m m' : M β} {P Q} (h : c = true → Spec m P Q)
    (h' : c = false → Spec m' P Q) :
    Spec (fun s k => bif c then m s k else m' s k) P Q := by
  cases c
  · exact h' rfl
  · exact h rfl

/-! ## Gates -/
/-- One new variable with a group of defining clauses. -/
def gate (cl : Nat → List (List Nat)) : M Nat := fun s k =>
  force s.n fun n => k (Nat.mul 2 n) ⟨Nat.succ n, cl (Nat.mul 2 n) :: s.cs, s.tb⟩

theorem EntOk.mono {α β n m e} (h : EntOk α n sem e) (hn : n ≤ m) (ha : Agree α β n) :
    EntOk β m sem e := by
  obtain ⟨w, x, y, h1, h2, h3⟩ := h
  exact ⟨w, x, y, h1.mono hn ha, h2.mono hn ha, h3.mono hn ha⟩

theorem ev_agree {α β n l} (ha : Agree α β n) (h : l / 2 < n) : ev β l = ev α l := by
  unfold ev; rw [ha _ h]

theorem gate_spec (cl : Nat → List (List Nat)) (P : (Nat → Bool) → Nat → Prop) (hP : Stable P) (b : Bool)
    (h : ∀ α n z, P α n → Rep α n z b → ∀ c ∈ cl z, (∀ l ∈ c, l/2 < n) ∧ ∃ l ∈ c, ev α l = true) :
    Spec (gate cl) P (fun α n z => Rep α n z b) := by
  intro s
  refine ⟨2 * s.n, ⟨s.n+1, cl (2*s.n) :: s.cs, s.tb⟩, fun R k => by simp [gate], Nat.le_succ _, ?_⟩
  intro α hi hp
  let β : Nat → Bool := fun v => if v = s.n then b else α v
  have ha : Agree α β s.n := fun v hv => by simp only [β]; rw [ite_eq_right (by omega)]
  have hr : Rep β (s.n+1) (2*s.n) b := by
    refine ⟨by omega, ?_⟩
    unfold ev
    have h1 : 2 * s.n / 2 = s.n := by omega
    have h2 : 2 * s.n % 2 = 0 := by omega
    simp [h1, h2, β]
  have hg := h β (s.n+1) (2*s.n) (hP _ _ _ _ (Nat.le_succ _) ha hp) hr
  refine ⟨β, ⟨Nat.succ_pos _, ?_, ?_, ?_, ?_⟩, ha, hr⟩
  · rw [ha 0 hi.pos]; exact hi.tt
  · intro g hg' c hc
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact (hg c hc).1
    · exact fun l hl => Nat.lt_succ_of_lt (hi.lt g hg' c hc l hl)
  · intro g hg' c hc
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact (hg c hc).2
    · obtain ⟨l, hl, e⟩ := hi.ok g hg' c hc
      exact ⟨l, hl, by rw [ev_agree ha (hi.lt g hg' c hc l hl)]; exact e⟩
  · exact fun e he => (hi.tb e he).mono (Nat.le_succ _) ha

def and2 (a b : Nat) : M Nat := fun s k =>
  bif Nat.beq a 1 then k 1 s else
  bif Nat.beq b 1 then k 1 s else
  bif Nat.beq a 0 then k b s else
  bif Nat.beq b 0 then k a s else
  bif Nat.beq a b then k a s else
  bif Nat.beq a (neg b) then k 1 s else
  gate (fun z => [[neg z, a], [neg z, b], [z, neg a, neg b]]) s k

def xor2 (a b : Nat) : M Nat := fun s k =>
  bif Nat.beq a 1 then k b s else
  bif Nat.beq b 1 then k a s else
  bif Nat.beq a 0 then k (neg b) s else
  bif Nat.beq b 0 then k (neg a) s else
  bif Nat.beq a b then k 1 s else
  bif Nat.beq a (neg b) then k 0 s else
  gate (fun z => [[neg z, a, b], [neg z, neg a, neg b], [z, neg a, b], [z, a, neg b]]) s k

def or2 (a b : Nat) : M Nat := fun s k => and2 (neg a) (neg b) s fun z s => k (neg z) s

def mux (c a b : Nat) : M Nat := fun s k =>
  bif Nat.beq c 0 then k a s else
  bif Nat.beq c 1 then k b s else
  bif Nat.beq a b then k a s else
  bif Nat.beq a 1 then and2 (neg c) b s k else
  bif Nat.beq b 1 then and2 c a s k else
  bif Nat.beq a 0 then or2 c b s k else
  bif Nat.beq b 0 then or2 (neg c) a s k else
  gate (fun z => [[neg c, neg a, z], [neg c, a, neg z], [c, neg b, z], [c, b, neg z],
    [neg a, neg b, z], [a, b, neg z]]) s k

def maj (a b c : Nat) : M Nat := fun s k =>
  bif Nat.beq a 1 then and2 b c s k else
  bif Nat.beq b 1 then and2 a c s k else
  bif Nat.beq c 1 then and2 a b s k else
  bif Nat.beq a 0 then or2 b c s k else
  bif Nat.beq b 0 then or2 a c s k else
  bif Nat.beq c 0 then or2 a b s k else
  bif Nat.beq a b then k a s else
  bif Nat.beq a (neg b) then k c s else
  gate (fun z => [[neg z, a, b], [neg z, a, c], [neg z, b, c],
    [z, neg a, neg b], [z, neg a, neg c], [z, neg b, neg c]]) s k

theorem ev0 {α} (h : α 0 = true) : ev α 0 = true := by simp [ev, h]
theorem ev1 {α} (h : α 0 = true) : ev α 1 = false := by simp [ev, h]
theorem rep0 {α n} (hn : 0 < n) (h : α 0 = true) : Rep α n 0 true := ⟨by simpa using hn, ev0 h⟩
theorem rep1 {α n} (hn : 0 < n) (h : α 0 = true) : Rep α n 1 false := ⟨by simpa using hn, ev1 h⟩

theorem beq_t {a b : Nat} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h

/-- Return cases of a gate: the chosen literal has the right value. -/
macro "gate_ret" : tactic => `(tactic| (
  apply Spec.ret
  intro α n hn ht hp
  first | (have hp3 := hp.2.2; have hp2 := hp.2.1; have hp1 := hp.1) | (have hp2 := hp.2; have hp1 := hp.1)
  have e0 := ev0 ht
  have e1 := ev1 ht
  subst_vars
  simp only [Rep, ev_neg, neg_div] at *
  refine ⟨by omega, ?_⟩
  simp_all))
macro "gate_new" : tactic => `(tactic| (
  intro α n z hp hz c hc
  simp only [Rep] at hp hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left, ev_neg, neg_div, hp, hz, and_self, true_and]))

theorem and2_spec (a b x y) : Spec (and2 a b) (fun α n => Rep α n a x ∧ Rep α n b y)
    (fun α n z => Rep α n z (x && y)) := by
  unfold and2
  iterate 6 refine Spec.ite (fun h => by have := beq_t h; gate_ret) (fun _ => ?_)
  refine gate_spec _ _ (Stable.rep.and Stable.rep) _ ?_
  intro α n z hp hz c hc
  simp only [Rep] at hp hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;>
    simp [ev_neg, neg_div, hp, hz] <;> cases x <;> cases y <;> simp

theorem xor2_spec (a b x y) : Spec (xor2 a b) (fun α n => Rep α n a x ∧ Rep α n b y)
    (fun α n z => Rep α n z (x ^^ y)) := by
  unfold xor2
  iterate 6 refine Spec.ite (fun h => by have := beq_t h; gate_ret) (fun _ => ?_)
  refine gate_spec _ _ (Stable.rep.and Stable.rep) _ ?_
  intro α n z hp hz c hc
  simp only [Rep] at hp hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;>
    simp [ev_neg, neg_div, hp, hz] <;> cases x <;> cases y <;> simp

theorem or2_spec (a b x y) : Spec (or2 a b) (fun α n => Rep α n a x ∧ Rep α n b y)
    (fun α n z => Rep α n z (x || y)) := by
  unfold or2
  refine Spec.bind (Stable.rep.and Stable.rep)
    ((and2_spec (neg a) (neg b) (!x) (!y)).mono (fun _ _ h => ⟨h.1.neg, h.2.neg⟩)
      (fun _ _ _ _ h => h) (Stable.rep.and Stable.rep)) (fun r => Spec.ret _ ?_)
  intro α n _ _ h
  have := h.2.neg
  simpa using this

theorem mux_spec (c a b t x y) : Spec (mux c a b)
    (fun α n => Rep α n c t ∧ Rep α n a x ∧ Rep α n b y)
    (fun α n z => Rep α n z (bif t then x else y)) := by
  have st : Stable (fun α n => Rep α n c t ∧ Rep α n a x ∧ Rep α n b y) :=
    Stable.rep.and (Stable.rep.and Stable.rep)
  unfold mux
  iterate 3 refine Spec.ite (fun h => by have := beq_t h; gate_ret) (fun _ => ?_)
  refine Spec.ite (fun h => ?_) (fun _ => ?_)
  · have := beq_t h; subst this
    intro s
    obtain ⟨r, s', e, n, hh⟩ := and2_spec (neg c) b (!t) y s
    refine ⟨r, s', e, n, fun α hi hp => ?_⟩
    obtain ⟨β, h1, h2, h3⟩ := hh α hi ⟨hp.1.neg, hp.2.2⟩
    refine ⟨β, h1, h2, ?_⟩
    have : x = false := by rw [← hp.2.1.2, ev1 hi.tt]
    subst this; cases t <;> simpa using h3
  refine Spec.ite (fun h => ?_) (fun _ => ?_)
  · have := beq_t h; subst this
    intro s
    obtain ⟨r, s', e, n, hh⟩ := and2_spec c a t x s
    refine ⟨r, s', e, n, fun α hi hp => ?_⟩
    obtain ⟨β, h1, h2, h3⟩ := hh α hi ⟨hp.1, hp.2.1⟩
    refine ⟨β, h1, h2, ?_⟩
    have : y = false := by rw [← hp.2.2.2, ev1 hi.tt]
    subst this; cases t <;> simpa using h3
  refine Spec.ite (fun h => ?_) (fun _ => ?_)
  · have := beq_t h; subst this
    intro s
    obtain ⟨r, s', e, n, hh⟩ := or2_spec c b t y s
    refine ⟨r, s', e, n, fun α hi hp => ?_⟩
    obtain ⟨β, h1, h2, h3⟩ := hh α hi ⟨hp.1, hp.2.2⟩
    refine ⟨β, h1, h2, ?_⟩
    have : x = true := by rw [← hp.2.1.2, ev0 hi.tt]
    subst this; cases t <;> simpa using h3
  refine Spec.ite (fun h => ?_) (fun _ => ?_)
  · have := beq_t h; subst this
    intro s
    obtain ⟨r, s', e, n, hh⟩ := or2_spec (neg c) a (!t) x s
    refine ⟨r, s', e, n, fun α hi hp => ?_⟩
    obtain ⟨β, h1, h2, h3⟩ := hh α hi ⟨hp.1.neg, hp.2.1⟩
    refine ⟨β, h1, h2, ?_⟩
    have : y = true := by rw [← hp.2.2.2, ev0 hi.tt]
    subst this; cases t <;> simpa using h3
  refine gate_spec _ _ st _ ?_
  intro α n z hp hz c hc
  simp only [Rep] at hp hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ev_neg, neg_div, hp, hz] <;> cases t <;> cases x <;> cases y <;> simp

def majB (x y z : Bool) : Bool := (x && y) || (x && z) || (y && z)

theorem maj_spec (a b c x y t) : Spec (maj a b c)
    (fun α n => Rep α n a x ∧ Rep α n b y ∧ Rep α n c t)
    (fun α n z => Rep α n z (majB x y t)) := by
  have st : Stable (fun α n => Rep α n a x ∧ Rep α n b y ∧ Rep α n c t) :=
    Stable.rep.and (Stable.rep.and Stable.rep)
  have go : ∀ (m : M Nat) (l : Nat) (v b' : Bool) (P : (Nat → Bool) → Nat → Prop),
      Spec m P (fun α n z => Rep α n z b') →
      (∀ α n, Rep α n a x ∧ Rep α n b y ∧ Rep α n c t → P α n) →
      ((∀ α, α 0 = true → ev α l = v)) → (∀ α n, Rep α n a x ∧ Rep α n b y ∧ Rep α n c t → α 0 = true →
        b' = majB x y t) →
      Spec m (fun α n => Rep α n a x ∧ Rep α n b y ∧ Rep α n c t) (fun α n z => Rep α n z (majB x y t)) := by
    intro m l v b' P hm hP _ hb s
    obtain ⟨r, s', e, n, hh⟩ := hm s
    refine ⟨r, s', e, n, fun α hi hp => ?_⟩
    obtain ⟨β, h1, h2, h3⟩ := hh α hi (hP _ _ hp)
    exact ⟨β, h1, h2, by rw [← hb _ _ hp hi.tt]; exact h3⟩
  unfold maj
  refine Spec.ite (fun h => ?_) (fun _ => ?_)
  · have := beq_t h; subst this
    refine go _ 1 false _ _ (and2_spec b c y t) (fun _ _ h => h.2) (fun _ h => ev1 h) ?_
    intro α n hp ht; rw [← hp.1.2, ev1 ht]; cases y <;> cases t <;> rfl
  refine Spec.ite (fun h => ?_) (fun _ => ?_)
  · have := beq_t h; subst this
    refine go _ 1 false _ _ (and2_spec a c x t) (fun _ _ h => ⟨h.1, h.2.2⟩) (fun _ h => ev1 h) ?_
    intro α n hp ht; rw [← hp.2.1.2, ev1 ht]; cases x <;> cases t <;> rfl
  refine Spec.ite (fun h => ?_) (fun _ => ?_)
  · have := beq_t h; subst this
    refine go _ 1 false _ _ (and2_spec a b x y) (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ h => ev1 h) ?_
    intro α n hp ht; rw [← hp.2.2.2, ev1 ht]; cases x <;> cases y <;> rfl
  refine Spec.ite (fun h => ?_) (fun _ => ?_)
  · have := beq_t h; subst this
    refine go _ 0 true _ _ (or2_spec b c y t) (fun _ _ h => h.2) (fun _ h => ev0 h) ?_
    intro α n hp ht; rw [← hp.1.2, ev0 ht]; cases y <;> cases t <;> rfl
  refine Spec.ite (fun h => ?_) (fun _ => ?_)
  · have := beq_t h; subst this
    refine go _ 0 true _ _ (or2_spec a c x t) (fun _ _ h => ⟨h.1, h.2.2⟩) (fun _ h => ev0 h) ?_
    intro α n hp ht; rw [← hp.2.1.2, ev0 ht]; cases x <;> cases t <;> rfl
  refine Spec.ite (fun h => ?_) (fun _ => ?_)
  · have := beq_t h; subst this
    refine go _ 0 true _ _ (or2_spec a b x y) (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ h => ev0 h) ?_
    intro α n hp ht; rw [← hp.2.2.2, ev0 ht]; cases x <;> cases y <;> rfl
  refine Spec.ite (fun h => ?_) (fun _ => ?_)
  · have := beq_t h; subst this
    apply Spec.ret; intro α n _ _ hp
    have e : x = y := by rw [← hp.1.2, ← hp.2.1.2]
    subst e; have := hp.1; cases x <;> cases t <;> simpa [majB] using this
  refine Spec.ite (fun h => ?_) (fun _ => ?_)
  · have := beq_t h; subst this
    apply Spec.ret; intro α n _ _ hp
    have e : x = !y := by rw [← hp.1.2, ← hp.2.1.2, ev_neg]
    subst e; have := hp.2.2; cases y <;> cases t <;> simpa [majB] using this
  refine gate_spec _ _ st _ ?_
  intro α n z hp hz c hc
  simp only [Rep] at hp hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ev_neg, neg_div, hp, hz] <;> cases t <;> cases x <;> cases y <;> simp [majB]

/-! ## Specifications with logical variables that may depend on the valuation -/
def SpecG {β γ} (m : M β) (P : γ → (Nat → Bool) → Nat → Prop)
    (Q : γ → (Nat → Bool) → Nat → β → Prop) : Prop :=
  ∀ s : St, ∃ r s', (∀ R k, @m R s k = k r s') ∧ s.n ≤ s'.n ∧
    ∀ α g, Inv α s → P g α s.n → ∃ β, Inv β s' ∧ Agree α β s.n ∧ Q g β s'.n r

theorem SpecG.of {β γ} [Inhabited γ] {m : M β} {P Q} (h : ∀ g : γ, Spec m (P g) (Q g)) :
    SpecG m P Q := by
  intro s
  obtain ⟨r, s', e, n, _⟩ := h default s
  refine ⟨r, s', e, n, fun α g hi hp => ?_⟩
  obtain ⟨r2, s2, e2, _, h2⟩ := h g s
  have hh := (e (β × St) Prod.mk).symm.trans (e2 (β × St) Prod.mk)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
  exact h2 α hi hp

theorem SpecG.at {β γ} {m : M β} {P Q} (h : SpecG (γ := γ) m P Q) (g : γ) : Spec m (P g) (Q g) := by
  intro s
  obtain ⟨r, s', e, n, h⟩ := h s
  exact ⟨r, s', e, n, fun α hi hp => h α g hi hp⟩

theorem SpecG.ret {β γ} (r : β) {P : γ → _ → _ → Prop} {Q}
    (h : ∀ g α n, 0 < n → α 0 = true → P g α n → Q g α n r) :
    SpecG (fun s k => k r s) P Q := fun s =>
  ⟨r, s, fun _ _ => rfl, Nat.le_refl _,
    fun α g hi hp => ⟨α, hi, Agree.refl _ _, h g α s.n hi.pos hi.tt hp⟩⟩

theorem SpecG.bind {β δ γ} {m : M β} {f : β → M δ} {P : γ → _ → _ → Prop} {Q Q'}
    (hP : ∀ g, Stable (P g)) (h : SpecG m P Q)
    (hf : ∀ r, SpecG (f r) (fun g α n => P g α n ∧ Q g α n r) Q') :
    SpecG (fun s k => m s (fun r s => f r s k)) P Q' := by
  intro s
  obtain ⟨r, s1, e1, n1, h1⟩ := h s
  obtain ⟨r2, s2, e2, n2, h2⟩ := hf r s1
  refine ⟨r2, s2, fun R k => (e1 R _).trans (e2 R k), Nat.le_trans n1 n2, fun α g hi hp => ?_⟩
  obtain ⟨β, ib, ab, qb⟩ := h1 α g hi hp
  obtain ⟨γ, ig, ag, qg⟩ := h2 β g ib ⟨hP g _ _ _ _ n1 ab hp, qb⟩
  exact ⟨γ, ig, fun v hv => by rw [ag v (Nat.lt_of_lt_of_le hv n1), ab v hv], qg⟩

theorem SpecG.mono {β γ γ'} {m : M β} {P : γ → _ → _ → Prop} {P' : γ' → _ → _ → Prop} {Q Q'}
    (h : SpecG m P Q) (hs : ∀ g, Stable (P' g))
    (hp : ∀ g' α n, 0 < n → α 0 = true → P' g' α n → ∃ g, P g α n ∧ ∀ β m r, 0 < m → β 0 = true → P' g' β m → Q g β m r → Q' g' β m r) :
    SpecG m P' Q' := by
  intro s
  obtain ⟨r, s1, e1, n1, h1⟩ := h s
  refine ⟨r, s1, e1, n1, fun α g' hi hpp => ?_⟩
  obtain ⟨g, hp1, hq⟩ := hp _ _ _ hi.pos hi.tt hpp
  obtain ⟨β, ib, ab, qb⟩ := h1 α g hi hp1
  exact ⟨β, ib, ab, hq _ _ _ ib.pos ib.tt (hs _ _ _ _ _ n1 ab hpp) qb⟩

theorem SpecG.ite {β γ} {c : Bool} {m m' : M β} {P : γ → _ → _ → Prop} {Q}
    (h : c = true → SpecG m P Q) (h' : c = false → SpecG m' P Q) :
    SpecG (fun s k => bif c then m s k else m' s k) P Q := by
  cases c
  · exact h' rfl
  · exact h rfl

theorem RepL.cons_inv {α n l ls bs} (h : RepL α n (l :: ls) bs) :
    ∃ b bt, bs = b :: bt ∧ Rep α n l b ∧ RepL α n ls bt := by
  cases h with | cons h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
theorem RepL.nil_inv {α n bs} (h : RepL α n [] bs) : bs = [] := by cases h; rfl

/-! ## Bit lists -/
def map2K {R : Type} (f : Nat → Nat → St → (Nat → St → R) → R) (xs ys : List Nat) :
    St → (List Nat → St → R) → R :=
  lrec (R := List Nat → St → (List Nat → St → R) → R) (fun _ s k => k [] s)
    (fun x _ ih ys s k => List.casesOn ys (k [] s) fun y ys =>
      f x y s fun z s => ih ys s fun zs s => k (z :: zs) s) xs ys

abbrev P2 (xs ys : List Nat) (g : List Bool × List Bool) (α : Nat → Bool) (n : Nat) : Prop :=
  RepL α n xs g.1 ∧ RepL α n ys g.2
theorem P2.stable (xs ys g) : Stable (P2 xs ys g) := Stable.repL.and Stable.repL

/-- One gate applied to known members of the current precondition. -/
theorem SpecG.step {γ δ β : Type} {m : M Nat} {f : Nat → M δ} {P0 : β → (Nat → Bool) → Nat → Prop}
    {Q0 : β → (Nat → Bool) → Nat → Nat → Prop} [Inhabited β]
    {P : γ → (Nat → Bool) → Nat → Prop} {v : γ → β} {Q'}
    (hP : ∀ g, Stable (P g)) (h : ∀ g, Spec m (P0 g) (Q0 g))
    (hv : ∀ g α n, P g α n → P0 (v g) α n)
    (hf : ∀ r, SpecG (f r) (fun g α n => P g α n ∧ Q0 (v g) α n r) Q') :
    SpecG (fun s k => m s (fun r s => f r s k)) P Q' :=
  SpecG.bind hP ((SpecG.of h).mono (Q' := fun g α n r => Q0 (v g) α n r) hP
    (fun g α n _ _ hp => ⟨v g, hv g α n hp, fun _ _ _ _ _ _ h => h⟩)) hf

theorem map2K_specP (f : Nat → Nat → M Nat) (op : Bool → Bool → Bool)
    (C : (Nat → Bool) → Nat → Prop) (hC : Stable C)
    (hf : ∀ a b x y, Spec (f a b) (fun α n => C α n ∧ Rep α n a x ∧ Rep α n b y) (fun α n z => Rep α n z (op x y)))
    (xs ys) : SpecG (fun {R} => map2K (R := R) (f · ·) xs ys) (fun g α n => C α n ∧ P2 xs ys g α n)
      (fun g α n zs => RepL α n zs (List.zipWith op g.1 g.2)) := by
  induction xs generalizing ys with
  | nil => exact SpecG.ret [] (fun g α n _ _ h => by rw [h.2.1.nil_inv]; exact .nil)
  | cons x xs ih =>
    cases ys with
    | nil => exact SpecG.ret [] (fun g α n _ _ h => by rw [h.2.2.nil_inv]; simp; exact .nil)
    | cons y ys =>
      have s0 : ∀ g, Stable (fun α n => C α n ∧ P2 (x :: xs) (y :: ys) g α n) :=
        fun g => hC.and (P2.stable _ _ g)
      change SpecG (fun {R} s k => f x y s fun z s => map2K (R := R) (f · ·) xs ys s fun zs s => k (z :: zs) s) _ _
      refine SpecG.step (v := fun g => (g.1.headD false, g.2.headD false)) s0
        (fun g : Bool × Bool => hf x y g.1 g.2) ?_ (fun z => ?_)
      · intro g α n h
        obtain ⟨b, bt, e1, r1, _⟩ := h.2.1.cons_inv
        obtain ⟨c, ct, e2, r2, _⟩ := h.2.2.cons_inv
        rw [e1, e2]; exact ⟨h.1, r1, r2⟩
      have s1 := fun g => (s0 g).and (Stable.rep (l := z) (b := op (g.1.headD false) (g.2.headD false)))
      refine SpecG.bind s1 ((ih ys).mono
        (Q' := fun g α n zs => RepL α n zs (List.zipWith op g.1.tail g.2.tail)) s1 ?_) (fun zs => ?_)
      · intro g α n _ _ ⟨h, _⟩
        obtain ⟨b, bt, e1, _, t1⟩ := h.2.1.cons_inv
        obtain ⟨c, ct, e2, _, t2⟩ := h.2.2.cons_inv
        exact ⟨(bt, ct), ⟨h.1, t1, t2⟩, fun _ _ _ _ _ _ h => by rw [e1, e2]; exact h⟩
      · refine SpecG.ret _ (fun g α n _ _ ⟨⟨h, r⟩, r2⟩ => ?_)
        obtain ⟨b, bt, e1, _, t1⟩ := h.2.1.cons_inv
        obtain ⟨c, ct, e2, _, t2⟩ := h.2.2.cons_inv
        rw [e1, e2] at r r2 ⊢; exact .cons r r2

theorem map2K_spec (f : Nat → Nat → M Nat) (op : Bool → Bool → Bool)
    (hf : ∀ a b x y, Spec (f a b) (fun α n => Rep α n a x ∧ Rep α n b y) (fun α n z => Rep α n z (op x y)))
    (xs ys) : SpecG (fun {R} => map2K (R := R) (f · ·) xs ys) (P2 xs ys)
      (fun g α n zs => RepL α n zs (List.zipWith op g.1 g.2)) :=
  (map2K_specP f op (fun _ _ => True) Stable.triv
    (fun a b x y => (hf a b x y).mono (fun _ _ h => h.2) (fun _ _ _ _ h => h)
      (Stable.triv.and (Stable.rep.and Stable.rep))) xs ys).mono (P2.stable _ _)
    (fun g _ _ _ _ h => ⟨g, ⟨trivial, h⟩, fun _ _ _ _ _ _ h => h⟩)

/-- Ripple-carry addition. -/
def addK {R : Type} (xs ys : List Nat) (c : Nat) : St → (List Nat → St → R) → R :=
  lrec (R := List Nat → Nat → St → (List Nat → St → R) → R) (fun _ _ s k => k [] s)
    (fun x _ ih ys c s k => List.casesOn ys (k [] s) fun y ys =>
      xor2 x y s fun t s => xor2 t c s fun z s => maj x y c s fun c s =>
        ih ys c s fun zs s => k (z :: zs) s) xs ys c

def addB : List Bool → List Bool → Bool → List Bool
  | x :: xs, y :: ys, c => (x ^^ y ^^ c) :: addB xs ys (majB x y c)
  | _, _, _ => []

theorem val_addB (xs ys c) (h : xs.length = ys.length) :
    val (addB xs ys c) = (val xs + val ys + c.toNat) % 2 ^ xs.length := by
  induction xs generalizing ys c with
  | nil => cases ys <;> simp_all [addB, val, Nat.mod_one]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [addB, val, ih ys _ h, List.length_cons, Nat.pow_succ]
      rw [Nat.mul_comm (2 ^ xs.length) 2, Nat.mod_mul]
      have e1 : (x.toNat + 2 * val xs + (y.toNat + 2 * val ys) + c.toNat) / 2 =
          val xs + val ys + (majB x y c).toNat := by
        cases x <;> cases y <;> cases c <;> simp [majB] <;> omega
      have e2 : (x.toNat + 2 * val xs + (y.toNat + 2 * val ys) + c.toNat) % 2 =
          (x ^^ y ^^ c).toNat := by
        cases x <;> cases y <;> cases c <;> simp <;> omega
      rw [e1, e2]
theorem addB_length (xs ys c) (h : xs.length = ys.length) : (addB xs ys c).length = xs.length := by
  induction xs generalizing ys c with
  | nil => cases ys <;> simp_all [addB]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys => simp only [addB, List.length_cons]; rw [ih ys _ (by simpa using h)]

abbrev P3 (xs ys : List Nat) (c : Nat) (g : List Bool × List Bool × Bool) (α : Nat → Bool) (n : Nat) : Prop :=
  RepL α n xs g.1 ∧ RepL α n ys g.2.1 ∧ Rep α n c g.2.2
theorem P3.stable (xs ys c g) : Stable (P3 xs ys c g) :=
  Stable.repL.and (Stable.repL.and Stable.rep)

theorem addK_spec (xs ys c) : SpecG (fun {R} => addK (R := R) xs ys c) (P3 xs ys c)
    (fun g α n zs => RepL α n zs (addB g.1 g.2.1 g.2.2)) := by
  induction xs generalizing ys c with
  | nil => exact SpecG.ret [] (fun g α n _ _ h => by rw [h.1.nil_inv]; simp [addB]; exact .nil)
  | cons x xs ih =>
    cases ys with
    | nil => exact SpecG.ret [] (fun g α n _ _ h => by
        rw [h.2.1.nil_inv]; cases g.1 <;> simp [addB] <;> exact .nil)
    | cons y ys =>
      let hd : List Bool → Bool := fun l => l.headD false
      have inv : ∀ (g : List Bool × List Bool × Bool) α n, P3 (x :: xs) (y :: ys) c g α n →
          Rep α n x (hd g.1) ∧ Rep α n y (hd g.2.1) ∧ Rep α n c g.2.2 ∧
          RepL α n xs g.1.tail ∧ RepL α n ys g.2.1.tail ∧
          g.1 = hd g.1 :: g.1.tail ∧ g.2.1 = hd g.2.1 :: g.2.1.tail := by
        intro g α n h
        obtain ⟨b, bt, e1, r1, t1⟩ := h.1.cons_inv
        obtain ⟨d, dt, e2, r2, t2⟩ := h.2.1.cons_inv
        rw [e1, e2]; exact ⟨r1, r2, h.2.2, t1, t2, rfl, rfl⟩
      have s0 := P3.stable (x :: xs) (y :: ys) c
      change SpecG (fun {R} s k => xor2 x y s fun t s => xor2 t c s fun z s => maj x y c s fun c s =>
        addK (R := R) xs ys c s fun zs s => k (z :: zs) s) _ _
      refine SpecG.step (v := fun g => (hd g.1, hd g.2.1)) s0
        (fun g : Bool × Bool => xor2_spec x y g.1 g.2) (fun g α n h => ⟨(inv g α n h).1, (inv g α n h).2.1⟩) (fun t => ?_)
      have s1 : ∀ g, Stable (fun α n => P3 (x :: xs) (y :: ys) c g α n ∧ Rep α n t (hd g.1 ^^ hd g.2.1)) :=
        fun g => (s0 g).and Stable.rep
      refine SpecG.step (v := fun g => (hd g.1 ^^ hd g.2.1, g.2.2)) s1
        (fun g : Bool × Bool => xor2_spec t c g.1 g.2) (fun g α n h => ⟨h.2, h.1.2.2⟩) (fun z => ?_)
      have s2 := fun g => (s1 g).and (Stable.rep (l := z) (b := (hd g.1 ^^ hd g.2.1 ^^ g.2.2)))
      refine SpecG.step (v := fun g => (hd g.1, hd g.2.1, g.2.2)) s2
        (fun g : Bool × Bool × Bool => maj_spec x y c g.1 g.2.1 g.2.2)
        (fun g α n h => have i := inv g α n h.1.1; ⟨i.1, i.2.1, i.2.2.1⟩) (fun c' => ?_)
      have s3 := fun g => (s2 g).and (Stable.rep (l := c') (b := majB (hd g.1) (hd g.2.1) g.2.2))
      refine SpecG.bind s3 ((ih ys c').mono
        (Q' := fun g α n zs => RepL α n zs (addB g.1.tail g.2.1.tail (majB (hd g.1) (hd g.2.1) g.2.2))) s3 ?_) (fun zs => ?_)
      · intro g α n _ _ h
        have i := inv g α n h.1.1.1
        exact ⟨(g.1.tail, g.2.1.tail, _), ⟨i.2.2.2.1, i.2.2.2.2.1, h.2⟩, fun _ _ _ _ _ _ h => h⟩
      · refine SpecG.ret _ (fun g α n _ _ h => ?_)
        have i := inv g α n h.1.1.1.1
        rw [i.2.2.2.2.2.1, i.2.2.2.2.2.2]
        exact .cons h.1.1.2 h.2

/-- Unsigned less-than as a borrow chain. -/
def ltK {R : Type} (xs ys : List Nat) (c : Nat) : St → (Nat → St → R) → R :=
  lrec (R := List Nat → Nat → St → (Nat → St → R) → R) (fun _ c s k => k c s)
    (fun x _ ih ys c s k => List.casesOn ys (k c s) fun y ys =>
      maj (neg x) y c s fun c s => ih ys c s k) xs ys c
def ltB : List Bool → List Bool → Bool → Bool
  | x :: xs, y :: ys, c => ltB xs ys (majB (!x) y c)
  | _, _, c => c
theorem ltB_eq (xs ys c) (h : xs.length = ys.length) :
    ltB xs ys c = decide (val xs < val ys + c.toNat) := by
  induction xs generalizing ys c with
  | nil =>
    cases ys with
    | nil => cases c <;> simp [ltB, val]
    | cons => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      rw [ltB, ih ys _ h, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      simp only [val]
      cases x <;> cases y <;> cases c <;> simp only [majB, Bool.not_true, Bool.not_false,
        Bool.true_or, Bool.false_or, Bool.toNat_true, Bool.toNat_false,
        Bool.and_true, Bool.and_false, Bool.or_self] <;> omega

theorem ltK_spec (xs ys c) : SpecG (fun {R} => ltK (R := R) xs ys c) (P3 xs ys c)
    (fun g α n z => Rep α n z (ltB g.1 g.2.1 g.2.2)) := by
  induction xs generalizing ys c with
  | nil => exact SpecG.ret c (fun g α n _ _ h => by rw [h.1.nil_inv]; simpa [ltB] using h.2.2)
  | cons x xs ih =>
    cases ys with
    | nil => exact SpecG.ret c (fun g α n _ _ h => by
        rw [h.2.1.nil_inv]; cases g.1 <;> simpa [ltB] using h.2.2)
    | cons y ys =>
      have s0 := P3.stable (x :: xs) (y :: ys) c
      change SpecG (fun {R} s k => maj (neg x) y c s fun c s => ltK (R := R) xs ys c s k) _ _
      refine SpecG.step (v := fun g => (!g.1.headD false, g.2.1.headD false, g.2.2)) s0
        (fun g : Bool × Bool × Bool => maj_spec (neg x) y c g.1 g.2.1 g.2.2) ?_ (fun c' => ?_)
      · intro g α n h
        obtain ⟨b, bt, e1, r1, t1⟩ := h.1.cons_inv
        obtain ⟨d, dt, e2, r2, t2⟩ := h.2.1.cons_inv
        rw [e1, e2]; exact ⟨r1.neg, r2, h.2.2⟩
      · refine (ih ys c').mono (fun g => (s0 g).and Stable.rep) ?_
        intro g α n _ _ ⟨h, hc⟩
        obtain ⟨b, bt, e1, r1, t1⟩ := h.1.cons_inv
        obtain ⟨d, dt, e2, r2, t2⟩ := h.2.1.cons_inv
        refine ⟨(bt, dt, _), ⟨t1, t2, hc⟩, fun _ _ _ _ _ _ h => ?_⟩
        rw [e1, e2] at h ⊢; exact h

def eqK {R : Type} (xs ys : List Nat) (c : Nat) : St → (Nat → St → R) → R :=
  lrec (R := List Nat → Nat → St → (Nat → St → R) → R)
    (fun ys c s k => List.casesOn ys (k c s) fun _ _ => k 1 s)
    (fun x _ ih ys c s k => List.casesOn ys (k 1 s) fun y ys =>
      xor2 x y s fun d s => and2 c (neg d) s fun c s => ih ys c s k) xs ys c
theorem eqK_spec (xs ys c) : SpecG (fun {R} => eqK (R := R) xs ys c) (P3 xs ys c)
    (fun g α n z => Rep α n z (g.2.2 && (g.1 == g.2.1))) := by
  induction xs generalizing ys c with
  | nil =>
    cases ys with
    | nil => exact SpecG.ret c (fun g α n _ _ h => by
        rw [h.1.nil_inv, h.2.1.nil_inv]; simpa using h.2.2)
    | cons y ys => exact SpecG.ret 1 (fun g α n hn ht h => by
        obtain ⟨d, dt, e2, r2, t2⟩ := h.2.1.cons_inv
        rw [h.1.nil_inv, e2]; simpa using rep1 hn ht)
  | cons x xs ih =>
    cases ys with
    | nil => exact SpecG.ret 1 (fun g α n hn ht h => by
        obtain ⟨d, dt, e2, r2, t2⟩ := h.1.cons_inv
        rw [h.2.1.nil_inv, e2]; simpa using rep1 hn ht)
    | cons y ys =>
      have s0 := P3.stable (x :: xs) (y :: ys) c
      change SpecG (fun {R} s k => xor2 x y s fun d s => and2 c (neg d) s fun c s => eqK (R := R) xs ys c s k) _ _
      refine SpecG.step (v := fun g => (g.1.headD false, g.2.1.headD false)) s0
        (fun g : Bool × Bool => xor2_spec x y g.1 g.2) ?_ (fun d => ?_)
      · intro g α n h
        obtain ⟨b, bt, e1, r1, t1⟩ := h.1.cons_inv
        obtain ⟨d, dt, e2, r2, t2⟩ := h.2.1.cons_inv
        rw [e1, e2]; exact ⟨r1, r2⟩
      have s1 := fun g => (s0 g).and (Stable.rep (l := d) (b := (g.1.headD false ^^ g.2.1.headD false)))
      refine SpecG.step (v := fun g => (g.2.2, !(g.1.headD false ^^ g.2.1.headD false))) s1
        (fun g : Bool × Bool => and2_spec c (neg d) g.1 g.2) (fun g α n h => ⟨h.1.2.2, h.2.neg⟩) (fun c' => ?_)
      refine (ih ys c').mono (fun g => (s1 g).and Stable.rep) ?_
      intro g α n _ _ ⟨⟨h, _⟩, hc⟩
      obtain ⟨b, bt, e1, r1, t1⟩ := h.1.cons_inv
      obtain ⟨d, dt, e2, r2, t2⟩ := h.2.1.cons_inv
      refine ⟨(bt, dt, _), ⟨t1, t2, hc⟩, fun _ _ _ _ _ _ h => ?_⟩
      rw [e1, e2] at h ⊢
      have e : (g.2.2 && ((b :: bt) == (d :: dt))) = ((g.2.2 && !(b ^^ d)) && (bt == dt)) := by
        cases g.2.2 <;> cases b <;> cases d <;> simp
      simp only [List.headD_cons] at h
      rw [e]; exact h

/-! ## Pure list helpers -/
def tp {A : Type} (w : Nat) (f : A) (xs : List A) : List A :=
  nrec (R := List A → List A) (fun _ => []) (fun _ ih xs =>
    List.casesOn xs (f :: ih []) fun x xs => x :: ih xs) w xs
def dropK {A : Type} (k : Nat) (xs : List A) : List A :=
  nrec (R := List A → List A) (fun xs => xs) (fun _ ih xs => List.casesOn xs [] fun _ xs => ih xs) k xs
def padL {A : Type} (k : Nat) (f : A) (xs : List A) : List A := nrec xs (fun _ ih => f :: ih) k
def cap (k w : Nat) : Nat := bif Nat.ble k w then k else w
def litsN (w v : Nat) : List Nat :=
  nrec (R := Nat → List Nat) (fun _ => []) (fun _ ih v =>
    (bif Nat.beq (Nat.mod v 2) 1 then 0 else 1) :: ih (Nat.div v 2)) w v

theorem tp_rep {α n l b} (h : Rep α n l b) (w) {xs bs} (hx : RepL α n xs bs) :
    RepL α n (tp w l xs) (tp w b bs) := by
  induction w generalizing xs bs with
  | zero => exact .nil
  | succ w ih => cases hx with
    | nil => exact .cons h (ih .nil)
    | cons h1 h2 => exact .cons h1 (ih h2)
theorem tp_get {A : Type} (w) (f : A) (xs : List A) (i) :
    (tp w f xs)[i]? = if i < w then some (xs[i]?.getD f) else none := by
  induction w generalizing xs i with
  | zero => simp [tp]
  | succ w ih =>
    have e1 : tp (w+1) f [] = f :: tp w f [] := rfl
    have e2 : ∀ x xs, tp (w+1) f (x :: xs) = x :: tp w f xs := fun _ _ => rfl
    cases xs with
    | nil => rw [e1]; cases i <;> simp [ih]
    | cons x xs => rw [e2]; cases i <;> simp [ih]
theorem tp_length {A : Type} (w) (f : A) (xs) : (tp w f xs).length = w := by
  induction w generalizing xs with
  | zero => rfl
  | succ w ih => cases xs <;> exact congrArg (·+1) (ih _)
theorem dropK_eq {A : Type} (k) (xs : List A) : dropK k xs = xs.drop k := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih => cases xs with
    | nil => rfl
    | cons x xs => exact ih xs
theorem padL_eq {A : Type} (k) (f : A) (xs) : padL k f xs = List.replicate k f ++ xs := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ]; exact congrArg (f :: ·) ih
theorem cap_eq (k w) : cap k w = min k w := by
  unfold cap
  cases h : Nat.ble k w
  · have : ¬ k ≤ w := fun e => by simp [Nat.ble_eq.mpr e] at h
    simp; omega
  · have := Nat.ble_eq.mp h; simp; omega
theorem litsN_rep {α n} (hn : 0 < n) (ht : α 0 = true) (w v) : RepL α n (litsN w v) (bitsN w v) := by
  induction w generalizing v with
  | zero => exact .nil
  | succ w ih =>
    refine .cons ?_ (ih (v/2))
    show Rep α n (bif Nat.beq (v % 2) 1 then 0 else 1) (v % 2 == 1)
    rcases Nat.mod_two_eq_zero_or_one v with h | h <;> rw [h]
    · exact rep1 hn ht
    · exact rep0 hn ht
theorem RepL.drop {α n xs bs} (h : RepL α n xs bs) (k) : RepL α n (xs.drop k) (bs.drop k) := by
  induction k generalizing xs bs with
  | zero => simpa using h
  | succ k ih => cases h with
    | nil => simpa using RepL.nil
    | cons _ h2 => simpa using ih h2
theorem RepL.append {α n xs bs ys cs} (h : RepL α n xs bs) (h' : RepL α n ys cs) :
    RepL α n (xs ++ ys) (bs ++ cs) := by
  induction h with
  | nil => simpa using h'
  | cons a _ ih => exact .cons a ih
theorem RepL.rep {α n l b} (h : Rep α n l b) (k) : RepL α n (List.replicate k l) (List.replicate k b) := by
  induction k with
  | zero => exact .nil
  | succ k ih => rw [List.replicate_succ, List.replicate_succ]; exact .cons h ih

/-! ## Word operations -/
def shl (w k : Nat) (xs : List Nat) : List Nat := tp w 1 (padL (cap k w) 1 xs)
def shr (w f k : Nat) (xs : List Nat) : List Nat := tp w f (dropK (cap k w) xs)

theorem shl_rep {α n} (hn : 0 < n) (ht : α 0 = true) {w} (k) {xs} {x : BitVec w}
    (h : RepL α n xs (bits x)) : RepL α n (shl w k xs) (bits (x <<< k)) := by
  have e : tp w false (List.replicate (min k w) false ++ bits x) = bits (x <<< k) := by
    apply bits_ext _ _ (tp_length ..)
    intro i hi
    rw [tp_get, ite_eq_left hi, BitVec.getLsbD_shiftLeft, List.getElem?_append]
    by_cases h : i < k
    · rw [ite_eq_left (by simp; omega)]
      have : i < min k w := by omega
      simp [h, this]
    · rw [ite_eq_right (by simp; omega), bits_get, ite_eq_left (by simp; omega)]
      have : min k w = k := by omega
      simp [hi, h, this]
  rw [← e]; unfold shl; rw [padL_eq, cap_eq]
  exact tp_rep (rep1 hn ht) w ((RepL.rep (rep1 hn ht) _).append h)

theorem shr_rep {α n} {w} (k) {xs f b} {x y : BitVec w} (hf : Rep α n f b)
    (h : RepL α n xs (bits x))
    (hy : ∀ i, i < w → y.getLsbD i = if i + k < w then x.getLsbD (i+k) else b) :
    RepL α n (shr w f k xs) (bits y) := by
  have e : tp w b ((bits x).drop (min k w)) = bits y := by
    apply bits_ext _ _ (tp_length ..)
    intro i hi
    rw [tp_get, ite_eq_left hi, List.getElem?_drop, bits_get, hy i hi]
    by_cases h : i + k < w
    · have : min k w = k := by omega
      rw [this, ite_eq_left (by omega), ite_eq_left h, Nat.add_comm k i]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right h]; rfl
  rw [← e]; unfold shr; rw [dropK_eq, cap_eq]
  exact tp_rep hf w (h.drop _)

def muxL {R : Type} (c : Nat) (xs ys : List Nat) : St → (List Nat → St → R) → R := fun s k =>
  bif Nat.beq c 0 then k xs s else bif Nat.beq c 1 then k ys s else map2K (mux c · ·) xs ys s k

theorem zip_mux (t : Bool) (xs ys : List Bool) (h : xs.length = ys.length) :
    List.zipWith (fun x y => bif t then x else y) xs ys = bif t then xs else ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> cases t <;> simp_all
  | cons x xs ih => cases ys with
    | nil => simp at h
    | cons y ys => rw [List.zipWith_cons_cons, ih ys (by simpa using h)]; cases t <;> rfl

theorem muxL_spec (c xs ys) (t : Bool) {w} (x y : BitVec w) :
    Spec (fun {R} => muxL (R := R) c xs ys)
      (fun α n => Rep α n c t ∧ RepL α n xs (bits x) ∧ RepL α n ys (bits y))
      (fun α n zs => RepL α n zs (bits (bif t then x else y))) := by
  have st : Stable (fun α n => Rep α n c t ∧ RepL α n xs (bits x) ∧ RepL α n ys (bits y)) :=
    Stable.rep.and (Stable.repL.and Stable.repL)
  unfold muxL
  refine Spec.ite (fun h => ?_) (fun _ => ?_)
  · have := beq_t h; subst this
    apply Spec.ret; intro α n _ ht hp
    have : t = true := by rw [← hp.1.2, ev0 ht]
    subst this; exact hp.2.1
  refine Spec.ite (fun h => ?_) (fun _ => ?_)
  · have := beq_t h; subst this
    apply Spec.ret; intro α n _ ht hp
    have : t = false := by rw [← hp.1.2, ev1 ht]
    subst this; exact hp.2.2
  -- the select value is a logical variable of the gate
  intro s
  have h := map2K_specP (fun a b => mux c a b) (fun x y => bif t then x else y)
    (fun α n => Rep α n c t) Stable.rep
    (fun a b x y => (mux_spec c a b t x y)) xs ys s
  obtain ⟨r, s', e, n, h⟩ := h
  refine ⟨r, s', e, n, fun α hi hp => ?_⟩
  obtain ⟨β, h1, h2, h3⟩ := h α (bits x, bits y) hi ⟨hp.1, hp.2.1, hp.2.2⟩
  refine ⟨β, h1, h2, ?_⟩
  rw [zip_mux _ _ _ (by simp)] at h3
  cases t <;> exact h3

/-- Barrel shifter over an amount given as bits, for a family of constant shifts. -/
def barK {R : Type} (sh : Nat → List Nat → List Nat) (ys : List Nat) (p : Nat) (xs : List Nat) :
    St → (List Nat → St → R) → R :=
  lrec (R := Nat → List Nat → St → (List Nat → St → R) → R) (fun _ xs s k => k xs s)
    (fun y _ ih p xs s k => muxL y (sh p xs) xs s fun xs s => ih (Nat.mul 2 p) xs s k) ys p xs

theorem barK_spec {w} (sh : Nat → List Nat → List Nat) (S : Nat → BitVec w → BitVec w)
    (C : (Nat → Bool) → Nat → Prop) (hC : Stable C) (I : BitVec w → Prop)
    (hS : ∀ α n k xs x, 0 < n → α 0 = true → C α n → I x → RepL α n xs (bits x) → RepL α n (sh k xs) (bits (S k x)))
    (hI : ∀ k x, I x → I (S k x)) (h0 : ∀ x, S 0 x = x) (ha : ∀ a b x, S a (S b x) = S (b + a) x)
    (ys p xs) :
    SpecG (fun {R} => barK (R := R) sh ys p xs)
      (fun (g : List Bool × BitVec w) α n => (C α n ∧ I g.2) ∧ RepL α n ys g.1 ∧ RepL α n xs (bits g.2))
      (fun g α n zs => RepL α n zs (bits (S (val g.1 * p) g.2))) := by
  induction ys generalizing p xs with
  | nil => exact SpecG.ret xs (fun g α n _ _ h => by rw [h.2.1.nil_inv]; simpa [val, h0] using h.2.2)
  | cons y ys ih =>
    change SpecG (fun {R} s k => muxL y (sh p xs) xs s fun xs s => barK (R := R) sh ys (2*p) xs s k) _ _
    have s0 : ∀ g : List Bool × BitVec w, Stable (fun α n => (C α n ∧ I g.2) ∧ RepL α n (y :: ys) g.1 ∧ RepL α n xs (bits g.2)) :=
      fun g => (hC.and (fun _ _ _ _ _ _ h => h)).and (Stable.repL.and Stable.repL)
    let nx : List Bool × BitVec w → BitVec w := fun g => bif g.1.headD false then S p g.2 else g.2
    refine SpecG.bind (Q := fun g α n zs => RepL α n zs (bits (nx g))) s0 ?_ (fun zs => ?_)
    · refine (SpecG.of (γ := Bool × BitVec w) (fun g => muxL_spec y (sh p xs) xs g.1 (S p g.2) g.2)).mono s0 ?_
      intro g α n hn ht h
      obtain ⟨b, bt, e, r, _⟩ := h.2.1.cons_inv
      refine ⟨(b, g.2), ⟨r, hS _ _ _ _ _ hn ht h.1.1 h.1.2 h.2.2, h.2.2⟩, fun _ _ _ _ _ _ h => ?_⟩
      simp only [nx, e]; exact h
    · refine (ih (2*p) zs).mono (fun g => (s0 g).and Stable.repL) ?_
      intro g α n _ _ ⟨h, hz⟩
      obtain ⟨b, bt, e, _, t⟩ := h.2.1.cons_inv
      have hx : I (nx g) := by
        simp only [nx]; cases g.1.headD false
        · exact h.1.2
        · exact hI _ _ h.1.2
      refine ⟨(bt, nx g), ⟨⟨h.1.1, hx⟩, t, hz⟩, fun _ _ _ _ _ _ h => ?_⟩
      have : S (val bt * (2*p)) (nx g) = S (val g.1 * p) g.2 := by
        simp only [nx, e, val, List.headD_cons]
        cases b
        · simp only [Bool.cond_false, Bool.toNat_false]; congr 1
          rw [Nat.zero_add, ← Nat.mul_assoc, Nat.mul_comm (val bt) 2]
        · simp only [Bool.cond_true, Bool.toNat_true]; rw [ha]; congr 1
          rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm (val bt) 2]
      rw [← this]; exact h

/-! ## Multiplication by shift and add -/
def mulK {R : Type} (w : Nat) (ys xs acc : List Nat) : St → (List Nat → St → R) → R :=
  lrec (R := List Nat → List Nat → St → (List Nat → St → R) → R) (fun _ acc s k => k acc s)
    (fun y _ ih xs acc s k =>
      bif Nat.beq y 1 then ih (shl w 1 xs) acc s k else
        muxL y xs (litsN w 0) s fun pp s => addK acc pp 1 s fun acc s => ih (shl w 1 xs) acc s k)
    ys xs acc

theorem addK_word {w} (xs ys) : SpecG (fun {R} => addK (R := R) xs ys 1)
    (fun (g : BitVec w × BitVec w) α n => RepL α n xs (bits g.1) ∧ RepL α n ys (bits g.2))
    (fun g α n zs => RepL α n zs (bits (g.1 + g.2))) := by
  refine (addK_spec xs ys 1).mono (fun g => Stable.repL.and Stable.repL) ?_
  intro g α n hn ht h
  refine ⟨(bits g.1, bits g.2, false), ⟨h.1, h.2, rep1 hn ht⟩, fun _ _ _ _ _ _ h => ?_⟩
  have e : addB (bits g.1) (bits g.2) false = bits (g.1 + g.2) := by
    apply bits_eq
    · rw [addB_length _ _ _ (by simp)]; simp
    · rw [val_addB _ _ _ (by simp)]; simp [BitVec.toNat_add]
  rw [← e]; exact h

theorem mulK_spec {w} (ys xs acc) :
    SpecG (fun {R} => mulK (R := R) w ys xs acc)
      (fun (g : List Bool × BitVec w × BitVec w) α n =>
        RepL α n ys g.1 ∧ RepL α n xs (bits g.2.1) ∧ RepL α n acc (bits g.2.2))
      (fun g α n zs => RepL α n zs (bits (g.2.2 + g.2.1 * BitVec.ofNat w (val g.1)))) := by
  induction ys generalizing xs acc with
  | nil => exact SpecG.ret acc (fun g α n _ _ h => by rw [h.1.nil_inv]; simpa [val] using h.2.2)
  | cons y ys ih =>
    have s0 : ∀ g : List Bool × BitVec w × BitVec w, Stable (fun α n =>
        RepL α n (y :: ys) g.1 ∧ RepL α n xs (bits g.2.1) ∧ RepL α n acc (bits g.2.2)) :=
      fun g => Stable.repL.and (Stable.repL.and Stable.repL)
    have key : ∀ (b : Bool) (t : Nat) (x a : BitVec w),
        (a + bif b then x else 0#w) + (x <<< 1) * BitVec.ofNat w t = a + x * BitVec.ofNat w (b.toNat + 2 * t) := by
      intro b t x a
      have e1 : BitVec.ofNat w (b.toNat + 2 * t) = BitVec.ofNat w b.toNat + BitVec.ofNat w 2 * BitVec.ofNat w t := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_mul]
      have e2 : x <<< 1 = x * BitVec.ofNat w 2 := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]
      rw [e1, e2, BitVec.mul_add, BitVec.mul_assoc, BitVec.add_assoc]
      cases b <;> simp
    change SpecG (fun {R} s k => bif Nat.beq y 1 then mulK (R := R) w ys (shl w 1 xs) acc s k else
      muxL y xs (litsN w 0) s fun pp s => addK acc pp 1 s fun acc s => mulK (R := R) w ys (shl w 1 xs) acc s k) _ _
    refine SpecG.ite (fun hy => ?_) (fun _ => ?_)
    · have := beq_t hy; subst this
      refine (ih (shl w 1 xs) acc).mono s0 ?_
      intro g α n hn ht h
      obtain ⟨b, bt, e, r, t⟩ := h.1.cons_inv
      refine ⟨(bt, g.2.1 <<< 1, g.2.2), ⟨t, shl_rep hn ht 1 h.2.1, h.2.2⟩, fun _ _ _ _ _ _ h => ?_⟩
      have hb : b = false := by rw [← r.2, ev1 ht]
      have := key false (val bt) g.2.1 g.2.2
      rw [e, hb, val, ← this]; simpa using h
    · refine SpecG.bind (Q := fun g α n zs => RepL α n zs (bits (bif g.1.headD false then g.2.1 else 0#w))) s0 ?_ (fun pp => ?_)
      · refine (SpecG.of (γ := Bool × BitVec w) (fun g => muxL_spec y xs (litsN w 0) g.1 g.2 0#w)).mono s0 ?_
        intro g α n hn ht h
        obtain ⟨b, bt, e, r, t⟩ := h.1.cons_inv
        refine ⟨(b, g.2.1), ⟨r, h.2.1, ?_⟩, fun _ _ _ _ _ _ h => by rw [e]; exact h⟩
        have := litsN_rep hn ht w 0
        simpa [bits] using this
      have s1 := fun g => (s0 g).and (Stable.repL (l := pp) (b := bits (bif g.1.headD false then g.2.1 else 0#w)))
      refine SpecG.bind (Q := fun g α n zs => RepL α n zs (bits (g.2.2 + bif g.1.headD false then g.2.1 else 0#w))) s1 ?_ (fun acc' => ?_)
      · refine (addK_word (w := w) acc pp).mono s1 ?_
        intro g α n _ _ h
        exact ⟨(g.2.2, _), ⟨h.1.2.2, h.2⟩, fun _ _ _ _ _ _ h => h⟩
      · refine (ih (shl w 1 xs) acc').mono (fun g => (s1 g).and Stable.repL) ?_
        intro g α n hn ht ⟨⟨h, _⟩, ha⟩
        obtain ⟨b, bt, e, r, t⟩ := h.1.cons_inv
        refine ⟨(bt, g.2.1 <<< 1, _), ⟨t, shl_rep hn ht 1 h.2.1, ha⟩, fun _ _ _ _ _ _ h => ?_⟩
        rw [e, val, ← key b (val bt) g.2.1 g.2.2]; rw [e] at h; exact h

/-! ## Fresh words and opaque operations -/
def freshLits (w n : Nat) : List Nat :=
  nrec (R := Nat → List Nat) (fun _ => []) (fun _ ih n => Nat.mul 2 n :: ih (Nat.succ n)) w n
def freshL (w : Nat) : M (List Nat) := fun s k =>
  force s.n fun n => k (freshLits w n) ⟨Nat.add n w, s.cs, s.tb⟩

theorem freshLits_rep (β : Nat → Bool) (m w n v : Nat) (hm : n + w ≤ m)
    (h : ∀ i, i < w → β (n + i) = v.testBit i) : RepL β m (freshLits w n) (bitsN w v) := by
  induction w generalizing n v with
  | zero => exact .nil
  | succ w ih =>
    refine .cons ⟨?_, ?_⟩ (ih (n+1) (v/2) (by omega) (fun i hi => ?_))
    · show 2 * n / 2 < m; omega
    · show ev β (2 * n) = _
      have h0 := h 0 (by omega)
      have e1 : 2 * n / 2 = n := by omega
      have e2 : 2 * n % 2 = 0 := by omega
      simp only [Nat.add_zero, Nat.testBit_zero] at h0
      simp [ev, e1, e2, h0, Bool.beq_eq_decide_eq]
    · have := h (i+1) (by omega)
      rw [Nat.testBit_succ] at this
      rw [← this]; congr 1; omega

theorem freshL_spec {w} (P) (x : BitVec w) :
    Spec (freshL w) P (fun α n zs => RepL α n zs (bits x)) := by
  intro s
  refine ⟨freshLits w s.n, ⟨s.n + w, s.cs, s.tb⟩, fun R k => by simp [freshL], Nat.le_add_right _ _, ?_⟩
  intro α hi _
  let β : Nat → Bool := fun v => if v < s.n then α v else x.getLsbD (v - s.n)
  have ha : Agree α β s.n := fun v hv => by simp only [β]; rw [ite_eq_left hv]
  refine ⟨β, ⟨Nat.lt_of_lt_of_le hi.pos (Nat.le_add_right _ _), ?_, ?_, ?_, ?_⟩, ha, ?_⟩
  · rw [ha 0 hi.pos]; exact hi.tt
  · exact fun g hg c hc l hl => Nat.lt_of_lt_of_le (hi.lt g hg c hc l hl) (Nat.le_add_right _ _)
  · intro g hg c hc
    obtain ⟨l, hl, e⟩ := hi.ok g hg c hc
    exact ⟨l, hl, by rw [ev_agree ha (hi.lt g hg c hc l hl)]; exact e⟩
  · exact fun e he => (hi.tb e he).mono (Nat.le_add_right _ _) ha
  · refine freshLits_rep β _ w s.n _ (Nat.le_refl _) (fun i hi => ?_)
    simp only [β]; rw [ite_eq_right (by omega)]; simp [BitVec.getLsbD]

/-- Add a group of clauses already implied by the precondition. -/
def emit (g : List (List Nat)) : M Unit := fun s k => k () ⟨s.n, g :: s.cs, s.tb⟩
theorem emit_spec {γ} (cl) (P : γ → _ → _ → Prop)
    (h : ∀ g α n, P g α n → ∀ c ∈ cl, (∀ l ∈ c, l/2 < n) ∧ ∃ l ∈ c, ev α l = true) :
    SpecG (emit cl) P (fun _ _ _ _ => True) := by
  intro s
  refine ⟨(), ⟨s.n, cl :: s.cs, s.tb⟩, fun _ _ => rfl, Nat.le_refl _, fun α g hi hp => ?_⟩
  have hg := h g α s.n hp
  refine ⟨α, ⟨hi.pos, hi.tt, ?_, ?_, hi.tb⟩, Agree.refl _ _, trivial⟩
  · intro g hg' c hc
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact (hg c hc).1
    · exact hi.lt g hg' c hc
  · intro g hg' c hc
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact (hg c hc).2
    · exact hi.ok g hg' c hc

/-- Clauses `¬r ∨ (x ↔ y)` for paired literals. -/
def eqCl (r : Nat) (xs ys : List Nat) : List (List Nat) :=
  lrec (R := List Nat → List (List Nat)) (fun _ => []) (fun x _ ih ys =>
    List.casesOn ys [] fun y ys => [neg r, neg x, y] :: [neg r, x, neg y] :: ih ys) xs ys
theorem eqCl_ok {α n r b bs} (hr : Rep α n r b) (xs ys) (cs : List Bool) (hx : RepL α n xs bs) (hy : RepL α n ys cs)
    (h : b = true → bs = cs) : ∀ c ∈ eqCl r xs ys, (∀ l ∈ c, l/2 < n) ∧ ∃ l ∈ c, ev α l = true := by
  induction hx generalizing ys cs with
  | nil => intro c hc; cases hc
  | @cons x bx xs bs h1 h2 ih =>
    cases hy with
    | nil => intro c hc; cases hc
    | @cons y by' ys cs h3 h4 =>
      have h' : b = true → bx = by' ∧ bs = cs := fun e => by simpa using h e
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · simp only [Rep] at hr h1 h3
        simp [ev_neg, neg_div, hr, h1, h3]
        cases b <;> simp_all
      rcases List.mem_cons.mp hc with rfl | hc
      · simp only [Rep] at hr h1 h3
        simp [ev_neg, neg_div, hr, h1, h3]
        cases b <;> simp_all
      · exact ih ys cs h4 (fun e => (h' e).2) c hc

def congK {R : Type} (tag : Nat) (xs ys zs : List Nat) (es : List Ent) : St → (Unit → St → R) → R :=
  lrec (R := St → (Unit → St → R) → R) (fun s k => k () s) (fun e _ ih s k =>
    bif Nat.beq e.tag tag then
      eqK xs e.xs 0 s fun r s => eqK ys e.ys r s fun r s => emit (eqCl r zs e.zs) s fun _ s => ih s k
    else ih s k) es

theorem bits_inj {w v} {x : BitVec w} {y : BitVec v} (h : bits x = bits y) : w = v ∧ x.toNat = y.toNat := by
  refine ⟨by simpa using congrArg List.length h, by simpa using congrArg val h⟩

theorem congK_spec {w} (tag xs ys zs es) :
    SpecG (fun {R} => congK (R := R) tag xs ys zs es)
      (fun (g : BitVec w × BitVec w) α n => (∀ e ∈ es, EntOk α n sem e) ∧ RepL α n xs (bits g.1) ∧
        RepL α n ys (bits g.2) ∧ RepL α n zs (bits (sem tag w g.1 g.2)))
      (fun _ _ _ _ => True) := by
  induction es with
  | nil => exact SpecG.ret () (fun _ _ _ _ _ _ => trivial)
  | cons e es ih =>
    have es0 : ∀ l : List Ent, Stable (fun α n => ∀ e' ∈ l, EntOk α n sem e') :=
      fun _ _ _ _ _ hn ha h e he => (h e he).mono hn ha
    have s0 : ∀ g : BitVec w × BitVec w, Stable (fun α n => (∀ e' ∈ e :: es, EntOk α n sem e') ∧ RepL α n xs (bits g.1) ∧
        RepL α n ys (bits g.2) ∧ RepL α n zs (bits (sem tag w g.1 g.2))) :=
      fun g => (es0 _).and (Stable.repL.and (Stable.repL.and Stable.repL))
    change SpecG (fun {R} s k => bif Nat.beq e.tag tag then
      eqK xs e.xs 0 s fun r s => eqK ys e.ys r s fun r s => emit (eqCl r zs e.zs) s fun _ s => congK (R := R) tag xs ys zs es s k
      else congK (R := R) tag xs ys zs es s k) _ _
    refine SpecG.ite (fun ht => ?_) (fun _ => ?_)
    · have et := beq_t ht
      let G := (BitVec w × BitVec w) × (Σ v, BitVec v × BitVec v)
      let P : G → (Nat → Bool) → Nat → Prop := fun g α n =>
        ((∀ e ∈ es, EntOk α n sem e) ∧ RepL α n xs (bits g.1.1) ∧
          RepL α n ys (bits g.1.2) ∧ RepL α n zs (bits (sem tag w g.1.1 g.1.2))) ∧
        RepL α n e.xs (bits g.2.2.1) ∧ RepL α n e.ys (bits g.2.2.2) ∧
        RepL α n e.zs (bits (sem tag g.2.1 g.2.2.1 g.2.2.2))
      have sP : ∀ g : G, Stable (P g) := fun g =>
        ((es0 _).and
          (Stable.repL.and (Stable.repL.and Stable.repL))).and (Stable.repL.and (Stable.repL.and Stable.repL))
      suffices h : SpecG (fun {R} s k =>
          eqK xs e.xs 0 s fun r s => eqK ys e.ys r s fun r s => emit (eqCl r zs e.zs) s fun _ s =>
            congK (R := R) tag xs ys zs es s k) P (fun _ _ _ _ => True) by
        refine h.mono s0 ?_
        intro g α n _ _ hg
        obtain ⟨v, x, y, h1, h2, h3⟩ := hg.1 e List.mem_cons_self
        exact ⟨(g, ⟨v, x, y⟩), ⟨⟨fun e he => hg.1 e (List.mem_cons_of_mem _ he), hg.2⟩, h1, h2, et ▸ h3⟩,
          fun _ _ _ _ _ _ _ => trivial⟩
      refine SpecG.bind (Q := fun g α n r => Rep α n r (bits g.1.1 == bits g.2.2.1)) sP ?_ (fun r => ?_)
      · refine (eqK_spec xs e.xs 0).mono sP ?_
        intro g α n hn ht h
        exact ⟨(bits g.1.1, bits g.2.2.1, true), ⟨h.1.2.1, h.2.1, rep0 hn ht⟩,
          fun _ _ _ _ _ _ h => by simpa using h⟩
      have s1 := fun g : G => (sP g).and (Stable.rep (l := r) (b := bits g.1.1 == bits g.2.2.1))
      refine SpecG.bind (Q := fun g α n r => Rep α n r
        ((bits g.1.1 == bits g.2.2.1) && (bits g.1.2 == bits g.2.2.2))) s1 ?_ (fun q => ?_)
      · refine (eqK_spec ys e.ys r).mono s1 ?_
        intro g α n hn ht h
        exact ⟨(bits g.1.2, bits g.2.2.2, _), ⟨h.1.1.2.2.1, h.1.2.2.1, h.2⟩, fun _ _ _ _ _ _ h => h⟩
      have s2 := fun g : G => (s1 g).and (Stable.rep (l := q)
        (b := (bits g.1.1 == bits g.2.2.1) && (bits g.1.2 == bits g.2.2.2)))
      refine SpecG.bind s2 (emit_spec _ _ ?_) (fun _ => ?_)
      · intro g α n h
        refine eqCl_ok h.2 _ _ _ h.1.1.1.2.2.2 h.1.1.2.2.2 (fun hb => ?_)
        simp only [Bool.and_eq_true, beq_iff_eq] at hb
        obtain ⟨⟨x, y⟩, v, x', y'⟩ := g
        obtain ⟨rfl, hx⟩ := bits_inj hb.1
        obtain ⟨_, hy⟩ := bits_inj hb.2
        rw [BitVec.eq_of_toNat_eq hx, BitVec.eq_of_toNat_eq hy]
      · refine ih.mono (fun g => (s2 g).and Stable.triv) ?_
        intro g α n _ _ h
        exact ⟨g.1, h.1.1.1.1, fun _ _ _ _ _ _ _ => trivial⟩
    · exact ih.mono s0 (fun g α n _ _ h => ⟨g, ⟨fun e he => h.1 e (List.mem_cons_of_mem _ he), h.2⟩, fun _ _ _ _ _ _ _ => trivial⟩)

/-- Result of a word operation left uninterpreted up to congruence. -/
def opq {R : Type} (tag w : Nat) (xs ys : List Nat) : St → (List Nat → St → R) → R := fun s k =>
  freshL w s fun zs s => congK tag xs ys zs s.tb s fun _ s => k zs ⟨s.n, s.cs, ⟨tag, xs, ys, zs⟩ :: s.tb⟩

theorem opq_spec {w} (tag xs ys) (x y : BitVec w) :
    Spec (fun {R} => opq (R := R) tag w xs ys)
      (fun α n => RepL α n xs (bits x) ∧ RepL α n ys (bits y))
      (fun α n zs => RepL α n zs (bits (sem tag w x y))) := by
  intro s
  have sP : Stable (fun α n => RepL α n xs (bits x) ∧ RepL α n ys (bits y)) := Stable.repL.and Stable.repL
  obtain ⟨zs, s1, e1, n1, h1⟩ := freshL_spec (w := w)
    (fun α n => RepL α n xs (bits x) ∧ RepL α n ys (bits y)) (sem tag w x y) s
  obtain ⟨u, s2, e2, n2, h2⟩ := (congK_spec (w := w) tag xs ys zs s1.tb).at (x, y) s1
  refine ⟨zs, ⟨s2.n, s2.cs, ⟨tag, xs, ys, zs⟩ :: s2.tb⟩, fun R k => (e1 R _).trans (e2 R _),
    Nat.le_trans n1 n2, fun α hi hp => ?_⟩
  obtain ⟨β, ib, ab, qb⟩ := h1 α hi hp
  have hp1 := sP _ _ _ _ n1 ab hp
  obtain ⟨γ, ig, ag, _⟩ := h2 β ib ⟨ib.tb, hp1.1, hp1.2, qb⟩
  have hp2 := sP _ _ _ _ n2 ag hp1
  refine ⟨γ, ⟨ig.pos, ig.tt, ig.lt, ig.ok, ?_⟩, fun v hv => ?_, qb.mono n2 ag⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨w, x, y, hp2.1, hp2.2, qb.mono n2 ag⟩
    · exact ig.tb e he
  · rw [ag v (Nat.lt_of_lt_of_le hv n1), ab v hv]

/-- Opaque product: also compared with earlier products in swapped order. -/
def opqC {R : Type} (w : Nat) (xs ys : List Nat) : St → (List Nat → St → R) → R := fun s k =>
  freshL w s fun zs s => congK 0 xs ys zs s.tb s fun _ s => congK 0 ys xs zs s.tb s fun _ s =>
    k zs ⟨s.n, s.cs, ⟨0, xs, ys, zs⟩ :: s.tb⟩

theorem opqC_spec {w} (xs ys) (x y : BitVec w) :
    Spec (fun {R} => opqC (R := R) w xs ys)
      (fun α n => RepL α n xs (bits x) ∧ RepL α n ys (bits y))
      (fun α n zs => RepL α n zs (bits (x * y))) := by
  intro s
  have sP : Stable (fun α n => RepL α n xs (bits x) ∧ RepL α n ys (bits y)) := Stable.repL.and Stable.repL
  obtain ⟨zs, s1, e1, n1, h1⟩ := freshL_spec (w := w)
    (fun α n => RepL α n xs (bits x) ∧ RepL α n ys (bits y)) (x * y) s
  obtain ⟨u, s2, e2, n2, h2⟩ := (congK_spec (w := w) 0 xs ys zs s1.tb).at (x, y) s1
  obtain ⟨v, s3, e3, n3, h3⟩ := (congK_spec (w := w) 0 ys xs zs s2.tb).at (y, x) s2
  refine ⟨zs, ⟨s3.n, s3.cs, ⟨0, xs, ys, zs⟩ :: s3.tb⟩, fun R k => (e1 R _).trans ((e2 R _).trans (e3 R _)),
    Nat.le_trans n1 (Nat.le_trans n2 n3), fun α hi hp => ?_⟩
  obtain ⟨β, ib, ab, qb⟩ := h1 α hi hp
  have hp1 := sP _ _ _ _ n1 ab hp
  obtain ⟨γ, ig, ag, _⟩ := h2 β ib ⟨ib.tb, hp1.1, hp1.2, qb⟩
  have hp2 := sP _ _ _ _ n2 ag hp1
  have q2 := qb.mono n2 ag
  obtain ⟨δ, id', ad, _⟩ := h3 γ ig ⟨ig.tb, hp2.2, hp2.1, by
    show RepL γ s2.n zs (bits (y * x)); rw [BitVec.mul_comm]; exact q2⟩
  have hp3 := sP _ _ _ _ n3 ad hp2
  have q3 := q2.mono n3 ad
  refine ⟨δ, ⟨id'.pos, id'.tt, id'.lt, id'.ok, ?_⟩, fun v hv => ?_, q3⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨w, x, y, hp3.1, hp3.2, q3⟩
    · exact id'.tb e he
  · rw [ad v (by omega), ag v (by omega), ab v hv]

/-! ## Expressions -/
/-- Literal list all constant. -/
def allC (xs : List Nat) : Bool := lrec true (fun x _ ih => bif Nat.ble x 1 then ih else false) xs

/-- Multiply: constants and mode 1 are expanded, other products stay opaque. -/
def mulW {R : Type} (mode w : Nat) (xs ys : List Nat) : St → (List Nat → St → R) → R := fun s k =>
  bif allC ys then mulK w ys xs (litsN w 0) s k else
  bif allC xs then mulK w xs ys (litsN w 0) s k else
  bif Nat.beq mode 1 then mulK w ys xs (litsN w 0) s k else opqC w xs ys s k

def lastL (xs : List Nat) : Nat := lrec (R := Nat → Nat) (fun d => d) (fun x _ ih _ => ih x) xs 1
def negL (xs : List Nat) : List Nat := lrec [] (fun x _ ih => neg x :: ih) xs
def appL (xs ys : List Nat) : List Nat := lrec ys (fun x _ ih => x :: ih) xs
def varL (w v : Nat) : List Nat := freshLits w v

def rotL (w r : Nat) (xs : List Nat) : List Nat := tp w 1 (appL (dropK r xs) (tp r 1 xs))

/-- Bits of shared words: atom index, width, literals. -/
abbrev Env := List (Nat × Nat × List Nat)
def look {R : Type} (env : Env) (idx w : Nat) (found : List Nat → R) (nf : Unit → R) : R :=
  lrec (R := Unit → R) nf (fun d _ ih _ => bif Nat.beq d.1 idx then
    (bif Nat.beq d.2.1 w then found d.2.2 else nf ()) else ih ()) env ()

/-- `K` atoms of at most `W` bits occupy variables `1 .. K*W`. -/
def blastE {R : Type} (mode K W : Nat) (env : Env) {w : Nat} (e : BVExpr w) : St → (List Nat → St → R) → R :=
  match e with
  | .var idx => fun s k => look env idx w (fun ls => k ls s) fun _ =>
    bif Nat.blt idx K then (bif Nat.ble w W then k (varL w (Nat.succ (Nat.mul idx W))) s else freshL w s k)
    else freshL w s k
  | .const v => fun s k => k (litsN w v.toNat) s
  | .extract (w := _) start len e => fun s k =>
    blastE mode K W env e s fun xs s => k (tp len 1 (dropK start xs)) s
  | .bin x op y => fun s k => blastE mode K W env x s fun xs s => blastE mode K W env y s fun ys s =>
    match op with
    | .and => map2K (and2 · ·) xs ys s k
    | .or => map2K (or2 · ·) xs ys s k
    | .xor => map2K (xor2 · ·) xs ys s k
    | .add => addK xs ys 1 s k
    | .mul => mulW mode w xs ys s k
    | .udiv => opq 1 w xs ys s k
    | .umod => opq 2 w xs ys s k
  | .un op x => fun s k => blastE mode K W env x s fun xs s =>
    match op with
    | .not => k (negL xs) s
    | .arithShiftRightConst n => k (shr w (lastL xs) n xs) s
    | .rotateLeft n => k (rotL w (Nat.sub w (Nat.mod n w)) xs) s
    | .rotateRight n => k (rotL w (Nat.mod n w) xs) s
    | _ => freshL w s k
  | .append hi lo _ => fun s k => blastE mode K W env hi s fun hs s => blastE mode K W env lo s fun ls s =>
    k (appL ls hs) s
  | .replicate _ _ _ => fun s k => freshL w s k
  | .shiftLeft x y => fun s k => blastE mode K W env x s fun xs s => blastE mode K W env y s fun ys s =>
    barK (shl w) ys 1 xs s k
  | .shiftRight x y => fun s k => blastE mode K W env x s fun xs s => blastE mode K W env y s fun ys s =>
    barK (shr w 1) ys 1 xs s k
  | .arithShiftRight x y => fun s k => blastE mode K W env x s fun xs s => blastE mode K W env y s fun ys s =>
    barK (shr w (lastL xs)) ys 1 xs s k

/-- Atom bits have their assigned values, and shared words have their bits. -/
def Base (f : BVExpr.Assignment) (K W : Nat) (env : Env) (α : Nat → Bool) (n : Nat) : Prop :=
  (1 + K * W ≤ n ∧ ∀ i, i < K → ∀ j, j < W → α (1 + i * W + j) = (f.get i).bv.getLsbD j) ∧
  ∀ d ∈ env, RepL α n d.2.2 (bits ((BVExpr.var d.1 : BVExpr d.2.1).eval f))

theorem Base.stable (f K W env) : Stable (Base f K W env) := by
  intro α β n m hn ha ⟨⟨h1, h2⟩, h3⟩
  refine ⟨⟨Nat.le_trans h1 hn, fun i hi j hj => ?_⟩, fun d hd => (h3 d hd).mono hn ha⟩
  rw [ha, h2 i hi j hj]
  have : i * W + W ≤ K * W := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  omega

theorem look_spec (f K W env) (idx w : Nat) (m : M (List Nat))
    (h : Spec m (Base f K W env) (fun α n zs => RepL α n zs (bits ((BVExpr.var idx : BVExpr w).eval f)))) :
    Spec (fun {R} s k => look (R := R) env idx w (fun ls => k ls s) fun _ => m s k) (Base f K W env)
      (fun α n zs => RepL α n zs (bits ((BVExpr.var idx : BVExpr w).eval f))) := by
  suffices g : ∀ l : Env, (∀ d ∈ l, d ∈ env) →
      Spec (fun {R} s k => look (R := R) l idx w (fun ls => k ls s) fun _ => m s k) (Base f K W env)
      (fun α n zs => RepL α n zs (bits ((BVExpr.var idx : BVExpr w).eval f))) from g env (fun _ h => h)
  intro l
  induction l with
  | nil => intro _; exact h
  | cons d l ih =>
    intro hl
    change Spec (fun {R} s k => bif Nat.beq d.1 idx then
      (bif Nat.beq d.2.1 w then k d.2.2 s else m s k) else look (R := R) l idx w (fun ls => k ls s) fun _ => m s k) _ _
    refine Spec.ite (fun h1 => Spec.ite (fun h2 => ?_) (fun _ => h)) (fun _ => ih (fun d hd => hl d (List.mem_cons_of_mem _ hd)))
    refine Spec.ret _ (fun α n _ _ hb => ?_)
    have := hb.2 d (hl d List.mem_cons_self)
    have e1 := beq_t h1; have e2 := beq_t h2; subst e1; subst e2; exact this

theorem mulW_spec {w} (mode xs ys) (x y : BitVec w) :
    Spec (fun {R} => mulW (R := R) mode w xs ys)
      (fun α n => RepL α n xs (bits x) ∧ RepL α n ys (bits y))
      (fun α n zs => RepL α n zs (bits (x * y))) := by
  have sP : Stable (fun α n => RepL α n xs (bits x) ∧ RepL α n ys (bits y)) := Stable.repL.and Stable.repL
  have z : ∀ {α n}, 0 < n → α 0 = true → RepL α n (litsN w 0) (bits (0#w)) := by
    intro α n hn ht; have := litsN_rep hn ht w 0; simpa [bits] using this
  have go : ∀ (as bs : List Nat) (a b : BitVec w), Spec (fun {R} => mulK (R := R) w as bs (litsN w 0))
      (fun α n => RepL α n as (bits a) ∧ RepL α n bs (bits b)) (fun α n zs => RepL α n zs (bits (b * a))) := by
    intro as bs a b s
    obtain ⟨r, s', e, n, h⟩ := mulK_spec (w := w) as bs (litsN w 0) s
    refine ⟨r, s', e, n, fun α hi hp => ?_⟩
    obtain ⟨β, h1, h2, h3⟩ := h α (bits a, b, 0#w) hi ⟨hp.1, hp.2, z hi.pos hi.tt⟩
    exact ⟨β, h1, h2, by simpa using h3⟩
  unfold mulW
  refine Spec.ite (fun _ => (go ys xs y x).mono (fun _ _ h => ⟨h.2, h.1⟩) (fun _ _ _ _ h => h) sP) (fun _ => ?_)
  refine Spec.ite (fun _ => (go xs ys x y).mono (fun _ _ h => h) (fun _ _ _ _ h => by rw [BitVec.mul_comm]; exact h) sP) (fun _ => ?_)
  refine Spec.ite (fun _ => (go ys xs y x).mono (fun _ _ h => ⟨h.2, h.1⟩) (fun _ _ _ _ h => h) sP) (fun _ => ?_)
  exact opqC_spec xs ys x y


theorem zip_bits {w} (op : Bool → Bool → Bool) (x y z : BitVec w)
    (h : ∀ i, i < w → z.getLsbD i = op (x.getLsbD i) (y.getLsbD i)) :
    List.zipWith op (bits x) (bits y) = bits z := by
  apply bits_ext _ _ (by simp)
  intro i hi
  rw [List.getElem?_zipWith, bits_get, bits_get, h i hi]; simp [hi]

theorem appL_eq (xs ys) : appL xs ys = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) ih

theorem negL_rep {α n w xs} {x : BitVec w} (h : RepL α n xs (bits x)) : RepL α n (negL xs) (bits (~~~x)) := by
  have e : (bits x).map (!·) = bits (~~~x) := by
    apply bits_ext _ _ (by simp)
    intro i hi
    rw [List.getElem?_map, bits_get]; simp [hi]
  rw [← e]
  generalize bits x = bs at h
  clear e
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons h1.neg ih

theorem lastL_rep {α n w xs} {x : BitVec w} (hn : 0 < n) (ht : α 0 = true) (h : RepL α n xs (bits x)) :
    Rep α n (lastL xs) x.msb := by
  have gen : ∀ xs bs d b, RepL α n xs bs → Rep α n d b →
      Rep α n (lrec (R := Nat → Nat) (fun d => d) (fun x _ ih _ => ih x) xs d) (bs.getLast?.getD b) := by
    intro xs bs d b h hd
    induction h generalizing d b with
    | nil => simpa using hd
    | @cons l c ls bs h1 h2 ih =>
      have := ih l c h1
      rw [List.getLast?_cons]; exact this
  have := gen xs (bits x) 1 false h (rep1 hn ht)
  have e : (bits x).getLast?.getD false = x.msb := by
    rw [List.getLast?_eq_getElem?, bits_length, bits_get, BitVec.msb_eq_getLsbD_last]
    by_cases hw : w = 0
    · subst hw; simp
    · rw [ite_eq_left (by omega)]; rfl
  rw [← e]; exact this

theorem rotL_rep {α n w} (hn : 0 < n) (ht : α 0 = true) {xs} {x y : BitVec w} (r) (hr : r ≤ w)
    (h : RepL α n xs (bits x))
    (hy : ∀ i, i < w → y.getLsbD i = if i < w - r then x.getLsbD (r + i) else x.getLsbD (i - (w - r))) :
    RepL α n (rotL w r xs) (bits y) := by
  have e : tp w false ((bits x).drop r ++ tp r false (bits x)) = bits y := by
    apply bits_ext _ _ (tp_length ..)
    intro i hi
    rw [tp_get, ite_eq_left hi, hy i hi, List.getElem?_append]
    simp only [List.length_drop, bits_length, List.getElem?_drop]
    by_cases h : i < w - r
    · simp only [h, ite_true, bits_get]; rw [ite_eq_left (by omega)]; rfl
    · simp only [h, ite_false, tp_get, bits_get]
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]; rfl
  rw [← e]; unfold rotL; rw [appL_eq, dropK_eq]
  exact tp_rep (rep1 hn ht) w ((h.drop r).append (tp_rep (rep1 hn ht) r h))

theorem blastE_spec (f : BVExpr.Assignment) (mode K W env) {w} (e : BVExpr w) :
    Spec (fun {R} => blastE (R := R) mode K W env e) (Base f K W env)
      (fun α n zs => RepL α n zs (bits (e.eval f))) := by
  have sB := Base.stable f K W env
  have two : ∀ {w1 w2 w3} (x : BVExpr w1) (y : BVExpr w2) (g : List Nat → List Nat → M (List Nat)) (z : BitVec w3),
      Spec (fun {R} => blastE (R := R) mode K W env x) (Base f K W env) (fun α n zs => RepL α n zs (bits (x.eval f))) →
      Spec (fun {R} => blastE (R := R) mode K W env y) (Base f K W env) (fun α n zs => RepL α n zs (bits (y.eval f))) →
      (∀ xs ys, Spec (g xs ys) (fun α n => RepL α n xs (bits (x.eval f)) ∧ RepL α n ys (bits (y.eval f)))
        (fun α n zs => RepL α n zs (bits z))) →
      Spec (fun {R} s k => blastE (R := R) mode K W env x s fun xs s => blastE mode K W env y s fun ys s => g xs ys s k)
        (Base f K W env) (fun α n zs => RepL α n zs (bits z)) := by
    intro w1 w2 w3 x y g z hx hy hg
    refine Spec.bind sB hx (fun xs => ?_)
    refine Spec.bind (sB.and Stable.repL) (hy.mono (fun _ _ h => h.1) (fun _ _ _ _ h => h) (sB.and Stable.repL)) (fun ys => ?_)
    exact (hg xs ys).mono (fun _ _ h => ⟨h.1.2, h.2⟩) (fun _ _ _ _ h => h) ((sB.and Stable.repL).and Stable.repL)
  have fr : ∀ {w} (x : BitVec w) P, Spec (freshL w) P (fun α n zs => RepL α n zs (bits x)) := fun x P => freshL_spec P x
  induction e with
  | @var w idx =>
    unfold blastE
    refine look_spec f K W env idx w _ ?_
    refine Spec.ite (fun h1 => ?_) (fun _ => fr _ _)
    refine Spec.ite (fun h2 => ?_) (fun _ => fr _ _)
    have h1 : idx < K := Nat.blt_eq.mp h1
    have h2 : w ≤ W := Nat.ble_eq.mp h2
    refine Spec.ret _ (fun α n _ _ h => ?_)
    rw [BVExpr.eval_var]
    have hm : idx * W + W ≤ K * W := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
    have := h.1.1
    refine freshLits_rep α n w (idx * W + 1) _ (by omega) (fun i hi => ?_)
    have := h.1.2 idx h1 i (by omega)
    rw [Nat.add_comm 1] at this
    rw [this]
    have e2 : ((f.get idx).bv.truncate w).getLsbD i = (f.get idx).bv.getLsbD i := by simp [hi]
    rw [← e2]; rfl
  | const v => unfold blastE; exact Spec.ret _ (fun α n hn ht _ => litsN_rep hn ht _ _)
  | @extract w start len e ih =>
    unfold blastE
    refine Spec.bind sB ih (fun xs => Spec.ret _ (fun α n hn ht h => ?_))
    have e : tp len false ((bits (e.eval f)).drop start) = bits ((BVExpr.extract start len e).eval f) := by
      apply bits_ext _ _ (tp_length ..)
      intro i hi
      rw [tp_get, ite_eq_left hi, List.getElem?_drop, bits_get, BVExpr.eval_extract, BitVec.getLsbD_extractLsb']
      by_cases h : start + i < w
      · rw [ite_eq_left h]; simp [hi]
      · rw [ite_eq_right h, BitVec.getLsbD_of_ge _ (start + i) (by omega)]; simp
    rw [← e, dropK_eq]
    exact tp_rep (rep1 hn ht) _ (h.2.drop _)
  | @bin w x op y ihx ihy =>
    cases op <;> unfold blastE
    case and =>
      refine two x y (fun xs ys {R} => map2K (R := R) (and2 · ·) xs ys) _ ihx ihy (fun xs ys => ?_)
      have := (map2K_spec (fun a b => and2 a b) _ and2_spec xs ys).at (bits (x.eval f), bits (y.eval f))
      rw [zip_bits _ _ _ (x.eval f &&& y.eval f) (by simp)] at this; exact this
    case or =>
      refine two x y (fun xs ys {R} => map2K (R := R) (or2 · ·) xs ys) _ ihx ihy (fun xs ys => ?_)
      have := (map2K_spec (fun a b => or2 a b) _ or2_spec xs ys).at (bits (x.eval f), bits (y.eval f))
      rw [zip_bits _ _ _ (x.eval f ||| y.eval f) (by simp)] at this; exact this
    case xor =>
      refine two x y (fun xs ys {R} => map2K (R := R) (xor2 · ·) xs ys) _ ihx ihy (fun xs ys => ?_)
      have := (map2K_spec (fun a b => xor2 a b) _ xor2_spec xs ys).at (bits (x.eval f), bits (y.eval f))
      rw [zip_bits _ _ _ (x.eval f ^^^ y.eval f) (by simp)] at this; exact this
    case add =>
      refine two x y (fun xs ys {R} => addK (R := R) xs ys 1) _ ihx ihy (fun xs ys => ?_)
      exact (addK_word xs ys).at (x.eval f, y.eval f)
    case mul =>
      refine two x y (fun xs ys {R} => mulW (R := R) mode w xs ys) _ ihx ihy (fun xs ys => ?_)
      exact mulW_spec mode xs ys _ _
    case udiv =>
      refine two x y (fun xs ys {R} => opq (R := R) 1 w xs ys) _ ihx ihy (fun xs ys => ?_)
      exact opq_spec 1 xs ys _ _
    case umod =>
      refine two x y (fun xs ys {R} => opq (R := R) 2 w xs ys) _ ihx ihy (fun xs ys => ?_)
      exact opq_spec 2 xs ys _ _
  | @un w op x ih =>
    unfold blastE
    refine Spec.bind sB ih (fun xs => ?_)
    cases op
    case not => exact Spec.ret _ (fun α n _ _ h => negL_rep h.2)
    case arithShiftRightConst k =>
      refine Spec.ret _ (fun α n hn ht h => shr_rep k (lastL_rep hn ht h.2) h.2 (fun i hi => ?_))
      show (BitVec.sshiftRight (x.eval f) k).getLsbD i = _
      rw [BitVec.getLsbD_sshiftRight]
      have : ¬ w ≤ i := by omega
      simp [this, Nat.add_comm k i]
    case rotateLeft k =>
      refine Spec.ret _ (fun α n hn ht h => ?_)
      by_cases hw : w = 0
      · subst hw; have := h.2; exact .nil
      have hk : k % w < w := Nat.mod_lt _ (by omega)
      refine rotL_rep hn ht (w - k % w) (by omega) h.2 (fun i hi => ?_)
      show (BitVec.rotateLeft (x.eval f) k).getLsbD i = _
      rw [BitVec.getLsbD_rotateLeft]
      have : w - (w - k % w) = k % w := by omega
      rw [this]; by_cases h : i < k % w <;> simp [h, hi]
    case rotateRight k =>
      refine Spec.ret _ (fun α n hn ht h => ?_)
      by_cases hw : w = 0
      · subst hw; have := h.2; exact .nil
      have hk : k % w < w := Nat.mod_lt _ (by omega)
      refine rotL_rep hn ht (k % w) (by omega) h.2 (fun i hi => ?_)
      show (BitVec.rotateRight (x.eval f) k).getLsbD i = _
      rw [BitVec.getLsbD_rotateRight]
      by_cases h : i < w - k % w <;> simp [h, hi]
    all_goals exact fr _ _
  | @append l r w hi lo h ih1 ih2 =>
    unfold blastE
    refine two hi lo (fun hs ls {R} s k => k (appL ls hs) s) _ ih1 ih2 (fun hs ls => Spec.ret _ (fun α n _ _ hh => ?_))
    subst h
    have e : bits (lo.eval f) ++ bits (hi.eval f) = bits ((BVExpr.append hi lo rfl).eval f) := by
      apply bits_ext _ _ (by simp; omega)
      intro i hi
      rw [BVExpr.eval_append, BitVec.getLsbD_append, List.getElem?_append, bits_length]
      by_cases h : i < r
      · simp only [h, ite_true, bits_get]
      · simp only [h, ite_false, bits_get]; rw [ite_eq_left (by omega)]
    rw [← e, appL_eq]; exact hh.2.append hh.1
  | replicate n e h ih => unfold blastE; exact fr _ _
  | @shiftLeft m n x y ihx ihy =>
    unfold blastE
    refine two x y (fun xs ys {R} => barK (R := R) (shl m) ys 1 xs) _ ihx ihy (fun xs ys => ?_)
    have := (barK_spec (w := m) (shl m) (fun k x => x <<< k) (fun _ _ => True) Stable.triv (fun _ => True)
      (fun α n k xs x hn ht _ _ h => shl_rep hn ht k h) (fun _ _ _ => trivial) BitVec.shiftLeft_zero
      (fun a b x => (BitVec.shiftLeft_add x b a).symm) ys 1 xs).at (bits (y.eval f), x.eval f)
    refine this.mono (fun _ _ h => ⟨⟨trivial, trivial⟩, h.2, h.1⟩) (fun _ _ _ _ h => ?_) (Stable.repL.and Stable.repL)
    simpa using h
  | @shiftRight m n x y ihx ihy =>
    unfold blastE
    refine two x y (fun xs ys {R} => barK (R := R) (shr m 1) ys 1 xs) _ ihx ihy (fun xs ys => ?_)
    have := (barK_spec (w := m) (shr m 1) (fun k x => x >>> k) (fun _ _ => True) Stable.triv (fun _ => True)
      (fun α n k xs x hn ht _ _ h => shr_rep k (rep1 hn ht) h (fun i hi => by
        rw [BitVec.getLsbD_ushiftRight, Nat.add_comm]
        split
        · rfl
        · exact BitVec.getLsbD_of_ge _ _ (by omega))) (fun _ _ _ => trivial) BitVec.ushiftRight_zero
      (fun a b x => (BitVec.shiftRight_add x b a).symm) ys 1 xs).at (bits (y.eval f), x.eval f)
    refine this.mono (fun _ _ h => ⟨⟨trivial, trivial⟩, h.2, h.1⟩) (fun _ _ _ _ h => ?_) (Stable.repL.and Stable.repL)
    simpa using h
  | @arithShiftRight m n x y ihx ihy =>
    unfold blastE
    refine two x y (fun xs ys {R} => barK (R := R) (shr m (lastL xs)) ys 1 xs) _ ihx ihy (fun xs ys => ?_)
    have := (barK_spec (w := m) (shr m (lastL xs)) (fun k x => x.sshiftRight k)
      (fun α n => Rep α n (lastL xs) (x.eval f).msb) Stable.rep (fun z => z.msb = (x.eval f).msb)
      (fun α n k xs z hn ht hc hi h => shr_rep k hc h (fun i hi' => by
        rw [BitVec.getLsbD_sshiftRight, hi]
        have : ¬ m ≤ i := by omega
        simp [this, Nat.add_comm k i])) (fun k z h => by rw [BitVec.msb_sshiftRight, h]) (fun x => BitVec.sshiftRight_zero)
      (fun a b x => (BitVec.sshiftRight_add).symm) ys 1 xs).at (bits (y.eval f), x.eval f)
    intro s
    obtain ⟨r, s', e, n, h⟩ := this s
    refine ⟨r, s', e, n, fun α hi hp => ?_⟩
    obtain ⟨β, h1, h2, h3⟩ := h α hi ⟨⟨lastL_rep hi.pos hi.tt hp.1, rfl⟩, hp.2, hp.1⟩
    refine ⟨β, h1, h2, ?_⟩
    simpa [BitVec.sshiftRight'] using h3

/-! ## Predicates and Boolean structure -/
def blastP {R : Type} (mode K W : Nat) (env : Env) (p : BVPred) : St → (Nat → St → R) → R :=
  match p with
  | .bin x op y => fun s k => blastE mode K W env x s fun xs s => blastE mode K W env y s fun ys s =>
    match op with
    | .eq => eqK xs ys 0 s k
    | .ult => ltK xs ys 1 s k
  | .getLsbD e i => fun s k => blastE mode K W env e s fun xs s =>
    List.casesOn (dropK i xs) (k 1 s) fun l _ => k l s

def blastG {R : Type} (mode K W : Nat) (env : Env) (e : BVLogicalExpr) : St → (Nat → St → R) → R :=
  match e with
  | .literal p => blastP mode K W env p
  | .const b => fun s k => k (bif b then 0 else 1) s
  | .not x => fun s k => blastG mode K W env x s fun l s => k (neg l) s
  | .gate g x y => fun s k => blastG mode K W env x s fun a s => blastG mode K W env y s fun b s =>
    match g with
    | .and => and2 a b s k
    | .or => or2 a b s k
    | .xor => xor2 a b s k
    | .beq => xor2 (neg a) b s k
  | .ite c x y => fun s k => blastG mode K W env c s fun c s => blastG mode K W env x s fun a s =>
    blastG mode K W env y s fun b s => mux c a b s k

theorem blastP_spec (f : BVExpr.Assignment) (mode K W env) (p : BVPred) :
    Spec (fun {R} => blastP (R := R) mode K W env p) (Base f K W env) (fun α n l => Rep α n l (p.eval f)) := by
  have sB := Base.stable f K W env
  cases p with
  | @bin w x op y =>
    unfold blastP
    refine Spec.bind sB (blastE_spec f mode K W env x) (fun xs => ?_)
    refine Spec.bind (sB.and Stable.repL) ((blastE_spec f mode K W env y).mono (fun _ _ h => h.1) (fun _ _ _ _ h => h)
      (sB.and Stable.repL)) (fun ys => ?_)
    have st := (sB.and (Stable.repL (l := xs) (b := bits (x.eval f)))).and (Stable.repL (l := ys) (b := bits (y.eval f)))
    cases op
    · intro s
      obtain ⟨r, s', e, n, h⟩ := eqK_spec xs ys 0 s
      refine ⟨r, s', e, n, fun α hi hp => ?_⟩
      obtain ⟨β, h1, h2, h3⟩ := h α (bits (x.eval f), bits (y.eval f), true) hi ⟨hp.1.2, hp.2, rep0 hi.pos hi.tt⟩
      refine ⟨β, h1, h2, ?_⟩
      have : (true && (bits (x.eval f) == bits (y.eval f))) = (x.eval f == y.eval f) := by
        rw [Bool.true_and, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
        exact ⟨fun h => BitVec.eq_of_toNat_eq (bits_inj h).2, fun h => by rw [h]⟩
      show Rep β s'.n r (x.eval f == y.eval f)
      rw [← this]; exact h3
    · intro s
      obtain ⟨r, s', e, n, h⟩ := ltK_spec xs ys 1 s
      refine ⟨r, s', e, n, fun α hi hp => ?_⟩
      obtain ⟨β, h1, h2, h3⟩ := h α (bits (x.eval f), bits (y.eval f), false) hi ⟨hp.1.2, hp.2, rep1 hi.pos hi.tt⟩
      refine ⟨β, h1, h2, ?_⟩
      have : ltB (bits (x.eval f)) (bits (y.eval f)) false = BitVec.ult (x.eval f) (y.eval f) := by
        rw [ltB_eq _ _ _ (by simp)]; simp [BitVec.ult]
      show Rep β s'.n r (BitVec.ult (x.eval f) (y.eval f))
      rw [← this]; exact h3
  | @getLsbD w e i =>
    unfold blastP
    refine Spec.bind sB (blastE_spec f mode K W env e) (fun xs => ?_)
    have key : ∀ α n, RepL α n xs (bits (e.eval f)) → RepL α n (dropK i xs) ((bits (e.eval f)).drop i) :=
      fun α n h => by rw [dropK_eq]; exact h.drop i
    have hd : ((bits (e.eval f)).drop i)[0]?.getD false = (e.eval f).getLsbD i := by
      rw [List.getElem?_drop, Nat.add_zero, bits_get]
      split
      · rfl
      · exact (BitVec.getLsbD_of_ge _ _ (by omega)).symm
    cases hx : dropK i xs with
    | nil => refine Spec.ret _ (fun α n hn ht h => ?_)
             have := key α n h.2; rw [hx] at this
             rw [this.nil_inv] at hd
             rw [BVPred.eval_getLsbD, ← hd]; exact rep1 hn ht
    | cons l ls => refine Spec.ret _ (fun α n hn ht h => ?_)
                   have := key α n h.2; rw [hx] at this
                   obtain ⟨b, bt, e1, r, _⟩ := this.cons_inv
                   rw [e1] at hd
                   rw [BVPred.eval_getLsbD, ← hd]; exact r

theorem blastG_spec (f : BVExpr.Assignment) (mode K W env) (e : BVLogicalExpr) :
    Spec (fun {R} => blastG (R := R) mode K W env e) (Base f K W env) (fun α n l => Rep α n l (e.eval f)) := by
  have sB := Base.stable f K W env
  induction e with
  | literal p => exact blastP_spec f mode K W env p
  | const b => unfold blastG; exact Spec.ret _ (fun α n hn ht _ => by cases b; exact rep1 hn ht; exact rep0 hn ht)
  | not x ih => unfold blastG; exact Spec.bind sB ih (fun l => Spec.ret _ (fun α n _ _ h => h.2.neg))
  | gate g x y ihx ihy =>
    unfold blastG
    refine Spec.bind sB ihx (fun a => ?_)
    refine Spec.bind (sB.and Stable.rep) (ihy.mono (fun _ _ h => h.1) (fun _ _ _ _ h => h) (sB.and Stable.rep)) (fun b => ?_)
    have st := (sB.and (Stable.rep (l := a) (b := x.eval f))).and (Stable.rep (l := b) (b := y.eval f))
    cases g
    · exact (and2_spec a b _ _).mono (fun _ _ h => ⟨h.1.2, h.2⟩) (fun _ _ _ _ h => h) st
    · exact (xor2_spec a b _ _).mono (fun _ _ h => ⟨h.1.2, h.2⟩) (fun _ _ _ _ h => h) st
    · refine (xor2_spec (neg a) b (!x.eval f) (y.eval f)).mono (fun _ _ h => ⟨h.1.2.neg, h.2⟩) (fun _ _ _ _ h => ?_) st
      have e : ((!x.eval f) ^^ y.eval f) = (BVLogicalExpr.gate .beq x y).eval f := by
        show _ = (x.eval f == y.eval f)
        cases x.eval f <;> cases y.eval f <;> rfl
      rw [← e]; exact h
    · exact (or2_spec a b _ _).mono (fun _ _ h => ⟨h.1.2, h.2⟩) (fun _ _ _ _ h => h) st
  | ite c x y ihc ihx ihy =>
    unfold blastG
    refine Spec.bind sB ihc (fun c' => ?_)
    refine Spec.bind (sB.and Stable.rep) (ihx.mono (fun _ _ h => h.1) (fun _ _ _ _ h => h) (sB.and Stable.rep)) (fun a => ?_)
    refine Spec.bind ((sB.and Stable.rep).and Stable.rep) (ihy.mono (fun _ _ h => h.1.1) (fun _ _ _ _ h => h)
      ((sB.and Stable.rep).and Stable.rep)) (fun b => ?_)
    exact (mux_spec c' a b _ _ _).mono (fun _ _ h => ⟨h.1.1.2, h.1.2, h.2⟩) (fun _ _ _ _ h => h)
      (((sB.and Stable.rep).and Stable.rep).and Stable.rep)

/-! ## The kernel check -/
/-- Selected clauses: skip `g` groups, then take clause `j` of the current group. -/
inductive Core where
  | leaf (g j : Nat) (c : List Nat)
  | node (l r : Core)

def eqN (xs ys : List Nat) : Bool :=
  lrec (R := List Nat → Bool) (fun ys => List.casesOn ys true fun _ _ => false)
    (fun x _ ih ys => List.casesOn ys false fun y ys => bif Nat.beq x y then ih ys else false) xs ys
theorem eqN_eq (xs ys) (h : eqN xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => exact absurd h (by simp [eqN])
  | cons x xs ih => cases ys with
    | nil => exact absurd h (by simp [eqN])
    | cons y ys =>
      have h : (bif Nat.beq x y then eqN xs ys else false) = true := h
      cases e : Nat.beq x y
      · simp [e] at h
      · rw [e] at h; rw [beq_t e, ih ys h]

noncomputable def pick (t : Core) : List (List (List Nat)) → (List (List (List Nat)) → Bool) → Bool :=
  Core.rec (motive := fun _ => List (List (List Nat)) → (List (List (List Nat)) → Bool) → Bool)
    (fun g j c gs k => List.casesOn (dropK g gs) false fun x xs =>
      List.casesOn (dropK j x) false fun d _ => bif eqN c d then k (x :: xs) else false)
    (fun _ _ ihl ihr gs k => ihl gs fun gs => ihr gs k) t

def CoreT (α : Nat → Bool) : Core → Prop
  | .leaf _ _ c => Cl α c
  | .node l r => CoreT α l ∧ CoreT α r

theorem pick_sound (α) (t : Core) : ∀ gs k, (∀ g ∈ gs, ∀ c ∈ g, Cl α c) → pick t gs k = true →
    CoreT α t ∧ ∃ gs', (∀ g ∈ gs', ∀ c ∈ g, Cl α c) ∧ k gs' = true := by
  induction t with
  | leaf g j c =>
    intro gs k hg h
    change (List.casesOn (dropK g gs) false fun x xs =>
      List.casesOn (dropK j x) false fun d _ => bif eqN c d then k (x :: xs) else false : Bool) = true at h
    rw [dropK_eq] at h
    have hd : ∀ x ∈ gs.drop g, x ∈ gs := fun x hx => List.mem_of_mem_drop hx
    generalize gs.drop g = l at h hd
    cases l with
    | nil => exact absurd h (by simp)
    | cons x xs =>
      dsimp only at h
      rw [dropK_eq] at h
      have hj : ∀ d ∈ x.drop j, d ∈ x := fun d hd => List.mem_of_mem_drop hd
      generalize x.drop j = m at h hj
      cases m with
      | nil => exact absurd h (by simp)
      | cons d ds =>
        dsimp only at h
        cases e : eqN c d
        · rw [e] at h; exact absurd h (by simp)
        · rw [e] at h; have := eqN_eq _ _ e; subst this
          exact ⟨hg x (hd x List.mem_cons_self) _ (hj _ List.mem_cons_self), x :: xs, fun g' h' => hg g' (hd g' h'), h⟩
  | node l r ihl ihr =>
    intro gs k hg h
    obtain ⟨h1, gs1, hg1, h⟩ := ihl gs _ hg h
    obtain ⟨h2, gs2, hg2, h⟩ := ihr gs1 _ hg1 h
    exact ⟨⟨h1, h2⟩, gs2, hg2, h⟩

/-! ## Shared definitions -/
/-- A definition of a shared atom, so that common subterms are blasted once. -/
inductive Def where
  | word (idx : Nat) {w : Nat} (e : BVExpr w)
  | ite (idx : Nat) (c : BVLogicalExpr) {w : Nat} (a b : BVExpr w)
  | flag (idx : Nat) (c : BVLogicalExpr)

def Def.Holds (f : BVExpr.Assignment) : Def → Prop
  | .word idx (w := w) e => (BVExpr.var idx : BVExpr w).eval f = e.eval f
  | .ite idx c (w := w) a b => (BVExpr.var idx : BVExpr w).eval f = bif c.eval f then a.eval f else b.eval f
  | .flag idx c => (BVExpr.var idx : BVExpr 1).eval f = BitVec.ofBool (c.eval f)
-- a raw recursor: the kernel opens one conjunct at a time
def DefsHold (f : BVExpr.Assignment) (ds : List Def) : Prop :=
  List.rec True (fun d _ ih => d.Holds f ∧ ih) ds

def blastD {R : Type} (mode K W : Nat) (d : Def) (env : Env) : St → (Env → St → R) → R :=
  match d with
  | .word idx (w := w) e => fun s k => blastE mode K W env e s fun ls s => k ((idx, w, ls) :: env) s
  | .ite idx c (w := w) a b => fun s k => blastG mode K W env c s fun c s =>
    blastE mode K W env a s fun as s => blastE mode K W env b s fun bs s =>
      muxL c as bs s fun ls s => k ((idx, w, ls) :: env) s
  | .flag idx c => fun s k => blastG mode K W env c s fun c s => k ((idx, 1, [c]) :: env) s

def blastDs {R : Type} (mode K W : Nat) (ds : List Def) (env : Env) : St → (Env → St → R) → R :=
  lrec (R := Env → St → (Env → St → R) → R) (fun env s k => k env s)
    (fun d _ ih env s k => blastD mode K W d env s fun env s => ih env s k) ds env

theorem Base.cons {f K W env α n} {i w ls} (h : Base f K W env α n)
    (hl : RepL α n ls (bits ((BVExpr.var i : BVExpr w).eval f))) : Base f K W ((i, w, ls) :: env) α n :=
  ⟨h.1, fun d hd => by
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hl
    · exact h.2 d hd⟩

theorem blastD_spec (f mode K W) (d : Def) (env) (hd : d.Holds f) :
    Spec (fun {R} => blastD (R := R) mode K W d env) (Base f K W env) (fun α n env' => Base f K W env' α n) := by
  have sB := Base.stable f K W env
  cases d with
  | word idx e =>
    unfold blastD
    refine Spec.bind sB (blastE_spec f mode K W env e) (fun ls => Spec.ret _ (fun α n _ _ h => h.1.cons ?_))
    have hd : _ = _ := hd
    rw [hd]; exact h.2
  | ite idx c a b =>
    unfold blastD
    refine Spec.bind sB (blastG_spec f mode K W env c) (fun c' => ?_)
    have s1 := sB.and (Stable.rep (l := c') (b := c.eval f))
    refine Spec.bind s1 ((blastE_spec f mode K W env a).mono (fun _ _ h => h.1) (fun _ _ _ _ h => h) s1) (fun as => ?_)
    have s2 := s1.and (Stable.repL (l := as) (b := bits (a.eval f)))
    refine Spec.bind s2 ((blastE_spec f mode K W env b).mono (fun _ _ h => h.1.1) (fun _ _ _ _ h => h) s2) (fun bs => ?_)
    have s3 := s2.and (Stable.repL (l := bs) (b := bits (b.eval f)))
    refine Spec.bind s3 ((muxL_spec c' as bs (c.eval f) (a.eval f) (b.eval f)).mono
      (fun _ _ h => ⟨h.1.1.2, h.1.2, h.2⟩) (fun _ _ _ _ h => h) s3) (fun ls => Spec.ret _ (fun α n _ _ h => h.1.1.1.1.cons ?_))
    have hd : _ = _ := hd
    rw [hd]; exact h.2
  | flag idx c =>
    unfold blastD
    refine Spec.bind sB (blastG_spec f mode K W env c) (fun l => Spec.ret _ (fun α n _ _ h => h.1.cons ?_))
    have hd : _ = _ := hd
    rw [hd]
    have : bits (BitVec.ofBool (c.eval f)) = [c.eval f] := by cases c.eval f <;> rfl
    rw [this]; exact .cons h.2 .nil

theorem blastDs_spec (f mode K W) (ds : List Def) (env) (hd : DefsHold f ds) :
    Spec (fun {R} => blastDs (R := R) mode K W ds env) (Base f K W env) (fun α n env' => Base f K W env' α n) := by
  induction ds generalizing env with
  | nil => exact Spec.ret env (fun _ _ _ _ h => h)
  | cons d ds ih =>
    change Spec (fun {R} s k => blastD mode K W d env s fun env s => blastDs (R := R) mode K W ds env s k) _ _
    have sB := Base.stable f K W env
    refine Spec.bind sB (blastD_spec f mode K W d env hd.1) (fun env' => ?_)
    exact (ih env' hd.2).mono (fun _ _ h => h.2) (fun _ _ _ _ h => h) (sB.and (Base.stable f K W env'))

def init (K W : Nat) : St := ⟨Nat.succ (Nat.mul K W), [[[0]]], []⟩

/-- All clause groups, for the untrusted certificate search. -/
def groups (mode K W : Nat) (ds : List Def) (e : BVLogicalExpr) : Nat × List (List (List Nat)) :=
  blastDs mode K W ds [] (init K W) fun env s => blastG mode K W env e s fun l s => (s.n, [[l]] :: s.cs)

noncomputable def check (mode K W : Nat) (ds : List Def) (e : BVLogicalExpr) (core : Core) : Bool :=
  blastDs mode K W ds [] (init K W) fun env s => blastG mode K W env e s fun l s =>
    pick core ([[l]] :: s.cs) fun _ => true

/-- `e` is false under every valuation that respects the definitions. -/
def UnsatD (ds : List Def) (e : BVLogicalExpr) : Prop := ∀ f, DefsHold f ds → e.eval f = false

theorem unsat_of_check (mode K W : Nat) (ds : List Def) (e : BVLogicalExpr) (core : Core)
    (h : check mode K W ds e core = true) (hu : ∀ α, CoreT α core → False) : UnsatD ds e := by
  intro f hds
  cases he : e.eval f with
  | false => rfl
  | true =>
    exfalso
    have all : Spec (fun {R} s k => blastDs mode K W ds [] s fun env s => blastG (R := R) mode K W env e s k)
        (Base f K W []) (fun α n l => Rep α n l (e.eval f)) := by
      have sB := Base.stable f K W []
      refine Spec.bind sB (blastDs_spec f mode K W ds [] hds) (fun env => ?_)
      exact (blastG_spec f mode K W env e).mono (fun _ _ h => h.2) (fun _ _ _ _ h => h) (sB.and (Base.stable f K W env))
    obtain ⟨l, s, e1, _, h1⟩ := all (init K W)
    let α : Nat → Bool := fun v => if v = 0 then true else (f.get ((v-1) / W)).bv.getLsbD ((v-1) % W)
    have hi : Inv α (init K W) := by
      refine ⟨Nat.succ_pos _, rfl, ?_, ?_, fun e he => by cases he⟩ <;>
        simp [init, ev, α]
    have hb : Base f K W [] α (init K W).n := by
      refine ⟨⟨by show 1 + K * W ≤ K * W + 1; omega, fun i hi j hj => ?_⟩, fun d hd => by cases hd⟩
      have a1 : 1 + i * W + j - 1 = j + W * i := by rw [Nat.mul_comm W i]; omega
      have a2 : (j + W * i) / W = i := by rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
      have a3 : (j + W * i) % W = j := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
      simp only [α]; rw [ite_eq_right (by omega), a1, a2, a3]
    obtain ⟨β, ib, _, hl⟩ := h1 α hi hb
    have h : pick core ([[l]] :: s.cs) (fun _ => true) = true := (e1 _ _).symm.trans h
    refine hu β (pick_sound β core _ _ ?_ h).1
    intro g hg c hc
    rw [Cl_iff]
    rcases List.mem_cons.mp hg with rfl | hg
    · obtain rfl : c = [l] := by simpa using hc
      exact ⟨l, List.mem_cons_self, by rw [hl.2, he]⟩
    · exact ib.ok g hg c hc

theorem flipF {b : Bool} (h : b = false → False) : b = true := by cases b; exact (h rfl).elim; rfl
theorem flipT {b : Bool} (h : b = true → False) : b = false := by cases b; rfl; exact (h rfl).elim

#print axioms unsat_of_check
end BVK
