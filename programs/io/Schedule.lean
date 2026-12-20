import RV

namespace IOProof
namespace Schedule

-- The scheduler and device share arbitrary state. A choice can depend on
-- every previous request, reply and scheduling decision. The proof compares
-- the same choice policy on two private-memory systems.
structure Policy (ι δ : Type) where
  pick : δ → ι
  choose : δ → ι → Request → Nat
  update : δ → ι → Request → Nat → δ

abbrev Entry (ι : Type) := ι × Request × Nat
abbrev Report (ι δ : Type) := List (Entry ι) × δ
variable {ι δ σ : Type} [DecidableEq ι]

def replace (s : ι → σ) (i : ι) (v : σ) : ι → σ := fun j => if j = i then v else s j

-- An out-of-range choice uses the first allowed response. Empty reply
-- alphabets fault and are independently ruled out by Agreement.
def play (policy : Policy ι δ) (f : ι → Step σ) :
    Nat → δ → (ι → σ) → Option (Report ι δ)
  | 0,d,_ => some ([],d)
  | n+1,d,s => do
    let i := policy.pick d
    let a ← f i (s i)
    let first ← a.request.replies.head?
    let k := policy.choose d i a.request
    let r := (a.request.replies[k]?).getD first
    let d' := policy.update d i a.request r
    let (trace,out) ← play policy f n d' (replace s i (a.resume r))
    return ((i,a.request,r)::trace,out)

theorem advance (f g : Step σ) (p : Pair σ) (h : ∀ n, Agree f g n p) :
    ∃ a b, f p.1 = some a ∧ g p.2 = some b ∧ a.request = b.request ∧
      a.request.replies ≠ [] ∧ ∀ r ∈ a.request.replies, ∀ n, Agree f g n (a.resume r,b.resume r) := by
  obtain ⟨a,b,ha,hb,eq,ne,_⟩ := h 1
  refine ⟨a,b,ha,hb,eq,ne,?_⟩
  intro r hr n
  obtain ⟨a',b',ha',hb',_,_,cont⟩ := h (n+1)
  rw [ha] at ha'
  rw [hb] at hb'
  cases ha'
  cases hb'
  exact cont r hr

theorem compose (policy : Policy ι δ) (f g : ι → Step σ)
    (s t : ι → σ) (h : ∀ i n, Agree (f i) (g i) n (s i,t i)) (n : Nat) (d : δ) :
    ∃ report, play policy f n d s = some report ∧ play policy g n d t = some report := by
  induction n generalizing s t d with
  | zero => exact ⟨([],d),rfl,rfl⟩
  | succ n ih =>
    let i := policy.pick d
    obtain ⟨a,b,ha,hb,eq,ne,cont⟩ := advance _ _ _ (h i)
    obtain ⟨v,vs,he⟩ := List.exists_cons_of_ne_nil ne
    let k := policy.choose d i a.request
    let r := ((v::vs)[k]?).getD v
    have hr : r ∈ a.request.replies := by
      rw [he]
      unfold r
      cases hx : (v::vs)[k]? with
      | none => simp
      | some w => exact List.mem_of_getElem? hx
    let s' := replace s i (a.resume r)
    let t' := replace t i (b.resume r)
    have nxt : ∀ j m, Agree (f j) (g j) m (s' j,t' j) := by
      intro j m
      by_cases hj : j = i
      · subst j
        simpa [s',t',replace] using cont r hr m
      · simpa [s',t',replace,hj] using h j m
    obtain ⟨⟨trace,out⟩,x,y⟩ := ih s' t' nxt (policy.update d i a.request r)
    refine ⟨((i,a.request,r)::trace,out),?_,?_⟩
    · change f i (s i) = _ at ha
      simp [play, show policy.pick d = i from rfl,ha,he]
      rw [x]
      rfl
    · change g i (t i) = _ at hb
      simp [play, show policy.pick d = i from rfl,hb,← eq,he]
      rw [y]
      rfl

theorem machines (policy : Policy ι δ) (images : ι → Binary) (sizes : ι → Nat)
    (h : ∀ i, verify (images i) (sizes i) = true) (n : Nat) (d : δ) :
    ∃ report,
      play policy (fun i => observe (images i) false) n d (fun i => (start (images i)).1) = some report ∧
      play policy (fun i => observe (images i) true) n d (fun i => (start (images i)).2) = some report :=
  compose _ _ _ _ _ (fun i => allInteractions _ _ (h i)) n d

#print axioms machines
end Schedule
end IOProof
