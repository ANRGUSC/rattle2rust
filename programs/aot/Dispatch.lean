import Open
open Image OpenApp Embedded Lean

namespace AOT

structure Call where
  op : Nat
  literal : Bool
  d : Nat
  a : Nat
  b : Nat
  k : Nat
deriving Repr, DecidableEq, Inhabited

def unpack (x : Action) : Call :=
  ⟨bits x.event 15 6, x.event ≥ 2097152, bits x.event 0 5,
    bits x.event 5 5, bits x.event 10 5, x.arg⟩

def names := #["add","sub","sll","sltu","slt","xor","srl","sra","or","and",
  "mul","div","divu","rem","remu","invalid","auipc","jal","jalr","beq","bne",
  "blt","bge","bltu","bgeu","lb","lh","lw","lbu","lhu","sb","sh","sw","fence"]

def Call.admitted (c : Call) : Bool :=
  c.op < names.size && c.op != 15 &&
  (!c.literal || #[0,2,3,4,5,6,7,8,9].contains c.op) &&
  c.d < 32 && c.a < 32 && c.b < 32 && c.k < 4294967296 &&
  (c.d == 0 || c.op < 19 || (25 ≤ c.op && c.op < 30))

def Call.source (c : Call) : String :=
  names[c.op]! ++ (if c.literal then "i" else "") ++
    s!"(s,{c.d},{c.a},{c.b},{c.k});"

inductive Tree (α : Type) where
  | leaf (v : α)
  | fork (pivot : Nat) (left right : Tree α)

instance [Inhabited α] : Inhabited (Tree α) := ⟨.leaf default⟩

def select (pc : Nat) : Tree α → α
  | .leaf v => v
  | .fork k l r => if pc < k then select pc l else select pc r

def render (f : α → String) : Tree α → String
  | .leaf v => f v
  | .fork k l r => "if p<" ++ toString k ++ "{" ++ render f l ++ "}else{" ++ render f r ++ "}"

-- Fuel is only a construction bound. The checker covers every PC afterwards.
def build [Inhabited α] (f : Nat → α) (stride : Nat) : Nat → Nat → Nat → Tree α
  | 0, _, _ => .leaf default
  | n+1, lo, size =>
    if size ≤ 1 then .leaf (f lo) else
      let mid := size / 2
      .fork (65536 + (lo+mid)*stride) (build f stride n lo mid)
        (build f stride n (lo+mid) (size-mid))

structure Code where
  root : Tree Nat
  parts : Array (Tree Call)
  words : Nat

def generate (t : Table) : Code :=
  let chunks := (t.size + 191) / 192
  let leaf := fun i => unpack ⟨t[i]![1]!,t[i]![2]!⟩
  let parts := (Array.range chunks).map fun i =>
    build leaf 4 16 (192*i) (min 192 (t.size - 192*i))
  ⟨build id 768 16 0 chunks, parts, t.size⟩

def primitives := include_str "Ops.rt"

def source (c : Code) : String :=
  let start := "pub fn program(s: &mut [u32], event: u32, arg: u32, io: fn(u32,u32,u32) -> u32) {\n" ++
    "let p = s[32];\nif p < 65536 || p >= " ++ toString (65536+4*c.words) ++
    " || (p & 3) != 0 { s[32] = 0; return; }\n" ++
    render (fun i => s!"part{i}(s,p);") c.root ++ "\n}\n"
  let body := (Array.range c.parts.size).toList.map fun i =>
    "fn part" ++ toString i ++ "(s: &mut [u32],p:u32){" ++
      render Call.source c.parts[i]! ++ "}\n"
  start ++ String.join body ++ primitives

def lookup (c : Code) (pc : Nat) : Option Call := do
  guard (pc ≥ 65536 && pc < 65536 + 4*c.words && pc % 4 == 0)
  let part ← c.parts[select pc c.root]?
  return select pc part

def reference (t : Table) (pc : Nat) : Option Call := (raw t pc).map unpack

def check (t : Table) (c : Code) : Bool :=
  c.words == t.size && (List.range t.size).all fun i =>
    let pc := 65536 + 4*i
    decide (lookup c pc = reference t pc) && ((lookup c pc).any Call.admitted)

theorem allPC (t : Table) (c : Code) (h : check t c = true) :
    lookup c = reference t := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at h
  funext pc
  by_cases good : pc ≥ 65536 ∧ pc < 65536 + 4*t.size ∧ pc % 4 = 0
  · have e := (h.2 ((pc-65536)/4) (by omega)).1
    rwa [show 65536+4*((pc-65536)/4) = pc by omega] at e
  · have miss : ¬ (65536 ≤ pc ∧ pc < 65536 + 4*c.words ∧ pc % 4 = 0) := by omega
    have left : lookup c pc = none := by
      simp [lookup, Bool.and_eq_true, and_assoc, miss, guard]
      <;> rfl
    rw [left]
    by_cases aligned : 65536 ≤ pc ∧ pc % 4 = 0
    · have out : t[(pc-65536)/4]? = none := Array.getElem?_eq_none (by omega)
      simp [reference, raw, lookupRow, aligned.1, aligned.2, out]
    · simp [reference, raw, lookupRow, aligned]
      <;> rfl


theorem allowed (t : Table) (c : Code) (h : check t c = true)
    {pc : Nat} {call : Call} (hit : lookup c pc = some call) :
    call.admitted = true := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at h
  by_cases good : 65536 ≤ pc ∧ pc < 65536 + 4*c.words ∧ pc % 4 = 0
  · have e := (h.2 ((pc-65536)/4) (by omega)).2
    rw [show 65536+4*((pc-65536)/4) = pc by omega, hit] at e
    exact e
  · simp [lookup, Bool.and_eq_true, and_assoc, good, guard] at hit
    change (none : Option Call) = some call at hit
    contradiction

abbrev Meaning := Call → Core

def engine (dispatch : Nat → Option Call) (run : Meaning) : Core := fun m => do
  let some pc := m.mem[32]? | throw "pc"
  let some call := dispatch pc | throw "fetch"
  run call m

def agrees (isa ops : Meaning) := ∀ call, call.admitted = true → isa call = ops call

theorem oneStep (t : Table) (c : Code) (h : check t c = true)
    {isa ops : Meaning} (eq : agrees isa ops) :
    engine (reference t) isa = engine (lookup c) ops := by
  rw [← allPC t c h]
  funext m
  unfold engine
  cases m.mem[32]? with
  | none => rfl
  | some pc =>
    cases e : lookup c pc with
    | none => simp [e]
    | some call => simp [e, eq call (allowed t c h e)]

def verified (a : App) (src : String) : Bool :=
  let c := generate a.code
  audited a && check a.code c && source c == src

-- Host and scheduler may depend on all earlier state, including device state.
-- A separate symbolic checker tests the primitive premise outside Lean.
theorem histories (a : App) (src : String) (ok : verified a src = true)
    {isa ops : Meaning} (eq : agrees isa ops)
    (switch : Mode D I) (host : Service D I) (pick : Schedule D I)
    (obs : World D → O) (xs : List I) (s : World D) :
    let c := generate a.code
    let left := engine (reference a.code) isa
    src = source c ∧
    history a left (engine (lookup c) ops) switch host pick obs xs s =
    history a left left (fun _ _ => false) host pick obs xs s := by
  simp only [verified,Bool.and_eq_true,beq_iff_eq] at ok
  refine ⟨ok.2.symm, ?_⟩
  rw [← oneStep _ _ ok.1.2 eq]
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    simp only [history,ite_self]
    split <;> simp [ih]

def checkSet (apps : Array App) (src : Array String) :=
  apps.size == 100 && src.size == 100 &&
    (List.range 100).all fun i => ((apps[i]?).any fun a => verified a src[i]!)

theorem each (apps : Array App) (src : Array String) (ok : checkSet apps src = true)
    (i : Fin 100) : ∃ a, apps[i.val]? = some a ∧ verified a src[i.val]! = true := by
  simp only [checkSet, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ok
  have h := ok.2 i i.isLt
  cases e : apps[i.val]? with
  | none => simp [e] at h
  | some a => exact ⟨a, rfl, by simpa [e] using h⟩

#print axioms histories
#print axioms each
end AOT
