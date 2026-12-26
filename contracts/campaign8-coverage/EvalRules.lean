import ScalarSource
import BvKernel

/-! Rewrite rules that open the machine and source evaluators into plain
`BitVec`/`Bool` terms. `simp` must not unfold the evaluators directly: that
leaves unreduced `Decidable` instances behind, which `bv_normalize` cannot
match. Every rule here states a condition as a `Bool` instead. -/
namespace Campaign8
open Campaign6 Campaign6.Evaluation

theorem bif_ite {α : Type} (b : Bool) (x y : α) : (if b then x else y) = bif b then x else y := by
  cases b <;> rfl
theorem dlt (x y : W) : decide (x < y) = x.ult y := by
  rw [BitVec.ult_eq_decide]; rfl
theorem dle (x y : W) : decide (x ≤ y) = !y.ult x := by
  rw [← BitVec.ule_eq_not_ult, BitVec.ule_eq_decide]; rfl

section machine
variable (r : RegFile) (x y a b : Expr)
theorem m_input (n) : eval r (.input n) = r n := rfl
theorem m_lit (n) : eval r (.lit n) = n := rfl
theorem m_add : eval r (.op .add x y) = eval r x + eval r y := rfl
theorem m_sub : eval r (.op .sub x y) = eval r x - eval r y := rfl
theorem m_mul : eval r (.op .mul x y) = eval r x * eval r y := rfl
theorem m_xor : eval r (.op .xor x y) = eval r x ^^^ eval r y := rfl
theorem m_and : eval r (.op .band x y) = eval r x &&& eval r y := rfl
theorem m_or : eval r (.op .bor x y) = eval r x ||| eval r y := rfl
theorem m_shl : eval r (.op .shl x y) = eval r x <<< (eval r y &&& 31#32) := BVK.shl_toNat_mod _ _
theorem m_shr : eval r (.op .shr x y) = eval r x >>> (eval r y &&& 31#32) := BVK.shr_toNat_mod _ _
theorem m_sra : eval r (.op .sra x y) = (eval r x).sshiftRight' (eval r y &&& 31#32) :=
  BVK.sshr_toNat_mod _ _
theorem m_sltu : eval r (.op .sltu x y) = bif (eval r x).ult (eval r y) then 1#32 else 0#32 := by
  rw [← dlt]; show (if _ then _ else _) = _; by_cases h : eval r x < eval r y <;> simp [h]
theorem m_slt : eval r (.op .slt x y) = bif (eval r x).slt (eval r y) then 1#32 else 0#32 := by
  show (if (eval r x).slt (eval r y) then _ else _) = _; exact bif_ite ..
theorem m_mulh : eval r (.op .mulh x y) =
    ((eval r x).signExtend 64 * (eval r y).signExtend 64).extractLsb' 32 32 := rfl
theorem m_mulhu : eval r (.op .mulhu x y) =
    ((eval r x).zeroExtend 64 * (eval r y).zeroExtend 64).extractLsb' 32 32 := rfl
theorem m_mulhsu : eval r (.op .mulhsu x y) =
    ((eval r x).signExtend 64 * (eval r y).zeroExtend 64).extractLsb' 32 32 := rfl
theorem m_div : eval r (.op .div x y) =
    bif eval r y == 0#32 then 0xffffffff#32 else (eval r x).sdiv (eval r y) := bif_ite ..
theorem m_divu : eval r (.op .divu x y) =
    bif eval r y == 0#32 then 0xffffffff#32 else eval r x / eval r y := bif_ite ..
theorem m_rem : eval r (.op .rem x y) =
    bif eval r y == 0#32 then eval r x else (eval r x).srem (eval r y) := bif_ite ..
theorem m_remu : eval r (.op .remu x y) =
    bif eval r y == 0#32 then eval r x else eval r x % eval r y := bif_ite ..
theorem m_eq : eval r (.ite .eq x y a b) = bif eval r x == eval r y then eval r a else eval r b := bif_ite ..
theorem m_ne : eval r (.ite .ne x y a b) = bif eval r x == eval r y then eval r b else eval r a := by
  show (if (eval r x != eval r y) then _ else _) = _
  cases h : eval r x == eval r y <;> simp [bne, h]
theorem m_ltu : eval r (.ite .ltu x y a b) = bif (eval r x).ult (eval r y) then eval r a else eval r b := by
  show (if decide (eval r x < eval r y) then _ else _) = _; rw [dlt]; exact bif_ite ..
theorem m_geu : eval r (.ite .geu x y a b) = bif (eval r x).ult (eval r y) then eval r b else eval r a := by
  show (if decide (eval r y ≤ eval r x) then _ else _) = _; rw [dle]
  cases h : (eval r x).ult (eval r y) <;> simp
theorem m_lt : eval r (.ite .lt x y a b) = bif (eval r x).slt (eval r y) then eval r a else eval r b := bif_ite ..
theorem m_ge : eval r (.ite .ge x y a b) = bif (eval r x).slt (eval r y) then eval r b else eval r a := by
  show (if (!(eval r x).slt (eval r y)) then _ else _) = _
  cases h : (eval r x).slt (eval r y) <;> simp
end machine

/-- Boolean view of a source condition: flags stay Boolean instead of `0`/`1`. -/
def cond (r : RegFile) (e : SourceExpr) : Bool := truth (value r e)

theorem truth_boolean (b : Bool) : truth (boolean b) = b := by cases b <;> rfl
theorem boolean_eq (b : Bool) : boolean b = bif b then 1#32 else 0#32 := by cases b <;> rfl
theorem truth_eq (w : W) : truth w = !(w == 0#32) := rfl

section source
variable (r : RegFile) (x y : SourceExpr)
theorem s_arg (n) : value r (.arg n) = r n := rfl
theorem s_word (n) : value r (.word n) = n := rfl
theorem s_flag (b) : value r (.flag b) = boolean b := rfl
theorem s_not : value r (.unaryNot false x) = ~~~value r x := rfl
theorem s_lnot : value r (.unaryNot true x) = boolean (!truth (value r x)) := rfl
theorem s_add : value r (.binary .add x y) = value r x + value r y := rfl
theorem s_wadd : value r (.binary .wrapAdd x y) = value r x + value r y := rfl
theorem s_sub : value r (.binary .sub x y) = value r x - value r y := rfl
theorem s_wsub : value r (.binary .wrapSub x y) = value r x - value r y := rfl
theorem s_mul : value r (.binary .mul x y) = value r x * value r y := rfl
theorem s_wmul : value r (.binary .wrapMul x y) = value r x * value r y := rfl
theorem s_div : value r (.binary .div x y) = value r x / value r y := rfl
theorem s_rem : value r (.binary .rem x y) = value r x % value r y := rfl
theorem s_min : value r (.binary .min x y) = bif (value r x).ult (value r y) then value r x else value r y := by
  rw [← dlt]; show (if _ then _ else _) = _; by_cases h : value r x < value r y <;> simp [h]
theorem s_max : value r (.binary .max x y) = bif (value r x).ult (value r y) then value r y else value r x := by
  rw [← dlt]; show (if _ then _ else _) = _; by_cases h : value r x < value r y <;> simp [h]
theorem s_satAdd : value r (.binary .satAdd x y) =
    bif (value r x).uaddOverflow (value r y) then 0xffffffff#32 else value r x + value r y := bif_ite ..
theorem s_satSub : value r (.binary .satSub x y) =
    bif (value r x).ult (value r y) then 0#32 else value r x - value r y := by
  rw [← dlt]; show (if _ then _ else _) = _; by_cases h : value r x < value r y <;> simp [h]
theorem s_absDiff : value r (.binary .absDiff x y) =
    bif (value r x).ult (value r y) then value r y - value r x else value r x - value r y := by
  rw [← dlt]; show (if _ then _ else _) = _; by_cases h : value r x < value r y <;> simp [h]
theorem s_midpoint : value r (.binary .midpoint x y) =
    (((value r x).zeroExtend 33 + (value r y).zeroExtend 33) >>> 1#33).extractLsb' 0 32 := rfl
theorem s_and : value r (.binary .band x y) = value r x &&& value r y := rfl
theorem s_or : value r (.binary .bor x y) = value r x ||| value r y := rfl
theorem s_xor : value r (.binary .xor x y) = value r x ^^^ value r y := rfl
theorem s_shl : value r (.binary .shl x y) = value r x <<< value r y := rfl
theorem s_shr : value r (.binary .shr x y) = value r x >>> value r y := rfl
theorem s_wshl : value r (.binary .wrapShl x y) = value r x <<< (value r y &&& 31#32) := BVK.shl_toNat_mod _ _
theorem s_wshr : value r (.binary .wrapShr x y) = value r x >>> (value r y &&& 31#32) := BVK.shr_toNat_mod _ _
theorem rotl_bv (a b : BitVec 32) : a.rotateLeft b.toNat =
    (a <<< (b &&& 31#32)) ||| (a >>> ((32#32 - (b &&& 31#32)))) := by
  have hb : (b &&& 31#32).toNat = b.toNat % 32 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 5
  have hs : (32#32 - (b &&& 31#32)).toNat = 32 - b.toNat % 32 := by
    rw [BitVec.toNat_sub, hb]; simp; omega
  show _ = (a <<< (b &&& 31#32).toNat) ||| (a >>> (32#32 - (b &&& 31#32)).toNat)
  rw [hb, hs, BitVec.rotateLeft_def]
theorem rotr_bv (a b : BitVec 32) : a.rotateRight b.toNat =
    (a >>> (b &&& 31#32)) ||| (a <<< ((32#32 - (b &&& 31#32)))) := by
  have hb : (b &&& 31#32).toNat = b.toNat % 32 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 5
  have hs : (32#32 - (b &&& 31#32)).toNat = 32 - b.toNat % 32 := by
    rw [BitVec.toNat_sub, hb]; simp; omega
  show _ = (a >>> (b &&& 31#32).toNat) ||| (a <<< (32#32 - (b &&& 31#32)).toNat)
  rw [hb, hs, BitVec.rotateRight_def]
theorem s_rotl : value r (.binary .rotateLeft x y) =
    (value r x <<< (value r y &&& 31#32)) ||| (value r x >>> ((32#32 - (value r y &&& 31#32)))) := rotl_bv _ _
theorem s_rotr : value r (.binary .rotateRight x y) =
    (value r x >>> (value r y &&& 31#32)) ||| (value r x <<< ((32#32 - (value r y &&& 31#32)))) := rotr_bv _ _
theorem s_eq : value r (.binary .eq x y) = boolean (value r x == value r y) := rfl
theorem s_ne : value r (.binary .ne x y) = boolean (!(value r x == value r y)) := rfl
theorem s_lt : value r (.binary .lt x y) = boolean ((value r x).ult (value r y)) := congrArg boolean (dlt _ _)
theorem s_le : value r (.binary .le x y) = boolean (!(value r y).ult (value r x)) := congrArg boolean (dle _ _)
theorem s_gt : value r (.binary .gt x y) = boolean ((value r y).ult (value r x)) := congrArg boolean (dlt _ _)
theorem s_ge : value r (.binary .ge x y) = boolean (!(value r x).ult (value r y)) := congrArg boolean (dle _ _)
theorem s_land : value r (.binary .land x y) = boolean (truth (value r x) && truth (value r y)) := rfl
theorem s_lor : value r (.binary .lor x y) = boolean (truth (value r x) || truth (value r y)) := rfl
theorem s_select (c) : value r (.select c x y) = bif truth (value r c) then value r x else value r y := bif_ite ..
theorem s_seq : value r (.seq x y) = value r y := rfl

theorem d_arg (n) : defined r (.arg n) = true := rfl
theorem d_word (n) : defined r (.word n) = true := rfl
theorem d_flag (n) : defined r (.flag n) = true := rfl
theorem d_not (f) : defined r (.unaryNot f x) = defined r x := rfl
theorem d_land : defined r (.binary .land x y) =
    (defined r x && (!truth (value r x) || defined r y)) := by
  show (defined r x && if truth (value r x) then _ else _) = _
  cases truth (value r x) <;> simp
theorem d_lor : defined r (.binary .lor x y) =
    (defined r x && (truth (value r x) || defined r y)) := by
  show (defined r x && if truth (value r x) then _ else _) = _
  cases truth (value r x) <;> simp
theorem d_select (c) : defined r (.select c x y) =
    (defined r c && bif truth (value r c) then defined r x else defined r y) := by
  show (defined r c && if truth (value r c) then _ else _) = _
  cases truth (value r c) <;> simp
theorem d_seq : defined r (.seq x y) = (defined r x && defined r y) := rfl
theorem d_add : defined r (.binary .add x y) = (defined r x && defined r y && opDefined .add (value r x) (value r y)) := rfl
theorem d_sub : defined r (.binary .sub x y) = (defined r x && defined r y && opDefined .sub (value r x) (value r y)) := rfl
theorem d_mul : defined r (.binary .mul x y) = (defined r x && defined r y && opDefined .mul (value r x) (value r y)) := rfl
theorem d_wrapAdd : defined r (.binary .wrapAdd x y) = (defined r x && defined r y && opDefined .wrapAdd (value r x) (value r y)) := rfl
theorem d_wrapSub : defined r (.binary .wrapSub x y) = (defined r x && defined r y && opDefined .wrapSub (value r x) (value r y)) := rfl
theorem d_wrapMul : defined r (.binary .wrapMul x y) = (defined r x && defined r y && opDefined .wrapMul (value r x) (value r y)) := rfl
theorem d_div : defined r (.binary .div x y) = (defined r x && defined r y && opDefined .div (value r x) (value r y)) := rfl
theorem d_rem : defined r (.binary .rem x y) = (defined r x && defined r y && opDefined .rem (value r x) (value r y)) := rfl
theorem d_min : defined r (.binary .min x y) = (defined r x && defined r y && opDefined .min (value r x) (value r y)) := rfl
theorem d_max : defined r (.binary .max x y) = (defined r x && defined r y && opDefined .max (value r x) (value r y)) := rfl
theorem d_satAdd : defined r (.binary .satAdd x y) = (defined r x && defined r y && opDefined .satAdd (value r x) (value r y)) := rfl
theorem d_satSub : defined r (.binary .satSub x y) = (defined r x && defined r y && opDefined .satSub (value r x) (value r y)) := rfl
theorem d_absDiff : defined r (.binary .absDiff x y) = (defined r x && defined r y && opDefined .absDiff (value r x) (value r y)) := rfl
theorem d_midpoint : defined r (.binary .midpoint x y) = (defined r x && defined r y && opDefined .midpoint (value r x) (value r y)) := rfl
theorem d_band : defined r (.binary .band x y) = (defined r x && defined r y && opDefined .band (value r x) (value r y)) := rfl
theorem d_bor : defined r (.binary .bor x y) = (defined r x && defined r y && opDefined .bor (value r x) (value r y)) := rfl
theorem d_xor : defined r (.binary .xor x y) = (defined r x && defined r y && opDefined .xor (value r x) (value r y)) := rfl
theorem d_shl : defined r (.binary .shl x y) = (defined r x && defined r y && opDefined .shl (value r x) (value r y)) := rfl
theorem d_shr : defined r (.binary .shr x y) = (defined r x && defined r y && opDefined .shr (value r x) (value r y)) := rfl
theorem d_wrapShl : defined r (.binary .wrapShl x y) = (defined r x && defined r y && opDefined .wrapShl (value r x) (value r y)) := rfl
theorem d_wrapShr : defined r (.binary .wrapShr x y) = (defined r x && defined r y && opDefined .wrapShr (value r x) (value r y)) := rfl
theorem d_rotateLeft : defined r (.binary .rotateLeft x y) = (defined r x && defined r y && opDefined .rotateLeft (value r x) (value r y)) := rfl
theorem d_rotateRight : defined r (.binary .rotateRight x y) = (defined r x && defined r y && opDefined .rotateRight (value r x) (value r y)) := rfl
theorem d_eq : defined r (.binary .eq x y) = (defined r x && defined r y && opDefined .eq (value r x) (value r y)) := rfl
theorem d_ne : defined r (.binary .ne x y) = (defined r x && defined r y && opDefined .ne (value r x) (value r y)) := rfl
theorem d_lt : defined r (.binary .lt x y) = (defined r x && defined r y && opDefined .lt (value r x) (value r y)) := rfl
theorem d_le : defined r (.binary .le x y) = (defined r x && defined r y && opDefined .le (value r x) (value r y)) := rfl
theorem d_gt : defined r (.binary .gt x y) = (defined r x && defined r y && opDefined .gt (value r x) (value r y)) := rfl
theorem d_ge : defined r (.binary .ge x y) = (defined r x && defined r y && opDefined .ge (value r x) (value r y)) := rfl
end source

section opdef
variable (a b : W)
theorem o_add : opDefined .add a b = !a.uaddOverflow b := rfl
theorem o_sub : opDefined .sub a b = !a.usubOverflow b := rfl
theorem o_mul : opDefined .mul a b = !a.umulOverflow b := rfl
theorem o_div : opDefined .div a b = !(b == 0#32) := rfl
theorem o_rem : opDefined .rem a b = !(b == 0#32) := rfl
theorem o_shl : opDefined .shl a b = b.ult 32#32 := dlt _ _
theorem o_shr : opDefined .shr a b = b.ult 32#32 := dlt _ _
theorem o_wrapAdd : opDefined .wrapAdd a b = true := rfl
theorem o_wrapSub : opDefined .wrapSub a b = true := rfl
theorem o_wrapMul : opDefined .wrapMul a b = true := rfl
theorem o_min : opDefined .min a b = true := rfl
theorem o_max : opDefined .max a b = true := rfl
theorem o_satAdd : opDefined .satAdd a b = true := rfl
theorem o_satSub : opDefined .satSub a b = true := rfl
theorem o_absDiff : opDefined .absDiff a b = true := rfl
theorem o_midpoint : opDefined .midpoint a b = true := rfl
theorem o_band : opDefined .band a b = true := rfl
theorem o_bor : opDefined .bor a b = true := rfl
theorem o_xor : opDefined .xor a b = true := rfl
theorem o_wrapShl : opDefined .wrapShl a b = true := rfl
theorem o_wrapShr : opDefined .wrapShr a b = true := rfl
theorem o_rotateLeft : opDefined .rotateLeft a b = true := rfl
theorem o_rotateRight : opDefined .rotateRight a b = true := rfl
theorem o_eq : opDefined .eq a b = true := rfl
theorem o_ne : opDefined .ne a b = true := rfl
theorem o_lt : opDefined .lt a b = true := rfl
theorem o_le : opDefined .le a b = true := rfl
theorem o_gt : opDefined .gt a b = true := rfl
theorem o_ge : opDefined .ge a b = true := rfl
end opdef

/-- Open `eval`, `value` and `defined` on literal terms (after unfolding the
    named constants given), leaving only `BitVec` and `Bool` operations. -/
syntax "open_eval" "[" ident,* "]" : tactic
macro_rules
  | `(tactic| open_eval [$xs:ident,*]) => `(tactic| (
      simp only [$[$xs:ident],*, m_input, m_lit, m_add, m_sub, m_mul, m_xor, m_and, m_or, m_shl, m_shr, m_sra,
        m_sltu, m_slt, m_mulh, m_mulhu, m_mulhsu, m_div, m_divu, m_rem, m_remu, m_eq, m_ne, m_ltu, m_geu,
        m_lt, m_ge,
        s_arg, s_word, s_flag, s_not, s_lnot, s_add, s_wadd, s_sub, s_wsub, s_mul, s_wmul, s_div, s_rem,
        s_min, s_max, s_satAdd, s_satSub, s_absDiff, s_midpoint, s_and, s_or, s_xor, s_shl, s_shr, s_wshl,
        s_wshr, s_rotl, s_rotr, s_eq, s_ne, s_lt, s_le, s_gt, s_ge, s_land, s_lor, s_select, s_seq,
        d_arg, d_word, d_flag, d_not, d_land, d_lor, d_select, d_seq,
        d_add, d_sub, d_mul, d_wrapAdd, d_wrapSub, d_wrapMul, d_div, d_rem, d_min, d_max, d_satAdd, d_satSub, d_absDiff, d_midpoint, d_band, d_bor, d_xor, d_shl, d_shr, d_wrapShl, d_wrapShr, d_rotateLeft, d_rotateRight, d_eq, d_ne, d_lt, d_le, d_gt, d_ge,
        o_add, o_sub, o_mul, o_div, o_rem, o_shl, o_shr,
        o_wrapAdd, o_wrapSub, o_wrapMul, o_min, o_max, o_satAdd, o_satSub, o_absDiff, o_midpoint, o_band, o_bor, o_xor, o_wrapShl, o_wrapShr, o_rotateLeft, o_rotateRight, o_eq, o_ne, o_lt, o_le, o_gt, o_ge,
        truth_boolean, truth_eq, boolean_eq, Bool.true_and, Bool.and_true, Bool.not_true, Bool.not_false,
        Bool.not_not, Bool.cond_true, Bool.cond_false]))
end Campaign8
