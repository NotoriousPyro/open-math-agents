import OMAStatements.S_mo_14612
import Mathlib

-- Credit: @pankajarm

namespace OMA.P14612
open OMA.S_mo_14612

variable {k : Type} [Field k]

def acg (A : AssocAlg k) : AddCommGroup A.carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  neg_add_cancel := A.neg_add_cancel
  add_comm := A.add_comm
  nsmul := @nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩
  zsmul := @zsmulRec _ ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩)

theorem acg_cancel (A : AssocAlg k) (x : A.carrier) (h : x = A.add x x) : x = A.zero := by
  letI := acg A
  have h' : x + 0 = x + x := by
    show A.add x A.zero = A.add x x
    rw [A.add_zero]; exact h
  exact (add_left_cancel h').symm

instance ringA (A : AssocAlg k) : Ring A.carrier :=
  { acg A with
    mul := A.mul
    one := A.one
    mul_assoc := A.mul_assoc
    one_mul := A.one_mul
    mul_one := A.mul_one
    left_distrib := A.left_distrib
    right_distrib := A.right_distrib
    zero_mul := fun a => by
      apply acg_cancel A
      have h := A.right_distrib A.zero A.zero a
      rw [A.zero_add] at h
      exact h
    mul_zero := fun a => by
      apply acg_cancel A
      have h := A.left_distrib a A.zero A.zero
      rw [A.zero_add] at h
      exact h }

instance modA (A : AssocAlg k) : Module k A.carrier where
  smul := A.smul
  one_smul := A.one_smul
  mul_smul := A.mul_smul
  smul_add := A.smul_add
  add_smul := A.add_smul
  smul_zero := fun c => by
    apply acg_cancel A
    have h := A.smul_add c A.zero A.zero
    rw [A.zero_add] at h
    exact h
  zero_smul := fun a => by
    apply acg_cancel A
    have h := A.add_smul 0 0 a
    rw [add_zero] at h
    exact h

instance towA (A : AssocAlg k) : IsScalarTower k A.carrier A.carrier where
  smul_assoc c a b := A.smul_mul_left c a b

instance commA (A : AssocAlg k) : SMulCommClass k A.carrier A.carrier where
  smul_comm c a b := (A.smul_mul_right c a b).symm

theorem eadd (A : AssocAlg k) (a b : A.carrier) : A.add a b = a + b := rfl
theorem emul (A : AssocAlg k) (a b : A.carrier) : A.mul a b = a * b := rfl
theorem eneg (A : AssocAlg k) (a : A.carrier) : A.neg a = -a := rfl
theorem esmul (A : AssocAlg k) (c : k) (a : A.carrier) : A.smul c a = c • a := rfl
theorem ezero (A : AssocAlg k) : A.zero = 0 := rfl
theorem eone (A : AssocAlg k) : A.one = 1 := rfl
theorem ecomm (A : AssocAlg k) (a b : A.carrier) : algComm A a b = a * b - b * a := by
  show A.add _ _ = _; rw [sub_eq_add_neg]; rfl

/-! generic subtype and quotient algebras -/

def subAlg (A : AssocAlg k) (p : A.carrier → Prop) (h0 : p A.zero) (h1 : p A.one)
    (hadd : ∀ a b, p a → p b → p (A.add a b)) (hneg : ∀ a, p a → p (A.neg a))
    (hmul : ∀ a b, p a → p b → p (A.mul a b)) (hsmul : ∀ c a, p a → p (A.smul c a)) :
    AssocAlg k where
  carrier := Subtype p
  zero := ⟨A.zero, h0⟩
  one := ⟨A.one, h1⟩
  add a b := ⟨A.add a.1 b.1, hadd _ _ a.2 b.2⟩
  neg a := ⟨A.neg a.1, hneg _ a.2⟩
  mul a b := ⟨A.mul a.1 b.1, hmul _ _ a.2 b.2⟩
  smul c a := ⟨A.smul c a.1, hsmul c _ a.2⟩
  add_assoc _ _ _ := Subtype.ext (A.add_assoc _ _ _)
  zero_add a := Subtype.ext (A.zero_add _)
  add_zero a := Subtype.ext (A.add_zero _)
  neg_add_cancel a := Subtype.ext (A.neg_add_cancel _)
  add_comm a b := Subtype.ext (A.add_comm _ _)
  mul_assoc a b c := Subtype.ext (A.mul_assoc _ _ _)
  one_mul a := Subtype.ext (A.one_mul _)
  mul_one a := Subtype.ext (A.mul_one _)
  left_distrib a b c := Subtype.ext (A.left_distrib _ _ _)
  right_distrib a b c := Subtype.ext (A.right_distrib _ _ _)
  smul_add c a b := Subtype.ext (A.smul_add _ _ _)
  add_smul c d a := Subtype.ext (A.add_smul _ _ _)
  mul_smul c d a := Subtype.ext (A.mul_smul _ _ _)
  one_smul a := Subtype.ext (A.one_smul _)
  smul_mul_left c a b := Subtype.ext (A.smul_mul_left _ _ _)
  smul_mul_right c a b := Subtype.ext (A.smul_mul_right _ _ _)

def quotAlg (R : AssocAlg k) (r : R.carrier → R.carrier → Prop)
    (hadd : ∀ a b c, r a b → r (R.add a c) (R.add b c))
    (hadd' : ∀ a b c, r a b → r (R.add c a) (R.add c b))
    (hneg : ∀ a b, r a b → r (R.neg a) (R.neg b))
    (hmul : ∀ a b c, r a b → r (R.mul a c) (R.mul b c))
    (hmul' : ∀ a b c, r a b → r (R.mul c a) (R.mul c b))
    (hsmul : ∀ c a b, r a b → r (R.smul c a) (R.smul c b)) : AssocAlg k where
  carrier := Quot r
  zero := Quot.mk r R.zero
  one := Quot.mk r R.one
  add := Quot.map₂ R.add (fun a _ _ h => hadd' _ _ a h) (fun _ _ b h => hadd _ _ b h)
  neg := Quot.map R.neg hneg
  mul := Quot.map₂ R.mul (fun a _ _ h => hmul' _ _ a h) (fun _ _ b h => hmul _ _ b h)
  smul c := Quot.map (R.smul c) (hsmul c)
  add_assoc a b c := by
    induction a using Quot.ind; induction b using Quot.ind; induction c using Quot.ind
    exact congrArg (Quot.mk r) (R.add_assoc _ _ _)
  zero_add a := by
    induction a using Quot.ind; exact congrArg (Quot.mk r) (R.zero_add _)
  add_zero a := by
    induction a using Quot.ind; exact congrArg (Quot.mk r) (R.add_zero _)
  neg_add_cancel a := by
    induction a using Quot.ind; exact congrArg (Quot.mk r) (R.neg_add_cancel _)
  add_comm a b := by
    induction a using Quot.ind; induction b using Quot.ind
    exact congrArg (Quot.mk r) (R.add_comm _ _)
  mul_assoc a b c := by
    induction a using Quot.ind; induction b using Quot.ind; induction c using Quot.ind
    exact congrArg (Quot.mk r) (R.mul_assoc _ _ _)
  one_mul a := by
    induction a using Quot.ind; exact congrArg (Quot.mk r) (R.one_mul _)
  mul_one a := by
    induction a using Quot.ind; exact congrArg (Quot.mk r) (R.mul_one _)
  left_distrib a b c := by
    induction a using Quot.ind; induction b using Quot.ind; induction c using Quot.ind
    exact congrArg (Quot.mk r) (R.left_distrib _ _ _)
  right_distrib a b c := by
    induction a using Quot.ind; induction b using Quot.ind; induction c using Quot.ind
    exact congrArg (Quot.mk r) (R.right_distrib _ _ _)
  smul_add c a b := by
    induction a using Quot.ind; induction b using Quot.ind
    exact congrArg (Quot.mk r) (R.smul_add _ _ _)
  add_smul c d a := by
    induction a using Quot.ind; exact congrArg (Quot.mk r) (R.add_smul _ _ _)
  mul_smul c d a := by
    induction a using Quot.ind; exact congrArg (Quot.mk r) (R.mul_smul _ _ _)
  one_smul a := by
    induction a using Quot.ind; exact congrArg (Quot.mk r) (R.one_smul _)
  smul_mul_left c a b := by
    induction a using Quot.ind; induction b using Quot.ind
    exact congrArg (Quot.mk r) (R.smul_mul_left _ _ _)
  smul_mul_right c a b := by
    induction a using Quot.ind; induction b using Quot.ind
    exact congrArg (Quot.mk r) (R.smul_mul_right _ _ _)


/-! Part 1: Whittaker ideals and normalizers -/

section P1
variable {A : AssocAlg k} {m : LieSubalg A} (χ : LieChar m)

theorem shE (x : A.carrier) : shiftedElem χ x = x - χ.val x • (1 : A.carrier) := by
  show A.add _ _ = _; rw [sub_eq_add_neg]; rfl

theorem L_gen (a x : A.carrier) (hx : m.mem x) :
    LeftWhitIdeal χ (a * (x - χ.val x • (1 : A.carrier))) := by
  have := LeftWhitIdeal.gen (χ := χ) a x hx; rwa [shE] at this
theorem L_zero : LeftWhitIdeal χ (0 : A.carrier) := LeftWhitIdeal.zero
theorem L_add {u v : A.carrier} (hu : LeftWhitIdeal χ u) (hv : LeftWhitIdeal χ v) :
    LeftWhitIdeal χ (u + v) := LeftWhitIdeal.add hu hv

theorem L_mulLeft (b : A.carrier) {u : A.carrier} (hu : LeftWhitIdeal χ u) :
    LeftWhitIdeal χ (b * u) := by
  induction hu with
  | zero => rw [ezero, mul_zero]; exact L_zero χ
  | gen a x hx => rw [shE, emul, ← mul_assoc]; exact L_gen χ _ x hx
  | add _ _ ihu ihv => rw [eadd, mul_add]; exact L_add χ ihu ihv

theorem L_neg {u : A.carrier} (hu : LeftWhitIdeal χ u) : LeftWhitIdeal χ (-u) := by
  have := L_mulLeft χ (-1) hu; rwa [neg_one_mul] at this

theorem L_smul (c : k) {u : A.carrier} (hu : LeftWhitIdeal χ u) : LeftWhitIdeal χ (c • u) := by
  have := L_mulLeft χ (c • 1) hu; rwa [smul_mul_assoc, one_mul] at this

theorem L_mulRight {u b : A.carrier} (hu : LeftWhitIdeal χ u) (hb : LeftWhitNorm χ b) :
    LeftWhitIdeal χ (u * b) := by
  induction hu with
  | zero => rw [ezero, zero_mul]; exact L_zero χ
  | gen a x hx =>
    have h1 := hb x hx
    rw [ecomm] at h1
    have e : A.mul a (shiftedElem χ x) * b =
        (a * b) * (x - χ.val x • (1 : A.carrier)) + a * (x * b - b * x) := by
      rw [shE, emul]
      simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc]
      abel
    rw [e]; exact L_add χ (L_gen χ _ x hx) (L_mulLeft χ a h1)
  | add _ _ ihu ihv => rw [eadd, add_mul]; exact L_add χ ihu ihv

theorem R_gen (x a : A.carrier) (hx : m.mem x) :
    RightWhitIdeal χ ((x - χ.val x • (1 : A.carrier)) * a) := by
  have := RightWhitIdeal.gen (χ := χ) x a hx; rwa [shE] at this
theorem R_zero : RightWhitIdeal χ (0 : A.carrier) := RightWhitIdeal.zero
theorem R_add {u v : A.carrier} (hu : RightWhitIdeal χ u) (hv : RightWhitIdeal χ v) :
    RightWhitIdeal χ (u + v) := RightWhitIdeal.add hu hv

theorem R_mulRight (b : A.carrier) {u : A.carrier} (hu : RightWhitIdeal χ u) :
    RightWhitIdeal χ (u * b) := by
  induction hu with
  | zero => rw [ezero, zero_mul]; exact R_zero χ
  | gen x a hx => rw [shE, emul, mul_assoc]; exact R_gen χ x _ hx
  | add _ _ ihu ihv => rw [eadd, add_mul]; exact R_add χ ihu ihv

theorem R_neg {u : A.carrier} (hu : RightWhitIdeal χ u) : RightWhitIdeal χ (-u) := by
  have := R_mulRight χ (-1) hu; rwa [mul_neg_one] at this

theorem R_smul (c : k) {u : A.carrier} (hu : RightWhitIdeal χ u) : RightWhitIdeal χ (c • u) := by
  have := R_mulRight χ (c • 1) hu; rwa [mul_smul_comm, mul_one] at this

theorem R_mulLeft {u b : A.carrier} (hu : RightWhitIdeal χ u) (hb : RightWhitNorm χ b) :
    RightWhitIdeal χ (b * u) := by
  induction hu with
  | zero => rw [ezero, mul_zero]; exact R_zero χ
  | gen x a hx =>
    have h1 := hb x hx
    rw [ecomm] at h1
    have e : b * A.mul (shiftedElem χ x) a =
        (x - χ.val x • (1 : A.carrier)) * (b * a) + -((x * b - b * x) * a) := by
      rw [shE, emul]
      simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc]
      abel
    rw [e]; exact R_add χ (R_gen χ x _ hx) (R_neg χ (R_mulRight χ a h1))
  | add _ _ ihu ihv => rw [eadd, mul_add]; exact R_add χ ihu ihv

theorem LN_zero : LeftWhitNorm χ A.zero := by
  intro x _; rw [ecomm, ezero, mul_zero, zero_mul, sub_zero]; exact L_zero χ
theorem LN_one : LeftWhitNorm χ A.one := by
  intro x _; rw [ecomm, eone, mul_one, one_mul, sub_self]; exact L_zero χ
theorem LN_add (a b : A.carrier) (ha : LeftWhitNorm χ a) (hb : LeftWhitNorm χ b) :
    LeftWhitNorm χ (A.add a b) := by
  intro x hx; have h1 := ha x hx; have h2 := hb x hx; rw [ecomm] at h1 h2 ⊢
  have e : x * A.add a b - A.add a b * x = (x * a - a * x) + (x * b - b * x) := by
    rw [eadd]; noncomm_ring
  rw [e]; exact L_add χ h1 h2
theorem LN_neg (a : A.carrier) (ha : LeftWhitNorm χ a) : LeftWhitNorm χ (A.neg a) := by
  intro x hx; have h1 := ha x hx; rw [ecomm] at h1 ⊢
  have e : x * A.neg a - A.neg a * x = -(x * a - a * x) := by rw [eneg]; noncomm_ring
  rw [e]; exact L_neg χ h1
theorem LN_smul (c : k) (a : A.carrier) (ha : LeftWhitNorm χ a) :
    LeftWhitNorm χ (A.smul c a) := by
  intro x hx; have h1 := ha x hx; rw [ecomm] at h1 ⊢
  have e : x * A.smul c a - A.smul c a * x = c • (x * a - a * x) := by
    rw [esmul, smul_sub, mul_smul_comm, smul_mul_assoc]
  rw [e]; exact L_smul χ c h1
theorem LN_mul (a b : A.carrier) (ha : LeftWhitNorm χ a) (hb : LeftWhitNorm χ b) :
    LeftWhitNorm χ (A.mul a b) := by
  intro x hx; have h1 := ha x hx; have h2 := hb x hx; rw [ecomm] at h1 h2 ⊢
  have e : x * A.mul a b - A.mul a b * x = (x * a - a * x) * b + a * (x * b - b * x) := by
    rw [emul]; noncomm_ring
  rw [e]; exact L_add χ (L_mulRight χ h1 hb) (L_mulLeft χ a h2)

theorem RN_zero : RightWhitNorm χ A.zero := by
  intro x _; rw [ecomm, ezero, mul_zero, zero_mul, sub_zero]; exact R_zero χ
theorem RN_one : RightWhitNorm χ A.one := by
  intro x _; rw [ecomm, eone, mul_one, one_mul, sub_self]; exact R_zero χ
theorem RN_add (a b : A.carrier) (ha : RightWhitNorm χ a) (hb : RightWhitNorm χ b) :
    RightWhitNorm χ (A.add a b) := by
  intro x hx; have h1 := ha x hx; have h2 := hb x hx; rw [ecomm] at h1 h2 ⊢
  have e : x * A.add a b - A.add a b * x = (x * a - a * x) + (x * b - b * x) := by
    rw [eadd]; noncomm_ring
  rw [e]; exact R_add χ h1 h2
theorem RN_neg (a : A.carrier) (ha : RightWhitNorm χ a) : RightWhitNorm χ (A.neg a) := by
  intro x hx; have h1 := ha x hx; rw [ecomm] at h1 ⊢
  have e : x * A.neg a - A.neg a * x = -(x * a - a * x) := by rw [eneg]; noncomm_ring
  rw [e]; exact R_neg χ h1
theorem RN_smul (c : k) (a : A.carrier) (ha : RightWhitNorm χ a) :
    RightWhitNorm χ (A.smul c a) := by
  intro x hx; have h1 := ha x hx; rw [ecomm] at h1 ⊢
  have e : x * A.smul c a - A.smul c a * x = c • (x * a - a * x) := by
    rw [esmul, smul_sub, mul_smul_comm, smul_mul_assoc]
  rw [e]; exact R_smul χ c h1
theorem RN_mul (a b : A.carrier) (ha : RightWhitNorm χ a) (hb : RightWhitNorm χ b) :
    RightWhitNorm χ (A.mul a b) := by
  intro x hx; have h1 := ha x hx; have h2 := hb x hx; rw [ecomm] at h1 h2 ⊢
  have e : x * A.mul a b - A.mul a b * x = (x * a - a * x) * b + a * (x * b - b * x) := by
    rw [emul]; noncomm_ring
  rw [e]; exact R_add χ (R_mulRight χ b h1) (R_mulLeft χ h2 ha)

def NL : AssocAlg k :=
  subAlg A (LeftWhitNorm χ) (LN_zero χ) (LN_one χ) (LN_add χ) (LN_neg χ) (LN_mul χ) (LN_smul χ)
def NR : AssocAlg k :=
  subAlg A (RightWhitNorm χ) (RN_zero χ) (RN_one χ) (RN_add χ) (RN_neg χ) (RN_mul χ) (RN_smul χ)

def WL : AssocAlg k :=
  quotAlg (NL χ) (leftWhitRel χ)
    (fun a b c h => by
      show LeftWhitIdeal χ (A.add (A.add a.1 c.1) (A.neg (A.add b.1 c.1)))
      have e : A.add (A.add a.1 c.1) (A.neg (A.add b.1 c.1)) = A.add a.1 (A.neg b.1) := by
        simp only [eadd, eneg]; abel
      rw [e]; exact h)
    (fun a b c h => by
      show LeftWhitIdeal χ (A.add (A.add c.1 a.1) (A.neg (A.add c.1 b.1)))
      have e : A.add (A.add c.1 a.1) (A.neg (A.add c.1 b.1)) = A.add a.1 (A.neg b.1) := by
        simp only [eadd, eneg]; abel
      rw [e]; exact h)
    (fun a b h => by
      show LeftWhitIdeal χ (A.add (A.neg a.1) (A.neg (A.neg b.1)))
      have e : A.add (A.neg a.1) (A.neg (A.neg b.1)) = -(A.add a.1 (A.neg b.1)) := by
        simp only [eadd, eneg]; abel
      rw [e]; exact L_neg χ h)
    (fun a b c h => by
      show LeftWhitIdeal χ (A.add (A.mul a.1 c.1) (A.neg (A.mul b.1 c.1)))
      have e : A.add (A.mul a.1 c.1) (A.neg (A.mul b.1 c.1)) = (A.add a.1 (A.neg b.1)) * c.1 := by
        simp only [eadd, eneg, emul]; noncomm_ring
      rw [e]; exact L_mulRight χ h c.2)
    (fun a b c h => by
      show LeftWhitIdeal χ (A.add (A.mul c.1 a.1) (A.neg (A.mul c.1 b.1)))
      have e : A.add (A.mul c.1 a.1) (A.neg (A.mul c.1 b.1)) = c.1 * (A.add a.1 (A.neg b.1)) := by
        simp only [eadd, eneg, emul]; noncomm_ring
      rw [e]; exact L_mulLeft χ c.1 h)
    (fun c a b h => by
      show LeftWhitIdeal χ (A.add (A.smul c a.1) (A.neg (A.smul c b.1)))
      have e : A.add (A.smul c a.1) (A.neg (A.smul c b.1)) = c • (A.add a.1 (A.neg b.1)) := by
        simp only [eadd, eneg, esmul, smul_add, smul_neg]
      rw [e]; exact L_smul χ c h)

def WR : AssocAlg k :=
  quotAlg (NR χ) (rightWhitRel χ)
    (fun a b c h => by
      show RightWhitIdeal χ (A.add (A.add a.1 c.1) (A.neg (A.add b.1 c.1)))
      have e : A.add (A.add a.1 c.1) (A.neg (A.add b.1 c.1)) = A.add a.1 (A.neg b.1) := by
        simp only [eadd, eneg]; abel
      rw [e]; exact h)
    (fun a b c h => by
      show RightWhitIdeal χ (A.add (A.add c.1 a.1) (A.neg (A.add c.1 b.1)))
      have e : A.add (A.add c.1 a.1) (A.neg (A.add c.1 b.1)) = A.add a.1 (A.neg b.1) := by
        simp only [eadd, eneg]; abel
      rw [e]; exact h)
    (fun a b h => by
      show RightWhitIdeal χ (A.add (A.neg a.1) (A.neg (A.neg b.1)))
      have e : A.add (A.neg a.1) (A.neg (A.neg b.1)) = -(A.add a.1 (A.neg b.1)) := by
        simp only [eadd, eneg]; abel
      rw [e]; exact R_neg χ h)
    (fun a b c h => by
      show RightWhitIdeal χ (A.add (A.mul a.1 c.1) (A.neg (A.mul b.1 c.1)))
      have e : A.add (A.mul a.1 c.1) (A.neg (A.mul b.1 c.1)) = (A.add a.1 (A.neg b.1)) * c.1 := by
        simp only [eadd, eneg, emul]; noncomm_ring
      rw [e]; exact R_mulRight χ c.1 h)
    (fun a b c h => by
      show RightWhitIdeal χ (A.add (A.mul c.1 a.1) (A.neg (A.mul c.1 b.1)))
      have e : A.add (A.mul c.1 a.1) (A.neg (A.mul c.1 b.1)) = c.1 * (A.add a.1 (A.neg b.1)) := by
        simp only [eadd, eneg, emul]; noncomm_ring
      rw [e]; exact R_mulLeft χ h c.2)
    (fun c a b h => by
      show RightWhitIdeal χ (A.add (A.smul c a.1) (A.neg (A.smul c b.1)))
      have e : A.add (A.smul c a.1) (A.neg (A.smul c b.1)) = c • (A.add a.1 (A.neg b.1)) := by
        simp only [eadd, eneg, esmul, smul_add, smul_neg]
      rw [e]; exact R_smul χ c h)

end P1

theorem part1 : ∀ (k : Type) [Field k] (A : AssocAlg k) (m : LieSubalg A) (χ : LieChar m),
      ∃ (WL : AssocAlg k) (WR : AssocAlg k)
        (hL : WL.carrier = LeftWCarrier χ) (hR : WR.carrier = RightWCarrier χ),
        (∀ (a b : Subtype (LeftWhitNorm χ)) (hab : LeftWhitNorm χ (A.mul a.1 b.1)),
          WL.mul (hL.symm ▸ Quot.mk (leftWhitRel χ) a)
                 (hL.symm ▸ Quot.mk (leftWhitRel χ) b) =
            (hL.symm ▸ Quot.mk (leftWhitRel χ) ⟨A.mul a.1 b.1, hab⟩)) ∧
        (∀ (a b : Subtype (RightWhitNorm χ)) (hab : RightWhitNorm χ (A.mul a.1 b.1)),
          WR.mul (hR.symm ▸ Quot.mk (rightWhitRel χ) a)
                 (hR.symm ▸ Quot.mk (rightWhitRel χ) b) =
            (hR.symm ▸ Quot.mk (rightWhitRel χ) ⟨A.mul a.1 b.1, hab⟩)) := by
  intro k _ A m χ
  exact ⟨WL χ, WR χ, rfl, rfl, fun a b hab => rfl, fun a b hab => rfl⟩


/-! Part 2a -/

section P2a
variable {g : LieAlg k}

def lacg (g : LieAlg k) : AddCommGroup g.carrier where
  add := g.add
  zero := g.zero
  neg := g.neg
  add_assoc := g.add_assoc
  zero_add := g.zero_add
  add_zero := g.add_zero
  neg_add_cancel := g.neg_add_cancel
  add_comm := g.add_comm
  nsmul := @nsmulRec _ ⟨g.zero⟩ ⟨g.add⟩
  zsmul := @zsmulRec _ ⟨g.zero⟩ ⟨g.add⟩ ⟨g.neg⟩ (@nsmulRec _ ⟨g.zero⟩ ⟨g.add⟩)

theorem br_anti (a b : g.carrier) : g.bracket b a = g.neg (g.bracket a b) := by
  letI := lacg g
  have h := g.bracket_self (g.add a b)
  rw [g.bracket_add_left, g.bracket_add_right, g.bracket_add_right, g.bracket_self,
    g.bracket_self] at h
  change (0 + g.bracket a b) + (g.bracket b a + 0) = 0 at h
  rw [zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

theorem br_neg_right (a b : g.carrier) : g.bracket a (g.neg b) = g.neg (g.bracket a b) := by
  letI := lacg g
  let F : g.carrier →+ g.carrier := AddMonoidHom.mk' (g.bracket a) (g.bracket_add_right a)
  exact F.map_neg b

theorem neg_neg' (a : g.carrier) : g.neg (g.neg a) = a := by
  letI := lacg g
  exact neg_neg a

def tauL {T : Sl2Triple g} (C : CartanWeylData g T) : LieAntiInv g where
  fn x := C.w0.fn (C.sigma.fn x)
  map_add a b := by rw [C.sigma.map_add, C.w0.map_add]
  map_smul c a := by rw [C.sigma.map_smul, C.w0.map_smul]
  map_bracket a b := by rw [C.sigma.map_bracket, C.w0.map_bracket]
  invol x := by rw [← C.comm_w0_sigma (C.sigma.fn x), C.w0_invol, C.sigma.invol]

end P2a

theorem part2a : ∀ (k : Type) [Field k] (g : LieAlg k) (T : Sl2Triple g) (C : CartanWeylData g T),
      ∃ τ : LieAntiInv g,
        (∀ x, τ.fn x = C.w0.fn (C.sigma.fn x)) ∧
        τ.fn T.e = T.e ∧
        τ.fn T.f = T.f ∧
        τ.fn T.h = g.neg T.h ∧
        (∀ (j : k) (x : g.carrier),
          g.bracket T.h x = g.smul j x → g.bracket T.h (τ.fn x) = g.smul j (τ.fn x)) ∧
        (∀ x, C.form T.e (τ.fn x) = C.form T.e x) := by
  intro k _ g T C
  have he : (tauL C).fn T.e = T.e := by
    show C.w0.fn (C.sigma.fn T.e) = T.e; rw [C.sigma_e, C.w0_f]
  have hh : (tauL C).fn T.h = g.neg T.h := by
    show C.w0.fn (C.sigma.fn T.h) = _; rw [C.sigma_h, C.w0_h]
  refine ⟨tauL C, fun x => rfl, he, ?_, hh, ?_, ?_⟩
  · show C.w0.fn (C.sigma.fn T.f) = T.f; rw [C.sigma_f, C.w0_e]
  · intro j x hx
    have h1 := congrArg (tauL C).fn hx
    rw [(tauL C).map_bracket, (tauL C).map_smul, hh, br_neg_right] at h1
    rw [br_anti, h1]
  · intro x
    calc C.form T.e ((tauL C).fn x) = C.form ((tauL C).fn T.e) ((tauL C).fn x) := by rw [he]
      _ = C.form T.e x := by
        show C.form (C.w0.fn (C.sigma.fn T.e)) (C.w0.fn (C.sigma.fn x)) = _
        rw [C.form_w0, C.form_sigma]

/-! Part 2b -/

section P2b
variable {A : AssocAlg k}

def tAdd (τ : AlgAntiInv A) : A.carrier →+ A.carrier := AddMonoidHom.mk' τ.fn τ.map_add

theorem t_neg (τ : AlgAntiInv A) (a : A.carrier) : τ.fn (-a) = -τ.fn a := (tAdd τ).map_neg a
theorem t_sub (τ : AlgAntiInv A) (a b : A.carrier) : τ.fn (a - b) = τ.fn a - τ.fn b :=
  (tAdd τ).map_sub a b
theorem t_zero (τ : AlgAntiInv A) : τ.fn 0 = 0 := (tAdd τ).map_zero
theorem t_mul (τ : AlgAntiInv A) (a b : A.carrier) : τ.fn (a * b) = τ.fn b * τ.fn a :=
  τ.map_mul a b
theorem t_add (τ : AlgAntiInv A) (a b : A.carrier) : τ.fn (a + b) = τ.fn a + τ.fn b :=
  τ.map_add a b
theorem t_smul (τ : AlgAntiInv A) (c : k) (a : A.carrier) : τ.fn (c • a) = c • τ.fn a :=
  τ.map_smul c a
theorem t_one (τ : AlgAntiInv A) : τ.fn 1 = 1 := τ.map_one

variable {m : LieSubalg A} (χ : LieChar m) (τ : AlgAntiInv A)
  (hm : ∀ {x}, m.mem x → m.mem (τ.fn x)) (hχ : ∀ {x}, m.mem x → χ.val (τ.fn x) = χ.val x)
include hm hχ

theorem t_sh (x : A.carrier) (hx : m.mem x) :
    τ.fn (x - χ.val x • (1 : A.carrier)) = τ.fn x - χ.val (τ.fn x) • (1 : A.carrier) := by
  rw [t_sub, t_smul, t_one, hχ hx]

theorem tI_LR {u : A.carrier} (hu : LeftWhitIdeal χ u) : RightWhitIdeal χ (τ.fn u) := by
  induction hu with
  | zero => rw [ezero, t_zero]; exact R_zero χ
  | gen a x hx => rw [shE, emul, t_mul, t_sh χ τ hm hχ x hx]; exact R_gen χ _ _ (hm hx)
  | add _ _ ihu ihv => rw [eadd, t_add]; exact R_add χ ihu ihv

theorem tI_RL {u : A.carrier} (hu : RightWhitIdeal χ u) : LeftWhitIdeal χ (τ.fn u) := by
  induction hu with
  | zero => rw [ezero, t_zero]; exact L_zero χ
  | gen x a hx => rw [shE, emul, t_mul, t_sh χ τ hm hχ x hx]; exact L_gen χ _ _ (hm hx)
  | add _ _ ihu ihv => rw [eadd, t_add]; exact L_add χ ihu ihv

theorem tN_LR {a : A.carrier} (ha : LeftWhitNorm χ a) : RightWhitNorm χ (τ.fn a) := by
  intro x hx
  have h1 := tI_LR χ τ hm hχ (ha (τ.fn x) (hm hx))
  rw [ecomm, t_sub, t_mul, t_mul, τ.invol] at h1
  rw [ecomm]
  have e : x * τ.fn a - τ.fn a * x = -(τ.fn a * x - x * τ.fn a) := by abel
  rw [e]; exact R_neg χ h1

theorem tN_RL {a : A.carrier} (ha : RightWhitNorm χ a) : LeftWhitNorm χ (τ.fn a) := by
  intro x hx
  have h1 := tI_RL χ τ hm hχ (ha (τ.fn x) (hm hx))
  rw [ecomm, t_sub, t_mul, t_mul, τ.invol] at h1
  rw [ecomm]
  have e : x * τ.fn a - τ.fn a * x = -(τ.fn a * x - x * τ.fn a) := by abel
  rw [e]; exact L_neg χ h1

def tauLR : AlgAntiHom (WL χ) (WR χ) where
  fn := Quot.map (fun a => (⟨τ.fn a.1, tN_LR χ τ hm hχ a.2⟩ : Subtype (RightWhitNorm χ)))
    (fun a b h => by
      show RightWhitIdeal χ (τ.fn a.1 + -τ.fn b.1)
      rw [← t_neg, ← t_add]; exact tI_LR χ τ hm hχ h)
  map_one := congrArg (Quot.mk _) (Subtype.ext τ.map_one)
  map_add a b := by
    induction a using Quot.ind; induction b using Quot.ind
    exact congrArg (Quot.mk _) (Subtype.ext (τ.map_add _ _))
  map_mul a b := by
    induction a using Quot.ind; induction b using Quot.ind
    exact congrArg (Quot.mk _) (Subtype.ext (τ.map_mul _ _))
  map_smul c a := by
    induction a using Quot.ind
    exact congrArg (Quot.mk _) (Subtype.ext (τ.map_smul _ _))

def tauRL : AlgAntiHom (WR χ) (WL χ) where
  fn := Quot.map (fun a => (⟨τ.fn a.1, tN_RL χ τ hm hχ a.2⟩ : Subtype (LeftWhitNorm χ)))
    (fun a b h => by
      show LeftWhitIdeal χ (τ.fn a.1 + -τ.fn b.1)
      rw [← t_neg, ← t_add]; exact tI_RL χ τ hm hχ h)
  map_one := congrArg (Quot.mk _) (Subtype.ext τ.map_one)
  map_add a b := by
    induction a using Quot.ind; induction b using Quot.ind
    exact congrArg (Quot.mk _) (Subtype.ext (τ.map_add _ _))
  map_mul a b := by
    induction a using Quot.ind; induction b using Quot.ind
    exact congrArg (Quot.mk _) (Subtype.ext (τ.map_mul _ _))
  map_smul c a := by
    induction a using Quot.ind
    exact congrArg (Quot.mk _) (Subtype.ext (τ.map_smul _ _))

end P2b

def varsig {B C : AssocAlg k} (t : AlgAntiHom B C) (ψ : AlgHom C B) (ψInv : AlgHom B C)
    (h1 : ∀ u, ψ.fn (ψInv.fn u) = u) (h2 : ∀ u, t.fn (ψ.fn (t.fn u)) = ψInv.fn u) :
    AlgAntiInv B where
  fn u := ψ.fn (t.fn u)
  map_one := by rw [t.map_one, ψ.map_one]
  map_add a b := by rw [t.map_add, ψ.map_add]
  map_mul a b := by rw [t.map_mul, ψ.map_mul]
  map_smul c a := by rw [t.map_smul, ψ.map_smul]
  invol u := by rw [h2, h1]

theorem part2b : ∀ (k : Type) [Field k] (A : AssocAlg k) (m : LieSubalg A) (χ : LieChar m)
      (τ : AlgAntiInv A),
      (∀ {x}, m.mem x → m.mem (τ.fn x)) →
      (∀ {x}, m.mem x → χ.val (τ.fn x) = χ.val x) →
      ∃ (WL WR : AssocAlg k)
        (tauLR : AlgAntiHom WL WR) (tauRL : AlgAntiHom WR WL),
        WL.carrier = LeftWCarrier χ ∧
        WR.carrier = RightWCarrier χ ∧
        (∀ u, tauRL.fn (tauLR.fn u) = u) ∧
        (∀ v, tauLR.fn (tauRL.fn v) = v) ∧
        (∀ (ψ : AlgHom WR WL) (ψInv : AlgHom WL WR),
          (∀ v, ψInv.fn (ψ.fn v) = v) →
          (∀ u, ψ.fn (ψInv.fn u) = u) →
          (∀ u, tauLR.fn (ψ.fn (tauLR.fn u)) = ψInv.fn u) →
          ∃ ς : AlgAntiInv WL, ∀ u, ς.fn u = ψ.fn (tauLR.fn u)) := by
  intro k _ A m χ τ hm hχ
  refine ⟨WL χ, WR χ, tauLR χ τ hm hχ, tauRL χ τ hm hχ, rfl, rfl, ?_, ?_, ?_⟩
  · intro u; induction u using Quot.ind
    exact congrArg (Quot.mk _) (Subtype.ext (τ.invol _))
  · intro u; induction u using Quot.ind
    exact congrArg (Quot.mk _) (Subtype.ext (τ.invol _))
  · intro ψ ψInv _ h1 h2
    exact ⟨varsig _ ψ ψInv h1 h2, fun u => rfl⟩


/-! Part 3 -/

section P3
variable {W : AssocAlg k} {ς : AlgAntiInv W} (D : VermaHCData W ς)

def hcAdd : W.carrier →+ k := AddMonoidHom.mk' D.hc D.hc_add

theorem hc_symm (u v : W.carrier) : D.hc (ς.fn u * v) = D.hc (ς.fn v * u) := by
  rw [← D.hc_anti (ς.fn u * v), t_mul, ς.invol]

theorem hc_resp (a b₁ b₂ : W.carrier) (h : vermaRel D b₁ b₂) :
    D.hc (ς.fn a * b₁) = D.hc (ς.fn a * b₂) := by
  have h1 := D.hc_ideal (D.ideal_mul_left (ς.fn a) h)
  have e : ς.fn a * b₁ = ς.fn a * b₂ + W.mul (ς.fn a) (W.add b₁ (W.neg b₂)) := by
    rw [emul, eadd, eneg]; noncomm_ring
  rw [e]; exact (D.hc_add _ _).trans (by rw [h1, add_zero])

def vAct (a : W.carrier) : VermaMod D → VermaMod D :=
  Quot.map (W.mul a) (fun u v h => by
    show D.ideal (W.add (W.mul a u) (W.neg (W.mul a v)))
    have e : W.add (W.mul a u) (W.neg (W.mul a v)) = W.mul a (W.add u (W.neg v)) := by
      simp only [emul, eadd, eneg]; noncomm_ring
    rw [e]; exact D.ideal_mul_left a h)

def vAdd : VermaMod D → VermaMod D → VermaMod D :=
  Quot.map₂ W.add
    (fun a u v h => by
      show D.ideal (W.add (W.add a u) (W.neg (W.add a v)))
      have e : W.add (W.add a u) (W.neg (W.add a v)) = W.add u (W.neg v) := by
        simp only [eadd, eneg]; abel
      rw [e]; exact h)
    (fun u v a h => by
      show D.ideal (W.add (W.add u a) (W.neg (W.add v a)))
      have e : W.add (W.add u a) (W.neg (W.add v a)) = W.add u (W.neg v) := by
        simp only [eadd, eneg]; abel
      rw [e]; exact h)

def vSmul (c : k) : VermaMod D → VermaMod D :=
  Quot.map (W.smul c) (fun u v h => by
    show D.ideal (W.add (W.smul c u) (W.neg (W.smul c v)))
    have e : W.add (W.smul c u) (W.neg (W.smul c v)) = W.smul c (W.add u (W.neg v)) := by
      simp only [esmul, eadd, eneg, smul_add, smul_neg]
    rw [e]; exact D.ideal_smul c h)

def vPair : VermaMod D → VermaMod D → k :=
  Quot.lift₂ (fun u v => D.hc (ς.fn u * v)) (fun a b₁ b₂ h => hc_resp D a b₁ b₂ h)
    (fun a₁ a₂ b h => by
      show D.hc (ς.fn a₁ * b) = D.hc (ς.fn a₂ * b)
      rw [hc_symm D a₁, hc_symm D a₂]; exact hc_resp D b a₁ a₂ h)

def vForm : ContravariantForm D (vAct D) (vAdd D) (vSmul D) where
  pair := vPair D
  add_left x y z := by
    induction x using Quot.ind; induction y using Quot.ind; induction z using Quot.ind
    show D.hc (ς.fn (W.add _ _) * _) = D.hc (ς.fn _ * _) + D.hc (ς.fn _ * _)
    rw [ς.map_add, eadd, add_mul]; exact D.hc_add _ _
  add_right x y z := by
    induction x using Quot.ind; induction y using Quot.ind; induction z using Quot.ind
    show D.hc (ς.fn _ * W.add _ _) = D.hc (ς.fn _ * _) + D.hc (ς.fn _ * _)
    rw [eadd, mul_add]; exact D.hc_add _ _
  smul_left c x y := by
    induction x using Quot.ind; induction y using Quot.ind
    show D.hc (ς.fn (W.smul c _) * _) = c * D.hc (ς.fn _ * _)
    rw [ς.map_smul, esmul, smul_mul_assoc]; exact D.hc_smul _ _
  smul_right c x y := by
    induction x using Quot.ind; induction y using Quot.ind
    show D.hc (ς.fn _ * W.smul c _) = c * D.hc (ς.fn _ * _)
    rw [esmul, mul_smul_comm]; exact D.hc_smul _ _
  contravariant w x y := by
    induction x using Quot.ind; induction y using Quot.ind
    show D.hc (ς.fn (W.mul w _) * _) = D.hc (ς.fn _ * W.mul (ς.fn w) _)
    rw [emul, emul, t_mul, mul_assoc]

theorem mkJ {j : W.carrier} (hj : D.ideal j) : Quot.mk (vermaRel D) j = Quot.mk (vermaRel D) 0 :=
  Quot.sound (by
    show D.ideal (W.add j (W.neg W.zero))
    have e : W.add j (W.neg W.zero) = j := by simp only [eadd, eneg, ezero]; abel
    rw [e]; exact hj)

theorem uniq (B' : ContravariantForm D (vAct D) (vAdd D) (vSmul D))
    (h1 : B'.pair (Quot.mk (vermaRel D) W.one) (Quot.mk (vermaRel D) W.one) = 1) :
    ∀ x y, B'.pair x y = (vForm D).pair x y := by
  have z0 : vSmul D 0 (Quot.mk (vermaRel D) 0) = Quot.mk (vermaRel D) 0 :=
    congrArg (Quot.mk _) (smul_zero (0 : k))
  have L0 : ∀ x, B'.pair x (Quot.mk (vermaRel D) 0) = 0 := by
    intro x; rw [← z0, B'.smul_right, zero_mul]
  have L0' : ∀ y, B'.pair (Quot.mk (vermaRel D) 0) y = 0 := by
    intro y; rw [← z0, B'.smul_left, zero_mul]
  have mk1 : ∀ u, vAct D u (Quot.mk (vermaRel D) W.one) = Quot.mk (vermaRel D) u :=
    fun u => congrArg (Quot.mk _) (W.mul_one u)
  have L1 : ∀ w, B'.pair (Quot.mk (vermaRel D) W.one) (Quot.mk (vermaRel D) w) = D.hc w := by
    intro w
    obtain ⟨u, v, hu, hv, hw⟩ := D.decomp w
    have e : Quot.mk (vermaRel D) w = vAdd D (vSmul D (D.hc w) (Quot.mk (vermaRel D) W.one))
        (vAdd D (Quot.mk (vermaRel D) (ς.fn u)) (Quot.mk (vermaRel D) v)) := by
      conv_lhs => rw [hw]
      rfl
    rw [e, B'.add_right, B'.add_right, B'.smul_right, h1, mkJ D hv, L0, ← mk1 (ς.fn u),
      ← B'.contravariant, mk1, mkJ D hu, L0', mul_one, add_zero, add_zero]
  intro x y
  induction x using Quot.ind with | _ u => ?_
  induction y using Quot.ind with | _ v => ?_
  rw [← mk1 u, B'.contravariant, mk1]
  show B'.pair _ (Quot.mk _ (W.mul (ς.fn u) v)) = D.hc (ς.fn u * v)
  rw [L1]; rfl

end P3

theorem part3 : ∀ (k : Type) [Field k] (W : AssocAlg k) (ς : AlgAntiInv W) (D : VermaHCData W ς),
      ∃ (act : W.carrier → VermaMod D → VermaMod D)
        (mAdd : VermaMod D → VermaMod D → VermaMod D)
        (mSmul : k → VermaMod D → VermaMod D)
        (B : ContravariantForm D act mAdd mSmul),
        (∀ a u, act a (Quot.mk (vermaRel D) u) = Quot.mk (vermaRel D) (W.mul a u)) ∧
        B.pair (Quot.mk (vermaRel D) W.one) (Quot.mk (vermaRel D) W.one) = 1 ∧
        (∀ x y, B.pair x y = B.pair y x) ∧
        (∀ B' : ContravariantForm D act mAdd mSmul,
          B'.pair (Quot.mk (vermaRel D) W.one) (Quot.mk (vermaRel D) W.one) = 1 →
          ∀ x y, B'.pair x y = B.pair x y) ∧
        (let rad : VermaMod D → Prop := fun x => ∀ y, B.pair x y = 0
         ¬ rad (Quot.mk (vermaRel D) W.one) ∧
         (∀ x y, rad x → rad y → rad (mAdd x y)) ∧
         (∀ c x, rad x → rad (mSmul c x)) ∧
         (∀ w x, rad x → rad (act w x)) ∧
         (∀ (N : VermaMod D → Prop),
           (∀ w x, N x → N (act w x)) →
           (∀ u, N (Quot.mk (vermaRel D) u) → D.hc u = 0) →
           ∀ x, N x → rad x)) := by
  intro k _ W ς D
  have hone : (vForm D).pair (Quot.mk (vermaRel D) W.one) (Quot.mk (vermaRel D) W.one) = 1 := by
    show D.hc (ς.fn W.one * W.one) = 1
    rw [ς.map_one, eone, mul_one]; exact D.hc_one
  have hsym : ∀ x y, (vForm D).pair x y = (vForm D).pair y x := by
    intro x y
    induction x using Quot.ind; induction y using Quot.ind
    exact hc_symm D _ _
  refine ⟨vAct D, vAdd D, vSmul D, vForm D, fun a u => rfl, hone, hsym, uniq D, ?_⟩
  intro rad
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := h (Quot.mk (vermaRel D) W.one); rw [hone] at this; exact one_ne_zero this
  · intro x y hx hy z; rw [(vForm D).add_left, hx z, hy z, add_zero]
  · intro c x hx z; rw [(vForm D).smul_left, hx z, mul_zero]
  · intro w x hx z; rw [(vForm D).contravariant, hx]
  · intro N hN hhc x hx y
    induction x using Quot.ind with | _ u => ?_
    induction y using Quot.ind with | _ v => ?_
    rw [hsym]
    exact hhc _ (hN (ς.fn v) _ hx)


/-! Part 4a -/

section P4a
variable (k)

def gl3 : LieAlg k where
  carrier := Matrix (Fin 3) (Fin 3) k
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· • ·)
  bracket a b := a * b - b * a
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  neg_add_cancel := neg_add_cancel
  add_comm := add_comm
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul := one_smul k
  bracket_add_left a b c := by simp only [add_mul, mul_add]; abel
  bracket_add_right a b c := by simp only [add_mul, mul_add]; abel
  bracket_smul_left c a b := by simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  bracket_smul_right c a b := by simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  bracket_self a := sub_self _
  jacobi a b c := by noncomm_ring

def mE : Matrix (Fin 3) (Fin 3) k := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
def mF : Matrix (Fin 3) (Fin 3) k := !![0, 0, 0; 1, 0, 0; 0, 0, 0]
def mH : Matrix (Fin 3) (Fin 3) k := !![1, 0, 0; 0, -1, 0; 0, 0, 0]
def mX1 : Matrix (Fin 3) (Fin 3) k := !![0, 0, 1; 0, 0, 0; 0, 0, 0]
def mX2 : Matrix (Fin 3) (Fin 3) k := !![0, 0, 0; 0, 0, 0; 0, 1, 0]

def trip : Sl2Triple (gl3 k) where
  e := mE k
  h := mH k
  f := mF k
  he := by
    show mH k * mE k - mE k * mH k = (1 + 1 : k) • mE k
    ext i j; fin_cases i <;> fin_cases j <;> simp [mH, mE, Matrix.mul_apply, Fin.sum_univ_three]
  hf := by
    show mH k * mF k - mF k * mH k = -((1 + 1 : k) • mF k)
    ext i j; fin_cases i <;> fin_cases j <;> simp [mH, mF, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  ef := by
    show mE k * mF k - mF k * mE k = mH k
    ext i j; fin_cases i <;> fin_cases j <;> simp [mH, mE, mF, Matrix.mul_apply, Fin.sum_univ_three]

def sw : Equiv.Perm (Fin 3) := Equiv.swap 0 1

def sig3 : LieAntiInv (gl3 k) where
  fn := fun (X : Matrix (Fin 3) (Fin 3) k) => X.transpose
  map_add := fun (a b : Matrix (Fin 3) (Fin 3) k) => Matrix.transpose_add a b
  map_smul := fun c (a : Matrix (Fin 3) (Fin 3) k) => Matrix.transpose_smul c a
  map_bracket := fun (a b : Matrix (Fin 3) (Fin 3) k) => by
    show (a * b - b * a).transpose = b.transpose * a.transpose - a.transpose * b.transpose
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul]
  invol := fun (a : Matrix (Fin 3) (Fin 3) k) => Matrix.transpose_transpose a

def w03 : LieAut (gl3 k) where
  fn := fun (X : Matrix (Fin 3) (Fin 3) k) => X.submatrix sw sw
  map_add := fun (a b : Matrix (Fin 3) (Fin 3) k) => rfl
  map_smul := fun c (a : Matrix (Fin 3) (Fin 3) k) => rfl
  map_bracket := fun (a b : Matrix (Fin 3) (Fin 3) k) => by
    show (a * b - b * a).submatrix sw sw =
      a.submatrix sw sw * b.submatrix sw sw - b.submatrix sw sw * a.submatrix sw sw
    rw [show (a * b - b * a).submatrix sw sw = (a * b).submatrix sw sw - (b * a).submatrix sw sw
      from rfl, Matrix.submatrix_mul_equiv a b sw sw sw,
      Matrix.submatrix_mul_equiv b a sw sw sw]

def cwd : CartanWeylData (gl3 k) (trip k) where
  sigma := sig3 k
  w0 := w03 k
  w0_invol := fun (x : Matrix (Fin 3) (Fin 3) k) => by
    show (x.submatrix sw sw).submatrix sw sw = x
    ext i j; simp [sw, Matrix.submatrix_apply, Equiv.swap_apply_self]
  comm_w0_sigma := fun (x : Matrix (Fin 3) (Fin 3) k) => by
    show (x.transpose).submatrix sw sw = (x.submatrix sw sw).transpose
    rw [Matrix.transpose_submatrix]
  sigma_e := by
    show (mE k).transpose = mF k
    ext i j; fin_cases i <;> fin_cases j <;> simp [mE, mF]
  sigma_f := by
    show (mF k).transpose = mE k
    ext i j; fin_cases i <;> fin_cases j <;> simp [mE, mF]
  sigma_h := by
    show (mH k).transpose = mH k
    ext i j; fin_cases i <;> fin_cases j <;> simp [mH]
  w0_e := by
    show (mE k).submatrix sw sw = mF k
    ext i j; fin_cases i <;> fin_cases j <;> simp [mE, mF, sw, Equiv.swap_apply_def]
  w0_f := by
    show (mF k).submatrix sw sw = mE k
    ext i j; fin_cases i <;> fin_cases j <;> simp [mE, mF, sw, Equiv.swap_apply_def]
  w0_h := by
    show (mH k).submatrix sw sw = -mH k
    ext i j; fin_cases i <;> fin_cases j <;> simp [mH, sw, Equiv.swap_apply_def]
  form _ _ := 0
  form_sigma _ _ := rfl
  form_w0 _ _ := rfl

end P4a

theorem part4a : ∀ (k : Type) [Field k],
      ∃ (g : LieAlg k) (T : Sl2Triple g) (C : CartanWeylData g T)
        (x₁ x₂ : g.carrier),
        x₁ ≠ x₂ ∧
        x₁ ≠ g.zero ∧
        g.bracket T.h x₁ = x₁ ∧
        g.bracket T.h x₂ = x₂ ∧
        C.w0.fn (C.sigma.fn x₁) = x₂ ∧
        C.w0.fn (C.sigma.fn x₂) = x₁ := by
  intro k _
  refine ⟨gl3 k, trip k, cwd k, mX1 k, mX2 k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrFun (congrFun h 0) 2
    simp [mX1, mX2] at this
  · intro h
    have := congrFun (congrFun h 0) 2
    change (1 : k) = 0 at this
    exact one_ne_zero this
  · show mH k * mX1 k - mX1 k * mH k = mX1 k
    ext i j; fin_cases i <;> fin_cases j <;> simp [mH, mX1, Matrix.mul_apply, Fin.sum_univ_three]
  · show mH k * mX2 k - mX2 k * mH k = mX2 k
    ext i j; fin_cases i <;> fin_cases j <;> simp [mH, mX2, Matrix.mul_apply, Fin.sum_univ_three]
  · show ((mX1 k).transpose).submatrix sw sw = mX2 k
    ext i j; fin_cases i <;> fin_cases j <;> simp [mX1, mX2, sw, Equiv.swap_apply_def]
  · show ((mX2 k).transpose).submatrix sw sw = mX1 k
    ext i j; fin_cases i <;> fin_cases j <;> simp [mX1, mX2, sw, Equiv.swap_apply_def]


/-! Part 4b: the algebra k<e,f>/(e^2, f^2, efe - c e, fef - c f) with basis 1, e, f, ef, fe -/

structure F5 (k : Type) where
  a : k
  b : k
  d : k
  p : k
  q : k

theorem F5.ext' {x y : F5 k} (h1 : x.a = y.a) (h2 : x.b = y.b) (h3 : x.d = y.d)
    (h4 : x.p = y.p) (h5 : x.q = y.q) : x = y := by
  cases x; cases y; simp_all

def fmul (c : k) (x y : F5 k) : F5 k :=
  ⟨x.a * y.a, x.a * y.b + x.b * y.a + c * (x.b * y.q + x.p * y.b),
    x.a * y.d + x.d * y.a + c * (x.d * y.p + x.q * y.d),
    x.a * y.p + x.p * y.a + x.b * y.d + c * x.p * y.p,
    x.a * y.q + x.q * y.a + x.d * y.b + c * x.q * y.q⟩
def fadd (x y : F5 k) : F5 k := ⟨x.a + y.a, x.b + y.b, x.d + y.d, x.p + y.p, x.q + y.q⟩
def fneg (x : F5 k) : F5 k := ⟨-x.a, -x.b, -x.d, -x.p, -x.q⟩
def fsmul (t : k) (x : F5 k) : F5 k := ⟨t * x.a, t * x.b, t * x.d, t * x.p, t * x.q⟩

def W5 (c : k) : AssocAlg k where
  carrier := F5 k
  zero := ⟨0, 0, 0, 0, 0⟩
  one := ⟨1, 0, 0, 0, 0⟩
  add := fadd
  neg := fneg
  mul := fmul c
  smul := fsmul
  add_assoc x y z := by apply F5.ext' <;> simp only [fadd] <;> ring
  zero_add x := by apply F5.ext' <;> simp only [fadd] <;> ring
  add_zero x := by apply F5.ext' <;> simp only [fadd] <;> ring
  neg_add_cancel x := by apply F5.ext' <;> simp only [fadd, fneg] <;> ring
  add_comm x y := by apply F5.ext' <;> simp only [fadd] <;> ring
  mul_assoc x y z := by apply F5.ext' <;> simp only [fmul] <;> ring
  one_mul x := by apply F5.ext' <;> simp only [fmul] <;> ring
  mul_one x := by apply F5.ext' <;> simp only [fmul] <;> ring
  left_distrib x y z := by apply F5.ext' <;> simp only [fmul, fadd] <;> ring
  right_distrib x y z := by apply F5.ext' <;> simp only [fmul, fadd] <;> ring
  smul_add t x y := by apply F5.ext' <;> simp only [fsmul, fadd] <;> ring
  add_smul s t x := by apply F5.ext' <;> simp only [fsmul, fadd] <;> ring
  mul_smul s t x := by apply F5.ext' <;> simp only [fsmul] <;> ring
  one_smul x := by apply F5.ext' <;> simp only [fsmul] <;> ring
  smul_mul_left t x y := by apply F5.ext' <;> simp only [fsmul, fmul] <;> ring
  smul_mul_right t x y := by apply F5.ext' <;> simp only [fsmul, fmul] <;> ring

def fsw (x : F5 k) : F5 k := ⟨x.a, x.d, x.b, x.p, x.q⟩

def sig5 (c : k) : AlgAntiInv (W5 c) where
  fn := fsw
  map_one := rfl
  map_add x y := rfl
  map_mul x y := by
    show fsw (fmul c x y) = fmul c (fsw y) (fsw x)
    apply F5.ext' <;> simp only [fsw, fmul] <;> ring
  map_smul t x := rfl
  invol x := rfl

def D5 (c : k) : VermaHCData (W5 c) (sig5 c) where
  ideal x := x.d = 0 ∧ x.a + c * x.p = 0
  ideal_zero := by
    show (0 : k) = 0 ∧ (0 : k) + c * 0 = 0
    simp
  ideal_add := by
    intro u v hu hv
    show u.d + v.d = 0 ∧ (u.a + v.a) + c * (u.p + v.p) = 0
    obtain ⟨h1, h2⟩ := hu; obtain ⟨h3, h4⟩ := hv
    constructor
    · linear_combination h1 + h3
    · linear_combination h2 + h4
  ideal_smul := by
    intro t u hu
    show t * u.d = 0 ∧ t * u.a + c * (t * u.p) = 0
    obtain ⟨h1, h2⟩ := hu
    constructor
    · linear_combination t * h1
    · linear_combination t * h2
  ideal_mul_left := by
    intro y x hx
    obtain ⟨h1, h2⟩ := hx
    show (fmul c y x).d = 0 ∧ (fmul c y x).a + c * (fmul c y x).p = 0
    simp only [fmul]
    constructor
    · linear_combination (y.a + c * y.q) * h1 + y.d * h2
    · linear_combination (y.a + c * y.p) * h2 + c * y.b * h1
  hc x := x.a + c * x.p
  hc_one := by show (1 : k) + c * 0 = 1; ring
  hc_add x y := by show (x.a + y.a) + c * (x.p + y.p) = _; ring
  hc_smul t x := by show t * x.a + c * (t * x.p) = _; ring
  hc_anti x := rfl
  hc_ideal := by
    intro u hu; exact hu.2
  decomp := by
    intro w
    refine ⟨⟨0, w.d, 0, 0, 0⟩, ⟨-c * w.p, w.b, 0, w.p, w.q⟩, ⟨rfl, by ring⟩, ⟨rfl, by ring⟩, ?_⟩
    show w = fadd (fsmul (w.a + c * w.p) ⟨1, 0, 0, 0, 0⟩)
      (fadd (fsw ⟨0, w.d, 0, 0, 0⟩) ⟨-c * w.p, w.b, 0, w.p, w.q⟩)
    apply F5.ext' <;> simp only [fadd, fsmul, fsw] <;> ring

theorem part4b : ∀ (k : Type) [Field k] (c : k),
      ∃ (W : AssocAlg k) (ς : AlgAntiInv W) (D : VermaHCData W ς)
        (act : W.carrier → VermaMod D → VermaMod D)
        (mAdd : VermaMod D → VermaMod D → VermaMod D)
        (mSmul : k → VermaMod D → VermaMod D)
        (B : ContravariantForm D act mAdd mSmul)
        (f a b : W.carrier),
        W.mul a b ≠ W.mul b a ∧
        (∀ u v, act u (Quot.mk (vermaRel D) v) = Quot.mk (vermaRel D) (W.mul u v)) ∧
        B.pair (Quot.mk (vermaRel D) W.one) (Quot.mk (vermaRel D) W.one) = 1 ∧
        B.pair (act f (Quot.mk (vermaRel D) W.one))
               (act f (Quot.mk (vermaRel D) W.one)) = c ∧
        (c = 1 → ∀ x, (∀ y, B.pair x y = 0) → x = Quot.mk (vermaRel D) W.zero) ∧
        (c = 0 → act f (Quot.mk (vermaRel D) W.one) ≠ Quot.mk (vermaRel D) W.zero ∧
          ∀ y, B.pair (act f (Quot.mk (vermaRel D) W.one)) y = 0) := by
  intro k _ c
  let fE : F5 k := ⟨0, 1, 0, 0, 0⟩
  let fF : F5 k := ⟨0, 0, 1, 0, 0⟩
  refine ⟨W5 c, sig5 c, D5 c, vAct (D5 c), vAdd (D5 c), vSmul (D5 c), vForm (D5 c),
    fF, fE, fF, ?_, fun u v => rfl, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg F5.p h
    change (0 : k) * 0 + 0 * 0 + 1 * 1 + c * 0 * 0 = 0 * 0 + 0 * 0 + 0 * 0 + c * 0 * 0 at this
    simp at this
  · show (fmul c (fsw ⟨1, 0, 0, 0, 0⟩) ⟨1, 0, 0, 0, 0⟩).a +
      c * (fmul c (fsw ⟨1, 0, 0, 0, 0⟩) ⟨1, 0, 0, 0, 0⟩).p = 1
    simp only [fmul, fsw]; ring
  · show (fmul c (fsw (fmul c fF ⟨1, 0, 0, 0, 0⟩)) (fmul c fF ⟨1, 0, 0, 0, 0⟩)).a +
      c * (fmul c (fsw (fmul c fF ⟨1, 0, 0, 0, 0⟩)) (fmul c fF ⟨1, 0, 0, 0, 0⟩)).p = c
    simp only [fmul, fsw, fF]; ring
  · intro hc x hx
    induction x using Quot.ind with | _ u => ?_
    have h1 := hx (Quot.mk _ ⟨1, 0, 0, 0, 0⟩)
    have h2 := hx (Quot.mk _ fF)
    change (fmul c (fsw u) ⟨1, 0, 0, 0, 0⟩).a + c * (fmul c (fsw u) ⟨1, 0, 0, 0, 0⟩).p = 0 at h1
    change (fmul c (fsw u) fF).a + c * (fmul c (fsw u) fF).p = 0 at h2
    simp only [fmul, fsw, fF] at h1 h2
    subst hc
    apply Quot.sound
    show (fadd u (fneg ⟨0, 0, 0, 0, 0⟩)).d = 0 ∧
      (fadd u (fneg ⟨0, 0, 0, 0, 0⟩)).a + 1 * (fadd u (fneg ⟨0, 0, 0, 0, 0⟩)).p = 0
    simp only [fadd, fneg]
    constructor
    · linear_combination h2
    · linear_combination h1
  · intro hc
    subst hc
    constructor
    · intro h
      have key : ∀ x y : F5 k, vermaRel (D5 0) x y → x.d = y.d := by
        intro x y hxy
        have := hxy.1
        change x.d + -y.d = 0 at this
        linear_combination this
      have := congrArg (Quot.lift (fun x : F5 k => x.d) key) h
      change (fmul 0 fF ⟨1, 0, 0, 0, 0⟩).d = (0 : k) at this
      simp only [fmul, fF] at this
      norm_num at this
    · intro y
      induction y using Quot.ind with | _ v => ?_
      show (fmul 0 (fsw (fmul 0 fF ⟨1, 0, 0, 0, 0⟩)) v).a +
        0 * (fmul 0 (fsw (fmul 0 fF ⟨1, 0, 0, 0, 0⟩)) v).p = 0
      simp only [fmul, fsw, fF]; ring

end OMA.P14612

theorem OMA.solution : type_of% @OMA.S_mo_14612.main :=
  ⟨OMA.P14612.part1, OMA.P14612.part2a, OMA.P14612.part2b, OMA.P14612.part3,
    OMA.P14612.part4a, OMA.P14612.part4b⟩
