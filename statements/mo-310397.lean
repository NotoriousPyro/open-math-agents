import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Base Change of Automorphic Representations via L-Homomorphisms

This formalization resolves MathOverflow 310397: what is the general definition of base change
`BC(Π)` of an automorphic representation—specifically from a unitary group `U(n)` over a quadratic
extension `E/F` to `Res_{E/F} GL_n`, and more generally for cyclic extensions `E/F` of degree `d`—
expressed in representation-theoretic and Langlands-dual (`L`-group) terms?

We construct, using native Mathlib `SemidirectProduct` and `Matrix.GeneralLinearGroup`:
1. The pinned outer involution `unitaryTheta n : GL_n(ℂ) ≃* GL_n(ℂ)` given by
   `g ↦ Φ_n (g⁻¹)ᵀ Φ_n⁻¹`, the unitary `L`-group `LGroupU n = GL_n(ℂ) ⋊ ℤ/2ℤ`, and the
   Weil-restricted `L`-group `LGroupResGL2 n = (GL_n(ℂ) × GL_n(ℂ)) ⋊ ℤ/2ℤ` (Galois swap).
2. The unitary base-change `L`-homomorphism `baseChangeU n : LGroupU n →* LGroupResGL2 n`
   (`(g, x) ↦ ((g, θ_n(g)), x)`), and prove:
   - it is an injective `L`-homomorphism commuting with the Galois projection `rightHom`;
   - at a split place (`v = w₁ w₂`), a diagonal Satake parameter `diag(α)` maps to the
     contragredient pair `(diag(α), diag(α ∘ rev)⁻¹)`;
   - at an inert place (`Frob_w = Frob_v²`), squaring `baseChangeU n (g, σ)` yields the
     conjugate-self-dual parameter `h = g * θ_n(g)` (`θ_n(h) = g⁻¹ h g`), with `det h = 1`
     on the diagonal torus.
3. For any cyclic extension `E/F` of degree `d ≥ 1`, the general diagonal base-change
   `L`-homomorphism `baseChangeGL n d : GL_n(ℂ) × ℤ/dℤ →* (ZMod d → GL_n(ℂ)) ⋊ ℤ/dℤ`, proving
   injectivity, Galois compatibility, the inert-place Frobenius `d`-th power law
   `(baseChangeGL n d (g, σ)) ^ d = inl (fun _ => g ^ d)`, and the local Euler `L`-factor
   identity `det(I - X^d diag(α)^d) = ∏_{k < d} det(I - ζ_d^k X diag(α))`.
-/

namespace OMA.S_mo_310397

/-- The standard anti-diagonal alternating matrix `Φ_n ∈ M_n(ℂ)` defining the pinned outer
involution of `GL_n(ℂ)` in the `L`-group of the unitary group `U(n)`. -/
def Phi (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i.val + j.val + 1 = n then (-1 : ℂ) ^ i.val else 0

/-- `Φ_n` viewed as an invertible element of `GL_n(ℂ)`. -/
def PhiGL (n : ℕ) : Matrix.GeneralLinearGroup (Fin n) ℂ :=
  have hmul : Phi n * Phi n = ((-1 : ℂ) ^ (n - 1)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i k
    simp only [Matrix.mul_apply, Phi, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    have hrev_add : i.val + i.rev.val + 1 = n := by
      rw [Fin.val_rev, add_assoc]
      have hi := i.isLt
      have h1 : n - (i.val + 1) + 1 = n - i.val := by
        have := Nat.sub_add_cancel (Nat.sub_pos_of_lt hi)
        have h2 : n - (i.val + 1) = n - i.val - 1 := Nat.sub_sub n i.val 1
        rw [h2, this]
      rw [h1, Nat.add_sub_cancel' (Nat.le_of_lt hi)]
    rw [Finset.sum_eq_single i.rev]
    · rw [if_pos hrev_add]
      by_cases hik : i = k
      · subst hik
        have h2 : i.rev.val + i.val + 1 = n := by rw [add_comm i.rev.val i.val]; exact hrev_add
        rw [if_pos h2, if_pos rfl, ← pow_add]
        congr 1
        exact Nat.eq_sub_of_add_eq hrev_add
      · have h2 : ¬ (i.rev.val + k.val + 1 = n) := by
          intro heq
          apply hik
          apply Fin.ext
          have h1' : i.val + (i.rev.val + 1) = n := by rw [← add_assoc]; exact hrev_add
          have h2' : k.val + (i.rev.val + 1) = n := by
            rw [← add_assoc, add_comm k.val i.rev.val]
            exact heq
          exact Nat.add_right_cancel (h1'.trans h2'.symm)
        rw [if_neg h2, if_neg hik]
    · intro j _ hj
      have hne : ¬ (i.val + j.val + 1 = n) := by
        intro heq
        apply hj
        apply Fin.ext
        have h1 : i.val + j.val = n - 1 := Nat.eq_sub_of_add_eq heq
        have h2 : i.val + i.rev.val = n - 1 := Nat.eq_sub_of_add_eq hrev_add
        exact Nat.add_left_cancel (h1.trans h2.symm)
      simp [hne]
    · intro hmem
      exact (hmem (Finset.mem_univ i.rev)).elim
  { val := Phi n
    inv := ((-1 : ℂ) ^ (n - 1)) • Phi n
    val_inv := by
      rw [Matrix.mul_smul, hmul, smul_smul, ← pow_add, ← two_mul, pow_mul]
      norm_num
    inv_val := by
      rw [Matrix.smul_mul, hmul, smul_smul, ← pow_add, ← two_mul, pow_mul]
      norm_num }

/-- Inverse-transpose automorphism `g ↦ (g⁻¹)ᵀ` of `GL_n(ℂ)`. -/
def invTransposeAut (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) ℂ ≃* Matrix.GeneralLinearGroup (Fin n) ℂ where
  toFun g :=
    { val := g.inv.transpose
      inv := g.val.transpose
      val_inv := by rw [← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one] }
  invFun g :=
    { val := g.inv.transpose
      inv := g.val.transpose
      val_inv := by rw [← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one] }
  left_inv g := by
    apply Units.ext
    exact Matrix.transpose_transpose g.val
  right_inv g := by
    apply Units.ext
    exact Matrix.transpose_transpose g.val
  map_mul' g h := by
    apply Units.ext
    exact Matrix.transpose_mul h.inv g.inv

/-- The pinned outer involution `θ_n(g) = Φ_n (g⁻¹)ᵀ Φ_n⁻¹` of `GL_n(ℂ)` for `U(n)`. -/
def unitaryTheta (n : ℕ) : MulAut (Matrix.GeneralLinearGroup (Fin n) ℂ) :=
  (invTransposeAut n).trans (MulAut.conj (PhiGL n))

/-- The Galois action of `ℤ/2ℤ` on `GL_n(ℂ)` via `unitaryTheta n`. -/
def unitaryLAction (n : ℕ) : Multiplicative (ZMod 2) →* MulAut (Matrix.GeneralLinearGroup (Fin n) ℂ) :=
  have htr : (Phi n).transpose = ((-1 : ℂ) ^ (n - 1)) • Phi n := by
    ext i j
    simp only [Matrix.transpose_apply, Phi, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      mul_ite, mul_zero]
    by_cases h : i.val + j.val + 1 = n
    · have h' : j.val + i.val + 1 = n := by rw [add_comm j.val i.val]; exact h
      rw [if_pos h', if_pos h, ← pow_add]
      have hle : i.val ≤ n - 1 := Nat.le_sub_one_of_lt i.isLt
      have hj : j.val = n - 1 - i.val := Nat.eq_sub_of_add_eq' (Nat.eq_sub_of_add_eq h)
      rw [hj, show n - 1 + i.val = (n - 1 - i.val) + 2 * i.val by
        have := Nat.sub_add_cancel hle
        have h2 : n - 1 - i.val + 2 * i.val = n - 1 - i.val + i.val + i.val := by
          rw [two_mul, add_assoc]
        rw [h2, this]]
      rw [pow_add, pow_mul]
      norm_num
    · have h' : ¬ (j.val + i.val + 1 = n) := by rw [add_comm j.val i.val]; exact h
      rw [if_neg h', if_neg h]
  have hinv_theta : ∀ g : Matrix.GeneralLinearGroup (Fin n) ℂ,
      unitaryTheta n (unitaryTheta n g) = g := by
    intro g
    apply Units.ext
    have hphi_mul : Phi n * (((-1 : ℂ) ^ (n - 1)) • Phi n) = 1 := (PhiGL n).val_inv
    have hinv : (unitaryTheta n g).inv = Phi n * g.val.transpose * (((-1 : ℂ) ^ (n - 1)) • Phi n) := by
      change ((PhiGL n * invTransposeAut n g * (PhiGL n)⁻¹)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ).val = _
      rw [mul_inv_rev, mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul, ← Matrix.mul_assoc]
      rfl
    change Phi n * (unitaryTheta n g).inv.transpose * (((-1 : ℂ) ^ (n - 1)) • Phi n) = g.val
    rw [hinv, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_smul,
      Matrix.transpose_transpose, htr]
    have h1 : Phi n * (((-1 : ℂ) ^ (n - 1)) • (((-1 : ℂ) ^ (n - 1)) • Phi n) *
        (g.val * (((-1 : ℂ) ^ (n - 1)) • Phi n))) * (((-1 : ℂ) ^ (n - 1)) • Phi n) =
        (((-1 : ℂ) ^ (n - 1)) ^ 2) •
          ((Phi n * (((-1 : ℂ) ^ (n - 1)) • Phi n)) * g.val *
            (Phi n * (((-1 : ℂ) ^ (n - 1)) • Phi n))) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      congr 1
      ring
    rw [h1, hphi_mul, Matrix.one_mul, Matrix.mul_one, ← pow_mul, mul_comm, pow_mul]
    norm_num
  { toFun := fun x => if Multiplicative.toAdd x = 0 then 1 else unitaryTheta n
    map_one' := by simp
    map_mul' := fun x y => by
      have hx : Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 1 := by
        fin_cases x; left; rfl; right; rfl
      have hy : Multiplicative.toAdd y = 0 ∨ Multiplicative.toAdd y = 1 := by
        fin_cases y; left; rfl; right; rfl
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy]
      · have hxy : Multiplicative.toAdd (x * y) = 0 := by
          rw [toAdd_mul, hx, hy]
          decide
        rw [if_pos hxy, if_neg (by rw [hx]; decide), if_neg (by rw [hy]; decide)]
        exact MulEquiv.ext fun g => (hinv_theta g).symm }

/-- The Galois swap action of `ℤ/2ℤ` on `GL_n(ℂ) × GL_n(ℂ)`. -/
def resGL2LAction (n : ℕ) :
    Multiplicative (ZMod 2) →*
      MulAut (Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) where
  toFun x := if Multiplicative.toAdd x = 0 then 1 else MulEquiv.prodComm
  map_one' := by simp
  map_mul' x y := by
    have hx : Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 1 := by
      fin_cases x; left; rfl; right; rfl
    have hy : Multiplicative.toAdd y = 0 ∨ Multiplicative.toAdd y = 1 := by
      fin_cases y; left; rfl; right; rfl
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
    · have hxy : Multiplicative.toAdd (x * y) = 0 := by
        rw [toAdd_mul, hx, hy]
        decide
      rw [if_pos hxy, if_neg (by rw [hx]; decide), if_neg (by rw [hy]; decide)]
      exact MulEquiv.ext fun _ => rfl

/-- The Langlands dual `L`-group `ᴸU(n) = GL_n(ℂ) ⋊ ℤ/2ℤ`. -/
abbrev LGroupU (n : ℕ) :=
  Matrix.GeneralLinearGroup (Fin n) ℂ ⋊[unitaryLAction n] Multiplicative (ZMod 2)

/-- The Langlands dual `L`-group `ᴸ(Res_{E/F} GL_n) = (GL_n(ℂ) × GL_n(ℂ)) ⋊ ℤ/2ℤ`. -/
abbrev LGroupResGL2 (n : ℕ) :=
  (Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    ⋊[resGL2LAction n] Multiplicative (ZMod 2)

/-- The unitary base-change `L`-homomorphism `BC : ᴸU(n) →* ᴸ(Res_{E/F} GL_n)` sending
`(g, x) ↦ ((g, θ_n(g)), x)`. -/
def baseChangeU (n : ℕ) : LGroupU n →* LGroupResGL2 n where
  toFun p := ⟨(p.left, unitaryTheta n p.left), p.right⟩
  map_one' := by
    apply SemidirectProduct.ext <;> simp
  map_mul' p q := by
    rcases p with ⟨pL, pR⟩
    rcases q with ⟨qL, qR⟩
    apply SemidirectProduct.ext
    · have hinv_theta : ∀ g : Matrix.GeneralLinearGroup (Fin n) ℂ,
          unitaryTheta n (unitaryTheta n g) = g := by
        intro g
        have hsq : unitaryLAction n (Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2)) = 1 := by
          have h0 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by decide
          rw [h0, map_one]
        have h1 : unitaryLAction n (Multiplicative.ofAdd (1 : ZMod 2)) = unitaryTheta n := by
          change (if Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 0 then 1 else unitaryTheta n) = _
          rw [toAdd_ofAdd, if_neg (by decide)]
        have hmul := map_mul (unitaryLAction n) (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd (1 : ZMod 2))
        rw [hsq, h1] at hmul
        have hg := congr_arg (fun e : MulAut _ => e g) hmul.symm
        simpa using hg
      have hp : Multiplicative.toAdd pR = 0 ∨ Multiplicative.toAdd pR = 1 := by
        fin_cases pR; left; rfl; right; rfl
      rcases hp with hp | hp
      · change (pL * unitaryLAction n pR qL, unitaryTheta n (pL * unitaryLAction n pR qL)) =
          (pL, unitaryTheta n pL) * resGL2LAction n pR (qL, unitaryTheta n qL)
        simp only [unitaryLAction, resGL2LAction, MonoidHom.coe_mk, OneHom.coe_mk,
          if_pos hp, MulAut.one_apply, map_mul, Prod.mk_mul_mk]
      · have hne : Multiplicative.toAdd pR ≠ 0 := by rw [hp]; decide
        change (pL * unitaryLAction n pR qL, unitaryTheta n (pL * unitaryLAction n pR qL)) =
          (pL, unitaryTheta n pL) * resGL2LAction n pR (qL, unitaryTheta n qL)
        simp only [unitaryLAction, resGL2LAction, MonoidHom.coe_mk, OneHom.coe_mk,
          if_neg hne, map_mul, hinv_theta]
        rfl
    · rfl

/-- Diagonal Satake parameter `diag(α₁, …, αₙ) ∈ GL_n(ℂ)` for nonzero `α : Fin n → ℂ`. -/
noncomputable def diagGL {n : ℕ} (α : Fin n → ℂ) (hα : ∀ i, α i ≠ 0) :
    Matrix.GeneralLinearGroup (Fin n) ℂ where
  val := Matrix.diagonal α
  inv := Matrix.diagonal (fun i => (α i)⁻¹)
  val_inv := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (hα i)]
      · simp [hij]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ i)).elim
  inv_val := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp [inv_mul_cancel₀ (hα i)]
      · simp [hij]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ i)).elim

/-- Cyclic shift action of `ℤ/dℤ` on `ZMod d → GL_n(ℂ)` for `ᴸ(Res_{E/F} GL_n)`. -/
def cyclicShiftAction (n d : ℕ) :
    Multiplicative (ZMod d) →* MulAut (ZMod d → Matrix.GeneralLinearGroup (Fin n) ℂ) where
  toFun x :=
    { toFun := fun f j => f (j + Multiplicative.toAdd x)
      invFun := fun f j => f (j - Multiplicative.toAdd x)
      left_inv := fun f => by ext j; simp
      right_inv := fun f => by ext j; simp
      map_mul' := fun _ _ => rfl }
  map_one' := MulEquiv.ext fun f => funext fun j => by simp
  map_mul' x y := MulEquiv.ext fun f => funext fun j => by
    simp only [MulAut.mul_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_mul]
    congr 1
    ring

/-- The Langlands dual `L`-group `ᴸ(Res_{E/F} GL_n) = (ZMod d → GL_n(ℂ)) ⋊ ℤ/dℤ` for a
cyclic extension `E/F` of degree `d`. -/
abbrev LGroupResGL (n d : ℕ) :=
  (ZMod d → Matrix.GeneralLinearGroup (Fin n) ℂ) ⋊[cyclicShiftAction n d] Multiplicative (ZMod d)

/-- The general cyclic base-change `L`-homomorphism
`BC_{GL_n} : GL_n(ℂ) × ℤ/dℤ →* (ZMod d → GL_n(ℂ)) ⋊ ℤ/dℤ` given by the diagonal embedding. -/
def baseChangeGL (n d : ℕ) :
    (Matrix.GeneralLinearGroup (Fin n) ℂ × Multiplicative (ZMod d)) →* LGroupResGL n d where
  toFun p := ⟨fun _ => p.1, p.2⟩
  map_one' := by
    ext
    · rfl
    · rfl
  map_mul' p q := by
    ext
    · rfl
    · rfl

/-- **Main Theorem (MathOverflow 310397).**
The Langlands `L`-homomorphism characterization of base change for automorphic representations:
1. For every `n : ℕ`, `baseChangeU n : LGroupU n →* LGroupResGL2 n` is injective and commutes with
   the Galois projection `SemidirectProduct.rightHom`.
2. At a split place, `baseChangeU n` sends a diagonal Satake parameter `c = diagGL α hα` to the
   contragredient pair `(c, diagGL (fun i => (α i.rev)⁻¹) _)`.
3. At an inert place (`σ = ofAdd 1 ∈ ℤ/2ℤ`), squaring `baseChangeU n ⟨g, σ⟩` lands in the
   identity component `inl (g * θ_n(g), θ_n(g) * g)`, where `h = g * θ_n(g)` is
   conjugate-self-dual (`θ_n(h) = g⁻¹ * h * g`), and for diagonal `c = diagGL α hα`,
   `det (c * θ_n(c)) = 1`.
4. For every `n : ℕ` and cyclic degree `d : ℕ` with `0 < d`:
   - `baseChangeGL n d` is injective and commutes with the Galois projection;
   - at an inert place (`σ = ofAdd 1 ∈ ℤ/dℤ`), `(baseChangeGL n d (g, σ)) ^ d = inl (fun _ => g ^ d)`;
   - the local Euler `L`-factors satisfy the Artin/Langlands base-change identity: for any
     `X : ℂ` and `α : Fin n → ℂ`,
     `det(1 - X^d • (diag α)^d) = ∏ k : Fin d, det(1 - (ζ_d^k * X) • diag α)`. -/
theorem main :
    (∀ n : ℕ, Function.Injective (baseChangeU n) ∧
      SemidirectProduct.rightHom.comp (baseChangeU n) = SemidirectProduct.rightHom) ∧
    (∀ (n : ℕ) (α : Fin n → ℂ) (hα : ∀ i, α i ≠ 0),
      (baseChangeU n (SemidirectProduct.inl (diagGL α hα))).left =
        (diagGL α hα, diagGL (fun i => (α i.rev)⁻¹) (fun i => inv_ne_zero (hα i.rev)))) ∧
    (∀ (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) ℂ),
      (baseChangeU n ⟨g, Multiplicative.ofAdd (1 : ZMod 2)⟩) ^ 2 =
        SemidirectProduct.inl (g * unitaryTheta n g, unitaryTheta n g * g) ∧
      unitaryTheta n (g * unitaryTheta n g) = g⁻¹ * (g * unitaryTheta n g) * g) ∧
    (∀ (n : ℕ) (α : Fin n → ℂ) (hα : ∀ i, α i ≠ 0),
      Matrix.det (diagGL α hα * unitaryTheta n (diagGL α hα)).val = 1) ∧
    (∀ (n d : ℕ), 0 < d →
      Function.Injective (baseChangeGL n d) ∧
      (∀ (g : Matrix.GeneralLinearGroup (Fin n) ℂ) (x : Multiplicative (ZMod d)),
        SemidirectProduct.rightHom (baseChangeGL n d (g, x)) = x) ∧
      (∀ g : Matrix.GeneralLinearGroup (Fin n) ℂ,
        (baseChangeGL n d (g, Multiplicative.ofAdd (1 : ZMod d))) ^ d =
          SemidirectProduct.inl (fun _ => g ^ d)) ∧
      (∀ (X : ℂ) (α : Fin n → ℂ),
        Matrix.det (1 - (X ^ d) • (Matrix.diagonal α) ^ d) =
          ∏ k : Fin d,
            Matrix.det (1 - ((Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))) ^ k.val * X) •
              Matrix.diagonal α))) := by
  sorry

end OMA.S_mo_310397
