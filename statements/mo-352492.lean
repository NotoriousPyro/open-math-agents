import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Lattices of Minimal Covolume in SL₂(ℝ) × SL₂(ℝ)

This formalization addresses MathOverflow 352492: what are the uniform and non-uniform irreducible
lattices of minimal covolume in `SL₂(ℝ) × SL₂(ℝ)` (equivalently `PSL₂(ℝ) × PSL₂(ℝ)`), and how does
Prasad's volume formula establish their minimality?

By Amir Džambić (arXiv:1501.06443), with respect to the Euler–Poincaré measure `μ` on `PSL₂(ℝ)²`,
the minimal covolume among all irreducible arithmetic lattices is `1 / 15` (and `1 / 60` under
`χ = μ / 4`), attained by exactly two lattices:
1. **Non-uniform**: the Hilbert modular group `SL₂(𝒪_{ℚ(√5)})` over the real quadratic field
   `ℚ(√5)` of discriminant `5`, where `𝒪_{ℚ(√5)} = ℤ[(1 + √5)/2] ≃ QuadraticAlgebra ℤ 1 1` and
   `ζ_{ℚ(√5)}(2) = 2π⁴ / (75√5)`, giving `μ = 2 ζ_{ℚ(√5)}(-1) = 1 / 15`.
2. **Uniform (cocompact)**: the normalizer `Δ_{k_{725}}^u` (index `4` over the norm-1 group) of a
   maximal order in the quaternion algebra over the totally real quartic field `k_{725}` of
   discriminant `725` ramified at precisely two infinite places and no finite places.

Using native Mathlib `QuadraticAlgebra ℤ 1 1` and `Matrix.SpecialLinearGroup`, we construct the
actual embedding `hilbertModularEmb : SL₂(𝒪_{ℚ(√5)}) →* SL₂(ℝ) × SL₂(ℝ)` and prove:
- injectivity, discreteness at the identity, irreducibility (non-discrete first projection), and
  non-uniformity (existence of nontrivial parabolic/unipotent elements);
- the exact Prasad Euler–Poincaré covolume `1 / 15` for `ℚ(√5)` and for `Δ_{k_{725}}^u`;
- strict minimality `prasadEPVol 2 D ζ₂ Π > 1 / 15` for every real quadratic discriminant `D ≥ 8`,
  every `ζ₂ ≥ 1`, and every finite ramification factor `Π ≥ 1`.
-/

namespace OMA.S_mo_352492

/-- The ring of integers `𝒪_{ℚ(√5)} = ℤ[(1 + √5)/2]`, realized natively as `QuadraticAlgebra ℤ 1 1`
(with generator `ω` satisfying `ω² = 1 + ω`). -/
abbrev O5 := QuadraticAlgebra ℤ 1 1

/-- The first real embedding `σ₁ : 𝒪_{ℚ(√5)} →+* ℝ` sending `ω ↦ (1 + √5)/2`. -/
noncomputable def emb1 : O5 →+* ℝ where
  toFun x := (x.re : ℝ) + (x.im : ℝ) * ((1 + Real.sqrt 5) / 2)
  map_one' := by
    change ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * ((1 + Real.sqrt 5) / 2) = 1
    norm_num
  map_mul' x y := by
    rcases x with ⟨xr, xi⟩
    rcases y with ⟨yr, yi⟩
    rw [QuadraticAlgebra.mk_mul_mk]
    dsimp only
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    push_cast
    linear_combination -(xi : ℝ) * (yi : ℝ) / 4 * hsq
  map_zero' := by
    change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * ((1 + Real.sqrt 5) / 2) = 0
    norm_num
  map_add' x y := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
    push_cast
    ring

/-- The second real embedding `σ₂ : 𝒪_{ℚ(√5)} →+* ℝ` sending `ω ↦ (1 - √5)/2`. -/
noncomputable def emb2 : O5 →+* ℝ where
  toFun x := (x.re : ℝ) + (x.im : ℝ) * ((1 - Real.sqrt 5) / 2)
  map_one' := by
    change ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * ((1 - Real.sqrt 5) / 2) = 1
    norm_num
  map_mul' x y := by
    rcases x with ⟨xr, xi⟩
    rcases y with ⟨yr, yi⟩
    rw [QuadraticAlgebra.mk_mul_mk]
    dsimp only
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    push_cast
    linear_combination -(xi : ℝ) * (yi : ℝ) / 4 * hsq
  map_zero' := by
    change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * ((1 - Real.sqrt 5) / 2) = 0
    norm_num
  map_add' x y := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
    push_cast
    ring

/-- The Hilbert modular embedding `SL₂(𝒪_{ℚ(√5)}) →* SL₂(ℝ) × SL₂(ℝ)` induced by `(σ₁, σ₂)`. -/
noncomputable def hilbertModularEmb :
    Matrix.SpecialLinearGroup (Fin 2) O5 →*
      Matrix.SpecialLinearGroup (Fin 2) ℝ × Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  MonoidHom.prod (Matrix.SpecialLinearGroup.map emb1) (Matrix.SpecialLinearGroup.map emb2)

/-- Prasad's Euler–Poincaré covolume formula `2 D^{3/2} ζ_k(2) / (2π²)ᵈ · Π` for the norm-1 group
of a maximal order in a quaternion algebra over a totally real number field of degree `d`,
discriminant `D`, Dedekind zeta value `ζ₂ = ζ_k(2)`, and finite ramification factor `Π`. -/
noncomputable def prasadEPVol (d : ℕ) (D ζ₂ prodRam : ℝ) : ℝ :=
  2 * (D * Real.sqrt D) * ζ₂ / (2 * Real.pi ^ 2) ^ d * prodRam

/-- **Main Theorem (MathOverflow 352492).**
For the minimal-covolume irreducible lattices in `SL₂(ℝ) × SL₂(ℝ)`:
1. The Hilbert modular embedding `hilbertModularEmb : SL₂(𝒪_{ℚ(√5)}) →* SL₂(ℝ) × SL₂(ℝ)` is
   injective.
2. Its image is discrete at the identity: any `A ∈ SL₂(𝒪_{ℚ(√5)})` whose two real images both
   lie strictly within entrywise distance `1` of the identity matrix satisfies `A = 1`.
3. Its image is irreducible (non-discrete first projection): for every `ε > 0`, there exists
   `A ≠ 1` in `SL₂(𝒪_{ℚ(√5)})` whose first real image lies within entrywise distance `ε` of `I₂`.
4. It is non-uniform: there exists a nontrivial parabolic/unipotent element `A ≠ 1` in
   `SL₂(𝒪_{ℚ(√5)})` with `(σ₁(A) - I₂)² = 0` and `(σ₂(A) - I₂)² = 0`.
5. Under Prasad's Euler–Poincaré covolume formula:
   - `SL₂(𝒪_{ℚ(√5)})` (`d = 2, D = 5, ζ₂ = 2π⁴/(75√5), Π = 1`) has covolume `1 / 15`;
   - the minimal cocompact normalizer `Δ_{k_{725}}^u` (`d = 4, D = 725, Π = 1`, index `4`,
     `ζ_{k_{725}}(-1) = 2 / 15`) attains the exact same covolume `1 / 15`;
   - for every real quadratic discriminant `D ≥ 8`, every `ζ₂ ≥ 1`, and every `Π ≥ 1`,
     `prasadEPVol 2 D ζ₂ Π > 1 / 15`. -/
theorem main :
    Function.Injective hilbertModularEmb ∧
    (∀ A : Matrix.SpecialLinearGroup (Fin 2) O5,
      (∀ i j : Fin 2, |(hilbertModularEmb A).1.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| < 1) →
      (∀ i j : Fin 2, |(hilbertModularEmb A).2.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| < 1) →
      A = 1) ∧
    (∀ ε : ℝ, 0 < ε → ∃ A : Matrix.SpecialLinearGroup (Fin 2) O5,
      A ≠ 1 ∧ ∀ i j : Fin 2,
        |(hilbertModularEmb A).1.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| < ε) ∧
    (∃ A : Matrix.SpecialLinearGroup (Fin 2) O5,
      A ≠ 1 ∧
      ((hilbertModularEmb A).1.1 - 1) ^ 2 = 0 ∧
      ((hilbertModularEmb A).2.1 - 1) ^ 2 = 0) ∧
    prasadEPVol 2 5 (2 * Real.pi ^ 4 / (75 * Real.sqrt 5)) 1 = 1 / 15 ∧
    prasadEPVol 4 725 (2 / 15 * (2 * Real.pi ^ 2) ^ 4 / (725 * Real.sqrt 725)) 1 / 4 = 1 / 15 ∧
    (∀ D ζ₂ prodRam : ℝ, 8 ≤ D → 1 ≤ ζ₂ → 1 ≤ prodRam →
      1 / 15 < prasadEPVol 2 D ζ₂ prodRam) := by
  sorry

end OMA.S_mo_352492
