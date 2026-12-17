import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Can components vanish without a trace?

Source: https://mathoverflow.net/questions/408182
-/

namespace OMA.S_mo_408182

open MvPolynomial

/-- First one-parameter homogeneous ideal `J₁(t) = (xy, xz - txw, yz, z² - tzw)` in `R[x, y, z, w]`,
deforming a pair of skew lines in `ℙ³` (`t ≠ 0`) to the planar nodal curve with an embedded point
at `[0 : 0 : 0 : 1]` (`t = 0`). -/
noncomputable def familyIdeal₁ {R : Type*} [CommRing R] (t : R) :
    Ideal (MvPolynomial (Fin 4) R) :=
  Ideal.span
    { X 0 * X 1
    , X 0 * X 2 - C t * (X 0 * X 3)
    , X 1 * X 2
    , X 2 ^ 2 - C t * (X 2 * X 3) }

/-- Second one-parameter homogeneous ideal `J₂(t) = (xy, xz, yz, z² - tzw)` in `R[x, y, z, w]`,
deforming the non-equidimensional union of two intersecting lines and an isolated point
`[0 : 0 : t : 1]` in `ℙ³` (`t ≠ 0`) to the exact same limit `I₀ = (xy, xz, yz, z²)` (`t = 0`). -/
noncomputable def familyIdeal₂ {R : Type*} [CommRing R] (t : R) :
    Ideal (MvPolynomial (Fin 4) R) :=
  Ideal.span
    { X 0 * X 1
    , X 0 * X 2
    , X 1 * X 2
    , X 2 ^ 2 - C t * (X 2 * X 3) }

/-- Degree-`d` homogeneous graded piece `(R[x, y, z, w] / I)_d` as an `R`-submodule of the quotient. -/
noncomputable abbrev homSlice {R : Type*} [CommRing R]
    (I : Ideal (MvPolynomial (Fin 4) R)) (d : ℕ) :
    Submodule R (MvPolynomial (Fin 4) R ⧸ I) :=
  Submodule.map (Ideal.Quotient.mkₐ R I).toLinearMap (homogeneousSubmodule (Fin 4) R d)

/-- Answer to MathOverflow 408182 ("Can components vanish without a trace?"):
1. **No component can vanish without a nilpotent trace in a flat degeneration**:
   For any discrete valuation ring `R` with uniformizer `π` and any flat local Noetherian
   `R`-algebra `A` with `π ∈ m_A`, if the special fiber local ring `A / (π)` is reduced and
   positive-dimensional (so the closed point lies in a higher-dimensional component of the
   special fiber), then no minimal prime `p ∈ minimalPrimes A` satisfies `√(p + (π)) = m_A`.
2. **Connected-component realization in the Hilbert scheme `H_{2t+2, 3}`**:
   Over any field `k`, `familyIdeal₁` and `familyIdeal₂` define two flat `𝔸¹_k`-families of
   closed subschemes of `ℙ³_k` whose degree-`d` graded pieces (`d ≥ 1`) are free `k[t]`-modules
   of rank `2d + 2`, meeting at the common non-reduced fiber `I₀ = (xy, xz, yz, z²)` at `t = 0`,
   while at `t = 1` the first fiber is reduced and equidimensional (all minimal primes have
   quotient Krull dimension `2`, i.e. projective dimension `1`) and the second fiber is not
   equidimensional (having minimal primes of quotient Krull dimension `2` and `1`). -/
theorem main :
    (∀ (R A : Type 0) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
        [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra R A] [Module.Flat R A]
        (π : R), Irreducible π → algebraMap R A π ∈ IsLocalRing.maximalIdeal A →
        IsReduced (A ⧸ Ideal.span {algebraMap R A π}) →
        (∃ q : Ideal A, q.IsPrime ∧ Ideal.span {algebraMap R A π} ≤ q ∧
          q < IsLocalRing.maximalIdeal A) →
        ¬ ∃ p ∈ minimalPrimes A, (p ⊔ Ideal.span {algebraMap R A π}).radical =
          IsLocalRing.maximalIdeal A) ∧
    (∀ (k : Type 0) [Field k],
        Module.Flat (Polynomial k)
          (MvPolynomial (Fin 4) (Polynomial k) ⧸ familyIdeal₁ Polynomial.X) ∧
        Module.Flat (Polynomial k)
          (MvPolynomial (Fin 4) (Polynomial k) ⧸ familyIdeal₂ Polynomial.X) ∧
        (∀ d : ℕ, 1 ≤ d →
          Nonempty (homSlice (familyIdeal₁ (Polynomial.X : Polynomial k)) d ≃ₗ[Polynomial k]
            (Fin (2 * d + 2) → Polynomial k)) ∧
          Nonempty (homSlice (familyIdeal₂ (Polynomial.X : Polynomial k)) d ≃ₗ[Polynomial k]
            (Fin (2 * d + 2) → Polynomial k))) ∧
        familyIdeal₁ (0 : k) = familyIdeal₂ (0 : k) ∧
        ¬ IsReduced (MvPolynomial (Fin 4) k ⧸ familyIdeal₁ (0 : k)) ∧
        IsReduced (MvPolynomial (Fin 4) k ⧸ familyIdeal₁ (1 : k)) ∧
        (∀ p ∈ (familyIdeal₁ (1 : k)).minimalPrimes,
          ringKrullDim (MvPolynomial (Fin 4) k ⧸ p) = 2) ∧
        (∃ p₁ ∈ (familyIdeal₂ (1 : k)).minimalPrimes,
          ∃ p₂ ∈ (familyIdeal₂ (1 : k)).minimalPrimes,
            ringKrullDim (MvPolynomial (Fin 4) k ⧸ p₁) = 2 ∧
            ringKrullDim (MvPolynomial (Fin 4) k ⧸ p₂) = 1)) := by
  sorry

end OMA.S_mo_408182
