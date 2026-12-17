import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Rat.Defs

/-!
# Formalization of `mo-507425`: Integrality of Power Series Coefficients of Modular Parametrizations

For an integral Weierstrass model `E : y² + a₁ x y + a₃ y = x³ + a₂ x² + a₄ x + a₆` over `ℤ`,
we represent a formal Laurent parametrization `(x(q), y(q)) = (q⁻² X(q), q⁻³ Y(q))` around the
cusp `∞` (`q = 0`) by power series `X, Y : PowerSeries R` satisfying the cleared Weierstrass
equation `WeierstrassRel`, and represent the pullback of the Néron invariant differential
`φ* ω_E = q F(q) dq/q` (so `F₀` is the Manin constant `c`) by `PullbackDiffRel`.

We prove:
1. Universal formal Weierstrass integrality over `ℤ`: for every integral Weierstrass model
   `(a₁, a₂, a₃, a₄, a₆) ∈ ℤ⁵`, there exist unique integral series `U, Ω ∈ ℤ⟦z⟧` with
   `U₀ = Ω₀ = 1` giving the universal formal Laurent expansion `(z⁻² U⁻¹, -z⁻³ U⁻¹)` and
   integral invariant differential `ω_E = Ω(z) dz` over `ℤ`.
2. Sufficiency criterion (`|c| = 1`): composing the universal expansion with any integral local
   parameter `z(q) = q Z(q)` (`Z ∈ ℤ⟦q⟧`, `Z₀ = ±1`) yields integral `X, Y, F ∈ ℤ⟦q⟧`
   satisfying both `WeierstrassRel` and `PullbackDiffRel` with Manin constant `F₀ = Z₀ = ±1`.
3. Necessity, Manin-constant obstruction, and converse equivalence: over `ℚ`, any parametrization
   with `X₀, Y₀ ≠ 0` has Manin constant `c = F₀ ≠ 0` satisfying `c² X₀ = 1` and `c³ Y₀ = -1`,
   so integrality of `(X, Y)` with `c ∈ ℤ` forces `c = ±1` (obstructing integrality whenever
   `|c| ≥ 2`); conversely, any integral `(X, Y) ∈ ℤ⟦q⟧²` with `X₀ = 1, Y₀ = -1` yields an
   integral local parameter `Z ∈ ℤ⟦q⟧` (`Z₀ = 1`) and integral pullback `F ∈ ℤ⟦q⟧` (`F₀ = 1`).
4. Sharp arithmetic counterexample: integrality of `f(q) = q F(q) ∈ q ℤ⟦q⟧` with `c = 1` alone
   does NOT force integrality of `(x(q), y(q))`; for `E : y² = x³ - x` and `f(q) = q + q²`,
   any rational solution with `X₀ = 1, Y₀ = -1` satisfies `X₁ = -1` and `Y₁ = 3/2 ∉ ℤ`.
-/

namespace OMA.S_mo_507425

/-- The cleared Weierstrass relation for `x(q) = q⁻² X(q)` and `y(q) = q⁻³ Y(q)` on
`y² + a₁ x y + a₃ y = x³ + a₂ x² + a₄ x + a₆`. -/
def WeierstrassRel {R : Type*} [CommRing R] (a₁ a₂ a₃ a₄ a₆ : R)
    (X Y : PowerSeries R) : Prop :=
  Y ^ 2 + PowerSeries.C a₁ * PowerSeries.X * X * Y +
    PowerSeries.C a₃ * PowerSeries.X ^ 3 * Y =
  X ^ 3 + PowerSeries.C a₂ * PowerSeries.X ^ 2 * X ^ 2 +
    PowerSeries.C a₄ * PowerSeries.X ^ 4 * X +
    PowerSeries.C a₆ * PowerSeries.X ^ 6

/-- The cleared pullback differential relation `φ* (dx / (2y + a₁ x + a₃)) = q F(q) dq/q`
for `x(q) = q⁻² X(q)` and `y(q) = q⁻³ Y(q)`. -/
def PullbackDiffRel {R : Type*} [CommRing R] (a₁ a₃ : R)
    (X Y F : PowerSeries R) : Prop :=
  PowerSeries.X * PowerSeries.derivative R X - 2 * X =
    F * (2 * Y + PowerSeries.C a₁ * PowerSeries.X * X + PowerSeries.C a₃ * PowerSeries.X ^ 3)

theorem main :
    -- Part 1: Universal integral formal Weierstrass expansion & integral invariant differential over `ℤ`
    (∀ a₁ a₂ a₃ a₄ a₆ : ℤ,
      ∃ U : PowerSeries ℤ,
        PowerSeries.constantCoeff U = 1 ∧
        U = 1 + PowerSeries.C a₁ * PowerSeries.X * U +
          PowerSeries.C a₂ * PowerSeries.X ^ 2 * U +
          PowerSeries.C a₃ * PowerSeries.X ^ 3 * U ^ 2 +
          PowerSeries.C a₄ * PowerSeries.X ^ 4 * U ^ 2 +
          PowerSeries.C a₆ * PowerSeries.X ^ 6 * U ^ 3 ∧
        (∀ U' : PowerSeries ℤ,
          PowerSeries.constantCoeff U' = 1 →
          U' = 1 + PowerSeries.C a₁ * PowerSeries.X * U' +
            PowerSeries.C a₂ * PowerSeries.X ^ 2 * U' +
            PowerSeries.C a₃ * PowerSeries.X ^ 3 * U' ^ 2 +
            PowerSeries.C a₄ * PowerSeries.X ^ 4 * U' ^ 2 +
            PowerSeries.C a₆ * PowerSeries.X ^ 6 * U' ^ 3 →
          U' = U) ∧
        ∃ X Y Ω : PowerSeries ℤ,
          X * U = 1 ∧ Y = -X ∧ PowerSeries.constantCoeff Ω = 1 ∧
          WeierstrassRel a₁ a₂ a₃ a₄ a₆ X Y ∧
          PullbackDiffRel a₁ a₃ X Y Ω) ∧
    -- Part 2: Sufficiency (`z(q) = q Z(q)` integral with `Z₀ = ±1` implies integral `X, Y, F`)
    (∀ (a₁ a₂ a₃ a₄ a₆ : ℤ) (Z : PowerSeries ℤ),
      (PowerSeries.constantCoeff Z = 1 ∨ PowerSeries.constantCoeff Z = -1) →
      ∃ X Y F : PowerSeries ℤ,
        PowerSeries.constantCoeff X = 1 ∧
        PowerSeries.constantCoeff Y = -(PowerSeries.constantCoeff Z) ∧
        PowerSeries.constantCoeff F = PowerSeries.constantCoeff Z ∧
        WeierstrassRel a₁ a₂ a₃ a₄ a₆ X Y ∧
        PullbackDiffRel a₁ a₃ X Y F ∧
        Z * Y = -X) ∧
    -- Part 3: Rational Manin constant formula, `|c| ≥ 2` integrality obstruction & integral converse
    ((∀ (a₁ a₂ a₃ a₄ a₆ : ℤ) (X Y F : PowerSeries ℚ),
        WeierstrassRel (a₁ : ℚ) (a₂ : ℚ) (a₃ : ℚ) (a₄ : ℚ) (a₆ : ℚ) X Y →
        PullbackDiffRel (a₁ : ℚ) (a₃ : ℚ) X Y F →
        PowerSeries.constantCoeff X ≠ 0 →
        PowerSeries.constantCoeff Y ≠ 0 →
        let c : ℚ := PowerSeries.constantCoeff F
        c ≠ 0 ∧ c ^ 2 * PowerSeries.constantCoeff X = 1 ∧
        c ^ 3 * PowerSeries.constantCoeff Y = -1 ∧
        ((∃ Xz : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℚ) Xz = X) →
         (∃ m : ℤ, (m : ℚ) = c) → c = 1 ∨ c = -1)) ∧
     (∀ (a₁ a₂ a₃ a₄ a₆ : ℤ) (X Y : PowerSeries ℤ),
        WeierstrassRel a₁ a₂ a₃ a₄ a₆ X Y →
        PowerSeries.constantCoeff X = 1 →
        PowerSeries.constantCoeff Y = -1 →
        ∃ Z F : PowerSeries ℤ,
          PowerSeries.constantCoeff Z = 1 ∧
          PowerSeries.constantCoeff F = 1 ∧
          Z * Y = -X ∧
          PullbackDiffRel a₁ a₃ X Y F)) ∧
    -- Part 4: Sharp counterexample (`E : y² = x³ - x`, `f(q) = q + q²`, `c = 1`, yet `Y₁ = 3/2 ∉ ℤ`)
    (∀ X Y : PowerSeries ℚ,
      WeierstrassRel (0 : ℚ) 0 0 (-1) 0 X Y →
      PullbackDiffRel (0 : ℚ) 0 X Y (1 + PowerSeries.X) →
      PowerSeries.constantCoeff X = 1 →
      PowerSeries.constantCoeff Y = -1 →
      PowerSeries.coeff 1 X = -1 ∧
      PowerSeries.coeff 1 Y = 3 / 2 ∧
      ¬ ∃ Yz : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℚ) Yz = Y) := by
  sorry

end OMA.S_mo_507425
