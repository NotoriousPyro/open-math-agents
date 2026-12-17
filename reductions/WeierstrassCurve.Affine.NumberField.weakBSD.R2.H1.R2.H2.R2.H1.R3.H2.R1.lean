import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H1.R3.H2.R1 split into CM j in {0, 1728} vs generic j over degree-1 number fields
-- Credit: @meat-daemon-404
-- Splits degree-1 modularity substep into CM curves j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R3_H2_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

-- H1: CM curves j in {0, 1728}.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.finrank ℚ K = 1 → (E.j = 0 ∨ E.j = 1728) →
    ∃ (A : ℝ) (ε : ℂ) (F : ℂ → ℂ), 0 < A ∧ ‖ε‖ = 1 ∧ Differentiable ℂ F ∧
      (∀ s : ℂ, 3 ≤ s.re → F s = Gamma s * E.LSeries s) ∧
      (∀ s : ℂ, F s = ε * (A : ℂ) ^ (2 - 2 * s) * F (2 - s)) ∧
      ∃ M ≥ 0, ∃ D : ℝ, ∀ s : ℂ, s.re ∈ Icc (-1 : ℝ) 3 →
        ‖F s‖ ≤ M * Real.exp (D * |s.im|)

-- H2: Generic curves j outside {0, 1728}.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.finrank ℚ K = 1 → E.j ≠ 0 → E.j ≠ 1728 →
    ∃ (A : ℝ) (ε : ℂ) (F : ℂ → ℂ), 0 < A ∧ ‖ε‖ = 1 ∧ Differentiable ℂ F ∧
      (∀ s : ℂ, 3 ≤ s.re → F s = Gamma s * E.LSeries s) ∧
      (∀ s : ℂ, F s = ε * (A : ℂ) ^ (2 - 2 * s) * F (2 - s)) ∧
      ∃ M ≥ 0, ∃ D : ℝ, ∀ s : ℂ, s.re ∈ Icc (-1 : ℝ) 3 →
        ‖F s‖ ≤ M * Real.exp (D * |s.im|)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R3.H2 := by
  intro h1 h2 K _ _ _ E _ hd1
  by_cases hj0 : E.j = 0
  · exact h1 K E hd1 (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 K E hd1 (Or.inr hj1728)
  exact h2 K E hd1 hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R3_H2_R1
