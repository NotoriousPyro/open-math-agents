import OMAStatements.S_mo_240347
import Mathlib

-- Problem: Limit of first passage time
-- Upstream: formal-conjectures statements/mo-240347.lean:0 (declaration OMA.S_mo_240347.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Refutation: zero drift and volatility, Dirac law on the constant path, payoff 1_(0,∞), r = 1.
-- Then value = payoff, which is discontinuous at 0 (the statement lacks nondegeneracy of σ).

open MeasureTheory Set
open scoped NNReal
open OMA.S_mo_240347

noncomputable def OMA.fabF : ℝ → ℝ := fun x => if 0 < x then 1 else 0

lemma OMA.fab_reg0 : Regular (fun _ : ℝ => (0:ℝ)) := by
  refine ⟨⟨0, 0, fun x => ⟨le_refl _, le_refl _⟩⟩, ?_, ∅, 0, fun a b _ => ?_⟩
  · exact (monotone_const.monotoneOn univ).locallyBoundedVariationOn
  · intro x _ y _; simp

lemma OMA.fab_regF : Regular OMA.fabF := by
  have hmono : Monotone OMA.fabF := by
    intro x y hxy
    dsimp [OMA.fabF]
    by_cases hx : 0 < x
    · have hy : 0 < y := lt_of_lt_of_le hx hxy
      simp [hx, hy]
    · by_cases hy : 0 < y <;> simp [hx, hy]
  refine ⟨⟨0, 1, fun x => ?_⟩, (hmono.monotoneOn univ).locallyBoundedVariationOn, {0}, 0,
    fun a b hd => ?_⟩
  · dsimp [OMA.fabF]; split_ifs <;> norm_num
  · have h0 : (0:ℝ) ∉ Icc a b := fun h => Set.disjoint_left.mp hd h (by simp)
    intro x hx y hy
    have hxy : OMA.fabF x = OMA.fabF y := by
      dsimp [OMA.fabF]
      by_cases h1 : 0 < x <;> by_cases h2 : 0 < y
      · simp [h1, h2]
      · exact absurd ⟨by linarith [hy.1], by linarith [hx.2]⟩ h0
      · exact absurd ⟨by linarith [hx.1], by linarith [hy.2]⟩ h0
      · simp [h1, h2]
    rw [hxy]; simp

lemma OMA.fab_law (x : ℝ) :
    DiffusionLaw (fun _ => 0) (fun _ => 0) x (Measure.dirac (ContinuousMap.const ℝ≥0 x)) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [ae_dirac_eq]; simp
  · intro f _ _ s t _ A _
    apply integral_eq_zero_of_ae
    apply ae_restrict_of_ae
    rw [ae_dirac_eq]
    simp [generator]

lemma OMA.fab_value (f : ℝ → ℝ) :
    value (fun x => Measure.dirac (ContinuousMap.const ℝ≥0 x)) 1 f = f := by
  funext x
  unfold value
  rw [integral_dirac]
  simp only [ContinuousMap.const_apply, neg_mul, one_mul]
  rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_240347.main) := by
  intro h
  have hc := h (fun _ => 0) (fun _ => 0) OMA.fabF
    (fun x => Measure.dirac (ContinuousMap.const ℝ≥0 x)) 1
    OMA.fab_reg0 OMA.fab_reg0 OMA.fab_regF OMA.fab_law one_pos
  rw [OMA.fab_value] at hc
  have hcl : IsClosed (OMA.fabF ⁻¹' {1}) := isClosed_singleton.preimage hc
  have hpre : OMA.fabF ⁻¹' {1} = Ioi 0 := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_Ioi, OMA.fabF]
    by_cases hx : 0 < x <;> simp [hx]
  rw [hpre] at hcl
  have h0 : (0:ℝ) ∈ closure (Ioi (0:ℝ)) := by rw [closure_Ioi]; simp
  rw [hcl.closure_eq] at h0
  exact lt_irrefl (0:ℝ) (mem_Ioi.mp h0)
