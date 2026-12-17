import OMAStatements.S_mo_206583
import Mathlib
open OMA.S_mo_206583 Set MeasureTheory ProbabilityTheory
theorem OMA.solution : type_of% @OMA.S_mo_206583.main := by
  intro Ω _ P _ d B m n x a hm hmn _
  have M (t : ℝ) (ht : 0 ≤ t) : P.map (B.W t) = gaussianReal (d*t) t.toNNReal := by
    simpa [B.start] using B.law 0 t le_rfl ht
  have hn := hm.trans hmn.le
  have he ω : B.W n ω ≤ pathMax B.W n ω := le_csSup (isCompact_Icc.image_of_continuousOn ((B.cont ω).mono Icc_subset_Ici_self)).bddAbove ⟨n, ⟨hn, le_rfl⟩, rfl⟩
  refine ⟨?_, measure_mono fun ω (h : x < _) => ?_, ?_⟩
  · rw [← M n hn, Measure.map_apply (B.meas n) measurableSet_Ioi]
    exact measure_mono fun ω (h : x < _) => h.trans_le (le_add_of_nonneg_right (abs_nonneg _))
  · exact h.trans_le (add_le_add_left (he ω) _)
  · rw [← M m hm, Measure.map_apply (B.meas m) (measurableSet_lt measurable_const continuous_abs.measurable)]
    refine (measure_mono fun ω (h : x < _) => ?_).trans (measure_union_le _ _)
    exact (le_or_gt |B.W m ω| a).imp (fun hy => by simp only [mem_setOf]; linarith) id
