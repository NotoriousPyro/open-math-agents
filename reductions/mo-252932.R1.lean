import OMAStatements.S_mo_252932

-- Credit: @bigdegenenergy
namespace OMA.R_mo_252932_R1

open scoped Manifold ContDiff
open Set MeasureTheory
open OMA.S_mo_252932 (E)

/-- The stereographic special case, with the pole prescribed and with the whole
Euclidean space as target. The sphere carries mathlib's standard smooth structure. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ p : Metric.sphere (0 : E (n + 1)) 1,
    ∃ e : OpenPartialHomeomorph (Metric.sphere (0 : E (n + 1)) 1) (E n),
      e.source = {p}ᶜ ∧ e.target = univ ∧
      ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ e.symm e.target

/-- The remaining embedded manifolds: those not smoothly diffeomorphic to a
standard sphere of positive dimension, including the zero-dimensional cases. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (M : Set (E m)) [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M],
    Manifold.IsImmersion 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ (Subtype.val : M → E m) →
    ¬ (0 < n ∧ Nonempty (M ≃ₘ⟮𝓘(ℝ, E n), 𝓘(ℝ, E n)⟯
      (Metric.sphere (0 : E (n + 1)) 1))) →
    ∃ e : OpenPartialHomeomorph M (E n),
      IsConnected e.target ∧
      ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ e.symm e.target ∧
      Measure.hausdorffMeasure (n : ℝ) ((Subtype.val : M → E m) '' e.sourceᶜ) = 0

/-- Transport the punctured-sphere chart along a diffeomorphism, or invoke
 the remainder if there is no positive-dimensional spherical presentation. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_252932.main := by
  intro h1 h2 n m M _ _ _ _ himm
  classical
  by_cases hs : 0 < n ∧ Nonempty (M ≃ₘ⟮𝓘(ℝ, E n), 𝓘(ℝ, E n)⟯
      (Metric.sphere (0 : E (n + 1)) 1))
  · obtain ⟨hn, ⟨f⟩⟩ := hs
    obtain ⟨p, hp⟩ := (NormedSpace.sphere_nonempty (x := (0 : E (n + 1)))).2 zero_le_one
    let v : Metric.sphere (0 : E (n + 1)) 1 := ⟨p, hp⟩
    obtain ⟨e, hsource, htarget, hforward, hback⟩ := h1 n hn v
    let d := f.toHomeomorph.toOpenPartialHomeomorph
    let g := d.trans e
    have hsrc : g.source = f ⁻¹' e.source := by
      rw [show g.source = d.source ∩ d ⁻¹' e.source from d.trans_source e]
      change (univ ∩ f ⁻¹' e.source) = f ⁻¹' e.source
      exact univ_inter _
    have htgt : g.target = e.target := by
      rw [show g.target = e.target ∩ e.symm ⁻¹' d.target from d.trans_target e]
      change (e.target ∩ e.symm ⁻¹' univ) = e.target
      simp
    have hpuncture : g.sourceᶜ = {f.symm v} := by
      rw [hsrc, hsource]
      ext x
      change (¬ ¬ f x = v) ↔ x = f.symm v
      simp only [not_not]
      constructor
      · intro hx
        rw [← hx, f.symm_apply_apply]
      · intro hx
        rw [hx, f.apply_symm_apply]
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · rw [htgt, htarget]
      exact isConnected_univ
    · change ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ (e ∘ f) g.source
      rw [hsrc]
      exact hforward.comp f.contMDiff.contMDiffOn (fun _ hx => hx)
    · change ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ (f.symm ∘ e.symm) g.target
      rw [htgt]
      exact f.symm.contMDiff.comp_contMDiffOn hback
    · rw [hpuncture, image_singleton]
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      let hnull := Measure.nullSingletonClass_hausdorff (E m) hnR
      exact measure_singleton _
  · exact h2 n m M himm hs

end OMA.R_mo_252932_R1
