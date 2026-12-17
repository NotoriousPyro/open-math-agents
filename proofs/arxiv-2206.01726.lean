import OMAStatements.S_arxiv_2206_01726

import Mathlib

namespace OMA.S_arxiv_2206_01726

open scoped RealInnerProductSpace

theorem nsq {k : ℕ} (a b : EuclideanSpace ℝ (Fin k)) (t : ℝ) :
    ‖a - t • b‖ ^ 2 = ‖a‖ ^ 2 - 2 * t * ⟪a, b⟫ + t ^ 2 * ‖b‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem key (k : ℕ) (F : Submodule ℝ (EuclideanSpace ℝ (Fin k)))
    (v₁ v₂ : EuclideanSpace ℝ (Fin k))
    (hd : Module.finrank ℝ ↥(F ⊔ Submodule.span ℝ {v₁, v₂}) = Module.finrank ℝ F + 2) :
    Metric.infDist v₁ (F : Set (EuclideanSpace ℝ (Fin k))) ≤
      Metric.infDist v₁ ((F ⊔ ℝ ∙ v₂ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
        Set (EuclideanSpace ℝ (Fin k))) * ‖v₂‖ /
      Metric.infDist v₂ ((F ⊔ ℝ ∙ v₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
        Set (EuclideanSpace ℝ (Fin k))) := by
  have hnot : v₂ ∉ (F ⊔ ℝ ∙ v₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) := by
    intro hv
    have hle : F ⊔ Submodule.span ℝ {v₁, v₂} ≤ F ⊔ ℝ ∙ v₁ := by
      refine sup_le le_sup_left ?_
      rw [Submodule.span_le]
      intro x hx
      rcases hx with rfl | rfl
      · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      · exact hv
    have h1 := Submodule.finrank_mono hle
    have h2 : Module.finrank ℝ ↥(F ⊔ ℝ ∙ v₁) ≤ Module.finrank ℝ F + 1 := by
      have := Submodule.finrank_add_le_finrank_add_finrank F (ℝ ∙ v₁)
      have h3 : Module.finrank ℝ ↥(ℝ ∙ v₁) ≤ 1 := by
        by_cases h0 : v₁ = 0
        · rw [h0, Submodule.span_zero_singleton, finrank_bot]; norm_num
        · exact (finrank_span_singleton h0).le
      omega
    omega
  have hF2 : v₂ ∉ F := fun h => hnot (Submodule.mem_sup_left h)
  have hclosed : IsClosed ((F ⊔ ℝ ∙ v₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) : Set (EuclideanSpace ℝ (Fin k))) :=
    Submodule.closed_of_finiteDimensional _
  have hD : 0 < Metric.infDist v₂ ((F ⊔ ℝ ∙ v₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) : Set (EuclideanSpace ℝ (Fin k))) :=
    (hclosed.notMem_iff_infDist_pos ⟨0, Submodule.zero_mem _⟩).1 hnot
  rw [le_div_iff₀ hD]
  have hp₁F : F.starProjection v₁ ∈ F := F.starProjection_apply_mem v₁
  have hp₂F : F.starProjection v₂ ∈ F := F.starProjection_apply_mem v₂
  have haF : v₁ - F.starProjection v₁ ∈ Fᗮ := F.sub_starProjection_mem_orthogonal v₁
  have hbF : v₂ - F.starProjection v₂ ∈ Fᗮ := F.sub_starProjection_mem_orthogonal v₂
  generalize F.starProjection v₁ = p₁ at hp₁F haF
  generalize F.starProjection v₂ = p₂ at hp₂F hbF
  obtain ⟨a, ha⟩ : ∃ a, a = v₁ - p₁ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = v₂ - p₂ := ⟨_, rfl⟩
  rw [← ha] at haF
  rw [← hb] at hbF
  have horth : ∀ (x : EuclideanSpace ℝ (Fin k)), x ∈ Fᗮ → ∀ g ∈ F, ‖x + g‖ ^ 2 = ‖x‖ ^ 2 + ‖g‖ ^ 2 := by
    intro x hx g hg
    have h := (Submodule.mem_orthogonal' F x).1 hx g hg
    have : ⟪x, g⟫ = 0 := by first | exact h | (rw [real_inner_comm]; exact h)
    rw [norm_add_sq_real, this]; ring
  have hb0 : b ≠ 0 := by
    intro h0
    apply hF2
    have : v₂ = p₂ := by
      rw [h0] at hb; exact (sub_eq_zero.1 hb.symm)
    rw [this]; exact hp₂F
  have hbpos : 0 < ‖b‖ := norm_pos_iff.2 hb0
  have hnorm : ∀ x : (EuclideanSpace ℝ (Fin k)), ‖x‖ ^ 2 = ⟪x, x⟫ := fun x => (real_inner_self_eq_norm_sq x).symm
  have hd1 : Metric.infDist v₁ (F : Set (EuclideanSpace ℝ (Fin k))) ≤ ‖a‖ := by
    have := Metric.infDist_le_dist_of_mem (x := v₁) hp₁F
    rw [dist_eq_norm, ← ha] at this
    exact this
  have hd1' : 0 ≤ Metric.infDist v₁ (F : Set (EuclideanSpace ℝ (Fin k))) := Metric.infDist_nonneg
  obtain ⟨α, hα⟩ : ∃ α, α = ‖a‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = ‖b‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = ⟪a, b⟫ := ⟨_, rfl⟩
  have hβpos : 0 < β := by rw [hβ]; positivity
  obtain ⟨L, hL⟩ : ∃ L, L = Real.sqrt (α - γ ^ 2 / β) := ⟨_, rfl⟩
  have hlow : L ≤ Metric.infDist v₁ ((F ⊔ ℝ ∙ v₂ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) : Set (EuclideanSpace ℝ (Fin k))) := by
    refine (Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).2 ?_
    intro y hy
    obtain ⟨f, hf, z, hz, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [dist_eq_norm]
    have hdec : v₁ - (f + t • v₂) = (a - t • b) + (p₁ - f - t • p₂) := by
      rw [ha, hb]; module
    have hg : p₁ - f - t • p₂ ∈ F :=
      F.sub_mem (F.sub_mem hp₁F hf) (F.smul_mem _ hp₂F)
    have hx : a - t • b ∈ Fᗮ := Fᗮ.sub_mem haF (Fᗮ.smul_mem _ hbF)
    have h1 := horth _ hx _ hg
    have h2 : ‖a - t • b‖ ^ 2 = α - 2 * t * γ + t ^ 2 * β := by
      rw [nsq, hα, hβ, hγ]
    have h3 : α - γ ^ 2 / β ≤ ‖a - t • b‖ ^ 2 := by
      rw [h2]
      have : 2 * t * γ - t ^ 2 * β ≤ γ ^ 2 / β := by
        rw [le_div_iff₀ hβpos]; nlinarith [sq_nonneg (t * β - γ)]
      linarith
    rw [hdec]
    calc L ≤ Real.sqrt (‖(a - t • b) + (p₁ - f - t • p₂)‖ ^ 2) := by
          rw [hL]
          exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖p₁ - f - t • p₂‖, h1, h3])
      _ = _ := Real.sqrt_sq (norm_nonneg _)
  have hE0 : 0 ≤ Metric.infDist v₁ ((F ⊔ ℝ ∙ v₂ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) : Set (EuclideanSpace ℝ (Fin k))) := Metric.infDist_nonneg
  have hv2 : ‖b‖ ≤ ‖v₂‖ := by
    have h1 := horth b hbF p₂ hp₂F
    have h2 : b + p₂ = v₂ := by rw [hb]; abel
    rw [h2] at h1
    have : ‖b‖ ^ 2 ≤ ‖v₂‖ ^ 2 := by nlinarith [sq_nonneg ‖p₂‖]
    exact (abs_le_of_sq_le_sq' this (norm_nonneg _)).2
  by_cases hα0 : α = 0
  · have h0 : ‖a‖ = 0 := by
      have : ‖a‖ ^ 2 = 0 := by rw [← hα]; exact hα0
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    have : Metric.infDist v₁ (F : Set (EuclideanSpace ℝ (Fin k))) = 0 := le_antisymm (h0 ▸ hd1) hd1'
    rw [this, zero_mul]
    positivity
  have hαpos : 0 < α := lt_of_le_of_ne (by rw [hα]; positivity) (Ne.symm hα0)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ = γ / α := ⟨_, rfl⟩
  have hq : (p₂ - s₀ • p₁) + s₀ • v₁ ∈ (F ⊔ ℝ ∙ v₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :=
    Submodule.add_mem _ (Submodule.mem_sup_left (F.sub_mem hp₂F (F.smul_mem _ hp₁F)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  have hDle : Metric.infDist v₂ ((F ⊔ ℝ ∙ v₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) : Set (EuclideanSpace ℝ (Fin k))) ≤ ‖b - s₀ • a‖ := by
    have := Metric.infDist_le_dist_of_mem (x := v₂) hq
    rw [dist_eq_norm] at this
    have e : v₂ - ((p₂ - s₀ • p₁) + s₀ • v₁) = b - s₀ • a := by
      rw [ha, hb]; module
    rwa [e] at this
  have hS2 : ‖b - s₀ • a‖ ^ 2 = β - γ ^ 2 / α := by
    rw [nsq, real_inner_comm a b, ← hγ, ← hα, ← hβ, hs₀]
    field_simp
    ring
  have hγle : γ ^ 2 ≤ α * β := by
    have h0 : 0 ≤ ‖b - s₀ • a‖ ^ 2 := by positivity
    rw [hS2, sub_nonneg, div_le_iff₀ hαpos] at h0
    linarith
  have hL2 : L ^ 2 = α - γ ^ 2 / β := by
    rw [hL, Real.sq_sqrt]
    rw [sub_nonneg, div_le_iff₀ hβpos]; linarith
  have hprod : ‖a‖ * ‖b - s₀ • a‖ ≤ L * ‖b‖ := by
    have hsq : (‖a‖ * ‖b - s₀ • a‖) ^ 2 = (L * ‖b‖) ^ 2 := by
      rw [mul_pow, mul_pow, hS2, hL2, ← hα, ← hβ]
      field_simp
    have hLnn : 0 ≤ L := by rw [hL]; exact Real.sqrt_nonneg _
    exact ((sq_eq_sq₀ (by positivity) (by positivity)).1 hsq).le
  calc Metric.infDist v₁ (F : Set (EuclideanSpace ℝ (Fin k))) * Metric.infDist v₂ ((F ⊔ ℝ ∙ v₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) : Set (EuclideanSpace ℝ (Fin k)))
      ≤ ‖a‖ * ‖b - s₀ • a‖ :=
        mul_le_mul hd1 hDle Metric.infDist_nonneg (norm_nonneg _)
    _ ≤ L * ‖b‖ := hprod
    _ ≤ Metric.infDist v₁ ((F ⊔ ℝ ∙ v₂ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) : Set (EuclideanSpace ℝ (Fin k))) * ‖v₂‖ :=
        mul_le_mul hlow hv2 (norm_nonneg _) hE0

end OMA.S_arxiv_2206_01726

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_01726.main := by
  intro k F v₁ v₂ hd
  exact OMA.S_arxiv_2206_01726.key k F v₁ v₂ hd
