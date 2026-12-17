import OMAReductions.R_mo_220144_R1
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

-- Credit: @bigdegenenergy

open MeasureTheory Set OMA.S_mo_220144

private lemma digammaKernel_unit_bound {u : ℝ} (hu : 0 < u) :
    0 ≤ digammaKernel u ∧ digammaKernel u ≤ 1 := by
  have he : Real.exp (-u) < 1 := by
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (neg_neg_of_pos hu)
  have hd : 0 < 1 - Real.exp (-u) := sub_pos.mpr he
  have he₁ := Real.add_one_le_exp (-u)
  have he₂ := Real.add_one_le_exp u
  have hprod : (1 + u) * Real.exp (-u) ≤ 1 := by
    calc
      _ ≤ Real.exp u * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right (by linarith only [he₂]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  unfold digammaKernel
  constructor
  · exact sub_nonneg.mpr ((one_div_le_one_div hu hd).2 (by linarith only [he₁]))
  · have h : 1 / (1 - Real.exp (-u)) ≤ 1 + 1 / u := by
      apply (div_le_iff₀ hd).2
      calc
        1 = u / u := (div_self hu.ne').symm
        _ ≤ ((1 + u) * (1 - Real.exp (-u))) / u :=
          (div_le_div_iff_of_pos_right hu).2 (by nlinarith only [hprod])
        _ = _ := by
          field_simp [hu.ne']
          ring
    linarith only [h]

private lemma reflected_gamma_majorant {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    IntegrableOn (fun u : ℝ => (t - u) ^ (q - 1) / Real.Gamma q) (Ioo 0 t) ∧
    (∫ u in Ioo (0 : ℝ) t, (t - u) ^ (q - 1) / Real.Gamma q) =
      t ^ q / Real.Gamma (q + 1) := by
  have hexp : -1 < q - 1 := by linarith
  constructor
  · have hi : IntervalIntegrable (fun v : ℝ => v ^ (q - 1)) volume 0 t :=
      intervalIntegral.intervalIntegrable_rpow' hexp
    have hr := hi.comp_sub_left t
    rw [sub_zero, sub_self] at hr
    exact (hr.symm.1.mono_set Ioo_subset_Ioc_self).div_const _
  · rw [integral_div, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.le]
    have hr := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t)
      (f := fun v : ℝ => v ^ (q - 1)) t
    rw [sub_self, sub_zero] at hr
    rw [hr, integral_rpow (Or.inl hexp), sub_add_cancel,
      Real.zero_rpow hq.ne', sub_zero, Real.Gamma_add_one hq.ne', div_div]

theorem OMA.solution : OMA.R_mo_220144_R1.H1 := by
  intro p hp n
  induction n with
  | zero =>
      intro t ht
      simp only [convolutionTerm, Nat.cast_zero, add_zero]
      exact ⟨div_nonneg (Real.rpow_nonneg ht.le _) (Real.Gamma_pos_of_pos hp).le, le_rfl⟩
  | succ n ih =>
      intro t ht
      let q : ℝ := p + (n : ℝ)
      have hq : 0 < q := add_pos_of_pos_of_nonneg hp (Nat.cast_nonneg n)
      have harg : p + ((n + 1 : ℕ) : ℝ) = q + 1 := by
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
      rw [harg, add_sub_cancel_right, convolutionTerm]
      have hpt (u : ℝ) (hu : u ∈ Ioo 0 t) :
          0 ≤ convolutionTerm p n (t - u) * digammaKernel u ∧
          convolutionTerm p n (t - u) * digammaKernel u ≤
            (t - u) ^ (q - 1) / Real.Gamma q := by
        obtain ⟨hn, hb⟩ := ih (t - u) (sub_pos.mpr hu.2)
        obtain ⟨hk, hk'⟩ := digammaKernel_unit_bound hu.1
        exact ⟨mul_nonneg hn hk, (mul_le_of_le_one_right hn hk').trans hb⟩
      refine ⟨setIntegral_nonneg measurableSet_Ioo (fun u hu => (hpt u hu).1), ?_⟩
      change (∫ u in Ioo (0 : ℝ) t, convolutionTerm p n (t - u) * digammaKernel u) ≤ _
      -- Only the upper bound is needed; the integral is zero if not integrable.
      by_cases hi : IntegrableOn (fun u => convolutionTerm p n (t - u) * digammaKernel u)
          (Ioo 0 t)
      · obtain ⟨hmajor, heval⟩ := reflected_gamma_majorant hq ht
        rw [← heval]
        exact integral_mono_ae hi hmajor
          (ae_restrict_of_forall_mem measurableSet_Ioo (fun u hu => (hpt u hu).2))
      · rw [integral_undef hi]
        exact div_nonneg (Real.rpow_nonneg ht.le _) (Real.Gamma_pos_of_pos (by linarith)).le
