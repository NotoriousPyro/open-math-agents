import OMAReductions.R_mo_220144_R1
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

-- Credit: @bigdegenenergy

open MeasureTheory Set Filter OMA.S_mo_220144
open scoped Topology

noncomputable section

private lemma kernel_est {t : ℝ} (ht : 0 < t) :
    0 ≤ digammaKernel t ∧ digammaKernel t ≤ 1 := by
  have hd : 0 < 1 - Real.exp (-t) := sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr (neg_neg_of_pos ht))
  have h₁ := Real.add_one_le_exp (-t)
  have h₂ := Real.add_one_le_exp t
  have h₃ : (1 + t) * Real.exp (-t) ≤ 1 := by
    calc
      _ ≤ Real.exp t * Real.exp (-t) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  constructor
  · apply sub_nonneg.mpr
    exact (one_div_le_one_div ht hd).2 (by linarith)
  · unfold digammaKernel
    have h : 1 / (1 - Real.exp (-t)) ≤ 1 + 1 / t := by
      apply (div_le_iff₀ hd).2
      calc
        1 = t / t := (div_self ht.ne').symm
        _ ≤ ((1 + t) * (1 - Real.exp (-t))) / t :=
          (div_le_div_iff_of_pos_right ht).2 (by nlinarith only [h₃])
        _ = _ := by field_simp; ring
    linarith

private def R (x t : ℝ) := Real.exp (-x * t)
private def L (x : ℝ) := ∫ t in Ioi (0 : ℝ), R x t * digammaKernel t
private def K (s : ℂ) := ∫ t : ℝ in Ioi (0 : ℝ), Complex.exp (-s * t) * (digammaKernel t : ℂ)

private lemma R_int {x : ℝ} (hx : 0 < x) : IntegrableOn (R x) (Ioi 0) :=
  integrableOn_exp_mul_Ioi (neg_neg_of_pos hx) 0

private lemma R_integral {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ), R x t) = x⁻¹ := by
  unfold R
  rw [integral_exp_mul_Ioi (neg_neg_of_pos hx)]
  simp

private lemma L_int {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => R x t * digammaKernel t) (Ioi 0) := by
  apply (R_int hx).mono'
  · unfold R digammaKernel; fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    have hp : 0 ≤ R x t := (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (kernel_est ht).1)]
    exact mul_le_of_le_one_right hp (kernel_est ht).2

private lemma L_est {x : ℝ} (hx : 0 < x) : 0 ≤ L x ∧ L x ≤ x⁻¹ := by
  constructor
  · exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.exp_pos _).le (kernel_est ht).1
  · rw [← R_integral hx]
    exact setIntegral_mono_on (L_int hx) (R_int hx) measurableSet_Ioi fun t ht =>
      mul_le_of_le_one_right (Real.exp_pos _).le (kernel_est ht).2

-- Multiplication by the shift factor cancels the denominator of the kernel.
private lemma shift_pt (x : ℝ) {t : ℝ} (ht : 0 < t) :
    R x t * digammaKernel t - R (x + 1) t * digammaKernel t =
      R x t - t⁻¹ * (R x t - R (x + 1) t) := by
  have hpos : 0 < 1 - Real.exp (-t) := by
    have h := Real.exp_lt_exp.mpr (neg_neg_of_pos ht)
    rwa [Real.exp_zero, ← sub_pos] at h
  have hd := hpos.ne'
  have he : R (x + 1) t = R x t * Real.exp (-t) := by
    unfold R
    rw [show -(x + 1) * t = -x * t + -t by ring, Real.exp_add]
  rw [he]
  unfold digammaKernel
  field_simp

private lemma L_shift {x : ℝ} (hx : 0 < x) :
    L (x + 1) - L x = Real.log (x + 1) - Real.log x - x⁻¹ := by
  have hx' : 0 < x + 1 := by positivity
  let D := fun t : ℝ => t⁻¹ * (R x t - R (x + 1) t)
  have he (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : D t =
      R x t - (R x t * digammaKernel t - R (x + 1) t * digammaKernel t) := by
    have h := shift_pt x ht
    dsimp [D]
    linarith
  have hDi : IntegrableOn D (Ioi 0) :=
    ((R_int hx).sub ((L_int hx).sub (L_int hx'))).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => (he t ht).symm))
  have hc : Continuous (fun u : ℝ => Real.exp (-u)) := Real.continuous_exp.comp continuous_neg
  have hF := Frullani.integral_Ioi_eq (f := fun u : ℝ => Real.exp (-u))
    (hc.locallyIntegrable.locallyIntegrableOn (Ioi 0)) hx hx'
    (show Tendsto (fun u : ℝ => Real.exp (-u)) (𝓝[>] 0) (𝓝 1) by
      have hh := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa only [neg_zero, Real.exp_zero] using hh)
    Real.tendsto_exp_neg_atTop_nhds_zero
    (show IntegrableOn (fun t : ℝ => t⁻¹ • (Real.exp (-(x * t)) - Real.exp (-((x + 1) * t)))) (Ioi 0) by
      simpa only [D, R, smul_eq_mul, neg_mul] using hDi)
  have hD : (∫ t in Ioi (0 : ℝ), D t) = Real.log (x + 1) - Real.log x := by
    simpa only [D, R, smul_eq_mul, neg_mul, Real.log_div hx'.ne' hx.ne', sub_zero, mul_one] using hF
  have h := setIntegral_congr_fun (μ := volume) measurableSet_Ioi he
  have hsub := integral_sub (R_int hx) ((L_int hx).sub (L_int hx'))
  simp only [Pi.sub_apply] at hsub
  rw [integral_sub (L_int hx) (L_int hx'), R_integral hx] at hsub
  have h' : (∫ t in Ioi (0 : ℝ), R x t - (R x t * digammaKernel t - R (x + 1) t * digammaKernel t)) =
      x⁻¹ - (L x - L (x + 1)) := hsub
  rw [hD, h'] at h
  linarith

private lemma no_pole {s : ℂ} (hs : 0 < s.re) (n : ℕ) : s ≠ -(n : ℂ) := by
  intro h
  have h' := congrArg Complex.re h
  simp at h'
  linarith [Nat.cast_nonneg (α := ℝ) n]

-- On the real axis, the digamma is the derivative of the convex log Gamma.
private lemma psi_real {x : ℝ} (hx : 0 < x) :
    Complex.digamma (x : ℂ) = ((deriv (Real.log ∘ Real.Gamma) x : ℝ) : ℂ) := by
  have hc := (Complex.differentiableAt_Gamma (x : ℂ) (no_pole (s := (x : ℂ)) hx)).hasDerivAt
  have hr := hc.real_of_complex
  have hr' : HasDerivAt Real.Gamma (deriv Complex.Gamma (x : ℂ)).re x := hr
  have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hr'
  have hd' : HasDerivAt (fun y : ℝ => Complex.Gamma (y : ℂ))
      ((deriv Complex.Gamma (x : ℂ)).re : ℂ) x := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.Gamma_ofReal] using hd
  have hder := hc.comp_ofReal.deriv.symm.trans hd'.deriv
  have hl := (Real.hasDerivAt_log (Real.Gamma_pos_of_pos hx).ne').comp x hr'
  rw [Complex.digamma_def, logDeriv, hl.deriv, Complex.ofReal_mul, Complex.ofReal_inv]
  change deriv Complex.Gamma (x : ℂ) / Complex.Gamma (x : ℂ) = _
  rw [← Complex.Gamma_ofReal, ← hder, div_eq_mul_inv, mul_comm]

private lemma psi_est {x : ℝ} (hx : 1 < x) :
    0 ≤ Real.log x - (Complex.digamma (x : ℂ)).re ∧
    Real.log x - (Complex.digamma (x : ℂ)).re ≤ (x - 1)⁻¹ := by
  have hx₀ : 0 < x := by linarith
  have hx₁ : 0 < x - 1 := sub_pos.mpr hx
  have hx₂ : 0 < x + 1 := by positivity
  let f := Real.log ∘ Real.Gamma
  have hd : DifferentiableAt ℝ f x := by
    exact (Real.differentiableAt_log (Real.Gamma_pos_of_pos hx₀).ne').comp x
      (Real.differentiableOn_Gamma_Ioi.differentiableAt (Ioi_mem_nhds hx₀))
  have hs (y : ℝ) (hy : 0 < y) : slope f y (y + 1) = Real.log y := by
    rw [slope_def_field, show y + 1 - y = 1 by ring, div_one]
    dsimp [f]
    rw [Real.Gamma_add_one hy.ne', Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne']
    ring
  have hu := Real.convexOn_log_Gamma.deriv_le_slope hx₀ hx₂ (by linarith : x < x + 1) hd
  have hl := Real.convexOn_log_Gamma.slope_le_deriv hx₁ hx₀ (by linarith : x - 1 < x) hd
  change deriv f x ≤ slope f x (x + 1) at hu
  change slope f (x - 1) x ≤ deriv f x at hl
  rw [hs x hx₀] at hu
  have hh := hs (x - 1) hx₁
  rw [sub_add_cancel] at hh
  rw [hh] at hl
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx₀ hx₁)
  rw [Real.log_div hx₀.ne' hx₁.ne', show x / (x - 1) - 1 = (x - 1)⁻¹ by
    field_simp [hx₁.ne']; ring] at hlog
  rw [psi_real hx₀, Complex.ofReal_re]
  exact ⟨by linarith, by linarith⟩

private def B (x : ℝ) := Real.log x - (Complex.digamma (x : ℂ)).re

private lemma B_shift {x : ℝ} (hx : 0 < x) :
    B (x + 1) - B x = Real.log (x + 1) - Real.log x - x⁻¹ := by
  unfold B
  rw [Complex.ofReal_add, Complex.ofReal_one, Complex.digamma_apply_add_one _ (no_pole (s := (x : ℂ)) hx),
    Complex.add_re, ← Complex.ofReal_inv, Complex.ofReal_re]
  ring

-- The two functions satisfy the same shift equation and both decay at infinity.
private lemma real_identity {x : ℝ} (hx : 0 < x) : L x = B x := by
  have hstep (n : ℕ) : L (x + n) - B (x + n) = L x - B x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      have hp : 0 < x + (n : ℝ) := by positivity
      linarith [L_shift hp, B_shift hp]
  have ht : Tendsto (fun n : ℕ => x + (n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) (fun n => ?_) tendsto_natCast_atTop_atTop
    linarith
  have ht' : Tendsto (fun n : ℕ => x + (n : ℝ) - 1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [tendsto_atTop.1 ht (b + 1)] with n hn
    linarith
  have hL : Tendsto (fun n : ℕ => L (x + n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp ht)
    · exact Eventually.of_forall fun n => (L_est (x := x + n) (by positivity)).1
    · exact Eventually.of_forall fun n => (L_est (x := x + n) (by positivity)).2
  have hB : Tendsto (fun n : ℕ => B (x + n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp ht')
    · filter_upwards [(tendsto_atTop.1 ht 2)] with n hn
      exact (psi_est (by linarith : 1 < x + (n : ℝ))).1
    · filter_upwards [(tendsto_atTop.1 ht 2)] with n hn
      exact (psi_est (by linarith : 1 < x + (n : ℝ))).2
  have hlim : Tendsto (fun n : ℕ => L (x + n) - B (x + n)) atTop (𝓝 0) := by
    simpa using hL.sub hB
  exact sub_eq_zero.mp (tendsto_nhds_unique
    (tendsto_const_nhds.congr (fun n => (hstep n).symm)) hlim)

private lemma K_real {x : ℝ} (hx : 0 < x) :
    K (x : ℂ) = Complex.log (x : ℂ) - Complex.digamma (x : ℂ) := by
  have he : K (x : ℂ) = (L x : ℂ) := by
    unfold K L R
    rw [← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    push_cast
    rfl
  rw [he, real_identity hx, B, psi_real hx, Complex.ofReal_re, Complex.ofReal_sub,
    Complex.ofReal_log hx.le]

-- The Laplace transform of the bounded kernel is holomorphic on the right half-plane.
private lemma K_diff {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ K z := by
  let F (w : ℂ) (t : ℝ) := Complex.exp (-w * t) * (digammaKernel t : ℂ)
  let F' (w : ℂ) (t : ℝ) := -(t : ℂ) * F w t
  let a := z.re / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hN : {w : ℂ | a < w.re} ∈ 𝓝 z :=
    (Complex.isOpen_re_gt a).mem_nhds (by change a < z.re; dsimp [a]; linarith)
  have hm (w : ℂ) : Measurable (F w) := by dsimp [F, digammaKernel]; fun_prop
  have hm' : Measurable (F' z) := by dsimp [F', F, digammaKernel]; fun_prop
  have hnorm (w : ℂ) (t : ℝ) : ‖F w t‖ = R w.re t * |digammaKernel t| := by
    simp [F, R, Complex.norm_exp, Complex.mul_re, Real.norm_eq_abs]
  have hi : IntegrableOn (F z) (Ioi 0) := by
    apply (R_int hz).mono' (hm z).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    rw [hnorm, abs_of_nonneg (kernel_est ht).1]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (kernel_est ht).2
  have hbi : IntegrableOn (fun t => t * R a t) (Ioi 0) := by
    simpa [R, Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := a) (by norm_num) one_pos ha)
  have hb : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ w ∈ {w : ℂ | a < w.re},
      ‖F' w t‖ ≤ t * R a t := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht w hw
    change 0 < t at ht
    change a < w.re at hw
    change ‖-(t : ℂ) * F w t‖ ≤ t * R a t
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
      hnorm, abs_of_nonneg (kernel_est ht).1]
    apply mul_le_mul_of_nonneg_left _ ht.le
    calc
      _ ≤ R w.re t := mul_le_of_le_one_right (Real.exp_pos _).le (kernel_est ht).2
      _ ≤ R a t := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hw.le) ht.le)
  have hd (t : ℝ) (w : ℂ) : HasDerivAt (fun v => F v t) (F' w t) w := by
    have h := (((hasDerivAt_id w).neg.mul_const (t : ℂ)).cexp).mul_const (digammaKernel t : ℂ)
    simpa only [F, F', Pi.neg_apply, id_eq, neg_one_mul, mul_left_comm, mul_assoc] using h
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hN
    (Eventually.of_forall fun w => (hm w).aestronglyMeasurable) hi hm'.aestronglyMeasurable
    hb hbi (Eventually.of_forall fun t w _ => hd t w)).2.differentiableAt

private lemma rhs_analytic : AnalyticOnNhd ℂ (fun s => Complex.log s - Complex.digamma s)
    {s : ℂ | 0 < s.re} := by
  let U := {s : ℂ | 0 < s.re}
  have ho : IsOpen U := Complex.isOpen_re_gt 0
  have hΓ : AnalyticOnNhd ℂ Complex.Gamma U :=
    DifferentiableOn.analyticOnNhd
      (fun s hs => (Complex.differentiableAt_Gamma s (no_pole hs)).differentiableWithinAt) ho
  have hψ : AnalyticOnNhd ℂ Complex.digamma U := by
    rw [Complex.digamma_def]
    exact hΓ.deriv.div hΓ (fun s hs => fun h =>
      let ⟨n, hn⟩ := (Complex.Gamma_eq_zero_iff s).mp h
      no_pole hs n hn)
  have hl : AnalyticOnNhd ℂ Complex.log U :=
    DifferentiableOn.analyticOnNhd
      (fun s hs => (Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hs))).differentiableWithinAt) ho
  exact hl.sub hψ

theorem OMA.solution : OMA.R_mo_220144_R1.H4 := by
  intro s hs
  change K s = _
  let U := {z : ℂ | 0 < z.re}
  have hKa : AnalyticOnNhd ℂ K U :=
    DifferentiableOn.analyticOnNhd (fun z hz => (K_diff hz).differentiableWithinAt) (Complex.isOpen_re_gt 0)
  have hmap : Tendsto Complex.ofReal (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hh := (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
      simpa only [Complex.ofReal_one] using hh
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
      change (x : ℂ) ≠ 1
      exact_mod_cast hx.ne'
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), K z = Complex.log z - Complex.digamma z := by
    apply hmap.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
    exact K_real (by linarith : 0 < x)
  exact hKa.eqOn_of_preconnected_of_frequently_eq rhs_analytic
    (convex_halfSpace_re_gt (r := 0)).isPreconnected (by change 0 < (1 : ℂ).re; simp : (1 : ℂ) ∈ U) hfreq hs
