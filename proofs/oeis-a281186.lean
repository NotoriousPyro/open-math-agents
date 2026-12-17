import OMAStatements.S_oeis_a281186

open scoped Topology NNReal ENNReal
open Filter Set PowerSeries FormalMultilinearSeries ENNReal Finset Real

namespace OMA.P_oeis_a281186
open OMA.S_oeis_a281186
noncomputable section

private abbrev R : ℝ := 24 / 25
private def r0 : ℝ := (9 * exp (5 / 3) - 24) / 25
private def φ (y : ℝ) : ℝ := (24 - (15 * y + 24) * exp (-(5 / 3) * y)) / 25

private lemma φ_deriv (y : ℝ) : HasDerivAt φ ((1 + y) * exp (-(5 / 3) * y)) y :=
  ((((((hasDerivAt_id y).const_mul 15).add_const 24).mul
    ((hasDerivAt_id y).const_mul (-(5 / 3 : ℝ))).exp).const_sub 24).div_const 25).congr_deriv (by simp; ring)

private lemma φ_an (y : ℝ) : AnalyticAt ℝ φ y :=
  (analyticAt_const.fun_sub
    (((analyticAt_const.fun_mul analyticAt_id).fun_add analyticAt_const).fun_mul
      (analyticAt_const.fun_mul analyticAt_id).rexp)).fun_div analyticAt_const (by norm_num)

private lemma φ_mono : StrictMonoOn φ (Ici (-1)) :=
  strictMonoOn_of_deriv_pos (convex_Ici (-1))
    (continuous_iff_continuousAt.mpr fun y => (φ_deriv y).continuousAt).continuousOn
    fun y hy => by rw [interior_Ici] at hy; rw [(φ_deriv y).deriv]; exact mul_pos (by linarith [mem_Ioi.mp hy]) (exp_pos _)

private lemma φ_tendsto : Tendsto φ atTop (𝓝 R) := by
  have hm := Tendsto.const_mul_atTop (show (0 : ℝ) < 5 / 3 by norm_num) tendsto_id
  have hc := ((tendsto_const_nhds (x := (24 : ℝ))).sub
    ((((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hm).const_mul 9).add
      ((tendsto_exp_neg_atTop_nhds_zero.comp hm).const_mul 24))).div_const 25
  simpa using hc.congr fun y => by
    unfold φ; simp only [Function.comp_apply, id_eq, pow_one]
    rw [show -((5 / 3 : ℝ) * y) = -(5 / 3 : ℝ) * y by ring]; ring

private lemma r0_bounds : 0 < r0 ∧ r0 < R := by
  have h : exp (5 / 3 : ℝ) ^ 3 = exp 1 ^ 5 := by rw [← exp_nat_mul, ← exp_nat_mul]; norm_num
  have h1 : (2 : ℝ) ^ 5 ≤ exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)]) 5
  have h2 : exp 1 ^ 5 < (2.72 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ (exp_one_lt_d9.trans (by norm_num)) (exp_pos 1).le (by norm_num)
  unfold r0
  exact ⟨by nlinarith [sq_nonneg (exp (5 / 3 : ℝ) + 4 / 3)],
    by nlinarith [sq_nonneg (exp (5 / 3 : ℝ) + 8 / 3)]⟩

private lemma φ_neg1 : φ (-1) = -r0 := by unfold φ r0; rw [show -(5 / 3 : ℝ) * -1 = 5 / 3 by norm_num]; ring
private lemma φ_zero : φ 0 = 0 := by unfold φ; norm_num
private lemma zero_mem : (0 : ℝ) ∈ Ioo (-r0) R := ⟨by linarith [r0_bounds.1], by norm_num⟩

private lemma φ_surj {x : ℝ} (hx : x ∈ Ioo (-r0) R) : ∃ y : ℝ, -1 < y ∧ φ y = x := by
  obtain ⟨M, hM, hMx⟩ := ((eventually_gt_atTop (-1 : ℝ)).and
    (φ_tendsto.eventually (eventually_gt_nhds hx.2))).exists
  obtain ⟨y, hy, hyEq⟩ := intermediate_value_Icc hM.le
    (continuous_iff_continuousAt.mpr fun t => (φ_deriv t).continuousAt).continuousOn
    (by rw [φ_neg1]; exact ⟨hx.1.le, hMx.le⟩)
  exact ⟨y, lt_of_le_of_ne hy.1 fun h => by rw [← h, φ_neg1] at hyEq; linarith [hx.1], hyEq⟩

private def ψ (x : ℝ) : ℝ := if h : x ∈ Ioo (-r0) R then (φ_surj h).choose else 0
private lemma ψ_gt {x : ℝ} (hx : x ∈ Ioo (-r0) R) : -1 < ψ x := by simp only [ψ, dif_pos hx]; exact (φ_surj hx).choose_spec.1
private lemma φ_ψ {x : ℝ} (hx : x ∈ Ioo (-r0) R) : φ (ψ x) = x := by simp only [ψ, dif_pos hx]; exact (φ_surj hx).choose_spec.2
private lemma ψ_φ {y : ℝ} (hy : -1 < y) (hφ : φ y ∈ Ioo (-r0) R) : ψ (φ y) = y :=
  φ_mono.injOn (ψ_gt hφ).le hy.le (φ_ψ hφ)
private lemma ψ_zero : ψ 0 = 0 := by simpa [φ_zero] using ψ_φ (y := 0) (by norm_num) (by simpa [φ_zero] using zero_mem)

private lemma ψ_an {x : ℝ} (hx : x ∈ Ioo (-r0) R) : AnalyticAt ℝ ψ x := by
  set y := ψ x
  have hφ' : deriv φ y ≠ 0 := by rw [(φ_deriv y).deriv]; exact (mul_pos (by linarith [ψ_gt hx]) (exp_pos _)).ne'
  let r := (φ_an y).hasStrictDerivAt.localInverse φ (deriv φ y) y hφ'
  have hr : AnalyticAt ℝ r x := φ_ψ hx ▸ (φ_an y).analyticAt_localInverse hφ'
  refine hr.congr ?_
  filter_upwards [φ_ψ hx ▸ (φ_an y).hasStrictDerivAt.eventually_right_inverse hφ',
    hr.continuousAt.eventually (by rw [show r x = y from φ_ψ hx ▸ HasStrictFDerivAt.localInverse_apply_image ..]; exact isOpen_Ioi.mem_nhds (ψ_gt hx)),
    isOpen_Ioo.mem_nhds hx] with u hru hgt hu
  exact (φ_mono.injOn (ψ_gt hu).le hgt.le (by rw [φ_ψ hu, hru])).symm

private abbrev F : ℝ → ℝ := exp ∘ ψ
private def fps (f : ℝ → ℝ) : PowerSeries ℝ := mk fun n => iteratedDeriv n f 0 / (n.factorial : ℝ)

private lemma fps_c (f : ℝ → ℝ) : constantCoeff (fps f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, fps, coeff_mk]; simp

private lemma fps_congr {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 0] g) : fps f = fps g := by
  ext n; simp [fps, h.iteratedDeriv_eq n]

private lemma fps_deriv (f : ℝ → ℝ) : derivative ℝ (fps f) = fps (deriv f) := by
  ext n; rw [coeff_derivative, fps, fps, coeff_mk, coeff_mk, iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

private lemma fps_mul_c : ∀ n f g, AnalyticAt ℝ f 0 → AnalyticAt ℝ g 0 →
    coeff n (fps fun x => f x * g x) = coeff n (fps f * fps g)
  | 0, _, _, _, _ => by simp [fps, coeff_zero_eq_constantCoeff]
  | n + 1, f, g, hf, hg => by
    have hd : deriv (fun x => f x * g x) =ᶠ[𝓝 0] fun x => deriv f x * g x + f x * deriv g x := by
      filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with x hx hy
      exact (hx.differentiableAt.hasDerivAt.mul hy.differentiableAt.hasDerivAt).deriv
    have h1 : coeff n (derivative ℝ (fps fun x => f x * g x)) = coeff n (derivative ℝ (fps f * fps g)) := by
      rw [fps_deriv, fps_congr hd, Derivation.leibniz, map_add, fps_deriv, fps_deriv]
      simp only [smul_eq_mul]
      rw [mul_comm (fps g), ← fps_mul_c n _ _ hf.deriv hg, ← fps_mul_c n _ _ hf hg.deriv]
      simp only [fps, coeff_mk]
      rw [iteratedDeriv_fun_add ((hf.deriv.fun_mul hg).contDiffAt.of_le le_top)
        ((hf.fun_mul hg.deriv).contDiffAt.of_le le_top), add_div, add_comm]
    rw [coeff_derivative, coeff_derivative] at h1
    exact mul_right_cancel₀ (by positivity) h1

private lemma fps_mul {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    fps (fun x => f x * g x) = fps f * fps g := by ext n; exact fps_mul_c n f g hf hg

private lemma subst_c {f u : PowerSeries ℝ} (hu : constantCoeff u = 0) :
    constantCoeff (f.subst u) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' (HasSubst.of_constantCoeff_zero' hu),
    finsum_eq_single _ 0]
  · simp [coeff_zero_eq_constantCoeff]
  · intro d hd; simp [coeff_zero_eq_constantCoeff, hu, zero_pow hd]

private lemma fps_exp {u : ℝ → ℝ} (hu : AnalyticAt ℝ u 0) (hu0 : u 0 = 0) :
    fps (exp ∘ u) = expOf (fps u) := by
  set E := fps (exp ∘ u)
  set E' := expOf (fps u)
  have huc : constantCoeff (fps u) = 0 := by rw [fps_c, hu0]
  have hE'c : constantCoeff E' = 1 := by unfold E' expOf; rw [subst_c huc, constantCoeff_exp]
  have hinv := PowerSeries.mul_inv_cancel E' (by rw [hE'c]; exact one_ne_zero)
  have hdE : derivative ℝ E = E * derivative ℝ (fps u) := by
    rw [fps_deriv, fps_congr (by filter_upwards [hu.eventually_analyticAt] with x hx; exact hx.differentiableAt.hasDerivAt.exp.deriv)]
    exact (fps_mul hu.rexp hu.deriv).trans (by rw [fps_deriv])
  have hdE' : derivative ℝ E' = E' * derivative ℝ (fps u) := by
    unfold E' expOf; rw [derivative_subst (HasSubst.of_constantCoeff_zero' huc), derivative_exp]
  have hprod : E * E'⁻¹ = 1 := derivative.ext (by
    rw [Derivation.leibniz, hdE, derivative_inv', hdE', derivative_one]
    linear_combination -(E * E'⁻¹ * derivative ℝ (fps u)) * hinv) (by
    have := congrArg constantCoeff hinv; simp [E, fps_c, hu0, hE'c] at this ⊢)
  linear_combination E' * hprod - E * hinv

private lemma logOf_expOf {u : PowerSeries ℝ} (hu : constantCoeff u = 0) :
    logOf (expOf u) = u := by
  set G := expOf u
  have hsub := HasSubst.of_constantCoeff_zero' hu
  have hGc : constantCoeff G = 1 := by unfold G expOf; rw [subst_c hu, constantCoeff_exp]
  have hsubG := HasSubst.of_constantCoeff_zero' (by simp [hGc] : constantCoeff (G - 1) = 0)
  have hgeom : (mk fun n => (-1 : ℝ) ^ n) * (1 + X) = 1 := by
    ext (_ | n)
    · simp [coeff_zero_eq_constantCoeff]
    · rw [mul_add, mul_one, map_add, ← pow_one (X (R := ℝ)), coeff_mul_X_pow']; simp [pow_succ]
  have hgs := congrArg (substAlgHom hsubG) hgeom
  simp only [map_mul, map_add, map_one, coe_substAlgHom, subst_X hsubG, add_sub_cancel] at hgs
  refine derivative.ext ?_ (by rw [constantCoeff_logOf hGc, hu])
  have hdG : derivative ℝ G = G * derivative ℝ u := by unfold G expOf; rw [derivative_subst hsub, derivative_exp]
  rw [logOf_eq, derivative_subst hsubG, PowerSeries.deriv_log, map_sub, derivative_one, sub_zero,
    show (mk fun n => algebraMap ℚ ℝ ((-1 : ℚ) ^ n)) = mk fun n => (-1 : ℝ) ^ n by ext; simp, hdG]
  linear_combination derivative ℝ u * hgs

private lemma fps_F_solves :
    constantCoeff (fps F) = 1 ∧
      fps F = expOf ((fps F)⁻¹ * formalIntegral (rpowOf (fps F) ((8 : ℝ) / 3))) := by
  have hψ0 := ψ_an zero_mem
  have hψc : constantCoeff (fps ψ) = 0 := by rw [fps_c, ψ_zero]
  have hFc : constantCoeff (fps F) = 1 := by simp [fps_c, ψ_zero]
  have hGeq : fps F = expOf (fps ψ) := fps_exp hψ0 ψ_zero
  have hlogG : logOf (fps F) = fps ψ := by rw [hGeq, logOf_expOf hψc]
  have hrpow : rpowOf (fps F) ((8 : ℝ) / 3) = fps (exp ∘ fun x => (8 / 3) * ψ x) := by
    unfold rpowOf
    rw [hlogG, show C ((8 : ℝ) / 3) * fps ψ = fps fun x => (8 / 3) * ψ x by
        ext n; simp [fps, coeff_C_mul, iteratedDeriv_const_mul_field, mul_div_assoc],
      ← fps_exp (analyticAt_const.fun_mul hψ0) (by simp [ψ_zero])]
  have hd_prod : derivative ℝ (fps F * logOf (fps F)) = rpowOf (fps F) ((8 : ℝ) / 3) := by
    rw [hlogG, ← fps_mul hψ0.rexp hψ0, fps_deriv, hrpow]
    refine fps_congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds zero_mem] with x hx
    have hψ := (ψ_an hx).differentiableAt.hasDerivAt
    have hcomp : ((1 + ψ x) * exp (-(5 / 3) * ψ x)) * deriv ψ x = 1 :=
      ((φ_deriv (ψ x)).comp x hψ).unique
        ((hasDerivAt_id x).congr_of_eventuallyEq (by filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu; exact φ_ψ hu))
    dsimp only [Function.comp_apply]
    rw [(hψ.exp.fun_mul hψ).deriv,
      show exp (ψ x) = exp (-(5 / 3) * ψ x) * exp ((8 / 3) * ψ x) by rw [← exp_add]; congr 1; ring]
    linear_combination exp ((8 / 3) * ψ x) * hcomp
  have hint : fps F * logOf (fps F) = formalIntegral (rpowOf (fps F) ((8 : ℝ) / 3)) :=
    derivative.ext (by
      rw [hd_prod]; ext n; simp [formalIntegral, coeff_derivative]
      have : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp) (by
      rw [map_mul, hlogG, hψc, mul_zero, ← coeff_zero_eq_constantCoeff_apply, formalIntegral, coeff_mk]; simp)
  have hinv := mul_comm (fps F) _ ▸ PowerSeries.mul_inv_cancel (fps F) (by rw [hFc]; exact one_ne_zero)
  exact ⟨hFc, by rw [← hint, ← mul_assoc, hinv, one_mul, hlogG, hGeq]⟩

private def g (n : ℕ) : ℝ := coeff n (fps F)
private def pF : FormalMultilinearSeries ℝ ℝ ℝ := ofScalars ℝ g

private lemma hasFPowerSeriesAt_F_zero : HasFPowerSeriesAt F pF 0 := by
  have hp : ofScalars ℝ (fun n => iteratedDeriv n F 0 / (n.factorial : ℝ)) = pF := by
    unfold pF; congr 1; funext n; simp [g, fps]
  exact hp ▸ (ψ_an zero_mem).rexp.hasFPowerSeriesAt

private lemma co_term (x0 : ℝ) (k l : ℕ) :
    (pF.changeOriginSeries k l (fun _ => x0)) (fun _ => 1) = ((k + l).choose l : ℝ) * g (k + l) * x0 ^ l := by
  simp only [pF, changeOriginSeries, _root_.sum_apply, changeOriginSeriesTerm_apply, ofScalars,
    _root_.smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul, List.prod_ofFn]
  have h (s : {s : Finset (Fin (k + l)) // s.card = l}) :
      g (k + l) * ∏ i, s.1.piecewise (fun _ => x0) (fun _ => 1) i = g (k + l) * x0 ^ l := by
    rw [prod_piecewise]; simp [s.2]
  simp_rw [h, sum_const, card_univ, Fintype.card_subtype]
  rw [show (univ.filter fun s : Finset (Fin (k + l)) => s.card = l) = powersetCard l univ by ext; simp,
    card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma F_eq_sum {a b : ℝ} (hsub : Ioo a b ⊆ Ioo (-r0) R) (h0 : (0 : ℝ) ∈ Ioo a b)
    (hba : ∀ x ∈ Ioo a b, ENNReal.ofReal |x| < pF.radius) : EqOn F pF.sum (Ioo a b) := by
  have hF_an : AnalyticOnNhd ℝ F (Ioo a b) := fun x hx => (ψ_an (hsub hx)).rexp
  refine hF_an.eqOn_of_preconnected_of_eventuallyEq
    (fun x hx => pF.analyticOnNhd x (by rw [Metric.mem_eball, edist_zero_right, enorm_eq_ofReal_abs]; exact hba x hx))
    isPreconnected_Ioo h0 ?_
  obtain ⟨ε, hε⟩ := hasFPowerSeriesAt_F_zero
  have hε' := (pF.hasFPowerSeriesOnBall hasFPowerSeriesAt_F_zero.radius_pos).mono hε.r_pos hε.r_le
  filter_upwards [Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self hε.r_pos)] with x hx
  simpa using (hε.hasSum (by simpa using hx)).unique (hε'.hasSum (by simpa using hx))

private lemma rad_ge_R (hnn : ∀ n : ℕ, 0 ≤ g n) : ENNReal.ofReal R ≤ pF.radius := by
  by_contra hlt
  push Not at hlt
  have hpos := hasFPowerSeriesAt_F_zero.radius_pos
  have hne : pF.radius ≠ ⊤ := ne_top_of_lt (hlt.trans ofReal_lt_top)
  set ρ : ℝ≥0 := pF.radius.toNNReal
  have hρ_eq : (ρ : ℝ≥0∞) = pF.radius := coe_toNNReal hne
  have hρ_pos : (0 : ℝ) < ρ := toNNReal_pos hpos.ne' hne
  have hρ_lt : (ρ : ℝ) < R := by
    rw [← hρ_eq, ← ofReal_coe_nnreal] at hlt; exact (ofReal_lt_ofReal_iff (by norm_num)).mp hlt
  obtain ⟨q, δ_e, hq⟩ := (ψ_an ⟨by linarith [r0_bounds.1], hρ_lt⟩).rexp
  obtain ⟨d, hd0, hdm⟩ := lt_iff_exists_nnreal_btwn.mp (lt_min hpos hq.r_pos)
  have hd_pos : (0 : ℝ) < d := coe_pos.mp hd0
  have hd_lt_ρ : (d : ℝ) < ρ := coe_lt_coe.mp (hρ_eq.symm ▸ lt_of_lt_of_le hdm (min_le_left _ _))
  set x0 : ℝ := ρ - (d : ℝ) / 4 with hx0_def
  set h : ℝ := (d : ℝ) / 2 with hh_def
  have hns : ‖(-(d : ℝ) / 4)‖₊ = d / 4 := by ext; simp
  have hq' : HasFPowerSeriesOnBall F (q.changeOrigin (-(d : ℝ) / 4)) x0 ((d : ℝ≥0∞) - ‖(-(d : ℝ) / 4)‖₊) := by
    have := (hq.mono hd0 (lt_of_lt_of_le hdm (min_le_right _ _)).le).changeOrigin
      (by rw [hns, coe_lt_coe]; change (d : ℝ) / 4 < d; linarith)
    rwa [show (ρ : ℝ) + (-(d : ℝ) / 4) = x0 by linarith [hx0_def]] at this
  have hnx0 : (‖x0‖₊ : ℝ≥0∞) < pF.radius := by
    rw [← hρ_eq, coe_lt_coe, ← NNReal.coe_lt_coe]; simp [abs_of_pos (show 0 < x0 by linarith [hx0_def])]; linarith [hx0_def]
  have hFeq : EqOn F pF.sum (Ioo (-min r0 ρ) ρ) :=
    F_eq_sum (fun x hx => ⟨by linarith [min_le_left r0 ρ, hx.1], hx.2.trans hρ_lt⟩)
      ⟨by linarith [lt_min r0_bounds.1 hρ_pos], hρ_pos⟩ fun x hx => by
        rw [← hρ_eq, ← ofReal_coe_nnreal]; exact (ofReal_lt_ofReal_iff hρ_pos).mpr
          (abs_lt.mpr ⟨by linarith [min_le_right r0 ρ, hx.1], hx.2⟩)
  have hser : q.changeOrigin (-(d : ℝ) / 4) = pF.changeOrigin x0 :=
    HasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hq'.hasFPowerSeriesAt
      (by simpa using ((pF.hasFPowerSeriesOnBall hpos).changeOrigin hnx0).hasFPowerSeriesAt)
      (by filter_upwards [isOpen_Ioo.mem_nhds (show x0 ∈ Ioo (-min r0 ρ) ρ from
            ⟨by linarith [lt_min r0_bounds.1 hρ_pos, hx0_def], by linarith [hx0_def]⟩)] with u hu; exact hFeq hu)
  have hh_mem : h ∈ Metric.eball (0 : ℝ) ((d : ℝ≥0∞) - ‖(-(d : ℝ) / 4)‖₊) := by
    rw [Metric.mem_eball, edist_zero_right, hns, ← ENNReal.coe_sub, Real.enorm_eq_ofReal_abs,
      abs_of_pos (by linarith [hh_def]), ofReal_eq_coe_nnreal (by linarith [hh_def]), coe_lt_coe,
      ← NNReal.coe_lt_coe, NNReal.coe_sub (by change (d : ℝ) / 4 ≤ d; linarith)]
    simp; linarith [hh_def]
  set c : ℕ → ℝ := fun k => (pF.changeOrigin x0 k) (fun _ => 1)
  have hco (k : ℕ) : HasSum (fun l => ((k + l).choose l : ℝ) * g (k + l) * x0 ^ l) (c k) := by
    have hs := ((pF.hasFPowerSeriesOnBall_changeOrigin k hpos).hasSum
      (by rw [Metric.mem_eball, edist_zero_right]; exact hnx0)).summable
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ) ℝ (fun _ => 1)
    simpa only [c, changeOrigin, FormalMultilinearSeries.sum, Function.comp_def, ev,
      ContinuousMultilinearMap.apply_apply, co_term] using hs.hasSum.map ev ev.continuous
  have hsum_c : HasSum (fun k => c k * h ^ k) (F (x0 + h)) := by
    have h1 := hq'.hasSum hh_mem; rw [hser] at h1
    refine h1.congr_fun fun k => ?_
    have : (fun _ : Fin k => h) = fun _ => h • (1 : ℝ) := by funext _; simp
    rw [this, ContinuousMultilinearMap.map_smul_univ]; simp [c, prod_const, mul_comm]
  have hbound (N : ℕ) : ∑ n ∈ range N, g n * (x0 + h) ^ n ≤ F (x0 + h) := by
    have hx0_nn : 0 ≤ x0 := by linarith [hx0_def]
    have hh_nn : 0 ≤ h := by linarith [hh_def]
    calc ∑ n ∈ range N, g n * (x0 + h) ^ n
        = ∑ n ∈ range N, ∑ k ∈ range N,
            if k ≤ n then (n.choose k : ℝ) * g n * x0 ^ (n - k) * h ^ k else 0 :=
          sum_congr rfl fun n hn => by
            rw [add_comm x0 h, add_pow, mul_sum, ← sum_filter,
              show (range N).filter (· ≤ n) = range (n + 1) by
                ext k; simp only [mem_filter, Finset.mem_range] at *; omega]
            exact sum_congr rfl fun _ _ => by ring
      _ = ∑ k ∈ range N, (∑ n ∈ Finset.Ico k N, (n.choose k : ℝ) * g n * x0 ^ (n - k)) * h ^ k := by
          rw [sum_comm]; refine sum_congr rfl fun k _ => ?_
          rw [sum_mul, ← sum_filter, show (range N).filter (k ≤ ·) = Finset.Ico k N by ext; simp; omega]
      _ ≤ ∑ k ∈ range N, c k * h ^ k := sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (by
            rw [sum_Ico_eq_sum_range]
            simpa only [Nat.add_sub_cancel_left, ← Nat.choose_symm_add] using
              sum_le_hasSum (range (N - k)) (fun l _ => by positivity [hnn (k + l)]) (hco k)) (by positivity)
      _ ≤ F (x0 + h) := sum_le_hasSum _ (fun k _ => mul_nonneg ((hco k).nonneg fun l => by positivity [hnn (k + l)]) (by positivity)) hsum_c
  have hsx : Summable fun n : ℕ => ‖pF n‖ * (x0 + h) ^ n := by
    simpa only [pF, ofScalars_norm, norm_of_nonneg (hnn _)] using
      summable_of_sum_range_le (fun n => by positivity [hnn n, show 0 ≤ x0 + h by linarith [hx0_def, hh_def]]) hbound
  let r_nn : ℝ≥0 := ⟨x0 + h, by linarith [hx0_def, hh_def]⟩
  have hle : r_nn ≤ ρ := coe_le_coe.mp (hρ_eq.symm ▸ pF.le_radius_of_summable (r := r_nn) hsx)
  have : x0 + h ≤ ρ := hle
  linarith [hx0_def, hh_def]

private lemma not_all_nonneg_g : ¬ ∀ n : ℕ, 0 ≤ g n := by
  intro hnn
  have hrad := rad_ge_R hnn
  have hball : ∀ x ∈ Ioo (-R) R, ENNReal.ofReal |x| < pF.radius := fun x hx =>
    lt_of_lt_of_le ((ofReal_lt_ofReal_iff (by norm_num)).mpr (abs_lt.mpr hx)) hrad
  set S : ℝ → ℝ := pF.sum
  have hS_an : AnalyticAt ℝ S (φ (-1)) := by
    rw [φ_neg1]; exact pF.analyticOnNhd (-r0) (by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_ofReal_abs]
      exact hball (-r0) ⟨by linarith [r0_bounds.2], by linarith [r0_bounds.1, r0_bounds.2]⟩)
  have hFeq : EqOn F S (Ioo (-r0) R) :=
    F_eq_sum subset_rfl zero_mem fun x hx => hball x ⟨by linarith [r0_bounds.2, hx.1], hx.2⟩
  have hSφ_eq : EqOn (S ∘ φ) exp (Ioo (-1) 0) := fun y hy => by
    have hφ : φ y ∈ Ioo (-r0) R :=
      ⟨φ_neg1 ▸ φ_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy.1.le) hy.1,
        lt_trans (φ_zero ▸ φ_mono (mem_Ici.mpr hy.1.le) (mem_Ici.mpr (by norm_num)) hy.2) (by norm_num)⟩
    show S (φ y) = exp y; rw [← hFeq hφ]; simp [F, ψ_φ hy.1 hφ]
  have hmem : Ioo (-1 : ℝ) 0 ∈ 𝓝[>] (-1 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  have hval : (S ∘ φ) (-1) = exp (-1) := tendsto_nhds_unique
    ((hS_an.continuousAt.comp (φ_deriv (-1)).continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
    ((Real.continuous_exp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_of_mem hmem fun y hy => (hSφ_eq hy).symm))
  have hd1 := (hS_an.differentiableAt.hasDerivAt.comp (-1) (φ_deriv (-1))).hasDerivWithinAt (s := Ioi (-1))
  have hd2 := ((hasDerivAt_exp (-1)).hasDerivWithinAt (s := Ioi (-1))).congr_of_eventuallyEq
    (eventually_of_mem hmem hSφ_eq) hval
  have h0 := (hd1.derivWithin (uniqueDiffWithinAt_Ioi (-1))).symm.trans (hd2.derivWithin (uniqueDiffWithinAt_Ioi (-1)))
  simp only [add_neg_cancel, zero_mul, mul_zero] at h0
  exact (exp_pos (-1)).ne h0

end
end OMA.P_oeis_a281186

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a281186.main) := by
  intro hmain
  obtain ⟨h0, hEq⟩ := OMA.P_oeis_a281186.fps_F_solves
  exact OMA.P_oeis_a281186.not_all_nonneg_g ((hmain ((8 : ℝ) / 3) _ h0 hEq).mpr le_rfl)
