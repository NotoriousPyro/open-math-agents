import OMAStatements.S_mo_220164

open Complex Set Metric Filter MeasureTheory OMA.S_mo_220164 intervalIntegral
open scoped Topology

noncomputable section

private abbrev D : Set ℂ := ball 0 1
private abbrev Dc : Set ℂ := closedBall 0 1
private abbrev rt (a : ℂ) : ℂ := a ^ (2⁻¹ : ℂ)

private lemma mD {z : ℂ} : z ∈ D ↔ ‖z‖ < 1 := mem_ball_zero_iff
private lemma mDc {z : ℂ} {r : ℝ} : z ∈ closedBall 0 r ↔ ‖z‖ ≤ r := mem_closedBall_zero_iff

private lemma rt_cont {α : Type*} [TopologicalSpace α] {f : α → ℂ} {a : α}
    (hf : ContinuousAt f a) (h : 0 ≤ (f a).re) : ContinuousAt (fun x => rt (f x)) a :=
  (continuousAt_cpow_const_of_re_pos (Or.inl h) (by norm_num)).comp_of_eq hf rfl

private lemma rt_sq (a : ℂ) : rt a ^ 2 = a := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [pow_two, ← cpow_add _ _ ha]; norm_num

private lemma sec_of_sq {a : ℂ} (ha : 0 ≤ a.re) (h : 0 < (a ^ 2).re) : |a.im| < a.re := by
  rw [pow_two, mul_re] at h; exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

private lemma rt_sec {a : ℂ} (h : 0 < a.re) : |(rt a).im| < (rt a).re :=
  sec_of_sq (by rw [cpow_inv_two_re]; positivity) (by rwa [rt_sq])

private lemma mul_re_pos {a b : ℂ} (ha : |a.im| < a.re) (hb : |b.im| < b.re) : 0 < (a * b).re := by
  rw [mul_re]; nlinarith [abs_lt.mp ha, abs_lt.mp hb]

private lemma inv_sec {a : ℂ} (ha : |a.im| < a.re) : |a⁻¹.im| < a⁻¹.re := by
  rw [inv_im, inv_re, abs_div, abs_neg, abs_of_nonneg (normSq_nonneg _)]
  exact div_lt_div_of_pos_right ha (normSq_pos.mpr fun h => by simp [h] at ha)

private lemma re_one_sub {a : ℂ} (ha : ‖a‖ < 1) : 0 < (1 - a).re := by
  simp; linarith [re_le_norm a]

private lemma inv_rt_half {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    (1 / 2 : ℝ) ≤ (rt (1 - u) * rt (1 - v))⁻¹.re := by
  have h2 {x : ℂ} (hx : ‖x‖ < 1) : (1 / 2 : ℝ) < ((rt (1 - x))⁻¹ ^ 2).re := by
    rw [inv_pow, rt_sq, inv_re, lt_div_iff₀ (normSq_pos.mpr fun e => by simp [← sub_eq_zero.mp e] at hx)]
    have hs : normSq x < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg x]
    rw [normSq_apply] at hs ⊢; simp; linarith
  set a := (rt (1 - u))⁻¹; set b := (rt (1 - v))⁻¹
  have hp : 0 < (a * b).re := mul_re_pos (inv_sec (rt_sec (re_one_sub hu))) (inv_sec (rt_sec (re_one_sub hv)))
  have hsq : (a ^ 2).re * (b ^ 2).re ≤ (a * b).re ^ 2 := by
    simp only [pow_two, mul_re]; nlinarith [sq_nonneg (a.re * b.im - a.im * b.re)]
  rw [mul_inv_rev, mul_comm]; nlinarith [h2 hu, h2 hv]

private lemma rt_ratio_sec {a : ℂ} (ha : 0 < (1 - a).re) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |(rt (1 - a) / rt (1 - (t : ℂ) ^ 2 * a)).im| < (rt (1 - a) / rt (1 - (t : ℂ) ^ 2 * a)).re := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0; · simpa using rt_sec ha
  have ha' : 0 < 1 - a.re := by simpa using ha
  have hq : 0 < t ^ 2 ∧ t ^ 2 ≤ 1 := ⟨sq_pos_of_pos ht0, by nlinarith [ht.2]⟩
  have hqa : 0 < (1 - (t : ℂ) ^ 2 * a).re := by simp [← ofReal_pow]; nlinarith [hq.1, hq.2]
  refine sec_of_sq (by rw [div_eq_mul_inv]; exact (mul_re_pos (rt_sec ha) (inv_sec (rt_sec hqa))).le) ?_
  rw [div_pow, rt_sq, rt_sq, div_re, ← add_div]
  refine div_pos ?_ (normSq_pos.mpr fun e => by simp [e] at hqa)
  simp [← ofReal_pow]; nlinarith [hq.1, hq.2, sq_nonneg a.im, sq_pos_of_pos ha']

private lemma reflect_deriv {f d : ℝ → ℂ} {c : ℂ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hd : ContinuousOn d (Icc (-1) 1))
    (h : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (d x) x)
    (hc1 : c * f 1 = f 1) (hcd : -(c * d 1) = d 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 2) :
    HasDerivAt (fun t => if t ≤ 1 then f t else c * f (2 - t))
      (if x ≤ 1 then d x else -(c * d (2 - x))) x := by
  let g t := if t ≤ 1 then f t else c * f (2 - t)
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · rw [if_pos hlt.le]
    exact (h x ⟨by linarith [hx.1], hlt⟩).congr_of_eventuallyEq
      ((eventually_lt_nhds hlt).mono fun _ ht => if_pos ht.le)
  · rw [if_pos le_rfl]
    have hnear : Ioo (-1 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
    have sub : Ioo (-1 : ℝ) 1 ⊆ Icc (-1) 1 := Ioo_subset_Icc_self
    have hleft : HasDerivWithinAt f (d 1) (Iic 1) 1 :=
      hasDerivWithinAt_Iic_of_tendsto_deriv (fun t ht => (h t ht).differentiableAt.differentiableWithinAt)
        ((hf 1 (by norm_num)).mono sub) hnear
        (((hd 1 (by norm_num)).tendsto.mono_left (nhdsWithin_le_iff.mpr (mem_of_superset hnear sub))).congr'
          (by filter_upwards [hnear] with t ht using (h t ht).deriv.symm))
    have hl : HasDerivWithinAt g (d 1) (Iic 1) 1 := hleft.congr (fun _ ht => if_pos ht) (if_pos le_rfl)
    have hr := (hleft.const_mul c).scomp_of_eq 1 ((hasDerivAt_id (1 : ℝ)).const_sub 2).hasDerivWithinAt
      (fun t (ht : 1 ≤ t) => show 2 - t ≤ 1 by linarith) (by norm_num)
    simp only [neg_smul, one_smul, hcd] at hr
    have h1 : g 1 = c * f (2 - 1) := by norm_num [g, hc1]
    have hr' : HasDerivWithinAt g (d 1) (Ici 1) 1 :=
      hr.congr (fun t (ht : 1 ≤ t) => (eq_or_lt_of_le ht).elim (· ▸ h1) (fun e => if_neg (not_le_of_gt e))) h1
    have hh := hl.union hr'; rw [Iic_union_Ici] at hh; exact hasDerivWithinAt_univ.mp hh
  · rw [if_neg (not_le_of_gt hgt)]
    have hd' := ((h (2 - x) ⟨by linarith [hx.2], by linarith⟩).scomp x
      ((hasDerivAt_id x).const_sub 2)).const_mul c
    simp only [neg_smul, one_smul, mul_neg] at hd'
    exact hd'.congr_of_eventuallyEq ((eventually_gt_nhds hgt).mono fun _ ht => if_neg (not_le_of_gt ht))

theorem OMA.solution : type_of% @OMA.S_mo_220164.main := by
  intro k hk hk₁ hk₂
  let rad z := rt (1 - z ^ 2) * rt (1 - k ^ 2 * z ^ 2)
  let acc z := -(1 + k ^ 2) * z + 2 * k ^ 2 * z ^ 3
  have rad_sq z : rad z ^ 2 = (1 - z ^ 2) * (1 - k ^ 2 * z ^ 2) := by simp [rad, mul_pow]
  have nsq {z} (hz : z ∈ D) : ‖z ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg z, mD.mp hz]
  have nksq {z} (hz : z ∈ D) : ‖k ^ 2 * z ^ 2‖ < 1 := by
    rw [← mul_pow]; exact nsq (mD.mpr (by rw [norm_mul]; nlinarith [norm_nonneg z, mD.mp hz]))
  have rad_re {z} (hz : z ∈ D) : 0 < (rad z).re :=
    mul_re_pos (rt_sec (re_one_sub (nsq hz))) (rt_sec (re_one_sub (nksq hz)))
  have rad_ne {z} (hz : z ∈ D) : rad z ≠ 0 := fun h => by simpa [h] using rad_re hz
  have rad_cont : ContinuousOn rad Dc := by
    have aux (c : ℂ) (hc : ‖c‖ ≤ 1) : ContinuousOn (fun w : ℂ => rt (1 - c ^ 2 * w ^ 2)) Dc := fun z hz => by
      have hcz : ‖c * z‖ ≤ 1 := by rw [norm_mul]; nlinarith [norm_nonneg z, mDc.mp hz]
      have hre : 0 ≤ (1 - c ^ 2 * z ^ 2).re := by
        have := re_le_norm ((c * z) ^ 2); rw [norm_pow] at this; rw [← mul_pow]; simp; nlinarith [norm_nonneg (c * z)]
      apply ContinuousAt.continuousWithinAt; exact rt_cont (by fun_prop) hre
    exact (by simpa using aux 1 (by simp) : ContinuousOn (fun w : ℂ => rt (1 - w ^ 2)) Dc).mul (aux k hk)
  have deriv_rad {z} (hz : z ∈ D) : HasDerivAt rad (acc z / rad z) z := by
    have d0 := (hasDerivAt_id z).pow 2
    have d1 := d0.const_sub 1; have d2 := (d0.const_mul (k ^ 2)).const_sub 1
    have hr : DifferentiableAt ℂ rad z :=
      (d1.differentiableAt.cpow_const (Or.inl (re_one_sub (nsq hz)))).mul
      (d2.differentiableAt.cpow_const (Or.inl (re_one_sub (nksq hz))))
    have hd := ((hr.hasDerivAt.pow 2).congr_of_eventuallyEq (.of_forall fun w => (rad_sq w).symm)).unique
      (show HasDerivAt (fun w => (1 - w ^ 2) * (1 - k ^ 2 * w ^ 2)) (2 * acc z) z from
        (d1.fun_mul d2).congr_deriv (by norm_num [acc]; ring))
    exact hr.hasDerivAt.congr_deriv ((eq_div_iff (rad_ne hz)).mpr (by norm_num at hd; linear_combination hd / 2))
  have hradD : DifferentiableOn ℂ (fun z => (rad z)⁻¹) D :=
    fun z hz => ((deriv_rad hz).inv (rad_ne hz)).differentiableAt.differentiableWithinAt
  obtain ⟨F, hF0, hF⟩ := hradD.isExactOn_ball.with_val_at 0 0
  have hFD : DifferentiableOn ℂ F D := fun w hw => (hF w hw).differentiableAt.differentiableWithinAt
  have h01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  let ch (a b : ℂ) (t : ℝ) := (t : ℂ) * (b - a) + a
  have ch_mem {a b} (ha : a ∈ D) (hb : b ∈ D) {t : ℝ} (ht : t ∈ Icc 0 1) : ch a b t ∈ D := by
    simpa [ch, AffineMap.lineMap_apply, Complex.real_smul] using
      (convex_ball (0 : ℂ) 1).segment_subset ha hb (lineMap_mem_segment ℝ a b ht)
  have ch_cont {a b} (ha : a ∈ D) (hb : b ∈ D) : ContinuousOn (fun t => (rad (ch a b t))⁻¹) (Icc 0 1) :=
    hradD.continuousOn.comp (by fun_prop) (fun t ht => ch_mem ha hb ht)
  have ch_eq {a b} (ha : a ∈ D) (hb : b ∈ D) : F b - F a = (b - a) * ∫ t in (0 : ℝ)..1, (rad (ch a b t))⁻¹ := by
    have hder (t : ℝ) (ht : t ∈ uIcc 0 1) : HasDerivAt (fun t => F (ch a b t)) ((b - a) * (rad (ch a b t))⁻¹) t := by
      rw [h01] at ht
      exact (((hF _ (ch_mem ha hb ht)).comp (t : ℂ)
        (((hasDerivAt_id (t : ℂ)).mul_const (b - a)).add_const a)).comp_ofReal).congr_deriv (by ring)
    simpa [ch, intervalIntegral.integral_const_mul] using
      (integral_eq_sub_of_hasDerivAt hder ((continuousOn_const.mul (ch_cont ha hb)).intervalIntegrable_of_Icc zero_le_one)).symm
  have expands {a b} (ha : a ∈ D) (hb : b ∈ D) : ‖b - a‖ ≤ 2 * ‖F b - F a‖ := by
    have hc := ch_cont ha hb
    have hle : (1 / 2 : ℝ) ≤ RCLike.re (∫ t in (0 : ℝ)..1, (rad (ch a b t))⁻¹) := by
      rw [← intervalIntegral_re (hc.intervalIntegrable_of_Icc zero_le_one)]
      simpa using integral_mono_on (μ := volume) zero_le_one (continuous_const.intervalIntegrable 0 1)
        ((continuous_re.comp_continuousOn hc).intervalIntegrable_of_Icc zero_le_one)
        (fun t ht => inv_rt_half (nsq (ch_mem ha hb ht)) (nksq (ch_mem ha hb ht)))
    rw [ch_eq ha hb, norm_mul]; nlinarith [hle.trans (re_le_norm _), norm_nonneg (b - a)]
  have hFinj : InjOn F D := fun a ha b hb hab => by
    have := expands ha hb; simp [hab, sub_eq_zero] at this; exact this.symm
  have h0D : (0 : ℂ) ∈ D := by simp
  have zch {z} (hz : z ∈ D) : F z = z * ∫ t in (0 : ℝ)..1, (rad ((t : ℂ) * z))⁻¹ := by
    simpa [hF0, ch] using ch_eq h0D hz
  have hstrict {z} (hz : z ∈ D) : HasStrictDerivAt F (rad z)⁻¹ z := by
    rw [← (hF z hz).deriv]; exact (hFD.analyticOnNhd isOpen_ball z hz).hasStrictDerivAt
  let lift (y : ℂ) (x : ℝ) := Function.invFunOn F D ((x : ℂ) * y)
  have lift_eq {z y} (hz : z ∈ D) {x : ℝ} (h : F z = (x : ℂ) * y) : lift y x = z := by
    dsimp only [lift]; rw [← h]; exact hFinj.leftInvOn_invFunOn hz
  have lift_deriv {z y} (hz : z ∈ D) {x : ℝ} (h : F z = (x : ℂ) * y) : HasDerivAt (lift y) (y * rad z) x := by
    have hinv := (hstrict hz).to_local_left_inverse (inv_ne_zero (rad_ne hz))
      ((isOpen_ball.eventually_mem hz).mono fun _ hw => hFinj.leftInvOn_invFunOn hw)
    rw [inv_inv, h] at hinv
    have hh := (hinv.hasDerivAt.comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).mul_const y)).comp_ofReal
    rw [one_mul, mul_comm] at hh; exact hh
  have radial_lift {b} (hb : b ∈ D) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ∃ z ∈ D, F z = (x : ℂ) * F b := by
    rcases eq_or_lt_of_le hx.1 with rfl | hx0; · exact ⟨0, h0D, by simp [hF0]⟩
    by_cases hy : F b = 0; · exact ⟨0, h0D, by simp [hy, hF0]⟩
    let B := closedBall (0 : ℂ) ‖b‖
    have hB : B ⊆ D := fun w hw => mD.mpr ((mDc.mp hw).trans_lt (mD.mp hb))
    have hBc : IsClosed (F '' B) := ((isCompact_closedBall _ _).image_of_continuousOn (hFD.continuousOn.mono hB)).isClosed
    obtain ⟨a, ⟨ha', z, hz, he⟩, hmin⟩ :=
      (isCompact_Icc.inter_right (hBc.preimage (by fun_prop : Continuous fun t : ℝ => (t : ℂ) * F b))).exists_isMinOn
        ⟨1, ⟨hx.2, le_rfl⟩, b, mDc.mpr le_rfl, by simp⟩ continuous_id.continuousOn
    have hz' := hB hz; dsimp only at he
    suffices a = x by exact ⟨z, hz', by simpa [this] using he⟩
    by_contra hne
    have hxa : x < a := ha'.1.lt_of_ne' hne
    have hapos : 0 < a := hx0.trans hxa
    have hzne : z ≠ 0 := by rintro rfl; exact mul_ne_zero (ofReal_ne_zero.mpr hapos.ne') hy (he.symm.trans hF0)
    let J := ∫ t in (0 : ℝ)..1, rad z / rad ((t : ℂ) * z)
    have hJ : 0 < J.re := by
      have hpos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (rad z / rad ((t : ℂ) * z)).re := by
        simp only [rad, mul_pow, mul_div_mul_comm, mul_left_comm (k ^ 2)]
        exact mul_re_pos (rt_ratio_sec (re_one_sub (nsq hz')) ht) (rt_ratio_sec (re_one_sub (nksq hz')) ht)
      have hc : ContinuousOn (fun t : ℝ => rad z / rad ((t : ℂ) * z)) (Icc 0 1) := by
        simp_rw [div_eq_mul_inv]; exact continuousOn_const.mul (by simpa [ch] using ch_cont h0D hz')
      change 0 < RCLike.re J
      rw [← intervalIntegral_re (hc.intervalIntegrable_of_Icc zero_le_one)]
      exact integral_pos zero_lt_one (continuous_re.comp_continuousOn hc)
        (fun t ht => (hpos ⟨ht.1.le, ht.2⟩).le) ⟨0, by norm_num, hpos (by norm_num)⟩
    let g := lift (F b); let c := F b * rad z
    have hga : g a = z := lift_eq hz' he
    have hJe : (a : ℂ) * c = z * J := by
      rw [← mul_assoc, ← he, zch hz']; simp [J, div_eq_mul_inv, intervalIntegral.integral_const_mul]; ring
    have hld : HasDerivAt g c a := lift_deriv hz' he
    have hfd : HasDerivAt (fun t => normSq (g t)) (2 * (starRingEnd ℂ z * c).re) a := by
      have hr := reCLM.hasFDerivAt.comp_hasDerivAt a hld
      have hi := imCLM.hasFDerivAt.comp_hasDerivAt a hld
      exact ((hr.fun_mul hr).add (hi.fun_mul hi)).congr_deriv (by simp [hga, mul_re]; ring)
    have hdpos : 0 < 2 * (starRingEnd ℂ z * c).re := by
      have hprod := congrArg Complex.re (show (a : ℂ) * (starRingEnd ℂ z * c) = ((‖z‖ ^ 2 : ℝ) : ℂ) * J by
        rw [← mul_left_comm, hJe, ← mul_assoc, conj_mul', ofReal_pow])
      simp only [re_ofReal_mul] at hprod
      nlinarith [mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hzne)) hJ]
    have hp : ∀ᶠ t in 𝓝[<] a, 0 < slope (fun t => normSq (g t)) a t :=
      (hasDerivAt_iff_tendsto_slope_left_right.mp hfd).1.eventually (eventually_gt_nhds hdpos)
    have him : ∀ᶠ t in 𝓝[<] a, g t ∈ D ∧ F (g t) = (t : ℂ) * F b := by
      have hopen : F '' D ∈ 𝓝 ((a : ℂ) * F b) := by
        rw [← he, ← (hstrict hz').map_nhds_eq (inv_ne_zero (rad_ne hz'))]
        exact image_mem_map (isOpen_ball.mem_nhds hz')
      exact (((by fun_prop : ContinuousAt (fun t : ℝ => (t : ℂ) * F b) a).tendsto.eventually hopen).mono
        fun _ => Function.invFunOn_pos).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ht, hsl, _, hFt⟩ := ((show ∀ᶠ t in 𝓝[<] a, t ∈ Ioo x a from Ioo_mem_nhdsLT hxa).and (hp.and him)).exists
    have hlt : ‖g t‖ ^ 2 < ‖z‖ ^ 2 := by simpa only [hga, normSq_eq_norm_sq] using (slope_pos_iff_gt ht.2).mp hsl
    exact not_le_of_gt ht.2 (hmin ⟨⟨ht.1.le, ht.2.le.trans ha'.2⟩,
      ⟨g t, mDc.mpr (by have := mDc.mp hz; nlinarith [norm_nonneg (g t), norm_nonneg z]), hFt⟩⟩)
  have sym_lift {b} (hb : b ∈ D) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : ∃ z ∈ D, F z = (x : ℂ) * F b := by
    rcases le_total 0 x with h | h
    · exact radial_lift hb ⟨h, hx.2⟩
    · obtain ⟨z, hz, he⟩ := radial_lift hb (x := -x) ⟨neg_nonneg.mpr h, by linarith [hx.1]⟩
      refine ⟨-z, by simpa using hz, ?_⟩
      rw [show F (-z) = -F z by rw [zch hz, zch (by simpa using hz)]; simp [rad], he]; simp
  have rmem {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : (r : ℂ) ∈ D := by simpa [mD, abs_of_nonneg h0] using h1
  let K := ellK k
  let r (n : ℕ) : ℝ := 1 - ((n : ℝ) + 1)⁻¹
  have hr (n : ℕ) : 0 ≤ r n ∧ r n < 1 :=
    ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ (by simp)), sub_lt_self 1 (by positivity)⟩
  have hrT : Tendsto r atTop (𝓝 (1 : ℝ)) := by
    simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  let A n := F (r n : ℂ)
  have hA : Tendsto A atTop (𝓝 K) := by
    have hk2re : (k ^ 2).re < 1 := by
      by_contra! h
      have hsq : normSq (k ^ 2) ≤ 1 := by
        rw [normSq_eq_norm_sq, norm_pow, ← pow_mul]; exact pow_le_one₀ (norm_nonneg k) hk
      rw [normSq_apply] at hsq
      exact absurd (sq_eq_one_iff.mp (Complex.ext (by simp; nlinarith) (by simp; nlinarith))) (by tauto)
    have h2pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (1 - k ^ 2 * (t : ℂ) ^ 2).re := by
      rcases eq_or_lt_of_le ht.1 with rfl | h0; · simp
      · simp [← ofReal_pow]; nlinarith [ht.2, sq_pos_of_pos h0]
    have hreal : IntervalIntegrable (fun t : ℝ => Real.sqrt (1 - t ^ 2)⁻¹) volume 0 1 :=
      Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv.mono_set
        (by rw [h01, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_left (by norm_num))
    have hcx : IntervalIntegrable (fun t : ℝ => (Real.sqrt (1 - t ^ 2)⁻¹ : ℂ)) volume 0 1 :=
      ⟨ofRealCLM.integrable_comp hreal.1, ofRealCLM.integrable_comp hreal.2⟩
    have hc2 : ContinuousOn (fun t : ℝ => (rt (1 - k ^ 2 * (t : ℂ) ^ 2))⁻¹) (uIcc 0 1) := by
      rw [h01]; intro t ht
      have hp := h2pos ht
      apply ContinuousAt.continuousWithinAt; refine ContinuousAt.inv₀ (rt_cont (by fun_prop) hp.le) ?_
      exact fun e => by have := (abs_nonneg _).trans_lt (rt_sec hp); simp [e] at this
    have hg : IntervalIntegrable (fun t : ℝ => (rad (t : ℂ))⁻¹) volume 0 1 := by
      refine (hcx.mul_continuousOn hc2).congr ?_
      rw [uIoc_of_le zero_le_one]; intro t ht
      have hrt : rt (1 - (t : ℂ) ^ 2) = (Real.sqrt (1 - t ^ 2) : ℂ) := by
        rw [show 1 - (t : ℂ) ^ 2 = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; rfl,
          Real.sqrt_eq_rpow, ofReal_cpow (by nlinarith [ht.1, ht.2]), one_div]; push_cast; rfl
      change _ = (rad (t : ℂ))⁻¹; dsimp only [rad]; rw [hrt, Real.sqrt_inv, ofReal_inv, mul_inv_rev, mul_comm]
    have hKeq : K = ∫ t in (0 : ℝ)..1, (rad (t : ℂ))⁻¹ := by
      refine integral_congr fun t ht => ?_
      rw [h01] at ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · simp [rad]
      · have hs := sq_cpow_two_inv (rad_re (rmem ht.1 hlt)); rw [rad_sq] at hs
        simpa [one_div] using congrArg Inv.inv hs
    have hAeq (n : ℕ) : ∫ t in (0 : ℝ)..r n, (rad (t : ℂ))⁻¹ = A n := by
      have hder (t : ℝ) (ht : t ∈ uIcc 0 (r n)) : HasDerivAt (fun u : ℝ => F (u : ℂ)) (rad (t : ℂ))⁻¹ t := by
        rw [uIcc_of_le (hr n).1] at ht; exact (hF _ (rmem ht.1 (ht.2.trans_lt (hr n).2))).comp_ofReal
      simpa [hF0, A] using integral_eq_sub_of_hasDerivAt hder
        (hg.mono_set (by rw [uIcc_of_le (hr n).1, h01]; exact Icc_subset_Icc_right (hr n).2.le))
    have hprim : ContinuousWithinAt (fun x : ℝ => ∫ t in (0 : ℝ)..x, (rad (t : ℂ))⁻¹) (Icc 0 1) 1 :=
      continuousWithinAt_primitive (by simp) (by simpa using hg)
    rw [hKeq]
    simpa only [Function.comp_def, hAeq] using hprim.tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hrT, .of_forall fun n => ⟨(hr n).1, (hr n).2.le⟩⟩)
  let w n := lift (A n); let vn n x := A n * rad (w n x); let an n x := A n ^ 2 * acc (w n x); let S := Icc (-1 : ℝ) 1
  have him n x (hx : x ∈ S) : w n x ∈ D ∧ F (w n x) = (x : ℂ) * A n :=
    Function.invFunOn_pos (sym_lift (rmem (hr n).1 (hr n).2) hx)
  have hdn n x (hx : x ∈ S) : HasDerivAt (w n) (vn n x) x ∧ HasDerivAt (vn n) (an n x) x := by
    have hd1 := lift_deriv (him n x hx).1 (him n x hx).2
    refine ⟨hd1, (((deriv_rad (him n x hx).1).scomp x hd1).const_mul (A n)).congr_deriv ?_⟩
    have := rad_ne (him n x hx).1; simp only [smul_eq_mul, an]; field_simp
  have hwd n x (hx : x ∈ S) : w n x ∈ Dc := mDc.mpr (mD.mp (him n x hx).1).le
  have huc : UniformCauchySeqOn w atTop S := by
    rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hA.cauchySeq (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    have hex := expands (him n x hx).1 (him m x hx).1
    rw [(him n x hx).2, (him m x hx).2, ← mul_sub, norm_mul] at hex
    have hx1 : ‖(x : ℂ)‖ ≤ 1 := by simpa [S, abs_le] using hx
    have hmn := hN m hm n hn; simp only [dist_eq_norm] at hmn ⊢; nlinarith [norm_nonneg (A m - A n)]
  let s x := limUnder atTop (fun n => w n x)
  have hst x (hx : x ∈ S) : Tendsto (fun n => w n x) atTop (𝓝 (s x)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (huc.cauchySeq hx))
  have hsu : TendstoUniformlyOn w s atTop S := huc.tendstoUniformlyOn_of_tendsto hst
  have hsd : MapsTo s S Dc := fun x hx =>
    isClosed_closedBall.mem_of_tendsto (hst x hx) (.of_forall fun n => hwd n x hx)
  have unif_pair {G : ℂ × ℂ → ℂ} (hG : ContinuousOn G (closedBall K 1 ×ˢ Dc)) :
      TendstoUniformlyOn (fun n x => G (A n, w n x)) (fun x => G (K, s x)) atTop S := by
    apply UniformContinuousOn.comp_tendstoUniformlyOn_eventually _ _
      (((isCompact_closedBall K 1).prod (isCompact_closedBall 0 1)).uniformContinuousOn_of_continuous hG)
    · rw [Metric.tendstoUniformlyOn_iff] at hsu ⊢; intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp hA ε hε, hsu ε hε] with n hn hn' x hx
      exact max_lt (by simpa [dist_comm] using hn) (hn' x hx)
    · filter_upwards [hA.eventually (closedBall_mem_nhds K zero_lt_one)] with n hn x hx using ⟨hn, hwd n x hx⟩
    · exact fun x hx => ⟨mem_closedBall_self zero_le_one, hsd hx⟩
  let v x := K * rad (s x); let B x := K ^ 2 * acc (s x)
  have hvu : TendstoUniformlyOn vn v atTop S :=
    unif_pair (continuous_fst.continuousOn.mul (rad_cont.comp continuous_snd.continuousOn (fun _ hp => hp.2)))
  have hau : TendstoUniformlyOn an B atTop S := unif_pair (G := fun p => p.1 ^ 2 * acc p.2) (by fun_prop)
  have hsC : ContinuousOn s S := hsu.continuousOn (.of_forall fun n x hx => (hdn n x hx).1.continuousAt.continuousWithinAt)
  have hvC : ContinuousOn v S := continuousOn_const.mul (rad_cont.comp hsC hsd)
  have hs0 : s 0 = 0 := tendsto_nhds_unique (hst 0 (by norm_num [S]))
    (by simp only [show ∀ n, w n 0 = 0 from fun n => lift_eq h0D (by simp [hF0])]; exact tendsto_const_nhds)
  have hs1 : s 1 = 1 := tendsto_nhds_unique (hst 1 (by norm_num [S]))
    (by simpa only [show ∀ n, w n 1 = (r n : ℂ) from fun n => lift_eq (rmem (hr n).1 (hr n).2) (by simp [A]),
          ofReal_one, Function.comp_def] using (continuous_ofReal.tendsto 1).comp hrT)
  have hv1 : v 1 = 0 := by simp [v, hs1, rad]
  have limD {fn gn : ℕ → ℝ → ℂ} {f g : ℝ → ℂ} (hg : TendstoUniformlyOn gn g atTop S)
      (hd : ∀ n x, x ∈ S → HasDerivAt (fn n) (gn n x) x) (hf : ∀ x ∈ S, Tendsto (fn · x) atTop (𝓝 (f x))) :
      ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (g x) x := fun x hx =>
    have sub : Ioo (-1 : ℝ) 1 ⊆ S := Ioo_subset_Icc_self
    hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (hg.mono sub)
      (.of_forall fun n t ht => hd n t (sub ht)) (fun t ht => hf t (sub ht)) hx
  let W x := if x ≤ 1 then s x else s (2 - x); let V x := if x ≤ 1 then v x else -v (2 - x)
  refine ⟨W, V, ⟨by simp [W, hs0], by simp [V, v, hs0, rad, K], fun x hx => ⟨?_, ?_⟩⟩, fun x hx => ?_⟩
  · simpa [W, V] using reflect_deriv (c := 1) hsC hvC (limD hvu (fun n t ht => (hdn n t ht).1) hst) (by simp) (by simp [hv1]) hx
  · have h2 := reflect_deriv (c := -1) hvC ((by fun_prop : Continuous fun z => K ^ 2 * acc z).comp_continuousOn hsC)
      (limD hau (fun n t ht => (hdn n t ht).2) fun _ ht => hvu.tendsto_at ht) (by simp [hv1]) (by simp) hx
    by_cases h : x ≤ 1 <;> simpa [V, W, B, acc, h] using h2
  · rw [show W 1 = 1 by simp [W, hs1], norm_one]
    by_cases h : x ≤ 1 <;> simpa [W, h] using mDc.mp (hsd ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩)
