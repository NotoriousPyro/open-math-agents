import OMAStatements.S_mo_54557

open OMA.S_mo_54557 MeasureTheory Filter Topology Set
open ENNReal (ofReal ofReal_mul ofReal_le_ofReal ofReal_lt_top toReal_ofReal)
open scoped ContDiff ENNReal

private lemma setIntegral_pos_of_Icc {g : ℝ → ℝ} (hg : Continuous g) (hi : Integrable g)
    {s : Set ℝ} (hs : MeasurableSet s) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ s) (hpos : ∀ x ∈ s, 0 < g x) :
    0 < ∫ x in s, g x := by
  have h1 : 0 < ∫ x in a..b, g x :=
    intervalIntegral.integral_pos hab hg.continuousOn
      (fun x hx => (hpos x (hsub (Ioc_subset_Icc_self hx))).le)
      ⟨a, left_mem_Icc.2 hab.le, hpos a (hsub (left_mem_Icc.2 hab.le))⟩
  rw [intervalIntegral.integral_of_le hab.le] at h1
  exact h1.trans_le (setIntegral_mono_set hi.integrableOn
    ((ae_restrict_iff' hs).2 (ae_of_all _ fun x hx => (hpos x hx).le))
    (Ioc_subset_Icc_self.trans hsub).eventuallyLE)

theorem OMA.solution : type_of% @OMA.S_mo_54557.main := by
  intro H h hHc hH1 hhs hhp hAint
  set π := probMeasure H
  set ρ : ℝ → ℝ := fun x => Real.exp (-H x)
  set Φ := centeredAntideriv H h
  set V : ℝ → ℝ := fun x => ∫ t in Ioi x, Φ t * ρ t
  set w₀ := optimalWeight H h
  have : IsProbabilityMeasure π := ⟨by simp [π, probMeasure, withDensity_apply, hH1]⟩
  have hρc : Continuous ρ := Real.continuous_exp.comp hHc.neg
  have hρp : ∀ x, 0 < ρ x := fun _ => Real.exp_pos _
  have hhc : Continuous h := hhs.continuous
  have hΦd : ∀ x, HasDerivAt Φ (h x) x := fun x =>
    (intervalIntegral.integral_hasDerivAt_right (hhc.intervalIntegrable 0 x)
      (hhc.stronglyMeasurableAtFilter _ _) hhc.continuousAt).sub_const _
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun x => (hΦd x).continuousAt
  have hΦm : StrictMono Φ := strictMono_of_deriv_pos fun x => by rw [(hΦd x).deriv]; exact hhp x
  have hΦs : ContDiff ℝ ∞ Φ := contDiff_infty.2 fun n => by
    cases n with
    | zero => exact contDiff_zero.2 hΦc
    | succ m =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      exact ⟨fun x => (hΦd x).differentiableAt, fun hm => absurd hm (by simp),
        (show deriv Φ = h from funext fun x => (hΦd x).deriv) ▸
          hhs.of_le (WithTop.coe_le_coe.2 le_top)⟩
  have hlint : ∀ {g : ℝ → ℝ≥0∞}, Measurable g →
      ∫⁻ x, g x ∂π = ∫⁻ x, g x * ofReal (ρ x) := fun hg => by
    rw [show π = volume.withDensity fun x => ofReal (ρ x) from rfl,
      lintegral_withDensity_eq_lintegral_mul _ hρc.measurable.ennreal_ofReal hg]
    exact lintegral_congr fun _ => mul_comm _ _
  have hΦint : Integrable Φ π := hAint.sub (integrable_const _)
  have hΦmean : ∫ x, Φ x ∂π = 0 := by
    change ∫ x, ((∫ t in (0 : ℝ)..x, h t) - ∫ y, (∫ t in (0 : ℝ)..y, h t) ∂π) ∂π = 0
    rw [integral_sub hAint (integrable_const _), integral_const]
    simp [probReal_univ]
  have hΦρ_int : Integrable (fun x => Φ x * ρ x) volume := by
    have h1 : Integrable Φ (volume.withDensity fun x => (Real.toNNReal (ρ x) : ℝ≥0∞)) := hΦint
    rw [integrable_withDensity_iff_integrable_smul₀ hρc.measurable.real_toNNReal.aemeasurable] at h1
    exact h1.congr (ae_of_all _ fun x => by
      simp [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hρp x).le, mul_comm])
  have hΦρ_zero : ∫ x, Φ x * ρ x = 0 := by
    have h1 : ∫ x, Φ x ∂π = ∫ x, Φ x * ρ x := by
      rw [show π = volume.withDensity fun x => ofReal (ρ x) from rfl,
        integral_withDensity_eq_integral_toReal_smul hρc.measurable.ennreal_ofReal
          (ae_of_all _ fun _ => ofReal_lt_top)]
      exact integral_congr_ae (ae_of_all _ fun x => by
        simp [smul_eq_mul, toReal_ofReal (hρp x).le, mul_comm])
    linarith
  have hΦρ_c : Continuous fun x => Φ x * ρ x := hΦc.mul hρc
  have hnΦρ_c : Continuous fun x => (-Φ x) * ρ x := hΦc.neg.mul hρc
  have hnΦρ_int : Integrable (fun x => (-Φ x) * ρ x) volume := by
    simpa [neg_mul] using hΦρ_int.neg
  have hx₀_ex : ∃ x₀, Φ x₀ = 0 := by
    have hpos : ∀ {g : ℝ → ℝ}, Continuous g → Integrable g → (∀ x, 0 < g x) → 0 < ∫ x, g x :=
      fun {g} hg hi hp => setIntegral_univ (f := g) ▸
        setIntegral_pos_of_Icc hg hi .univ zero_lt_one (subset_univ _) fun x _ => hp x
    have hle : ∃ a, Φ a ≤ 0 := by
      by_contra h; push Not at h
      linarith [hpos hΦρ_c hΦρ_int fun x => mul_pos (h x) (hρp x)]
    have hge : ∃ b, 0 ≤ Φ b := by
      by_contra h; push Not at h
      have h1 := hpos hnΦρ_c hnΦρ_int fun x => mul_pos (neg_pos.2 (h x)) (hρp x)
      have h2 : ∫ x, (-Φ x) * ρ x = -∫ x, Φ x * ρ x := by simp only [neg_mul, integral_neg]
      linarith
    obtain ⟨a, ha⟩ := hle
    obtain ⟨b, hb⟩ := hge
    obtain ⟨x₀, _, hx₀⟩ := intermediate_value_Icc
      (le_of_not_gt fun hba => by linarith [hΦm hba]) hΦc.continuousOn ⟨ha, hb⟩
    exact ⟨x₀, hx₀⟩
  obtain ⟨x₀, hx₀⟩ := hx₀_ex
  have hV_Iic : ∀ x, V x = ∫ t in Iic x, (-Φ t) * ρ t := fun x => by
    have hsum : (∫ t in Iic x, Φ t * ρ t) + V x = ∫ t, Φ t * ρ t := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hΦρ_int.integrableOn hΦρ_int.integrableOn, Iic_union_Ioi, setIntegral_univ]
    simp only [neg_mul, integral_neg]
    linarith
  have hVp : ∀ x, 0 < V x := fun x => by
    rcases le_or_gt x₀ x with hle | hlt
    · exact setIntegral_pos_of_Icc hΦρ_c hΦρ_int measurableSet_Ioi
        (by linarith : x + 1 < x + 2) (fun t ht => by change x < t; linarith [ht.1])
        fun t ht => mul_pos (hx₀ ▸ hΦm (hle.trans_lt ht)) (hρp t)
    · rw [hV_Iic x]
      exact setIntegral_pos_of_Icc hnΦρ_c hnΦρ_int
        measurableSet_Iic (by linarith : x - 1 < x) (fun t ht => ht.2)
        fun t ht => mul_pos (neg_pos.2 (hx₀ ▸ hΦm (lt_of_le_of_lt ht hlt))) (hρp t)
  have hw₀_sq : ∀ x, w₀ x ^ 2 = V x / (h x * ρ x) := fun x =>
    Real.sq_sqrt (div_nonneg (hVp x).le (mul_pos (hhp x) (hρp x)).le)
  let S : Set (ℝ × ℝ) := {p | (x₀ < p.2 ∧ p.2 ≤ p.1) ∨ (p.1 < p.2 ∧ p.2 ≤ x₀)}
  have hS : MeasurableSet S :=
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)).union
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))
  have hφρm : Measurable fun x => ofReal (|Φ x| * ρ x) :=
    (hΦc.abs.mul hρc).measurable.ennreal_ofReal
  let G : ℝ × ℝ → ℝ≥0∞ := S.indicator fun p => ofReal (|Φ p.1| * ρ p.1)
  have hGm : Measurable G := (hφρm.comp measurable_fst).indicator hS
  have hV_sec : ∀ t, ∫⁻ x, G (x, t) = ofReal (V t) := fun t => by
    rcases le_or_gt t x₀ with ht | ht
    · have h1 : ∫⁻ x, G (x, t) = ∫⁻ x in Iio t, ofReal (|Φ x| * ρ x) := by
        rw [← lintegral_indicator measurableSet_Iio]
        refine lintegral_congr fun x => ?_
        have hmem : (x, t) ∈ S ↔ x ∈ Iio t := by simp [S, ht, not_lt.2 ht]
        by_cases hx : x ∈ Iio t <;> simp [G, hmem, hx]
      rw [h1, Measure.restrict_congr_set Iio_ae_eq_Iic, hV_Iic t,
        ofReal_integral_eq_lintegral_ofReal hnΦρ_int.integrableOn
          ((ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ fun x hx =>
            mul_nonneg (neg_nonneg.2 (hx₀ ▸ hΦm.monotone (le_trans hx ht))) (hρp x).le))]
      refine lintegral_congr_ae ((ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ fun x hx => ?_))
      dsimp only; rw [abs_of_nonpos (hx₀ ▸ hΦm.monotone (le_trans hx ht))]
    · have h1 : ∫⁻ x, G (x, t) = ∫⁻ x in Ici t, ofReal (|Φ x| * ρ x) := by
        rw [← lintegral_indicator measurableSet_Ici]
        refine lintegral_congr fun x => ?_
        have hmem : (x, t) ∈ S ↔ x ∈ Ici t := by simp [S, ht, not_le.2 ht]
        by_cases hx : x ∈ Ici t <;> simp [G, hmem, hx]
      rw [h1, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
        ofReal_integral_eq_lintegral_ofReal hΦρ_int.integrableOn
          ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx =>
            mul_nonneg (hx₀ ▸ hΦm (lt_trans ht hx)).le (hρp x).le))]
      refine lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_))
      dsimp only; rw [abs_of_nonneg (hx₀ ▸ hΦm (lt_trans ht hx)).le]
  have hVm : Measurable V :=
    (funext fun t => by rw [hV_sec t, toReal_ofReal (hVp t).le] :
      (fun t => (∫⁻ x, G (x, t)).toReal) = V) ▸ hGm.lintegral_prod_left'.ennreal_toReal
  have hw₀_sq_m : Measurable fun x => w₀ x ^ 2 :=
    (funext hw₀_sq : (fun x => w₀ x ^ 2) = fun x => V x / (h x * ρ x)) ▸
      hVm.div (hhc.measurable.mul hρc.measurable)
  have htonelli : ∀ {g : ℝ → ℝ≥0∞}, Measurable g →
      ∫⁻ x, (∫⁻ t in uIoc x₀ x, g t) * ofReal (|Φ x| * ρ x) =
        ∫⁻ t, g t * ofReal (V t) := fun {g} hg => by
    let F : ℝ × ℝ → ℝ≥0∞ := fun p => g p.2 * G p
    have hFm : Measurable F := (hg.comp measurable_snd).mul hGm
    have hL : ∫⁻ x, (∫⁻ t in uIoc x₀ x, g t) * ofReal (|Φ x| * ρ x) =
        ∫⁻ x, ∫⁻ t, F (x, t) := by
      refine lintegral_congr fun x => ?_
      rw [← lintegral_mul_const _ hg, ← lintegral_indicator measurableSet_uIoc]
      refine lintegral_congr fun t => ?_
      have hmem : (x, t) ∈ S ↔ t ∈ uIoc x₀ x := mem_uIoc.symm
      by_cases ht : t ∈ uIoc x₀ x <;> simp [F, G, hmem, ht]
    rw [hL, lintegral_lintegral_swap (f := fun x t => F (x, t)) hFm.aemeasurable]
    refine lintegral_congr fun t => ?_
    have hmt : Measurable fun x => G (x, t) := hGm.comp (measurable_id.prodMk measurable_const)
    rw [← hV_sec t, ← lintegral_const_mul _ hmt]
  have hR_eq : ∀ {u : ℝ → ℝ}, Measurable u → (∀ t, 0 ≤ u t) →
      ∫⁻ t, ofReal (u t / h t) * ofReal (V t) =
        ∫⁻ t, ofReal (u t * w₀ t ^ 2) ∂π := fun {u} hu hu0 => by
    rw [hlint (g := fun t => ofReal (u t * w₀ t ^ 2)) (hu.mul hw₀_sq_m).ennreal_ofReal]
    refine lintegral_congr fun t => ?_
    rw [← ofReal_mul (div_nonneg (hu0 t) (hhp t).le),
      ← ofReal_mul (mul_nonneg (hu0 t) (sq_nonneg _)), hw₀_sq t]
    congr 1; field_simp [(hhp t).ne', (hρp t).ne']
  have hIu_h : ∀ x, ∫ t in uIoc x₀ x, h t = |Φ x| := fun x => by
    rcases le_total x₀ x with hle | hle
    · rw [uIoc_of_le hle, ← intervalIntegral.integral_of_le hle,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hΦd t) (hhc.intervalIntegrable _ _),
        hx₀, sub_zero, abs_of_nonneg (hx₀ ▸ hΦm.monotone hle)]
    · rw [uIoc_of_ge hle, ← intervalIntegral.integral_of_le hle,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hΦd t) (hhc.intervalIntegrable _ _),
        hx₀, zero_sub, abs_of_nonpos (hx₀ ▸ hΦm.monotone hle)]
  have hcost : ∫⁻ x : ℝ, ofReal (w₀ x ^ 2 * h x ^ 2) ∂π =
      ∫⁻ x : ℝ, ofReal (Φ x ^ 2) ∂π := by
    have h1 := htonelli hhc.measurable.ennreal_ofReal
    have hL : ∫⁻ x, (∫⁻ t in uIoc x₀ x, ofReal (h t)) * ofReal (|Φ x| * ρ x) =
        ∫⁻ x, ofReal (Φ x ^ 2) ∂π := by
      rw [hlint (g := fun x => ofReal (Φ x ^ 2)) (hΦc.pow 2).measurable.ennreal_ofReal]
      refine lintegral_congr fun x => ?_
      have hint : IntegrableOn h (uIoc x₀ x) := hhc.integrableOn_Ioc
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => (hhp t).le),
        hIu_h x, ← ofReal_mul (abs_nonneg _), ← ofReal_mul (sq_nonneg _)]
      congr 1; rw [← mul_assoc, ← sq, sq_abs]
    have hR := hR_eq (u := fun t => h t ^ 2) (hhc.pow 2).measurable fun _ => sq_nonneg _
    have hR' : ∫⁻ t, ofReal (h t) * ofReal (V t) =
        ∫⁻ t, ofReal (w₀ t ^ 2 * h t ^ 2) ∂π := by
      refine (lintegral_congr fun t => ?_).trans (hR.trans (lintegral_congr fun t => by rw [mul_comm]))
      rw [sq, mul_div_cancel_right₀ _ (hhp t).ne']
    rw [← hR', ← h1, hL]
  refine ⟨fun x => Real.sqrt_pos.2 (div_pos (hVp x) (mul_pos (hhp x) (hρp x))),
    ?_, hcost, fun w hw => ?_⟩
  · intro φ hφs hφint hφmean
    set φ' := deriv φ
    set f : ℝ → ℝ := fun x => φ x - φ x₀
    have hφd : ∀ x, HasDerivAt φ (φ' x) x := fun x =>
      (hφs.differentiable (by decide : (∞ : WithTop ℕ∞) ≠ 0) x).hasDerivAt
    have hfd : ∀ x, HasDerivAt f (φ' x) x := fun x => (hφd x).sub_const _
    have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hfd x).continuousAt
    have hφ'c : Continuous φ' := hφs.continuous_deriv (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    have hq_c : Continuous fun t => φ' t ^ 2 / h t := (hφ'c.pow 2).div hhc fun t => (hhp t).ne'
    have hcs : ∀ x, f x ^ 2 ≤ (∫ t in uIoc x₀ x, φ' t ^ 2 / h t) * |Φ x| := fun x => by
      set a := min x₀ x
      set b := max x₀ x
      have hab : a ≤ b := min_le_max
      rcases hab.eq_or_lt with heq | hlt
      · have : x = x₀ := by linarith [min_le_left x₀ x, min_le_right x₀ x, le_max_left x₀ x, le_max_right x₀ x]
        simp [f, this]
      have hA : 0 < |Φ x| := abs_pos.2 fun h =>
        hlt.ne (by simp [a, b, hΦm.injective (h.trans hx₀.symm)])
      set B := ∫ t in a..b, φ' t
      have hB2 : B ^ 2 = f x ^ 2 := by
        rw [show B = f b - f a from intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => hfd t) (hφ'c.intervalIntegrable _ _)]
        rcases le_total x₀ x with hle | hle
        · simp [a, b, min_eq_left hle, max_eq_right hle, f]
        · simp [a, b, min_eq_right hle, max_eq_left hle, f]; ring
      have hAeq : ∫ t in a..b, h t = |Φ x| := (intervalIntegral.integral_of_le hab).trans (hIu_h x)
      have hCeq : ∫ t in a..b, φ' t ^ 2 / h t = ∫ t in uIoc x₀ x, φ' t ^ 2 / h t :=
        intervalIntegral.integral_of_le hab
      set c := B / |Φ x|
      have hle : ∫ t in a..b, (2 * c * φ' t - c ^ 2 * h t) ≤ ∫ t in a..b, φ' t ^ 2 / h t :=
        intervalIntegral.integral_mono_on hab
          (((hφ'c.intervalIntegrable a b).const_mul _).sub ((hhc.intervalIntegrable a b).const_mul _))
          (hq_c.intervalIntegrable a b) fun t _ => by
            have hsq : 0 ≤ (φ' t - c * h t) ^ 2 / h t := div_nonneg (sq_nonneg _) (hhp t).le
            have : φ' t ^ 2 / h t - (2 * c * φ' t - c ^ 2 * h t) = (φ' t - c * h t) ^ 2 / h t := by
              field_simp [(hhp t).ne']; ring
            linarith
      rw [intervalIntegral.integral_sub ((hφ'c.intervalIntegrable a b).const_mul _)
          ((hhc.intervalIntegrable a b).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hAeq, hCeq] at hle
      have := mul_le_mul_of_nonneg_right hle hA.le
      have hlhs : (2 * c * B - c ^ 2 * |Φ x|) * |Φ x| = f x ^ 2 := by
        rw [← hB2]; dsimp only [c]; field_simp [hA.ne']; ring
      linarith
    have hf_le : ∫⁻ x, ofReal (f x ^ 2) ∂π ≤
        ∫⁻ t, ofReal (φ' t ^ 2 * w₀ t ^ 2) ∂π := by
      rw [hlint (g := fun x => ofReal (f x ^ 2)) (hfc.pow 2).measurable.ennreal_ofReal,
        ← hR_eq (u := fun t => φ' t ^ 2) (hφ'c.pow 2).measurable fun _ => sq_nonneg _,
        ← htonelli hq_c.measurable.ennreal_ofReal]
      refine lintegral_mono fun x => ?_
      have hint : IntegrableOn (fun t => φ' t ^ 2 / h t) (uIoc x₀ x) := hq_c.integrableOn_Ioc
      rw [← ofReal_mul (sq_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun t => div_nonneg (sq_nonneg _) (hhp t).le),
        ← ofReal_mul (setIntegral_nonneg measurableSet_uIoc fun t _ =>
          div_nonneg (sq_nonneg _) (hhp t).le)]
      exact ofReal_le_ofReal (by
        have := mul_le_mul_of_nonneg_right (hcs x) (hρp x).le; linarith)
    refine le_trans ?_ hf_le
    by_cases htop : ∫⁻ x, ofReal (f x ^ 2) ∂π = ⊤
    · rw [htop]; exact le_top
    · have hf2_int : Integrable (fun x => f x ^ 2) π :=
        ⟨(hfc.pow 2).aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).2
            (lt_top_iff_ne_top.2 htop)⟩
      have hadd : Integrable (fun x => f x ^ 2 + 2 * φ x₀ * φ x) π := hf2_int.add (hφint.const_mul _)
      have heq : ∀ x, φ x ^ 2 = f x ^ 2 + 2 * φ x₀ * φ x - φ x₀ ^ 2 := fun x => by simp only [f]; ring
      have hφ2 : Integrable (fun x => φ x ^ 2) π :=
        (hadd.sub (integrable_const _)).congr (ae_of_all _ fun x => (heq x).symm)
      rw [← ofReal_integral_eq_lintegral_ofReal hφ2 (ae_of_all _ fun _ => sq_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal hf2_int (ae_of_all _ fun _ => sq_nonneg _)]
      refine ofReal_le_ofReal ?_
      rw [integral_congr_ae (ae_of_all _ heq), integral_sub hadd (integrable_const _),
        integral_add hf2_int (hφint.const_mul _), integral_const_mul, hφmean, mul_zero,
        add_zero, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_le_self_iff]
      exact sq_nonneg _
  · rw [hcost]
    exact (hw Φ hΦs hΦint hΦmean).trans_eq (lintegral_congr fun x => by rw [(hΦd x).deriv, mul_comm])
