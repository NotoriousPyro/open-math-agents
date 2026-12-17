-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_310695

/-!
# Disproof of `OMA.S_mo_310695.main`

We construct a counterexample showing that almost-everywhere convergence of
`dist (σ k x) (σ k (γ • x)) → 0` under a strongly ergodic action of a countable
group does not imply almost-everywhere convergence of `dist (σ k x) (σ k y) → 0`
on the product space.

Specifically, let `Γ = FreeGroup Bool` act on the 2-torus `T2 = AddCircle 1 × AddCircle 1`
with normalized Haar product measure `μ2` via the two measure-preserving shears
`(x, y) ↦ (x + 3y, y)` and `(x, y) ↦ (x, y + 3x)`. By 2D Parseval's identity and a
ping-pong spectral gap inequality on `ℤ × ℤ \ {(0, 0)}`, every measurable set
`A ⊆ T2` satisfies
`μ2.real A * (1 - μ2.real A) ≤ 32 * (μ2.real (symmDiff A (a • A)) + μ2.real (symmDiff A (b • A)))`,
proving strong ergodicity.

We then build a typewriter sequence of measurable maps `σ k : T2 → ℝ` supported on
increasingly fine arcs broadened along balls of radius `m(k)` in the Cayley graph
of `Γ` with linear ramp slope `1 / (m(k) + 1)`. Every orbit translate satisfies
`dist (σ k p) (σ k (γ • p)) ≤ C(γ) / (m(k) + 1) → 0` everywhere, while at every
stage `m` a set of pairs of product measure at least `1 / 2` attains `dist = 1`
at some index `k ≥ m`, contradicting almost-everywhere convergence to `0`.
-/

namespace Mo310695Disproof

open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators

abbrev T1 := AddCircle (1 : ℝ)
abbrev T2 := T1 × T1

local instance fact_one_pos : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable abbrev μ1 : Measure T1 := AddCircle.haarAddCircle
noncomputable abbrev μ2 : Measure T2 := μ1.prod μ1

private lemma volume_eq_μ1 : (volume : Measure T1) = μ1 := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

abbrev Γ0 := FreeGroup Bool

private def shear1 (k : ℤ) : T2 ≃ T2 where
  toFun p := (p.1 + k • p.2, p.2)
  invFun p := (p.1 + (-k) • p.2, p.2)
  left_inv p := by
    ext
    · simp [add_assoc]
    · rfl
  right_inv p := by
    ext
    · simp [add_assoc]
    · rfl

private def shear2 (k : ℤ) : T2 ≃ T2 where
  toFun p := (p.1, p.2 + k • p.1)
  invFun p := (p.1, p.2 + (-k) • p.1)
  left_inv p := by
    ext
    · rfl
    · simp [add_assoc]
  right_inv p := by
    ext
    · rfl
    · simp [add_assoc]

private lemma continuous_shear1 (k : ℤ) : Continuous (shear1 k) :=
  (continuous_fst.add ((continuous_zsmul k).comp continuous_snd)).prodMk continuous_snd

private lemma continuous_shear2 (k : ℤ) : Continuous (shear2 k) :=
  continuous_fst.prodMk (continuous_snd.add ((continuous_zsmul k).comp continuous_fst))

private def shear1ME (k : ℤ) : T2 ≃ᵐ T2 where
  toEquiv := shear1 k
  measurable_toFun := (continuous_shear1 k).measurable
  measurable_invFun := (continuous_shear1 (-k)).measurable

private def shear2ME (k : ℤ) : T2 ≃ᵐ T2 where
  toEquiv := shear2 k
  measurable_toFun := (continuous_shear2 k).measurable
  measurable_invFun := (continuous_shear2 (-k)).measurable

private lemma measurePreserving_shear1 (k : ℤ) : MeasurePreserving (shear1 k) μ2 μ2 := by
  refine ⟨(continuous_shear1 k).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (continuous_shear1 k).measurable hs]
  rw [← lintegral_indicator_one (hs.preimage (continuous_shear1 k).measurable)]
  rw [← lintegral_indicator_one hs]
  have hcomp : ((shear1 k) ⁻¹' s).indicator (1 : T2 → ℝ≥0∞) =
      fun p => s.indicator 1 (shear1 k p) := by
    ext p; by_cases hp : shear1 k p ∈ s <;> simp [Set.indicator, hp]
  rw [hcomp]
  have hmeas : Measurable (fun p : T2 => s.indicator (1 : T2 → ℝ≥0∞) (shear1 k p)) :=
    (measurable_one.indicator hs).comp (continuous_shear1 k).measurable
  rw [lintegral_prod_symm (fun p : T2 => s.indicator (1 : T2 → ℝ≥0∞) (shear1 k p)) hmeas.aemeasurable]
  rw [lintegral_prod_symm (s.indicator (1 : T2 → ℝ≥0∞)) (measurable_one.indicator hs).aemeasurable]
  congr 1; ext y
  exact lintegral_add_right_eq_self (fun x => s.indicator (1 : T2 → ℝ≥0∞) (x, y)) (k • y)

private lemma measurePreserving_shear2 (k : ℤ) : MeasurePreserving (shear2 k) μ2 μ2 := by
  refine ⟨(continuous_shear2 k).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (continuous_shear2 k).measurable hs]
  rw [← lintegral_indicator_one (hs.preimage (continuous_shear2 k).measurable)]
  rw [← lintegral_indicator_one hs]
  have hcomp : ((shear2 k) ⁻¹' s).indicator (1 : T2 → ℝ≥0∞) =
      fun p => s.indicator 1 (shear2 k p) := by
    ext p; by_cases hp : shear2 k p ∈ s <;> simp [Set.indicator, hp]
  rw [hcomp]
  have hmeas : Measurable (fun p : T2 => s.indicator (1 : T2 → ℝ≥0∞) (shear2 k p)) :=
    (measurable_one.indicator hs).comp (continuous_shear2 k).measurable
  rw [lintegral_prod (fun p : T2 => s.indicator (1 : T2 → ℝ≥0∞) (shear2 k p)) hmeas.aemeasurable]
  rw [lintegral_prod (s.indicator (1 : T2 → ℝ≥0∞)) (measurable_one.indicator hs).aemeasurable]
  congr 1; ext x
  exact lintegral_add_right_eq_self (fun y => s.indicator (1 : T2 → ℝ≥0∞) (x, y)) (k • x)

private def shearA : Equiv.Perm T2 := shear1 3
private def shearB : Equiv.Perm T2 := shear2 3

private def actHom : Γ0 →* Equiv.Perm T2 :=
  FreeGroup.lift (fun b => if b then shearB else shearA)

local instance instMulActionΓ0T2 : MulAction Γ0 T2 :=
  MulAction.compHom T2 actHom

private def genA : Γ0 := FreeGroup.of false
private def genB : Γ0 := FreeGroup.of true

private lemma genA_smul (p : T2) : genA • p = shearA p := by
  change (actHom genA) p = shearA p
  simp [actHom, genA]

private lemma genB_smul (p : T2) : genB • p = shearB p := by
  change (actHom genB) p = shearB p
  simp [actHom, genB]

private lemma measurePreserving_smul (γ : Γ0) : MeasurePreserving (fun p : T2 => γ • p) μ2 μ2 := by
  induction γ using FreeGroup.induction_on with
  | C1 =>
    have h : (fun p : T2 => (1 : Γ0) • p) = id := funext (fun p => one_smul Γ0 p)
    rw [h]; exact MeasurePreserving.id μ2
  | of b =>
    cases b
    · have h : (fun p : T2 => FreeGroup.of false • p) = shear1 3 := funext genA_smul
      rw [h]; exact measurePreserving_shear1 3
    · have h : (fun p : T2 => FreeGroup.of true • p) = shear2 3 := funext genB_smul
      rw [h]; exact measurePreserving_shear2 3
  | inv_of b _ =>
    cases b
    · have h : (fun p : T2 => (FreeGroup.of false)⁻¹ • p) = shear1 (-3) := funext (fun _ => rfl)
      rw [h]; exact measurePreserving_shear1 (-3)
    · have h : (fun p : T2 => (FreeGroup.of true)⁻¹ • p) = shear2 (-3) := funext (fun _ => rfl)
      rw [h]; exact measurePreserving_shear2 (-3)
  | mul x y hx hy =>
    have h : (fun p : T2 => (x * y) • p) = (fun p => x • p) ∘ (fun p => y • p) :=
      funext (fun p => mul_smul x y p)
    rw [h]; exact hx.comp hy

-- 2D Parseval on (T2, μ2)

private lemma fourier_apply_add (n : ℤ) (x y : T1) :
    fourier n (x + y) = fourier n x * fourier n y := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

private lemma fourier_apply_zsmul (m k : ℤ) (x : T1) :
    fourier m (k • x) = fourier (m * k) x := by
  simp only [fourier_apply, mul_zsmul]

private lemma norm_fourier_apply (n : ℤ) (x : T1) : ‖fourier n x‖ = 1 :=
  Circle.norm_coe _

private noncomputable def c2 (f : T2 → ℂ) (v : ℤ × ℤ) : ℂ :=
  ∫ p : T2, (fourier (-v.1) p.1 * fourier (-v.2) p.2) * f p ∂μ2

private lemma hasSum_sq_fourierCoeff_of_bound {g : T1 → ℂ} (hg : StronglyMeasurable g)
    {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    HasSum (fun m : ℤ => ‖fourierCoeff g m‖ ^ 2) (∫ x : T1, ‖g x‖ ^ 2 ∂μ1) := by
  have hmem : MemLp g 2 μ1 := MemLp.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)
  have h := hasSum_sq_fourierCoeff (hmem.toLp g)
  have h1 : (fun m : ℤ => ‖fourierCoeff (hmem.toLp g) m‖ ^ 2) =
      fun m : ℤ => ‖fourierCoeff g m‖ ^ 2 := by
    ext m
    rw [fourierCoeff_congr_ae hmem.coeFn_toLp]
  have h2 : ∫ t : T1, ‖(hmem.toLp g : T1 → ℂ) t‖ ^ 2 ∂μ1 = ∫ x : T1, ‖g x‖ ^ 2 ∂μ1 := by
    apply integral_congr_ae
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [hx]
  rwa [h1, h2] at h

private lemma parseval_2d {f : T2 → ℂ} (hf : StronglyMeasurable f) {C : ℝ}
    (hb : ∀ p, ‖f p‖ ≤ C) :
    Summable (fun v : ℤ × ℤ => ‖c2 f v‖ ^ 2) ∧
      ∑' v : ℤ × ℤ, ‖c2 f v‖ ^ 2 = ∫ p : T2, ‖f p‖ ^ 2 ∂μ2 := by
  let slice : ℤ → T1 → ℂ := fun m y => fourierCoeff (fun x => f (x, y)) m
  have hslice_meas : ∀ m : ℤ, StronglyMeasurable (slice m) := by
    intro m
    have hker : StronglyMeasurable (Function.uncurry fun x y : T1 => fourier (-m) x * f (x, y)) :=
      ((map_continuous (fourier (-m))).stronglyMeasurable.comp_measurable measurable_fst).mul hf
    simpa only [slice, fourierCoeff, smul_eq_mul] using
      StronglyMeasurable.integral_prod_left (μ := μ1) hker
  have hslice_bdd : ∀ m y, ‖slice m y‖ ≤ C := by
    intro m y
    calc ‖slice m y‖
        = ‖∫ x : T1, fourier (-m) x * f (x, y) ∂μ1‖ := by simp [slice, fourierCoeff, smul_eq_mul]
      _ ≤ ∫ x : T1, ‖fourier (-m) x * f (x, y)‖ ∂μ1 := norm_integral_le_integral_norm _
      _ ≤ ∫ _x : T1, C ∂μ1 := by
          apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const C)
          filter_upwards with x
          rw [norm_mul, norm_fourier_apply, one_mul]
          exact hb (x, y)
      _ = C := by simp
  have hslice_fc : ∀ m n : ℤ, fourierCoeff (slice m) n = c2 f (m, n) := by
    intro m n
    have hprod_int : Integrable (fun p : T2 => (fourier (-m) p.1 * fourier (-n) p.2) * f p) μ2 := by
      refine Integrable.of_bound ?_ C (ae_of_all _ fun p => ?_)
      · exact (((map_continuous (fourier (-m))).stronglyMeasurable.comp_measurable measurable_fst).mul
          ((map_continuous (fourier (-n))).stronglyMeasurable.comp_measurable measurable_snd)).mul hf
          |>.aestronglyMeasurable
      · rw [norm_mul, norm_mul, norm_fourier_apply, norm_fourier_apply, mul_one, one_mul]
        exact hb p
    calc fourierCoeff (slice m) n
        = ∫ y : T1, fourier (-n) y * (∫ x : T1, fourier (-m) x * f (x, y) ∂μ1) ∂μ1 := by
            simp [fourierCoeff, slice, smul_eq_mul]
      _ = ∫ y : T1, ∫ x : T1, fourier (-n) y * (fourier (-m) x * f (x, y)) ∂μ1 ∂μ1 := by
            congr 1; ext y; rw [integral_const_mul]
      _ = ∫ y : T1, ∫ x : T1, (fourier (-m) x * fourier (-n) y) * f (x, y) ∂μ1 ∂μ1 := by
            congr 1; ext y; congr 1; ext x; ring
      _ = ∫ p : T2, (fourier (-m) p.1 * fourier (-n) p.2) * f p ∂μ2 := by
            rw [← integral_prod_symm _ hprod_int]
  have h1d_y : ∀ y : T1,
      HasSum (fun m : ℤ => ‖slice m y‖ ^ 2) (∫ x : T1, ‖f (x, y)‖ ^ 2 ∂μ1) := by
    intro y
    exact hasSum_sq_fourierCoeff_of_bound (hf.comp_measurable (measurable_id.prodMk measurable_const))
      (fun x => hb (x, y))
  have h1d_m : ∀ m : ℤ,
      HasSum (fun n : ℤ => ‖c2 f (m, n)‖ ^ 2) (∫ y : T1, ‖slice m y‖ ^ 2 ∂μ1) := by
    intro m
    simpa only [hslice_fc] using hasSum_sq_fourierCoeff_of_bound (hslice_meas m) (hslice_bdd m)
  have hf_sq_int : Integrable (fun p : T2 => ‖f p‖ ^ 2) μ2 := by
    refine Integrable.of_bound (hf.norm.pow 2).aestronglyMeasurable (C ^ 2) (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb p) 2
  have henn : ∑' v : ℤ × ℤ, ENNReal.ofReal (‖c2 f v‖ ^ 2) =
      ENNReal.ofReal (∫ p : T2, ‖f p‖ ^ 2 ∂μ2) := by
    rw [ENNReal.tsum_prod']
    have hstep1 : ∀ m : ℤ,
        ∑' n : ℤ, ENNReal.ofReal (‖c2 f (m, n)‖ ^ 2) =
          ∫⁻ y : T1, ENNReal.ofReal (‖slice m y‖ ^ 2) ∂μ1 := by
      intro m
      have hs_int : Integrable (fun y : T1 => ‖slice m y‖ ^ 2) μ1 := by
        refine Integrable.of_bound ((hslice_meas m).norm.pow 2).aestronglyMeasurable (C ^ 2)
          (ae_of_all _ fun y => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hslice_bdd m y) 2
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (h1d_m m).summable,
        (h1d_m m).tsum_eq, ofReal_integral_eq_lintegral_ofReal hs_int (ae_of_all _ fun _ => sq_nonneg _)]
    simp_rw [hstep1]
    have hslice_sq_meas : ∀ m : ℤ,
        AEMeasurable (fun y : T1 => ENNReal.ofReal (‖slice m y‖ ^ 2)) μ1 :=
      fun m => ((hslice_meas m).measurable.norm.pow_const 2).ennreal_ofReal.aemeasurable
    rw [← lintegral_tsum hslice_sq_meas]
    have hstep2 : ∀ y : T1,
        ∑' m : ℤ, ENNReal.ofReal (‖slice m y‖ ^ 2) =
          ∫⁻ x : T1, ENNReal.ofReal (‖f (x, y)‖ ^ 2) ∂μ1 := by
      intro y
      have hy_int : Integrable (fun x : T1 => ‖f (x, y)‖ ^ 2) μ1 := by
        refine Integrable.of_bound
          ((hf.comp_measurable (measurable_id.prodMk measurable_const)).norm.pow 2).aestronglyMeasurable
          (C ^ 2) (ae_of_all _ fun x => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb (x, y)) 2
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (h1d_y y).summable,
        (h1d_y y).tsum_eq, ofReal_integral_eq_lintegral_ofReal hy_int (ae_of_all _ fun _ => sq_nonneg _)]
    simp_rw [hstep2]
    have hf_sq_meas : AEMeasurable (fun p : T2 => ENNReal.ofReal (‖f p‖ ^ 2)) μ2 :=
      (hf.measurable.norm.pow_const 2).ennreal_ofReal.aemeasurable
    rw [← lintegral_prod_symm (fun p : T2 => ENNReal.ofReal (‖f p‖ ^ 2)) hf_sq_meas]
    rw [← ofReal_integral_eq_lintegral_ofReal hf_sq_int (ae_of_all _ fun _ => sq_nonneg _)]
  have hnn : 0 ≤ ∫ p : T2, ‖f p‖ ^ 2 ∂μ2 := integral_nonneg (fun _ => sq_nonneg _)
  have hsum : Summable (fun v : ℤ × ℤ => ‖c2 f v‖ ^ 2) := by
    refine summable_of_sum_le (c := ∫ p : T2, ‖f p‖ ^ 2 ∂μ2) (fun _ => sq_nonneg _) (fun s => ?_)
    rw [← ENNReal.ofReal_le_ofReal_iff hnn, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), ← henn]
    exact ENNReal.sum_le_tsum s
  refine ⟨hsum, ?_⟩
  have hnn_sum : 0 ≤ ∑' v : ℤ × ℤ, ‖c2 f v‖ ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
  rw [← ENNReal.ofReal_eq_ofReal_iff hnn_sum hnn]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum]
  exact henn

-- Ping-pong spectral gap on ℤ × ℤ

private def Ta : ℤ × ℤ ≃ ℤ × ℤ where
  toFun v := (v.1, v.2 + 3 * v.1)
  invFun v := (v.1, v.2 - 3 * v.1)
  left_inv v := Prod.ext rfl (by dsimp; ring)
  right_inv v := Prod.ext rfl (by dsimp; ring)

private def Tb : ℤ × ℤ ≃ ℤ × ℤ where
  toFun v := (v.1 + 3 * v.2, v.2)
  invFun v := (v.1 - 3 * v.2, v.2)
  left_inv v := Prod.ext (by dsimp; ring) rfl
  right_inv v := Prod.ext (by dsimp; ring) rfl

private lemma real_sq_sub_le (u v : ℝ) :
    u ^ 2 - v ^ 2 ≤ 8 * (u - v) ^ 2 + (1 / 16 : ℝ) * (u ^ 2 + v ^ 2) := by
  nlinarith [sq_nonneg (113 * u - 128 * v), sq_nonneg v]

private lemma int_ping_pong {m n : ℤ} (hmn : |n| ≤ |m|) (hne : m ≠ 0) :
    (|m| < |n + 3 * m| ∧ 0 < m * (n + 3 * m)) ∧
    (|m| < |n - 3 * m| ∧ m * (n - 3 * m) < 0) := by
  have h1 : -|m| ≤ n ∧ n ≤ |m| := abs_le.mp hmn
  rcases lt_or_gt_of_ne hne with hm | hm
  · have habs : |m| = -m := abs_of_neg hm
    rw [habs] at h1 ⊢
    have ha1 : |n + 3 * m| = -(n + 3 * m) := abs_of_neg (by omega)
    have ha2 : |n - 3 * m| = n - 3 * m := abs_of_pos (by omega)
    rw [ha1, ha2]
    refine ⟨⟨by omega, by nlinarith⟩, ⟨by omega, by nlinarith⟩⟩
  · have habs : |m| = m := abs_of_pos hm
    rw [habs] at h1 ⊢
    have ha1 : |n + 3 * m| = n + 3 * m := abs_of_pos (by omega)
    have ha2 : |n - 3 * m| = -(n - 3 * m) := abs_of_neg (by omega)
    rw [ha1, ha2]
    refine ⟨⟨by omega, by nlinarith⟩, ⟨by omega, by nlinarith⟩⟩

private lemma tsum_indicator_le_tsum {α : Type*} {g : α → ℝ} (E : Set α)
    (hg : ∀ x, 0 ≤ g x) (hsum : Summable g) :
    ∑' x, E.indicator g x ≤ ∑' x, g x := by
  apply (hsum.indicator E).tsum_le_tsum _ hsum
  intro x
  by_cases hx : x ∈ E <;> simp [hx, hg x]

private lemma tsum_indicator_mono {α : Type*} {g : α → ℝ} {E F : Set α} (hEF : E ⊆ F)
    (hg : ∀ x, 0 ≤ g x) (hsum : Summable g) :
    ∑' x, E.indicator g x ≤ ∑' x, F.indicator g x := by
  apply (hsum.indicator E).tsum_le_tsum _ (hsum.indicator F)
  intro x
  by_cases hx : x ∈ E
  · simp [hx, hEF hx]
  · by_cases hx' : x ∈ F <;> simp [hx, hx', hg x]

private lemma tsum_indicator_disjoint_add {α : Type*} {g : α → ℝ} {E F : Set α}
    (hdisj : Disjoint E F) (hsum : Summable g) :
    ∑' x, E.indicator g x + ∑' x, F.indicator g x = ∑' x, (E ∪ F).indicator g x := by
  rw [← (hsum.indicator E).tsum_add (hsum.indicator F)]
  congr 1; ext x
  exact (Set.indicator_union_of_disjoint hdisj g).symm ▸ rfl

private lemma tsum_indicator_compl {α : Type*} {g : α → ℝ} (E : Set α) (hsum : Summable g) :
    ∑' x, E.indicator g x + ∑' x, Eᶜ.indicator g x = ∑' x, g x := by
  rw [tsum_indicator_disjoint_add disjoint_compl_right hsum, Set.union_compl_self,
    Set.indicator_univ]

private lemma ping_pong_step {h : ℤ × ℤ → ℝ} (hsum : Summable (fun v => h v ^ 2))
    (T : ℤ × ℤ ≃ ℤ × ℤ) (E : Set (ℤ × ℤ)) :
    ∑' v, E.indicator (fun v => h (T v) ^ 2) v - ∑' v, E.indicator (fun v => h v ^ 2) v ≤
      8 * ∑' v, (h (T v) - h v) ^ 2 + (1 / 8 : ℝ) * ∑' v, h v ^ 2 := by
  have hsumT : Summable (fun v => h (T v) ^ 2) := hsum.comp_injective T.injective
  have hsum_diff : Summable (fun v => (h (T v) - h v) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun v => ?_)
      ((hsumT.add hsum).mul_left 2)
    nlinarith [sq_nonneg (h (T v) + h v)]
  have hrhs_sum : Summable (fun v =>
      8 * (h (T v) - h v) ^ 2 + (1 / 16 : ℝ) * (h (T v) ^ 2 + h v ^ 2)) :=
    (hsum_diff.mul_left 8).add ((hsumT.add hsum).mul_left (1 / 16 : ℝ))
  have hle : ∑' v, (E.indicator (fun v => h (T v) ^ 2) v - E.indicator (fun v => h v ^ 2) v) ≤
      ∑' v, (8 * (h (T v) - h v) ^ 2 + (1 / 16 : ℝ) * (h (T v) ^ 2 + h v ^ 2)) := by
    apply ((hsumT.indicator E).sub (hsum.indicator E)).tsum_le_tsum _ hrhs_sum
    intro v
    by_cases hv : v ∈ E
    · simp only [Set.indicator_of_mem hv]
      exact real_sq_sub_le (h (T v)) (h v)
    · simp only [Set.indicator_of_notMem hv, sub_self]
      positivity
  rw [(hsumT.indicator E).tsum_sub (hsum.indicator E)] at hle
  rw [(hsum_diff.mul_left 8).tsum_add ((hsumT.add hsum).mul_left (1 / 16 : ℝ))] at hle
  rw [tsum_mul_left, tsum_mul_left, hsumT.tsum_add hsum, Equiv.tsum_eq T (fun v => h v ^ 2)] at hle
  linarith

private lemma ping_pong_gap {h : ℤ × ℤ → ℝ} (h0 : h (0, 0) = 0)
    (hsum : Summable (fun v => h v ^ 2)) :
    ∑' v, h v ^ 2 ≤
      32 * (∑' v, (h v - h (Ta v)) ^ 2 + ∑' v, (h v - h (Tb v)) ^ 2) := by
  let P : Set (ℤ × ℤ) := {v | |v.1| < |v.2|}
  let Q : Set (ℤ × ℤ) := {v | |v.2| < |v.1|}
  let Pp : Set (ℤ × ℤ) := {v | |v.1| < |v.2| ∧ 0 < v.1 * v.2}
  let Pm : Set (ℤ × ℤ) := {v | |v.1| < |v.2| ∧ v.1 * v.2 < 0}
  let Qp : Set (ℤ × ℤ) := {v | |v.2| < |v.1| ∧ 0 < v.1 * v.2}
  let Qm : Set (ℤ × ℤ) := {v | |v.2| < |v.1| ∧ v.1 * v.2 < 0}
  let N := ∑' v, h v ^ 2
  let p := ∑' v, P.indicator (fun v => h v ^ 2) v
  let q := ∑' v, Q.indicator (fun v => h v ^ 2) v
  let pp := ∑' v, Pp.indicator (fun v => h v ^ 2) v
  let pm := ∑' v, Pm.indicator (fun v => h v ^ 2) v
  let qp := ∑' v, Qp.indicator (fun v => h v ^ 2) v
  let qm := ∑' v, Qm.indicator (fun v => h v ^ 2) v
  let da := ∑' v, (h v - h (Ta v)) ^ 2
  let db := ∑' v, (h v - h (Tb v)) ^ 2
  have hpq : p + q ≤ N := by
    have hdisj : Disjoint P Q := Set.disjoint_left.2 fun v hvP hvQ => by
      dsimp [P, Q] at hvP hvQ; omega
    calc p + q = ∑' v, (P ∪ Q).indicator (fun v => h v ^ 2) v :=
          tsum_indicator_disjoint_add hdisj hsum
      _ ≤ N := tsum_indicator_le_tsum _ (fun _ => sq_nonneg _) hsum
  have hpppm : pp + pm ≤ p := by
    have hdisj : Disjoint Pp Pm := Set.disjoint_left.2 fun v hv1 hv2 => by
      dsimp [Pp, Pm] at hv1 hv2; omega
    have hsub : Pp ∪ Pm ⊆ P := fun v hv => by
      rcases hv with hv | hv <;> exact hv.1
    calc pp + pm = ∑' v, (Pp ∪ Pm).indicator (fun v => h v ^ 2) v :=
          tsum_indicator_disjoint_add hdisj hsum
      _ ≤ p := tsum_indicator_mono hsub (fun _ => sq_nonneg _) hsum
  have hqpqm : qp + qm ≤ q := by
    have hdisj : Disjoint Qp Qm := Set.disjoint_left.2 fun v hv1 hv2 => by
      dsimp [Qp, Qm] at hv1 hv2; omega
    have hsub : Qp ∪ Qm ⊆ Q := fun v hv => by
      rcases hv with hv | hv <;> exact hv.1
    calc qp + qm = ∑' v, (Qp ∪ Qm).indicator (fun v => h v ^ 2) v :=
          tsum_indicator_disjoint_add hdisj hsum
      _ ≤ q := tsum_indicator_mono hsub (fun _ => sq_nonneg _) hsum
  have hTa_eq : ∑' v, (h (Ta.symm v) - h v) ^ 2 = da := by
    rw [← Equiv.tsum_eq Ta (fun v => (h (Ta.symm v) - h v) ^ 2)]
    simp [da]
  have hTa_eq2 : ∑' v, (h (Ta v) - h v) ^ 2 = da := by
    congr 1; ext v; ring
  have hTb_eq : ∑' v, (h (Tb.symm v) - h v) ^ 2 = db := by
    rw [← Equiv.tsum_eq Tb (fun v => (h (Tb.symm v) - h v) ^ 2)]
    simp [db]
  have hTb_eq2 : ∑' v, (h (Tb v) - h v) ^ 2 = db := by
    congr 1; ext v; ring
  have hlower : ∀ (T : ℤ × ℤ ≃ ℤ × ℤ) (E F : Set (ℤ × ℤ)),
      (∀ w, w ≠ (0, 0) → w ∉ F → T w ∈ E) →
      N - ∑' v, F.indicator (fun v => h v ^ 2) v ≤
        ∑' v, E.indicator (fun v => h (T.symm v) ^ 2) v := by
    intro T E F hmap
    have hcompl : ∑' w, Fᶜ.indicator (fun v => h v ^ 2) w =
        N - ∑' v, F.indicator (fun v => h v ^ 2) v := by
      linarith [tsum_indicator_compl F hsum]
    rw [← hcompl, ← Equiv.tsum_eq T (fun v => E.indicator (fun v => h (T.symm v) ^ 2) v)]
    apply (hsum.indicator Fᶜ).tsum_le_tsum _
      (((hsum.comp_injective T.symm.injective).indicator E).comp_injective T.injective)
    intro w
    by_cases hw0 : w = (0, 0)
    · subst hw0
      by_cases hE : T (0, 0) ∈ E <;> by_cases hF : (0, 0) ∈ Fᶜ <;> simp [hE, hF, h0]
    · by_cases hF : w ∈ F
      · have hFc : w ∉ Fᶜ := by simp [hF]
        simp only [Set.indicator_of_notMem hFc]
        by_cases hE : T w ∈ E <;> simp [hE, sq_nonneg]
      · have hE : T w ∈ E := hmap w hw0 hF
        have hFc : w ∈ Fᶜ := hF
        simp [hFc, hE]
  have h1 : N - p ≤ ∑' v, Pp.indicator (fun v => h (Ta.symm v) ^ 2) v := by
    refine hlower Ta Pp P fun w hw0 hwP => ?_
    rcases w with ⟨m, n⟩
    have hle : |n| ≤ |m| := not_lt.mp hwP
    have hm0 : m ≠ 0 := fun hm => by
      subst hm
      have hn0 : n = 0 := abs_eq_zero.mp (le_antisymm (by simpa using hle) (abs_nonneg n))
      exact hw0 (by simp [hn0])
    exact (int_ping_pong hle hm0).1
  have h2 : N - p ≤ ∑' v, Pm.indicator (fun v => h (Ta v) ^ 2) v := by
    refine hlower Ta.symm Pm P fun w hw0 hwP => ?_
    rcases w with ⟨m, n⟩
    have hle : |n| ≤ |m| := not_lt.mp hwP
    have hm0 : m ≠ 0 := fun hm => by
      subst hm
      have hn0 : n = 0 := abs_eq_zero.mp (le_antisymm (by simpa using hle) (abs_nonneg n))
      exact hw0 (by simp [hn0])
    exact (int_ping_pong hle hm0).2
  have h3 : N - q ≤ ∑' v, Qp.indicator (fun v => h (Tb.symm v) ^ 2) v := by
    refine hlower Tb Qp Q fun w hw0 hwQ => ?_
    rcases w with ⟨m, n⟩
    have hle : |m| ≤ |n| := not_lt.mp hwQ
    have hn0 : n ≠ 0 := fun hn => by
      subst hn
      have hm0 : m = 0 := abs_eq_zero.mp (le_antisymm (by simpa using hle) (abs_nonneg m))
      exact hw0 (by simp [hm0])
    have hres := (int_ping_pong hle hn0).1
    exact ⟨hres.1, by dsimp [Tb]; linarith [mul_comm n (m + 3 * n), hres.2]⟩
  have h4 : N - q ≤ ∑' v, Qm.indicator (fun v => h (Tb v) ^ 2) v := by
    refine hlower Tb.symm Qm Q fun w hw0 hwQ => ?_
    rcases w with ⟨m, n⟩
    have hle : |m| ≤ |n| := not_lt.mp hwQ
    have hn0 : n ≠ 0 := fun hn => by
      subst hn
      have hm0 : m = 0 := abs_eq_zero.mp (le_antisymm (by simpa using hle) (abs_nonneg m))
      exact hw0 (by simp [hm0])
    have hres := (int_ping_pong hle hn0).2
    exact ⟨hres.1, by dsimp [Tb]; linarith [mul_comm n (m - 3 * n), hres.2]⟩
  have hs1 := ping_pong_step hsum Ta.symm Pp
  have hs2 := ping_pong_step hsum Ta Pm
  have hs3 := ping_pong_step hsum Tb.symm Qp
  have hs4 := ping_pong_step hsum Tb Qm
  rw [hTa_eq] at hs1
  rw [hTa_eq2] at hs2
  rw [hTb_eq] at hs3
  rw [hTb_eq2] at hs4
  linarith

-- Spectral gap for measurable sets on T2

private lemma c2_indicator_image_shearA {A : Set T2} (v : ℤ × ℤ) :
    c2 (((fun p => shearA p) '' A).indicator (1 : T2 → ℂ)) v =
      c2 (A.indicator (1 : T2 → ℂ)) (Ta v) := by
  have himg : ((fun p => shearA p) '' A) = shearA.symm ⁻¹' A :=
    Equiv.image_eq_preimage_symm shearA A
  have hind : ((fun p => shearA p) '' A).indicator (1 : T2 → ℂ) =
      fun p => A.indicator (1 : T2 → ℂ) (shearA.symm p) := by
    ext p; rw [himg]; by_cases hp : shearA.symm p ∈ A <;> simp [Set.indicator, hp]
  rw [c2, hind]
  have hmp : MeasurePreserving (shear1ME 3) μ2 μ2 := measurePreserving_shear1 3
  have heq := (hmp.integral_comp' (f := shear1ME 3) (g := fun p : T2 =>
    (fourier (-v.1) p.1 * fourier (-v.2) p.2) * A.indicator (1 : T2 → ℂ) (shearA.symm p))).symm
  rw [heq]
  dsimp [c2, Ta]
  congr 1; ext p
  have hinv : shearA.symm (shear1ME 3 p) = p := Equiv.symm_apply_apply shearA p
  rw [hinv]
  congr 1
  change fourier (-v.1) (p.1 + (3 : ℤ) • p.2) * fourier (-v.2) p.2 =
    fourier (-v.1) p.1 * fourier (-(v.2 + 3 * v.1)) p.2
  rw [fourier_apply_add, fourier_apply_zsmul, mul_assoc, ← fourier_add]
  have hz : -v.1 * 3 + -v.2 = -(v.2 + 3 * v.1) := by ring
  rw [hz]

private lemma c2_indicator_image_shearB {A : Set T2} (v : ℤ × ℤ) :
    c2 (((fun p => shearB p) '' A).indicator (1 : T2 → ℂ)) v =
      c2 (A.indicator (1 : T2 → ℂ)) (Tb v) := by
  have himg : ((fun p => shearB p) '' A) = shearB.symm ⁻¹' A :=
    Equiv.image_eq_preimage_symm shearB A
  have hind : ((fun p => shearB p) '' A).indicator (1 : T2 → ℂ) =
      fun p => A.indicator (1 : T2 → ℂ) (shearB.symm p) := by
    ext p; rw [himg]; by_cases hp : shearB.symm p ∈ A <;> simp [Set.indicator, hp]
  rw [c2, hind]
  have hmp : MeasurePreserving (shear2ME 3) μ2 μ2 := measurePreserving_shear2 3
  have heq := (hmp.integral_comp' (f := shear2ME 3) (g := fun p : T2 =>
    (fourier (-v.1) p.1 * fourier (-v.2) p.2) * A.indicator (1 : T2 → ℂ) (shearB.symm p))).symm
  rw [heq]
  dsimp [c2, Tb]
  congr 1; ext p
  have hinv : shearB.symm (shear2ME 3 p) = p := Equiv.symm_apply_apply shearB p
  rw [hinv]
  congr 1
  change fourier (-v.1) p.1 * fourier (-v.2) (p.2 + (3 : ℤ) • p.1) =
    fourier (-(v.1 + 3 * v.2)) p.1 * fourier (-v.2) p.2
  rw [fourier_apply_add, fourier_apply_zsmul]
  have hcomm : fourier (-v.1) p.1 * (fourier (-v.2) p.2 * fourier (-v.2 * 3) p.1) =
      (fourier (-v.1) p.1 * fourier (-v.2 * 3) p.1) * fourier (-v.2) p.2 := by ring
  rw [hcomm, ← fourier_add]
  have hz : -v.1 + -v.2 * 3 = -(v.1 + 3 * v.2) := by ring
  rw [hz]

private lemma spectral_gap_set {A : Set T2} (hA : MeasurableSet A) :
    μ2.real A * (1 - μ2.real A) ≤
      32 * (μ2.real (symmDiff A ((fun p => genA • p) '' A)) +
            μ2.real (symmDiff A ((fun p => genB • p) '' A))) := by
  let fA : T2 → ℂ := A.indicator 1
  let B_a : Set T2 := (fun p => shearA p) '' A
  let B_b : Set T2 := (fun p => shearB p) '' A
  have hBa : MeasurableSet B_a := by
    have : B_a = shearA.symm ⁻¹' A := Equiv.image_eq_preimage_symm shearA A
    rw [this]; exact hA.preimage (continuous_shear1 (-3)).measurable
  have hBb : MeasurableSet B_b := by
    have : B_b = shearB.symm ⁻¹' A := Equiv.image_eq_preimage_symm shearB A
    rw [this]; exact hA.preimage (continuous_shear2 (-3)).measurable
  have hfA_meas : StronglyMeasurable fA := stronglyMeasurable_const.indicator hA
  have hfA_bdd : ∀ p, ‖fA p‖ ≤ 1 := fun p => by
    by_cases hp : p ∈ A <;> simp [fA, hp]
  have hPA := parseval_2d hfA_meas hfA_bdd
  have hc0 : c2 fA (0, 0) = (μ2.real A : ℂ) := by
    have h1 : (fun p : T2 => (fourier (-(0 : ℤ)) p.1 * fourier (-(0 : ℤ)) p.2) * fA p) =
        A.indicator (fun _ => (1 : ℂ)) := by
      ext p; simp only [neg_zero, fourier_zero, mul_one, one_mul, fA]; rfl
    rw [c2, h1, integral_indicator_const (1 : ℂ) hA, Complex.real_smul, mul_one]
  have hint_fA : ∫ p : T2, ‖fA p‖ ^ 2 ∂μ2 = μ2.real A := by
    have heq : (fun p : T2 => ‖fA p‖ ^ 2) = A.indicator (1 : T2 → ℝ) := by
      ext p; by_cases hp : p ∈ A <;> simp [fA, hp]
    rw [heq, integral_indicator_one hA]
  let h : ℤ × ℤ → ℝ := fun v => if v = (0, 0) then 0 else ‖c2 fA v‖
  have h_sum : Summable (fun v => h v ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun v => ?_) hPA.1
    by_cases hv : v = (0, 0) <;> simp [h, hv]
  have h_N : ∑' v, h v ^ 2 = μ2.real A * (1 - μ2.real A) := by
    have hsplit : ∑' v, ‖c2 fA v‖ ^ 2 = ‖c2 fA (0, 0)‖ ^ 2 + ∑' v, h v ^ 2 := by
      have heq : (fun v : ℤ × ℤ => ‖c2 fA v‖ ^ 2) =
          fun v => (if v = (0, 0) then ‖c2 fA (0, 0)‖ ^ 2 else 0) + h v ^ 2 := by
        ext v; by_cases hv : v = (0, 0) <;> simp [h, hv]
      conv_lhs => rw [heq]
      rw [Summable.tsum_add (hasSum_ite_eq (0, 0) _).summable h_sum, tsum_ite_eq]
    have hnorm0 : ‖c2 fA (0, 0)‖ = μ2.real A := by
      rw [hc0, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
    rw [hPA.2, hint_fA, hnorm0] at hsplit
    nlinarith
  have hdiff_parseval : ∀ (B : Set T2) (hB : MeasurableSet B) (T : ℤ × ℤ ≃ ℤ × ℤ),
      (∀ v, c2 (B.indicator (1 : T2 → ℂ)) v = c2 fA (T v)) →
      T (0, 0) = (0, 0) →
      ∑' v, (h v - h (T v)) ^ 2 ≤ μ2.real (symmDiff A B) := by
    intro B hB T hcB hT0
    let g : T2 → ℂ := fun p => fA p - B.indicator (1 : T2 → ℂ) p
    have hg_meas : StronglyMeasurable g := hfA_meas.sub (stronglyMeasurable_const.indicator hB)
    have hg_bdd : ∀ p, ‖g p‖ ≤ 1 := fun p => by
      by_cases hpA : p ∈ A <;> by_cases hpB : p ∈ B <;> simp [g, fA, hpA, hpB]
    have hPg := parseval_2d hg_meas hg_bdd
    have hint_g : ∫ p : T2, ‖g p‖ ^ 2 ∂μ2 = μ2.real (symmDiff A B) := by
      have heq : (fun p : T2 => ‖g p‖ ^ 2) = (symmDiff A B).indicator (1 : T2 → ℝ) := by
        ext p
        by_cases hpA : p ∈ A <;> by_cases hpB : p ∈ B <;>
          simp [g, fA, hpA, hpB, Set.mem_symmDiff]
      rw [heq, integral_indicator_one (hA.symmDiff hB)]
    have hc2_g : ∀ v, c2 g v = c2 fA v - c2 fA (T v) := by
      intro v
      rw [← hcB v]
      dsimp [c2, g]
      have h1 : Integrable (fun p : T2 => (fourier (-v.1) p.1 * fourier (-v.2) p.2) * fA p) μ2 := by
        refine Integrable.of_bound ?_ 1 (ae_of_all _ fun p => ?_)
        · exact (((map_continuous (fourier (-v.1))).stronglyMeasurable.comp_measurable measurable_fst).mul
            ((map_continuous (fourier (-v.2))).stronglyMeasurable.comp_measurable measurable_snd)).mul hfA_meas
            |>.aestronglyMeasurable
        · rw [norm_mul, norm_mul, norm_fourier_apply, norm_fourier_apply, mul_one, one_mul]
          exact hfA_bdd p
      have h2 : Integrable (fun p : T2 =>
          (fourier (-v.1) p.1 * fourier (-v.2) p.2) * B.indicator (1 : T2 → ℂ) p) μ2 := by
        refine Integrable.of_bound ?_ 1 (ae_of_all _ fun p => ?_)
        · exact (((map_continuous (fourier (-v.1))).stronglyMeasurable.comp_measurable measurable_fst).mul
            ((map_continuous (fourier (-v.2))).stronglyMeasurable.comp_measurable measurable_snd)).mul
            (stronglyMeasurable_const.indicator hB) |>.aestronglyMeasurable
        · rw [norm_mul, norm_mul, norm_fourier_apply, norm_fourier_apply, mul_one, one_mul]
          by_cases hp : p ∈ B <;> simp [hp]
      simp_rw [mul_sub]
      exact integral_sub h1 h2
    have hsum_hT : Summable (fun v => (h v - h (T v)) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun v => ?_)
        ((h_sum.add (h_sum.comp_injective T.injective)).mul_left 2)
      dsimp only [Function.comp_apply]
      nlinarith [sq_nonneg (h v + h (T v))]
    calc ∑' v, (h v - h (T v)) ^ 2
        ≤ ∑' v, ‖c2 g v‖ ^ 2 := by
          apply hsum_hT.tsum_le_tsum _ hPg.1
          intro v
          rw [hc2_g v]
          by_cases hv : v = (0, 0)
          · simp [h, hv, hT0]
          · have hTv : T v ≠ (0, 0) := fun heq => hv (T.injective (heq.trans hT0.symm))
            simp only [h, hv, hTv, ↓reduceIte]
            have habs : |‖c2 fA v‖ - ‖c2 fA (T v)‖| ≤ ‖c2 fA v - c2 fA (T v)‖ :=
              abs_norm_sub_norm_le _ _
            nlinarith [sq_abs (‖c2 fA v‖ - ‖c2 fA (T v)‖), abs_nonneg (‖c2 fA v‖ - ‖c2 fA (T v)‖)]
      _ = μ2.real (symmDiff A B) := by rw [hPg.2, hint_g]
  have hda := hdiff_parseval B_a hBa Ta c2_indicator_image_shearA (by rfl)
  have hdb := hdiff_parseval B_b hBb Tb c2_indicator_image_shearB (by rfl)
  have hgap := ping_pong_gap (h := h) (by simp [h]) h_sum
  rw [h_N] at hgap
  have hAimg : (fun p => genA • p) '' A = B_a := by
    ext p; simp [B_a, genA_smul]
  have hBimg : (fun p => genB • p) '' A = B_b := by
    ext p; simp [B_b, genB_smul]
  rw [hAimg, hBimg]
  linarith

-- Partition, orbit-Lipschitz counterexample σ, and contradiction on T2

private noncomputable def coord (x : T1) : ℝ :=
  (AddCircle.measurableEquivIoc (1 : ℝ) 0 x : ℝ)

private lemma measurable_coord : Measurable coord :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable

private lemma coord_mk_of_mem {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    coord (t : T1) = t := by
  have ht' : t ∈ Set.Ioc (0 : ℝ) (0 + 1) := by simpa only [zero_add] using ht
  change (AddCircle.equivIoc (1 : ℝ) 0 (t : T1) : ℝ) = t
  rw [AddCircle.equivIoc_coe_eq ht']

private def arc (L j : ℕ) : Set T1 :=
  coord ⁻¹' Set.Ioc ((j : ℝ) / (L : ℝ)) (((j + 1 : ℕ) : ℝ) / (L : ℝ))

private lemma measurableSet_arc (L j : ℕ) : MeasurableSet (arc L j) :=
  measurableSet_Ioc.preimage measurable_coord

private lemma pairwiseDisjoint_arc (L : ℕ) :
    (↑(Finset.range L) : Set ℕ).PairwiseDisjoint (arc L) := by
  intro i _ j _ hij
  refine Set.disjoint_left.2 fun x hxi hxj => ?_
  have hi : (i : ℝ) / (L : ℝ) < coord x ∧ coord x ≤ ((i + 1 : ℕ) : ℝ) / (L : ℝ) := hxi
  have hj : (j : ℝ) / (L : ℝ) < coord x ∧ coord x ≤ ((j + 1 : ℕ) : ℝ) / (L : ℝ) := hxj
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : ((i + 1 : ℕ) : ℝ) / (L : ℝ) ≤ (j : ℝ) / (L : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hL
    linarith
  · have hle : ((j + 1 : ℕ) : ℝ) / (L : ℝ) ≤ (i : ℝ) / (L : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hL
    linarith

private lemma measure_arc {L j : ℕ} (hL : 0 < L) (hj : j < L) :
    μ1 (arc L j) = (L : ℝ≥0∞)⁻¹ := by
  rw [← volume_eq_μ1, AddCircle.add_projection_respects_measure (1 : ℝ) 0 (measurableSet_arc L j)]
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hset : QuotientAddGroup.mk ⁻¹' arc L j ∩ Set.Ioc (0 : ℝ) (0 + 1) =
      Set.Ioc ((j : ℝ) / (L : ℝ)) (((j + 1 : ℕ) : ℝ) / (L : ℝ)) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, arc, zero_add]
    constructor
    · rintro ⟨ht1, ht2⟩
      rwa [coord_mk_of_mem ht2] at ht1
    · intro ht
      have ht0 : (0 : ℝ) < t := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg j) hLpos.le) ht.1
      have ht1 : t ≤ 1 :=
        le_trans ht.2 ((div_le_one hLpos).mpr (by exact_mod_cast Nat.succ_le_of_lt hj))
      have hmem : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht0, ht1⟩
      exact ⟨by rwa [coord_mk_of_mem hmem], hmem⟩
  rw [hset, Real.volume_Ioc]
  have hsub : ((j + 1 : ℕ) : ℝ) / (L : ℝ) - (j : ℝ) / (L : ℝ) = (L : ℝ)⁻¹ := by
    push_cast
    field_simp
    ring
  rw [hsub, ENNReal.ofReal_inv_of_pos hLpos, ENNReal.ofReal_natCast]

private noncomputable def genSet : Finset Γ0 :=
  open Classical in {1, genA, genA⁻¹, genB, genB⁻¹}

private lemma card_genSet_le : genSet.card ≤ 5 := by
  classical
  dsimp [genSet]
  calc ({1, genA, genA⁻¹, genB, genB⁻¹} : Finset Γ0).card
      ≤ ({genA, genA⁻¹, genB, genB⁻¹} : Finset Γ0).card + 1 := Finset.card_insert_le _ _
    _ ≤ (({genA⁻¹, genB, genB⁻¹} : Finset Γ0).card + 1) + 1 := by
        gcongr; exact Finset.card_insert_le _ _
    _ ≤ ((({genB, genB⁻¹} : Finset Γ0).card + 1) + 1) + 1 := by
        gcongr; exact Finset.card_insert_le _ _
    _ ≤ (((({genB⁻¹} : Finset Γ0).card + 1) + 1) + 1) + 1 := by
        gcongr; exact Finset.card_insert_le _ _
    _ = 5 := by simp

private noncomputable def ball : ℕ → Finset Γ0
  | 0 => {1}
  | r + 1 => open Classical in (ball r).biUnion (fun g => genSet.image (fun s => g * s))

private lemma one_mem_genSet : (1 : Γ0) ∈ genSet := by
  classical simp [genSet]

private lemma genA_mem_genSet : genA ∈ genSet := by
  classical simp [genSet]

private lemma genA_inv_mem_genSet : genA⁻¹ ∈ genSet := by
  classical simp [genSet]

private lemma genB_mem_genSet : genB ∈ genSet := by
  classical simp [genSet]

private lemma genB_inv_mem_genSet : genB⁻¹ ∈ genSet := by
  classical simp [genSet]

private lemma mul_mem_ball_succ {r : ℕ} {g s : Γ0} (hg : g ∈ ball r) (hs : s ∈ genSet) :
    g * s ∈ ball (r + 1) := by
  classical
  simp only [ball, Finset.mem_biUnion, Finset.mem_image]
  exact ⟨g, hg, s, hs, rfl⟩

private lemma ball_subset_succ (r : ℕ) : ball r ⊆ ball (r + 1) := by
  intro g hg
  simpa only [mul_one] using mul_mem_ball_succ hg one_mem_genSet

private lemma ball_mono : Monotone ball :=
  monotone_nat_of_le_succ ball_subset_succ

private lemma one_mem_ball (r : ℕ) : (1 : Γ0) ∈ ball r := by
  induction r with
  | zero => simp [ball]
  | succ r ih => exact ball_subset_succ r ih

private lemma card_ball_le (r : ℕ) : (ball r).card ≤ 5 ^ r := by
  induction r with
  | zero => simp [ball]
  | succ r ih =>
    classical
    calc (ball (r + 1)).card
        ≤ ∑ g ∈ ball r, (genSet.image (fun s => g * s)).card := Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ ball r, 5 := Finset.sum_le_sum fun g _ =>
          le_trans Finset.card_image_le card_genSet_le
      _ = (ball r).card * 5 := by simp
      _ ≤ 5 ^ r * 5 := Nat.mul_le_mul_right 5 ih
      _ = 5 ^ (r + 1) := by ring

private def L (m : ℕ) : ℕ := 2 * 5 ^ m

private lemma L_pos (m : ℕ) : 0 < L m := by
  dsimp [L]; positivity

private def blockStart : ℕ → ℕ
  | 0 => 0
  | m + 1 => blockStart m + L m

private def blockOf : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    let p := blockOf k
    if p.2 + 1 < L p.1 then (p.1, p.2 + 1) else (p.1 + 1, 0)

private lemma m_le_blockStart (m : ℕ) : m ≤ blockStart m := by
  induction m with
  | zero => simp [blockStart]
  | succ m ih =>
    have hL : 1 ≤ L m := L_pos m
    simp only [blockStart]; omega

private lemma blockOf_add (m : ℕ) : ∀ j < L m, blockOf (blockStart m + j) = (m, j) := by
  induction m with
  | zero =>
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj' : j < L 0 := by omega
      have hprev := ih hj'
      simp only [blockStart, zero_add] at hprev ⊢
      change (let p := blockOf j;
        if p.2 + 1 < L p.1 then (p.1, p.2 + 1) else (p.1 + 1, 0)) = (0, j + 1)
      rw [hprev]
      simp [hj]
  | succ m ihm =>
    have hbase : blockOf (blockStart (m + 1)) = (m + 1, 0) := by
      have hL : 0 < L m := L_pos m
      have hprev := ihm (L m - 1) (by omega)
      have heq : blockStart (m + 1) = (blockStart m + (L m - 1)) + 1 := by
        simp only [blockStart]; omega
      rw [heq]
      change (let p := blockOf (blockStart m + (L m - 1));
        if p.2 + 1 < L p.1 then (p.1, p.2 + 1) else (p.1 + 1, 0)) = (m + 1, 0)
      rw [hprev]
      have hnot : ¬ (L m - 1 + 1 < L m) := by omega
      simp [hnot]
    intro j hj
    induction j with
    | zero => simpa using hbase
    | succ j ih =>
      have hj' : j < L (m + 1) := by omega
      have hprev := ih hj'
      have heq : blockStart (m + 1) + (j + 1) = (blockStart (m + 1) + j) + 1 := by omega
      rw [heq]
      change (let p := blockOf (blockStart (m + 1) + j);
        if p.2 + 1 < L p.1 then (p.1, p.2 + 1) else (p.1 + 1, 0)) = (m + 1, j + 1)
      rw [hprev]
      simp [hj]

private lemma blockOf_fst_mono : Monotone (fun k => (blockOf k).1) := by
  refine monotone_nat_of_le_succ fun k => ?_
  dsimp only [blockOf]
  split_ifs <;> omega

private lemma tendsto_blockOf_fst : Tendsto (fun k => (blockOf k).1) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro m
  refine ⟨blockStart m, fun k hk => ?_⟩
  have h1 : (blockOf (blockStart m)).1 = m := by
    have := blockOf_add m 0 (L_pos m)
    simp at this
    rw [this]
  exact h1 ▸ blockOf_fst_mono hk

private def P (m j : ℕ) : Set T2 :=
  arc (L m) j ×ˢ Set.univ

private lemma measurableSet_P (m j : ℕ) : MeasurableSet (P m j) :=
  (measurableSet_arc (L m) j).prod MeasurableSet.univ

private lemma measure_P {m j : ℕ} (hj : j < L m) : μ2 (P m j) = (L m : ℝ≥0∞)⁻¹ := by
  rw [P, Measure.prod_prod, measure_arc (L_pos m) hj, measure_univ, mul_one]

private def B (k : ℕ) : Set T2 :=
  P (blockOf k).1 (blockOf k).2

private def U (k r : ℕ) : Set T2 :=
  ⋃ g ∈ ball r, (fun p : T2 => g • p) ⁻¹' B k

private lemma measurableSet_U (k r : ℕ) : MeasurableSet (U k r) := by
  refine Finset.measurableSet_biUnion (ball r) fun g _ => ?_
  exact (measurableSet_P _ _).preimage (measurePreserving_smul g).measurable

private noncomputable def σ (k : ℕ) (p : T2) : ℝ :=
  (1 / ((blockOf k).1 + 1 : ℝ)) *
    ∑ r ∈ Finset.range ((blockOf k).1 + 1), (U k r).indicator (1 : T2 → ℝ) p

private lemma measurable_σ (k : ℕ) : Measurable (σ k) := by
  refine measurable_const.mul ?_
  refine Finset.measurable_sum _ fun r _ => ?_
  exact measurable_const.indicator (measurableSet_U k r)

private lemma smul_mem_U_succ {s : Γ0} (hsinv : s⁻¹ ∈ genSet) {k r : ℕ} {p : T2} (hp : p ∈ U k r) :
    s • p ∈ U k (r + 1) := by
  simp only [U, Set.mem_iUnion, Set.mem_preimage] at hp ⊢
  rcases hp with ⟨g, hg, hgp⟩
  refine ⟨g * s⁻¹, mul_mem_ball_succ hg hsinv, ?_⟩
  simpa [mul_smul] using hgp

private lemma σ_sub_smul_le {s : Γ0} (hsinv : s⁻¹ ∈ genSet) (k : ℕ) (p : T2) :
    σ k p - σ k (s • p) ≤ 1 / ((blockOf k).1 + 1 : ℝ) := by
  let m := (blockOf k).1
  have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hsum_le : ∑ r ∈ Finset.range (m + 1), (U k r).indicator (1 : T2 → ℝ) p ≤
      ∑ r ∈ Finset.range (m + 1), (U k (r + 1)).indicator (1 : T2 → ℝ) (s • p) := by
    refine Finset.sum_le_sum fun r _ => ?_
    by_cases hp : p ∈ U k r
    · simp [hp, smul_mem_U_succ hsinv hp]
    · by_cases hp' : s • p ∈ U k (r + 1) <;> simp [hp, hp']
  have hshift : ∑ r ∈ Finset.range (m + 1), (U k (r + 1)).indicator (1 : T2 → ℝ) (s • p) +
      (U k 0).indicator (1 : T2 → ℝ) (s • p) =
      ∑ r ∈ Finset.range (m + 1), (U k r).indicator (1 : T2 → ℝ) (s • p) +
      (U k (m + 1)).indicator (1 : T2 → ℝ) (s • p) := by
    rw [← Finset.sum_range_succ' (fun r => (U k r).indicator (1 : T2 → ℝ) (s • p)) (m + 1),
      Finset.sum_range_succ]
  have h0_nn : (0 : ℝ) ≤ (U k 0).indicator (1 : T2 → ℝ) (s • p) := by
    by_cases h : s • p ∈ U k 0 <;> simp [h]
  have hm_le : (U k (m + 1)).indicator (1 : T2 → ℝ) (s • p) ≤ 1 := by
    by_cases h : s • p ∈ U k (m + 1) <;> simp [h]
  have hdiff : ∑ r ∈ Finset.range (m + 1), (U k r).indicator (1 : T2 → ℝ) p -
      ∑ r ∈ Finset.range (m + 1), (U k r).indicator (1 : T2 → ℝ) (s • p) ≤ 1 := by
    linarith
  dsimp [σ]
  have h1 : (1 / ((m : ℝ) + 1)) * ∑ r ∈ Finset.range (m + 1), (U k r).indicator (1 : T2 → ℝ) p -
      (1 / ((m : ℝ) + 1)) * ∑ r ∈ Finset.range (m + 1), (U k r).indicator (1 : T2 → ℝ) (s • p) =
      (1 / ((m : ℝ) + 1)) * (∑ r ∈ Finset.range (m + 1), (U k r).indicator (1 : T2 → ℝ) p -
      ∑ r ∈ Finset.range (m + 1), (U k r).indicator (1 : T2 → ℝ) (s • p)) := by ring
  rw [h1]
  have hinv_nn : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
  calc (1 / ((m : ℝ) + 1)) * (∑ r ∈ Finset.range (m + 1), (U k r).indicator (1 : T2 → ℝ) p -
        ∑ r ∈ Finset.range (m + 1), (U k r).indicator (1 : T2 → ℝ) (s • p))
      ≤ (1 / ((m : ℝ) + 1)) * 1 := mul_le_mul_of_nonneg_left hdiff hinv_nn
    _ = 1 / ((m : ℝ) + 1) := mul_one _

private lemma abs_σ_sub_smul_gen {s : Γ0} (hs : s ∈ genSet) (hsinv : s⁻¹ ∈ genSet) (k : ℕ) (p : T2) :
    |σ k p - σ k (s • p)| ≤ 1 / ((blockOf k).1 + 1 : ℝ) := by
  rw [abs_le]
  refine ⟨?_, σ_sub_smul_le hsinv k p⟩
  have h2 := σ_sub_smul_le (s := s⁻¹) (by simpa using hs) k (s • p)
  simp only [inv_smul_smul] at h2
  linarith

private lemma exists_lip_smul (γ : Γ0) :
    ∃ C : ℕ, ∀ k p, |σ k p - σ k (γ • p)| ≤ (C : ℝ) / ((blockOf k).1 + 1 : ℝ) := by
  induction γ using FreeGroup.induction_on with
  | C1 =>
    refine ⟨0, fun k p => ?_⟩
    simp
  | of b =>
    refine ⟨1, fun k p => ?_⟩
    cases b
    · simpa [genA] using abs_σ_sub_smul_gen genA_mem_genSet genA_inv_mem_genSet k p
    · simpa [genB] using abs_σ_sub_smul_gen genB_mem_genSet genB_inv_mem_genSet k p
  | inv_of b _ =>
    refine ⟨1, fun k p => ?_⟩
    cases b
    · simpa [genA] using abs_σ_sub_smul_gen genA_inv_mem_genSet (by simpa using genA_mem_genSet) k p
    · simpa [genB] using abs_σ_sub_smul_gen genB_inv_mem_genSet (by simpa using genB_mem_genSet) k p
  | mul x y hx hy =>
    rcases hx with ⟨Cx, hCx⟩
    rcases hy with ⟨Cy, hCy⟩
    refine ⟨Cx + Cy, fun k p => ?_⟩
    have htri : |σ k p - σ k ((x * y) • p)| ≤
        |σ k p - σ k (y • p)| + |σ k (y • p) - σ k (x • (y • p))| := by
      rw [mul_smul]
      exact abs_sub_le _ _ _
    have h1 := hCy k p
    have h2 := hCx k (y • p)
    have hsum : (Cy : ℝ) / ((blockOf k).1 + 1 : ℝ) + (Cx : ℝ) / ((blockOf k).1 + 1 : ℝ) =
        ((Cx + Cy : ℕ) : ℝ) / ((blockOf k).1 + 1 : ℝ) := by
      push_cast; ring
    linarith

private lemma tendsto_dist_σ_smul (p : T2) (γ : Γ0) :
    Tendsto (fun k => dist (σ k p) (σ k (γ • p))) atTop (𝓝 0) := by
  rcases exists_lip_smul γ with ⟨C, hC⟩
  have htop : Tendsto (fun k => ((blockOf k).1 : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp tendsto_blockOf_fst).atTop_add tendsto_const_nhds
  have hzero : Tendsto (fun k => (C : ℝ) / (((blockOf k).1 : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htop
  refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hzero
  rw [Real.dist_eq]
  exact hC k p

private lemma σ_eq_one_of_mem {k : ℕ} {p : T2} (hp : p ∈ B k) : σ k p = 1 := by
  let m := (blockOf k).1
  have hmem : ∀ r, p ∈ U k r := fun r => by
    simp only [U, Set.mem_iUnion, Set.mem_preimage]
    exact ⟨1, one_mem_ball r, by simpa using hp⟩
  have hsum : ∑ r ∈ Finset.range (m + 1), (U k r).indicator (1 : T2 → ℝ) p = (m + 1 : ℝ) := by
    have : ∀ r ∈ Finset.range (m + 1), (U k r).indicator (1 : T2 → ℝ) p = 1 :=
      fun r _ => by simp [hmem r]
    rw [Finset.sum_congr rfl this]
    simp
  change (1 / ((m : ℝ) + 1)) * ∑ r ∈ Finset.range (m + 1), (U k r).indicator (1 : T2 → ℝ) p = 1
  rw [hsum]
  have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hm_ne]

private lemma σ_eq_zero_of_notMem {k : ℕ} {p : T2} (hp : p ∉ U k (blockOf k).1) : σ k p = 0 := by
  let m := (blockOf k).1
  have hnot : ∀ r ∈ Finset.range (m + 1), p ∉ U k r := by
    intro r hr hpU
    have hrle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp only [U, Set.mem_iUnion, Set.mem_preimage] at hpU
    rcases hpU with ⟨g, hg, hgp⟩
    exact hp (Set.mem_iUnion.mpr ⟨g, Set.mem_iUnion.mpr ⟨ball_mono hrle hg, hgp⟩⟩)
  dsimp [σ]
  have hsum : ∑ r ∈ Finset.range (m + 1), (U k r).indicator (1 : T2 → ℝ) p = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    simp [hnot r hr]
  rw [hsum, mul_zero]

private lemma measure_U_le (m j : ℕ) (hj : j < L m) :
    μ2 (U (blockStart m + j) m) ≤ (2 : ℝ≥0∞)⁻¹ := by
  have hbk : blockOf (blockStart m + j) = (m, j) := blockOf_add m j hj
  have hBk : B (blockStart m + j) = P m j := by simp [B, hbk]
  have hcard : ((ball m).card : ℝ≥0∞) ≤ (5 ^ m : ℝ≥0∞) := by
    exact_mod_cast card_ball_le m
  calc μ2 (U (blockStart m + j) m)
      ≤ ∑ g ∈ ball m, μ2 ((fun p : T2 => g • p) ⁻¹' B (blockStart m + j)) :=
        measure_biUnion_finset_le _ _
    _ = ∑ _g ∈ ball m, μ2 (P m j) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [hBk, (measurePreserving_smul g).measure_preimage (measurableSet_P m j).nullMeasurableSet]
    _ = ((ball m).card : ℝ≥0∞) * (L m : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul, measure_P hj]
    _ ≤ (5 ^ m : ℝ≥0∞) * (L m : ℝ≥0∞)⁻¹ := by gcongr
    _ = (2 : ℝ≥0∞)⁻¹ := by
        have hL : (L m : ℝ≥0∞) = 2 * 5 ^ m := by
          dsimp [L]; push_cast; rfl
        rw [hL, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        have h5ne : (5 ^ m : ℝ≥0∞) ≠ 0 := by positivity
        have h5top : (5 ^ m : ℝ≥0∞) ≠ ⊤ := by finiteness
        rw [mul_comm ((2 : ℝ≥0∞)⁻¹), ← mul_assoc, ENNReal.mul_inv_cancel h5ne h5top, one_mul]

private lemma not_ae_tendsto_dist_σ :
    ¬ (∀ᵐ q ∂(μ2.prod μ2), Tendsto (fun k => dist (σ k q.1) (σ k q.2)) atTop (𝓝 0)) := by
  intro hae
  let H : ℕ → Set (T2 × T2) := fun N => {q | ∀ k ≥ N, dist (σ k q.1) (σ k q.2) < 1}
  have hH_mono : Monotone H := fun N₁ N₂ hN q hq k hk => hq k (le_trans hN hk)
  have hG_le : ∀ m : ℕ, (μ2.prod μ2) (H m) ≤ (2 : ℝ≥0∞)⁻¹ := by
    intro m
    let G : Set (T2 × T2) :=
      ⋃ j ∈ Finset.range (L m), P m j ×ˢ (U (blockStart m + j) m)ᶜ
    have hdisj : (↑(Finset.range (L m)) : Set ℕ).PairwiseDisjoint
        (fun j => P m j ×ˢ (U (blockStart m + j) m)ᶜ) := by
      intro i hi j hj hij
      refine Set.disjoint_left.2 fun q hqi hqj => ?_
      exact Set.disjoint_left.mp (pairwiseDisjoint_arc (L m) hi hj hij) hqi.1.1 hqj.1.1
    have hG_meas : ∀ j ∈ Finset.range (L m),
        MeasurableSet (P m j ×ˢ (U (blockStart m + j) m)ᶜ) :=
      fun j _ => (measurableSet_P m j).prod (measurableSet_U _ _).compl
    have hG_sub : G ⊆ (H m)ᶜ := by
      intro q hq
      simp only [G, Set.mem_iUnion, Finset.mem_range] at hq
      rcases hq with ⟨j, hj, hq1, hq2⟩
      intro hHm
      let k := blockStart m + j
      have hkm : m ≤ k := le_trans (m_le_blockStart m) (Nat.le_add_right _ _)
      have hbk : blockOf k = (m, j) := blockOf_add m j hj
      have h1 : σ k q.1 = 1 := σ_eq_one_of_mem (by simpa [B, hbk] using hq1)
      have h2 : σ k q.2 = 0 := σ_eq_zero_of_notMem (by simpa [hbk] using hq2)
      have hlt := hHm k hkm
      rw [h1, h2, Real.dist_eq] at hlt
      norm_num at hlt
    have hG_ge : (2 : ℝ≥0∞)⁻¹ ≤ (μ2.prod μ2) G := by
      rw [measure_biUnion_finset hdisj hG_meas]
      calc (2 : ℝ≥0∞)⁻¹
          = ∑ _j ∈ Finset.range (L m), (L m : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
            have hLne : (L m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (L_pos m).ne'
            have hLtop : (L m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
            rw [ENNReal.mul_inv_cancel hLne hLtop, one_mul]
        _ ≤ ∑ j ∈ Finset.range (L m), (μ2.prod μ2) (P m j ×ˢ (U (blockStart m + j) m)ᶜ) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj' : j < L m := Finset.mem_range.mp hj
            rw [Measure.prod_prod, measure_P hj']
            gcongr
            have hUc : μ2 (U (blockStart m + j) m)ᶜ = 1 - μ2 (U (blockStart m + j) m) := by
              rw [measure_compl (measurableSet_U _ _) (measure_ne_top _ _), measure_univ]
            rw [hUc]
            have hle := measure_U_le m j hj'
            have hhalf : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
              rw [ENNReal.sub_eq_of_eq_add (by finiteness)]
              exact (ENNReal.inv_two_add_inv_two).symm
            rw [← hhalf]
            exact tsub_le_tsub_left hle 1
    have hcompl_ge : (2 : ℝ≥0∞)⁻¹ ≤ (μ2.prod μ2) (H m)ᶜ := le_trans hG_ge (measure_mono hG_sub)
    have hadd : (μ2.prod μ2) (H m) + (μ2.prod μ2) (H m)ᶜ = 1 := by
      have hHm_meas : MeasurableSet (H m) := by
        have heq : H m = ⋂ k : ℕ, ⋂ (_ : m ≤ k), {q : T2 × T2 | dist (σ k q.1) (σ k q.2) < 1} := by
          ext q; simp [H]
        rw [heq]
        refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
        have hdm : Measurable (fun q : T2 × T2 => dist (σ k q.1) (σ k q.2)) :=
          ((measurable_σ k).comp measurable_fst).dist ((measurable_σ k).comp measurable_snd)
        exact measurableSet_lt hdm measurable_const
      rw [measure_add_measure_compl hHm_meas, measure_univ]
    have h1 : (μ2.prod μ2) (H m) + (2 : ℝ≥0∞)⁻¹ ≤ 1 := by
      calc (μ2.prod μ2) (H m) + (2 : ℝ≥0∞)⁻¹
          ≤ (μ2.prod μ2) (H m) + (μ2.prod μ2) (H m)ᶜ := by gcongr
        _ = 1 := hadd
    have hhalf : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := ENNReal.inv_two_add_inv_two
    rw [← hhalf] at h1
    exact ENNReal.le_of_add_le_add_right (by finiteness) h1
  have hunion_one : (μ2.prod μ2) (⋃ N, H N) = 1 := by
    have hsub : {q : T2 × T2 | Tendsto (fun k => dist (σ k q.1) (σ k q.2)) atTop (𝓝 0)} ⊆
        ⋃ N, H N := by
      intro q hq
      have hev : ∀ᶠ k in atTop, dist (σ k q.1) (σ k q.2) < 1 :=
        hq.eventually (Iio_mem_nhds zero_lt_one)
      rw [eventually_atTop] at hev
      rcases hev with ⟨N, hN⟩
      exact Set.mem_iUnion.mpr ⟨N, hN⟩
    have hcompl_zero : (μ2.prod μ2) (⋃ N, H N)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr hsub) hae
    have hmeas : MeasurableSet (⋃ N, H N) := by
      refine MeasurableSet.iUnion fun N => ?_
      have heq : H N = ⋂ k : ℕ, ⋂ (_ : N ≤ k), {q : T2 × T2 | dist (σ k q.1) (σ k q.2) < 1} := by
        ext q; simp [H]
      rw [heq]
      refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
      have hdm : Measurable (fun q : T2 × T2 => dist (σ k q.1) (σ k q.2)) :=
        ((measurable_σ k).comp measurable_fst).dist ((measurable_σ k).comp measurable_snd)
      exact measurableSet_lt hdm measurable_const
    have hsum := measure_add_measure_compl (μ := μ2.prod μ2) hmeas
    rw [hcompl_zero, add_zero, measure_univ] at hsum
    exact hsum
  have hle : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [← hunion_one, hH_mono.measure_iUnion]
    exact iSup_le hG_le
  have hlt : (2 : ℝ≥0∞)⁻¹ < 1 := by
    rw [ENNReal.inv_lt_one]
    norm_num
  exact not_le_of_gt hlt hle

-- Universe-polymorphic lifting to arbitrary universes u, v, w

section ULiftCounterexample

universe u v w

abbrev ΓU := ULift.{u} Γ0
abbrev XU := ULift.{v} T2
abbrev YU := ULift.{w} ℝ

private noncomputable def eX : XU.{v} ≃ᵐ T2 := MeasurableEquiv.ulift

private noncomputable def μU : Measure XU.{v} := Measure.map eX.symm μ2

local instance instIsProbμU : IsProbabilityMeasure μU.{v} :=
  Measure.isProbabilityMeasure_map eX.symm.measurable.aemeasurable

local instance instMulActionΓUXU : MulAction ΓU.{u} XU.{v} where
  smul γ x := ULift.up (γ.down • x.down)
  one_smul x := by cases x; simp [one_smul]
  mul_smul γ₁ γ₂ x := by cases γ₁; cases γ₂; cases x; simp [mul_smul]

private lemma measurePreserving_eX_symm : MeasurePreserving eX.{v}.symm μ2 μU.{v} :=
  ⟨eX.{v}.symm.measurable, rfl⟩

private lemma measurePreserving_eX : MeasurePreserving eX.{v} μU.{v} μ2 := by
  refine ⟨eX.{v}.measurable, ?_⟩
  rw [μU, Measure.map_map eX.{v}.measurable eX.{v}.symm.measurable]
  have hid : (eX.{v} : XU.{v} → T2) ∘ eX.{v}.symm = id :=
    funext (fun p => eX.{v}.apply_symm_apply p)
  rw [hid, Measure.map_id]

private lemma measurePreserving_smul_ulift (γ : ΓU.{u}) :
    MeasurePreserving (fun x : XU.{v} => γ • x) μU.{v} μU.{v} := by
  have hcomp : (fun x : XU.{v} => γ • x) = eX.{v}.symm ∘ (fun p : T2 => γ.down • p) ∘ eX.{v} :=
    funext (fun _ => rfl)
  rw [hcomp]
  exact measurePreserving_eX_symm.comp ((measurePreserving_smul γ.down).comp measurePreserving_eX)

private lemma stronglyErgodic_ulift : OMA.S_mo_310695.StronglyErgodic ΓU.{u} μU.{v} := by
  refine ⟨measurePreserving_smul_ulift, fun A hA hinv => ?_⟩
  let A' : ℕ → Set T2 := fun n => eX.symm ⁻¹' A n
  have hA' : ∀ n, MeasurableSet (A' n) := fun n => (hA n).preimage eX.symm.measurable
  have hmeas_eq : ∀ n, μU.{v}.real (A n) = μ2.real (A' n) := fun n => by
    rw [Measure.real, Measure.real, μU, Measure.map_apply eX.symm.measurable (hA n)]
  have hdiff_eq : ∀ (γ : ΓU.{u}) (n : ℕ),
      μU.{v}.real (symmDiff (A n) ((fun x : XU.{v} => γ • x) '' A n)) =
        μ2.real (symmDiff (A' n) ((fun p : T2 => γ.down • p) '' A' n)) := by
    intro γ n
    have himg_pre : ((fun x : XU.{v} => γ • x) '' A n) = (fun x : XU.{v} => γ⁻¹ • x) ⁻¹' A n := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa [inv_smul_smul] using hy
      · intro hx; exact ⟨γ⁻¹ • x, hx, smul_inv_smul γ x⟩
    have himg_meas : MeasurableSet ((fun x : XU.{v} => γ • x) '' A n) := by
      rw [himg_pre]
      exact (hA n).preimage (measurePreserving_smul_ulift γ⁻¹).measurable
    have hpre_img : eX.symm ⁻¹' ((fun x : XU.{v} => γ • x) '' A n) =
        (fun p : T2 => γ.down • p) '' A' n := by
      ext p
      simp only [Set.mem_preimage, Set.mem_image, A']
      constructor
      · rintro ⟨x, hx, hxp⟩
        refine ⟨x.down, ?_, ?_⟩
        · cases x; exact hx
        · exact congrArg ULift.down hxp
      · rintro ⟨q, hq, rfl⟩
        exact ⟨ULift.up q, hq, rfl⟩
    rw [Measure.real, Measure.real, μU, Measure.map_apply eX.symm.measurable ((hA n).symmDiff himg_meas),
      Set.preimage_symmDiff, hpre_img]
  have hlimA : Tendsto (fun n => μ2.real (symmDiff (A' n) ((fun p : T2 => genA • p) '' A' n)))
      atTop (𝓝 0) := by
    have h := hinv (ULift.up genA)
    simp_rw [hdiff_eq] at h
    exact h
  have hlimB : Tendsto (fun n => μ2.real (symmDiff (A' n) ((fun p : T2 => genB • p) '' A' n)))
      atTop (𝓝 0) := by
    have h := hinv (ULift.up genB)
    simp_rw [hdiff_eq] at h
    exact h
  have hrhs : Tendsto (fun n =>
      32 * (μ2.real (symmDiff (A' n) ((fun p : T2 => genA • p) '' A' n)) +
            μ2.real (symmDiff (A' n) ((fun p : T2 => genB • p) '' A' n)))) atTop (𝓝 0) := by
    simpa using (hlimA.add hlimB).const_mul (32 : ℝ)
  refine squeeze_zero (fun n => ?_) (fun n => ?_) hrhs
  · have hnn : 0 ≤ μU.{v}.real (A n) := measureReal_nonneg
    have hle1 : μU.{v}.real (A n) ≤ 1 := by
      calc μU.{v}.real (A n) ≤ μU.{v}.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp [Measure.real]
    nlinarith
  · rw [hmeas_eq n]
    exact spectral_gap_set (hA' n)

theorem refute
    (h : ∀ (Γ : Type u) [Group Γ] [Countable Γ]
      (X : Type v) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [MulAction Γ X],
      OMA.S_mo_310695.StronglyErgodic Γ μ →
        ∀ (Y : Type w) [MetricSpace Y] [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y],
          letI : MeasurableSpace Y := borel Y
          ∀ σ : ℕ → X → Y,
            (∀ k, Measurable (σ k)) →
            (∀ᵐ x ∂μ, ∀ γ : Γ, Tendsto (fun k => dist (σ k x) (σ k (γ • x))) atTop (𝓝 0)) →
            ∀ᵐ p ∂(μ.prod μ), Tendsto (fun k => dist (σ k p.1) (σ k p.2)) atTop (𝓝 0)) :
    False := by
  let σU : ℕ → XU.{v} → YU.{w} := fun k x => ULift.up (σ k x.down)
  have hmeas_σU : ∀ k, @Measurable XU.{v} YU.{w} _ (borel YU.{w}) (σU k) := by
    intro k
    rw [← BorelSpace.measurable_eq (α := YU.{w})]
    exact (MeasurableEquiv.ulift (α := ℝ)).symm.measurable.comp ((measurable_σ k).comp eX.measurable)
  have hae_inv : ∀ᵐ x ∂μU.{v}, ∀ γ : ΓU.{u},
      Tendsto (fun k => dist (σU k x) (σU k (γ • x))) atTop (𝓝 0) :=
    ae_of_all _ fun x γ => tendsto_dist_σ_smul x.down γ.down
  have hres := h ΓU.{u} XU.{v} μU.{v} stronglyErgodic_ulift YU.{w} σU hmeas_σU hae_inv
  have hmp_prod : MeasurePreserving (Prod.map eX.symm eX.symm) (μ2.prod μ2) (μU.{v}.prod μU.{v}) :=
    measurePreserving_eX_symm.prod measurePreserving_eX_symm
  have hae2 : ∀ᵐ q ∂(μ2.prod μ2), Tendsto (fun k => dist (σ k q.1) (σ k q.2)) atTop (𝓝 0) :=
    hmp_prod.quasiMeasurePreserving.ae hres
  exact not_ae_tendsto_dist_σ hae2

end ULiftCounterexample

end Mo310695Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_310695.main) := by
  intro h
  exact Mo310695Disproof.refute h
