import OMAStatements.S_mo_492695
import Mathlib

open MeasureTheory Set Metric
open scoped BigOperators RealInnerProductSpace
open OMA.S_mo_492695

namespace OMA.P_mo_492695

private theorem gaussian_half (k : ℕ) :
    (∫ x : ℝ in Ioi 0, x ^ k * Real.exp (-(x ^ 2))) =
      (1 / 2) * Real.Gamma (((k : ℝ) + 1) / 2) := by
  simpa only [Real.rpow_natCast, Real.rpow_two] using
    (integral_rpow_mul_exp_neg_rpow (p := 2) (q := (k : ℝ)) (by norm_num)
      (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg k)))

private theorem gaussian_line (k : ℕ) :
    (∫ x : ℝ, x ^ k * Real.exp (-(x ^ 2))) = gaussianMoment k := by
  have hI : Integrable (fun x : ℝ => x ^ k * Real.exp (-(x ^ 2))) := by
    simpa only [Real.rpow_natCast, neg_mul, one_mul] using
      (integrable_rpow_mul_exp_neg_mul_sq (b := 1) (s := (k : ℝ)) (by norm_num)
        (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg k)))
  have hneg :
      (∫ x : ℝ in Iic 0, x ^ k * Real.exp (-(x ^ 2))) =
        (-1 : ℝ) ^ k * ∫ x : ℝ in Ioi 0, x ^ k * Real.exp (-(x ^ 2)) := by
    calc
      _ = ∫ x : ℝ in Ioi 0, (-x) ^ k * Real.exp (-((-x) ^ 2)) := by
        simpa only [neg_zero] using
          (integral_comp_neg_Ioi (0 : ℝ) (fun x => x ^ k * Real.exp (-(x ^ 2)))).symm
      _ = ∫ x : ℝ in Ioi 0, (-1 : ℝ) ^ k * (x ^ k * Real.exp (-(x ^ 2))) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x _
        dsimp only
        rw [neg_sq, neg_pow x k, mul_assoc]
      _ = _ := integral_const_mul _ _
  rw [← integral_add_compl measurableSet_Iic hI, compl_Iic, hneg, gaussian_half, gaussianMoment]
  ring

private theorem gaussian_coordinates {N : ℕ} (d : Fin N →₀ ℕ) :
    (∫ x : Space N, Real.exp (-(‖x‖ ^ 2)) * ∏ i, (x i) ^ d i) =
      ∏ i, gaussianMoment (d i) := by
  rw [← (PiLp.volume_preserving_toLp (Fin N)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin N → ℝ)).measurableEmbedding]
  calc
    _ = ∫ x : Fin N → ℝ, ∏ i, ((x i) ^ d i * Real.exp (-((x i) ^ 2))) := by
      apply integral_congr_ae
      filter_upwards [] with x
      change Real.exp (-(‖WithLp.toLp 2 x‖ ^ 2)) * (∏ i, (x i) ^ d i) =
        ∏ i, ((x i) ^ d i * Real.exp (-((x i) ^ 2)))
      rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib, Real.exp_sum,
        Finset.prod_mul_distrib, mul_comm]
    _ = _ := by
      rw [integral_fintype_prod_volume_eq_prod
        (fun i (x : ℝ) => x ^ d i * Real.exp (-(x ^ 2)))]
      exact Finset.prod_congr rfl (fun i _ => gaussian_line (d i))

private theorem gaussian_radial (N k : ℕ) (hN : 0 < N) :
    (∫ r : Ioi (0 : ℝ), Real.exp (-(r.1 ^ 2)) * r.1 ^ k
      ∂Measure.volumeIoiPow (N - 1)) =
      (1 / 2) * Real.Gamma (((N : ℝ) + (k : ℝ)) / 2) := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (measurable_subtype_coe.pow_const _).real_toNNReal,
    integral_subtype_comap measurableSet_Ioi (fun r : ℝ =>
      Real.toNNReal (r ^ (N - 1)) • (Real.exp (-(r ^ 2)) * r ^ k))]
  calc
    _ = ∫ r : ℝ in Ioi 0, r ^ (N - 1 + k) * Real.exp (-(r ^ 2)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hr) _), smul_eq_mul,
        pow_add]
      ring
    _ = _ := by
      have hd : ((↑(N - 1 + k) : ℝ) + 1) = (N : ℝ) + k := by
        rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        ring
      rw [gaussian_half, hd]

private theorem gaussian_polar {N : ℕ} (hN : 0 < N) (d : Fin N →₀ ℕ) :
    (∫ x : Space N, Real.exp (-(‖x‖ ^ 2)) * ∏ i, (x i) ^ d i) =
    (∫ x : UnitSphere N, ∏ i, ((x : Space N) i) ^ d i
      ∂(volume : Measure (Space N)).toSphere) *
      ((1 / 2) * Real.Gamma (((N : ℝ) + ∑ i, (d i : ℝ)) / 2)) := by
  let μ : Measure (Space N) := volume
  let e := homeomorphUnitSphereProd (Space N)
  let f : Space N → ℝ := fun x => Real.exp (-(‖x‖ ^ 2)) * ∏ i, (x i) ^ d i
  have hdim : Module.finrank ℝ (Space N) = N := finrank_euclideanSpace_fin
  letI : Nontrivial (Space N) := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    rw [hdim]
    exact hN)
  have he : MeasurePreserving e (μ.comap Subtype.val)
      (μ.toSphere.prod (Measure.volumeIoiPow (N - 1))) := by
    simpa only [hdim] using μ.measurePreserving_homeomorphUnitSphereProd
  calc
    (∫ x, f x ∂μ) = ∫ x : ({0}ᶜ : Set (Space N)), f (x : Space N) ∂μ.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫ z, f ((e.symm z).1) ∂μ.toSphere.prod (Measure.volumeIoiPow (N - 1)) := by
      simpa only [Homeomorph.symm_apply_apply] using
        he.integral_comp e.measurableEmbedding (fun z => f (e.symm z).1)
    _ = ∫ z : UnitSphere N × Ioi (0 : ℝ),
        (∏ i, ((z.1 : Space N) i) ^ d i) *
          (Real.exp (-(z.2.1 ^ 2)) * z.2.1 ^ (∑ i, d i))
        ∂μ.toSphere.prod (Measure.volumeIoiPow (N - 1)) := by
      apply integral_congr_ae
      filter_upwards [] with z
      rcases z with ⟨x, r⟩
      have hx : ‖(x : Space N)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
      dsimp only [f, e]
      rw [homeomorphUnitSphereProd_symm_apply_coe, norm_smul, Real.norm_eq_abs,
        abs_of_pos r.2, hx, mul_one]
      simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      ring
    _ = (∫ x : UnitSphere N, ∏ i, ((x : Space N) i) ^ d i ∂μ.toSphere) *
        (∫ r : Ioi (0 : ℝ), Real.exp (-(r.1 ^ 2)) * r.1 ^ (∑ i, d i)
          ∂Measure.volumeIoiPow (N - 1)) :=
      integral_prod_mul (fun x : UnitSphere N => ∏ i, ((x : Space N) i) ^ d i)
        (fun r : Ioi (0 : ℝ) => Real.exp (-(r.1 ^ 2)) * r.1 ^ (∑ i, d i))
    _ = _ := by rw [gaussian_radial N _ hN, Nat.cast_sum]

private theorem integrate_monomial {N : ℕ} (hN : 0 < N) (d : Fin N →₀ ℕ) :
    (∫ x : UnitSphere N, ∏ i, ((x : Space N) i) ^ d i
      ∂(volume : Measure (Space N)).toSphere) = sphereMoment d := by
  have hgamma : 0 < (1 / 2 : ℝ) * Real.Gamma (((N : ℝ) + ∑ i, (d i : ℝ)) / 2) :=
    mul_pos (by norm_num) (Real.Gamma_pos_of_pos (by positivity))
  unfold sphereMoment
  apply (eq_div_iff hgamma.ne').2
  rw [← gaussian_polar hN d, gaussian_coordinates]

theorem integrate_polynomial {N : ℕ} (hN : 0 < N) (p : MvPolynomial (Fin N) ℝ) :
    (∫ x : UnitSphere N, MvPolynomial.eval (fun i => (x : Space N) i) p
      ∂(volume : Measure (Space N)).toSphere) =
      ∑ d ∈ p.support, p.coeff d * sphereMoment d := by
  classical
  letI : CompactSpace (UnitSphere N) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hc (i : Fin N) : Continuous (fun x : UnitSphere N => (x : Space N) i) :=
    (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
  have hi (d : Fin N →₀ ℕ) :
      Integrable (fun x : UnitSphere N => p.coeff d * ∏ i, ((x : Space N) i) ^ d i)
        (volume : Measure (Space N)).toSphere := by
    have hcont : Continuous (fun x : UnitSphere N =>
        p.coeff d * ∏ i, ((x : Space N) i) ^ d i) :=
      continuous_const.mul (continuous_finsetProd _ (fun i _ => (hc i).pow (d i)))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [MvPolynomial.eval_eq']
  rw [integral_finsetSum _ (fun d _ => hi d)]
  exact Finset.sum_congr rfl (fun d _ => by rw [integral_const_mul, integrate_monomial hN d])

end OMA.P_mo_492695

open OMA.P_mo_492695

theorem OMA.solution : type_of% @OMA.S_mo_492695.main := by
  intro N hN u v n m
  let p := integrandPolynomial (u : Space N) (v : Space N) n m
  have heval (x : UnitSphere N) :
      MvPolynomial.eval (fun i => (x : Space N) i) p =
        (1 + ⟪(u : Space N), (x : Space N)⟫) ^ n *
        (1 + ⟪(v : Space N), (x : Space N)⟫) ^ m := by
    simp [p, integrandPolynomial, map_sum, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  simp_rw [← heval]
  exact integrate_polynomial hN p
