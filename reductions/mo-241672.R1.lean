import OMAStatements.S_mo_241672

/-! Credit: @bigdegenenergy.
Normalize the residue of a matrix in Γ₀(N) to a diagonal one using a right
translation. The identity residue acts trivially, leaving only nonidentity
diagonal residues for the arithmetic step. At level three it suffices to
construct a form with an integral expansion and coefficient 1 at q₃⁻¹.
-/

open UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup OMA.S_mo_241672 Filter
open scoped Manifold MatrixGroups ModularForm ENNReal Topology

namespace OMA.R_mo_241672_R1

/-- The exact coefficient formula for translations, including negative exponents. -/
def H1 : Prop :=
  ∀ (N : ℕ) (k m : ℤ), 0 < N → ∀ (f : UpperHalfPlane → ℂ) (a b : ℤ → ℂ),
    HasExpansion N f a → HasExpansion N (f ∣[k] (ModularGroup.T ^ m)) b →
    ∀ j : ℤ, b j = a j * Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (m : ℂ) / (N : ℂ))

/-- Arithmetic integrality for matrices with nonidentity diagonal residue. -/
def H2 : Prop :=
  ∀ (N : ℕ) (k : ℤ), 0 < N →
    ∀ (f : SlashInvariantForm (level N) k) (γ : SL(2, ℤ)),
      WeaklyHolomorphic N f → γ ∈ Gamma0 N →
      (γ 0 1 : ZMod N) = 0 → (γ 0 0 : ZMod N) ≠ 1 →
      ∀ a b : ℤ → ℂ, HasExpansion N f a →
        HasExpansion N ((f : UpperHalfPlane → ℂ) ∣[k] γ) b →
        (∀ j : ℤ, IsIntegral ℤ (a j)) → ∀ j : ℤ, IsIntegral ℤ (b j)

/-- The level-three construction, with no assertion about any translated expansion. -/
def H3 : Prop :=
  ∃ (f : SlashInvariantForm (level 3) 0) (a : ℤ → ℂ),
    WeaklyHolomorphic 3 f ∧ HasExpansion 3 f a ∧ IntegerCoeffs a ∧ a (-1) = 1

theorem phase_integral {N : ℕ} (hN : 0 < N) (j m : ℤ) :
    IsIntegral ℤ (Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (m : ℂ) / (N : ℂ))) := by
  apply IsIntegral.of_pow hN
  rw [← Complex.exp_nat_mul]
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [show (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (m : ℂ) / (N : ℂ)) =
      ((j * m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; field_simp,
    Complex.exp_int_mul_two_pi_mul_I]
  exact isIntegral_one

private theorem right_translate (γ : SL(2, ℤ)) (s : ℤ) :
    (γ * ModularGroup.T ^ s) 0 0 = γ 0 0 ∧
    (γ * ModularGroup.T ^ s) 0 1 = γ 0 0 * s + γ 0 1 ∧
    (γ * ModularGroup.T ^ s) 1 0 = γ 1 0 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]

private theorem diagonal_product {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    (γ 0 0 : ZMod N) * (γ 1 1 : ZMod N) = 1 := by
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using γ.property
  have hz := congrArg (fun x : ℤ => (x : ZMod N)) hd
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_one, Gamma0_mem.mp hγ,
    mul_zero, sub_zero] using hz

private theorem level_three_phase_im :
    (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) *
      ((1 : ℤ) : ℂ) / (3 : ℂ))).im ≠ 0 := by
  have hp : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [show (2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) * ((1 : ℤ) : ℂ) / (3 : ℂ)) =
      ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  exact neg_ne_zero.mpr hp.ne'

private theorem pad_expansion {N : ℕ} {f : UpperHalfPlane → ℂ} {a : ℤ → ℂ}
    {Y : ℝ} {d D : ℕ} (hd : d ≤ D) (hzero : ∀ j : ℤ, j < -(d : ℤ) → a j = 0)
    (h : ∀ τ : UpperHalfPlane, Y < τ.im → HasSum (fun n : ℕ =>
      let j := (n : ℤ) - d
      a j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (τ : ℂ) / (N : ℂ)))
      (f τ)) (τ : UpperHalfPlane) (hτ : Y < τ.im) :
    HasSum (fun n : ℕ => let j := (n : ℤ) - D
      a j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (τ : ℂ) / (N : ℂ)))
      (f τ) := by
  let g := fun n : ℕ => let j := (n : ℤ) - D
    a j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (τ : ℂ) / (N : ℂ))
  change HasSum g (f τ)
  have hz : ∑ i ∈ Finset.range (D - d), g i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hij : (i : ℤ) - D < -(d : ℤ) := by omega
    simp [g, hzero _ hij]
  apply (hasSum_nat_add_iff' (D - d)).mp
  rw [hz, sub_zero]
  apply (h τ hτ).congr_fun
  intro n
  have hn : ((n + (D - d) : ℕ) : ℤ) - (D : ℤ) = (n : ℤ) - d := by omega
  dsimp [g]
  push_cast only [Nat.cast_add] at hn
  rw [hn]

private theorem qParam_zpow (N : ℕ) (τ : UpperHalfPlane) (j : ℤ) :
    Function.Periodic.qParam (N : ℝ) (τ : ℂ) ^ j =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (τ : ℂ) / (N : ℂ)) := by
  rw [Function.Periodic.qParam, ← Complex.exp_int_mul]
  push_cast
  congr 1
  ring

private theorem shift_to_power_series (N D : ℕ) (τ : UpperHalfPlane) (a : ℤ → ℂ) (v : ℂ)
    (h : HasSum (fun n : ℕ => let j := (n : ℤ) - D
      a j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (τ : ℂ) / (N : ℂ))) v) :
    HasSum (fun n : ℕ => a ((n : ℤ) - D) * Function.Periodic.qParam (N : ℝ) (τ : ℂ) ^ n)
      (Function.Periodic.qParam (N : ℝ) (τ : ℂ) ^ D * v) := by
  let q := Function.Periodic.qParam (N : ℝ) (τ : ℂ)
  have hq : q ≠ 0 := Complex.exp_ne_zero _
  refine (h.mul_left (q ^ D)).congr_fun ?_
  intro n
  dsimp only
  rw [← qParam_zpow]
  change a ((n : ℤ) - D) * q ^ n = q ^ D * (a ((n : ℤ) - D) * q ^ ((n : ℤ) - D))
  rw [mul_left_comm, ← zpow_natCast q D, ← zpow_add₀ hq]
  simp

private theorem expansion_unique {N : ℕ} (hN : 0 < N) {f : UpperHalfPlane → ℂ}
    {a b : ℤ → ℂ} (ha : HasExpansion N f a) (hb : HasExpansion N f b) : a = b := by
  obtain ⟨d, Y, ha0, ha⟩ := ha
  obtain ⟨e, Z, hb0, hb⟩ := hb
  let D := max d e
  let W := max (max Y Z) 0
  let R := Real.exp (-2 * Real.pi * W / (N : ℝ))
  have hR : 0 < R := Real.exp_pos _
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  let C := fun n : ℕ => a ((n : ℤ) - D) - b ((n : ℤ) - D)
  have hz (q : ℂ) (hq : q ≠ 0) (hqr : ‖q‖ < R) :
      HasSum (fun n : ℕ => C n * q ^ n) 0 := by
    let z := Function.Periodic.invQParam (N : ℝ) q
    have hqz : Function.Periodic.qParam (N : ℝ) z = q :=
      Function.Periodic.qParam_right_inv hNr.ne' hq
    have hzW : W < z.im := (Function.Periodic.norm_qParam_lt_iff hNr W z).mp (hqz ▸ hqr)
    let τ : UpperHalfPlane := ⟨z, lt_of_le_of_lt (le_max_right _ _) hzW⟩
    have hτY : Y < τ.im := (le_trans (le_max_left _ _) (le_max_left _ _)).trans_lt hzW
    have hτZ : Z < τ.im := (le_trans (le_max_right _ _) (le_max_left _ _)).trans_lt hzW
    have hsa := shift_to_power_series N D τ a (f τ)
      (pad_expansion (le_max_left d e) ha0 ha τ hτY)
    have hsb := shift_to_power_series N D τ b (f τ)
      (pad_expansion (le_max_right d e) hb0 hb τ hτZ)
    have hqτ : Function.Periodic.qParam (N : ℝ) (τ : ℂ) = q := hqz
    simpa only [C, sub_mul, sub_self, hqτ] using hsa.sub hsb
  let p := FormalMultilinearSeries.ofScalars ℂ C
  let r : NNReal := ⟨R / 2, (half_pos hR).le⟩
  have hr : 0 < (r : ℝ) := half_pos hR
  have hrad : (r : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_tendsto (l := 0)
    have hrr : ‖((r : ℝ) : ℂ)‖ < R := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact half_lt_self hR
    have hr0 : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    simpa only [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hr.le, norm_zero] using
      (hz _ hr0 hrr).summable.tendsto_atTop_zero.norm
  have hp : HasFPowerSeriesAt p.sum p 0 :=
    (p.hasFPowerSeriesOnBall (lt_of_lt_of_le (by exact_mod_cast hr) hrad)).hasFPowerSeriesAt
  have hball : {q : ℂ | ‖q‖ < R} ∈ 𝓝 (0 : ℂ) := by
    simpa [Metric.ball, dist_zero_right] using Metric.ball_mem_nhds (0 : ℂ) hR
  have hpunct : p.sum =ᶠ[𝓝[≠] (0 : ℂ)] (fun _ => 0) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hball, self_mem_nhdsWithin] with q hq hq0
    change FormalMultilinearSeries.ofScalarsSum C q = 0
    simpa [FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul] using
      (hz q (by simpa using hq0) hq).tsum_eq
  have hzero : p.sum 0 = 0 := tendsto_nhds_unique
    (hp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' hpunct.symm)
  have he : ∀ᶠ q in 𝓝 (0 : ℂ), p.sum q = 0 := by
    filter_upwards [hball] with q hq
    by_cases hq0 : q = 0
    · simpa [hq0] using hzero
    · change FormalMultilinearSeries.ofScalarsSum C q = 0
      simpa [FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul] using (hz q hq0 hq).tsum_eq
  have hp0 := hp.eq_zero_of_eventually he
  have hC (n : ℕ) : C n = 0 := by
    have hcoef : (FormalMultilinearSeries.ofScalars ℂ C).coeff n =
        (0 : FormalMultilinearSeries ℂ ℂ ℂ).coeff n :=
      congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) hp0
    rw [FormalMultilinearSeries.coeff_ofScalars] at hcoef
    simpa [FormalMultilinearSeries.coeff] using hcoef
  funext j
  by_cases hj : j < -(D : ℤ)
  · have hdD : d ≤ D := le_max_left _ _
    have heD : e ≤ D := le_max_right _ _
    rw [ha0 j (by omega), hb0 j (by omega)]
  · let n := (j + (D : ℤ)).toNat
    have hn : (n : ℤ) - (D : ℤ) = j := by dsimp [n]; omega
    exact sub_eq_zero.mp (by simpa only [C, hn] using hC n)

/-- Verify the translation step: translate the series termwise and use Laurent uniqueness. -/
theorem translation_case : H1 := by
  intro N k m hN f a b ha hb j
  let c := fun i : ℤ => a i * Complex.exp
    (2 * (Real.pi : ℂ) * Complex.I * (i : ℂ) * (m : ℂ) / (N : ℂ))
  have hc : HasExpansion N (f ∣[k] (ModularGroup.T ^ m)) c := by
    obtain ⟨d, Y, ha0, ha⟩ := ha
    refine ⟨d, Y, fun i hi => by simp [c, ha0 i hi], ?_⟩
    intro τ hτ
    have him : (ModularGroup.T ^ m • τ).im = τ.im := ModularGroup.im_T_zpow_smul τ m
    have hs := ha (ModularGroup.T ^ m • τ) (him.symm ▸ hτ)
    have hslash : (f ∣[k] (ModularGroup.T ^ m)) τ = f (ModularGroup.T ^ m • τ) := by
      have hd : UpperHalfPlane.denom (ModularGroup.T ^ m : SL(2, ℤ)) (τ : ℂ) = 1 := by
        change ((↑((ModularGroup.T ^ m) 1 0 : ℤ) : ℝ) : ℂ) * (τ : ℂ) +
          ((↑((ModularGroup.T ^ m) 1 1 : ℤ) : ℝ) : ℂ) = 1
        simp [ModularGroup.coe_T_zpow]
      rw [ModularForm.SL_slash_apply, hd, one_zpow, mul_one]
    rw [hslash]
    apply hs.congr_fun
    intro n
    let i : ℤ := (n : ℤ) - d
    change c i * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (i : ℂ) * (τ : ℂ) / (N : ℂ)) =
      a i * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (i : ℂ) *
        ((ModularGroup.T ^ m • τ : UpperHalfPlane) : ℂ) / (N : ℂ))
    dsimp only [c]
    rw [ModularGroup.coe_T_zpow_smul_eq]
    rw [mul_add, add_div, Complex.exp_add]
    ring
  exact congrFun (expansion_unique hN hb hc) j

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_241672.main := by
  intro h1 h2 h3
  constructor
  · intro N k hN f γ hf hγ a b ha hb hai
    let s : ℤ := -(γ 0 1 * γ 1 1)
    let δ := γ * ModularGroup.T ^ s
    obtain ⟨h00, h01, h10⟩ := right_translate γ s
    have hδ : δ ∈ Gamma0 N := by
      rw [Gamma0_mem]
      change ((γ * ModularGroup.T ^ s) 1 0 : ZMod N) = 0
      rw [h10]
      exact Gamma0_mem.mp hγ
    have hbδ : (δ 0 1 : ZMod N) = 0 := by
      change ((γ * ModularGroup.T ^ s) 0 1 : ZMod N) = 0
      rw [h01]
      simp only [s, Int.cast_add, Int.cast_mul, Int.cast_neg]
      rw [mul_comm (γ 0 1 : ZMod N), mul_neg, ← mul_assoc, diagonal_product hγ, one_mul,
        neg_add_cancel]
    obtain ⟨c, hc⟩ := hf.2 δ
    have hci : ∀ j : ℤ, IsIntegral ℤ (c j) := by
      by_cases hd : (δ 0 0 : ZMod N) = 1
      · have hd11 := diagonal_product hδ
        rw [hd, one_mul] at hd11
        have hδ' : δ ∈ Gamma N := Gamma_mem.mpr ⟨hd, hbδ, Gamma0_mem.mp hδ, hd11⟩
        have hinv : ((f : UpperHalfPlane → ℂ) ∣[k] δ) = f :=
          SlashInvariantForm.slash_action_eqn f _ (by simpa [level] using hδ')
        rw [hinv] at hc
        have hsame : HasExpansion N ((f : UpperHalfPlane → ℂ) ∣[k] (ModularGroup.T ^ (0 : ℤ))) c := by
          simpa [SlashAction.slash_one] using hc
        intro j
        have hj := h1 N k 0 hN f a c ha hsame j
        simpa [show c j = a j by simpa using hj] using hai j
      · exact h2 N k hN f δ hf hδ hbδ hd a c ha hc hai
    have hback : δ * ModularGroup.T ^ (-s) = γ := by
      dsimp [δ]
      rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
    have hb' : HasExpansion N (((f : UpperHalfPlane → ℂ) ∣[k] δ) ∣[k] (ModularGroup.T ^ (-s))) b := by
      rw [← SlashAction.slash_mul, hback]
      exact hb
    intro j
    rw [h1 N k (-s) hN _ c b hc hb' j]
    exact (hci j).mul (phase_integral hN j (-s))
  · obtain ⟨f, a, hf, ha, hai, hlead⟩ := h3
    obtain ⟨b, hb⟩ := hf.2 ModularGroup.T
    refine ⟨f, ModularGroup.T, a, b, hf, (Gamma1_mem 3 _).mpr ?_, ha, hb, hai, ?_⟩
    · norm_num [ModularGroup.T]
    · intro hbi
      obtain ⟨c, hc⟩ := hbi (-1)
      have hb' : HasExpansion 3 ((f : UpperHalfPlane → ℂ) ∣[(0 : ℤ)] (ModularGroup.T ^ (1 : ℤ))) b := by
        simpa using hb
      have hp := h1 3 0 1 (by norm_num) f a b ha hb' (-1)
      rw [hlead, one_mul, hc] at hp
      exact level_three_phase_im (by simpa using (congrArg Complex.im hp).symm)

end OMA.R_mo_241672_R1
