import OMAStatements.S_oeis_a364789

open Finset Filter Topology ComplexConjugate intervalIntegral
open Real (log logb)
open Complex (I exp ofRealCLM)
open Int (fract)

namespace B

abbrev T := AddCircle (1:ℝ)
noncomputable def a (u : ℕ → ℂ) (N : ℕ) : ℂ := (∑ n ∈ range N, u n) / N
noncomputable def e (x : ℝ) : ℂ := exp (x * I)
noncomputable def c (u : ℕ → ℂ) (h n : ℕ) : ℂ := u (n + h) * conj (u n)
noncomputable def Q (x : ℝ) : ℝ := x ^ 2 * log x
noncomputable def F (x : ℕ → ℝ) (L : ℝ) (N : ℕ) : ℝ :=
  (((range N).filter fun n => fract (x n) ≤ L).card : ℝ) / N

lemma en (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I x
lemma ea (x y : ℝ) : e (x + y) = e x * e y := by simp [e, ← Complex.exp_add, add_mul]
lemma ec (x : ℝ) : conj (e x) = e (-x) := by simp [e, ← Complex.exp_conj, mul_neg, neg_mul]
lemma cn (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) (h n : ℕ) : ‖c u h n‖ ≤ 1 := by
  simpa [c] using mul_le_one₀ (hu _) (norm_nonneg _) (hu _)
lemma sb (u : ℕ → ℂ) (b : ℝ) (N : ℕ) (hu : ∀ n ∈ range N, ‖u n‖ ≤ b) : ‖∑ n ∈ range N, u n‖ ≤ N * b :=
  (norm_sum_le _ _).trans <| (sum_le_sum hu).trans_eq (by simp [nsmul_eq_mul])
lemma to0 (b : ℝ) : Tendsto (fun n : ℕ => b / n) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul b
lemma ces {u v : ℕ → ℂ} (h : Tendsto (fun n => u n - v n) atTop (𝓝 0)) :
    Tendsto (fun N => ‖a u N - a v N‖) atTop (𝓝 0) :=
  (tendsto_zero_iff_norm_tendsto_zero.1 h.cesaro_smul).congr fun N => by
    simp [a, sum_sub_distrib, Complex.real_smul, div_eq_inv_mul, ← mul_sub]

lemma sh (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) (N h : ℕ) :
    ‖∑ n ∈ range N, u (n + h) - ∑ n ∈ range N, u n‖ ≤ 2 * h := by
  have h1 := sum_range_add u h N; rw [add_comm h N] at h1; simp_rw [add_comm h] at h1
  rw [show ∑ n ∈ range N, u (n + h) - ∑ n ∈ range N, u n =
    ∑ k ∈ range h, u (N + k) - ∑ k ∈ range h, u k by linear_combination sum_range_add u N h - h1]
  exact (norm_sub_le _ _).trans (by linarith [sb _ 1 h fun k _ => hu (N + k), sb u 1 h fun k _ => hu k])

lemma sym_sum (g : ℕ → ℕ → ℝ) (hs : ∀ i j, g i j = g j i) (H : ℕ) :
    ∑ i ∈ range H, ∑ j ∈ range H, g i j =
      ∑ i ∈ range H, g i i + 2 * ∑ i ∈ range H, ∑ j ∈ range i, g i j := by
  induction H with
  | zero => simp
  | succ H ih =>
    simp_rw [sum_range_succ, sum_add_distrib]
    have : ∑ i ∈ range H, g i H = ∑ j ∈ range H, g H j := sum_congr rfl fun i _ => hs i H
    linarith

lemma vdc_lim (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) (δ : ℕ → ℝ)
    (hδ : ∀ h, 1 ≤ h → ∀ ε > 0, ∀ᶠ N in atTop, ‖a (c u h) N‖ ≤ δ h + ε)
    (hδ0 : Tendsto δ atTop (𝓝 0)) : Tendsto (a u) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hH0 := (to0 1).add (((hδ0.comp (tendsto_add_atTop_nat 1)).cesaro).const_mul 2)
  simp only [Function.comp, mul_zero, add_zero] at hH0
  obtain ⟨H, hH1, hH⟩ := ((hH0.eventually (gt_mem_nhds (show 0 < ε ^ 2 / 8 by positivity))).and
    (eventually_ge_atTop 1)).exists
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  set Sδ := ∑ k ∈ range H, δ (k + 1)
  filter_upwards [(eventually_all_finset (range H)).2 fun k _ => hδ (k + 1) (by omega) (ε ^ 2 / 32) (by positivity),
    (to0 (2 * H)).eventually (gt_mem_nhds (lt_min (by positivity : 0 < ε / 2) (by positivity : 0 < ε ^ 2 / 32))),
    eventually_ge_atTop 1] with N h1 h2 h3
  have hNr : (0:ℝ) < N := by exact_mod_cast h3
  set D := ∑ n ∈ range N, ∑ h ∈ range H, u (n + h)
  set q := D / ((H:ℂ) * N)
  have hdiff : ‖a u N - q‖ ≤ 2 * (H:ℝ) / N := by
    have hHc : (H:ℂ) ≠ 0 := by exact_mod_cast hHr.ne'
    have hNc : (N:ℂ) ≠ 0 := by exact_mod_cast hNr.ne'
    rw [show a u N - q = (∑ h ∈ range H, (∑ n ∈ range N, u n - ∑ n ∈ range N, u (n + h))) / ((H:ℂ) * N) by
        simp only [a, q, D, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
        rw [sum_comm (s := range N)]; field_simp,
      norm_div, show ‖(H:ℂ) * N‖ = H * N by simp, div_le_iff₀ (by positivity)]
    exact (sb _ (2 * H) H fun h hh => by
      rw [norm_sub_rev]; exact (sh u hu N h).trans (by gcongr; exact_mod_cast (mem_range.1 hh).le)).trans_eq
      (by field_simp)
  set S2 := ∑ n ∈ range N, ‖∑ h ∈ range H, u (n + h)‖ ^ 2
  have hcs : ‖D‖ ^ 2 ≤ N * S2 := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans <| by
    simpa [nsmul_eq_mul] using sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1:ℝ)) (fun n => ‖∑ h ∈ range H, u (n + h)‖)
  set C : ℕ → ℝ := fun h => ‖∑ n ∈ range N, c u h n‖
  set SC := ∑ k ∈ range H, C (k + 1)
  set g : ℕ → ℕ → ℝ := fun i j => ‖∑ n ∈ range N, u (n + i) * conj (u (n + j))‖
  have hgs (i j : ℕ) : g i j = g j i := by
    dsimp [g]; rw [← RCLike.norm_conj, map_sum]
    congr 1; exact sum_congr rfl fun n _ => by rw [map_mul, Complex.conj_conj, mul_comm]
  have hsq : S2 ≤ H * N + 2 * H * SC + 4 * (H:ℝ) ^ 3 := by
    have hle : S2 ≤ ∑ i ∈ range H, g i i + 2 * ∑ i ∈ range H, ∑ j ∈ range i, g i j := by
      rw [← sym_sum g hgs, show S2 = ‖(S2 : ℂ)‖ by
          rw [Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)],
        show (S2 : ℂ) = ∑ i ∈ range H, ∑ j ∈ range H, ∑ n ∈ range N, u (n + i) * conj (u (n + j)) by
          simp only [S2]; push_cast
          rw [sum_congr rfl fun n _ => by rw [← Complex.mul_conj', map_sum, sum_mul_sum], sum_comm]
          exact sum_congr rfl fun _ _ => sum_comm]
      exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    have hdiag : ∑ i ∈ range H, g i i ≤ H * N :=
      (sum_le_sum (g := fun _ => (N:ℝ)) fun i _ => by
        dsimp only [g]
        exact (sb _ 1 N fun n _ => by simpa using mul_le_one₀ (hu _) (norm_nonneg _) (hu _)).trans_eq
          (mul_one _)).trans_eq (by simp [nsmul_eq_mul])
    have hoff : ∑ i ∈ range H, ∑ j ∈ range i, g i j ≤ H * SC + 2 * (H:ℝ) ^ 3 := by
      refine (sum_le_sum (g := fun _ => SC + 2 * (H:ℝ) ^ 2) fun i hi => ?_).trans_eq (by simp [nsmul_eq_mul]; ring)
      have hiH := mem_range.1 hi
      refine (sum_le_sum (g := fun j => C (i - j) + 2 * (H:ℝ)) fun j hj => ?_).trans ?_
      · have hij := mem_range.1 hj
        rw [show g i j = ‖∑ n ∈ range N, c u (i - j) (n + j)‖ from congrArg (‖·‖) <|
          sum_congr rfl fun n _ => by simp only [c]; rw [show n + j + (i - j) = n + i by omega]]
        exact (sub_le_iff_le_add'.1 <| (norm_sub_norm_le _ _).trans (sh _ (cn u hu _) N j)).trans
          (by dsimp [C]; gcongr; exact_mod_cast (by omega : j ≤ H))
      · rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
          show ∑ j ∈ range i, C (i - j) = ∑ j ∈ range i, C (i - 1 - j + 1) from
            sum_congr rfl fun j hj => by have := mem_range.1 hj; congr 1; omega,
          sum_range_reflect (fun k => C (k + 1)) i]
        have h1' : ∑ k ∈ range i, C (k + 1) ≤ SC :=
          sum_le_sum_of_subset_of_nonneg (range_mono hiH.le) fun _ _ _ => norm_nonneg _
        nlinarith [show (i:ℝ) ≤ H by exact_mod_cast hiH.le]
    linarith
  have havg : SC ≤ N * (Sδ + H * (ε ^ 2 / 32)) :=
    (sum_le_sum (g := fun k => (N:ℝ) * (δ (k + 1) + ε ^ 2 / 32)) fun k hk => by
      have := h1 k hk; simp only [a, norm_div, Complex.norm_natCast, div_le_iff₀ hNr] at this; linarith).trans_eq
      (by rw [← mul_sum, sum_add_distrib]; simp [Sδ, nsmul_eq_mul])
  have hD : ‖q‖ < ε / 2 := lt_of_pow_lt_pow_left₀ 2 (by positivity) <| by
    have hD1 : ‖q‖ ^ 2 ≤ 1 / (H:ℝ) + 2 * ((H:ℝ)⁻¹ * Sδ) + ε ^ 2 / 16 + 4 * H / N := by
      rw [show ‖q‖ = ‖D‖ / (H * N) by simp [q], div_pow, div_le_iff₀ (by positivity)]
      have hsq' : S2 ≤ H * N + 2 * H * (N * (Sδ + H * (ε ^ 2 / 32))) + 4 * (H:ℝ) ^ 3 := hsq.trans (by gcongr)
      exact (hcs.trans (mul_le_mul_of_nonneg_left hsq' hNr.le)).trans_eq (by field_simp; ring)
    nlinarith [lt_of_lt_of_le h2 (min_le_right _ _), show 4 * (H:ℝ) / N = 2 * (2 * H / N) by ring]
  rw [dist_zero_right]; linarith [norm_sub_norm_le (a u N) q, lt_of_lt_of_le h2 (min_le_left _ _)]

lemma elip (x y : ℝ) : ‖e x - e y‖ ≤ |x - y| := by
  simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := e) (f' := fun t => e t * (1 * I)) (C := 1) (x := y) (y := x)
    (fun t _ => ((ofRealCLM.hasDerivAt (x := t)).mul_const I).cexp.hasDerivWithinAt)
    (fun t _ => by simp [en]) trivial trivial

lemma log_avg (γ : ℝ) (hγ : γ ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ‖a (fun n => e (γ * log n)) N‖ ≤ 1 / |γ| + ε := by
  have hne : (1:ℂ) + γ * I ≠ 0 := by intro h; simpa using congrArg Complex.re h
  set f : ℝ → ℂ := fun x => e (γ * log x)
  set G : ℝ → ℂ := fun x => (x:ℂ) * f x / (1 + γ * I)
  have hG (x : ℝ) (hx : 0 < x) : HasDerivAt G (f x) x := by
    have h1 := ((((Real.hasDerivAt_log hx.ne').const_mul γ).ofReal_comp).mul_const I).cexp
    exact (((ofRealCLM.hasDerivAt (x := x)).mul h1).div_const _).congr_deriv (by
      have : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      simp only [f, e, Complex.ofRealCLM_apply]; push_cast; field_simp [hne])
  have hdiff : Tendsto (fun n : ℕ => f n - (G (n + 1) - G n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (to0 |γ|)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnr : (0:ℝ) < n := by exact_mod_cast hn
    have hbd := (convex_Icc (n:ℝ) (n + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x => G x - x * f n) (f' := fun x => f x - f n) (C := |γ| / n)
      (fun x hx => ((hG x (by linarith [hx.1])).sub
        (((ofRealCLM.hasDerivAt (x := x)).mul_const (f n)).congr_deriv (by simp))).hasDerivWithinAt)
      (fun x hx => by
        calc ‖f x - f n‖ ≤ |γ * log x - γ * log n| := elip _ _
          _ = |γ| * log (x / n) := by
              rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hnr hx.1)),
                Real.log_div (by linarith [hx.1]) hnr.ne']
          _ ≤ |γ| * ((n + 1) / n - 1) := by
              gcongr; exact (Real.log_le_sub_one_of_pos (div_pos (by linarith [hx.1]) hnr)).trans (by gcongr; exact hx.2)
          _ = |γ| / n := by field_simp; ring)
      (Set.left_mem_Icc.2 (by linarith)) (Set.right_mem_Icc.2 (by linarith))
    simpa [norm_sub_rev, show G (n + 1) - (n + 1) * f n - (G n - n * f n) = G (n + 1) - G n - f n by ring] using hbd
  filter_upwards [(ces hdiff).eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with N hN hN0
  have hNc : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN0.ne'
  have hav : a (fun i : ℕ => G (i + 1) - G i) N = f N / (1 + γ * I) := by
    rw [a, show ∑ i ∈ range N, (G (i + 1) - G i) = G N - G 0 by simpa using sum_range_sub (fun i : ℕ => G i) N]
    simp [G]; field_simp
  have hgn : ‖a (fun i : ℕ => G (i + 1) - G i) N‖ ≤ 1 / |γ| := by
    rw [hav, norm_div, en]
    exact one_div_le_one_div_of_le (abs_pos.2 hγ) (by simpa using Complex.abs_im_le_norm ((1:ℂ) + γ * I))
  linarith [norm_sub_norm_le (a (fun n => f n) N) (a (fun i : ℕ => G (i + 1) - G i) N)]

lemma second_diff (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    Tendsto (fun n : ℕ => Q (n + s + r) - Q (n + s) - (Q (n + r) - Q n) - 2 * r * s * log n)
      atTop (𝓝 (3 * r * s)) := by
  set dQ : ℝ → ℝ := fun x => 2 * x * log x + x
  have hQ (x : ℝ) (hx : 0 < x) : HasDerivAt Q (dQ x) x :=
    ((hasDerivAt_pow 2 x).mul (Real.hasDerivAt_log hx.ne')).congr_deriv (by dsimp [dQ]; field_simp)
  have hQ' (x : ℝ) (hx : 0 < x) : HasDerivAt dQ (2 * log x + 3) x :=
    ((((hasDerivAt_id' x).const_mul 2).mul (Real.hasDerivAt_log hx.ne')).add (hasDerivAt_id' x)).congr_deriv
      (by field_simp; ring)
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ (to0 (2 * r * s * (s + r)))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hrr : (0:ℝ) < r := by exact_mod_cast hr
  have hsr : (0:ℝ) < s := by exact_mod_cast hs
  set f : ℝ → ℝ := fun x => Q (x + r) - Q x
  have hf (x : ℝ) (hx : 0 < x) : HasDerivAt f (dQ (x + r) - dQ x) x := by
    have h1 := (hQ (x + r) (by linarith)).comp x ((hasDerivAt_id' x).add_const (r:ℝ))
    exact (h1.congr_deriv (mul_one _)).sub (hQ x hx)
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope f (fun x => dQ (x + r) - dQ x) (by linarith : (n:ℝ) < n + s)
    (fun x hx => (hf x (by linarith [hx.1])).continuousAt.continuousWithinAt) (fun x hx => hf x (by linarith [hx.1]))
  obtain ⟨η, hη, hηe⟩ := exists_hasDerivAt_eq_slope dQ (fun x => 2 * log x + 3) (by linarith : ξ < ξ + r)
    (fun x hx => (hQ' x (by linarith [hx.1, hξ.1])).continuousAt.continuousWithinAt)
    (fun x hx => hQ' x (by linarith [hx.1, hξ.1]))
  rw [add_sub_cancel_left] at hξe hηe
  have e1 : f (n + s) - f n = r * s * (2 * log η + 3) := by
    rw [show dQ (ξ + r) - dQ ξ = r * (2 * log η + 3) by rw [hηe]; field_simp] at hξe
    field_simp at hξe; linarith
  have hη0 : 0 < η := by linarith [hξ.1, hη.1]
  change ‖f (n + s) - f n - 2 * r * s * log n - 3 * r * s‖ ≤ _
  rw [e1, show r * s * (2 * log η + 3) - 2 * r * s * log n - 3 * r * s = 2 * r * s * log (η / n) by
      rw [Real.log_div hη0.ne' hnr.ne']; ring,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
      (Real.log_nonneg ((one_le_div hnr).2 (by linarith [hξ.1, hη.1]))))]
  exact (mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos (by positivity)).trans
    (show η / n - 1 ≤ (n + s + r) / n - 1 by gcongr; linarith [hξ.2, hη.2])) (by positivity)).trans_eq
    (by field_simp; ring)

theorem weyl_sum (A : ℝ) (hA : A ≠ 0) : Tendsto (a (fun n => e (A * Q n))) atTop (𝓝 0) := by
  set u : ℕ → ℂ := fun n => e (A * Q n)
  have hu (n) : ‖u n‖ ≤ 1 := (en _).le
  refine vdc_lim u hu (fun _ => 0) (fun r hr ε hε => ?_) tendsto_const_nhds
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  have hstep : Tendsto (a (c u r)) atTop (𝓝 0) := by
    refine vdc_lim _ (cn u hu r) (fun s => 1 / (2 * |A| * r) / s) (fun s hs ε hε => ?_) (to0 _)
    have hs0 : (0:ℝ) < s := by exact_mod_cast hs
    set γ : ℝ := A * (2 * r * s)
    set D : ℕ → ℝ := fun n => Q (n + s + r) - Q (n + s) - (Q (n + r) - Q n)
    have hd : Tendsto (fun n : ℕ => c (c u r) s n - e (A * (3 * r * s)) * e (γ * log n)) atTop (𝓝 0) := by
      have h1 := (((by unfold e; fun_prop : Continuous e).tendsto _).comp
        ((second_diff r s hr hs).const_mul A)).sub_const (e (A * (3 * r * s)))
      rw [sub_self, tendsto_zero_iff_norm_tendsto_zero] at h1
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine h1.congr fun n => ?_
      rw [show c (c u r) s n - e (A * (3 * r * s)) * e (γ * log n) =
          (e (A * (D n - 2 * r * s * log n)) - e (A * (3 * r * s))) * e (γ * log n) by
          simp only [c, u, ec, ← ea, sub_mul]; congr 2; push_cast; simp only [D, γ]; ring,
        norm_mul, en, mul_one]; rfl
    filter_upwards [(ces hd).eventually (gt_mem_nhds (show 0 < ε / 2 by positivity)),
      log_avg γ (by positivity) (ε / 2) (by positivity)] with N h1 h2
    have hmul : ‖a (fun n => e (A * (3 * r * s)) * e (γ * log n)) N‖ = ‖a (fun n => e (γ * log n)) N‖ := by
      simp [a, ← mul_sum, en]
    rw [show 1 / (2 * |A| * r) / s = 1 / |γ| by
      simp only [γ, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * r * s)]; field_simp]
    linarith [norm_sub_norm_le (a (c (c u r) s) N) (a (fun n => e (A * (3 * r * s)) * e (γ * log n)) N)]
  filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.1 hstep).eventually (gt_mem_nhds hε)] with N hN; linarith

section weyl
variable (x : ℕ → ℝ) (hx : ∀ k : ℤ, k ≠ 0 → Tendsto (a (fun n => e (2 * Real.pi * k * x n))) atTop (𝓝 0))

include hx in
lemma good_all (f : C(T, ℂ)) : Tendsto (a (fun n => f (x n))) atTop (𝓝 (∫ y in (0:ℝ)..1, f y)) := by
  let J (g : C(T, ℂ)) : ℂ := ∫ y in (0:ℝ)..1, g y
  let A (g : C(T, ℂ)) (N : ℕ) : ℂ := a (fun n => g (x n)) N
  let S := Submodule.span ℂ (Set.range (fourier : ℤ → C(T, ℂ)))
  have hi (g : C(T, ℂ)) := (g.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1 (μ := MeasureTheory.volume)
  have hspan : ∀ g ∈ S, Tendsto (A g) atTop (𝓝 (J g)) := fun g hg => by
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨k, rfl⟩ := hg
      have ef (y : ℝ) : (fourier k : C(T, ℂ)) y = e (2 * Real.pi * k * y) := by
        rw [fourier_coe_apply]; unfold e; congr 1; push_cast; ring
      dsimp only [A, J]; simp_rw [ef]
      by_cases hk : k = 0
      · subst hk; simpa [e] using tendsto_const_nhds.congr'
          (by filter_upwards [eventually_gt_atTop 0] with N hN; simp [a, hN.ne'])
      · rw [show ∫ y in (0:ℝ)..1, e (2 * Real.pi * k * y) = 0 by
          have : ∀ y : ℝ, e (2 * Real.pi * k * y) = exp ((2 * Real.pi * k * I) * y) := fun y => by
            unfold e; congr 1; push_cast; ring
          simp_rw [this]; rw [integral_exp_mul_complex (by simp [hk, Real.pi_ne_zero])]
          simp [show exp (2 * Real.pi * k * I) = 1 from Complex.exp_eq_one_iff.2 ⟨k, by ring⟩]]
        exact hx k hk
    | zero => exact tendsto_const_nhds.congr fun N => by simp [A, J, a]
    | add g h _ _ hg hh =>
      rw [show J (g + h) = J g + J h from integral_add (hi g) (hi h)]
      exact (hg.add hh).congr fun N => by simp [A, a, sum_add_distrib, add_div]
    | smul c g _ hg =>
      rw [show J (c • g) = c * J g from integral_const_mul c _]
      exact (hg.const_mul c).congr fun N => by simp [A, a, mul_div_assoc', mul_sum]
  rw [Metric.tendsto_nhds]; intro ε hε
  have hf : f ∈ closure (S : Set C(T, ℂ)) := by
    change f ∈ S.topologicalClosure; rw [show S.topologicalClosure = ⊤ from span_fourier_closure_eq_top]; trivial
  obtain ⟨g, hg, hgf⟩ := Metric.mem_closure_iff.1 hf (ε / 3) (by positivity)
  have hpt (y) : ‖f y - g y‖ ≤ ε / 3 := by rw [← dist_eq_norm]; exact (ContinuousMap.dist_apply_le_dist y).trans hgf.le
  filter_upwards [Metric.tendsto_nhds.1 (hspan g hg) (ε / 3) (by positivity), eventually_gt_atTop 0] with N h1 hNp
  rw [dist_eq_norm] at h1
  have h2 : ‖A f N - A g N‖ ≤ ε / 3 := by
    rw [show A f N - A g N = a (fun n => f (x n) - g (x n)) N by simp [A, a, sum_sub_distrib, sub_div],
      a, norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast hNp)]
    linarith [sb (fun n => f (x n) - g (x n)) (ε / 3) N fun n _ => hpt (x n)]
  have h3 : ‖J g - J f‖ ≤ ε / 3 := by
    rw [show J g - J f = ∫ y in (0:ℝ)..1, (g y - f y) from (integral_sub (hi g) (hi f)).symm]
    simpa using norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := ε / 3) fun y _ => by
      rw [norm_sub_rev]; exact hpt _
  change dist (A f N) (J f) < ε
  rw [dist_eq_norm, show A f N - J f = (A f N - A g N) + (A g N - J g) + (J g - J f) by ring]
  refine (norm_add_le _ _).trans_lt ?_
  linarith [norm_add_le (A f N - A g N) (A g N - J g)]

include hx in
lemma upper_freq (L : ℝ) (h0 : 0 ≤ L) (h1 : L < 1) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, F x L N ≤ L + η := by
  have : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  set ε := min ((1 - L) / 2) (η / 3)
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε ≤ (1 - L) / 2 := min_le_left _ _
  set g : ℝ → ℝ := fun y => max 0 (min 1 (1 - min (y - L) (1 - y) / ε))
  have hgc : Continuous g := by fun_prop
  have hg01 : g 0 = g 1 := by
    have : min (-L) 1 / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg ((min_le_left _ _).trans (by linarith)) hε0.le
    simp [g, min_eq_right (by linarith : (0:ℝ) ≤ 1 - L), min_eq_left (by linarith : (1:ℝ) ≤ 1 - min (-L) 1 / ε)]
  set G : T → ℂ := AddCircle.liftIco 1 0 (fun y => (g y : ℂ))
  have hval (y : ℝ) : G y = (g (fract y) : ℂ) := by
    rw [show (y : T) = (fract y : ℝ) by
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨⌊y⌋, by simp [Int.self_sub_fract]⟩]
    dsimp [G]; exact AddCircle.liftIco_coe_apply (by simp [Int.fract_nonneg, Int.fract_lt_one])
  have h := good_all x hx ⟨G, AddCircle.liftIco_continuous (by rw [zero_add, hg01])
    (Complex.continuous_ofReal.comp hgc).continuousOn⟩
  simp only [ContinuousMap.coe_mk, hval] at h
  rw [integral_congr (g := fun y => (g y : ℂ)) fun y hy => by
    rw [Set.uIcc_of_le zero_le_one] at hy
    rcases hy.2.eq_or_lt with rfl | hlt
    · simp [hg01]
    · rw [Int.fract_eq_self.2 ⟨hy.1, hlt⟩], intervalIntegral.integral_ofReal] at h
  have hgood := (Complex.continuous_re.tendsto _).comp h; rw [Complex.ofReal_re] at hgood
  have hint_le : ∫ y in (0:ℝ)..1, g y ≤ L + 2 * ε := by
    have hi (u v : ℝ) := hgc.intervalIntegrable u v (μ := MeasureTheory.volume)
    have hle (u v : ℝ) (h : u ≤ v) : ∫ y in u..v, g y ≤ v - u := by
      simpa using integral_mono_on h (hi u v) intervalIntegrable_const fun _ _ => max_le zero_le_one (min_le_left _ _)
    rw [← integral_add_adjacent_intervals (hi 0 (L + ε)) (hi (L + ε) 1),
      ← integral_add_adjacent_intervals (hi (L + ε) (1 - ε)) (hi (1 - ε) 1),
      show ∫ y in (L + ε)..(1 - ε), g y = 0 by
        rw [integral_congr (g := fun _ => (0:ℝ)) fun y hy => by
          rw [Set.uIcc_of_le (by linarith)] at hy
          have : 1 - min (y - L) (1 - y) / ε ≤ 0 := by
            rw [sub_nonpos, le_div_iff₀ hε0]; exact le_min (by linarith [hy.1]) (by linarith [hy.2])
          exact max_eq_left ((min_le_right _ _).trans this)]; simp]
    linarith [hle 0 (L + ε) (by linarith), hle (1 - ε) 1 (by linarith)]
  filter_upwards [hgood.eventually (gt_mem_nhds (show (∫ y in (0:ℝ)..1, g y) < L + η by
    linarith [min_le_right ((1 - L) / 2) (η / 3)]))] with N hN
  simp only [Function.comp, a, ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    Complex.ofReal_re] at hN
  refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans hN.le
  rw [card_filter, Nat.cast_sum]
  refine sum_le_sum fun n _ => ?_
  split_ifs with hp
  · push_cast
    have : min (fract (x n) - L) (1 - fract (x n)) / ε ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg ((min_le_left _ _).trans (by linarith)) hε0.le
    exact le_max_of_le_right (le_min le_rfl (by linarith))
  · simp [g]

include hx in
theorem freq (L : ℝ) (h0 : 0 ≤ L) (h1 : L < 1) : Tendsto (F x L) atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]; intro η hη
  have hlo : ∀ᶠ N : ℕ in atTop, L - η / 2 ≤ F x L N := by
    rcases h0.eq_or_lt with rfl | h0'
    · exact Eventually.of_forall fun N => le_trans (show (0:ℝ) - η / 2 ≤ 0 by linarith) (by dsimp [F]; positivity)
    · have hy (k : ℤ) (hk : k ≠ 0) : Tendsto (a fun n => e (2 * Real.pi * k * (x n - L))) atTop (𝓝 0) := by
        simpa using ((hx k hk).const_mul (e (-(2 * Real.pi * k * L)))).congr fun N => by
          simp only [a, mul_div_assoc', mul_sum]; congr 1
          exact sum_congr rfl fun n _ => by rw [← ea]; congr 1; ring
      filter_upwards [upper_freq (fun n => x n - L) hy (1 - L) (by linarith) (by linarith) (η / 2) (by positivity),
        eventually_gt_atTop 0] with N hN hN0
      have hNr : (0:ℝ) < N := by exact_mod_cast hN0
      set M := ((range N).filter fun n => L < fract (x n)).card
      have hsub : (M : ℝ) / N ≤ F (fun n => x n - L) (1 - L) N := by
        dsimp only [F]; refine div_le_div_of_nonneg_right (Nat.cast_le.2 <| card_le_card fun n hn => ?_) hNr.le
        simp only [mem_filter] at hn ⊢; refine ⟨hn.1, ?_⟩
        have hfl : ⌊x n - L⌋ = ⌊x n⌋ := Int.floor_eq_iff.2
          ⟨by rw [fract] at hn; linarith [hn.2], by linarith [Int.lt_floor_add_one (x n)]⟩
        rw [fract, hfl]; linarith [Int.lt_floor_add_one (x n)]
      have hsum : F x L N + (M : ℝ) / N = 1 := by
        have := card_filter_add_card_filter_not (s := range N) (fun n => fract (x n) ≤ L)
        simp only [not_le, card_range] at this
        dsimp [F]; rw [← add_div, ← Nat.cast_add, this, div_self hNr.ne']
      linarith
  filter_upwards [upper_freq x hx L h0 h1 (η / 2) (by positivity), hlo] with N u1 l1
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end weyl

end B

open B OMA.S_oeis_a364789 in
theorem OMA.solution : type_of% @OMA.S_oeis_a364789.main := by
  intro t ht
  have hl10 : 0 < log 10 := Real.log_pos (by norm_num)
  have ht0 : 0 < t := by linarith [ht.1]
  have hx (k : ℤ) (hk : k ≠ 0) : Tendsto (a fun n => e (2 * Real.pi * k * (Q n / log 10))) atTop (𝓝 0) := by
    refine (weyl_sum (2 * Real.pi * k / log 10) (by simp [hk, Real.pi_ne_zero, hl10.ne'])).congr fun N => ?_
    simp only [a]; congr 1; exact sum_congr rfl fun n _ => by congr 1; ring
  refine (freq (fun n => Q n / log 10) hx _ (Real.logb_nonneg (by norm_num) ht.1)
    (by rw [Real.logb_lt_iff_lt_rpow (by norm_num) ht0, Real.rpow_one]; exact ht.2)).congr fun N => ?_
  dsimp [F]; congr 3; ext n
  simp only [mem_filter, and_congr_right_iff]; intro _
  have hterm : 0 < term n := by unfold term; rcases n with _ | n <;> [norm_num; positivity]
  have hlog : log (term n) = Q n := by unfold term Q; push_cast; rw [Real.log_pow, Real.log_pow]; ring
  generalize term n = m at hterm hlog
  have hmr : (0:ℝ) < m := by exact_mod_cast hterm
  have hfl : ⌊logb 10 (m:ℝ)⌋ = (Nat.log 10 m : ℤ) := by
    simpa [Int.log_natCast] using Real.floor_logb_natCast (b := 10) (r := (m:ℝ)) hmr.le
  unfold significand
  rw [Nat.length_digits 10 m (by norm_num) hterm.ne', Nat.add_sub_cancel, ← hlog,
    show log (m:ℝ) / log 10 = logb 10 m from rfl, fract, hfl,
    show logb 10 m - ((Nat.log 10 m : ℤ) : ℝ) = logb 10 ((m:ℝ) / 10 ^ Nat.log 10 m) by
      rw [Real.logb_div hmr.ne' (by positivity), Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; push_cast; ring,
    Real.logb_le_logb (by norm_num) (by positivity) ht0]
