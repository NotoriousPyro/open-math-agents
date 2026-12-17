import OMAStatements.S_oeis_a210065

open OMA.S_oeis_a210065 Finset Real

private noncomputable def θ (q : ℝ) : ℝ := ∑' n : ℤ, q ^ (n.natAbs ^ 2)

private lemma summable_norm_θ {q : ℝ} (hq : |q| < 1) :
    Summable fun n : ℤ => ‖q ^ (n.natAbs ^ 2)‖ := by
  have hg := summable_geometric_of_lt_one (abs_nonneg q) hq
  refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
    simpa [norm_pow, Real.norm_eq_abs] using
      pow_le_pow_of_le_one (abs_nonneg q) hq.le (Nat.le_self_pow two_ne_zero n.natAbs))
    (summable_int_iff_summable_nat_and_neg.2 ⟨by simpa using hg, by simpa using hg⟩)

private lemma sq_mod_two (a : ℕ) : a ^ 2 % 2 = a % 2 := by
  rw [sq, Nat.mul_mod]; rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]

private lemma pow_add_neg_pow_of_odd {q : ℝ} {k : ℕ} (hk : k % 2 = 1) :
    q ^ k + (-q) ^ k = 0 := by
  rw [← Nat.div_add_mod k 2, hk, pow_add, pow_add, pow_mul, pow_mul]; ring

private lemma θ_add_neg {q : ℝ} (hq : |q| < 1) : θ q + θ (-q) = 2 * θ (q ^ 4) := by
  have h1 := (summable_norm_θ hq).of_norm
  have h2 := (summable_norm_θ (q := -q) (by simpa)).of_norm
  rw [θ, θ, ← h1.tsum_add h2, θ, ← tsum_mul_left]
  rw [← (((show Function.Injective (fun k : ℤ => 2 * k) from fun _ _ h => by dsimp at h; omega).hasSum_iff
    (f := fun n : ℤ => q ^ (n.natAbs ^ 2) + (-q) ^ (n.natAbs ^ 2)) fun n hn => by
      refine pow_add_neg_pow_of_odd ?_
      have : n % 2 ≠ 0 := fun h0 => hn ⟨n / 2, by dsimp; omega⟩
      rw [sq_mod_two]; omega).2 (h1.add h2).hasSum).tsum_eq]
  congr 1; ext k
  have hk : (2 * k).natAbs ^ 2 = 4 * k.natAbs ^ 2 := by zify; simp only [sq_abs]; ring
  simp only [Function.comp, hk, pow_mul]; ring

private lemma θ_sq {q : ℝ} (hq : |q| < 1) :
    θ q ^ 2 = ∑' p : ℤ × ℤ, q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
  rw [sq, θ, tsum_mul_tsum_of_summable_norm (summable_norm_θ hq) (summable_norm_θ hq)]
  simp only [pow_add]

private lemma summable_θ_prod {q : ℝ} (hq : |q| < 1) :
    Summable fun p : ℤ × ℤ => q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) :=
  Summable.of_norm <| by
    simpa [pow_add, norm_mul] using (summable_norm_θ hq).mul_of_nonneg (summable_norm_θ hq)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

private lemma θ_sq_add_neg {q : ℝ} (hq : |q| < 1) :
    θ q ^ 2 + θ (-q) ^ 2 = 2 * θ (q ^ 2) ^ 2 := by
  have hq2 : |q ^ 2| < 1 := by rw [abs_pow]; nlinarith [abs_nonneg q]
  have h1 := summable_θ_prod hq
  have h2 := summable_θ_prod (q := -q) (by simpa)
  rw [θ_sq hq, θ_sq (q := -q) (by simpa), ← h1.tsum_add h2, θ_sq hq2, ← tsum_mul_left]
  rw [← (((show Function.Injective (fun p : ℤ × ℤ => (p.1 + p.2, p.1 - p.2)) from
    fun ⟨_, _⟩ ⟨_, _⟩ h => by simp at h; ext <;> omega).hasSum_iff
    (f := fun p : ℤ × ℤ => q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) +
      (-q) ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) fun ⟨m, n⟩ hmn => by
      refine pow_add_neg_pow_of_odd ?_
      have : (m + n) % 2 ≠ 0 := fun h0 => hmn ⟨((m + n) / 2, (m - n) / 2), by dsimp; ext <;> omega⟩
      rw [Nat.add_mod, sq_mod_two, sq_mod_two]; omega).2 (h1.add h2).hasSum).tsum_eq]
  congr 1; ext ⟨j, k⟩
  have hjk : (j + k).natAbs ^ 2 + (j - k).natAbs ^ 2 = 2 * (j.natAbs ^ 2 + k.natAbs ^ 2) := by
    zify; simp only [sq_abs]; ring
  simp only [Function.comp, hjk, pow_mul]; ring

private lemma θ_ratio :
    θ (exp (-Real.pi) ^ 2) / θ (exp (-Real.pi)) = sqrt (2 + sqrt 2) / 2 := by
  have hexp (a : ℝ) : θ (exp (-Real.pi * a)) = ∑' n : ℤ, exp (-Real.pi * a * (n : ℝ) ^ 2) :=
    tsum_congr fun n => by
      rw [← exp_nat_mul]; congr 1
      have : ((n.natAbs ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by simp [sq_abs]
      rw [this]; ring
  have hpos {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : 0 < θ r :=
    lt_of_lt_of_le zero_lt_one (by
      simpa [θ] using (summable_norm_θ (abs_lt.2 ⟨by linarith, h1⟩)).of_norm.le_tsum (0 : ℤ)
        fun _ _ => pow_nonneg h0 _)
  set x := exp (-Real.pi / 2)
  have hx0 : 0 < x := exp_pos _
  have hx1 : x < 1 := exp_lt_one_iff.2 (by linarith [pi_pos])
  have hxabs : |x| < 1 := by rwa [abs_of_pos hx0]
  have hx2 : x ^ 2 = exp (-Real.pi) := by rw [← exp_nat_mul]; congr 1; ring
  have hx4 : x ^ 4 = exp (-Real.pi * 2) := by rw [← exp_nat_mul]; congr 1; ring
  have hpois : θ x = sqrt 2 * θ (x ^ 4) := by
    have h := tsum_exp_neg_mul_int_sq (by norm_num : (0 : ℝ) < 2)
    rw [← sqrt_eq_rpow, ← hexp 2, ← hx4, show (∑' n : ℤ, exp (-Real.pi / 2 * (n : ℝ) ^ 2)) =
      θ x by rw [show x = exp (-Real.pi * (1 / 2)) by simp only [x]; congr 1; ring, hexp]
             exact tsum_congr fun n => by congr 1; ring] at h
    have : sqrt 2 ≠ 0 := by positivity
    field_simp at h; linarith
  have hneg : θ (-x) = (2 - sqrt 2) * θ (x ^ 4) := by linarith [θ_add_neg hxabs]
  have hsq : θ (x ^ 2) ^ 2 = (4 - 2 * sqrt 2) * θ (x ^ 4) ^ 2 := by
    have h := θ_sq_add_neg hxabs; rw [hpois, hneg] at h
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hden : 0 < θ (x ^ 2) := hpos (by positivity) (by nlinarith)
  have hnum : 0 < θ (x ^ 4) := hpos (by positivity) (pow_lt_one₀ hx0.le hx1 (by norm_num))
  rw [← hx2, show (x ^ 2) ^ 2 = x ^ 4 by ring]
  refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
  rw [div_pow, div_pow, sq_sqrt (by positivity), hsq]
  have hs2 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h4 : (4 - 2 * sqrt 2) * (2 + sqrt 2) = 4 := by nlinarith
  have hne : 4 - 2 * sqrt 2 ≠ 0 := fun h0 => by nlinarith
  field_simp; nlinarith

private lemma hasSum_theta {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {d : ℕ} (hd : 0 < d) :
    HasSum (fun n : ℕ => ((PowerSeries.coeff n (theta d) : ℚ) : ℝ) * q ^ n) (θ (q ^ d)) := by
  set r := q ^ d
  have hs := (summable_norm_θ (abs_lt.2 ⟨by linarith [pow_nonneg hq0 d], pow_lt_one₀ hq0 hq1 hd.ne'⟩)).of_norm
  have hsub (P : ℤ → Prop) [DecidablePred P] :
      Summable fun n : ℤ => if P n then r ^ (n.natAbs ^ 2) else 0 :=
    hs.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> [exact le_rfl; exact pow_nonneg (pow_nonneg hq0 d) _])
  have hf1 := hsub (0 ≤ ·)
  have hf2 := hsub (· < 0)
  have h1 : HasSum (fun k : ℕ => r ^ (k ^ 2)) (∑' n : ℤ, if 0 ≤ n then r ^ (n.natAbs ^ 2) else 0) := by
    simpa [Function.comp_def] using
      (Nat.cast_injective.hasSum_iff fun n hn => if_neg fun h =>
        hn ⟨n.toNat, Int.toNat_of_nonneg h⟩).2 hf1.hasSum
  have h2 : HasSum (fun k : ℕ => if k = 0 then (0 : ℝ) else r ^ (k ^ 2))
      (∑' n : ℤ, if n < 0 then r ^ (n.natAbs ^ 2) else 0) := by
    have hinj : Function.Injective fun k : ℕ => -(k : ℤ) := fun _ _ h => by dsimp at h; omega
    refine ((hinj.hasSum_iff fun n hn => if_neg fun h =>
      hn ⟨n.natAbs, by dsimp; omega⟩).2 hf2.hasSum).congr_fun fun k => ?_
    cases k with
    | zero => simp
    | succ k =>
      simp only [Function.comp_def, Nat.succ_ne_zero, ↓reduceIte]
      rw [if_pos (by omega), show (-(↑(k + 1) : ℤ)).natAbs = k + 1 by omega]
  have htot : HasSum (fun m : ℕ => (if m = 0 then (1 : ℝ) else 2) * r ^ (m ^ 2)) (θ r) := by
    rw [show θ r = _ + _ from (hf1.tsum_add hf2).symm.trans (tsum_congr fun n => by
      split_ifs <;> first | omega | ring) |>.symm]
    exact (h1.add h2).congr_fun fun m => by split_ifs <;> ring
  have hinj : Function.Injective fun m : ℕ => d * m ^ 2 := fun a b h =>
    Nat.mul_self_inj.1 (by simpa [sq] using Nat.eq_of_mul_eq_mul_left hd h)
  refine (hinj.hasSum_iff fun n hn => ?_).1 ?_
  · simp only [theta, PowerSeries.coeff_mk]
    split_ifs with h0 h1
    · exact absurd ⟨0, by simp [h0]⟩ hn
    · rcases h1 with ⟨m, -, rfl⟩; exact absurd ⟨m, rfl⟩ hn
    · simp
  · refine htot.congr_fun fun m => ?_
    simp only [Function.comp, theta, PowerSeries.coeff_mk, r, pow_mul]
    cases m with
    | zero => simp
    | succ m =>
      rw [if_neg (by positivity), if_pos ⟨m + 1, m.succ_pos, rfl⟩, if_neg m.succ_ne_zero]
      norm_num

theorem OMA.solution : type_of% @OMA.S_oeis_a210065.main := by
  set q := exp (-Real.pi)
  have hq0 : 0 ≤ q := (exp_pos _).le
  have hq4 : q < 1 / 4 := by
    simp only [q, exp_neg]
    rw [inv_lt_comm₀ (exp_pos _) (by norm_num)]
    linarith [pi_gt_three, add_one_le_exp Real.pi]
  have hq1 : q < 1 := by linarith
  have hc_has := hasSum_theta hq0 hq1 one_pos
  have hc2_has := hasSum_theta hq0 hq1 two_pos
  rw [pow_one] at hc_has
  set c : ℕ → ℝ := fun n => ((PowerSeries.coeff n (theta 1) : ℚ) : ℝ)
  set c2 : ℕ → ℝ := fun n => ((PowerSeries.coeff n (theta 2) : ℚ) : ℝ)
  set g : ℕ → ℝ := fun n => ((PowerSeries.coeff n (theta 1)⁻¹ : ℚ) : ℝ)
  have hbd (d n : ℕ) : 0 ≤ ((PowerSeries.coeff n (theta d) : ℚ) : ℝ) ∧
      ((PowerSeries.coeff n (theta d) : ℚ) : ℝ) ≤ 2 := by
    simp only [theta, PowerSeries.coeff_mk]; split_ifs <;> norm_num
  have hc0 : c 0 = 1 := by simp [c, theta]
  have hinv_mul : (theta 1)⁻¹ * theta 1 = 1 :=
    (PowerSeries.eq_inv_iff_mul_eq_one (by simp [theta])).1 rfl
  have hconv (n : ℕ) : ∑ i ∈ range (n + 1), g i * c (n - i) = if n = 0 then 1 else 0 := by
    have h := congr_arg (fun s => ((PowerSeries.coeff n s : ℚ) : ℝ)) hinv_mul
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_one] at h
    split_ifs at h ⊢ <;> simpa [g, c] using h
  have hg0 : g 0 = 1 := by simpa [hc0] using hconv 0
  set u : ℕ → ℝ := fun k => |g k| * q ^ k
  set v : ℕ → ℝ := fun m => c (m + 1) * q ^ (m + 1)
  have hu_nn (k : ℕ) : 0 ≤ u k := mul_nonneg (abs_nonneg _) (pow_nonneg hq0 _)
  have hv_nn (m : ℕ) : 0 ≤ v m := mul_nonneg (hbd 1 _).1 (pow_nonneg hq0 _)
  set P := θ q - 1
  have hv_has : HasSum v P := by simpa [v, P, c, theta] using (hasSum_nat_add_iff' 1).2 hc_has
  have hP1 : P < 1 := by
    have hle : P ≤ 2 * q * (1 - q)⁻¹ := by
      rw [← hv_has.tsum_eq, ← tsum_geometric_of_lt_one hq0 hq1, ← tsum_mul_left]
      exact hv_has.summable.tsum_le_tsum (fun m => by
        dsimp only [v]; rw [pow_succ']
        have : 0 ≤ q * q ^ m := by positivity
        nlinarith [(hbd 1 (m + 1)).2])
        ((summable_geometric_of_lt_one hq0 hq1).mul_left (2 * q))
    have : 2 * q * (1 - q)⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_iff₀ (by linarith)]; linarith
    linarith
  have hu_summ : Summable u := by
    refine summable_of_sum_range_le hu_nn (c := (1 - P)⁻¹) fun N => ?_
    cases N with
    | zero => simpa using inv_nonneg.2 (by linarith : 0 ≤ 1 - P)
    | succ M =>
      set S := ∑ k ∈ range (M + 1), u k
      have hS_eq : S = 1 + ∑ k ∈ range M, u (k + 1) := by
        simp only [S, sum_range_succ', u, hg0]; ring
      have hstep (k : ℕ) : u (k + 1) ≤ ∑ i ∈ range (k + 1), u i * v (k - i) := by
        have h0 := hconv (k + 1)
        rw [sum_range_succ, Nat.sub_self, hc0, mul_one, if_neg k.succ_ne_zero] at h0
        have hgk : g (k + 1) = -∑ i ∈ range (k + 1), g i * c (k + 1 - i) := by linarith
        dsimp only [u]; rw [hgk, abs_neg, mul_comm _ (q ^ (k + 1))]
        refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (pow_nonneg hq0 _)).trans ?_
        rw [mul_sum]; refine sum_le_sum fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
        rw [abs_mul, abs_of_nonneg (hbd 1 _).1, show k + 1 - i = k - i + 1 by omega,
          show q ^ (k + 1) = q ^ i * q ^ (k - i + 1) by rw [← pow_add]; congr 1; omega]
        dsimp only [v]; linarith
      have hdbl : ∑ k ∈ range M, ∑ i ∈ range (k + 1), u i * v (k - i) ≤
          (∑ i ∈ range M, u i) * ∑ m ∈ range M, v m := by
        have h1 : ∀ k ∈ range M, ∑ i ∈ range (k + 1), u i * v (k - i) =
            ∑ i ∈ range M, if i ≤ k then u i * v (k - i) else 0 := fun k hk => by
          have hk' : k < M := mem_range.1 hk
          rw [← sum_filter]; exact sum_congr (by ext i; simp; omega) fun _ _ => rfl
        rw [sum_congr rfl h1, sum_comm, sum_mul]
        refine sum_le_sum fun i _ => ?_
        rw [← sum_filter, show (range M).filter (i ≤ ·) = Ico i M by ext k; simp; omega,
          ← mul_sum, sum_Ico_eq_sum_range]
        refine mul_le_mul_of_nonneg_left ?_ (hu_nn i)
        simpa [Nat.add_sub_cancel_left] using
          sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le M i)) fun _ _ _ => hv_nn _
      have hM_le : ∑ i ∈ range M, u i ≤ S :=
        sum_le_sum_of_subset_of_nonneg (range_mono M.le_succ) fun _ _ _ => hu_nn _
      have hv_le : ∑ m ∈ range M, v m ≤ P :=
        hv_has.tsum_eq ▸ hv_has.summable.sum_le_tsum _ fun m _ => hv_nn m
      have := mul_le_mul hM_le hv_le (sum_nonneg fun _ _ => hv_nn _) (sum_nonneg fun _ _ => hu_nn _)
      have := sum_le_sum (s := range M) fun k _ => hstep k
      rw [← one_div, le_div_iff₀ (by linarith : 0 < 1 - P)]; linarith
  have hnorm {f : ℕ → ℝ} (hf : Summable fun k => f k * q ^ k) (hnn : ∀ k, 0 ≤ f k) :
      Summable fun k => ‖f k * q ^ k‖ :=
    hf.congr fun k => ((Real.norm_eq_abs _).trans (abs_of_nonneg (mul_nonneg (hnn k) (pow_nonneg hq0 k)))).symm
  have hg_norm : Summable fun k => ‖g k * q ^ k‖ := by
    simpa [u, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hq0] using hu_summ
  have hc_norm : Summable fun k => ‖c k * q ^ k‖ := hnorm hc_has.summable fun n => (hbd 1 n).1
  have hc2_norm : Summable fun k => ‖c2 k * q ^ k‖ := hnorm hc2_has.summable fun n => (hbd 2 n).1
  have hpow_mul (f h : ℕ → ℝ) (n : ℕ) :
      (∑ i ∈ range (n + 1), (f i * q ^ i) * (h (n - i) * q ^ (n - i))) =
        (∑ i ∈ range (n + 1), f i * h (n - i)) * q ^ n := by
    rw [sum_mul]; refine sum_congr rfl fun i hi => ?_
    have : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [show q ^ n = q ^ i * q ^ (n - i) by rw [← pow_add, Nat.add_sub_of_le this]]; ring
  have hginv : ∑' k, g k * q ^ k = (θ q)⁻¹ := by
    have hmul := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hg_norm hc_norm
    rw [hc_has.tsum_eq] at hmul
    have h1 (n : ℕ) : (∑ i ∈ range (n + 1), (g i * q ^ i) * (c (n - i) * q ^ (n - i))) =
        if n = 0 then 1 else 0 := by rw [hpow_mul, hconv]; split_ifs with h0 <;> simp [h0]
    simp only [h1, tsum_ite_eq] at hmul
    exact eq_inv_of_mul_eq_one_left hmul
  have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hc2_norm hg_norm
  have hprod_summ := summable_norm_sum_mul_range_of_summable_norm hc2_norm hg_norm
  have hcoef (n : ℕ) : (∑ i ∈ range (n + 1), (c2 i * q ^ i) * (g (n - i) * q ^ (n - i))) =
      (a n : ℝ) * exp (-(n * Real.pi)) := by
    rw [hpow_mul]; congr 1
    · simp only [a, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Rat.cast_sum, Rat.cast_mul, c2, g]
    · rw [← exp_nat_mul]; congr 1; ring
  simp only [hcoef] at hprod hprod_summ
  rw [hc2_has.tsum_eq, hginv, ← div_eq_mul_inv, θ_ratio] at hprod
  rw [hprod]
  exact hprod_summ.of_norm.hasSum
