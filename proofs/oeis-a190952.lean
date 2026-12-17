import OMAStatements.S_oeis_a190952

open Nat Finset Set Real Int
/-! For x > 0, exp x < x^m iff x < m*Real.log x. Since Real.log x / x is antitone on [e, ∞), for m >= 3 and
n >= 1 we get a(m) <= n iff m <= (n+1)/Real.log(n+1); the set of such m is then [3, floor((n+1)/Real.log(n+1))]. -/

namespace A190952Aux

open OMA.S_oeis_a190952

theorem key (m : ℕ) {x : ℝ} (hx : 0 < x) : exp x < x ^ m ↔ x < m * Real.log x := by
  have h : x ^ m = exp (m * Real.log x) := by
    rw [← Real.log_pow, exp_log (pow_pos hx m)]
  rw [h, exp_lt_exp]

theorem bdd (m : ℕ) : BddAbove {k : ℕ | exp k < (k : ℝ) ^ m} := by
  refine ⟨(m + 1).factorial, fun k hk => ?_⟩
  by_contra hlt
  push_neg at hlt
  simp only [mem_setOf_eq] at hk
  have hk0 : (0 : ℝ) ≤ k := cast_nonneg k
  have hf : (0 : ℝ) < (m + 1).factorial := mod_cast factorial_pos _
  have hkf : ((m + 1).factorial : ℝ) ≤ k := mod_cast hlt.le
  have h1 := pow_div_factorial_le_exp (k : ℝ) hk0 (m + 1)
  have h2 : (k : ℝ) ^ m ≤ (k : ℝ) ^ (m + 1) / (m + 1).factorial := by
    rw [le_div_iff₀ hf, pow_succ]
    exact mul_le_mul_of_nonneg_left hkf (pow_nonneg hk0 m)
  linarith

theorem ge_of_mem (m k : ℕ) (hk : exp k < (k : ℝ) ^ m) : k ≤ a m :=
  le_csSup (bdd m) hk

theorem ch (m n : ℕ) (hm : 3 ≤ m) (hn : 1 ≤ n) :
    a m ≤ n ↔ (m : ℝ) ≤ ((n : ℝ) + 1) / Real.log ((n : ℝ) + 1) := by
  have hx : (1 : ℝ) < (n : ℝ) + 1 := by norm_cast; omega
  have hl : 0 < Real.log ((n : ℝ) + 1) := log_pos hx
  rw [le_div_iff₀ hl]
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have hmem : exp ((n + 1 : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) ^ m := by
      rw [key m (by positivity)]
      push_cast
      linarith
    have := ge_of_mem m (n + 1) hmem
    omega
  · intro h
    show sSup {k : ℕ | exp k < (k : ℝ) ^ m} ≤ n
    apply csSup_le'
    intro k hk
    simp only [mem_setOf_eq] at hk
    by_contra hkn
    push_neg at hkn
    have hk1 : ((n : ℝ) + 1) ≤ k := mod_cast hkn
    have hkpos : (0 : ℝ) < k := by linarith
    rw [key m hkpos] at hk
    have hm' : (3 : ℝ) ≤ m := mod_cast hm
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
    · norm_num at h
      nlinarith [log_two_gt_d9]
    · have he : exp 1 ≤ (n : ℝ) + 1 := by
        have := exp_one_lt_d9
        have : (2 : ℝ) ≤ n := mod_cast h2
        linarith
      have hanti := log_div_self_antitoneOn (mem_Ici.mpr he)
        (mem_Ici.mpr (le_trans he hk1)) hk1
      simp only at hanti
      rw [div_le_div_iff₀ hkpos (by linarith)] at hanti
      have hm0 : (0 : ℝ) < m := by linarith
      have e1 : (k : ℝ) * ((n : ℝ) + 1) < (m * Real.log k) * ((n : ℝ) + 1) :=
        mul_lt_mul_of_pos_right hk (by linarith)
      have e2 : (m : ℝ) * (Real.log k * ((n : ℝ) + 1)) ≤ m * (Real.log ((n : ℝ) + 1) * k) :=
        mul_le_mul_of_nonneg_left hanti hm0.le
      have e3 : (m : ℝ) * Real.log ((n : ℝ) + 1) * k ≤ ((n : ℝ) + 1) * k :=
        mul_le_mul_of_nonneg_right h hkpos.le
      nlinarith [e1, e2, e3]

end A190952Aux

open OMA.S_oeis_a190952 A190952Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a190952.main := by
  intro n hn
  have hx : (1 : ℝ) < (n : ℝ) + 1 := by norm_cast; omega
  have hl : 0 < Real.log ((n : ℝ) + 1) := log_pos hx
  set t := ((n : ℝ) + 1) / Real.log ((n : ℝ) + 1) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht2 : 2 ≤ t := by
    rw [ht, le_div_iff₀ hl]
    have h1 := log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 1) / exp 1 by positivity)
    rw [log_div (by positivity) (by positivity), log_exp] at h1
    have he2 : 2 ≤ exp 1 := by
      have := add_one_le_exp (1 : ℝ)
      linarith
    have h3 : ((n : ℝ) + 1) / exp 1 ≤ ((n : ℝ) + 1) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hset : {m : ℕ | 3 ≤ m ∧ a m ≤ n} = ↑(Finset.Icc 3 ⌊t⌋₊) := by
    ext m
    simp only [mem_setOf_eq, coe_Icc, Set.mem_Icc]
    exact ⟨fun ⟨h3, h⟩ => ⟨h3, le_floor ((ch m n h3 hn).1 h)⟩, fun ⟨h3, h⟩ => ⟨h3, (ch m n h3 hn).2 (le_trans (cast_le.mpr h) (floor_le ht0))⟩⟩
  rw [hset, ncard_coe_finset, Nat.card_Icc]
  have hF : 2 ≤ ⌊t⌋₊ := le_floor (mod_cast ht2)
  have hfl : ⌊t⌋ = ((⌊t⌋₊ : ℕ) : ℤ) :=
    Int.floor_eq_iff.2 ⟨mod_cast floor_le ht0, mod_cast Nat.lt_floor_add_one t⟩
  rw [hfl]
  omega
