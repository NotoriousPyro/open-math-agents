import OMAStatements.S_mo_209664

/-!
Credit: @bigdegenenergy.

The dyadic special case is accessible directly. In a binary series, if the
value after scaling by `2^N` is integral, the tail after `N` is either 0 or 1.
Because every binary weight is positive, these endpoints require, respectively,
all zero or all one digits in the tail. Eventual agreement makes `√3 − √2`
dyadic by subtracting the equal tails. Eventual disagreement makes `√3 + √2`
dyadic by adding the complementary tails. Neither is rational: their squares
are `5 − 2√6` and `5 + 2√6`, respectively.

For the remaining case, a rational value of denominator `q` has all its
shifted tails in the finite grid `{0, 1/q, …, (q−1)/q}`. Two tails must
coincide, and, away from the dyadic endpoints, the digit and the next tail
are uniquely determined. The resulting periodic tail contains both kinds
of positions. Only the exclusion of such mixed periods is left open.
-/
namespace OMA.R_mo_209664_R2

open OMA.S_mo_209664

/-- The dyadic special case, including both endpoint representations. -/
def H1 : Prop :=
  ∀ (n : ℕ) (z : ℤ), (2 : ℝ) ^ n * c ≠ z

/-- A tail containing both agreements and disagreements admits no positive period. -/
def H2 : Prop :=
  ∀ (N p : ℕ), 0 < p →
    (∃ i : ℕ, N ≤ i ∧ digit (Real.sqrt 2) (i + 1) = digit (Real.sqrt 3) (i + 1)) →
    (∃ j : ℕ, N ≤ j ∧ digit (Real.sqrt 2) (j + 1) ≠ digit (Real.sqrt 3) (j + 1)) →
    ¬ (∀ i : ℕ, N ≤ i →
      ((digit (Real.sqrt 2) (i + 1) = digit (Real.sqrt 3) (i + 1)) ↔
       (digit (Real.sqrt 2) (i + p + 1) = digit (Real.sqrt 3) (i + p + 1))))

lemma tail_step (b : ℕ → Fin 2) (n : ℕ) :
    2 * Real.ofDigits (fun i => b (i + n)) = (b n : ℝ) +
      Real.ofDigits (fun i => b (i + (n + 1))) := by
  have h := Real.ofDigits_eq_sum_add_ofDigits (fun i => b (i+n)) 1
  simp only [Finset.sum_range_one, Real.ofDigitsTerm, Nat.zero_add, pow_one,
    Nat.cast_ofNat] at h
  have index (i : ℕ) : i + 1 + n = i + (n + 1) := by omega
  simp_rw [index] at h
  linarith

private lemma tail_prefix (b : ℕ → Fin 2) (n : ℕ) :
    ∃ z : ℤ, (2 : ℝ) ^ n * Real.ofDigits b = z + Real.ofDigits (fun i => b (i + n)) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨2 * z + (b n : ℕ), ?_⟩
    push_cast
    rw [pow_succ', mul_assoc, hz, mul_add, tail_step]
    ring

private lemma grid_repeat (q : ℚ) (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n ∧ T n < 1)
    (hpref : ∀ n, ∃ z : ℤ, (2 : ℝ) ^ n * (q : ℝ) = z + T n) :
    ∃ n m : ℕ, n < m ∧ T n = T m := by
  have dp : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have num : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
    rw [Rat.cast_def]
    field_simp
  have grid (n : ℕ) : ∃ r : Fin q.den, T n * (q.den : ℝ) = (r : ℝ) := by
    obtain ⟨z, hz⟩ := hpref n
    let a : ℤ := 2 ^ n * q.num - z * q.den
    have ha : T n * (q.den : ℝ) = (a : ℝ) := by
      dsimp [a]
      push_cast
      calc
        T n * (q.den : ℝ) = ((2 : ℝ) ^ n * (q : ℝ) - z) * (q.den : ℝ) := by
          rw [hz]
          ring
        _ = _ := by rw [sub_mul, mul_assoc, num]
    have lo : 0 ≤ a := by
      exact_mod_cast (ha ▸ mul_nonneg (hT n).1 dp.le : 0 ≤ (a : ℝ))
    have hi : a < (q.den : ℤ) := by
      have h := mul_lt_mul_of_pos_right (hT n).2 dp
      rw [ha, one_mul] at h
      exact_mod_cast h
    have cast_a := Int.toNat_of_nonneg lo
    refine ⟨⟨a.toNat, by omega⟩, ?_⟩
    change T n * (q.den : ℝ) = (a.toNat : ℝ)
    rw [ha, ← Int.cast_natCast, cast_a]
  choose r hr using grid
  obtain ⟨i, j, hij, er⟩ := Finite.exists_ne_map_eq_of_infinite r
  have et : T i = T j := by
    apply mul_right_cancel₀ dp.ne'
    rw [hr, hr, er]
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, et⟩
  · exact ⟨j, i, h, et.symm⟩

private lemma tail_value_zero : Real.ofDigits (fun _ : ℕ => (0 : Fin 2)) = 0 := by
  simp [Real.ofDigits, Real.ofDigitsTerm]

private lemma tail_value_one : Real.ofDigits (fun _ : ℕ => (1 : Fin 2)) = 1 := by
  exact Real.ofDigits_const_last_eq_one 1

theorem main : H1 → H2 → type_of% @OMA.S_mo_209664.main := by
  intro nd mixed
  rintro ⟨q, hq⟩
  let b : ℕ → Fin 2 := fun i =>
    if digit (Real.sqrt 2) (i + 1) = digit (Real.sqrt 3) (i + 1) then 1 else 0
  let T : ℕ → ℝ := fun n => Real.ofDigits (fun i => b (i + n))
  have hval : Real.ofDigits b = c := by
    simp only [Real.ofDigits, c]
    apply tsum_congr
    intro i
    by_cases e : digit (Real.sqrt 2) (i + 1) = digit (Real.sqrt 3) (i + 1) <;>
      simp [Real.ofDigitsTerm, b, div_eq_mul_inv, e]
  have hp (n : ℕ) : ∃ z : ℤ, (2 : ℝ) ^ n * c = z + T n := by
    rw [← hval]
    exact tail_prefix b n
  have ne0 (n : ℕ) : T n ≠ 0 := by
    obtain ⟨z, hz⟩ := hp n
    intro ht
    exact nd n z (by simpa [ht] using hz)
  have ne1 (n : ℕ) : T n ≠ 1 := by
    obtain ⟨z, hz⟩ := hp n
    intro ht
    exact nd n (z + 1) (by simpa [ht] using hz)
  have hbnd (n : ℕ) : 0 ≤ T n ∧ T n < 1 :=
    ⟨Real.ofDigits_nonneg _, lt_of_le_of_ne (Real.ofDigits_le_one _) (ne1 n)⟩
  obtain ⟨n, m, hnm, heq⟩ := grid_repeat q T hbnd (by simpa only [hq] using hp)
  have same_step (i j : ℕ) (e : T i = T j) : b i = b j ∧ T (i + 1) = T (j + 1) := by
    have hi : 2 * T i = (b i : ℝ) + T (i + 1) := tail_step b i
    have hj : 2 * T j = (b j : ℝ) + T (j + 1) := tail_step b j
    have bit (k : ℕ) : b k = 0 ∨ b k = 1 := by
      dsimp [b]
      split <;> simp
    rcases bit i with h0 | h1 <;> rcases bit j with h0' | h1'
    · refine ⟨h0.trans h0'.symm, ?_⟩
      simp [h0, h0'] at hi hj
      linarith
    · exfalso
      simp [h0, h1'] at hi hj
      linarith [(hbnd (i + 1)).2, (hbnd (j + 1)).1]
    · exfalso
      simp [h1, h0'] at hi hj
      linarith [(hbnd (i + 1)).1, (hbnd (j + 1)).2]
    · refine ⟨h1.trans h1'.symm, ?_⟩
      simp [h1, h1'] at hi hj
      linarith
  have hr (k : ℕ) : T (n + k) = T (m + k) := by
    induction k with
    | zero => simpa using heq
    | succ k ih => simpa only [Nat.add_assoc] using (same_step _ _ ih).2
  have bits_eq (i : ℕ) (hi : n ≤ i) : b i = b (i + (m - n)) := by
    have h := (same_step _ _ (hr (i - n))).1
    rwa [show n + (i - n) = i by omega, show m + (i - n) = i + (m - n) by omega] at h
  have b_agree (i : ℕ) : b i = 1 ↔
      digit (Real.sqrt 2) (i + 1) = digit (Real.sqrt 3) (i + 1) := by
    by_cases e : digit (Real.sqrt 2) (i + 1) = digit (Real.sqrt 3) (i + 1) <;>
      simp [b, e]
  apply mixed n (m - n) (by omega)
  · by_contra! h
    have e : (fun i => b (i + n)) = fun _ => (0 : Fin 2) := by
      funext i
      simp [b, h (i + n) (by omega)]
    apply ne0 n
    change Real.ofDigits (fun i => b (i + n)) = 0
    rw [e, tail_value_zero]
  · by_contra! h
    have e : (fun i => b (i + n)) = fun _ => (1 : Fin 2) := by
      funext i
      simp [b, h (i + n) (by omega)]
    apply ne1 n
    change Real.ofDigits (fun i => b (i + n)) = 1
    rw [e, tail_value_one]
  · intro i hi
    rw [← b_agree, ← b_agree (i + (m - n)), bits_eq i hi]

end OMA.R_mo_209664_R2
