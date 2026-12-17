import OMAReductions.R_mo_315770_R3

-- Credit: @longvvy

private lemma prime_pow_dvd_lcm_iff {q k a b : ℕ} (hq : q.Prime) :
    q ^ k ∣ Nat.lcm a b ↔ q ^ k ∣ a ∨ q ^ k ∣ b := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl (ha ▸ dvd_zero _)
    by_cases hb : b = 0
    · exact Or.inr (hb ▸ dvd_zero _)
    by_cases hk : k = 0
    · simp [hk]
    have hle : k ≤ (Nat.lcm a b).factorization q :=
      (hq.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha hb)).mp h
    rw [Nat.factorization_lcm ha hb, Finsupp.sup_apply] at hle
    rcases le_max_iff.mp hle with h1 | h2
    · exact Or.inl ((hq.pow_dvd_iff_le_factorization ha).mpr h1)
    · exact Or.inr ((hq.pow_dvd_iff_le_factorization hb).mpr h2)
  · rintro (h | h)
    · exact h.trans (Nat.dvd_lcm_left a b)
    · exact h.trans (Nat.dvd_lcm_right a b)

private lemma prime_pow_dvd_finset_lcm_iff {q k : ℕ} (hq : q.Prime) (hk : k ≠ 0)
    (T : Finset ℕ) (f : ℕ → ℕ) :
    q ^ k ∣ T.lcm f ↔ ∃ s ∈ T, q ^ k ∣ f s := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    intro h
    have hle : q ^ k ≤ 1 := Nat.le_of_dvd Nat.one_pos h
    have hgt : 1 < q ^ k := one_lt_pow₀ hq.one_lt hk
    omega
  | @insert a s ha ih =>
    rw [Finset.lcm_insert]
    change q ^ k ∣ Nat.lcm (f a) (s.lcm f) ↔ _
    rw [prime_pow_dvd_lcm_iff hq, ih]
    simp

private lemma prime_pow_dvd_shift_iff {q k p r s : ℕ} (hq : q.Prime)
    (hr : q ^ k ∣ p * r + 1) :
    q ^ k ∣ p * s + 1 ↔ q ^ k ∣ Nat.dist r s := by
  by_cases hk : k = 0
  · simp [hk]
  have hcop : Nat.Coprime (q ^ k) p := by
    apply Nat.Coprime.pow_left
    rw [hq.coprime_iff_not_dvd]
    intro hqp
    have hq1 : q ∣ p * r + 1 := (dvd_pow_self q hk).trans hr
    have hqr : q ∣ p * r := hqp.mul_right r
    have h1 : q ∣ 1 := (Nat.dvd_add_right hqr).mp hq1
    exact hq.not_dvd_one h1
  have hdist_mul : ∀ a b : ℕ, a ≤ b → (q ^ k ∣ p * b + 1 ↔ q ^ k ∣ p * (b - a)) →
      (q ^ k ∣ p * b + 1 ↔ q ^ k ∣ b - a) := by
    intro a b _ hiff
    rw [hiff]
    exact ⟨fun h => hcop.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h p⟩
  rcases le_total r s with hrs | hsr
  · rw [Nat.dist_eq_sub_of_le hrs]
    have hadd : p * s + 1 = (p * r + 1) + p * (s - r) := by
      have : p * r + p * (s - r) = p * s := by rw [← Nat.mul_add, Nat.add_sub_of_le hrs]
      omega
    rw [hadd, Nat.dvd_add_right hr]
    exact ⟨fun h => hcop.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h p⟩
  · rw [Nat.dist_eq_sub_of_le_right hsr]
    have hadd : p * r + 1 = (p * s + 1) + p * (r - s) := by
      have : p * s + p * (r - s) = p * r := by rw [← Nat.mul_add, Nat.add_sub_of_le hsr]
      omega
    constructor
    · intro hs
      have hmul : q ^ k ∣ p * (r - s) := (Nat.dvd_add_right hs).mp (hadd ▸ hr)
      exact hcop.dvd_of_dvd_mul_left hmul
    · intro hd
      have hmul : q ^ k ∣ p * (r - s) := dvd_mul_of_dvd_right hd p
      exact (Nat.dvd_add_left hmul).mp (hadd ▸ hr)

theorem OMA.solution : OMA.R_mo_315770_R3.H1 := by
  intro T p r B
  rw [Nat.dvd_iff_prime_pow_dvd_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  refine forall_congr' fun q => forall_congr' fun k => forall_congr' fun hq => ?_
  by_cases hk : k = 0
  · simp [hk]
  refine ⟨fun h hqr => ?_, fun h hqr => ?_⟩
  · have h1 := h hqr
    rw [prime_pow_dvd_lcm_iff hq, prime_pow_dvd_finset_lcm_iff hq hk] at h1 ⊢
    rcases h1 with hB | ⟨s, hs, hps⟩
    · exact Or.inl hB
    · exact Or.inr ⟨s, hs, (prime_pow_dvd_shift_iff hq hqr).mp hps⟩
  · have h1 := h hqr
    rw [prime_pow_dvd_lcm_iff hq, prime_pow_dvd_finset_lcm_iff hq hk] at h1 ⊢
    rcases h1 with hB | ⟨s, hs, hds⟩
    · exact Or.inl hB
    · exact Or.inr ⟨s, hs, (prime_pow_dvd_shift_iff hq hqr).mpr hds⟩
