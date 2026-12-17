import OMAReductions.R_oeis_a392116_R3

/-! Simultaneous composite translates between two primitive endpoints of an even gap. -/
namespace OMA.PrimeGapProgressions

private theorem sieve_prefix {d : ℕ} (even_d : 2 ∣ d) (s : ℕ) (hs : s < d) :
    ∃ Q a : ℕ, 0 < Q ∧ 2 ∣ Q ∧
      (∀ p : ℕ, p.Prime → p ∣ Q → ¬ p ∣ a ∧ ¬ p ∣ a+d) ∧
      ∀ i : ℕ, 0 < i → i ≤ s → ∃ p : ℕ, p.Prime ∧ p ∣ Q ∧ p ∣ a+i := by
  induction s with
  | zero =>
    refine ⟨2, 1, by decide, dvd_refl _, ?_, by omega⟩
    intro p hp hpQ
    have he := Nat.prime_two.eq_one_or_self_of_dvd p hpQ
    obtain rfl : p = 2 := he.resolve_left hp.ne_one
    obtain ⟨v, e⟩ := even_d
    exact ⟨by decide, by omega⟩
  | succ s ih =>
    obtain ⟨Q, a, hQ, htwo, hunits, hcover⟩ := ih (by omega)
    obtain ⟨p, hpgt, hp⟩ := Nat.exists_infinite_primes (Q+d+1)
    have hpQ : ¬ p ∣ Q := fun h => by have := Nat.le_of_dvd hQ h; omega
    obtain ⟨b, hbQ, hbp⟩ := Nat.chineseRemainder (hp.coprime_iff_not_dvd.mpr hpQ).symm a (p-(s+1))
    have hpbi : p ∣ b+(s+1) := by
      apply ((hbp.add_right (s+1)).dvd_iff (dvd_refl _)).mpr
      rw [Nat.sub_add_cancel (by omega : s+1 ≤ p)]
    refine ⟨Q*p, b, Nat.mul_pos hQ hp.pos, htwo.trans (dvd_mul_right _ _), ?_, ?_⟩
    · intro l hl hdiv
      rcases hl.dvd_mul.mp hdiv with h | h
      · have hprior := hunits l hl h
        exact ⟨fun hb => hprior.1 ((hbQ.dvd_iff h).mp hb),
          fun hbd => hprior.2 (((hbQ.add_right d).dvd_iff h).mp hbd)⟩
      · have hlp : l = p := (hp.eq_one_or_self_of_dvd l h).resolve_left hl.ne_one
        subst l
        constructor
        · intro hb
          have hh := Nat.dvd_sub hpbi hb
          have ht : p ∣ s+1 := by simpa using hh
          have := Nat.le_of_dvd (Nat.zero_lt_succ _) ht
          omega
        · intro hbd
          have hh := Nat.dvd_sub hbd hpbi
          have ht : p ∣ d-(s+1) := by simpa only [Nat.add_sub_add_left] using hh
          have := Nat.le_of_dvd (show 0 < d-(s+1) by omega) ht
          omega
    · intro i hi his
      rcases Nat.eq_or_lt_of_le his with rfl | his'
      · exact ⟨p, hp, dvd_mul_left _ _, hpbi⟩
      · obtain ⟨l, hl, hlQ, hla⟩ := hcover _ hi (by omega)
        exact ⟨l, hl, hlQ.trans (dvd_mul_right _ _), ((hbQ.add_right _).dvd_iff hlQ).mpr hla⟩

end OMA.PrimeGapProgressions
namespace OMA.PrimeGapProgressions

private theorem admissible {Q a d : ℕ} (htwo : 2 ∣ Q)
    (hu : ∀ l : ℕ, l.Prime → l ∣ Q → ¬ l ∣ a ∧ ¬ l ∣ a+d)
    (l : ℕ) (hl : l.Prime) : ∃ t : ℕ, ¬ l ∣ a+t*Q ∧ ¬ l ∣ (a+d)+t*Q := by
  by_cases hlQ : l ∣ Q
  · exact ⟨0, by simpa using hu l hl hlQ⟩
  have hl2 : ¬ l ∣ 2 := fun h => hlQ (h.trans htwo)
  have hlQQ : ¬ l ∣ Q+Q := fun h =>
    (hl.dvd_mul.mp (show l ∣ 2*Q by simpa [two_mul] using h)).elim hl2 hlQ
  have distinct (v s : ℕ) (hs : ¬ l ∣ s) : ¬ (l ∣ v ∧ l ∣ v+s) := by
    rintro ⟨hv, hv2⟩
    exact hs (by simpa using Nat.dvd_sub hv2 hv)
  by_contra hn
  have bad (t : ℕ) : l ∣ a+t*Q ∨ l ∣ (a+d)+t*Q := by
    by_contra! h
    exact hn ⟨t,h⟩
  have h0 := bad 0
  have h1 := bad 1
  have h2 := bad 2
  simp only [zero_mul, Nat.add_zero, one_mul, two_mul] at h0 h1 h2
  have h01 := distinct a Q hlQ
  have h02 := distinct a (Q+Q) hlQQ
  have h12 := distinct (a+Q) Q hlQ
  have k01 := distinct (a+d) Q hlQ
  have k02 := distinct (a+d) (Q+Q) hlQQ
  have k12 := distinct ((a+d)+Q) Q hlQ
  simp only [Nat.add_assoc] at *
  tauto

/-- For every positive even gap there is an admissible pair of positive-slope
linear forms. Every intermediate translate has a fixed prime divisor. -/
theorem progression_for_even_gap {d : ℕ} (hd : 0 < d) (even_d : 2 ∣ d) :
    ∃ Q a : ℕ, 0 < Q ∧
      (∀ l : ℕ, l.Prime → ∃ t : ℕ, ¬ l ∣ a+t*Q ∧ ¬ l ∣ (a+d)+t*Q) ∧
      ∀ t i : ℕ, 0 < t → 0 < i → i < d → ¬ (a+t*Q+i).Prime := by
  obtain ⟨Q, a, hQ, htwo, hunits, hcover⟩ := sieve_prefix even_d (d-1) (by omega)
  refine ⟨Q, a, hQ, admissible htwo hunits, ?_⟩
  intro t i ht hi hid hp
  obtain ⟨r, hr, hrQ, hri⟩ := hcover _ hi (by omega)
  have hdiv : r ∣ a+t*Q+i := by
    rw [add_right_comm a (t*Q) i]
    exact dvd_add hri (hrQ.trans (dvd_mul_left _ _))
  have he := (hp.eq_one_or_self_of_dvd r hdiv).resolve_left hr.ne_one
  have hle := Nat.le_of_dvd hQ hrQ
  have htQ : Q ≤ t*Q := by simpa using Nat.mul_le_mul_right Q (show 1 ≤ t by omega)
  omega

end OMA.PrimeGapProgressions

theorem OMA.solution : OMA.R_oeis_a392116_R3.H1 := by
  intro d hd even_d
  exact OMA.PrimeGapProgressions.progression_for_even_gap hd even_d
