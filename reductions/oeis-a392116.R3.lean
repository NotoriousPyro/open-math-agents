import OMAStatements.S_oeis_a392116

/-! Multiples of ten are even gaps. Choose an arithmetic progression in which every
interior position is composite and the two endpoints have no common local obstruction.
The remaining prime-pair input is the equal-slope two-linear-form case of Dickson's
conjecture. The conversion of the two gap families to differences
of prime quotients reuses the merged R1 proof by @keiichisince1986-bot. -/
namespace OMA.R_oeis_a392116_R3

open OMA.S_oeis_a392116

/-- A progression with two locally admissible endpoint forms and composite values
at every intervening offset for positive parameters. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → 2 ∣ d → ∃ Q a : ℕ, 0 < Q ∧
    (∀ l : ℕ, l.Prime → ∃ t : ℕ, ¬ l ∣ a+t*Q ∧ ¬ l ∣ (a+d)+t*Q) ∧
    ∀ t i : ℕ, 0 < t → 0 < i → i < d → ¬ (a+t*Q+i).Prime

/-- The equal-slope, two-form case of Dickson's conjecture. The two forms
need simultaneous prime values at just one positive parameter. -/
def H2 : Prop :=
  ∀ Q a b : ℕ, 0 < Q → a < b →
    (∀ l : ℕ, l.Prime → ∃ t : ℕ, ¬ l ∣ a+t*Q ∧ ¬ l ∣ b+t*Q) →
    ∃ t : ℕ, 0 < t ∧ (a+t*Q).Prime ∧ (b+t*Q).Prime

lemma even_gap (hcover : H1) (hpairs : H2) {d : ℕ} (hpos : 0 < d) (heven : 2 ∣ d) :
    ∃ p : ℕ, p.Prime ∧ (p+d).Prime ∧ ∀ z : ℕ, p < z → z < p+d → ¬ z.Prime := by
  obtain ⟨Q, a, hQ, hadm, hgap⟩ := hcover d hpos heven
  obtain ⟨t, ht, h1, h2⟩ := hpairs Q a (a+d) hQ (by omega) hadm
  refine ⟨a+t*Q, h1, by simpa only [add_right_comm a (t*Q) d] using h2, ?_⟩
  intro z hz hz'
  have h := hgap t (z-(a+t*Q)) ht (by omega) (by omega)
  rwa [Nat.add_sub_of_le (by omega)] at h

lemma consecutive {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hlt : p < r)
    (empty : ∀ q : ℕ, p < q → q < r → ¬ q.Prime) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = r/5 - p/5 := by
  let i := Nat.count Nat.Prime p
  have h0 : Nat.nth Nat.Prime i = p := Nat.nth_count hp
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hl : p < Nat.nth Nat.Prime (i+1) := h0 ▸ hmono (Nat.lt_succ_self i)
  have hu : Nat.nth Nat.Prime (i+1) ≤ r := by
    rw [← Nat.nth_count hr]
    apply hmono.monotone
    have hi : i < Nat.count Nat.Prime r := by
      apply hmono.lt_iff_lt.mp
      rwa [h0,Nat.nth_count hr]
    omega
  have he : Nat.nth Nat.Prime (i+1) = r := by
    by_contra h
    exact empty _ hl (by omega) (Nat.prime_nth_prime _)
  exact ⟨i+1,by omega,by simp [a,he,h0]⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392116.main := by
  intro hc hdick m
  by_cases h0 : m = 0
  · subst m
    exact ⟨1,by decide,by norm_num [a,Nat.nth_prime_one_eq_three,Nat.nth_prime_zero_eq_two]⟩
  by_cases h1 : m = 1
  · subst m
    exact ⟨2,by decide,by norm_num [a,Nat.nth_prime_one_eq_three,Nat.nth_prime_two_eq_five]⟩
  let k := m/2
  have hk : 0 < k := by dsimp [k]; omega
  by_cases e : m%2 = 0
  · obtain ⟨p,hp,hr,empty⟩ := even_gap hc hdick (d := 10*k) (by omega) ⟨5*k, by omega⟩
    obtain ⟨n,hn,ha⟩ := consecutive hp hr (by omega) empty
    exact ⟨n,hn,by dsimp [k] at ha; omega⟩
  · obtain ⟨p,hp,hr,empty⟩ := even_gap hc hdick (d := 10*k+4) (by omega) ⟨5*k+2, by omega⟩
    have hp5 : 5 < p := by
      by_contra! hle
      exact empty 7 (by omega) (by omega) (by decide)
    obtain ⟨n,hn,ha⟩ := consecutive hp hr (by omega) empty
    have hres : p%5 ≠ 0 := by
      intro h
      have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp
        (Nat.dvd_of_mod_eq_zero h)
      omega
    exact ⟨n,hn,by dsimp [k] at ha; omega⟩

end OMA.R_oeis_a392116_R3
