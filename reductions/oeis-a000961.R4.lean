import OMAStatements.S_oeis_a000961
import Mathlib

/-!
# Splitting by the divisor condition on the cofactor

Write `m = ∏ q^{a_q}` and, for each prime `q ∣ m`, put `r_q = m / q^{a_q}`.  The condition

  for every prime `q ∣ m`,  `q ∣ r_q - φ(r_q)`   (with `r_q = m / q^{v_q(m)}`)

is equivalent to the congruence of the problem.

H1 is that equivalence.  H2 is the arithmetic exclusion: no `m` with a prime factor other
than a single prime power satisfies that condition.

The power-sum count and the reduction of the congruence are adapted from the merged
contributions of @GarnetCullet and @Dolcruz.
-/

namespace OMA.R_oeis_a000961_R4
open Finset OMA.S_oeis_a000961

def H1 : Prop := ∀ m : ℕ, 0 < m →
  (((∑ k ∈ range m, k ^ m.totient) % m = m.totient % m) ↔
    ∀ q : ℕ, q.Prime → q ∣ m →
      q ∣ m / q ^ (m.factorization q) -
        (m / q ^ (m.factorization q)).totient)

def H2 : Prop := ∀ m : ℕ, 0 < m →
  (∀ q : ℕ, q.Prime → q ∣ m →
    q ∣ m / q ^ (m.factorization q) -
      (m / q ^ (m.factorization q)).totient) → InA000961 m

/-- Every term of A000961 satisfies the divisor condition. -/
lemma cond_of_inA000961 (m : ℕ) (hm : InA000961 m) :
    ∀ q : ℕ, q.Prime → q ∣ m →
      q ∣ m / q ^ (m.factorization q) -
        (m / q ^ (m.factorization q)).totient := by
  intro q hq hqm
  rcases hm with rfl | hpow
  · exact absurd hqm (hq.not_dvd_one)
  · obtain ⟨p, n, hp, hn, rfl⟩ := (isPrimePow_nat_iff m).mp hpow
    have hqp : q = p :=
      (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqm)
    subst hqp
    have hfac : (q ^ n).factorization q = n := by
      rw [Nat.Prime.factorization_pow hq]
      simp
    rw [hfac]
    have hpos : 0 < q := hq.pos
    have h1 : q ^ n / q ^ n = 1 := Nat.div_self (pow_pos hpos n)
    rw [h1, Nat.totient_one]
    simp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000961.main := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  intro m hm
  have h1' : ((∑ k ∈ range m, k ^ m.totient) % m = m.totient % m) ↔
      ∀ q : ℕ, q.Prime → q ∣ m →
        q ∣ m / q ^ (m.factorization q) -
          (m / q ^ (m.factorization q)).totient :=
    h1 m hm
  have h2' : (∀ q : ℕ, q.Prime → q ∣ m →
        q ∣ m / q ^ (m.factorization q) -
          (m / q ^ (m.factorization q)).totient) → InA000961 m := h2 m hm
  constructor
  · intro hIn
    exact h1'.mpr (cond_of_inA000961 m hIn)
  · intro hcong
    exact h2' (h1'.mp hcong)

end OMA.R_oeis_a000961_R4
