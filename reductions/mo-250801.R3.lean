import OMAStatements.S_mo_250801

/- Reduction for mo-250801. Credit: @bigdegenenergy. -/
namespace OMA.R_mo_250801_R3

/-- The case `k = 4` in which the coefficients include both `1` and `2`. -/
def H1 : Prop :=
  ∀ a b c : ℤ, 0 < a → 0 < b → 0 < c →
    ((a = 1 ∨ b = 1 ∨ c = 1) ∧ (a = 2 ∨ b = 2 ∨ c = 2)) →
    ∃ x : Fin 6 → ℤ, a * (x 0 ^ 2 + 4 * x 1 ^ 2) + b * (x 2 ^ 2 + 4 * x 3 ^ 2) +
      c * (x 4 ^ 2 + 4 * x 5 ^ 2) = a * b * c

/-- The other triples for `k = 4`, and all positive triples for the five other values. -/
def H2 : Prop :=
  ∀ k ∈ ({4, 5, 6, 7, 8, 10} : Finset ℤ), ∀ a b c : ℤ, 0 < a → 0 < b → 0 < c →
    (k ≠ 4 ∨ ¬ ((a = 1 ∨ b = 1 ∨ c = 1) ∧ (a = 2 ∨ b = 2 ∨ c = 2))) →
    ∃ x : Fin 6 → ℤ, a * (x 0 ^ 2 + k * x 1 ^ 2) + b * (x 2 ^ 2 + k * x 3 ^ 2) +
      c * (x 4 ^ 2 + k * x 5 ^ 2) = a * b * c

theorem sq_emod_two (z : ℤ) : z ^ 2 % 2 = z % 2 := by
  rw [pow_two, Int.mul_emod z z 2]
  have hz : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases hz with h | h <;> rw [h] <;> norm_num

-- Pair two squares whose roots agree modulo 4, after a possible change of sign.
private theorem paired_squares (p q : ℤ)
    (h : (p - q) % 4 = 0 ∨ (p + q) % 4 = 0) :
    ∃ y w : ℤ, 2 * y ^ 2 + 8 * w ^ 2 = p ^ 2 + q ^ 2 := by
  have pairDiff (s t : ℤ) (hst : (s - t) % 4 = 0) :
      ∃ y w : ℤ, 2 * y ^ 2 + 8 * w ^ 2 = s ^ 2 + t ^ 2 := by
    have hy : 2 * ((s + t) / 2) = s + t := by omega
    have hw : 4 * ((s - t) / 4) = s - t := by omega
    refine ⟨(s + t) / 2, (s - t) / 4, ?_⟩
    nlinarith only [congrArg (fun j : ℤ => j ^ 2) hy, congrArg (fun j : ℤ => j ^ 2) hw]
  rcases h with h | h
  · exact pairDiff p q h
  · obtain ⟨y, w, hw⟩ := pairDiff p (-q) (by simpa [sub_neg_eq_add] using h)
    exact ⟨y, w, by simpa using hw⟩

private theorem combine_squares (m e p q : ℤ) (he : e % 2 = 0)
    (hpq : (p - q) % 4 = 0 ∨ (p + q) % 4 = 0) :
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 8 * w ^ 2 =
      m ^ 2 + e ^ 2 + p ^ 2 + q ^ 2 := by
  obtain ⟨y, w, hw⟩ := paired_squares p q hpq
  have he' : 2 * (e / 2) = e := by omega
  refine ⟨m, y, e / 2, w, ?_⟩
  nlinarith only [hw, congrArg (fun j : ℤ => j ^ 2) he']

-- Among a majority triple of odd roots, any two can be paired after a sign change.
-- Among three even roots, two have the same residue modulo 4.
private theorem majority_squares (a b c d : ℤ) (hab : a % 2 ≠ b % 2)
    (hbc : b % 2 = c % 2) (hbd : b % 2 = d % 2) :
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 8 * w ^ 2 =
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  by_cases hb : b % 2 = 0
  · have hp : b % 4 = c % 4 ∨ b % 4 = d % 4 ∨ c % 4 = d % 4 := by omega
    rcases hp with h | h | h
    · have hpair := combine_squares a d b c (by omega) (Or.inl (by omega))
      simpa only [add_assoc, add_left_comm, add_comm] using hpair
    · have hpair := combine_squares a c b d (by omega) (Or.inl (by omega))
      simpa only [add_assoc, add_left_comm, add_comm] using hpair
    · exact combine_squares a b c d hb (Or.inl (by omega))
  · have hpair := combine_squares d a b c (by omega) (by omega)
    simpa only [add_assoc, add_left_comm, add_comm] using hpair

private theorem odd_four_squares (a b c d : ℤ)
    (h : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) % 2 = 1) :
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 8 * w ^ 2 =
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  rw [Int.add_emod (a ^ 2 + b ^ 2 + c ^ 2) (d ^ 2),
      Int.add_emod (a ^ 2 + b ^ 2) (c ^ 2), Int.add_emod (a ^ 2) (b ^ 2),
      sq_emod_two a, sq_emod_two b, sq_emod_two c, sq_emod_two d] at h
  -- With odd sum, exactly one of the four roots has the minority parity.
  have hp : (a % 2 ≠ b % 2 ∧ b % 2 = c % 2 ∧ b % 2 = d % 2) ∨
      (b % 2 ≠ a % 2 ∧ a % 2 = c % 2 ∧ a % 2 = d % 2) ∨
      (c % 2 ≠ a % 2 ∧ a % 2 = b % 2 ∧ a % 2 = d % 2) ∨
      (d % 2 ≠ a % 2 ∧ a % 2 = b % 2 ∧ a % 2 = c % 2) := by omega
  rcases hp with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · exact majority_squares a b c d h₁ h₂ h₃
  · simpa only [add_assoc, add_left_comm, add_comm] using majority_squares b a c d h₁ h₂ h₃
  · simpa only [add_assoc, add_left_comm, add_comm] using majority_squares c a b d h₁ h₂ h₃
  · simpa only [add_assoc, add_left_comm, add_comm] using majority_squares d a b c h₁ h₂ h₃

-- The represented numbers are closed under doubling, so four squares suffice on odd inputs.
private theorem universal_1248 (n : ℕ) :
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 8 * w ^ 2 = (n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      exact ⟨0, 0, 0, 0, by norm_num⟩
    by_cases he : n % 2 = 0
    · obtain ⟨x, y, z, w, hw⟩ := ih (n / 2) (by omega)
      have hn : 2 * ((n / 2 : ℕ) : ℤ) = (n : ℤ) := by omega
      refine ⟨2 * y, x, 2 * w, z, ?_⟩
      linear_combination 2 * hw + hn
    · obtain ⟨a, b, c, d, hs⟩ := Nat.sum_four_squares n
      have hs' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = (n : ℤ) := by
        exact_mod_cast hs
      obtain ⟨x, y, z, w, hw⟩ := odd_four_squares a b c d (by rw [hs']; omega)
      exact ⟨x, y, z, w, hw.trans hs'⟩

private theorem solve_ordered (n : ℤ) (hn : 0 < n) :
    ∃ x : Fin 6 → ℤ, 1 * (x 0 ^ 2 + 4 * x 1 ^ 2) + 2 * (x 2 ^ 2 + 4 * x 3 ^ 2) +
      n * (x 4 ^ 2 + 4 * x 5 ^ 2) = 1 * 2 * n := by
  obtain ⟨x, y, z, w, h⟩ := universal_1248 n.toNat
  rw [Int.toNat_of_nonneg hn.le] at h
  refine ⟨![x, z, y, w, 1, 0], ?_⟩
  change 1 * (x ^ 2 + 4 * z ^ 2) + 2 * (y ^ 2 + 4 * w ^ 2) +
    n * ((1 : ℤ) ^ 2 + 4 * (0 : ℤ) ^ 2) = 1 * 2 * n
  linear_combination h

private theorem swap_first_two {a b c : ℤ}
    (h : ∃ x : Fin 6 → ℤ, a * (x 0 ^ 2 + 4 * x 1 ^ 2) + b * (x 2 ^ 2 + 4 * x 3 ^ 2) +
      c * (x 4 ^ 2 + 4 * x 5 ^ 2) = a * b * c) :
    ∃ x : Fin 6 → ℤ, b * (x 0 ^ 2 + 4 * x 1 ^ 2) + a * (x 2 ^ 2 + 4 * x 3 ^ 2) +
      c * (x 4 ^ 2 + 4 * x 5 ^ 2) = b * a * c := by
  obtain ⟨x, hx⟩ := h
  refine ⟨![x 2, x 3, x 0, x 1, x 4, x 5], ?_⟩
  change b * (x 2 ^ 2 + 4 * x 3 ^ 2) + a * (x 0 ^ 2 + 4 * x 1 ^ 2) +
    c * (x 4 ^ 2 + 4 * x 5 ^ 2) = b * a * c
  linear_combination hx

private theorem swap_last_two {a b c : ℤ}
    (h : ∃ x : Fin 6 → ℤ, a * (x 0 ^ 2 + 4 * x 1 ^ 2) + b * (x 2 ^ 2 + 4 * x 3 ^ 2) +
      c * (x 4 ^ 2 + 4 * x 5 ^ 2) = a * b * c) :
    ∃ x : Fin 6 → ℤ, a * (x 0 ^ 2 + 4 * x 1 ^ 2) + c * (x 2 ^ 2 + 4 * x 3 ^ 2) +
      b * (x 4 ^ 2 + 4 * x 5 ^ 2) = a * c * b := by
  obtain ⟨x, hx⟩ := h
  refine ⟨![x 0, x 1, x 4, x 5, x 2, x 3], ?_⟩
  change a * (x 0 ^ 2 + 4 * x 1 ^ 2) + c * (x 4 ^ 2 + 4 * x 5 ^ 2) +
    b * (x 2 ^ 2 + 4 * x 3 ^ 2) = a * c * b
  linear_combination hx

/-- The special case is proved unconditionally by the universal form above. -/
theorem special_case : H1 := by
  intro a b c ha hb hc hp
  rcases hp with ⟨h₁ | h₁ | h₁, h₂ | h₂ | h₂⟩
  all_goals first | (exfalso; omega) | subst_vars
  · exact solve_ordered c hc
  · exact swap_last_two (solve_ordered b hb)
  · exact swap_first_two (solve_ordered c hc)
  · exact swap_first_two (swap_last_two (solve_ordered a ha))
  · exact swap_last_two (swap_first_two (solve_ordered b hb))
  · exact swap_last_two (swap_first_two (swap_last_two (solve_ordered a ha)))

/-- The two disjoint ranges cover the target. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_250801.main := by
  intro h₁ h₂ k hk a b c ha hb hc
  by_cases h4 : k = 4
  · by_cases hp : (a = 1 ∨ b = 1 ∨ c = 1) ∧ (a = 2 ∨ b = 2 ∨ c = 2)
    · subst k
      exact h₁ a b c ha hb hc hp
    · exact h₂ k hk a b c ha hb hc (Or.inr hp)
  · exact h₂ k hk a b c ha hb hc (Or.inl h4)

end OMA.R_mo_250801_R3
