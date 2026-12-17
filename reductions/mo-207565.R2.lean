import OMAStatements.S_mo_207565

/-! Reduction credited to @bigdegenenergy. -/

namespace OMA.R_mo_207565_R2

open OMA.S_mo_207565 (d)

/-- Finite certification: check all starting indices through 100, including
successors lying beyond 100. This range exhibits each of the three gap sizes. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 100 → 0 < d k →
    0 < d (k + 1) ∨ 0 < d (k + 2) ∨ 0 < d (k + 3)

/-- The complementary tail: no positive start above 100 is followed by
three nonpositive differences. -/
def H2 : Prop :=
  ∀ k : ℕ, 100 < k → d (k + 1) ≤ 0 → d (k + 2) ≤ 0 → d (k + 3) ≤ 0 → d k ≤ 0

/-- Split at the end of the finite certificate. On the tail, three failures
would contradict positivity at the starting index. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_207565.main := by
  intro h₁ h₂ k hk hd
  have hs : 0 < d (k + 1) ∨ 0 < d (k + 2) ∨ 0 < d (k + 3) := by
    by_cases hb : k ≤ 100
    · exact h₁ k hk hb hd
    · by_contra h
      push_neg at h
      exact (not_lt_of_ge (h₂ k (lt_of_not_ge hb) h.1 h.2.1 h.2.2)) hd
  rcases hs with h | h | h
  · exact ⟨1, by simp, h⟩
  · exact ⟨2, by simp, h⟩
  · exact ⟨3, by simp, h⟩

end OMA.R_mo_207565_R2
