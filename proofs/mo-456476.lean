import OMAStatements.S_mo_456476
import Mathlib

/-!
Original proof of `mo-456476`. The Hasse bound `|N₃ - 4| ≤ 2√3 < 4` together with `3 ∣ N₃` and
`N₃ > 0` forces `N₃ ∈ {3, 6}`. In either case the integrality of `c₀ · (sha · c_tam) / 9 · N₃`
says that `3` divides the integer `c₀ · sha · c_tam`, hence (3 being prime) one of the factors.
-/

theorem OMA.solution : type_of% @OMA.S_mo_456476.main := by
  intro c_0 c_tam sha N_3 L hN h3 habs hL ⟨k, hk⟩
  have hlt : N_3 < 8 := by
    by_contra! h
    have hc : (8 : ℝ) ≤ (N_3 : ℝ) := Nat.cast_le.2 h
    rw [abs_of_nonneg (by linarith)] at habs
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hN' : N_3 = 3 ∨ N_3 = 6 := by interval_cases N_3 <;> omega
  rw [hL] at hk
  push_cast at hk
  have hA : (3 : ℤ) ∣ ((c_0 * sha * c_tam : ℕ) : ℤ) := by
    rcases hN' with rfl | rfl
    · have h3q : ((c_0 * sha * c_tam : ℕ) : ℚ) = 3 * (k : ℚ) := by
        have := congrArg (fun q : ℚ => 3 * q) hk
        push_cast at this ⊢
        ring_nf at this ⊢
        linarith
      exact ⟨k, by exact_mod_cast h3q⟩
    · have h2q : 2 * ((c_0 * sha * c_tam : ℕ) : ℚ) = 3 * (k : ℚ) := by
        have := congrArg (fun q : ℚ => 3 * q) hk
        push_cast at this ⊢
        ring_nf at this ⊢
        linarith
      have h2z : 2 * ((c_0 * sha * c_tam : ℕ) : ℤ) = 3 * k := by exact_mod_cast h2q
      exact ⟨k / 2, by omega⟩
  rcases Nat.prime_three.dvd_mul.mp (by exact_mod_cast hA) with h | h
  · rcases Nat.prime_three.dvd_mul.mp h with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr h')
  · exact Or.inr (Or.inl h)
