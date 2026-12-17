import OMAStatements.S_oeis_a229244

-- Following #132263, split n - 4 by parity. Nat.mul_add_div handles every
-- half-index, leaving one subtraction rule for the binomial coefficients.
theorem OMA.solution : type_of% @OMA.S_oeis_a229244.main := by
  rintro (_ | _ | _ | _ | k) h <;> try omega
  obtain ⟨i, rfl | rfl⟩ := k.even_or_odd' <;>
    simp (disch := omega) [S_oeis_a229244.a, add_assoc, Nat.mul_add_div,
      Nat.cast_choose ℚ, show ∀ m c, m ≤ c → 2*i+c-(i+m) = i+(c-m) by omega,
      Nat.factorial_succ] <;>
    field_simp <;> ring
