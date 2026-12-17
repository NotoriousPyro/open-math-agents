import OMAStatements.S_mo_258197

/-!
Credit: @bigdegenenergy

The finite range is stated in witness form: it suffices to certify two ordered
prime indices per row. The rows above the cutoff are the open remainder.
-/

namespace OMA.R_mo_258197_R2

/-- For each row from 2 through 1000, two ordered indices give prime entries. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 1000 →
    ∃ i j : ℕ, i < j ∧ j < n ∧
      (n ^ 2 - n + 1 + 2 * i).Prime ∧ (n ^ 2 - n + 1 + 2 * j).Prime

/-- The open prime-count bound for rows beyond the finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n →
    2 ≤ ((Finset.range n).filter fun i => (n ^ 2 - n + 1 + 2 * i).Prime).card

theorem main : H1 → H2 → type_of% @OMA.S_mo_258197.main := by
  intro hFinite hTail n hn
  rcases le_or_gt n 1000 with hBound | hAbove
  · obtain ⟨i, j, hij, hj, hpi, hpj⟩ := hFinite n hn hBound
    apply Finset.one_lt_card.mpr
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hij.trans hj), hpi⟩,
      j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hpj⟩, hij.ne⟩
  · exact hTail n hAbove

end OMA.R_mo_258197_R2
