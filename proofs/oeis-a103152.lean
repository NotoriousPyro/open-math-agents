import OMAStatements.S_oeis_a103152
open Finset

/- D. S. McNeil gave the witness in OEIS A103152 in 2010.
   Statement PR #22696 and first Lean disproof PR #33141.
   Above 23, sieving by the primes through 23 suffices since 725 < 29².
   Among the odd numbers at most 725, only the class 3 modulo 6
   can satisfy the proposed divisibility. -/
open OMA.S_oeis_a103152

def oddPrime (n : ℕ) : Bool :=
  if n ≤ 23 then decide (2 < n ∧ n.Prime) else n.gcd 223092870 == 1

lemma table : ∀ n < 726, (n.Prime ∧ Odd n ↔ oddPrime n = true) := by
  simp only [Nat.odd_iff]
  decide +kernel

def count (m : ℕ) := ((range (m / 2 + 1)).filter fun p =>
  oddPrime p && oddPrime (m - 2 * p)).card

lemma counts (m : ℕ) (hm : m < 726) : representations m = count m := by
  unfold representations count
  congr 1
  apply filter_congr
  intro p hp
  simp only [mem_range] at hp
  rw [Bool.and_eq_true, ← table p (by omega), ← table _ (by omega), and_assoc]

lemma witness : Odd 725 ∧ representations 725 = 23 := by
  rw [counts _ (by decide)]
  decide +kernel

lemma exclude (j : Fin 121) : representations (6 * j.1 + 3) ≠ 23 := by
  rw [counts _ (by omega)]
  revert j
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a103152.main) := by
  intro h
  let S := {m : ℕ | Odd m ∧ representations m = 23}
  have hw : 725 ∈ S := witness
  have hle := Nat.sInf_le hw
  obtain ⟨ho, hr⟩ := Nat.sInf_mem (s := S) ⟨725, hw⟩
  have hd : 3 ∣ sInf S := h 23 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨u, hu⟩ := ho
  obtain ⟨v, hv⟩ := hd
  let j : Fin 121 := ⟨sInf S / 6, by omega⟩
  exact exclude j (by rwa [show 6 * j.1 + 3 = sInf S from by dsimp [j]; omega])
