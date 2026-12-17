import OMAStatements.S_oeis_a280520

/-! Counterexample at `n = 3`: `⌊H 4⌋ = 2 = ⌊H 3⌋ + 1`, and `1/2 + 1/3 + 1/6 = 1 = ⌊H 3⌋` with
the strictly increasing denominators `2, 3, 6`, whose first term is not `1`.
Original proof: caa1982 (git author); this is a shorter version of it. -/

open OMA.S_oeis_a280520 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a280520.main) := fun h => by
  simpa using h 3 (by norm_num [A055980, H, Finset.sum_range_succ]) ![2, 3, 6] (by decide)
    (by decide) (by norm_num [A055980, H, Finset.sum_range_succ, Fin.sum_univ_succ]) (by norm_num)
