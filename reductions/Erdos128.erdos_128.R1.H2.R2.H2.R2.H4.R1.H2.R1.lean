import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H2.R1 of step Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H2

/-!
# Reduction of `Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H2`

Exact finite-`n` 79-state 2-rooted 4-free-vertex with-replacement flag algebra reduction
around a maximum-weight heavy edge `u ~ v`, combined with 6-cut fractional duality.
Splits `H4.R1.H2` into two disjoint tightened leaves:
* `H1`: 4-colorable sliver (`n^2 < 9 * e`, `250 * e < 29 * n^2`, `¬ G.Colorable 3`,
  `1000 * α < 358 * n`, `500 * (d(x)+d(y)) < 261 * n`, `17 n^2 < 1000 * e(G[R]) < 22 n^2`,
  `¬ (G.induce R).Colorable 2`, `23 ≤ n`, `∃ C_4`).
* `H2`: Non-4-colorable core (`n^2 < 10 * e`, `250 * e < 29 * n^2`, `¬ G.Colorable 4`,
  with the same tightened invariants).
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1

/-- `H1`: 4-colorable heavy-edge triple-sub-half sliver (`n^2 < 9 * e`, `250 * e < 29 * n^2`,
`¬ G.Colorable 3`, `1000 * α < 358 * n`, max-edge sum `< 261n/500`, `17n^2 < 1000*e(G[R]) < 22n^2`,
`G[R]` non-bipartite, `∃ C_4`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    G.CliqueFree 3 → 23 ≤ n → G.Colorable 4 → ¬ G.Colorable 3 →
    n ^ 2 < 9 * e → 250 * e < 29 * n ^ 2 →
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 358 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    10 * n * e < 6 * (∑ v, (G.neighborSet v).ncard ^ 2) + n ^ 3 →
    3 * n * (∑ v, (G.neighborSet v).ncard ^ 2) + 8 * e ^ 2 <
      2 * n ^ 2 * e + 6 * (∑ v, (G.neighborSet v).ncard ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (n - 1 - (G.neighborSet v).ncard) * (n - 2 * (G.neighborSet v).ncard)) →
    (∃ v : V, 125 * (G.neighborSet v).ncard < 29 * n) →
    (∀ x y : V, G.Adj x y → 500 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) < 261 * n) →
    (∃ u v : V, let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
      G.Adj u v ∧ n < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) ∧
      (∀ x y : V, G.Adj x y →
        (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
          (G.neighborSet u).ncard + (G.neighborSet v).ncard) ∧
      17 * n ^ 2 < 1000 * (G.induce R).edgeSet.ncard ∧
      1000 * (G.induce R).edgeSet.ncard < 22 * n ^ 2 ∧
      ¬ (G.induce R).Colorable 2) →
    (∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < n) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

/-- `H2`: Non-4-colorable heavy-edge triple-sub-half core (`n^2 < 10 * e`, `250 * e < 29 * n^2`,
`¬ G.Colorable 4`, `1000 * α < 358 * n`, max-edge sum `< 261n/500`, `17n^2 < 1000*e(G[R]) < 22n^2`,
`G[R]` non-bipartite, `∃ C_4`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    G.CliqueFree 3 → 23 ≤ n → ¬ G.Colorable 4 → ¬ G.Colorable 3 →
    n ^ 2 < 10 * e → 250 * e < 29 * n ^ 2 →
    11240 * (∑ v, (G.neighborSet v).ncard ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 358 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    10 * n * e < 6 * (∑ v, (G.neighborSet v).ncard ^ 2) + n ^ 3 →
    3 * n * (∑ v, (G.neighborSet v).ncard ^ 2) + 8 * e ^ 2 <
      2 * n ^ 2 * e + 6 * (∑ v, (G.neighborSet v).ncard ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (n - 1 - (G.neighborSet v).ncard) * (n - 2 * (G.neighborSet v).ncard)) →
    (∃ v : V, 125 * (G.neighborSet v).ncard < 29 * n) →
    (∀ x y : V, G.Adj x y → 500 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) < 261 * n) →
    (∃ u v : V, let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
      G.Adj u v ∧ n < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) ∧
      (∀ x y : V, G.Adj x y →
        (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
          (G.neighborSet u).ncard + (G.neighborSet v).ncard) ∧
      17 * n ^ 2 < 1000 * (G.induce R).edgeSet.ncard ∧
      1000 * (G.induce R).edgeSet.ncard < 22 * n ^ 2 ∧
      ¬ (G.induce R).Colorable 2) →
    (∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < n) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2


section Helpers

/- ## Section 1: Elementary graph and fractional-cut helpers -/

private lemma not_adj_of_common_nbr {V : Type} {G : SimpleGraph V}
    (hTF : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) : ¬ G.Adj b c :=
  not_adj_of_cliqueFree_three hTF hab.symm hac

private lemma sum_ite_int_eq_card {V : Type} [Fintype V] (p : V → Prop) [DecidablePred p] :
    (∑ x : V, if p x then (1 : ℤ) else 0) = (#(Finset.univ.filter p) : ℤ) := by
  rw [Finset.card_filter]; push_cast; rfl

private lemma sum_ite_mem_int_eq_card {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) :
    (∑ x : V, if x ∈ S then (1 : ℤ) else 0) = (#S : ℤ) := by
  rw [sum_ite_int_eq_card, Finset.filter_mem_eq_inter, Finset.univ_inter]

private def crossEdges {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : ℕ :=
  ∑ x ∈ A, #(B.filter (G.Adj x))

private lemma crossEdges_eq_sum_ite {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    crossEdges G A B = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0 := by
  simp only [crossEdges, Finset.card_filter]

private lemma crossEdges_comm {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    crossEdges G A B = crossEdges G B A := by
  rw [crossEdges_eq_sum_ite, crossEdges_eq_sum_ite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp [G.adj_comm]

private lemma crossEdges_self_eq_two_mul_induce {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    crossEdges G S S = 2 * (G.induce (S : Set V)).edgeSet.ncard := by
  exact (two_mul_induce_edgeSet_ncard G S).symm

private lemma crossEdges_univ_eq_two_mul {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    crossEdges G Finset.univ Finset.univ = 2 * G.edgeSet.ncard := by
  rw [two_mul_edgeSet_ncard G]
  dsimp only [crossEdges]
  refine Finset.sum_congr rfl fun v _ => (ncard_neighborSet_eq_card_filter G v).symm

private lemma crossEdges_union_left {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hAB : Disjoint A B) :
    crossEdges G (A ∪ B) C = crossEdges G A C + crossEdges G B C := by
  simp only [crossEdges, Finset.sum_union hAB]

private lemma crossEdges_union_right {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hBC : Disjoint B C) :
    crossEdges G A (B ∪ C) = crossEdges G A B + crossEdges G A C := by
  rw [crossEdges_comm, crossEdges_union_left G hBC, crossEdges_comm, crossEdges_comm G C A]

private lemma crossEdges_indep_self {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    crossEdges G S S = 0 := by
  rw [crossEdges_eq_sum_ite]
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
  simp [hS x hx y hy]

private lemma crossEdges_bipartite_eq_induce {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hAB : Disjoint A B)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) :
    crossEdges G A B = (G.induce ((A ∪ B : Finset V) : Set V)).edgeSet.ncard := by
  have h1 := crossEdges_self_eq_two_mul_induce G (A ∪ B)
  rw [crossEdges_union_left G hAB, crossEdges_union_right G hAB, crossEdges_union_right G hAB,
    crossEdges_indep_self G hA, crossEdges_indep_self G hB, crossEdges_comm G B A] at h1
  omega

/-- Unified fractional cut for an independent set `I` and disjoint `S` with `2*|S| < n` and
`n ≤ 2*(|I| + |S|)`: forces `2 * |I| * n^2 ≤ 50 * e(I, S) * (n - 2*|S|) + 50 * (2*e(G[S])) * |I|`. -/
private lemma indep_bipartite_cut_R1 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (I S : Finset V)
    (hdisj : Disjoint I S)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hS_lt : 2 * #S < Fintype.card V)
    (hcov : Fintype.card V ≤ 2 * (#I + #S)) :
    2 * (#I : ℤ) * (Fintype.card V : ℤ) ^ 2 ≤
      50 * (crossEdges G I S : ℤ) * ((Fintype.card V : ℤ) - 2 * (#S : ℤ)) +
      50 * (crossEdges G S S : ℤ) * (#I : ℤ) := by
  set n := Fintype.card V
  by_cases hI0 : #I = 0
  · have hI_empty : I = ∅ := Finset.card_eq_zero.mp hI0
    subst hI_empty
    simp [crossEdges]
  · have hI_pos : 0 < #I := Nat.pos_of_ne_zero hI0
    have hIq_pos : (0 : ℚ) < (#I : ℚ) := by exact_mod_cast hI_pos
    have hS_lt_q : 2 * (#S : ℚ) < (n : ℚ) := by exact_mod_cast hS_lt
    have hcov_q : (n : ℚ) ≤ 2 * ((#I : ℚ) + (#S : ℚ)) := by exact_mod_cast hcov
    let w : ℚ := ((n : ℚ) - 2 * (#S : ℚ)) / (2 * (#I : ℚ))
    have hw0 : 0 ≤ w := div_nonneg (by linarith) (by linarith)
    have hw1 : w ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    let x : V → ℚ := fun v => if v ∈ S then 1 else if v ∈ I then w else 0
    have hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1 := by
      intro v; dsimp only [x]
      split_ifs <;> constructor <;> linarith
    have hsum : (n : ℚ) / 2 ≤ ∑ v : V, x v := by
      have hsub : S ∪ I ⊆ Finset.univ := Finset.subset_univ _
      have hzero : ∀ v ∈ (Finset.univ : Finset V), v ∉ S ∪ I → x v = 0 := by
        intro v _ hv
        simp only [Finset.mem_union, not_or] at hv
        simp [x, hv.1, hv.2]
      rw [← Finset.sum_subset hsub hzero, Finset.sum_union hdisj.symm]
      have h1 : ∑ v ∈ S, x v = (#S : ℚ) := by
        trans ∑ _v ∈ S, (1 : ℚ)
        · exact Finset.sum_congr rfl fun v hv => by simp [x, hv]
        · simp
      have h2 : ∑ v ∈ I, x v = (#I : ℚ) * w := by
        trans ∑ _v ∈ I, w
        · exact Finset.sum_congr rfl fun v hv => by
            have hvS : v ∉ S := Finset.disjoint_left.mp hdisj hv
            simp [x, hv, hvS]
        · simp
      rw [h1, h2]
      dsimp only [w]
      field_simp [ne_of_gt hIq_pos]
      linarith
    have hedge_gt : (n : ℚ) ^ 2 < 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) := by
      by_contra hle
      push Not at hle
      obtain ⟨V', hV'1, hV'2⟩ := fractional_sparse_half_half G x hbox hsum hle
      exact absurd hV'2 (not_le.mpr (hH V' hV'1))
    have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
        (crossEdges G S S : ℚ) + 2 * w * (crossEdges G I S : ℚ) := by
      have hsub : S ∪ I ⊆ Finset.univ := Finset.subset_univ _
      have houter : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
          ∑ u ∈ S ∪ I, ∑ v ∈ S ∪ I, if G.Adj u v then x u * x v else 0 := by
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_subset hsub]
          intro v _ hv
          simp only [Finset.mem_union, not_or] at hv
          simp [x, hv.1, hv.2]
        · intro u _ hu
          simp only [Finset.mem_union, not_or] at hu
          refine Finset.sum_eq_zero fun v _ => ?_
          simp [x, hu.1, hu.2]
      rw [houter, Finset.sum_union hdisj.symm]
      simp_rw [Finset.sum_union hdisj.symm]
      have hSS : (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then x u * x v else 0) = (crossEdges G S S : ℚ) := by
        rw [crossEdges_eq_sum_ite]; push_cast
        refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
        simp [x, hu, hv]
      have hSI : (∑ u ∈ S, ∑ v ∈ I, if G.Adj u v then x u * x v else 0) = w * (crossEdges G I S : ℚ) := by
        rw [crossEdges_comm G I S, crossEdges_eq_sum_ite]; push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvS : v ∉ S := Finset.disjoint_left.mp hdisj hv
        simp only [x, hu, hv, hvS, ↓reduceIte, one_mul, mul_ite, mul_one, mul_zero]
      have hIS : (∑ u ∈ I, ∑ v ∈ S, if G.Adj u v then x u * x v else 0) = w * (crossEdges G I S : ℚ) := by
        rw [crossEdges_eq_sum_ite]; push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        have huS : u ∉ S := Finset.disjoint_left.mp hdisj hu
        simp only [x, hu, hv, huS, ↓reduceIte, mul_one, mul_ite, mul_zero]
      have hII : (∑ u ∈ I, ∑ v ∈ I, if G.Adj u v then x u * x v else 0) = 0 := by
        refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
        simp [hI u hu v hv]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hSS, hSI, hIS, hII]
      ring
    rw [hquad] at hedge_gt
    have hmul : 2 * (#I : ℚ) * (n : ℚ) ^ 2 <
        2 * (#I : ℚ) * (25 * ((crossEdges G S S : ℚ) + 2 * w * (crossEdges G I S : ℚ))) := by
      nlinarith
    have hsimp : 2 * (#I : ℚ) * (25 * ((crossEdges G S S : ℚ) + 2 * w * (crossEdges G I S : ℚ))) =
        50 * (crossEdges G I S : ℚ) * ((n : ℚ) - 2 * (#S : ℚ)) +
        50 * (crossEdges G S S : ℚ) * (#I : ℚ) := by
      dsimp only [w]
      field_simp [ne_of_gt hIq_pos]
      ring
    rw [hsimp] at hmul
    exact_mod_cast le_of_lt hmul

/-- Fractional cut `fcut_10R`: weight `1` on indep `A` and `(n - 2|A|)/(2|R|)` on disjoint `R`. -/
private lemma fcut_10R_ineq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (A R : Finset V)
    (hdisj : Disjoint A R)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hA_lt : 2 * #A < Fintype.card V)
    (hcov : Fintype.card V ≤ 2 * (#A + #R)) :
    8 * (#R : ℤ) ^ 2 * (Fintype.card V : ℤ) ^ 2 ≤
      200 * (crossEdges G A R : ℤ) * (#R : ℤ) * ((Fintype.card V : ℤ) - 2 * (#A : ℤ)) +
      50 * (crossEdges G R R : ℤ) * ((Fintype.card V : ℤ) - 2 * (#A : ℤ)) ^ 2 := by
  set n := Fintype.card V
  by_cases hR0 : #R = 0
  · have hR_empty : R = ∅ := Finset.card_eq_zero.mp hR0
    subst hR_empty
    simp [crossEdges]
  · have hR_pos : 0 < #R := Nat.pos_of_ne_zero hR0
    have hRq_pos : (0 : ℚ) < (#R : ℚ) := by exact_mod_cast hR_pos
    have hA_lt_q : 2 * (#A : ℚ) < (n : ℚ) := by exact_mod_cast hA_lt
    have hcov_q : (n : ℚ) ≤ 2 * ((#A : ℚ) + (#R : ℚ)) := by exact_mod_cast hcov
    let w : ℚ := ((n : ℚ) - 2 * (#A : ℚ)) / (2 * (#R : ℚ))
    have hw0 : 0 ≤ w := div_nonneg (by linarith) (by linarith)
    have hw1 : w ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    let x : V → ℚ := fun v => if v ∈ A then 1 else if v ∈ R then w else 0
    have hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1 := by
      intro v; dsimp only [x]
      split_ifs <;> constructor <;> linarith
    have hsum : (n : ℚ) / 2 ≤ ∑ v : V, x v := by
      have hsub : A ∪ R ⊆ Finset.univ := Finset.subset_univ _
      have hzero : ∀ v ∈ (Finset.univ : Finset V), v ∉ A ∪ R → x v = 0 := by
        intro v _ hv
        simp only [Finset.mem_union, not_or] at hv
        simp [x, hv.1, hv.2]
      rw [← Finset.sum_subset hsub hzero, Finset.sum_union hdisj]
      have h1 : ∑ v ∈ A, x v = (#A : ℚ) := by
        trans ∑ _v ∈ A, (1 : ℚ)
        · exact Finset.sum_congr rfl fun v hv => by simp [x, hv]
        · simp
      have h2 : ∑ v ∈ R, x v = (#R : ℚ) * w := by
        trans ∑ _v ∈ R, w
        · exact Finset.sum_congr rfl fun v hv => by
            have hvA : v ∉ A := Finset.disjoint_right.mp hdisj hv
            simp [x, hv, hvA]
        · simp
      rw [h1, h2]
      dsimp only [w]
      field_simp [ne_of_gt hRq_pos]
      linarith
    have hedge_gt : (n : ℚ) ^ 2 < 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) := by
      by_contra hle
      push Not at hle
      obtain ⟨V', hV'1, hV'2⟩ := fractional_sparse_half_half G x hbox hsum hle
      exact absurd hV'2 (not_le.mpr (hH V' hV'1))
    have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
        2 * w * (crossEdges G A R : ℚ) + w ^ 2 * (crossEdges G R R : ℚ) := by
      have hsub : A ∪ R ⊆ Finset.univ := Finset.subset_univ _
      have houter : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
          ∑ u ∈ A ∪ R, ∑ v ∈ A ∪ R, if G.Adj u v then x u * x v else 0 := by
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_subset hsub]
          intro v _ hv
          simp only [Finset.mem_union, not_or] at hv
          simp [x, hv.1, hv.2]
        · intro u _ hu
          simp only [Finset.mem_union, not_or] at hu
          refine Finset.sum_eq_zero fun v _ => ?_
          simp [x, hu.1, hu.2]
      rw [houter, Finset.sum_union hdisj]
      simp_rw [Finset.sum_union hdisj]
      have hAA : (∑ u ∈ A, ∑ v ∈ A, if G.Adj u v then x u * x v else 0) = 0 := by
        refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
        simp [hA u hu v hv]
      have hAR : (∑ u ∈ A, ∑ v ∈ R, if G.Adj u v then x u * x v else 0) = w * (crossEdges G A R : ℚ) := by
        rw [crossEdges_eq_sum_ite]; push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvA : v ∉ A := Finset.disjoint_right.mp hdisj hv
        simp only [x, hu, hv, hvA, ↓reduceIte, one_mul, mul_ite, mul_one, mul_zero]
      have hRA : (∑ u ∈ R, ∑ v ∈ A, if G.Adj u v then x u * x v else 0) = w * (crossEdges G A R : ℚ) := by
        rw [crossEdges_comm G A R, crossEdges_eq_sum_ite]; push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        have huA : u ∉ A := Finset.disjoint_right.mp hdisj hu
        simp only [x, hu, hv, huA, ↓reduceIte, mul_one, mul_ite, mul_zero]
      have hRR : (∑ u ∈ R, ∑ v ∈ R, if G.Adj u v then x u * x v else 0) = w ^ 2 * (crossEdges G R R : ℚ) := by
        rw [crossEdges_eq_sum_ite]; push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        have huA : u ∉ A := Finset.disjoint_right.mp hdisj hu
        have hvA : v ∉ A := Finset.disjoint_right.mp hdisj hv
        simp only [x, hu, hv, huA, hvA, ↓reduceIte, sq, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hAA, hAR, hRA, hRR]
      ring
    rw [hquad] at hedge_gt
    have hmul : 8 * (#R : ℚ) ^ 2 * (n : ℚ) ^ 2 <
        8 * (#R : ℚ) ^ 2 * (25 * (2 * w * (crossEdges G A R : ℚ) + w ^ 2 * (crossEdges G R R : ℚ))) := by
      have hpos8 : (0 : ℚ) < 8 * (#R : ℚ) ^ 2 := by positivity
      nlinarith
    have hsimp : 8 * (#R : ℚ) ^ 2 * (25 * (2 * w * (crossEdges G A R : ℚ) + w ^ 2 * (crossEdges G R R : ℚ))) =
        200 * (crossEdges G A R : ℚ) * (#R : ℚ) * ((n : ℚ) - 2 * (#A : ℚ)) +
        50 * (crossEdges G R R : ℚ) * ((n : ℚ) - 2 * (#A : ℚ)) ^ 2 := by
      dsimp only [w]
      field_simp [ne_of_gt hRq_pos]
      ring
    rw [hsimp] at hmul
    exact_mod_cast le_of_lt hmul

/-- General fractional cut on a 4-independent-set partition `(A, B, R1, R2)` of `V`. -/
private lemma four_indep_part_cut {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (A B R1 R2 : Finset V)
    (hAB : Disjoint A B) (hAR1 : Disjoint A R1) (hAR2 : Disjoint A R2)
    (hBR1 : Disjoint B R1) (hBR2 : Disjoint B R2) (hR1R2 : Disjoint R1 R2)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hR1 : ∀ x ∈ R1, ∀ y ∈ R1, ¬ G.Adj x y)
    (hR2 : ∀ x ∈ R2, ∀ y ∈ R2, ¬ G.Adj x y)
    (x0 x1 x2 x3 : ℚ)
    (hx0 : 0 ≤ x0 ∧ x0 ≤ 1) (hx1 : 0 ≤ x1 ∧ x1 ≤ 1)
    (hx2 : 0 ≤ x2 ∧ x2 ≤ 1) (hx3 : 0 ≤ x3 ∧ x3 ≤ 1)
    (hmass : (Fintype.card V : ℚ) / 2 ≤
      (#A : ℚ) * x0 + (#B : ℚ) * x1 + (#R1 : ℚ) * x2 + (#R2 : ℚ) * x3) :
    (Fintype.card V : ℚ) ^ 2 < 50 * (
      x0 * x1 * (crossEdges G A B : ℚ) +
      x0 * x2 * (crossEdges G A R1 : ℚ) +
      x0 * x3 * (crossEdges G A R2 : ℚ) +
      x1 * x2 * (crossEdges G B R1 : ℚ) +
      x1 * x3 * (crossEdges G B R2 : ℚ) +
      x2 * x3 * (crossEdges G R1 R2 : ℚ)) := by
  let x : V → ℚ := fun v =>
    if v ∈ A then x0 else if v ∈ B then x1 else if v ∈ R1 then x2 else if v ∈ R2 then x3 else 0
  have hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1 := by
    intro v; dsimp only [x]
    split_ifs
    · exact hx0
    · exact hx1
    · exact hx2
    · exact hx3
    · exact ⟨le_refl 0, by norm_num⟩
  let U : Finset V := A ∪ (B ∪ (R1 ∪ R2))
  have hdisj_BR : Disjoint B (R1 ∪ R2) := Finset.disjoint_union_right.mpr ⟨hBR1, hBR2⟩
  have hdisj_ABR : Disjoint A (B ∪ (R1 ∪ R2)) :=
    Finset.disjoint_union_right.mpr ⟨hAB, Finset.disjoint_union_right.mpr ⟨hAR1, hAR2⟩⟩
  have hxA : ∀ v ∈ A, x v = x0 := fun v hv => by simp [x, hv]
  have hxB : ∀ v ∈ B, x v = x1 := fun v hv => by
    have h1 : v ∉ A := Finset.disjoint_right.mp hAB hv
    simp [x, hv, h1]
  have hxR1 : ∀ v ∈ R1, x v = x2 := fun v hv => by
    have h1 : v ∉ A := Finset.disjoint_right.mp hAR1 hv
    have h2 : v ∉ B := Finset.disjoint_right.mp hBR1 hv
    simp [x, hv, h1, h2]
  have hxR2 : ∀ v ∈ R2, x v = x3 := fun v hv => by
    have h1 : v ∉ A := Finset.disjoint_right.mp hAR2 hv
    have h2 : v ∉ B := Finset.disjoint_right.mp hBR2 hv
    have h3 : v ∉ R1 := Finset.disjoint_right.mp hR1R2 hv
    simp [x, hv, h1, h2, h3]
  have hxOut : ∀ v, v ∉ U → x v = 0 := by
    intro v hv
    simp only [U, Finset.mem_union, not_or] at hv
    simp [x, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
  have hsum : (Fintype.card V : ℚ) / 2 ≤ ∑ v : V, x v := by
    have h1 : ∑ v : V, x v = ∑ v ∈ U, x v :=
      (Finset.sum_subset (Finset.subset_univ U) (fun v _ hv => hxOut v hv)).symm
    rw [h1]
    dsimp only [U]
    rw [Finset.sum_union hdisj_ABR, Finset.sum_union hdisj_BR, Finset.sum_union hR1R2]
    rw [Finset.sum_congr rfl hxA, Finset.sum_congr rfl hxB,
        Finset.sum_congr rfl hxR1, Finset.sum_congr rfl hxR2]
    simp only [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hedge_gt : (Fintype.card V : ℚ) ^ 2 <
      25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) := by
    by_contra hle
    push Not at hle
    obtain ⟨V', hV'1, hV'2⟩ := fractional_sparse_half_half G x hbox hsum hle
    exact absurd hV'2 (not_le.mpr (hH V' hV'1))
  have hblock : ∀ (P Q : Finset V) (cP cQ : ℚ),
      (∀ u ∈ P, x u = cP) → (∀ v ∈ Q, x v = cQ) →
      (∑ u ∈ P, ∑ v ∈ Q, if G.Adj u v then x u * x v else 0) =
        cP * cQ * (crossEdges G P Q : ℚ) := by
    intro P Q cP cQ hP hQ
    rw [crossEdges_eq_sum_ite]; push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [hP u hu, hQ v hv]
    split_ifs <;> ring
  have houter : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
      ∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then x u * x v else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ U)]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_subset (Finset.subset_univ U)]
      intro v _ hv; simp [hxOut v hv]
    · intro u _ hu
      refine Finset.sum_eq_zero fun v _ => ?_
      simp [hxOut u hu]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
      2 * (x0 * x1 * (crossEdges G A B : ℚ) +
           x0 * x2 * (crossEdges G A R1 : ℚ) +
           x0 * x3 * (crossEdges G A R2 : ℚ) +
           x1 * x2 * (crossEdges G B R1 : ℚ) +
           x1 * x3 * (crossEdges G B R2 : ℚ) +
           x2 * x3 * (crossEdges G R1 R2 : ℚ)) := by
    rw [houter]
    dsimp only [U]
    simp only [Finset.sum_union hdisj_ABR, Finset.sum_union hdisj_BR, Finset.sum_union hR1R2,
      Finset.sum_add_distrib]
    rw [hblock A A x0 x0 hxA hxA, hblock A B x0 x1 hxA hxB,
        hblock A R1 x0 x2 hxA hxR1, hblock A R2 x0 x3 hxA hxR2,
        hblock B A x1 x0 hxB hxA, hblock B B x1 x1 hxB hxB,
        hblock B R1 x1 x2 hxB hxR1, hblock B R2 x1 x3 hxB hxR2,
        hblock R1 A x2 x0 hxR1 hxA, hblock R1 B x2 x1 hxR1 hxB,
        hblock R1 R1 x2 x2 hxR1 hxR1, hblock R1 R2 x2 x3 hxR1 hxR2,
        hblock R2 A x3 x0 hxR2 hxA, hblock R2 B x3 x1 hxR2 hxB,
        hblock R2 R1 x3 x2 hxR2 hxR1, hblock R2 R2 x3 x3 hxR2 hxR2]
    rw [crossEdges_indep_self G hA, crossEdges_indep_self G hB,
        crossEdges_indep_self G hR1, crossEdges_indep_self G hR2,
        crossEdges_comm G B A, crossEdges_comm G R1 A, crossEdges_comm G R2 A,
        crossEdges_comm G R1 B, crossEdges_comm G R2 B, crossEdges_comm G R2 R1]
    push_cast; ring
  rw [hquad] at hedge_gt
  linarith

/-- Independent-set density coupling: `2 * n * (n - |I|)^2 < 25 * (n - 2*|I|) * e`. -/
private lemma indep_density_coupling {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hcomp_lb : ∀ U : Set V, 2 * U.ncard ≤ Fintype.card V →
      2 * (Fintype.card V - U.ncard) ^ 2 < 25 * (G.induce (Set.univ \ U)).edgeSet.ncard)
    (I : Set V) (hI : G.IsIndepSet I) :
    2 * Fintype.card V * (Fintype.card V - I.ncard) ^ 2 <
      25 * (Fintype.card V - 2 * I.ncard) * G.edgeSet.ncard := by
  classical
  set n := Fintype.card V
  let If : Finset V := I.toFinset
  let Wf : Finset V := Finset.univ \ If
  have hIf_eq : I = (If : Set V) := by ext v; simp [If]
  have hWf_eq : Set.univ \ I = (Wf : Set V) := by ext v; simp [Wf, If]
  have hi : I.ncard = #If := by rw [hIf_eq, Set.ncard_coe_finset]
  have hw : #Wf = n - #If := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ If)
    rw [Finset.card_univ] at h
    change #Wf + #If = n at h
    omega
  have h5i : 5 * #If < 2 * n := by rw [← hi]; exact hα I hI
  have hw_pos : 0 < #Wf := by omega
  have hIf_indep : ∀ u ∈ If, ∀ v ∈ If, ¬ G.Adj u v := by
    intro u hu v hv huv
    exact hI (Set.mem_toFinset.mp hu) (Set.mem_toFinset.mp hv) (G.ne_of_adj huv) huv
  have he_part : 2 * G.edgeSet.ncard = 2 * crossEdges G If Wf + crossEdges G Wf Wf := by
    have hdisj : Disjoint If Wf := Finset.disjoint_sdiff
    have hunion : If ∪ Wf = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ If)
    have h1 := crossEdges_univ_eq_two_mul G
    rw [← hunion, crossEdges_union_left G hdisj, crossEdges_union_right G hdisj,
      crossEdges_union_right G hdisj, crossEdges_indep_self G hIf_indep,
      crossEdges_comm G Wf If] at h1
    omega
  have hcomp := hcomp_lb I (by omega)
  rw [hi, hWf_eq] at hcomp
  have hcomp2 : 4 * #Wf ^ 2 < 25 * crossEdges G Wf Wf := by
    rw [hw, crossEdges_self_eq_two_mul_induce G Wf]; omega
  have hcut := fcut_10R_ineq G hH If Wf Finset.disjoint_sdiff hIf_indep (by omega) (by omega)
  have hI_q : (#If : ℚ) + (#Wf : ℚ) = (n : ℚ) := by exact_mod_cast (show #If + #Wf = n by omega)
  have hWf_q : (#Wf : ℚ) = (n : ℚ) - (#If : ℚ) := by linarith
  have hcut_q : 8 * (#Wf : ℚ) ^ 2 * (n : ℚ) ^ 2 ≤
      200 * (crossEdges G If Wf : ℚ) * (#Wf : ℚ) * ((n : ℚ) - 2 * (#If : ℚ)) +
      50 * (crossEdges G Wf Wf : ℚ) * ((n : ℚ) - 2 * (#If : ℚ)) ^ 2 := by exact_mod_cast hcut
  have he_q : (crossEdges G If Wf : ℚ) =
      (G.edgeSet.ncard : ℚ) - (crossEdges G Wf Wf : ℚ) / 2 := by
    have hq : 2 * (G.edgeSet.ncard : ℚ) =
        2 * (crossEdges G If Wf : ℚ) + (crossEdges G Wf Wf : ℚ) := by exact_mod_cast he_part
    linarith
  have hcomp_q : 4 * (#Wf : ℚ) ^ 2 < 25 * (crossEdges G Wf Wf : ℚ) := by exact_mod_cast hcomp2
  have h2i_q : 0 < (n : ℚ) - 2 * (#If : ℚ) := by
    have hq : 2 * (#If : ℚ) < (n : ℚ) := by exact_mod_cast (show 2 * #If < n by omega)
    linarith
  have hwq_pos : (0 : ℚ) < (#Wf : ℚ) := by exact_mod_cast hw_pos
  have hnq_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have halg : 8 * (#Wf : ℚ) ^ 2 * (n : ℚ) ^ 2 ≤
      200 * (G.edgeSet.ncard : ℚ) * (#Wf : ℚ) * ((n : ℚ) - 2 * (#If : ℚ)) -
      50 * (crossEdges G Wf Wf : ℚ) * ((n : ℚ) - 2 * (#If : ℚ)) * (n : ℚ) := by
    have hid : 200 * (crossEdges G If Wf : ℚ) * (#Wf : ℚ) * ((n : ℚ) - 2 * (#If : ℚ)) +
        50 * (crossEdges G Wf Wf : ℚ) * ((n : ℚ) - 2 * (#If : ℚ)) ^ 2 =
        200 * (G.edgeSet.ncard : ℚ) * (#Wf : ℚ) * ((n : ℚ) - 2 * (#If : ℚ)) -
        50 * (crossEdges G Wf Wf : ℚ) * ((n : ℚ) - 2 * (#If : ℚ)) * (n : ℚ) := by
      rw [he_q, hWf_q]; ring
    linarith
  have h25 : 8 * (#Wf : ℚ) ^ 2 * ((n : ℚ) - 2 * (#If : ℚ)) * (n : ℚ) <
      50 * (crossEdges G Wf Wf : ℚ) * ((n : ℚ) - 2 * (#If : ℚ)) * (n : ℚ) := by
    have hmul := mul_lt_mul_of_pos_right hcomp_q (show (0 : ℚ) < 2 * ((n : ℚ) - 2 * (#If : ℚ)) * (n : ℚ) by positivity)
    linarith
  have hfin_q : 8 * (#Wf : ℚ) * (2 * (n : ℚ) * (#Wf : ℚ) ^ 2) <
      8 * (#Wf : ℚ) * (25 * ((n : ℚ) - 2 * (#If : ℚ)) * (G.edgeSet.ncard : ℚ)) := by
    have hid : 8 * (#Wf : ℚ) * (2 * (n : ℚ) * (#Wf : ℚ) ^ 2) =
        8 * (#Wf : ℚ) ^ 2 * (n : ℚ) ^ 2 +
        8 * (#Wf : ℚ) ^ 2 * ((n : ℚ) - 2 * (#If : ℚ)) * (n : ℚ) := by
      rw [hWf_q]; ring
    linarith
  have hfin2 : 2 * (n : ℚ) * (#Wf : ℚ) ^ 2 <
      25 * ((n : ℚ) - 2 * (#If : ℚ)) * (G.edgeSet.ncard : ℚ) :=
    lt_of_mul_lt_mul_left hfin_q (mul_nonneg (by norm_num) (le_of_lt hwq_pos))
  have hcast : ((2 * n * (n - I.ncard) ^ 2 : ℕ) : ℚ) <
      ((25 * (n - 2 * I.ncard) * G.edgeSet.ncard : ℕ) : ℚ) := by
    rw [hi]
    have h1 : ((n - #If : ℕ) : ℚ) = (#Wf : ℚ) := by exact_mod_cast hw.symm
    have h2 : ((n - 2 * #If : ℕ) : ℚ) = (n : ℚ) - 2 * (#If : ℚ) := by
      rw [Nat.cast_sub (show 2 * #If ≤ n by omega)]
      simp only [Nat.cast_mul, Nat.cast_ofNat]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h1, h2]
    exact hfin2
  exact_mod_cast hcast

/-- From `250 * e < 29 * n^2` and `indep_density_coupling`, every independent set satisfies `1000 * |I| < 358 * n`. -/
private lemma alpha_lt_358_1000 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hcomp_lb : ∀ U : Set V, 2 * U.ncard ≤ Fintype.card V →
      2 * (Fintype.card V - U.ncard) ^ 2 < 25 * (G.induce (Set.univ \ U)).edgeSet.ncard)
    (he29 : 250 * G.edgeSet.ncard < 29 * Fintype.card V ^ 2)
    (I : Set V) (hI : G.IsIndepSet I) :
    1000 * I.ncard < 358 * Fintype.card V := by
  set n := Fintype.card V
  have h5i : 5 * I.ncard < 2 * n := hα I hI
  have hc := indep_density_coupling G hn hH hα hcomp_lb I hI
  have h1 : 20 * (n - I.ncard) ^ 2 < 29 * n * (n - 2 * I.ncard) := by
    have hmul : 20 * n * (n - I.ncard) ^ 2 < 29 * n ^ 2 * (n - 2 * I.ncard) := by
      have hpos : 0 < n - 2 * I.ncard := by omega
      nlinarith
    nlinarith
  by_contra hge
  push Not at hge
  have h1z : 20 * ((n : ℤ) - (I.ncard : ℤ)) ^ 2 < 29 * (n : ℤ) * ((n : ℤ) - 2 * (I.ncard : ℤ)) := by
    have hcast : ((20 * (n - I.ncard) ^ 2 : ℕ) : ℤ) < ((29 * n * (n - 2 * I.ncard) : ℕ) : ℤ) := by
      exact_mod_cast h1
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (show I.ncard ≤ n by omega),
        Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 2 * I.ncard ≤ n by omega),
        Nat.cast_mul] at hcast
    push_cast at hcast
    linarith
  have hgez : 358 * (n : ℤ) ≤ 1000 * (I.ncard : ℤ) := by exact_mod_cast hge
  have hnz : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  nlinarith [sq_nonneg (1000 * (I.ncard : ℤ) - 358 * (n : ℤ))]

/-- Pick an edge `(u, v)` maximizing `d(u) + d(v)` over all edges of `G`. -/
private lemma exists_max_heavy_edge {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hheavy : ∃ u v : V, G.Adj u v ∧
      Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard)) :
    ∃ u v : V, G.Adj u v ∧
      Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) ∧
      ∀ x y : V, G.Adj x y →
        (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
          (G.neighborSet u).ncard + (G.neighborSet v).ncard := by
  let E : Finset (V × V) := Finset.univ.filter (fun p => G.Adj p.1 p.2)
  obtain ⟨u0, v0, huv0, hcov0⟩ := hheavy
  have hEne : E.Nonempty := ⟨(u0, v0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv0⟩⟩
  obtain ⟨⟨u, v⟩, huvE, hmax⟩ := Finset.exists_max_image E
    (fun p => (G.neighborSet p.1).ncard + (G.neighborSet p.2).ncard) hEne
  have huv : G.Adj u v := (Finset.mem_filter.mp huvE).2
  have hge0 := hmax (u0, v0) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv0⟩)
  dsimp only at hge0
  refine ⟨u, v, huv, by omega, ?_⟩
  intro x y hxy
  exact hmax (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)

/-- A heavy edge with `500 * (d(u) + d(v)) < 261 * n` forces `23 ≤ n` and a 4-cycle `C_4`. -/
private lemma exists_C4_of_heavy_edge {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (hab_ub : 500 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) < 261 * Fintype.card V)
    (hcut_uv : Fintype.card V ^ 2 * (G.neighborSet v).ncard <
      25 * (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard *
        (Fintype.card V - 2 * (G.neighborSet u).ncard))
    (hcut_vu : Fintype.card V ^ 2 * (G.neighborSet u).ncard <
      25 * (G.induce (G.neighborSet v ∪ G.neighborSet u)).edgeSet.ncard *
        (Fintype.card V - 2 * (G.neighborSet v).ncard)) :
    23 ≤ Fintype.card V ∧
      ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := by
  set n := Fintype.card V
  set du := (G.neighborSet u).ncard
  set dv := (G.neighborSet v).ncard
  set s := du + dv
  have hn23 : 23 ≤ n := by omega
  refine ⟨hn23, ?_⟩
  by_contra hnoC4
  push Not at hnoC4
  let Nu : Finset V := Finset.univ.filter (G.Adj u)
  let Nv : Finset V := Finset.univ.filter (G.Adj v)
  have hNu : du = #Nu := ncard_neighborSet_eq_card_filter G u
  have hNv : dv = #Nv := ncard_neighborSet_eq_card_filter G v
  have hdisj : Disjoint Nu Nv := by
    rw [Finset.disjoint_left]
    intro x hxu hxv
    exact not_adj_of_common_nbr hTF (Finset.mem_filter.mp hxu).2.symm (Finset.mem_filter.mp hxv).2.symm huv
  have hNu_ind : ∀ x ∈ Nu, ∀ y ∈ Nu, ¬ G.Adj x y := fun x hx y hy =>
    not_adj_of_common_nbr hTF (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hNv_ind : ∀ x ∈ Nv, ∀ y ∈ Nv, ¬ G.Adj x y := fun x hx y hy =>
    not_adj_of_common_nbr hTF (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hunion_set : ((Nu ∪ Nv : Finset V) : Set V) = G.neighborSet u ∪ G.neighborSet v := by
    ext x; simp [Nu, Nv, SimpleGraph.mem_neighborSet]
  have he_eq : (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard = crossEdges G Nu Nv := by
    rw [← hunion_set, crossEdges_bipartite_eq_induce G hdisj hNu_ind hNv_ind]
  have he_sym : (G.induce (G.neighborSet v ∪ G.neighborSet u)).edgeSet.ncard = crossEdges G Nu Nv := by
    rw [Set.union_comm, he_eq]
  have hcross_le : crossEdges G Nu Nv + 1 ≤ #Nu + #Nv := by
    have hv_in : v ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
    have hsplit : crossEdges G Nu Nv =
        #(Nv.filter (G.Adj v)) + ∑ x ∈ Nu.erase v, #(Nv.filter (G.Adj x)) := by
      dsimp only [crossEdges]
      rw [← Finset.add_sum_erase Nu _ hv_in]
    have h1 : #(Nv.filter (G.Adj v)) ≤ #Nv := Finset.card_filter_le _ _
    have h2 : ∑ x ∈ Nu.erase v, #(Nv.filter (G.Adj x)) ≤ #(Nu.erase v) := by
      calc ∑ x ∈ Nu.erase v, #(Nv.filter (G.Adj x))
          ≤ ∑ _x ∈ Nu.erase v, 1 := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
            have hux : G.Adj u x := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
            have hsub : Nv.filter (G.Adj x) ⊆ {u} := by
              intro y hy
              rw [Finset.mem_singleton]
              by_contra hyu
              have hvy : G.Adj v y := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
              have hxy : G.Adj x y := (Finset.mem_filter.mp hy).2
              exact hnoC4 u x y v (Ne.symm hyu) hxv hux hxy hvy.symm huv.symm
            exact (Finset.card_le_card hsub).trans (by simp)
        _ = #(Nu.erase v) := by simp
    have herase : #(Nu.erase v) + 1 = #Nu := Finset.card_erase_add_one hv_in
    omega
  rw [he_eq] at hcut_uv
  rw [he_sym] at hcut_vu
  have hsum_cut : n ^ 2 * s < 25 * crossEdges G Nu Nv * (2 * n - 2 * s) := by
    have hdu_lt : 2 * du ≤ n := by
      by_contra h; push Not at h
      have h0 : n - 2 * du = 0 := by omega
      rw [h0, mul_zero] at hcut_uv; omega
    have hdv_lt : 2 * dv ≤ n := by
      by_contra h; push Not at h
      have h0 : n - 2 * dv = 0 := by omega
      rw [h0, mul_zero] at hcut_vu; omega
    have hadd : (n - 2 * du) + (n - 2 * dv) = 2 * n - 2 * s := by omega
    have htot : n ^ 2 * du + n ^ 2 * dv <
        25 * crossEdges G Nu Nv * (n - 2 * du) + 25 * crossEdges G Nu Nv * (n - 2 * dv) := by omega
    have hlhs : n ^ 2 * du + n ^ 2 * dv = n ^ 2 * s := by ring
    have hrhs : 25 * crossEdges G Nu Nv * (n - 2 * du) + 25 * crossEdges G Nu Nv * (n - 2 * dv) =
        25 * crossEdges G Nu Nv * (2 * n - 2 * s) := by rw [← mul_add, hadd]
    omega
  have hc_le_s : crossEdges G Nu Nv + 1 ≤ s := by omega
  have h2ns : 2 * n - 2 * s ≤ n - 1 := by omega
  by_cases hn24 : 24 ≤ n
  · have h1 : 25 * crossEdges G Nu Nv * (2 * n - 2 * s) ≤ 25 * s * (n - 1) := by
      calc 25 * crossEdges G Nu Nv * (2 * n - 2 * s)
          ≤ 25 * s * (2 * n - 2 * s) := by gcongr; omega
        _ ≤ 25 * s * (n - 1) := by gcongr
    have h2 : 25 * (n - 1) ≤ n ^ 2 := by
      have hsub : (n - 1) + 1 = n := Nat.sub_add_cancel (by omega)
      nlinarith
    have h3 : 25 * s * (n - 1) ≤ n ^ 2 * s := by nlinarith
    omega
  · have hn_eq : n = 23 := by omega
    have hs_eq : s = 12 := by omega
    have hc_le : crossEdges G Nu Nv ≤ 11 := by omega
    rw [hn_eq, hs_eq] at hsum_cut
    omega


/- ## Section 2: Non-bipartiteness of `G[R]` via 6-cut fractional duality -/

private lemma case1_disc_pos (a s : ℚ)
    (ha0 : 1/4 ≤ a) (ha1 : a ≤ 9/25) (hs0 : 1/2 ≤ s) (hs1 : s ≤ 261/500) :
    let b := s - a
    let q := a * (1 - 2 * a)
    let K : ℚ := 288 / 25
    let C := K * (1 - s) - 24 / 25 + (9 / 2) * s - 7075 / 1000
    let A2 := 2 * K * q
    let A1 := b * (2 - 4 * b) - q * (2 * C + K)
    let A0 := q * (1 + C) + b * (2 * s - 1)
    0 < 4 * A2 * A0 - A1 ^ 2 := by
  dsimp only
  set u : ℚ := (100 * a - 25) / 11
  set u2 : ℚ := (36 - 100 * a) / 11
  set v : ℚ := (500 * s - 250) / 11
  set v2 : ℚ := (261 - 500 * s) / 11
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hu2 : 0 ≤ u2 := by dsimp [u2]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hv2 : 0 ≤ v2 := by dsimp [v2]; linarith
  have hsum_nn : 0 ≤ u2 ^ 4 * ((1719 / 640000 : ℚ) * v2 ^ 4 + (259173 / 40000000 : ℚ) * v * v2 ^ 3 + (83994979 / 10000000000 : ℚ) * v ^ 2 * v2 ^ 2 + (103178359 / 12500000000 : ℚ) * v ^ 3 * v2 + (227775639 / 62500000000 : ℚ) * v ^ 4) + u * u2 ^ 3 * ((1719 / 160000 : ℚ) * v2 ^ 4 + (159953 / 10000000 : ℚ) * v * v2 ^ 3 + (5842531 / 2500000000 : ℚ) * v ^ 2 * v2 ^ 2 + (210049 / 625000000 : ℚ) * v ^ 3 * v2 + (50556619 / 15625000000 : ℚ) * v ^ 4) + u ^ 2 * u2 ^ 2 * ((1505627 / 100000000 : ℚ) * v2 ^ 4 + (194104421 / 6250000000 : ℚ) * v * v2 ^ 3 + (43345800283 / 1562500000000 : ℚ) * v ^ 2 * v2 ^ 2 + (11538336311 / 488281250000 : ℚ) * v ^ 3 * v2 + (23178026109 / 1953125000000 : ℚ) * v ^ 4) + u ^ 3 * u2 * ((107813 / 12500000 : ℚ) * v2 ^ 4 + (16392857 / 390625000 : ℚ) * v * v2 ^ 3 + (8605635189 / 97656250000 : ℚ) * v ^ 2 * v2 ^ 2 + (83604901129 / 976562500000 : ℚ) * v ^ 3 * v2 + (15046580057 / 488281250000 : ℚ) * v ^ 4) + u ^ 4 * ((13508813 / 7812500000 : ℚ) * v2 ^ 4 + (1944060281 / 122070312500 : ℚ) * v * v2 ^ 3 + (1225251464413 / 30517578125000 : ℚ) * v ^ 2 * v2 ^ 2 + (604749813913 / 15258789062500 : ℚ) * v ^ 3 * v2 + (1669520200277 / 122070312500000 : ℚ) * v ^ 4) := by positivity
  have hid : 4 * (2 * (288 / 25 : ℚ) * (a * (1 - 2 * a))) *
      (a * (1 - 2 * a) * (1 + ((288 / 25) * (1 - s) - 24 / 25 + 9 / 2 * s - 7075 / 1000)) +
        (s - a) * (2 * s - 1)) -
      ((s - a) * (2 - 4 * (s - a)) - a * (1 - 2 * a) *
        (2 * ((288 / 25) * (1 - s) - 24 / 25 + 9 / 2 * s - 7075 / 1000) + 288 / 25)) ^ 2 -
      1 / 20000 =
      u2 ^ 4 * ((1719 / 640000 : ℚ) * v2 ^ 4 + (259173 / 40000000 : ℚ) * v * v2 ^ 3 + (83994979 / 10000000000 : ℚ) * v ^ 2 * v2 ^ 2 + (103178359 / 12500000000 : ℚ) * v ^ 3 * v2 + (227775639 / 62500000000 : ℚ) * v ^ 4) + u * u2 ^ 3 * ((1719 / 160000 : ℚ) * v2 ^ 4 + (159953 / 10000000 : ℚ) * v * v2 ^ 3 + (5842531 / 2500000000 : ℚ) * v ^ 2 * v2 ^ 2 + (210049 / 625000000 : ℚ) * v ^ 3 * v2 + (50556619 / 15625000000 : ℚ) * v ^ 4) + u ^ 2 * u2 ^ 2 * ((1505627 / 100000000 : ℚ) * v2 ^ 4 + (194104421 / 6250000000 : ℚ) * v * v2 ^ 3 + (43345800283 / 1562500000000 : ℚ) * v ^ 2 * v2 ^ 2 + (11538336311 / 488281250000 : ℚ) * v ^ 3 * v2 + (23178026109 / 1953125000000 : ℚ) * v ^ 4) + u ^ 3 * u2 * ((107813 / 12500000 : ℚ) * v2 ^ 4 + (16392857 / 390625000 : ℚ) * v * v2 ^ 3 + (8605635189 / 97656250000 : ℚ) * v ^ 2 * v2 ^ 2 + (83604901129 / 976562500000 : ℚ) * v ^ 3 * v2 + (15046580057 / 488281250000 : ℚ) * v ^ 4) + u ^ 4 * ((13508813 / 7812500000 : ℚ) * v2 ^ 4 + (1944060281 / 122070312500 : ℚ) * v * v2 ^ 3 + (1225251464413 / 30517578125000 : ℚ) * v ^ 2 * v2 ^ 2 + (604749813913 / 15258789062500 : ℚ) * v ^ 3 * v2 + (1669520200277 / 122070312500000 : ℚ) * v ^ 4) := by
    have ha : a = (25 + 11 * u) / 100 := by dsimp [u]; ring
    have hs : s = (250 + 11 * v) / 500 := by dsimp [v]; ring
    have hu2e : u2 = 1 - u := by dsimp [u, u2]; ring
    have hv2e : v2 = 1 - v := by dsimp [v, v2]; ring
    rw [ha, hs, hu2e, hv2e]; ring
  linarith

set_option maxHeartbeats 800000 in
private lemma four_part_algebra_case1 (a b r1 r2 eAB eAR1 eAR2 eBR1 eBR2 eR1R2 : ℚ)
    (hsum1 : a + b + r1 + r2 = 1)
    (ha_lo : 1 / 4 < a) (ha_ub : a < 9 / 25) (hr1_ub : r1 < 9 / 25)
    (hb_pos : 0 < b) (hr2_pos : 0 < r2)
    (hba_q : b ≤ a) (hr21_q : r2 ≤ r1)
    (hs_lo : 1 / 2 < a + b) (hs_hi : a + b < 261 / 500)
    (hcase : 1 / 2 ≤ b + r1)
    (hsep_q : 50 * (eAB + eAR1 + eAR2 + eBR1 + eBR2 + eR1R2) < 8075 / 1000 - (9 / 2) * (a + b))
    (hcut : ∀ (x0 x1 x2 x3 : ℚ),
      0 ≤ x0 → x0 ≤ 1 → 0 ≤ x1 → x1 ≤ 1 → 0 ≤ x2 → x2 ≤ 1 → 0 ≤ x3 → x3 ≤ 1 →
      1 / 2 ≤ a * x0 + b * x1 + r1 * x2 + r2 * x3 →
      1 < 50 * (x0 * x1 * eAB + x0 * x2 * eAR1 + x0 * x3 * eAR2 +
                x1 * x2 * eBR1 + x1 * x3 * eBR2 + x2 * x3 * eR1R2)) : False := by
  have h12a : 0 < 1 - 2 * a := by linarith
  have h12r1 : 0 < 1 - 2 * r1 := by linarith
  have h12r2 : 0 < 1 - 2 * r2 := by linarith
  have hnum_pos : 0 < 1 - 2 * r1 - 4 * b * r2 := by
    have hb_le : b ≤ 261 / 1000 := by linarith
    have hr2_le : r2 ≤ 1 / 4 := by linarith
    nlinarith
  have hc1 := hcut 1 ((1/2 - a) / b) 0 0 (by norm_num) (by norm_num)
    (div_nonneg (by linarith) (le_of_lt hb_pos)) ((div_le_one hb_pos).mpr (by linarith))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by field_simp [ne_of_gt hb_pos]; linarith)
  have hc2 := hcut ((1/2 - r1) / a) 0 1 0
    (div_nonneg (by linarith) (le_of_lt (by linarith : 0 < a)))
    ((div_le_one (by linarith : 0 < a)).mpr (by linarith))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by field_simp [ne_of_gt (by linarith : 0 < a)]; linarith)
  have hc3 := hcut 0 ((1/2 - r1) / b) 1 0 (by norm_num) (by norm_num)
    (div_nonneg (by linarith) (le_of_lt hb_pos)) ((div_le_one hb_pos).mpr (by linarith))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by field_simp [ne_of_gt hb_pos]; linarith)
  have hc4 := hcut 1 ((1/2 - a - r2) / b) 0 1 (by norm_num) (by norm_num)
    (div_nonneg (by linarith) (le_of_lt hb_pos)) ((div_le_one hb_pos).mpr (by linarith))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by field_simp [ne_of_gt hb_pos]; linarith)
  have hc5 := hcut ((1/2 - b - r2) / a) 1 0 1
    (div_nonneg (by linarith) (le_of_lt (by linarith : 0 < a)))
    ((div_le_one (by linarith : 0 < a)).mpr (by linarith))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by field_simp [ne_of_gt (by linarith : 0 < a)]; linarith)
  have hc6 := hcut ((a + b - 1/2) / a) 0 1 1
    (div_nonneg (by linarith) (le_of_lt (by linarith : 0 < a)))
    ((div_le_one (by linarith : 0 < a)).mpr (by linarith))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by field_simp [ne_of_gt (by linarith : 0 < a)]; linarith)
  let w1 : ℚ := b * (1 - 2 * r1 - 4 * b * r2) / (a * (1 - 2 * a) * (1 - 2 * r2))
  let w2 : ℚ := (1 - 2 * b) / (1 - 2 * r1)
  let w3 : ℚ := 2 * b / (1 - 2 * r1)
  let w4 : ℚ := 4 * b * r2 / ((1 - 2 * r2) * (1 - 2 * r1))
  let w5 : ℚ := (1 - 2 * r1 - 4 * b * r2) / ((1 - 2 * r2) * (1 - 2 * r1))
  have hw1 : 0 < w1 := div_pos (mul_pos hb_pos hnum_pos) (mul_pos (mul_pos (by linarith) h12a) h12r2)
  have hw2 : 0 < w2 := div_pos (by linarith) h12r1
  have hw3 : 0 < w3 := div_pos (by linarith) h12r1
  have hw4 : 0 < w4 := div_pos (mul_pos (mul_pos (by norm_num) hb_pos) hr2_pos) (mul_pos h12r2 h12r1)
  have hw5 : 0 < w5 := div_pos hnum_pos (mul_pos h12r2 h12r1)
  have hcomb : w1 + w2 + w3 + w4 + w5 + 1 < 50 * (eAB + eAR1 + eAR2 + eBR1 + eBR2 + eR1R2) := by
    have hm1 := mul_lt_mul_of_pos_left hc1 hw1
    have hm2 := mul_lt_mul_of_pos_left hc2 hw2
    have hm3 := mul_lt_mul_of_pos_left hc3 hw3
    have hm4 := mul_lt_mul_of_pos_left hc4 hw4
    have hm5 := mul_lt_mul_of_pos_left hc5 hw5
    have htot_id :
        w1 * (50 * (1 * ((1/2 - a) / b) * eAB + 1 * 0 * eAR1 + 1 * 0 * eAR2 +
                    ((1/2 - a) / b) * 0 * eBR1 + ((1/2 - a) / b) * 0 * eBR2 + 0 * 0 * eR1R2)) +
        w2 * (50 * (((1/2 - r1) / a) * 0 * eAB + ((1/2 - r1) / a) * 1 * eAR1 + ((1/2 - r1) / a) * 0 * eAR2 +
                    0 * 1 * eBR1 + 0 * 0 * eBR2 + 1 * 0 * eR1R2)) +
        w3 * (50 * (0 * ((1/2 - r1) / b) * eAB + 0 * 1 * eAR1 + 0 * 0 * eAR2 +
                    ((1/2 - r1) / b) * 1 * eBR1 + ((1/2 - r1) / b) * 0 * eBR2 + 1 * 0 * eR1R2)) +
        w4 * (50 * (1 * ((1/2 - a - r2) / b) * eAB + 1 * 0 * eAR1 + 1 * 1 * eAR2 +
                    ((1/2 - a - r2) / b) * 0 * eBR1 + ((1/2 - a - r2) / b) * 1 * eBR2 + 0 * 1 * eR1R2)) +
        w5 * (50 * (((1/2 - b - r2) / a) * 1 * eAB + ((1/2 - b - r2) / a) * 0 * eAR1 + ((1/2 - b - r2) / a) * 1 * eAR2 +
                    1 * 0 * eBR1 + 1 * 1 * eBR2 + 0 * 1 * eR1R2)) +
        50 * (((a + b - 1/2) / a) * 0 * eAB + ((a + b - 1/2) / a) * 1 * eAR1 + ((a + b - 1/2) / a) * 1 * eAR2 +
              0 * 1 * eBR1 + 0 * 1 * eBR2 + 1 * 1 * eR1R2) =
        50 * (eAB + eAR1 + eAR2 + eBR1 + eBR2 + eR1R2) := by
      dsimp only [w1, w2, w3, w4, w5]
      simp only [mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
      have ha_ne : a ≠ 0 := ne_of_gt (by linarith only [ha_lo])
      have hb_ne : b ≠ 0 := ne_of_gt hb_pos
      have h12a_ne : 1 - 2 * a ≠ 0 := ne_of_gt h12a
      have h12r1_ne : 1 - 2 * r1 ≠ 0 := ne_of_gt h12r1
      have h12r2_ne : 1 - 2 * r2 ≠ 0 := ne_of_gt h12r2
      have hr1_eq : r1 = 1 - a - b - r2 := by linarith only [hsum1]
      field_simp [ha_ne, hb_ne, h12a_ne, h12r1_ne, h12r2_ne]
      rw [hr1_eq]
      ring
    linarith only [hm1, hm2, hm3, hm4, hm5, hc6, htot_id]
  have hw_sum : w1 + w2 + w3 + w4 + w5 + 1 =
      w1 + 1 / (1 - 2 * r1) + 1 / (1 - 2 * r2) + 1 := by
    dsimp only [w2, w3, w4, w5]
    have h12r1_ne : 1 - 2 * r1 ≠ 0 := ne_of_gt h12r1
    have h12r2_ne : 1 - 2 * r2 ≠ 0 := ne_of_gt h12r2
    field_simp [h12r1_ne, h12r2_ne]; ring
  have htan : (288 / 25 : ℚ) * r1 - 24 / 25 ≤ 1 / (1 - 2 * r1) := by
    rw [le_div_iff₀ h12r1]
    have hid : 1 - ((288 / 25 : ℚ) * r1 - 24 / 25) * (1 - 2 * r1) = (24 * r1 - 7) ^ 2 / 25 := by ring
    have hsq : 0 ≤ (24 * r1 - 7) ^ 2 / 25 := div_nonneg (sq_nonneg _) (by norm_num)
    linarith only [hid, hsq]
  have hineq : w1 + ((288 / 25 : ℚ) * r1 - 24 / 25) + 1 / (1 - 2 * r2) + 1 <
      8075 / 1000 - (9 / 2) * (a + b) := by linarith only [hcomb, hw_sum, htan, hsep_q]
  have hq_pos : 0 < a * (1 - 2 * a) := mul_pos (by linarith only [ha_lo]) h12a
  have hden_pos : 0 < a * (1 - 2 * a) * (1 - 2 * r2) := mul_pos hq_pos h12r2
  have hmul := mul_lt_mul_of_pos_left hineq hden_pos
  have hdisc := case1_disc_pos a (a + b) (le_of_lt ha_lo) (le_of_lt ha_ub) (le_of_lt hs_lo) (le_of_lt hs_hi)
  dsimp only at hdisc
  let C : ℚ := (288 / 25) * (1 - (a + b)) - 24 / 25 + (9 / 2) * (a + b) - 7075 / 1000
  let A2 : ℚ := 2 * (288 / 25) * (a * (1 - 2 * a))
  let A1 : ℚ := b * (2 - 4 * b) - a * (1 - 2 * a) * (2 * C + 288 / 25)
  let A0 : ℚ := a * (1 - 2 * a) * (1 + C) + b * (2 * (a + b) - 1)
  have hquad_neg : A2 * r2 ^ 2 + A1 * r2 + A0 < 0 := by
    have hid : a * (1 - 2 * a) * (1 - 2 * r2) *
        (w1 + ((288 / 25 : ℚ) * r1 - 24 / 25) + 1 / (1 - 2 * r2) + 1 -
          (8075 / 1000 - (9 / 2) * (a + b))) = A2 * r2 ^ 2 + A1 * r2 + A0 := by
      dsimp only [w1, C, A2, A1, A0]
      have ha_ne : a ≠ 0 := ne_of_gt (by linarith only [ha_lo])
      have h12a_ne : 1 - 2 * a ≠ 0 := ne_of_gt h12a
      have h12a' : 1 - a * 2 ≠ 0 := by linarith only [ha_ub]
      have h12r2_ne : 1 - 2 * r2 ≠ 0 := ne_of_gt h12r2
      have h12r2' : 1 - r2 * 2 ≠ 0 := by linarith only [hr1_ub, hr21_q]
      have hr1_eq : r1 = 1 - a - b - r2 := by linarith only [hsum1]
      field_simp [ha_ne, h12a_ne, h12a', h12r2_ne, h12r2']
      rw [hr1_eq]; ring
    have hsub : a * (1 - 2 * a) * (1 - 2 * r2) *
        (w1 + ((288 / 25 : ℚ) * r1 - 24 / 25) + 1 / (1 - 2 * r2) + 1 -
          (8075 / 1000 - (9 / 2) * (a + b))) < 0 := by
      rw [mul_sub]; linarith only [hmul]
    linarith only [hid, hsub]
  have hdisc' : 0 < 4 * A2 * A0 - A1 ^ 2 := by
    dsimp only [A2, A1, A0, C]
    have hba_sub : a + b - a = b := by ring
    simpa only [hba_sub] using hdisc
  have h4neg : 4 * A2 * (A2 * r2 ^ 2 + A1 * r2 + A0) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (by norm_num) (mul_pos (by norm_num) hq_pos)) hquad_neg
  have h4id : 4 * A2 * (A2 * r2 ^ 2 + A1 * r2 + A0) =
      (2 * A2 * r2 + A1) ^ 2 + (4 * A2 * A0 - A1 ^ 2) := by ring
  have hsq : 0 ≤ (2 * A2 * r2 + A1) ^ 2 := sq_nonneg _
  linarith only [h4neg, h4id, hsq, hdisc']

set_option maxHeartbeats 800000 in
private lemma four_part_algebra_case2 (a b r1 r2 eAB eAR1 eAR2 eBR1 eBR2 eR1R2 : ℚ)
    (hsum1 : a + b + r1 + r2 = 1)
    (ha_lo : 1 / 4 < a) (ha_ub : a < 9 / 25)
    (hb_pos : 0 < b) (hr1_pos : 0 < r1) (hr2_pos : 0 < r2)
    (hr21_q : r2 ≤ r1)
    (hs_lo : 1 / 2 < a + b)
    (hcase : b + r1 < 1 / 2)
    (he29_q : 250 * (eAB + eAR1 + eAR2 + eBR1 + eBR2 + eR1R2) < 29)
    (hcut : ∀ (x0 x1 x2 x3 : ℚ),
      0 ≤ x0 → x0 ≤ 1 → 0 ≤ x1 → x1 ≤ 1 → 0 ≤ x2 → x2 ≤ 1 → 0 ≤ x3 → x3 ≤ 1 →
      1 / 2 ≤ a * x0 + b * x1 + r1 * x2 + r2 * x3 →
      1 < 50 * (x0 * x1 * eAB + x0 * x2 * eAR1 + x0 * x3 * eAR2 +
                x1 * x2 * eBR1 + x1 * x3 * eBR2 + x2 * x3 * eR1R2)) : False := by
  have h12a : 0 < 1 - 2 * a := by linarith only [ha_ub]
  have ha_pos : 0 < a := by linarith only [ha_lo]
  have hc1 := hcut 1 ((1 - 2 * a) / (2 * b)) 0 0 (by norm_num) (by norm_num)
    (div_nonneg (le_of_lt h12a) (by linarith only [hb_pos])) ((div_le_one (by linarith only [hb_pos])).mpr (by linarith only [hs_lo]))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by field_simp [ne_of_gt hb_pos]; linarith)
  have hc2 := hcut 1 0 ((1 - 2 * a) / (2 * r1)) 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (div_nonneg (le_of_lt h12a) (by linarith only [hr1_pos])) ((div_le_one (by linarith only [hr1_pos])).mpr (by linarith only [hsum1, hr21_q, hcase]))
    (by norm_num) (by norm_num)
    (by field_simp [ne_of_gt hr1_pos]; linarith)
  have hc3 := hcut 1 0 0 ((1 - 2 * a) / (2 * r2)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (div_nonneg (le_of_lt h12a) (by linarith only [hr2_pos])) ((div_le_one (by linarith only [hr2_pos])).mpr (by linarith only [hsum1, hcase]))
    (by field_simp [ne_of_gt hr2_pos]; linarith)
  have hc4 := hcut 0 1 1 ((1 - 2 * b - 2 * r1) / (2 * r2)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (div_nonneg (by linarith only [hcase]) (by linarith only [hr2_pos])) ((div_le_one (by linarith only [hr2_pos])).mpr (by linarith only [hsum1, ha_ub]))
    (by field_simp [ne_of_gt hr2_pos]; linarith)
  have hc5 := hcut 0 1 ((1 - 2 * b - 2 * r2) / (2 * r1)) 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (div_nonneg (by linarith only [hcase, hr21_q]) (by linarith only [hr1_pos])) ((div_le_one (by linarith only [hr1_pos])).mpr (by linarith only [hsum1, ha_ub]))
    (by norm_num) (by norm_num)
    (by field_simp [ne_of_gt hr1_pos]; linarith)
  have hc6 := hcut 0 ((1 - 2 * r1 - 2 * r2) / (2 * b)) 1 1 (by norm_num) (by norm_num)
    (div_nonneg (by linarith only [hsum1, hs_lo]) (by linarith only [hb_pos])) ((div_le_one (by linarith only [hb_pos])).mpr (by linarith only [hsum1, ha_ub]))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by field_simp [ne_of_gt hb_pos]; linarith)
  let w1 : ℚ := 2 * b / (1 - 2 * a)
  let w2 : ℚ := 2 * r1 / (1 - 2 * a)
  let w3 : ℚ := 2 * r2 / (1 - 2 * a)
  let w4 : ℚ := r2 / a
  let w5 : ℚ := r1 / a
  let w6 : ℚ := b / a
  have hw1 : 0 < w1 := div_pos (by linarith only [hb_pos]) h12a
  have hw2 : 0 < w2 := div_pos (by linarith only [hr1_pos]) h12a
  have hw3 : 0 < w3 := div_pos (by linarith only [hr2_pos]) h12a
  have hw4 : 0 < w4 := div_pos hr2_pos ha_pos
  have hw5 : 0 < w5 := div_pos hr1_pos ha_pos
  have hw6 : 0 < w6 := div_pos hb_pos ha_pos
  have hcomb : w1 + w2 + w3 + w4 + w5 + w6 < 50 * (eAB + eAR1 + eAR2 + eBR1 + eBR2 + eR1R2) := by
    have hm1 := mul_lt_mul_of_pos_left hc1 hw1
    have hm2 := mul_lt_mul_of_pos_left hc2 hw2
    have hm3 := mul_lt_mul_of_pos_left hc3 hw3
    have hm4 := mul_lt_mul_of_pos_left hc4 hw4
    have hm5 := mul_lt_mul_of_pos_left hc5 hw5
    have hm6 := mul_lt_mul_of_pos_left hc6 hw6
    have htot_id :
        w1 * (50 * (1 * ((1 - 2 * a) / (2 * b)) * eAB + 1 * 0 * eAR1 + 1 * 0 * eAR2 +
                    ((1 - 2 * a) / (2 * b)) * 0 * eBR1 + ((1 - 2 * a) / (2 * b)) * 0 * eBR2 + 0 * 0 * eR1R2)) +
        w2 * (50 * (1 * 0 * eAB + 1 * ((1 - 2 * a) / (2 * r1)) * eAR1 + 1 * 0 * eAR2 +
                    0 * ((1 - 2 * a) / (2 * r1)) * eBR1 + 0 * 0 * eBR2 + ((1 - 2 * a) / (2 * r1)) * 0 * eR1R2)) +
        w3 * (50 * (1 * 0 * eAB + 1 * 0 * eAR1 + 1 * ((1 - 2 * a) / (2 * r2)) * eAR2 +
                    0 * 0 * eBR1 + 0 * ((1 - 2 * a) / (2 * r2)) * eBR2 + 0 * ((1 - 2 * a) / (2 * r2)) * eR1R2)) +
        w4 * (50 * (0 * 1 * eAB + 0 * 1 * eAR1 + 0 * ((1 - 2 * b - 2 * r1) / (2 * r2)) * eAR2 +
                    1 * 1 * eBR1 + 1 * ((1 - 2 * b - 2 * r1) / (2 * r2)) * eBR2 + 1 * ((1 - 2 * b - 2 * r1) / (2 * r2)) * eR1R2)) +
        w5 * (50 * (0 * 1 * eAB + 0 * ((1 - 2 * b - 2 * r2) / (2 * r1)) * eAR1 + 0 * 1 * eAR2 +
                    1 * ((1 - 2 * b - 2 * r2) / (2 * r1)) * eBR1 + 1 * 1 * eBR2 + ((1 - 2 * b - 2 * r2) / (2 * r1)) * 1 * eR1R2)) +
        w6 * (50 * (0 * ((1 - 2 * r1 - 2 * r2) / (2 * b)) * eAB + 0 * 1 * eAR1 + 0 * 1 * eAR2 +
                    ((1 - 2 * r1 - 2 * r2) / (2 * b)) * 1 * eBR1 + ((1 - 2 * r1 - 2 * r2) / (2 * b)) * 1 * eBR2 + 1 * 1 * eR1R2)) =
        50 * (eAB + eAR1 + eAR2 + eBR1 + eBR2 + eR1R2) := by
      dsimp only [w1, w2, w3, w4, w5, w6]
      simp only [mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
      have ha_ne : a ≠ 0 := ne_of_gt ha_pos
      have hb_ne : b ≠ 0 := ne_of_gt hb_pos
      have hr1_ne : r1 ≠ 0 := ne_of_gt hr1_pos
      have hr2_ne : r2 ≠ 0 := ne_of_gt hr2_pos
      have h12a_ne : 1 - 2 * a ≠ 0 := ne_of_gt h12a
      have h12a' : 1 - a * 2 ≠ 0 := by linarith only [ha_ub]
      have hr2_eq : r2 = 1 - a - b - r1 := by linarith only [hsum1]
      field_simp [ha_ne, hb_ne, hr1_ne, hr2_ne, h12a_ne, h12a']
      rw [hr2_eq]; ring
    linarith only [hm1, hm2, hm3, hm4, hm5, hm6, htot_id]
  have hw_sum : w1 + w2 + w3 + w4 + w5 + w6 = (1 - a) / (a * (1 - 2 * a)) := by
    dsimp only [w1, w2, w3, w4, w5, w6]
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    have h12a_ne : 1 - 2 * a ≠ 0 := ne_of_gt h12a
    have h12a' : 1 - a * 2 ≠ 0 := by linarith only [ha_ub]
    have hr2_eq : r2 = 1 - a - b - r1 := by linarith only [hsum1]
    field_simp [ha_ne, h12a_ne, h12a']
    rw [hr2_eq]; ring
  rw [hw_sum] at hcomb
  have hlt : (1 - a) / (a * (1 - 2 * a)) < 29 / 5 := by linarith only [hcomb, he29_q]
  have hden : 0 < a * (1 - 2 * a) := mul_pos ha_pos h12a
  rw [div_lt_iff₀ hden] at hlt
  have hid : 5 * (1 - a) - 29 * (a * (1 - 2 * a)) = (58 * a - 17) ^ 2 / 58 + 1 / 58 := by ring
  have hsq : 0 ≤ (58 * a - 17) ^ 2 / 58 := div_nonneg (sq_nonneg _) (by norm_num)
  linarith only [hlt, hid, hsq]

private lemma four_part_algebra (a b r1 r2 eAB eAR1 eAR2 eBR1 eBR2 eR1R2 : ℚ)
    (hsum1 : a + b + r1 + r2 = 1)
    (ha_ub : a < 9 / 25) (hr1_ub : r1 < 9 / 25)
    (hba_q : b ≤ a) (hr21_q : r2 ≤ r1)
    (hs_lo : 1 / 2 < a + b) (hs_hi : a + b < 261 / 500)
    (hr2_pos : 0 < r2)
    (he29_q : 250 * (eAB + eAR1 + eAR2 + eBR1 + eBR2 + eR1R2) < 29)
    (hsep_q : 50 * (eAB + eAR1 + eAR2 + eBR1 + eBR2 + eR1R2) < 8075 / 1000 - (9 / 2) * (a + b))
    (hcut : ∀ (x0 x1 x2 x3 : ℚ),
      0 ≤ x0 → x0 ≤ 1 → 0 ≤ x1 → x1 ≤ 1 → 0 ≤ x2 → x2 ≤ 1 → 0 ≤ x3 → x3 ≤ 1 →
      1 / 2 ≤ a * x0 + b * x1 + r1 * x2 + r2 * x3 →
      1 < 50 * (x0 * x1 * eAB + x0 * x2 * eAR1 + x0 * x3 * eAR2 +
                x1 * x2 * eBR1 + x1 * x3 * eBR2 + x2 * x3 * eR1R2)) : False := by
  have ha_lo : 1 / 4 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hr1_pos : 0 < r1 := lt_of_lt_of_le hr2_pos hr21_q
  by_cases hcase : 1 / 2 ≤ b + r1
  · exact four_part_algebra_case1 a b r1 r2 eAB eAR1 eAR2 eBR1 eBR2 eR1R2
      hsum1 ha_lo ha_ub hr1_ub hb_pos hr2_pos hba_q hr21_q hs_lo hs_hi hcase hsep_q hcut
  · push Not at hcase
    exact four_part_algebra_case2 a b r1 r2 eAB eAR1 eAR2 eBR1 eBR2 eR1R2
      hsum1 ha_lo ha_ub hb_pos hr1_pos hr2_pos hr21_q hs_lo hcase he29_q hcut

private lemma R_not_bipartite_ordered {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα358 : ∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 358 * Fintype.card V)
    (he29 : 250 * G.edgeSet.ncard < 29 * Fintype.card V ^ 2)
    (A B R1 R2 : Finset V)
    (hAB : Disjoint A B) (hAR1 : Disjoint A R1) (hAR2 : Disjoint A R2)
    (hBR1 : Disjoint B R1) (hBR2 : Disjoint B R2) (hR1R2 : Disjoint R1 R2)
    (hpart : A ∪ (B ∪ (R1 ∪ R2)) = Finset.univ)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hR1 : ∀ x ∈ R1, ∀ y ∈ R1, ¬ G.Adj x y)
    (hR2 : ∀ x ∈ R2, ∀ y ∈ R2, ¬ G.Adj x y)
    (hba : #B ≤ #A) (hr21 : #R2 ≤ #R1)
    (hab_lo : Fintype.card V < 2 * (#A + #B))
    (hab_hi : 500 * (#A + #B) < 261 * Fintype.card V)
    (hsep : 10000 * G.edgeSet.ncard + 900 * Fintype.card V * (#A + #B) < 1615 * Fintype.card V ^ 2)
    (heR_pos : 0 < crossEdges G R1 R2) : False := by
  set n := Fintype.card V
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hnq2 : (0 : ℚ) < (n : ℚ) ^ 2 := by positivity
  set a : ℚ := (#A : ℚ) / (n : ℚ)
  set b : ℚ := (#B : ℚ) / (n : ℚ)
  set r1 : ℚ := (#R1 : ℚ) / (n : ℚ)
  set r2 : ℚ := (#R2 : ℚ) / (n : ℚ)
  set eAB : ℚ := (crossEdges G A B : ℚ) / (n : ℚ) ^ 2
  set eAR1 : ℚ := (crossEdges G A R1 : ℚ) / (n : ℚ) ^ 2
  set eAR2 : ℚ := (crossEdges G A R2 : ℚ) / (n : ℚ) ^ 2
  set eBR1 : ℚ := (crossEdges G B R1 : ℚ) / (n : ℚ) ^ 2
  set eBR2 : ℚ := (crossEdges G B R2 : ℚ) / (n : ℚ) ^ 2
  set eR1R2 : ℚ := (crossEdges G R1 R2 : ℚ) / (n : ℚ) ^ 2
  set eTot : ℚ := (G.edgeSet.ncard : ℚ) / (n : ℚ) ^ 2
  have hdisj_BR : Disjoint B (R1 ∪ R2) := Finset.disjoint_union_right.mpr ⟨hBR1, hBR2⟩
  have hdisj_ABR : Disjoint A (B ∪ (R1 ∪ R2)) :=
    Finset.disjoint_union_right.mpr ⟨hAB, Finset.disjoint_union_right.mpr ⟨hAR1, hAR2⟩⟩
  have hcard_sum : #A + #B + #R1 + #R2 = n := by
    have h1 := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj_ABR, Finset.card_union_of_disjoint hdisj_BR,
        Finset.card_union_of_disjoint hR1R2, Finset.card_univ] at h1
    omega
  have hsum1 : a + b + r1 + r2 = 1 := by
    dsimp only [a, b, r1, r2]
    have hq : (#A : ℚ) + (#B : ℚ) + (#R1 : ℚ) + (#R2 : ℚ) = (n : ℚ) := by exact_mod_cast hcard_sum
    field_simp [ne_of_gt hnq]; linarith
  have hedge_sum : G.edgeSet.ncard =
      crossEdges G A B + crossEdges G A R1 + crossEdges G A R2 +
      crossEdges G B R1 + crossEdges G B R2 + crossEdges G R1 R2 := by
    have h1 := crossEdges_univ_eq_two_mul G
    rw [← hpart] at h1
    simp only [crossEdges_union_left G hdisj_ABR, crossEdges_union_left G hdisj_BR,
      crossEdges_union_left G hR1R2, crossEdges_union_right G hdisj_ABR,
      crossEdges_union_right G hdisj_BR, crossEdges_union_right G hR1R2,
      crossEdges_indep_self G hA, crossEdges_indep_self G hB,
      crossEdges_indep_self G hR1, crossEdges_indep_self G hR2,
      crossEdges_comm G B A, crossEdges_comm G R1 A, crossEdges_comm G R2 A,
      crossEdges_comm G R1 B, crossEdges_comm G R2 B, crossEdges_comm G R2 R1] at h1
    omega
  have hetot_eq : eTot = eAB + eAR1 + eAR2 + eBR1 + eBR2 + eR1R2 := by
    dsimp only [eTot, eAB, eAR1, eAR2, eBR1, eBR2, eR1R2]
    have hq : (G.edgeSet.ncard : ℚ) =
        (crossEdges G A B : ℚ) + (crossEdges G A R1 : ℚ) + (crossEdges G A R2 : ℚ) +
        (crossEdges G B R1 : ℚ) + (crossEdges G B R2 : ℚ) + (crossEdges G R1 R2 : ℚ) := by
      exact_mod_cast hedge_sum
    field_simp [ne_of_gt hnq]; linarith
  have hind_ub : ∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) → (#S : ℚ) / (n : ℚ) < 9 / 25 := by
    intro S hS
    have hI : G.IsIndepSet (S : Set V) := fun x hx y hy _ => hS x hx y hy
    have hlt := hα358 (S : Set V) hI
    rw [Set.ncard_coe_finset] at hlt
    have hq : 1000 * (#S : ℚ) < 358 * (n : ℚ) := by exact_mod_cast hlt
    rw [div_lt_iff₀ hnq]; linarith
  have ha_ub : a < 9 / 25 := hind_ub A hA
  have hr1_ub : r1 < 9 / 25 := hind_ub R1 hR1
  have hba_q : b ≤ a := div_le_div_of_nonneg_right (by exact_mod_cast hba) (le_of_lt hnq)
  have hr21_q : r2 ≤ r1 := div_le_div_of_nonneg_right (by exact_mod_cast hr21) (le_of_lt hnq)
  have hs_lo : 1 / 2 < a + b := by
    dsimp only [a, b]
    have hq : (n : ℚ) < 2 * ((#A : ℚ) + (#B : ℚ)) := by exact_mod_cast hab_lo
    rw [← add_div, lt_div_iff₀ hnq]; linarith
  have hs_hi : a + b < 261 / 500 := by
    dsimp only [a, b]
    have hq : 500 * ((#A : ℚ) + (#B : ℚ)) < 261 * (n : ℚ) := by exact_mod_cast hab_hi
    rw [← add_div, div_lt_iff₀ hnq]; linarith
  have hr2_pos : 0 < r2 := by
    have hR2_ne : 0 < #R2 := by
      by_contra h0
      have hR2e : R2 = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hR2e] at heR_pos
      simp [crossEdges] at heR_pos
    exact div_pos (by exact_mod_cast hR2_ne) hnq
  have he29_q : 250 * (eAB + eAR1 + eAR2 + eBR1 + eBR2 + eR1R2) < 29 := by
    rw [← hetot_eq]; dsimp only [eTot]
    have hq : 250 * (G.edgeSet.ncard : ℚ) < 29 * (n : ℚ) ^ 2 := by exact_mod_cast he29
    rw [mul_div_assoc', div_lt_iff₀ hnq2]; linarith
  have hsep_q : 50 * (eAB + eAR1 + eAR2 + eBR1 + eBR2 + eR1R2) < 8075 / 1000 - (9 / 2) * (a + b) := by
    rw [← hetot_eq]; dsimp only [eTot, a, b]
    have hq : 10000 * (G.edgeSet.ncard : ℚ) + 900 * (n : ℚ) * ((#A : ℚ) + (#B : ℚ)) <
        1615 * (n : ℚ) ^ 2 := by exact_mod_cast hsep
    have h1 : 10000 * ((G.edgeSet.ncard : ℚ) / (n : ℚ) ^ 2) +
        900 * (((#A : ℚ) + (#B : ℚ)) / (n : ℚ)) < 1615 := by
      have hmul : (10000 * ((G.edgeSet.ncard : ℚ) / (n : ℚ) ^ 2) +
          900 * (((#A : ℚ) + (#B : ℚ)) / (n : ℚ))) * (n : ℚ) ^ 2 < 1615 * (n : ℚ) ^ 2 := by
        have hrew : (10000 * ((G.edgeSet.ncard : ℚ) / (n : ℚ) ^ 2) +
            900 * (((#A : ℚ) + (#B : ℚ)) / (n : ℚ))) * (n : ℚ) ^ 2 =
            10000 * (G.edgeSet.ncard : ℚ) + 900 * (n : ℚ) * ((#A : ℚ) + (#B : ℚ)) := by
          field_simp [ne_of_gt hnq]
        rw [hrew]; exact hq
      nlinarith
    have h2 : (#A : ℚ) / (n : ℚ) + (#B : ℚ) / (n : ℚ) = ((#A : ℚ) + (#B : ℚ)) / (n : ℚ) := by
      rw [add_div]
    linarith
  have hcut : ∀ (x0 x1 x2 x3 : ℚ),
      0 ≤ x0 → x0 ≤ 1 → 0 ≤ x1 → x1 ≤ 1 → 0 ≤ x2 → x2 ≤ 1 → 0 ≤ x3 → x3 ≤ 1 →
      1 / 2 ≤ a * x0 + b * x1 + r1 * x2 + r2 * x3 →
      1 < 50 * (x0 * x1 * eAB + x0 * x2 * eAR1 + x0 * x3 * eAR2 +
                x1 * x2 * eBR1 + x1 * x3 * eBR2 + x2 * x3 * eR1R2) := by
    intro x0 x1 x2 x3 hx00 hx01 hx10 hx11 hx20 hx21 hx30 hx31 hm
    have hm' : (n : ℚ) / 2 ≤ (#A : ℚ) * x0 + (#B : ℚ) * x1 + (#R1 : ℚ) * x2 + (#R2 : ℚ) * x3 := by
      have hmul : (1 / 2 : ℚ) * (n : ℚ) ≤ (a * x0 + b * x1 + r1 * x2 + r2 * x3) * (n : ℚ) :=
        mul_le_mul_of_nonneg_right hm (le_of_lt hnq)
      dsimp only [a, b, r1, r2] at hmul
      have hrew : ((#A : ℚ) / (n : ℚ) * x0 + (#B : ℚ) / (n : ℚ) * x1 +
          (#R1 : ℚ) / (n : ℚ) * x2 + (#R2 : ℚ) / (n : ℚ) * x3) * (n : ℚ) =
          (#A : ℚ) * x0 + (#B : ℚ) * x1 + (#R1 : ℚ) * x2 + (#R2 : ℚ) * x3 := by
        field_simp [ne_of_gt hnq]
      linarith
    have hc := four_indep_part_cut G hH A B R1 R2 hAB hAR1 hAR2 hBR1 hBR2 hR1R2
      hA hB hR1 hR2 x0 x1 x2 x3 ⟨hx00, hx01⟩ ⟨hx10, hx11⟩ ⟨hx20, hx21⟩ ⟨hx30, hx31⟩ hm'
    have hdiv : 1 < (50 * (x0 * x1 * (crossEdges G A B : ℚ) + x0 * x2 * (crossEdges G A R1 : ℚ) +
        x0 * x3 * (crossEdges G A R2 : ℚ) + x1 * x2 * (crossEdges G B R1 : ℚ) +
        x1 * x3 * (crossEdges G B R2 : ℚ) + x2 * x3 * (crossEdges G R1 R2 : ℚ))) / (n : ℚ) ^ 2 := by
      rw [lt_div_iff₀ hnq2]; linarith
    dsimp only [eAB, eAR1, eAR2, eBR1, eBR2, eR1R2]
    have hrew : (50 * (x0 * x1 * (crossEdges G A B : ℚ) + x0 * x2 * (crossEdges G A R1 : ℚ) +
        x0 * x3 * (crossEdges G A R2 : ℚ) + x1 * x2 * (crossEdges G B R1 : ℚ) +
        x1 * x3 * (crossEdges G B R2 : ℚ) + x2 * x3 * (crossEdges G R1 R2 : ℚ))) / (n : ℚ) ^ 2 =
        50 * (x0 * x1 * ((crossEdges G A B : ℚ) / (n : ℚ) ^ 2) +
              x0 * x2 * ((crossEdges G A R1 : ℚ) / (n : ℚ) ^ 2) +
              x0 * x3 * ((crossEdges G A R2 : ℚ) / (n : ℚ) ^ 2) +
              x1 * x2 * ((crossEdges G B R1 : ℚ) / (n : ℚ) ^ 2) +
              x1 * x3 * ((crossEdges G B R2 : ℚ) / (n : ℚ) ^ 2) +
              x2 * x3 * ((crossEdges G R1 R2 : ℚ) / (n : ℚ) ^ 2)) := by
      field_simp [ne_of_gt hnq]
    linarith
  exact four_part_algebra a b r1 r2 eAB eAR1 eAR2 eBR1 eBR2 eR1R2
    hsum1 ha_ub hr1_ub hba_q hr21_q hs_lo hs_hi hr2_pos he29_q hsep_q hcut

private lemma R_not_bipartite {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα358 : ∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 358 * Fintype.card V)
    (he29 : 250 * G.edgeSet.ncard < 29 * Fintype.card V ^ 2)
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (hab_ub : 500 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) < 261 * Fintype.card V)
    (hsep : 10000 * G.edgeSet.ncard + 900 * Fintype.card V *
      ((G.neighborSet u).ncard + (G.neighborSet v).ncard) < 1615 * Fintype.card V ^ 2)
    (heR_lo : 17 * Fintype.card V ^ 2 <
      1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard) :
    ¬ (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).Colorable 2 := by
  intro ⟨φ⟩
  let Nu : Finset V := Finset.univ.filter (G.Adj u)
  let Nv : Finset V := Finset.univ.filter (G.Adj v)
  let Rf : Finset V := Finset.univ \ (Nu ∪ Nv)
  have hNu : (G.neighborSet u).ncard = #Nu := ncard_neighborSet_eq_card_filter G u
  have hNv : (G.neighborSet v).ncard = #Nv := ncard_neighborSet_eq_card_filter G v
  have hdisj_uv : Disjoint Nu Nv := by
    rw [Finset.disjoint_left]
    intro x hxu hxv
    exact not_adj_of_common_nbr hTF (Finset.mem_filter.mp hxu).2.symm (Finset.mem_filter.mp hxv).2.symm huv
  have hNu_ind : ∀ x ∈ Nu, ∀ y ∈ Nu, ¬ G.Adj x y := fun x hx y hy =>
    not_adj_of_common_nbr hTF (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hNv_ind : ∀ x ∈ Nv, ∀ y ∈ Nv, ¬ G.Adj x y := fun x hx y hy =>
    not_adj_of_common_nbr hTF (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hRf_set : (Rf : Set V) = Set.univ \ (G.neighborSet u ∪ G.neighborSet v) := by
    ext x; simp [Rf, Nu, Nv, SimpleGraph.mem_neighborSet]
  let S0 : Finset V := Rf.filter (fun x => ∃ hx : x ∈ Set.univ \ (G.neighborSet u ∪ G.neighborSet v), φ ⟨x, hx⟩ = 0)
  let S1 : Finset V := Rf.filter (fun x => ∃ hx : x ∈ Set.univ \ (G.neighborSet u ∪ G.neighborSet v), φ ⟨x, hx⟩ = 1)
  have hS01_disj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro x h0 h1
    obtain ⟨_, hx0, hφ0⟩ := Finset.mem_filter.mp h0
    obtain ⟨_, hx1, hφ1⟩ := Finset.mem_filter.mp h1
    rw [hφ0] at hφ1
    exact absurd hφ1 (by decide)
  have hS01_union : S0 ∪ S1 = Rf := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, S0, S1]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      have hx' : x ∈ Set.univ \ (G.neighborSet u ∪ G.neighborSet v) := by
        rw [← hRf_set]; exact hx
      rcases Fin.exists_fin_two.mp ⟨φ ⟨x, hx'⟩, rfl⟩ with h0 | h1
      · left; exact ⟨hx, hx', h0⟩
      · right; exact ⟨hx, hx', h1⟩
  have hS0_ind : ∀ x ∈ S0, ∀ y ∈ S0, ¬ G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨_, hx', hφx⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, hy', hφy⟩ := Finset.mem_filter.mp hy
    exact φ.valid (show (G.induce _).Adj ⟨x, hx'⟩ ⟨y, hy'⟩ from hxy) (hφx.trans hφy.symm)
  have hS1_ind : ∀ x ∈ S1, ∀ y ∈ S1, ¬ G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨_, hx', hφx⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, hy', hφy⟩ := Finset.mem_filter.mp hy
    exact φ.valid (show (G.induce _).Adj ⟨x, hx'⟩ ⟨y, hy'⟩ from hxy) (hφx.trans hφy.symm)
  have hdisj_Nu_Rf : Disjoint Nu Rf := Finset.disjoint_of_subset_left Finset.subset_union_left Finset.disjoint_sdiff
  have hdisj_Nv_Rf : Disjoint Nv Rf := Finset.disjoint_of_subset_left Finset.subset_union_right Finset.disjoint_sdiff
  have hS0_sub : S0 ⊆ Rf := Finset.filter_subset _ _
  have hS1_sub : S1 ⊆ Rf := Finset.filter_subset _ _
  have heR_pos : 0 < crossEdges G S0 S1 := by
    have h1 := crossEdges_bipartite_eq_induce G hS01_disj hS0_ind hS1_ind
    rw [hS01_union, hRf_set] at h1
    omega
  have hpart_all : Nu ∪ (Nv ∪ (S0 ∪ S1)) = Finset.univ := by
    rw [hS01_union, ← Finset.union_assoc]
    exact Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hpart_swap_uv : Nv ∪ (Nu ∪ (S0 ∪ S1)) = Finset.univ := by
    rw [← Finset.union_assoc, Finset.union_comm Nv Nu, Finset.union_assoc]; exact hpart_all
  rw [hNu, hNv] at hcov hab_ub hsep
  by_cases huv_ord : #Nv ≤ #Nu <;> by_cases hr_ord : #S1 ≤ #S0
  · exact R_not_bipartite_ordered G hn hH hα358 he29 Nu Nv S0 S1
      hdisj_uv (Finset.disjoint_of_subset_right hS0_sub hdisj_Nu_Rf)
      (Finset.disjoint_of_subset_right hS1_sub hdisj_Nu_Rf)
      (Finset.disjoint_of_subset_right hS0_sub hdisj_Nv_Rf)
      (Finset.disjoint_of_subset_right hS1_sub hdisj_Nv_Rf) hS01_disj
      hpart_all hNu_ind hNv_ind hS0_ind hS1_ind huv_ord hr_ord hcov hab_ub hsep heR_pos
  · exact R_not_bipartite_ordered G hn hH hα358 he29 Nu Nv S1 S0
      hdisj_uv (Finset.disjoint_of_subset_right hS1_sub hdisj_Nu_Rf)
      (Finset.disjoint_of_subset_right hS0_sub hdisj_Nu_Rf)
      (Finset.disjoint_of_subset_right hS1_sub hdisj_Nv_Rf)
      (Finset.disjoint_of_subset_right hS0_sub hdisj_Nv_Rf) hS01_disj.symm
      (by rw [Finset.union_comm S1 S0]; exact hpart_all)
      hNu_ind hNv_ind hS1_ind hS0_ind huv_ord (by omega) hcov hab_ub hsep
      (by rw [crossEdges_comm]; exact heR_pos)
  · exact R_not_bipartite_ordered G hn hH hα358 he29 Nv Nu S0 S1
      hdisj_uv.symm (Finset.disjoint_of_subset_right hS0_sub hdisj_Nv_Rf)
      (Finset.disjoint_of_subset_right hS1_sub hdisj_Nv_Rf)
      (Finset.disjoint_of_subset_right hS0_sub hdisj_Nu_Rf)
      (Finset.disjoint_of_subset_right hS1_sub hdisj_Nu_Rf) hS01_disj
      hpart_swap_uv hNv_ind hNu_ind hS0_ind hS1_ind (by omega) hr_ord
      (by omega) (by omega) (by rw [add_comm #Nv #Nu]; exact hsep) heR_pos
  · exact R_not_bipartite_ordered G hn hH hα358 he29 Nv Nu S1 S0
      hdisj_uv.symm (Finset.disjoint_of_subset_right hS1_sub hdisj_Nv_Rf)
      (Finset.disjoint_of_subset_right hS0_sub hdisj_Nv_Rf)
      (Finset.disjoint_of_subset_right hS1_sub hdisj_Nu_Rf)
      (Finset.disjoint_of_subset_right hS0_sub hdisj_Nu_Rf) hS01_disj.symm
      (by rw [Finset.union_comm S1 S0]; exact hpart_swap_uv)
      hNv_ind hNu_ind hS1_ind hS0_ind (by omega) (by omega)
      (by omega) (by omega) (by rw [add_comm #Nv #Nu]; exact hsep)
      (by rw [crossEdges_comm]; exact heR_pos)


/- ## Section 3: Exact finite-`n` 79-state 2-rooted 4-free-vertex flag algebra (`R4`) -/

private inductive C3 where | a | b | r
private def C3.beq : C3 → C3 → Bool
  | .a, .a | .b, .b | .r, .r => true
  | _, _ => false
private lemma C3.beq_eq_true (x y : C3) : C3.beq x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [C3.beq]
private def C3.swap : C3 → C3 | .a => .b | .b => .a | .r => .r
private lemma C3.swap_swap (x : C3) : x.swap.swap = x := by cases x <;> rfl
private def C3.toNat : C3 → Nat | .a => 0 | .b => 1 | .r => 2

private inductive I4 where | i0 | i1 | i2 | i3
private def I4.beq : I4 → I4 → Bool
  | .i0, .i0 | .i1, .i1 | .i2, .i2 | .i3, .i3 => true
  | _, _ => false
private lemma I4.beq_eq_true (x y : I4) : I4.beq x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [I4.beq]
private def I4.toFin : I4 → Fin 4 | .i0 => 0 | .i1 => 1 | .i2 => 2 | .i3 => 3
private def I4.ofFin : Fin 4 → I4 | ⟨0, _⟩ => .i0 | ⟨1, _⟩ => .i1 | ⟨2, _⟩ => .i2 | ⟨3, _⟩ => .i3
private lemma I4.toFin_ofFin (i : Fin 4) : (I4.ofFin i).toFin = i := by fin_cases i <;> rfl

private structure R4 where
  c0 : C3
  c1 : C3
  c2 : C3
  c3 : C3
  e01 : Bool
  e02 : Bool
  e03 : Bool
  e12 : Bool
  e13 : Bool
  e23 : Bool

private def R4.beq (x y : R4) : Bool :=
  C3.beq x.c0 y.c0 && C3.beq x.c1 y.c1 && C3.beq x.c2 y.c2 && C3.beq x.c3 y.c3 &&
  (x.e01 == y.e01) && (x.e02 == y.e02) && (x.e03 == y.e03) &&
  (x.e12 == y.e12) && (x.e13 == y.e13) && (x.e23 == y.e23)

private lemma R4.eq_of_beq {x y : R4} (h : R4.beq x y = true) : x = y := by
  rcases x with ⟨c0, c1, c2, c3, e01, e02, e03, e12, e13, e23⟩
  rcases y with ⟨d0, d1, d2, d3, f01, f02, f03, f12, f13, f23⟩
  simp only [R4.beq, Bool.and_eq_true, C3.beq_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  subst h1; subst h2; subst h3; subst h4; subst h5
  subst h6; subst h7; subst h8; subst h9; subst h10; rfl

private def col4 (g : R4) : I4 → C3
  | .i0 => g.c0 | .i1 => g.c1 | .i2 => g.c2 | .i3 => g.c3

private def edge4 (g : R4) : I4 → I4 → Bool
  | .i0, .i1 | .i1, .i0 => g.e01
  | .i0, .i2 | .i2, .i0 => g.e02
  | .i0, .i3 | .i3, .i0 => g.e03
  | .i1, .i2 | .i2, .i1 => g.e12
  | .i1, .i3 | .i3, .i1 => g.e13
  | .i2, .i3 | .i3, .i2 => g.e23
  | _, _ => false

private def isTF4 (g : R4) : Bool :=
  !(g.e01 && ((C3.beq g.c0 .a && C3.beq g.c1 .a) || (C3.beq g.c0 .b && C3.beq g.c1 .b))) &&
  !(g.e02 && ((C3.beq g.c0 .a && C3.beq g.c2 .a) || (C3.beq g.c0 .b && C3.beq g.c2 .b))) &&
  !(g.e03 && ((C3.beq g.c0 .a && C3.beq g.c3 .a) || (C3.beq g.c0 .b && C3.beq g.c3 .b))) &&
  !(g.e12 && ((C3.beq g.c1 .a && C3.beq g.c2 .a) || (C3.beq g.c1 .b && C3.beq g.c2 .b))) &&
  !(g.e13 && ((C3.beq g.c1 .a && C3.beq g.c3 .a) || (C3.beq g.c1 .b && C3.beq g.c3 .b))) &&
  !(g.e23 && ((C3.beq g.c2 .a && C3.beq g.c3 .a) || (C3.beq g.c2 .b && C3.beq g.c3 .b))) &&
  !(g.e01 && g.e02 && g.e12) &&
  !(g.e01 && g.e03 && g.e13) &&
  !(g.e02 && g.e03 && g.e23) &&
  !(g.e12 && g.e13 && g.e23)

private structure Perm4 where
  p0 : I4
  p1 : I4
  p2 : I4
  p3 : I4

private def Perm4.beq (x y : Perm4) : Bool :=
  I4.beq x.p0 y.p0 && I4.beq x.p1 y.p1 && I4.beq x.p2 y.p2 && I4.beq x.p3 y.p3

private def Perm4.isBij (p : Perm4) : Bool :=
  !I4.beq p.p0 p.p1 && !I4.beq p.p0 p.p2 && !I4.beq p.p0 p.p3 &&
  !I4.beq p.p1 p.p2 && !I4.beq p.p1 p.p3 && !I4.beq p.p2 p.p3

private def Perm4.applyFin (p : Perm4) : Fin 4 → Fin 4
  | ⟨0, _⟩ => p.p0.toFin | ⟨1, _⟩ => p.p1.toFin | ⟨2, _⟩ => p.p2.toFin | ⟨3, _⟩ => p.p3.toFin

private def Perm4.ofEquiv (σ : Equiv.Perm (Fin 4)) : Perm4 :=
  ⟨I4.ofFin (σ 0), I4.ofFin (σ 1), I4.ofFin (σ 2), I4.ofFin (σ 3)⟩

private def permR4 (p : Perm4) (g : R4) : R4 :=
  ⟨col4 g p.p0, col4 g p.p1, col4 g p.p2, col4 g p.p3,
   edge4 g p.p0 p.p1, edge4 g p.p0 p.p2, edge4 g p.p0 p.p3,
   edge4 g p.p1 p.p2, edge4 g p.p1 p.p3, edge4 g p.p2 p.p3⟩

private def swapUV (g : R4) : R4 :=
  ⟨g.c0.swap, g.c1.swap, g.c2.swap, g.c3.swap, g.e01, g.e02, g.e03, g.e12, g.e13, g.e23⟩

private def sortColors (c0 c1 c2 c3 : C3) : Perm4 × Bool :=
  match c0, c1, c2, c3 with
  | .a, .a, .a, .a => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false)
  | .a, .a, .a, .b => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false)
  | .a, .a, .a, .r => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false)
  | .a, .a, .b, .a => (⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, false)
  | .a, .a, .b, .b => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false)
  | .a, .a, .b, .r => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false)
  | .a, .a, .r, .a => (⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, false)
  | .a, .a, .r, .b => (⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, false)
  | .a, .a, .r, .r => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false)
  | .a, .b, .a, .a => (⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, false)
  | .a, .b, .a, .b => (⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, false)
  | .a, .b, .a, .r => (⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, false)
  | .a, .b, .b, .a => (⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, false)
  | .a, .b, .b, .b => (⟨I4.i1, I4.i2, I4.i3, I4.i0⟩, true)
  | .a, .b, .b, .r => (⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, true)
  | .a, .b, .r, .a => (⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, false)
  | .a, .b, .r, .b => (⟨I4.i1, I4.i3, I4.i0, I4.i2⟩, true)
  | .a, .b, .r, .r => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false)
  | .a, .r, .a, .a => (⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, false)
  | .a, .r, .a, .b => (⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, false)
  | .a, .r, .a, .r => (⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, false)
  | .a, .r, .b, .a => (⟨I4.i0, I4.i3, I4.i2, I4.i1⟩, false)
  | .a, .r, .b, .b => (⟨I4.i2, I4.i3, I4.i0, I4.i1⟩, true)
  | .a, .r, .b, .r => (⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, false)
  | .a, .r, .r, .a => (⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, false)
  | .a, .r, .r, .b => (⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, false)
  | .a, .r, .r, .r => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false)
  | .b, .a, .a, .a => (⟨I4.i1, I4.i2, I4.i3, I4.i0⟩, false)
  | .b, .a, .a, .b => (⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, false)
  | .b, .a, .a, .r => (⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, false)
  | .b, .a, .b, .a => (⟨I4.i1, I4.i3, I4.i0, I4.i2⟩, false)
  | .b, .a, .b, .b => (⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, true)
  | .b, .a, .b, .r => (⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, true)
  | .b, .a, .r, .a => (⟨I4.i1, I4.i3, I4.i0, I4.i2⟩, false)
  | .b, .a, .r, .b => (⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, true)
  | .b, .a, .r, .r => (⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, false)
  | .b, .b, .a, .a => (⟨I4.i2, I4.i3, I4.i0, I4.i1⟩, false)
  | .b, .b, .a, .b => (⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, true)
  | .b, .b, .a, .r => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, true)
  | .b, .b, .b, .a => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, true)
  | .b, .b, .b, .b => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, true)
  | .b, .b, .b, .r => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, true)
  | .b, .b, .r, .a => (⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, true)
  | .b, .b, .r, .b => (⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, true)
  | .b, .b, .r, .r => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, true)
  | .b, .r, .a, .a => (⟨I4.i2, I4.i3, I4.i0, I4.i1⟩, false)
  | .b, .r, .a, .b => (⟨I4.i0, I4.i3, I4.i2, I4.i1⟩, true)
  | .b, .r, .a, .r => (⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, false)
  | .b, .r, .b, .a => (⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, true)
  | .b, .r, .b, .b => (⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, true)
  | .b, .r, .b, .r => (⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, true)
  | .b, .r, .r, .a => (⟨I4.i3, I4.i0, I4.i1, I4.i2⟩, false)
  | .b, .r, .r, .b => (⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, true)
  | .b, .r, .r, .r => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, true)
  | .r, .a, .a, .a => (⟨I4.i1, I4.i2, I4.i3, I4.i0⟩, false)
  | .r, .a, .a, .b => (⟨I4.i1, I4.i2, I4.i3, I4.i0⟩, false)
  | .r, .a, .a, .r => (⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, false)
  | .r, .a, .b, .a => (⟨I4.i1, I4.i3, I4.i2, I4.i0⟩, false)
  | .r, .a, .b, .b => (⟨I4.i2, I4.i3, I4.i1, I4.i0⟩, true)
  | .r, .a, .b, .r => (⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, false)
  | .r, .a, .r, .a => (⟨I4.i1, I4.i3, I4.i0, I4.i2⟩, false)
  | .r, .a, .r, .b => (⟨I4.i1, I4.i3, I4.i0, I4.i2⟩, false)
  | .r, .a, .r, .r => (⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, false)
  | .r, .b, .a, .a => (⟨I4.i2, I4.i3, I4.i1, I4.i0⟩, false)
  | .r, .b, .a, .b => (⟨I4.i1, I4.i3, I4.i2, I4.i0⟩, true)
  | .r, .b, .a, .r => (⟨I4.i2, I4.i1, I4.i0, I4.i3⟩, false)
  | .r, .b, .b, .a => (⟨I4.i1, I4.i2, I4.i3, I4.i0⟩, true)
  | .r, .b, .b, .b => (⟨I4.i1, I4.i2, I4.i3, I4.i0⟩, true)
  | .r, .b, .b, .r => (⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, true)
  | .r, .b, .r, .a => (⟨I4.i3, I4.i1, I4.i0, I4.i2⟩, false)
  | .r, .b, .r, .b => (⟨I4.i1, I4.i3, I4.i0, I4.i2⟩, true)
  | .r, .b, .r, .r => (⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, true)
  | .r, .r, .a, .a => (⟨I4.i2, I4.i3, I4.i0, I4.i1⟩, false)
  | .r, .r, .a, .b => (⟨I4.i2, I4.i3, I4.i0, I4.i1⟩, false)
  | .r, .r, .a, .r => (⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, false)
  | .r, .r, .b, .a => (⟨I4.i3, I4.i2, I4.i0, I4.i1⟩, false)
  | .r, .r, .b, .b => (⟨I4.i2, I4.i3, I4.i0, I4.i1⟩, true)
  | .r, .r, .b, .r => (⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, true)
  | .r, .r, .r, .a => (⟨I4.i3, I4.i0, I4.i1, I4.i2⟩, false)
  | .r, .r, .r, .b => (⟨I4.i3, I4.i0, I4.i1, I4.i2⟩, true)
  | .r, .r, .r, .r => (⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false)

private def isProfile (c0 c1 c2 c3 : C3) : Bool :=
  match c0, c1, c2, c3 with
  | .a, .a, .a, .a | .a, .a, .a, .b | .a, .a, .a, .r
  | .a, .a, .b, .b | .a, .a, .b, .r | .a, .a, .r, .r
  | .a, .b, .r, .r | .a, .r, .r, .r | .r, .r, .r, .r => true
  | _, _, _, _ => false

private def allC3 : List C3 := [.a, .b, .r]
private def allBool : List Bool := [false, true]

private def checkSortColors : Bool :=
  allC3.all fun c0 => allC3.all fun c1 => allC3.all fun c2 => allC3.all fun c3 =>
    let info := sortColors c0 c1 c2 c3
    let g := permR4 info.1 (if info.2 then swapUV ⟨c0,c1,c2,c3,false,false,false,false,false,false⟩ else ⟨c0,c1,c2,c3,false,false,false,false,false,false⟩)
    info.1.isBij && isProfile g.c0 g.c1 g.c2 g.c3

private theorem checkSortColors_ok : checkSortColors = true := by decide +kernel

private def profilePerms (c0 c1 c2 c3 : C3) : List (Perm4 × Bool) :=
  match c0, c1, c2, c3 with
  | .a, .a, .a, .a => [(⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false), (⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, false), (⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, false), (⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, false), (⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, false), (⟨I4.i0, I4.i3, I4.i2, I4.i1⟩, false), (⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, false), (⟨I4.i1, I4.i0, I4.i3, I4.i2⟩, false), (⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, false), (⟨I4.i1, I4.i2, I4.i3, I4.i0⟩, false), (⟨I4.i1, I4.i3, I4.i0, I4.i2⟩, false), (⟨I4.i1, I4.i3, I4.i2, I4.i0⟩, false), (⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, false), (⟨I4.i2, I4.i0, I4.i3, I4.i1⟩, false), (⟨I4.i2, I4.i1, I4.i0, I4.i3⟩, false), (⟨I4.i2, I4.i1, I4.i3, I4.i0⟩, false), (⟨I4.i2, I4.i3, I4.i0, I4.i1⟩, false), (⟨I4.i2, I4.i3, I4.i1, I4.i0⟩, false), (⟨I4.i3, I4.i0, I4.i1, I4.i2⟩, false), (⟨I4.i3, I4.i0, I4.i2, I4.i1⟩, false), (⟨I4.i3, I4.i1, I4.i0, I4.i2⟩, false), (⟨I4.i3, I4.i1, I4.i2, I4.i0⟩, false), (⟨I4.i3, I4.i2, I4.i0, I4.i1⟩, false), (⟨I4.i3, I4.i2, I4.i1, I4.i0⟩, false)]
  | .a, .a, .a, .b => [(⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false), (⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, false), (⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, false), (⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, false), (⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, false), (⟨I4.i2, I4.i1, I4.i0, I4.i3⟩, false)]
  | .a, .a, .a, .r => [(⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false), (⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, false), (⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, false), (⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, false), (⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, false), (⟨I4.i2, I4.i1, I4.i0, I4.i3⟩, false)]
  | .a, .a, .b, .b => [(⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false), (⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, false), (⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, false), (⟨I4.i1, I4.i0, I4.i3, I4.i2⟩, false), (⟨I4.i2, I4.i3, I4.i0, I4.i1⟩, true), (⟨I4.i2, I4.i3, I4.i1, I4.i0⟩, true), (⟨I4.i3, I4.i2, I4.i0, I4.i1⟩, true), (⟨I4.i3, I4.i2, I4.i1, I4.i0⟩, true)]
  | .a, .a, .b, .r => [(⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false), (⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, false)]
  | .a, .a, .r, .r => [(⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false), (⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, false), (⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, false), (⟨I4.i1, I4.i0, I4.i3, I4.i2⟩, false)]
  | .a, .b, .r, .r => [(⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false), (⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, false), (⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, true), (⟨I4.i1, I4.i0, I4.i3, I4.i2⟩, true)]
  | .a, .r, .r, .r => [(⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false), (⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, false), (⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, false), (⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, false), (⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, false), (⟨I4.i0, I4.i3, I4.i2, I4.i1⟩, false)]
  | .r, .r, .r, .r => [(⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, false), (⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, false), (⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, false), (⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, false), (⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, false), (⟨I4.i0, I4.i3, I4.i2, I4.i1⟩, false), (⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, false), (⟨I4.i1, I4.i0, I4.i3, I4.i2⟩, false), (⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, false), (⟨I4.i1, I4.i2, I4.i3, I4.i0⟩, false), (⟨I4.i1, I4.i3, I4.i0, I4.i2⟩, false), (⟨I4.i1, I4.i3, I4.i2, I4.i0⟩, false), (⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, false), (⟨I4.i2, I4.i0, I4.i3, I4.i1⟩, false), (⟨I4.i2, I4.i1, I4.i0, I4.i3⟩, false), (⟨I4.i2, I4.i1, I4.i3, I4.i0⟩, false), (⟨I4.i2, I4.i3, I4.i0, I4.i1⟩, false), (⟨I4.i2, I4.i3, I4.i1, I4.i0⟩, false), (⟨I4.i3, I4.i0, I4.i1, I4.i2⟩, false), (⟨I4.i3, I4.i0, I4.i2, I4.i1⟩, false), (⟨I4.i3, I4.i1, I4.i0, I4.i2⟩, false), (⟨I4.i3, I4.i1, I4.i2, I4.i0⟩, false), (⟨I4.i3, I4.i2, I4.i0, I4.i1⟩, false), (⟨I4.i3, I4.i2, I4.i1, I4.i0⟩, false)]
  | _, _, _, _ => []

private def R4.key (g : R4) : Nat :=
  ((((((((g.c0.toNat * 3 + g.c1.toNat) * 3 + g.c2.toNat) * 3 + g.c3.toNat) * 2 +
    (if g.e01 then 1 else 0)) * 2 + (if g.e02 then 1 else 0)) * 2 + (if g.e03 then 1 else 0)) * 2 +
    (if g.e12 then 1 else 0)) * 2 + (if g.e13 then 1 else 0)) * 2 + (if g.e23 then 1 else 0)

private def canonR4 (k : Nat) : R4 := (if k <= 39 then (if k <= 19 then (if k <= 9 then (if k <= 4 then (if k <= 2 then (if k <= 1 then (if k <= 0 then ⟨C3.a, C3.a, C3.a, C3.a, false, false, false, false, false, false⟩ else ⟨C3.a, C3.a, C3.a, C3.b, false, false, false, false, false, false⟩) else ⟨C3.a, C3.a, C3.a, C3.b, false, false, false, false, false, true⟩) else (if k <= 3 then ⟨C3.a, C3.a, C3.a, C3.b, false, false, false, false, true, true⟩ else ⟨C3.a, C3.a, C3.a, C3.b, false, false, true, false, true, true⟩)) else (if k <= 7 then (if k <= 6 then (if k <= 5 then ⟨C3.a, C3.a, C3.a, C3.r, false, false, false, false, false, false⟩ else ⟨C3.a, C3.a, C3.a, C3.r, false, false, false, false, false, true⟩) else ⟨C3.a, C3.a, C3.a, C3.r, false, false, false, false, true, true⟩) else (if k <= 8 then ⟨C3.a, C3.a, C3.a, C3.r, false, false, true, false, true, true⟩ else ⟨C3.a, C3.a, C3.b, C3.b, false, false, false, false, false, false⟩))) else (if k <= 14 then (if k <= 12 then (if k <= 11 then (if k <= 10 then ⟨C3.a, C3.a, C3.b, C3.b, false, false, false, false, true, false⟩ else ⟨C3.a, C3.a, C3.b, C3.b, false, false, false, true, true, false⟩) else ⟨C3.a, C3.a, C3.b, C3.b, false, false, true, true, false, false⟩) else (if k <= 13 then ⟨C3.a, C3.a, C3.b, C3.b, false, false, true, true, true, false⟩ else ⟨C3.a, C3.a, C3.b, C3.b, false, true, true, true, true, false⟩)) else (if k <= 17 then (if k <= 16 then (if k <= 15 then ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, false, false, false⟩ else ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, false, false, true⟩) else ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, false, true, false⟩) else (if k <= 18 then ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, false, true, true⟩ else ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, true, false, false⟩)))) else (if k <= 29 then (if k <= 24 then (if k <= 22 then (if k <= 21 then (if k <= 20 then ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, true, false, true⟩ else ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, true, true, false⟩) else ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, false, true, false⟩) else (if k <= 23 then ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, false, true, true⟩ else ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, true, false, false⟩)) else (if k <= 27 then (if k <= 26 then (if k <= 25 then ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, true, false, true⟩ else ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, true, true, false⟩) else ⟨C3.a, C3.a, C3.b, C3.r, false, true, false, true, false, false⟩) else (if k <= 28 then ⟨C3.a, C3.a, C3.b, C3.r, false, true, false, true, false, true⟩ else ⟨C3.a, C3.a, C3.b, C3.r, false, true, false, true, true, false⟩))) else (if k <= 34 then (if k <= 32 then (if k <= 31 then (if k <= 30 then ⟨C3.a, C3.a, C3.b, C3.r, false, true, true, true, true, false⟩ else ⟨C3.a, C3.a, C3.r, C3.r, false, false, false, false, false, false⟩) else ⟨C3.a, C3.a, C3.r, C3.r, false, false, false, false, false, true⟩) else (if k <= 33 then ⟨C3.a, C3.a, C3.r, C3.r, false, false, false, false, true, false⟩ else ⟨C3.a, C3.a, C3.r, C3.r, false, false, false, false, true, true⟩)) else (if k <= 37 then (if k <= 36 then (if k <= 35 then ⟨C3.a, C3.a, C3.r, C3.r, false, false, false, true, true, false⟩ else ⟨C3.a, C3.a, C3.r, C3.r, false, false, true, false, true, false⟩) else ⟨C3.a, C3.a, C3.r, C3.r, false, false, true, false, true, true⟩) else (if k <= 38 then ⟨C3.a, C3.a, C3.r, C3.r, false, false, true, true, false, false⟩ else ⟨C3.a, C3.a, C3.r, C3.r, false, false, true, true, false, true⟩))))) else (if k <= 59 then (if k <= 49 then (if k <= 44 then (if k <= 42 then (if k <= 41 then (if k <= 40 then ⟨C3.a, C3.a, C3.r, C3.r, false, false, true, true, true, false⟩ else ⟨C3.a, C3.a, C3.r, C3.r, false, true, true, true, true, false⟩) else ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, false, false, false⟩) else (if k <= 43 then ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, false, false, true⟩ else ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, false, true, false⟩)) else (if k <= 47 then (if k <= 46 then (if k <= 45 then ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, false, true, true⟩ else ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, true, true, false⟩) else ⟨C3.a, C3.b, C3.r, C3.r, false, false, true, false, true, false⟩) else (if k <= 48 then ⟨C3.a, C3.b, C3.r, C3.r, false, false, true, false, true, true⟩ else ⟨C3.a, C3.b, C3.r, C3.r, false, false, true, true, false, false⟩))) else (if k <= 54 then (if k <= 52 then (if k <= 51 then (if k <= 50 then ⟨C3.a, C3.b, C3.r, C3.r, false, false, true, true, false, true⟩ else ⟨C3.a, C3.b, C3.r, C3.r, false, false, true, true, true, false⟩) else ⟨C3.a, C3.b, C3.r, C3.r, false, true, true, true, true, false⟩) else (if k <= 53 then ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, false, false, false⟩ else ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, false, false, true⟩)) else (if k <= 57 then (if k <= 56 then (if k <= 55 then ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, false, true, false⟩ else ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, false, true, true⟩) else ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, true, true, false⟩) else (if k <= 58 then ⟨C3.a, C3.b, C3.r, C3.r, true, false, true, true, false, false⟩ else ⟨C3.a, C3.b, C3.r, C3.r, true, false, true, true, false, true⟩)))) else (if k <= 69 then (if k <= 64 then (if k <= 62 then (if k <= 61 then (if k <= 60 then ⟨C3.a, C3.r, C3.r, C3.r, false, false, false, false, false, false⟩ else ⟨C3.a, C3.r, C3.r, C3.r, false, false, false, false, false, true⟩) else ⟨C3.a, C3.r, C3.r, C3.r, false, false, false, false, true, true⟩) else (if k <= 63 then ⟨C3.a, C3.r, C3.r, C3.r, false, false, true, false, false, false⟩ else ⟨C3.a, C3.r, C3.r, C3.r, false, false, true, false, false, true⟩)) else (if k <= 67 then (if k <= 66 then (if k <= 65 then ⟨C3.a, C3.r, C3.r, C3.r, false, false, true, false, true, true⟩ else ⟨C3.a, C3.r, C3.r, C3.r, false, false, true, true, false, false⟩) else ⟨C3.a, C3.r, C3.r, C3.r, false, false, true, true, false, true⟩) else (if k <= 68 then ⟨C3.a, C3.r, C3.r, C3.r, false, true, true, false, false, false⟩ else ⟨C3.a, C3.r, C3.r, C3.r, false, true, true, false, true, false⟩))) else (if k <= 74 then (if k <= 72 then (if k <= 71 then (if k <= 70 then ⟨C3.a, C3.r, C3.r, C3.r, false, true, true, true, true, false⟩ else ⟨C3.a, C3.r, C3.r, C3.r, true, true, true, false, false, false⟩) else ⟨C3.r, C3.r, C3.r, C3.r, false, false, false, false, false, false⟩) else (if k <= 73 then ⟨C3.r, C3.r, C3.r, C3.r, false, false, false, false, false, true⟩ else ⟨C3.r, C3.r, C3.r, C3.r, false, false, false, false, true, true⟩)) else (if k <= 76 then (if k <= 75 then ⟨C3.r, C3.r, C3.r, C3.r, false, false, true, false, true, true⟩ else ⟨C3.r, C3.r, C3.r, C3.r, false, false, true, true, false, false⟩) else (if k <= 77 then ⟨C3.r, C3.r, C3.r, C3.r, false, false, true, true, false, true⟩ else ⟨C3.r, C3.r, C3.r, C3.r, false, true, true, true, true, false⟩))))))
private def allCanons : List R4 := [
  ⟨C3.a, C3.a, C3.a, C3.a, false, false, false, false, false, false⟩,
  ⟨C3.a, C3.a, C3.a, C3.b, false, false, false, false, false, false⟩,
  ⟨C3.a, C3.a, C3.a, C3.b, false, false, false, false, false, true⟩,
  ⟨C3.a, C3.a, C3.a, C3.b, false, false, false, false, true, true⟩,
  ⟨C3.a, C3.a, C3.a, C3.b, false, false, true, false, true, true⟩,
  ⟨C3.a, C3.a, C3.a, C3.r, false, false, false, false, false, false⟩,
  ⟨C3.a, C3.a, C3.a, C3.r, false, false, false, false, false, true⟩,
  ⟨C3.a, C3.a, C3.a, C3.r, false, false, false, false, true, true⟩,
  ⟨C3.a, C3.a, C3.a, C3.r, false, false, true, false, true, true⟩,
  ⟨C3.a, C3.a, C3.b, C3.b, false, false, false, false, false, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.b, false, false, false, false, true, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.b, false, false, false, true, true, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.b, false, false, true, true, false, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.b, false, false, true, true, true, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.b, false, true, true, true, true, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, false, false, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, false, false, true⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, false, true, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, false, true, true⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, true, false, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, true, false, true⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, false, true, true, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, false, true, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, false, true, true⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, true, false, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, true, false, true⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, false, true, true, true, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, true, false, true, false, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, true, false, true, false, true⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, true, false, true, true, false⟩,
  ⟨C3.a, C3.a, C3.b, C3.r, false, true, true, true, true, false⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, false, false, false, false, false⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, false, false, false, false, true⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, false, false, false, true, false⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, false, false, false, true, true⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, false, false, true, true, false⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, false, true, false, true, false⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, false, true, false, true, true⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, false, true, true, false, false⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, false, true, true, false, true⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, false, true, true, true, false⟩,
  ⟨C3.a, C3.a, C3.r, C3.r, false, true, true, true, true, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, false, false, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, false, false, true⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, false, true, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, false, true, true⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, false, false, true, true, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, false, true, false, true, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, false, true, false, true, true⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, false, true, true, false, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, false, true, true, false, true⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, false, true, true, true, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, false, true, true, true, true, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, false, false, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, false, false, true⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, false, true, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, false, true, true⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, true, false, false, true, true, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, true, false, true, true, false, false⟩,
  ⟨C3.a, C3.b, C3.r, C3.r, true, false, true, true, false, true⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, false, false, false, false, false, false⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, false, false, false, false, false, true⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, false, false, false, false, true, true⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, false, false, true, false, false, false⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, false, false, true, false, false, true⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, false, false, true, false, true, true⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, false, false, true, true, false, false⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, false, false, true, true, false, true⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, false, true, true, false, false, false⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, false, true, true, false, true, false⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, false, true, true, true, true, false⟩,
  ⟨C3.a, C3.r, C3.r, C3.r, true, true, true, false, false, false⟩,
  ⟨C3.r, C3.r, C3.r, C3.r, false, false, false, false, false, false⟩,
  ⟨C3.r, C3.r, C3.r, C3.r, false, false, false, false, false, true⟩,
  ⟨C3.r, C3.r, C3.r, C3.r, false, false, false, false, true, true⟩,
  ⟨C3.r, C3.r, C3.r, C3.r, false, false, true, false, true, true⟩,
  ⟨C3.r, C3.r, C3.r, C3.r, false, false, true, true, false, false⟩,
  ⟨C3.r, C3.r, C3.r, C3.r, false, false, true, true, false, true⟩,
  ⟨C3.r, C3.r, C3.r, C3.r, false, true, true, true, true, false⟩
]
private def keyToCanonIdx (x : Nat) : Nat := (if x == 525 then 39 else if x < 525 then (if x == 324 then 19 else if x < 324 then (if x == 256 then 9 else if x < 256 then (if x == 75 then 4 else if x < 75 then (if x == 65 then 2 else if x < 65 then (if x == 64 then 1 else if x < 64 then (if x == 0 then 0 else 79) else 79) else (if x == 67 then 3 else 79)) else (if x == 131 then 7 else if x < 131 then (if x == 129 then 6 else if x < 129 then (if x == 128 then 5 else 79) else 79) else (if x == 139 then 8 else 79))) else (if x == 286 then 14 else if x < 286 then (if x == 268 then 12 else if x < 268 then (if x == 262 then 11 else if x < 262 then (if x == 258 then 10 else 79) else 79) else (if x == 270 then 13 else 79)) else (if x == 322 then 17 else if x < 322 then (if x == 321 then 16 else if x < 321 then (if x == 320 then 15 else 79) else 79) else (if x == 323 then 18 else 79)))) else (if x == 342 then 29 else if x < 342 then (if x == 332 then 24 else if x < 332 then (if x == 330 then 22 else if x < 330 then (if x == 326 then 21 else if x < 326 then (if x == 325 then 20 else 79) else 79) else (if x == 331 then 23 else 79)) else (if x == 340 then 27 else if x < 340 then (if x == 334 then 26 else if x < 334 then (if x == 333 then 25 else 79) else 79) else (if x == 341 then 28 else 79))) else (if x == 515 then 34 else if x < 515 then (if x == 513 then 32 else if x < 513 then (if x == 512 then 31 else if x < 512 then (if x == 350 then 30 else 79) else 79) else (if x == 514 then 33 else 79)) else (if x == 523 then 37 else if x < 523 then (if x == 522 then 36 else if x < 522 then (if x == 518 then 35 else 79) else 79) else (if x == 524 then 38 else 79))))) else (if x == 1133 then 59 else if x < 1133 then (if x == 1100 then 49 else if x < 1100 then (if x == 1090 then 44 else if x < 1090 then (if x == 1088 then 42 else if x < 1088 then (if x == 542 then 41 else if x < 542 then (if x == 526 then 40 else 79) else 79) else (if x == 1089 then 43 else 79)) else (if x == 1098 then 47 else if x < 1098 then (if x == 1094 then 46 else if x < 1094 then (if x == 1091 then 45 else 79) else 79) else (if x == 1099 then 48 else 79))) else (if x == 1121 then 54 else if x < 1121 then (if x == 1118 then 52 else if x < 1118 then (if x == 1102 then 51 else if x < 1102 then (if x == 1101 then 50 else 79) else 79) else (if x == 1120 then 53 else 79)) else (if x == 1126 then 57 else if x < 1126 then (if x == 1123 then 56 else if x < 1123 then (if x == 1122 then 55 else 79) else 79) else (if x == 1132 then 58 else 79)))) else (if x == 1690 then 69 else if x < 1690 then (if x == 1673 then 64 else if x < 1673 then (if x == 1667 then 62 else if x < 1667 then (if x == 1665 then 61 else if x < 1665 then (if x == 1664 then 60 else 79) else 79) else (if x == 1672 then 63 else 79)) else (if x == 1677 then 67 else if x < 1677 then (if x == 1676 then 66 else if x < 1676 then (if x == 1675 then 65 else 79) else 79) else (if x == 1688 then 68 else 79))) else (if x == 5123 then 74 else if x < 5123 then (if x == 5120 then 72 else if x < 5120 then (if x == 1720 then 71 else if x < 1720 then (if x == 1694 then 70 else 79) else 79) else (if x == 5121 then 73 else 79)) else (if x == 5133 then 77 else if x < 5133 then (if x == 5132 then 76 else if x < 5132 then (if x == 5131 then 75 else 79) else 79) else (if x == 5150 then 78 else 79))))))

private def findProfPerm (g : R4) : Perm4 × Bool :=
  let step := fun (best : Nat × Perm4 × Bool) (ps : Perm4 × Bool) =>
    let k1 := (permR4 ps.1 (if ps.2 then swapUV g else g)).key
    if k1 < best.1 then (k1, ps.1, ps.2) else best
  ((profilePerms g.c0 g.c1 g.c2 g.c3).foldl step (100000, ⟨.i0, .i1, .i2, .i3⟩, false)).2

private def canonProfiles : List (C3 × C3 × C3 × C3) :=
  [(.a,.a,.a,.a), (.a,.a,.a,.b), (.a,.a,.a,.r),
   (.a,.a,.b,.b), (.a,.a,.b,.r), (.a,.a,.r,.r),
   (.a,.b,.r,.r), (.a,.r,.r,.r), (.r,.r,.r,.r)]

private def checkOneProf (g : R4) : Bool :=
  !isTF4 g ||
    let info := findProfPerm g
    let g' := permR4 info.1 (if info.2 then swapUV g else g)
    let k := keyToCanonIdx g'.key
    info.1.isBij && k < 79 && R4.beq g' (canonR4 k)

private def checkAllProf : Bool :=
  canonProfiles.all fun c =>
    allBool.all fun e01 => allBool.all fun e02 => allBool.all fun e03 =>
    allBool.all fun e12 => allBool.all fun e13 => allBool.all fun e23 =>
      checkOneProf ⟨c.1, c.2.1, c.2.2.1, c.2.2.2, e01, e02, e03, e12, e13, e23⟩

set_option maxHeartbeats 1600000 in
private theorem checkAllProf_ok : checkAllProf = true := by decide +kernel

private def allPerms4 : List Perm4 := [⟨I4.i0, I4.i1, I4.i2, I4.i3⟩, ⟨I4.i0, I4.i1, I4.i3, I4.i2⟩, ⟨I4.i0, I4.i2, I4.i1, I4.i3⟩, ⟨I4.i0, I4.i2, I4.i3, I4.i1⟩, ⟨I4.i0, I4.i3, I4.i1, I4.i2⟩, ⟨I4.i0, I4.i3, I4.i2, I4.i1⟩, ⟨I4.i1, I4.i0, I4.i2, I4.i3⟩, ⟨I4.i1, I4.i0, I4.i3, I4.i2⟩, ⟨I4.i1, I4.i2, I4.i0, I4.i3⟩, ⟨I4.i1, I4.i2, I4.i3, I4.i0⟩, ⟨I4.i1, I4.i3, I4.i0, I4.i2⟩, ⟨I4.i1, I4.i3, I4.i2, I4.i0⟩, ⟨I4.i2, I4.i0, I4.i1, I4.i3⟩, ⟨I4.i2, I4.i0, I4.i3, I4.i1⟩, ⟨I4.i2, I4.i1, I4.i0, I4.i3⟩, ⟨I4.i2, I4.i1, I4.i3, I4.i0⟩, ⟨I4.i2, I4.i3, I4.i0, I4.i1⟩, ⟨I4.i2, I4.i3, I4.i1, I4.i0⟩, ⟨I4.i3, I4.i0, I4.i1, I4.i2⟩, ⟨I4.i3, I4.i0, I4.i2, I4.i1⟩, ⟨I4.i3, I4.i1, I4.i0, I4.i2⟩, ⟨I4.i3, I4.i1, I4.i2, I4.i0⟩, ⟨I4.i3, I4.i2, I4.i0, I4.i1⟩, ⟨I4.i3, I4.i2, I4.i1, I4.i0⟩]

private def symEval (F : R4 → ℤ) (g : R4) : ℤ :=
  (allPerms4.map (fun p => F (permR4 p g))).sum +
  (allPerms4.map (fun p => F (permR4 p (swapUV g)))).sum

private def isNegInt : ℤ → Bool
  | Int.negSucc _ => true
  | Int.ofNat _ => false

private lemma lt_zero_of_isNegInt {x : ℤ} (h : isNegInt x = true) : x < 0 := by
  cases x with
  | ofNat n => simp [isNegInt] at h
  | negSucc n => exact Int.negSucc_lt_zero n

private def vcol {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (u v x : V) : C3 :=
  if G.Adj u x then .a else if G.Adj v x then .b else .r

private def mkR4 {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (u v x0 x1 x2 x3 : V) : R4 :=
  ⟨vcol G u v x0, vcol G u v x1, vcol G u v x2, vcol G u v x3,
   decide (G.Adj x0 x1), decide (G.Adj x0 x2), decide (G.Adj x0 x3),
   decide (G.Adj x1 x2), decide (G.Adj x1 x3), decide (G.Adj x2 x3)⟩

private def ofVerts {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (f : Fin 4 → V) : R4 :=
  mkR4 G u v (f 0) (f 1) (f 2) (f 3)

private lemma vcol_swap {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (u v : V) (huv : G.Adj u v) (x : V) :
    (vcol G u v x).swap = vcol G v u x := by
  dsimp only [vcol]
  by_cases hux : G.Adj u x
  · have hvx : ¬ G.Adj v x := fun hvx => not_adj_of_common_nbr hTF hux.symm hvx.symm huv
    simp [hux, hvx, C3.swap]
  · by_cases hvx : G.Adj v x <;> simp [hux, hvx, C3.swap]

private lemma swapUV_ofVerts {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (u v : V) (huv : G.Adj u v) (f : Fin 4 → V) :
    swapUV (ofVerts G u v f) = ofVerts G v u f := by
  simp only [swapUV, ofVerts, mkR4, vcol_swap G hTF u v huv]

private lemma ofVerts_isTF4 {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (u v : V) (_huv : G.Adj u v) (f : Fin 4 → V) :
    isTF4 (ofVerts G u v f) = true := by
  have hpair : ∀ x y : V,
      (!(decide (G.Adj x y) &&
        ((C3.beq (vcol G u v x) .a && C3.beq (vcol G u v y) .a) ||
         (C3.beq (vcol G u v x) .b && C3.beq (vcol G u v y) .b)))) = true := by
    intro x y
    by_cases hxy : G.Adj x y
    · dsimp only [vcol]
      by_cases hux : G.Adj u x
      · have huy : ¬ G.Adj u y := fun huy => not_adj_of_common_nbr hTF hux huy hxy
        by_cases hvy : G.Adj v y <;> simp [hxy, hux, huy, hvy, C3.beq]
      · by_cases hvx : G.Adj v x
        · have hvy : ¬ G.Adj v y := fun hvy => not_adj_of_common_nbr hTF hvx hvy hxy
          by_cases huy : G.Adj u y <;> simp [hxy, hux, hvx, huy, hvy, C3.beq]
        · by_cases huy : G.Adj u y <;> by_cases hvy : G.Adj v y <;> simp [hxy, hux, hvx, huy, hvy, C3.beq]
    · simp [hxy]
  have htri : ∀ x y z : V, (!(decide (G.Adj x y) && decide (G.Adj x z) && decide (G.Adj y z))) = true := by
    intro x y z
    by_cases hxy : G.Adj x y
    · by_cases hxz : G.Adj x z
      · have hyz : ¬ G.Adj y z := not_adj_of_common_nbr hTF hxy hxz
        simp [hxy, hxz, hyz]
      · simp [hxy, hxz]
    · simp [hxy]
  dsimp only [isTF4, ofVerts, mkR4]
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hpair _ _, hpair _ _⟩, hpair _ _⟩, hpair _ _⟩, hpair _ _⟩, hpair _ _⟩,
    htri _ _ _⟩, htri _ _ _⟩, htri _ _ _⟩, htri _ _ _⟩

private lemma permR4_ofVerts {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (f : Fin 4 → V) (p : Perm4) :
    permR4 p (ofVerts G u v f) = ofVerts G u v (f ∘ p.applyFin) := by
  have hcol : ∀ i : I4, col4 (ofVerts G u v f) i = vcol G u v (f i.toFin) := by
    intro i; cases i <;> rfl
  have hedge : ∀ i j : I4, edge4 (ofVerts G u v f) i j = decide (G.Adj (f i.toFin) (f j.toFin)) := by
    intro i j
    cases i <;> cases j <;> simp only [edge4, ofVerts, mkR4, I4.toFin]
    all_goals first
      | rfl
      | exact (decide_eq_false_iff_not.mpr G.irrefl).symm
      | exact decide_eq_decide.mpr (G.adj_comm _ _)
  dsimp only [permR4]
  rw [hcol p.p0, hcol p.p1, hcol p.p2, hcol p.p3,
      hedge p.p0 p.p1, hedge p.p0 p.p2, hedge p.p0 p.p3,
      hedge p.p1 p.p2, hedge p.p1 p.p3, hedge p.p2 p.p3]
  rfl

private lemma perm4_applyFin_inj (p : Perm4) (hp : p.isBij = true) :
    Function.Injective p.applyFin := by
  rcases p with ⟨p0, p1, p2, p3⟩
  simp only [Perm4.isBij, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    I4.beq_eq_true] at hp
  rcases hp with ⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩
  have htoFin_inj : Function.Injective I4.toFin := by
    intro a b hab; cases a <;> cases b <;> first | rfl | exact absurd hab (by decide)
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [Perm4.applyFin] at hij
  all_goals first
    | rfl
    | exact absurd (htoFin_inj hij) h01 | exact absurd (htoFin_inj hij).symm h01
    | exact absurd (htoFin_inj hij) h02 | exact absurd (htoFin_inj hij).symm h02
    | exact absurd (htoFin_inj hij) h03 | exact absurd (htoFin_inj hij).symm h03
    | exact absurd (htoFin_inj hij) h12 | exact absurd (htoFin_inj hij).symm h12
    | exact absurd (htoFin_inj hij) h13 | exact absurd (htoFin_inj hij).symm h13
    | exact absurd (htoFin_inj hij) h23 | exact absurd (htoFin_inj hij).symm h23

private lemma perm4_applyFin_bij (p : Perm4) (hp : p.isBij = true) :
    Function.Bijective p.applyFin :=
  Finite.injective_iff_bijective.mp (perm4_applyFin_inj p hp)

private lemma Perm4.ofEquiv_applyFin (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    (Perm4.ofEquiv σ).applyFin i = σ i := by
  fin_cases i <;> simp [Perm4.ofEquiv, Perm4.applyFin, I4.toFin_ofFin]

private lemma Perm4.ofEquiv_inj : Function.Injective Perm4.ofEquiv := by
  intro σ τ h
  apply Equiv.ext; intro i
  have h1 := congrArg (fun p => p.applyFin i) h
  simpa only [Perm4.ofEquiv_applyFin] using h1

private lemma perm4_ext {p q : Perm4} (h : ∀ i : Fin 4, p.applyFin i = q.applyFin i) : p = q := by
  have htoFin_inj : Function.Injective I4.toFin := by
    intro a b hab; cases a <;> cases b <;> first | rfl | exact absurd hab (by decide)
  cases p; cases q
  have h0 := htoFin_inj (h 0); have h1 := htoFin_inj (h 1)
  have h2 := htoFin_inj (h 2); have h3 := htoFin_inj (h 3)
  subst h0; subst h1; subst h2; subst h3; rfl

private lemma allPerms4_map_sum (f : Perm4 → ℤ) :
    (allPerms4.map f).sum = ∑ σ : Equiv.Perm (Fin 4), f (Perm4.ofEquiv σ) := by
  classical
  have hnodup : allPerms4.Nodup := by
    have h : (allPerms4.Pairwise (fun x y => Perm4.beq x y = false)) := by decide +kernel
    refine h.imp (fun {x y} hxy heq => ?_)
    subst heq
    cases x with | mk p0 p1 p2 p3 =>
      cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> simp [Perm4.beq, I4.beq] at hxy
  have hbij_all : ∀ p ∈ allPerms4, p.isBij = true := by
    have h : allPerms4.all Perm4.isBij = true := by decide +kernel
    exact fun p hp => List.all_eq_true.mp h p hp
  have hlen : allPerms4.length = 24 := rfl
  have hset : allPerms4.toFinset = (Finset.univ : Finset (Equiv.Perm (Fin 4))).image Perm4.ofEquiv := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      have hbij := perm4_applyFin_bij p (hbij_all p (List.mem_toFinset.mp hp))
      refine Finset.mem_image.mpr ⟨Equiv.ofBijective p.applyFin hbij, Finset.mem_univ _, ?_⟩
      apply perm4_ext; intro i
      simp [Perm4.ofEquiv_applyFin]
    · rw [Finset.card_image_of_injective _ Perm4.ofEquiv_inj, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, List.toFinset_card_of_nodup hnodup, hlen]
      decide
  rw [← List.sum_toFinset _ hnodup, hset, Finset.sum_image (fun a _ b _ h => Perm4.ofEquiv_inj h)]

private lemma symEval_eq_sum_equiv (F : R4 → ℤ) (g : R4) :
    symEval F g =
      (∑ σ : Equiv.Perm (Fin 4), F (permR4 (Perm4.ofEquiv σ) g)) +
      (∑ σ : Equiv.Perm (Fin 4), F (permR4 (Perm4.ofEquiv σ) (swapUV g))) := by
  dsimp only [symEval]
  rw [allPerms4_map_sum, allPerms4_map_sum]

private lemma symEval_swapUV (F : R4 → ℤ) (g : R4) :
    symEval F (swapUV g) = symEval F g := by
  have hss : swapUV (swapUV g) = g := by
    cases g; simp [swapUV, C3.swap_swap]
  dsimp only [symEval]
  rw [hss, add_comm]

private lemma symEval_perm_ofVerts {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (u v : V) (huv : G.Adj u v)
    (F : R4 → ℤ) (f : Fin 4 → V) (q : Perm4) (hq : q.isBij = true) :
    symEval F (permR4 q (ofVerts G u v f)) = symEval F (ofVerts G u v f) := by
  rw [symEval_eq_sum_equiv, symEval_eq_sum_equiv]
  let τ : Equiv.Perm (Fin 4) := Equiv.ofBijective q.applyFin (perm4_applyFin_bij q hq)
  have h1 : ∀ u' v' : V, G.Adj u' v' →
      (∑ σ : Equiv.Perm (Fin 4), F (permR4 (Perm4.ofEquiv σ) (permR4 q (ofVerts G u' v' f)))) =
      ∑ σ : Equiv.Perm (Fin 4), F (permR4 (Perm4.ofEquiv σ) (ofVerts G u' v' f)) := by
    intro u' v' _
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => ?_)
    rw [permR4_ofVerts, permR4_ofVerts, permR4_ofVerts]
    exact congrArg (fun h => F (ofVerts G u' v' h)) (funext fun i => by
      simp only [Function.comp_apply, Perm4.ofEquiv_applyFin]; rfl)
  have hcomm : swapUV (permR4 q (ofVerts G u v f)) = permR4 q (ofVerts G v u f) := by
    rw [permR4_ofVerts, swapUV_ofVerts G hTF u v huv, permR4_ofVerts]
  rw [hcomm, swapUV_ofVerts G hTF u v huv, h1 u v huv, h1 v u huv.symm]

private lemma sum_symEval {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (u v : V) (huv : G.Adj u v) (F : R4 → ℤ) :
    (∑ f : Fin 4 → V, symEval F (ofVerts G u v f)) =
      24 * (∑ f : Fin 4 → V, F (ofVerts G u v f)) +
      24 * (∑ f : Fin 4 → V, F (ofVerts G v u f)) := by
  simp_rw [symEval_eq_sum_equiv, swapUV_ofVerts G hTF u v huv, Finset.sum_add_distrib]
  have hperm : ∀ (u' v' : V),
      (∑ f : Fin 4 → V, ∑ σ : Equiv.Perm (Fin 4), F (permR4 (Perm4.ofEquiv σ) (ofVerts G u' v' f))) =
      24 * ∑ f : Fin 4 → V, F (ofVerts G u' v' f) := by
    intro u' v'
    rw [Finset.sum_comm]
    have h2 : ∀ σ : Equiv.Perm (Fin 4),
        (∑ f : Fin 4 → V, F (permR4 (Perm4.ofEquiv σ) (ofVerts G u' v' f))) =
        ∑ f : Fin 4 → V, F (ofVerts G u' v' f) := by
      intro σ
      let eFun : (Fin 4 → V) ≃ (Fin 4 → V) := Equiv.arrowCongr σ.symm (Equiv.refl V)
      refine Fintype.sum_equiv eFun _ _ (fun f => ?_)
      rw [permR4_ofVerts]
      exact congrArg (fun h => F (ofVerts G u' v' h)) (funext fun i => by
        simp only [Function.comp_apply, Perm4.ofEquiv_applyFin, eFun, Equiv.arrowCongr_apply,
          Equiv.refl_apply, Equiv.symm_symm])
    simp_rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_perm, Fintype.card_fin]
    norm_num
  rw [hperm u v, hperm v u]

private lemma sortColors_spec (c0 c1 c2 c3 : C3) :
    let info := sortColors c0 c1 c2 c3
    info.1.isBij = true ∧
    ∀ e01 e02 e03 e12 e13 e23 : Bool,
      let g1 := permR4 info.1 (if info.2 then swapUV ⟨c0,c1,c2,c3,e01,e02,e03,e12,e13,e23⟩
                               else ⟨c0,c1,c2,c3,e01,e02,e03,e12,e13,e23⟩)
      isProfile g1.c0 g1.c1 g1.c2 g1.c3 = true := by
  have h := checkSortColors_ok
  dsimp only [checkSortColors] at h
  have hc0 : c0 ∈ allC3 := by cases c0 <;> simp [allC3]
  have hc1 : c1 ∈ allC3 := by cases c1 <;> simp [allC3]
  have hc2 : c2 ∈ allC3 := by cases c2 <;> simp [allC3]
  have hc3 : c3 ∈ allC3 := by cases c3 <;> simp [allC3]
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp h c0 hc0) c1 hc1) c2 hc2) c3 hc3
  simp only [Bool.and_eq_true] at h1
  refine ⟨h1.1, fun e01 e02 e03 e12 e13 e23 => ?_⟩
  have hcol : ∀ (p : Perm4) (sw : Bool) (g g' : R4),
      g.c0 = g'.c0 → g.c1 = g'.c1 → g.c2 = g'.c2 → g.c3 = g'.c3 →
      (permR4 p (if sw then swapUV g else g)).c0 = (permR4 p (if sw then swapUV g' else g')).c0 ∧
      (permR4 p (if sw then swapUV g else g)).c1 = (permR4 p (if sw then swapUV g' else g')).c1 ∧
      (permR4 p (if sw then swapUV g else g)).c2 = (permR4 p (if sw then swapUV g' else g')).c2 ∧
      (permR4 p (if sw then swapUV g else g)).c3 = (permR4 p (if sw then swapUV g' else g')).c3 := by
    intro p sw g g' h0 h1' h2 h3
    have hci : ∀ i : I4, col4 (if sw then swapUV g else g) i = col4 (if sw then swapUV g' else g') i := by
      intro i; cases sw <;> cases i <;> simp [col4, swapUV, h0, h1', h2, h3]
    exact ⟨hci p.p0, hci p.p1, hci p.p2, hci p.p3⟩
  have hceq := hcol (sortColors c0 c1 c2 c3).1 (sortColors c0 c1 c2 c3).2
    ⟨c0,c1,c2,c3,e01,e02,e03,e12,e13,e23⟩ ⟨c0,c1,c2,c3,false,false,false,false,false,false⟩ rfl rfl rfl rfl
  dsimp only
  rw [hceq.1, hceq.2.1, hceq.2.2.1, hceq.2.2.2]
  exact h1.2

private lemma checkProf_spec (g : R4) (hprof : isProfile g.c0 g.c1 g.c2 g.c3 = true)
    (htf : isTF4 g = true) :
    let info := findProfPerm g
    let g' := permR4 info.1 (if info.2 then swapUV g else g)
    let k := keyToCanonIdx g'.key
    info.1.isBij = true ∧ k < 79 ∧ g' = canonR4 k := by
  rcases g with ⟨c0, c1, c2, c3, e01, e02, e03, e12, e13, e23⟩
  have hmem : (c0, c1, c2, c3) ∈ canonProfiles := by
    cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> simp [isProfile] at hprof <;> simp [canonProfiles]
  have hb : ∀ b : Bool, b ∈ allBool := fun b => by cases b <;> simp [allBool]
  have h := checkAllProf_ok
  dsimp only [checkAllProf] at h
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp h (c0, c1, c2, c3) hmem) e01 (hb _)) e02 (hb _)) e03 (hb _))
      e12 (hb _)) e13 (hb _)) e23 (hb _)
  dsimp only [checkOneProf] at h1
  rw [htf] at h1
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1.1, h1.1.2, R4.eq_of_beq h1.2⟩

private lemma canonR4_mem_allCanons (k : Nat) (hk : k < 79) : canonR4 k ∈ allCanons := by
  have hall : (List.range 79).all (fun i => allCanons.any (fun c => R4.beq c (canonR4 i))) = true := by
    decide +kernel
  have h1 := List.all_eq_true.mp hall k (List.mem_range.mpr hk)
  obtain ⟨c, hc, hbeq⟩ := List.any_eq_true.mp h1
  rwa [← R4.eq_of_beq hbeq]

/-- Master finite-`n` 79-state 2-rooted 4-free-vertex flag algebra refutation theorem. -/
private theorem flagR4_refute {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    (u v : V) (huv : G.Adj u v)
    (F : R4 → ℤ)
    (hsum_uv : 0 ≤ ∑ f : Fin 4 → V, F (ofVerts G u v f))
    (hsum_vu : 0 ≤ ∑ f : Fin 4 → V, F (ofVerts G v u f))
    (hcanons : allCanons.all (fun g => isNegInt (symEval F g)) = true) : False := by
  have hne : (Finset.univ : Finset (Fin 4 → V)).Nonempty := by
    obtain ⟨v0, _⟩ := Finset.card_pos.mp (show 0 < #(Finset.univ : Finset V) by simpa using hn)
    exact ⟨fun _ => v0, Finset.mem_univ _⟩
  have hlt : (∑ f : Fin 4 → V, symEval F (ofVerts G u v f)) < ∑ _f : Fin 4 → V, (0 : ℤ) := by
    apply Finset.sum_lt_sum_of_nonempty hne
    intro f _
    set g := ofVerts G u v f
    have hsort := sortColors_spec g.c0 g.c1 g.c2 g.c3
    rcases hsc : sortColors g.c0 g.c1 g.c2 g.c3 with ⟨p1, sw1⟩
    rw [hsc] at hsort
    dsimp only at hsort
    let u1 : V := if sw1 then v else u
    let v1 : V := if sw1 then u else v
    have huv1 : G.Adj u1 v1 := by cases sw1 <;> simp [u1, v1, huv, huv.symm]
    have hg1_eq : permR4 p1 (if sw1 then swapUV g else g) = ofVerts G u1 v1 (f ∘ p1.applyFin) := by
      cases sw1
      · simp only [u1, v1, Bool.false_eq_true, ↓reduceIte, g]
        exact permR4_ofVerts G u v f p1
      · simp only [u1, v1, ↓reduceIte, g]
        rw [swapUV_ofVerts G hTF u v huv]
        exact permR4_ofVerts G v u f p1
    have hsym1 : symEval F (ofVerts G u1 v1 (f ∘ p1.applyFin)) = symEval F g := by
      rw [← hg1_eq]
      cases sw1
      · simp only [Bool.false_eq_true, ↓reduceIte, g]
        exact symEval_perm_ofVerts G hTF u v huv F f p1 hsort.1
      · simp only [↓reduceIte, g]
        rw [swapUV_ofVerts G hTF u v huv, symEval_perm_ofVerts G hTF v u huv.symm F f p1 hsort.1,
            ← swapUV_ofVerts G hTF u v huv, symEval_swapUV]
    set g1 := ofVerts G u1 v1 (f ∘ p1.applyFin)
    have hprof1 : isProfile g1.c0 g1.c1 g1.c2 g1.c3 = true := by
      have h2 := hsort.2 g.e01 g.e02 g.e03 g.e12 g.e13 g.e23
      rw [← hg1_eq]
      exact h2
    have htf1 : isTF4 g1 = true := ofVerts_isTF4 G hTF u1 v1 huv1 (f ∘ p1.applyFin)
    have hprof := checkProf_spec g1 hprof1 htf1
    rcases hfp : findProfPerm g1 with ⟨p2, sw2⟩
    rw [hfp] at hprof
    dsimp only at hprof
    have hsym2 : symEval F (permR4 p2 (if sw2 then swapUV g1 else g1)) = symEval F g1 := by
      cases sw2
      · simp only [Bool.false_eq_true, ↓reduceIte, g1]
        exact symEval_perm_ofVerts G hTF u1 v1 huv1 F (f ∘ p1.applyFin) p2 hprof.1
      · simp only [↓reduceIte, g1]
        rw [swapUV_ofVerts G hTF u1 v1 huv1,
            symEval_perm_ofVerts G hTF v1 u1 huv1.symm F (f ∘ p1.applyFin) p2 hprof.1,
            ← swapUV_ofVerts G hTF u1 v1 huv1, symEval_swapUV]
    rw [← hsym1, ← hsym2, hprof.2.2]
    exact lt_zero_of_isNegInt (List.all_eq_true.mp hcanons _ (canonR4_mem_allCanons _ hprof.2.1))
  simp only [Finset.sum_const_zero] at hlt
  rw [sum_symEval G hTF u v huv F] at hlt
  linarith

private lemma sum_fin4_eq {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (F : R4 → ℤ) :
    (∑ f : Fin 4 → V, F (ofVerts G u v f)) =
      ∑ x0 : V, ∑ x1 : V, ∑ x2 : V, ∑ x3 : V, F (mkR4 G u v x0 x1 x2 x3) := by
  let e4 : (Fin 4 → V) ≃ V × V × V × V :=
    { toFun := fun f => (f 0, f 1, f 2, f 3),
      invFun := fun t i => match i.val with
        | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | _ => t.2.2.2,
      left_inv := fun f => by funext i; fin_cases i <;> rfl,
      right_inv := fun ⟨a, b, c, d⟩ => rfl }
  rw [Fintype.sum_equiv e4 (fun f => F (ofVerts G u v f))
    (fun t => F (mkR4 G u v t.1 t.2.1 t.2.2.1 t.2.2.2)) (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]

private lemma sum4_add_nonneg {V : Type} [Fintype V] {f1 f2 : (Fin 4 → V) → ℤ}
    (h1 : 0 ≤ ∑ f : Fin 4 → V, f1 f) (h2 : 0 ≤ ∑ f : Fin 4 → V, f2 f) :
    0 ≤ ∑ f : Fin 4 → V, (f1 f + f2 f) := by
  rw [Finset.sum_add_distrib]; linarith

private lemma ite_and_mul_int (k : ℤ) (b1 b2 : Bool) :
    (if b1 && b2 then k else 0) = k * (if b1 then 1 else 0) * (if b2 then 1 else 0) := by
  cases b1 <;> cases b2 <;> simp

private lemma ite_and_sign_int (k : ℤ) (b1 b2 b3 : Bool) :
    (if b1 && b2 then (if b3 then -k else k) else 0) =
      (k * (if b2 then (1 : ℤ) else 0) * (if b3 then (-1 : ℤ) else 1)) * (if b1 then 1 else 0) := by
  cases b1 <;> cases b2 <;> cases b3 <;> simp

private lemma ite_sign_mul_sign_int (k : ℤ) (b1 b2 b3 : Bool) :
    (if b1 then (if b2 then (-1 : ℤ) else 1) * (if b3 then -k else k) else 0) =
      (k * (if b2 then (-1 : ℤ) else 1) * (if b3 then (-1 : ℤ) else 1)) * (if b1 then 1 else 0) := by
  cases b1 <;> cases b2 <;> cases b3 <;> simp

private lemma ite_sign_pos_int (k : ℤ) (b1 b2 : Bool) :
    (if b1 then (if b2 then k else -k) else 0) =
      (k * (if b2 then (1 : ℤ) else -1)) * (if b1 then 1 else 0) := by
  cases b1 <;> cases b2 <;> simp

private lemma ite_sign_neg_int (k : ℤ) (b1 b2 : Bool) :
    (if b1 then (if b2 then -k else k) else 0) =
      (k * (if b2 then (-1 : ℤ) else 1)) * (if b1 then 1 else 0) := by
  cases b1 <;> cases b2 <;> simp

private lemma ite_and_right_int (k : ℤ) (b1 b2 : Bool) :
    (if b1 && b2 then k else 0) = (k * (if b2 then (1 : ℤ) else 0)) * (if b1 then 1 else 0) := by
  cases b1 <;> cases b2 <;> simp


/- ## Section 4: Reusable `R4` term definitions and exact non-negativity lemmas -/

private def ptIdx : C3 → C3 → Bool → Nat
  | .a, .a, false => 0 | .a, .b, false => 1 | .a, .b, true => 2
  | .a, .r, false => 3 | .a, .r, true => 4 | .b, .a, false => 5
  | .b, .a, true => 6 | .b, .b, false => 7 | .b, .r, false => 8
  | .b, .r, true => 9 | .r, .a, false => 10 | .r, .a, true => 11
  | .r, .b, false => 12 | .r, .b, true => 13 | .r, .r, false => 14
  | .r, .r, true => 15 | _, _, _ => 0

private lemma ptIdx_lt (c0 c1 : C3) (e : Bool) : ptIdx c0 c1 e < 16 := by
  cases c0 <;> cases c1 <;> cases e <;> decide

private def feat2 : C3 → Bool → Bool → Nat
  | .a, false, false => 0 | .a, false, true => 1 | .a, true, false => 2 | .a, true, true => 3
  | .b, false, false => 4 | .b, false, true => 5 | .b, true, false => 6 | .b, true, true => 7
  | .r, false, false => 8 | .r, false, true => 9 | .r, true, false => 10 | .r, true, true => 11

private lemma feat2_lt (c : C3) (e1 e2 : Bool) : feat2 c e1 e2 < 12 := by
  cases c <;> cases e1 <;> cases e2 <;> decide

private def feat1 : C3 → Bool → Nat
  | .a, false => 0 | .a, true => 1
  | .b, false => 2 | .b, true => 3
  | .r, false => 4 | .r, true => 5

private lemma feat1_lt (c : C3) (e : Bool) : feat1 c e < 6 := by
  cases c <;> cases e <;> decide

private def matchTri (g : R4) (t0 t1 t2 : C3) (e01 e02 e12 : Bool) : Bool :=
  C3.beq g.c0 t0 && C3.beq g.c1 t1 && C3.beq g.c2 t2 &&
  (g.e01 == e01) && (g.e02 == e02) && (g.e12 == e12)

private def matchPair (g : R4) (t0 t1 : C3) (e01 : Bool) : Bool :=
  C3.beq g.c0 t0 && C3.beq g.c1 t1 && (g.e01 == e01)

private lemma vcol_eq_a {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (u v x : V) :
    vcol G u v x = .a ↔ G.Adj u x := by
  dsimp only [vcol]; by_cases h1 : G.Adj u x <;> by_cases h2 : G.Adj v x <;> simp [h1, h2]

private lemma vcol_eq_b {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (u v : V) (huv : G.Adj u v) (x : V) :
    vcol G u v x = .b ↔ G.Adj v x := by
  dsimp only [vcol]
  by_cases h1 : G.Adj u x
  · have h2 : ¬ G.Adj v x := fun h2 => not_adj_of_common_nbr hTF h1.symm h2.symm huv
    simp [h1, h2]
  · by_cases h2 : G.Adj v x <;> simp [h1, h2]

private lemma vcol_eq_r {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (u v x : V) :
    vcol G u v x = .r ↔ ¬ G.Adj u x ∧ ¬ G.Adj v x := by
  dsimp only [vcol]; by_cases h1 : G.Adj u x <;> by_cases h2 : G.Adj v x <;> simp [h1, h2]

private lemma vcol_ne_r {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (u v x : V) :
    (!C3.beq (vcol G u v x) .r) = true ↔ G.Adj u x ∨ G.Adj v x := by
  simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, C3.beq_eq_true, vcol_eq_r]
  tauto

private lemma sum_vcol_ne_r {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (u v : V) (huv : G.Adj u v) :
    (∑ x : V, if !C3.beq (vcol G u v x) .r then (1 : ℤ) else 0) =
      ((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ) := by
  let Nu : Finset V := Finset.univ.filter (G.Adj u)
  let Nv : Finset V := Finset.univ.filter (G.Adj v)
  have hdisj : Disjoint Nu Nv := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact not_adj_of_common_nbr hTF (Finset.mem_filter.mp h1).2.symm (Finset.mem_filter.mp h2).2.symm huv
  have hfilt : Finset.univ.filter (fun x : V => (!C3.beq (vcol G u v x) .r) = true) = Nu ∪ Nv := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Nu, Nv, vcol_ne_r]
  rw [sum_ite_int_eq_card, hfilt, Finset.card_union_of_disjoint hdisj, Nat.cast_add,
      ncard_neighborSet_eq_card_filter G u, ncard_neighborSet_eq_card_filter G v]

-- 1. term_he_c
private def term_he_c (c : ℤ) (t0 t1 t2 : C3) (e01 e02 e12 : Bool) (g : R4) : ℤ :=
  if matchTri g t0 t1 t2 e01 e02 e12 then (if !C3.beq g.c3 .r then c else -c) else 0

private lemma sum_term_he_c_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (c : ℤ) (hc : 0 ≤ c) (t0 t1 t2 : C3) (e01 e02 e12 : Bool) :
    0 ≤ ∑ f : Fin 4 → V, term_he_c c t0 t1 t2 e01 e02 e12 (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  refine Finset.sum_nonneg fun x0 _ => Finset.sum_nonneg fun x1 _ => Finset.sum_nonneg fun x2 _ => ?_
  by_cases hm : matchTri (mkR4 G u v x0 x1 x2 x0) t0 t1 t2 e01 e02 e12 = true
  · have hsum : (∑ x3 : V, term_he_c c t0 t1 t2 e01 e02 e12 (mkR4 G u v x0 x1 x2 x3)) =
        c * (2 * (((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ)) - (Fintype.card V : ℤ)) := by
      have hrew : ∀ x3 : V, term_he_c c t0 t1 t2 e01 e02 e12 (mkR4 G u v x0 x1 x2 x3) =
          c * (2 * (if !C3.beq (vcol G u v x3) .r then (1 : ℤ) else 0) - 1) := by
        intro x3
        have hm3 : matchTri (mkR4 G u v x0 x1 x2 x3) t0 t1 t2 e01 e02 e12 = true := hm
        dsimp only [term_he_c]
        rw [hm3]; dsimp only [if_true, mkR4]
        by_cases h : (!C3.beq (vcol G u v x3) .r) = true <;> simp [h]
      simp_rw [hrew, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_vcol_ne_r G hTF u v huv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [hsum]
    have hcovz : (Fintype.card V : ℤ) < 2 * (((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ)) := by
      exact_mod_cast hcov
    nlinarith
  · have hzero : ∀ x3 : V, term_he_c c t0 t1 t2 e01 e02 e12 (mkR4 G u v x0 x1 x2 x3) = 0 := by
      intro x3; dsimp only [term_he_c]
      have : matchTri (mkR4 G u v x0 x1 x2 x3) t0 t1 t2 e01 e02 e12 = false := by
        cases h : matchTri (mkR4 G u v x0 x1 x2 x3) t0 t1 t2 e01 e02 e12
        · rfl
        · exact absurd h hm
      simp [this]
    simp [hzero]

-- 2. term_maxedge_c (requires e01 = true)
private def term_maxedge_c (c : ℤ) (t0 t1 t2 : C3) (e02 e12 : Bool) (g : R4) : ℤ :=
  if matchTri g t0 t1 t2 true e02 e12 then
    (if !C3.beq g.c3 .r then c else 0) - (if g.e03 then c else 0) - (if g.e13 then c else 0)
  else 0

private lemma sum_term_maxedge_c_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (u v : V) (huv : G.Adj u v)
    (hmax : ∀ x y : V, G.Adj x y →
      (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
        (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (c : ℤ) (hc : 0 ≤ c) (t0 t1 t2 : C3) (e02 e12 : Bool) :
    0 ≤ ∑ f : Fin 4 → V, term_maxedge_c c t0 t1 t2 e02 e12 (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  refine Finset.sum_nonneg fun x0 _ => Finset.sum_nonneg fun x1 _ => Finset.sum_nonneg fun x2 _ => ?_
  by_cases hm : matchTri (mkR4 G u v x0 x1 x2 x0) t0 t1 t2 true e02 e12 = true
  · have hx01 : G.Adj x0 x1 := by
      simp only [matchTri, mkR4, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
      exact hm.1.1.2
    have hsum : (∑ x3 : V, term_maxedge_c c t0 t1 t2 e02 e12 (mkR4 G u v x0 x1 x2 x3)) =
        c * ((((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ)) -
             (((G.neighborSet x0).ncard : ℤ) + ((G.neighborSet x1).ncard : ℤ))) := by
      have hrew : ∀ x3 : V, term_maxedge_c c t0 t1 t2 e02 e12 (mkR4 G u v x0 x1 x2 x3) =
          c * ((if !C3.beq (vcol G u v x3) .r then (1 : ℤ) else 0) -
               (if G.Adj x0 x3 then 1 else 0) - (if G.Adj x1 x3 then 1 else 0)) := by
        intro x3
        have hm3 : matchTri (mkR4 G u v x0 x1 x2 x3) t0 t1 t2 true e02 e12 = true := hm
        dsimp only [term_maxedge_c]
        rw [hm3]; dsimp only [if_true, mkR4]
        by_cases h1 : (!C3.beq (vcol G u v x3) .r) = true <;>
          by_cases h2 : G.Adj x0 x3 <;> by_cases h3 : G.Adj x1 x3 <;> (simp [h1, h2, h3]; try ring)
      have hd0 : (∑ x3 : V, if G.Adj x0 x3 then (1 : ℤ) else 0) = ((G.neighborSet x0).ncard : ℤ) := by
        rw [ncard_neighborSet_eq_card_filter G x0, sum_ite_int_eq_card]
      have hd1 : (∑ x3 : V, if G.Adj x1 x3 then (1 : ℤ) else 0) = ((G.neighborSet x1).ncard : ℤ) := by
        rw [ncard_neighborSet_eq_card_filter G x1, sum_ite_int_eq_card]
      simp_rw [hrew, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_vcol_ne_r G hTF u v huv, hd0, hd1]
      ring
    rw [hsum]
    have hmz : ((G.neighborSet x0).ncard : ℤ) + ((G.neighborSet x1).ncard : ℤ) ≤
        ((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ) := by exact_mod_cast hmax x0 x1 hx01
    nlinarith
  · have hzero : ∀ x3 : V, term_maxedge_c c t0 t1 t2 e02 e12 (mkR4 G u v x0 x1 x2 x3) = 0 := by
      intro x3; dsimp only [term_maxedge_c]
      have : matchTri (mkR4 G u v x0 x1 x2 x3) t0 t1 t2 true e02 e12 = false := by
        cases h : matchTri (mkR4 G u v x0 x1 x2 x3) t0 t1 t2 true e02 e12
        · rfl
        · exact absurd h hm
      simp [this]
    simp [hzero]

-- 3. term_hcut_c
private def term_hcut_c (c : ℤ) (c0 : C3) (g : R4) : ℤ :=
  if C3.beq g.c0 c0 then
    (if C3.beq g.c2 .a && C3.beq g.c3 .b && g.e23 then (if C3.beq g.c1 .a then -(25 * c) else 25 * c) else 0) -
    (if C3.beq g.c3 .b then c else 0)
  else 0

private lemma sum_term_hcut_c_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (u v : V) (huv : G.Adj u v)
    (hcut_uv : Fintype.card V ^ 2 * (G.neighborSet v).ncard <
      25 * (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard *
        (Fintype.card V - 2 * (G.neighborSet u).ncard))
    (hdu_lt : 2 * (G.neighborSet u).ncard ≤ Fintype.card V)
    (c : ℤ) (hc : 0 ≤ c) (c0 : C3) :
    0 ≤ ∑ f : Fin 4 → V, term_hcut_c c c0 (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  refine Finset.sum_nonneg fun x0 _ => ?_
  by_cases hx0 : C3.beq (vcol G u v x0) c0 = true
  · set n := Fintype.card V
    let Nu : Finset V := Finset.univ.filter (G.Adj u)
    let Nv : Finset V := Finset.univ.filter (G.Adj v)
    have hNu : (G.neighborSet u).ncard = #Nu := ncard_neighborSet_eq_card_filter G u
    have hNv : (G.neighborSet v).ncard = #Nv := ncard_neighborSet_eq_card_filter G v
    have hdisj : Disjoint Nu Nv := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact not_adj_of_common_nbr hTF (Finset.mem_filter.mp h1).2.symm (Finset.mem_filter.mp h2).2.symm huv
    have hNu_ind : ∀ x ∈ Nu, ∀ y ∈ Nu, ¬ G.Adj x y := fun x hx y hy =>
      not_adj_of_common_nbr hTF (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    have hNv_ind : ∀ x ∈ Nv, ∀ y ∈ Nv, ¬ G.Adj x y := fun x hx y hy =>
      not_adj_of_common_nbr hTF (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    have hunion_set : ((Nu ∪ Nv : Finset V) : Set V) = G.neighborSet u ∪ G.neighborSet v := by
      ext x; simp [Nu, Nv, SimpleGraph.mem_neighborSet]
    have he_eq : crossEdges G Nu Nv = (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard := by
      rw [← hunion_set, crossEdges_bipartite_eq_induce G hdisj hNu_ind hNv_ind]
    have hsum1 : (∑ x1 : V, if C3.beq (vcol G u v x1) .a then (-1 : ℤ) else 1) = (n : ℤ) - 2 * (#Nu : ℤ) := by
      have h1 : ∀ x1 : V, (if C3.beq (vcol G u v x1) .a then (-1 : ℤ) else 1) =
          1 - 2 * (if G.Adj u x1 then (1 : ℤ) else 0) := by
        intro x1; by_cases h : G.Adj u x1 <;> simp [C3.beq_eq_true, vcol_eq_a, h]
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, sum_ite_int_eq_card]
      rfl
    have hsum23 : (∑ x2 : V, ∑ x3 : V,
        if C3.beq (vcol G u v x2) .a && C3.beq (vcol G u v x3) .b && decide (G.Adj x2 x3) then (1 : ℤ) else 0) =
        (crossEdges G Nu Nv : ℤ) := by
      rw [crossEdges_eq_sum_ite]; push_cast
      rw [← Finset.sum_subset (Finset.subset_univ Nu)]
      · refine Finset.sum_congr rfl fun x2 hx2 => ?_
        rw [← Finset.sum_subset (Finset.subset_univ Nv)]
        · refine Finset.sum_congr rfl fun x3 hx3 => ?_
          have h2 : G.Adj u x2 := (Finset.mem_filter.mp hx2).2
          have h3 : G.Adj v x3 := (Finset.mem_filter.mp hx3).2
          simp [C3.beq_eq_true, vcol_eq_a, vcol_eq_b G hTF u v huv, h2, h3]
        · intro x3 _ hx3
          have h3 : ¬ G.Adj v x3 := fun h => hx3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [C3.beq_eq_true, vcol_eq_b G hTF u v huv, h3]
      · intro x2 _ hx2
        have h2 : ¬ G.Adj u x2 := fun h => hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        refine Finset.sum_eq_zero fun x3 _ => ?_
        simp [C3.beq_eq_true, vcol_eq_a, h2]
    have hsumB : (∑ x3 : V, if C3.beq (vcol G u v x3) .b then (1 : ℤ) else 0) = (#Nv : ℤ) := by
      have h1 : ∀ x3 : V, (if C3.beq (vcol G u v x3) .b then (1 : ℤ) else 0) =
          if G.Adj v x3 then (1 : ℤ) else 0 := by
        intro x3; by_cases h : G.Adj v x3 <;> simp [C3.beq_eq_true, vcol_eq_b G hTF u v huv, h]
      simp_rw [h1, sum_ite_int_eq_card]; rfl
    have htot : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V, term_hcut_c c c0 (mkR4 G u v x0 x1 x2 x3)) =
        c * (25 * (crossEdges G Nu Nv : ℤ) * ((n : ℤ) - 2 * (#Nu : ℤ)) - (n : ℤ) ^ 2 * (#Nv : ℤ)) := by
      have hrew : ∀ x1 x2 x3 : V, term_hcut_c c c0 (mkR4 G u v x0 x1 x2 x3) =
          (c * 25 * (if C3.beq (vcol G u v x1) .a then (-1 : ℤ) else 1)) *
            (if C3.beq (vcol G u v x2) .a && C3.beq (vcol G u v x3) .b && decide (G.Adj x2 x3) then 1 else 0) -
          c * (if C3.beq (vcol G u v x3) .b then 1 else 0) := by
        intro x1 x2 x3
        dsimp only [term_hcut_c, mkR4]
        rw [hx0]; simp only [↓reduceIte]
        split_ifs <;> ring
      simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum23, ← Finset.sum_mul,
        ← Finset.mul_sum, hsum1, hsumB, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [htot, he_eq, ← hNu, ← hNv]
    have hcutz : (n : ℤ) ^ 2 * ((G.neighborSet v).ncard : ℤ) <
        25 * ((G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard : ℤ) *
          ((n : ℤ) - 2 * ((G.neighborSet u).ncard : ℤ)) := by
      have h1 : ((n ^ 2 * (G.neighborSet v).ncard : ℕ) : ℤ) <
          ((25 * (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard *
            (n - 2 * (G.neighborSet u).ncard) : ℕ) : ℤ) := by exact_mod_cast hcut_uv
      simpa [Nat.cast_sub hdu_lt] using h1
    nlinarith
  · have hzero : ∀ x1 x2 x3 : V, term_hcut_c c c0 (mkR4 G u v x0 x1 x2 x3) = 0 := by
      intro x1 x2 x3; dsimp only [term_hcut_c, mkR4]
      simp [Bool.eq_false_iff.mpr hx0]
    simp [hzero]

-- 4. term_fcut_10R_c
private def term_fcut_10R_c (c : ℤ) (g : R4) : ℤ :=
  (if C3.beq g.c2 .a && C3.beq g.c3 .r && g.e23 && C3.beq g.c0 .r then
    (if C3.beq g.c1 .a then -(200 * c) else 200 * c) else 0) +
  (if C3.beq g.c2 .r && C3.beq g.c3 .r && g.e23 then
    (if C3.beq g.c0 .a then (-1 : ℤ) else 1) * (if C3.beq g.c1 .a then -(50 * c) else 50 * c) else 0) -
  (if C3.beq g.c0 .r && C3.beq g.c1 .r then 8 * c else 0)

private lemma sum_term_fcut_10R_c_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (u v : V) (huv : G.Adj u v) (c : ℤ) (hc : 0 ≤ c) :
    0 ≤ ∑ f : Fin 4 → V, term_fcut_10R_c c (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  set n := Fintype.card V
  let A : Finset V := Finset.univ.filter (G.Adj u)
  let B : Finset V := Finset.univ.filter (G.Adj v)
  let R : Finset V := Finset.univ \ (A ∪ B)
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact not_adj_of_common_nbr hTF (Finset.mem_filter.mp h1).2.symm (Finset.mem_filter.mp h2).2.symm huv
  have hdisjAR : Disjoint A R := Finset.disjoint_of_subset_left Finset.subset_union_left Finset.disjoint_sdiff
  have hA_ind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := fun x hx y hy =>
    not_adj_of_common_nbr hTF (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hA_lt : 2 * #A < n := by
    have := deg_lt_two_fifths_of_alpha G hTF hα u
    rw [ncard_neighborSet_eq_card_filter G u] at this; change 5 * #A < 2 * n at this; omega
  have hB_lt : 2 * #B < n := by
    have := deg_lt_two_fifths_of_alpha G hTF hα v
    rw [ncard_neighborSet_eq_card_filter G v] at this; change 5 * #B < 2 * n at this; omega
  have hcard : #A + #B + #R = n := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A ∪ B))
    rw [Finset.card_univ, Finset.card_union_of_disjoint hdisjAB] at h1
    change #R + (#A + #B) = n at h1; omega
  have hineq := fcut_10R_ineq G hH A R hdisjAR hA_ind hA_lt (by omega)
  have hmemA : ∀ x : V, C3.beq (vcol G u v x) .a = true ↔ x ∈ A := fun x => by
    simp [A, C3.beq_eq_true, vcol_eq_a]
  have hmemR : ∀ x : V, C3.beq (vcol G u v x) .r = true ↔ x ∈ R := fun x => by
    simp [R, A, B, C3.beq_eq_true, vcol_eq_r]
  have hsumA_sign : (∑ x : V, if C3.beq (vcol G u v x) .a then (-1 : ℤ) else 1) = (n : ℤ) - 2 * (#A : ℤ) := by
    have h1 : ∀ x : V, (if C3.beq (vcol G u v x) .a then (-1 : ℤ) else 1) =
        1 - 2 * (if x ∈ A then (1 : ℤ) else 0) := by
      intro x; by_cases h : x ∈ A
      · simp [h, (hmemA x).mpr h]
      · simp [h, Bool.eq_false_iff.mpr (mt (hmemA x).mp h)]
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, sum_ite_mem_int_eq_card]
    rfl
  have hsumR_cnt : (∑ x : V, if C3.beq (vcol G u v x) .r then (1 : ℤ) else 0) = (#R : ℤ) := by
    have h1 : ∀ x : V, (if C3.beq (vcol G u v x) .r then (1 : ℤ) else 0) =
        if x ∈ R then (1 : ℤ) else 0 := by
      intro x; by_cases h : x ∈ R
      · simp [h, (hmemR x).mpr h]
      · simp [h, Bool.eq_false_iff.mpr (mt (hmemR x).mp h)]
    simp_rw [h1, sum_ite_mem_int_eq_card]
  have hsumAR : (∑ x2 : V, ∑ x3 : V,
      if C3.beq (vcol G u v x2) .a && C3.beq (vcol G u v x3) .r && decide (G.Adj x2 x3) then (1 : ℤ) else 0) =
      (crossEdges G A R : ℤ) := by
    rw [crossEdges_eq_sum_ite]; push_cast
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun x2 hx2 => ?_
      rw [← Finset.sum_subset (Finset.subset_univ R)]
      · refine Finset.sum_congr rfl fun x3 hx3 => ?_
        simp [(hmemA x2).mpr hx2, (hmemR x3).mpr hx3]
      · intro x3 _ hx3; simp [Bool.eq_false_iff.mpr (mt (hmemR x3).mp hx3)]
    · intro x2 _ hx2
      refine Finset.sum_eq_zero fun x3 _ => ?_
      simp [Bool.eq_false_iff.mpr (mt (hmemA x2).mp hx2)]
  have hsumRR : (∑ x2 : V, ∑ x3 : V,
      if C3.beq (vcol G u v x2) .r && C3.beq (vcol G u v x3) .r && decide (G.Adj x2 x3) then (1 : ℤ) else 0) =
      (crossEdges G R R : ℤ) := by
    rw [crossEdges_eq_sum_ite]; push_cast
    rw [← Finset.sum_subset (Finset.subset_univ R)]
    · refine Finset.sum_congr rfl fun x2 hx2 => ?_
      rw [← Finset.sum_subset (Finset.subset_univ R)]
      · refine Finset.sum_congr rfl fun x3 hx3 => ?_
        simp [(hmemR x2).mpr hx2, (hmemR x3).mpr hx3]
      · intro x3 _ hx3; simp [Bool.eq_false_iff.mpr (mt (hmemR x3).mp hx3)]
    · intro x2 _ hx2
      refine Finset.sum_eq_zero fun x3 _ => ?_
      simp [Bool.eq_false_iff.mpr (mt (hmemR x2).mp hx2)]
  have htot : (∑ x0 : V, ∑ x1 : V, ∑ x2 : V, ∑ x3 : V, term_fcut_10R_c c (mkR4 G u v x0 x1 x2 x3)) =
      c * (200 * (crossEdges G A R : ℤ) * (#R : ℤ) * ((n : ℤ) - 2 * (#A : ℤ)) +
           50 * (crossEdges G R R : ℤ) * ((n : ℤ) - 2 * (#A : ℤ)) ^ 2 -
           8 * (#R : ℤ) ^ 2 * (n : ℤ) ^ 2) := by
    have hrew : ∀ x0 x1 x2 x3 : V, term_fcut_10R_c c (mkR4 G u v x0 x1 x2 x3) =
        ((200 * c) * (if C3.beq (vcol G u v x0) .r then (1 : ℤ) else 0) *
          (if C3.beq (vcol G u v x1) .a then (-1 : ℤ) else 1)) *
          (if C3.beq (vcol G u v x2) .a && C3.beq (vcol G u v x3) .r && decide (G.Adj x2 x3) then 1 else 0) +
        ((50 * c) * (if C3.beq (vcol G u v x0) .a then (-1 : ℤ) else 1) *
          (if C3.beq (vcol G u v x1) .a then (-1 : ℤ) else 1)) *
          (if C3.beq (vcol G u v x2) .r && C3.beq (vcol G u v x3) .r && decide (G.Adj x2 x3) then 1 else 0) -
        ((8 * c) * (if C3.beq (vcol G u v x0) .r then (1 : ℤ) else 0) *
          (if C3.beq (vcol G u v x1) .r then (1 : ℤ) else 0)) := by
      intro x0 x1 x2 x3; dsimp only [term_fcut_10R_c, mkR4]
      rw [ite_and_sign_int (200 * c), ite_sign_mul_sign_int (50 * c), ite_and_mul_int (8 * c)]
    simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsumAR, hsumRR, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.sum_mul, ← Finset.mul_sum, hsumA_sign, hsumR_cnt,
      ← Finset.sum_mul, ← Finset.mul_sum, hsumA_sign, hsumR_cnt]
    ring
  rw [htot]
  nlinarith

-- 5. term_fcut_xR1_A_c
private def term_fcut_xR1_A_c (c : ℤ) (c0 : C3) (g : R4) : ℤ :=
  if C3.beq g.c0 c0 then
    (if C3.beq g.c2 .a && C3.beq g.c3 .r && g.e23 then (if !C3.beq g.c1 .r then 50 * c else -(50 * c)) else 0) +
    (if C3.beq g.c2 .r && C3.beq g.c3 .r && g.e23 && C3.beq g.c1 .a then 50 * c else 0) -
    (if C3.beq g.c1 .a then 2 * c else 0)
  else 0

private lemma sum_term_fcut_xR1_A_c_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (c : ℤ) (hc : 0 ≤ c) (c0 : C3) :
    0 ≤ ∑ f : Fin 4 → V, term_fcut_xR1_A_c c c0 (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  set n := Fintype.card V
  let A : Finset V := Finset.univ.filter (G.Adj u)
  let B : Finset V := Finset.univ.filter (G.Adj v)
  let R : Finset V := Finset.univ \ (A ∪ B)
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact not_adj_of_common_nbr hTF (Finset.mem_filter.mp h1).2.symm (Finset.mem_filter.mp h2).2.symm huv
  have hdisjAR : Disjoint A R := Finset.disjoint_of_subset_left Finset.subset_union_left Finset.disjoint_sdiff
  have hA_ind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := fun x hx y hy =>
    not_adj_of_common_nbr hTF (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hB_lt : 2 * #B < n := by
    have := deg_lt_two_fifths_of_alpha G hTF hα v
    rw [ncard_neighborSet_eq_card_filter G v] at this; change 5 * #B < 2 * n at this; omega
  have hcard : #A + #B + #R = n := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A ∪ B))
    rw [Finset.card_univ, Finset.card_union_of_disjoint hdisjAB] at h1
    change #R + (#A + #B) = n at h1; omega
  have hR_lt : 2 * #R < n := by
    rw [ncard_neighborSet_eq_card_filter G u, ncard_neighborSet_eq_card_filter G v] at hcov
    change n < 2 * (#A + #B) at hcov; omega
  have hineq := indep_bipartite_cut_R1 G hH A R hdisjAR hA_ind hR_lt (by omega)
  have hmemA : ∀ x : V, C3.beq (vcol G u v x) .a = true ↔ x ∈ A := fun x => by
    simp [A, C3.beq_eq_true, vcol_eq_a]
  have hmemR : ∀ x : V, C3.beq (vcol G u v x) .r = true ↔ x ∈ R := fun x => by
    simp [R, A, B, C3.beq_eq_true, vcol_eq_r]
  have hsumA_cnt : (∑ x : V, if C3.beq (vcol G u v x) .a then (1 : ℤ) else 0) = (#A : ℤ) := by
    have h1 : ∀ x : V, (if C3.beq (vcol G u v x) .a then (1 : ℤ) else 0) =
        if x ∈ A then (1 : ℤ) else 0 := by
      intro x; by_cases h : x ∈ A
      · simp [h, (hmemA x).mpr h]
      · simp [h, Bool.eq_false_iff.mpr (mt (hmemA x).mp h)]
    simp_rw [h1, sum_ite_mem_int_eq_card]
  have hsumR_sign : (∑ x : V, if !C3.beq (vcol G u v x) .r then (1 : ℤ) else -1) = (n : ℤ) - 2 * (#R : ℤ) := by
    have h1 : ∀ x : V, (if !C3.beq (vcol G u v x) .r then (1 : ℤ) else -1) =
        1 - 2 * (if x ∈ R then (1 : ℤ) else 0) := by
      intro x; by_cases h : x ∈ R
      · simp [h, (hmemR x).mpr h]
      · simp [h, Bool.eq_false_iff.mpr (mt (hmemR x).mp h)]
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, sum_ite_mem_int_eq_card]
    rfl
  have hsumAR : (∑ x2 : V, ∑ x3 : V,
      if C3.beq (vcol G u v x2) .a && C3.beq (vcol G u v x3) .r && decide (G.Adj x2 x3) then (1 : ℤ) else 0) =
      (crossEdges G A R : ℤ) := by
    rw [crossEdges_eq_sum_ite]; push_cast
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun x2 hx2 => ?_
      rw [← Finset.sum_subset (Finset.subset_univ R)]
      · refine Finset.sum_congr rfl fun x3 hx3 => ?_
        simp [(hmemA x2).mpr hx2, (hmemR x3).mpr hx3]
      · intro x3 _ hx3; simp [Bool.eq_false_iff.mpr (mt (hmemR x3).mp hx3)]
    · intro x2 _ hx2
      refine Finset.sum_eq_zero fun x3 _ => ?_
      simp [Bool.eq_false_iff.mpr (mt (hmemA x2).mp hx2)]
  have hsumRR : (∑ x2 : V, ∑ x3 : V,
      if C3.beq (vcol G u v x2) .r && C3.beq (vcol G u v x3) .r && decide (G.Adj x2 x3) then (1 : ℤ) else 0) =
      (crossEdges G R R : ℤ) := by
    rw [crossEdges_eq_sum_ite]; push_cast
    rw [← Finset.sum_subset (Finset.subset_univ R)]
    · refine Finset.sum_congr rfl fun x2 hx2 => ?_
      rw [← Finset.sum_subset (Finset.subset_univ R)]
      · refine Finset.sum_congr rfl fun x3 hx3 => ?_
        simp [(hmemR x2).mpr hx2, (hmemR x3).mpr hx3]
      · intro x3 _ hx3; simp [Bool.eq_false_iff.mpr (mt (hmemR x3).mp hx3)]
    · intro x2 _ hx2
      refine Finset.sum_eq_zero fun x3 _ => ?_
      simp [Bool.eq_false_iff.mpr (mt (hmemR x2).mp hx2)]
  refine Finset.sum_nonneg fun x0 _ => ?_
  by_cases hx0 : C3.beq (vcol G u v x0) c0 = true
  · have htot : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V, term_fcut_xR1_A_c c c0 (mkR4 G u v x0 x1 x2 x3)) =
        c * (50 * (crossEdges G A R : ℤ) * ((n : ℤ) - 2 * (#R : ℤ)) +
             50 * (crossEdges G R R : ℤ) * (#A : ℤ) -
             2 * (#A : ℤ) * (n : ℤ) ^ 2) := by
      have hrew : ∀ x1 x2 x3 : V, term_fcut_xR1_A_c c c0 (mkR4 G u v x0 x1 x2 x3) =
          (50 * c * (if !C3.beq (vcol G u v x1) .r then (1 : ℤ) else -1)) *
            (if C3.beq (vcol G u v x2) .a && C3.beq (vcol G u v x3) .r && decide (G.Adj x2 x3) then 1 else 0) +
          (50 * c * (if C3.beq (vcol G u v x1) .a then (1 : ℤ) else 0)) *
            (if C3.beq (vcol G u v x2) .r && C3.beq (vcol G u v x3) .r && decide (G.Adj x2 x3) then 1 else 0) -
          2 * c * (if C3.beq (vcol G u v x1) .a then (1 : ℤ) else 0) := by
        intro x1 x2 x3; dsimp only [term_fcut_xR1_A_c, mkR4]
        rw [hx0]; simp only [↓reduceIte]
        rw [ite_sign_pos_int (50 * c), ite_and_right_int (50 * c)]
        have h3 : ∀ b : Bool, (if b then 2 * c else 0) = 2 * c * (if b then (1 : ℤ) else 0) :=
          fun b => by cases b <;> simp
        rw [h3]
      simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hsumAR, hsumRR, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.mul_sum, hsumR_sign, hsumA_cnt]
      ring
    rw [htot]; nlinarith
  · have hzero : ∀ x1 x2 x3 : V, term_fcut_xR1_A_c c c0 (mkR4 G u v x0 x1 x2 x3) = 0 := by
      intro x1 x2 x3; dsimp only [term_fcut_xR1_A_c, mkR4]
      simp [Bool.eq_false_iff.mpr hx0]
    simp [hzero]

-- 6. term_fcut_ARx_c (requires c0 != .b)
private def term_fcut_ARx_c (c : ℤ) (c0 : C3) (g : R4) : ℤ :=
  if C3.beq g.c0 c0 then
    (if (C3.beq g.c2 .a && !g.e02) && (C3.beq g.c3 .r && !g.e03) && g.e23 then
      (if C3.beq g.c1 .r && !g.e01 then -(50 * c) else 50 * c) else 0) +
    (if ((C3.beq g.c2 .r && !g.e02) && (C3.beq g.c3 .r && !g.e03) && g.e23) && (C3.beq g.c1 .a && !g.e01) then
      50 * c else 0) -
    (if C3.beq g.c1 .a && !g.e01 then 2 * c else 0)
  else 0

private lemma sum_term_fcut_ARx_c_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hB : ∀ u w : V, ¬ G.Adj u w →
      2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (c : ℤ) (hc : 0 ≤ c) (c0 : C3) (hc0 : c0 ≠ .b) :
    0 ≤ ∑ f : Fin 4 → V, term_fcut_ARx_c c c0 (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  set n := Fintype.card V
  refine Finset.sum_nonneg fun x0 _ => ?_
  by_cases hx0 : C3.beq (vcol G u v x0) c0 = true
  · have hnvx0 : ¬ G.Adj v x0 := by
      have h1 : vcol G u v x0 = c0 := (C3.beq_eq_true _ _).mp hx0
      intro h2
      have h3 : vcol G u v x0 = .b := (vcol_eq_b G hTF u v huv x0).mpr h2
      exact hc0 (h1.symm.trans h3)
    let A' : Finset V := Finset.univ.filter (fun x => G.Adj u x ∧ ¬ G.Adj x0 x)
    let R' : Finset V := Finset.univ.filter (fun x => ¬ G.Adj u x ∧ ¬ G.Adj v x ∧ ¬ G.Adj x0 x)
    have hdisj : Disjoint A' R' := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
    have hA'_ind : ∀ x ∈ A', ∀ y ∈ A', ¬ G.Adj x y := fun x hx y hy =>
      not_adj_of_common_nbr hTF (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hy).2.1
    have hR'_lt : 2 * #R' < n := by
      let Nu : Finset V := Finset.univ.filter (G.Adj u)
      let Nv : Finset V := Finset.univ.filter (G.Adj v)
      have hdisj_uv : Disjoint Nu Nv := by
        rw [Finset.disjoint_left]; intro x h1 h2
        exact not_adj_of_common_nbr hTF (Finset.mem_filter.mp h1).2.symm (Finset.mem_filter.mp h2).2.symm huv
      have hsub : R' ⊆ Finset.univ \ (Nu ∪ Nv) := by
        intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        simp [Nu, Nv, hx'.1, hx'.2.1]
      have hcard := Finset.card_le_card hsub
      have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Nu ∪ Nv))
      rw [Finset.card_univ, Finset.card_union_of_disjoint hdisj_uv] at hsdiff
      rw [ncard_neighborSet_eq_card_filter G u, ncard_neighborSet_eq_card_filter G v] at hcov
      change n < 2 * (#Nu + #Nv) at hcov
      change #(Finset.univ \ (Nu ∪ Nv)) + (#Nu + #Nv) = n at hsdiff
      omega
    have hcov' : n ≤ 2 * (#A' + #R') := by
      let U : Finset V := Finset.univ.filter (fun x => G.Adj v x ∨ G.Adj x0 x)
      have hU_set : (U : Set V) = G.neighborSet v ∪ G.neighborSet x0 := by
        ext x; simp [U, SimpleGraph.mem_neighborSet]
      have h2U : 2 * #U < n := by
        have := hB v x0 hnvx0
        rwa [← hU_set, Set.ncard_coe_finset] at this
      have hunion : A' ∪ R' = Finset.univ \ U := by
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_filter, A', R', U, not_or]
        constructor
        · rintro (⟨hux, hnx0⟩ | ⟨_, hnv, hnx0⟩)
          · exact ⟨fun hvx => not_adj_of_common_nbr hTF hux.symm hvx.symm huv, hnx0⟩
          · exact ⟨hnv, hnx0⟩
        · rintro ⟨hnv, hnx0⟩
          by_cases hux : G.Adj u x
          · left; exact ⟨hux, hnx0⟩
          · right; exact ⟨hux, hnv, hnx0⟩
      have hcard : #A' + #R' + #U = n := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
        rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_univ] at h1
        exact h1
      omega
    have hineq := indep_bipartite_cut_R1 G hH A' R' hdisj hA'_ind hR'_lt hcov'
    have hmemA' : ∀ x : V, (C3.beq (vcol G u v x) .a && !decide (G.Adj x0 x)) = true ↔ x ∈ A' := fun x => by
      simp [A', C3.beq_eq_true, vcol_eq_a]
    have hmemR' : ∀ x : V, (C3.beq (vcol G u v x) .r && !decide (G.Adj x0 x)) = true ↔ x ∈ R' := fun x => by
      simp [R', C3.beq_eq_true, vcol_eq_r, and_assoc]
    have hsumA'_cnt : (∑ x : V, if C3.beq (vcol G u v x) .a && !decide (G.Adj x0 x) then (1 : ℤ) else 0) = (#A' : ℤ) := by
      have h1 : ∀ x : V, (if C3.beq (vcol G u v x) .a && !decide (G.Adj x0 x) then (1 : ℤ) else 0) =
          if x ∈ A' then (1 : ℤ) else 0 := by
        intro x; by_cases h : x ∈ A'
        · simp [h, (hmemA' x).mpr h]
        · simp [h, Bool.eq_false_iff.mpr (mt (hmemA' x).mp h)]
      simp_rw [h1, sum_ite_mem_int_eq_card]
    have hsumR'_sign : (∑ x : V, if C3.beq (vcol G u v x) .r && !decide (G.Adj x0 x) then (-1 : ℤ) else 1) =
        (n : ℤ) - 2 * (#R' : ℤ) := by
      have h1 : ∀ x : V, (if C3.beq (vcol G u v x) .r && !decide (G.Adj x0 x) then (-1 : ℤ) else 1) =
          1 - 2 * (if x ∈ R' then (1 : ℤ) else 0) := by
        intro x; by_cases h : x ∈ R'
        · simp [h, (hmemR' x).mpr h]
        · simp [h, Bool.eq_false_iff.mpr (mt (hmemR' x).mp h)]
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, sum_ite_mem_int_eq_card]
      rfl
    have hsumAR' : (∑ x2 : V, ∑ x3 : V,
        if (C3.beq (vcol G u v x2) .a && !decide (G.Adj x0 x2)) &&
           (C3.beq (vcol G u v x3) .r && !decide (G.Adj x0 x3)) && decide (G.Adj x2 x3)
        then (1 : ℤ) else 0) = (crossEdges G A' R' : ℤ) := by
      rw [crossEdges_eq_sum_ite]; push_cast
      rw [← Finset.sum_subset (Finset.subset_univ A')]
      · refine Finset.sum_congr rfl fun x2 hx2 => ?_
        rw [← Finset.sum_subset (Finset.subset_univ R')]
        · refine Finset.sum_congr rfl fun x3 hx3 => ?_
          simp [(hmemA' x2).mpr hx2, (hmemR' x3).mpr hx3]
        · intro x3 _ hx3; simp [Bool.eq_false_iff.mpr (mt (hmemR' x3).mp hx3)]
      · intro x2 _ hx2
        refine Finset.sum_eq_zero fun x3 _ => ?_
        simp [Bool.eq_false_iff.mpr (mt (hmemA' x2).mp hx2)]
    have hsumRR' : (∑ x2 : V, ∑ x3 : V,
        if (C3.beq (vcol G u v x2) .r && !decide (G.Adj x0 x2)) &&
           (C3.beq (vcol G u v x3) .r && !decide (G.Adj x0 x3)) && decide (G.Adj x2 x3)
        then (1 : ℤ) else 0) = (crossEdges G R' R' : ℤ) := by
      rw [crossEdges_eq_sum_ite]; push_cast
      rw [← Finset.sum_subset (Finset.subset_univ R')]
      · refine Finset.sum_congr rfl fun x2 hx2 => ?_
        rw [← Finset.sum_subset (Finset.subset_univ R')]
        · refine Finset.sum_congr rfl fun x3 hx3 => ?_
          simp [(hmemR' x2).mpr hx2, (hmemR' x3).mpr hx3]
        · intro x3 _ hx3; simp [Bool.eq_false_iff.mpr (mt (hmemR' x3).mp hx3)]
      · intro x2 _ hx2
        refine Finset.sum_eq_zero fun x3 _ => ?_
        simp [Bool.eq_false_iff.mpr (mt (hmemR' x2).mp hx2)]
    have htot : (∑ x1 : V, ∑ x2 : V, ∑ x3 : V, term_fcut_ARx_c c c0 (mkR4 G u v x0 x1 x2 x3)) =
        c * (50 * (crossEdges G A' R' : ℤ) * ((n : ℤ) - 2 * (#R' : ℤ)) +
             50 * (crossEdges G R' R' : ℤ) * (#A' : ℤ) -
             2 * (#A' : ℤ) * (n : ℤ) ^ 2) := by
      have hrew : ∀ x1 x2 x3 : V, term_fcut_ARx_c c c0 (mkR4 G u v x0 x1 x2 x3) =
          (50 * c * (if C3.beq (vcol G u v x1) .r && !decide (G.Adj x0 x1) then (-1 : ℤ) else 1)) *
            (if (C3.beq (vcol G u v x2) .a && !decide (G.Adj x0 x2)) &&
                (C3.beq (vcol G u v x3) .r && !decide (G.Adj x0 x3)) && decide (G.Adj x2 x3)
             then 1 else 0) +
          (50 * c * (if C3.beq (vcol G u v x1) .a && !decide (G.Adj x0 x1) then (1 : ℤ) else 0)) *
            (if (C3.beq (vcol G u v x2) .r && !decide (G.Adj x0 x2)) &&
                (C3.beq (vcol G u v x3) .r && !decide (G.Adj x0 x3)) && decide (G.Adj x2 x3)
             then 1 else 0) -
          2 * c * (if C3.beq (vcol G u v x1) .a && !decide (G.Adj x0 x1) then (1 : ℤ) else 0) := by
        intro x1 x2 x3; dsimp only [term_fcut_ARx_c, mkR4]
        rw [hx0]; simp only [↓reduceIte]
        rw [ite_sign_neg_int (50 * c), ite_and_right_int (50 * c)]
        have h3 : ∀ b : Bool, (if b then 2 * c else 0) = 2 * c * (if b then (1 : ℤ) else 0) :=
          fun b => by cases b <;> simp
        rw [h3]
      simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hsumAR', hsumRR', ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.mul_sum, hsumR'_sign, hsumA'_cnt]
      ring
    rw [htot]; nlinarith
  · have hzero : ∀ x1 x2 x3 : V, term_fcut_ARx_c c c0 (mkR4 G u v x0 x1 x2 x3) = 0 := by
      intro x1 x2 x3; dsimp only [term_fcut_ARx_c, mkR4]
      simp [Bool.eq_false_iff.mpr hx0]
    simp [hzero]

-- 7. term_cb3_012_c
private def term_cb3_012_c (c : ℤ) (t0 t1 t2 : C3) (g : R4) : ℤ :=
  if matchTri g t0 t1 t2 false false false then (if g.e03 || g.e13 || g.e23 then -c else c) else 0

private lemma sum_term_cb3_012_c_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (u v : V) (c : ℤ) (hc : 0 ≤ c) (t0 t1 t2 : C3) :
    0 ≤ ∑ f : Fin 4 → V, term_cb3_012_c c t0 t1 t2 (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  refine Finset.sum_nonneg fun x0 _ => Finset.sum_nonneg fun x1 _ => Finset.sum_nonneg fun x2 _ => ?_
  by_cases hm : matchTri (mkR4 G u v x0 x1 x2 x0) t0 t1 t2 false false false = true
  · have hna : ¬ G.Adj x0 x1 ∧ ¬ G.Adj x0 x2 ∧ ¬ G.Adj x1 x2 := by
      simp only [matchTri, mkR4, Bool.and_eq_true, beq_iff_eq, decide_eq_false_iff_not] at hm
      exact ⟨hm.1.1.2, hm.1.2, hm.2⟩
    let U : Finset V := Finset.univ.filter (fun x => G.Adj x0 x ∨ G.Adj x1 x ∨ G.Adj x2 x)
    have hU_set : (U : Set V) = G.neighborSet x0 ∪ G.neighborSet x1 ∪ G.neighborSet x2 := by
      ext x; simp [U, SimpleGraph.mem_neighborSet, or_assoc]
    have h2U : 2 * #U < Fintype.card V := by
      have := hB3 x0 x1 x2 hna.1 hna.2.1 hna.2.2
      rwa [← hU_set, Set.ncard_coe_finset] at this
    have hsum : (∑ x3 : V, term_cb3_012_c c t0 t1 t2 (mkR4 G u v x0 x1 x2 x3)) =
        c * ((Fintype.card V : ℤ) - 2 * (#U : ℤ)) := by
      have hrew : ∀ x3 : V, term_cb3_012_c c t0 t1 t2 (mkR4 G u v x0 x1 x2 x3) =
          c * (1 - 2 * (if x3 ∈ U then (1 : ℤ) else 0)) := by
        intro x3
        have hm3 : matchTri (mkR4 G u v x0 x1 x2 x3) t0 t1 t2 false false false = true := hm
        dsimp only [term_cb3_012_c]; rw [hm3]; dsimp only [if_true, mkR4]
        have hmem : (decide (G.Adj x0 x3) || decide (G.Adj x1 x3) || decide (G.Adj x2 x3)) = true ↔ x3 ∈ U := by
          simp [U, or_assoc]
        by_cases h : x3 ∈ U
        · simp [h, hmem.mpr h]
        · simp [h, Bool.eq_false_iff.mpr (mt hmem.mp h)]
      simp_rw [hrew, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sum_ite_mem_int_eq_card]
    rw [hsum]
    have h2Uz : 2 * (#U : ℤ) < (Fintype.card V : ℤ) := by exact_mod_cast h2U
    nlinarith
  · have hzero : ∀ x3 : V, term_cb3_012_c c t0 t1 t2 (mkR4 G u v x0 x1 x2 x3) = 0 := by
      intro x3; dsimp only [term_cb3_012_c]
      have : matchTri (mkR4 G u v x0 x1 x2 x3) t0 t1 t2 false false false = false := by
        cases h : matchTri (mkR4 G u v x0 x1 x2 x3) t0 t1 t2 false false false
        · rfl
        · exact absurd h hm
      simp [this]
    simp [hzero]

-- 8. term_cb3_v01_c (requires t0 != .b, t1 != .b)
private def term_cb3_v01_c (c : ℤ) (t0 t1 t2 : C3) (e02 e12 : Bool) (g : R4) : ℤ :=
  if matchTri g t0 t1 t2 false e02 e12 then (if C3.beq g.c3 .b || g.e03 || g.e13 then -c else c) else 0

private lemma sum_term_cb3_v01_c_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (u v : V) (huv : G.Adj u v) (c : ℤ) (hc : 0 ≤ c) (t0 t1 t2 : C3)
    (ht0 : t0 ≠ .b) (ht1 : t1 ≠ .b) (e02 e12 : Bool) :
    0 ≤ ∑ f : Fin 4 → V, term_cb3_v01_c c t0 t1 t2 e02 e12 (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  refine Finset.sum_nonneg fun x0 _ => Finset.sum_nonneg fun x1 _ => Finset.sum_nonneg fun x2 _ => ?_
  by_cases hm : matchTri (mkR4 G u v x0 x1 x2 x0) t0 t1 t2 false e02 e12 = true
  · have hhm : vcol G u v x0 = t0 ∧ vcol G u v x1 = t1 ∧ ¬ G.Adj x0 x1 := by
      simp only [matchTri, mkR4, Bool.and_eq_true, C3.beq_eq_true, beq_iff_eq, decide_eq_false_iff_not] at hm
      exact ⟨hm.1.1.1.1.1, hm.1.1.1.1.2, hm.1.1.2⟩
    have hnv0 : ¬ G.Adj v x0 := fun h => ht0 (hhm.1.symm.trans ((vcol_eq_b G hTF u v huv x0).mpr h))
    have hnv1 : ¬ G.Adj v x1 := fun h => ht1 (hhm.2.1.symm.trans ((vcol_eq_b G hTF u v huv x1).mpr h))
    let U : Finset V := Finset.univ.filter (fun x => G.Adj v x ∨ G.Adj x0 x ∨ G.Adj x1 x)
    have hU_set : (U : Set V) = G.neighborSet v ∪ G.neighborSet x0 ∪ G.neighborSet x1 := by
      ext x; simp [U, SimpleGraph.mem_neighborSet, or_assoc]
    have h2U : 2 * #U < Fintype.card V := by
      have := hB3 v x0 x1 hnv0 hnv1 hhm.2.2
      rwa [← hU_set, Set.ncard_coe_finset] at this
    have hsum : (∑ x3 : V, term_cb3_v01_c c t0 t1 t2 e02 e12 (mkR4 G u v x0 x1 x2 x3)) =
        c * ((Fintype.card V : ℤ) - 2 * (#U : ℤ)) := by
      have hrew : ∀ x3 : V, term_cb3_v01_c c t0 t1 t2 e02 e12 (mkR4 G u v x0 x1 x2 x3) =
          c * (1 - 2 * (if x3 ∈ U then (1 : ℤ) else 0)) := by
        intro x3
        have hm3 : matchTri (mkR4 G u v x0 x1 x2 x3) t0 t1 t2 false e02 e12 = true := hm
        dsimp only [term_cb3_v01_c]; rw [hm3]; dsimp only [if_true, mkR4]
        have hmem : (C3.beq (vcol G u v x3) .b || decide (G.Adj x0 x3) || decide (G.Adj x1 x3)) = true ↔ x3 ∈ U := by
          simp [U, C3.beq_eq_true, vcol_eq_b G hTF u v huv, or_assoc]
        by_cases h : x3 ∈ U
        · simp [h, hmem.mpr h]
        · simp [h, Bool.eq_false_iff.mpr (mt hmem.mp h)]
      simp_rw [hrew, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sum_ite_mem_int_eq_card]
    rw [hsum]
    have h2Uz : 2 * (#U : ℤ) < (Fintype.card V : ℤ) := by exact_mod_cast h2U
    nlinarith
  · have hzero : ∀ x3 : V, term_cb3_v01_c c t0 t1 t2 e02 e12 (mkR4 G u v x0 x1 x2 x3) = 0 := by
      intro x3; dsimp only [term_cb3_v01_c]
      have : matchTri (mkR4 G u v x0 x1 x2 x3) t0 t1 t2 false e02 e12 = false := by
        cases h : matchTri (mkR4 G u v x0 x1 x2 x3) t0 t1 t2 false e02 e12
        · rfl
        · exact absurd h hm
      simp [this]
    simp [hzero]

-- 9. term_R01_c
private def term_R01_c (c : ℤ) (t0 t1 : C3) (g : R4) : ℤ :=
  if matchPair g t0 t1 false && !g.e02 && !g.e03 && !g.e12 && !g.e13 then
    (if g.e23 then 21 * c else -(4 * c))
  else 0

private lemma sum_term_R01_c_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hB : ∀ u w : V, ¬ G.Adj u w →
      2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (hcomp_lb : ∀ U : Set V, 2 * U.ncard ≤ Fintype.card V →
      2 * (Fintype.card V - U.ncard) ^ 2 < 25 * (G.induce (Set.univ \ U)).edgeSet.ncard)
    (u v : V) (c : ℤ) (hc : 0 ≤ c) (t0 t1 : C3) :
    0 ≤ ∑ f : Fin 4 → V, term_R01_c c t0 t1 (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  refine Finset.sum_nonneg fun x0 _ => Finset.sum_nonneg fun x1 _ => ?_
  by_cases hm : matchPair (mkR4 G u v x0 x1 x0 x0) t0 t1 false = true
  · have hna : ¬ G.Adj x0 x1 := by
      simp only [matchPair, mkR4, Bool.and_eq_true, beq_iff_eq, decide_eq_false_iff_not] at hm
      exact hm.2
    let U : Set V := G.neighborSet x0 ∪ G.neighborSet x1
    let Wf : Finset V := Finset.univ.filter (fun x => ¬ G.Adj x0 x ∧ ¬ G.Adj x1 x)
    have hWf_set : (Wf : Set V) = Set.univ \ U := by
      ext x; simp [Wf, U, SimpleGraph.mem_neighborSet, not_or]
    have h2U : 2 * U.ncard ≤ Fintype.card V := le_of_lt (hB x0 x1 hna)
    have hcomp := hcomp_lb U h2U
    have hcardWf : #Wf = Fintype.card V - U.ncard := by
      let Uf : Finset V := Finset.univ.filter (fun x => G.Adj x0 x ∨ G.Adj x1 x)
      have hUf_set : (Uf : Set V) = U := by ext x; simp [Uf, U, SimpleGraph.mem_neighborSet]
      have hUcard : U.ncard = #Uf := by rw [← hUf_set, Set.ncard_coe_finset]
      have hdisj : Disjoint Uf Wf := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        tauto
      have hunion : Uf ∪ Wf = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Uf, Wf]; tauto
      have hsumc := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ] at hsumc
      omega
    have hcrossWf : 2 * (G.induce (Set.univ \ U)).edgeSet.ncard = crossEdges G Wf Wf := by
      rw [← hWf_set, crossEdges_self_eq_two_mul_induce]
    have hsum : (∑ x2 : V, ∑ x3 : V, term_R01_c c t0 t1 (mkR4 G u v x0 x1 x2 x3)) =
        c * (25 * (crossEdges G Wf Wf : ℤ) - 4 * (#Wf : ℤ) ^ 2) := by
      rw [← Finset.sum_subset (Finset.subset_univ Wf)]
      · have h1 : ∀ x2 ∈ Wf, (∑ x3 : V, term_R01_c c t0 t1 (mkR4 G u v x0 x1 x2 x3)) =
            ∑ x3 ∈ Wf, (c * (25 * (if G.Adj x2 x3 then (1 : ℤ) else 0) - 4)) := by
          intro x2 hx2
          rw [← Finset.sum_subset (Finset.subset_univ Wf)]
          · refine Finset.sum_congr rfl fun x3 hx3 => ?_
            have h2 := (Finset.mem_filter.mp hx2).2
            have h3 := (Finset.mem_filter.mp hx3).2
            have hm' : matchPair (mkR4 G u v x0 x1 x2 x3) t0 t1 false = true := hm
            dsimp only [term_R01_c]; rw [hm']
            simp only [mkR4, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_false_iff_not, h2.1, h2.2, h3.1, h3.2, not_false_eq_true,
              and_self, ↓reduceIte, decide_eq_true_eq]
            split_ifs <;> ring
          · intro x3 _ hx3
            have hm' : matchPair (mkR4 G u v x0 x1 x2 x3) t0 t1 false = true := hm
            dsimp only [term_R01_c]; rw [hm']
            have h3 : ¬ (¬ G.Adj x0 x3 ∧ ¬ G.Adj x1 x3) := fun h => hx3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hfalse : (!decide (G.Adj x0 x2) && !decide (G.Adj x0 x3) && !decide (G.Adj x1 x2) && !decide (G.Adj x1 x3)) = false := by
              by_cases a : G.Adj x0 x3 <;> by_cases b : G.Adj x1 x3 <;> simp_all
            simp [mkR4, hfalse]
        rw [Finset.sum_congr rfl h1]
        simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]
        rw [crossEdges_eq_sum_ite]; push_cast; ring
      · intro x2 _ hx2
        refine Finset.sum_eq_zero fun x3 _ => ?_
        have hm' : matchPair (mkR4 G u v x0 x1 x2 x3) t0 t1 false = true := hm
        dsimp only [term_R01_c]; rw [hm']
        have h2 : ¬ (¬ G.Adj x0 x2 ∧ ¬ G.Adj x1 x2) := fun h => hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hfalse : (!decide (G.Adj x0 x2) && !decide (G.Adj x0 x3) && !decide (G.Adj x1 x2) && !decide (G.Adj x1 x3)) = false := by
          by_cases a : G.Adj x0 x2 <;> by_cases b : G.Adj x1 x2 <;> simp_all
        simp [mkR4, hfalse]
    rw [hsum]
    rw [← hcardWf] at hcomp
    have hcompz : 4 * (#Wf : ℤ) ^ 2 < 25 * (crossEdges G Wf Wf : ℤ) := by
      exact_mod_cast (show 4 * #Wf ^ 2 < 25 * crossEdges G Wf Wf by omega)
    nlinarith
  · have hzero : ∀ x2 x3 : V, term_R01_c c t0 t1 (mkR4 G u v x0 x1 x2 x3) = 0 := by
      intro x2 x3; dsimp only [term_R01_c]
      have : matchPair (mkR4 G u v x0 x1 x2 x3) t0 t1 false = false := by
        cases h : matchPair (mkR4 G u v x0 x1 x2 x3) t0 t1 false
        · rfl
        · exact absurd h hm
      simp [this]
    simp [hzero]

-- 10. term_Rv01_c (requires t0 != .b, t1 != .b)
private def term_Rv01_c (c : ℤ) (t0 t1 : C3) (g : R4) : ℤ :=
  if matchPair g t0 t1 false && !C3.beq g.c2 .b && !C3.beq g.c3 .b &&
     !g.e02 && !g.e03 && !g.e12 && !g.e13 then
    (if g.e23 then 21 * c else -(4 * c))
  else 0

private lemma sum_term_Rv01_c_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (hcomp_lb : ∀ U : Set V, 2 * U.ncard ≤ Fintype.card V →
      2 * (Fintype.card V - U.ncard) ^ 2 < 25 * (G.induce (Set.univ \ U)).edgeSet.ncard)
    (u v : V) (huv : G.Adj u v) (c : ℤ) (hc : 0 ≤ c) (t0 t1 : C3) (ht0 : t0 ≠ .b) (ht1 : t1 ≠ .b) :
    0 ≤ ∑ f : Fin 4 → V, term_Rv01_c c t0 t1 (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  refine Finset.sum_nonneg fun x0 _ => Finset.sum_nonneg fun x1 _ => ?_
  by_cases hm : matchPair (mkR4 G u v x0 x1 x0 x0) t0 t1 false = true
  · have hhm : vcol G u v x0 = t0 ∧ vcol G u v x1 = t1 ∧ ¬ G.Adj x0 x1 := by
      simp only [matchPair, mkR4, Bool.and_eq_true, C3.beq_eq_true, beq_iff_eq, decide_eq_false_iff_not] at hm
      exact ⟨hm.1.1, hm.1.2, hm.2⟩
    have hnv0 : ¬ G.Adj v x0 := fun h => ht0 (hhm.1.symm.trans ((vcol_eq_b G hTF u v huv x0).mpr h))
    have hnv1 : ¬ G.Adj v x1 := fun h => ht1 (hhm.2.1.symm.trans ((vcol_eq_b G hTF u v huv x1).mpr h))
    let U : Set V := G.neighborSet v ∪ G.neighborSet x0 ∪ G.neighborSet x1
    let Wf : Finset V := Finset.univ.filter (fun x => ¬ G.Adj v x ∧ ¬ G.Adj x0 x ∧ ¬ G.Adj x1 x)
    have hWf_set : (Wf : Set V) = Set.univ \ U := by
      ext x; simp [Wf, U, SimpleGraph.mem_neighborSet, not_or, and_assoc]
    have h2U : 2 * U.ncard ≤ Fintype.card V := le_of_lt (hB3 v x0 x1 hnv0 hnv1 hhm.2.2)
    have hcomp := hcomp_lb U h2U
    have hcardWf : #Wf = Fintype.card V - U.ncard := by
      let Uf : Finset V := Finset.univ.filter (fun x => G.Adj v x ∨ G.Adj x0 x ∨ G.Adj x1 x)
      have hUf_set : (Uf : Set V) = U := by ext x; simp [Uf, U, SimpleGraph.mem_neighborSet, or_assoc]
      have hUcard : U.ncard = #Uf := by rw [← hUf_set, Set.ncard_coe_finset]
      have hdisj : Disjoint Uf Wf := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        tauto
      have hunion : Uf ∪ Wf = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Uf, Wf]; tauto
      have hsumc := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ] at hsumc
      omega
    have hcrossWf : 2 * (G.induce (Set.univ \ U)).edgeSet.ncard = crossEdges G Wf Wf := by
      rw [← hWf_set, crossEdges_self_eq_two_mul_induce]
    have hsum : (∑ x2 : V, ∑ x3 : V, term_Rv01_c c t0 t1 (mkR4 G u v x0 x1 x2 x3)) =
        c * (25 * (crossEdges G Wf Wf : ℤ) - 4 * (#Wf : ℤ) ^ 2) := by
      rw [← Finset.sum_subset (Finset.subset_univ Wf)]
      · have h1 : ∀ x2 ∈ Wf, (∑ x3 : V, term_Rv01_c c t0 t1 (mkR4 G u v x0 x1 x2 x3)) =
            ∑ x3 ∈ Wf, (c * (25 * (if G.Adj x2 x3 then (1 : ℤ) else 0) - 4)) := by
          intro x2 hx2
          rw [← Finset.sum_subset (Finset.subset_univ Wf)]
          · refine Finset.sum_congr rfl fun x3 hx3 => ?_
            have h2 := (Finset.mem_filter.mp hx2).2
            have h3 := (Finset.mem_filter.mp hx3).2
            have hm' : matchPair (mkR4 G u v x0 x1 x2 x3) t0 t1 false = true := hm
            have hb2 : C3.beq (vcol G u v x2) .b = false := Bool.eq_false_iff.mpr (by simp [C3.beq_eq_true, vcol_eq_b G hTF u v huv, h2.1])
            have hb3 : C3.beq (vcol G u v x3) .b = false := Bool.eq_false_iff.mpr (by simp [C3.beq_eq_true, vcol_eq_b G hTF u v huv, h3.1])
            dsimp only [term_Rv01_c]; rw [hm']
            simp only [mkR4, hb2, hb3, Bool.not_false, Bool.true_and, Bool.and_eq_true,
              Bool.not_eq_true', decide_eq_false_iff_not, h2.2.1, h2.2.2, h3.2.1, h3.2.2,
              not_false_eq_true, and_self, ↓reduceIte, decide_eq_true_eq]
            split_ifs <;> ring
          · intro x3 _ hx3
            have hm' : matchPair (mkR4 G u v x0 x1 x2 x3) t0 t1 false = true := hm
            dsimp only [term_Rv01_c]; rw [hm']
            have h3 : ¬ (¬ G.Adj v x3 ∧ ¬ G.Adj x0 x3 ∧ ¬ G.Adj x1 x3) :=
              fun h => hx3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hfalse : (!C3.beq (vcol G u v x2) .b && !C3.beq (vcol G u v x3) .b &&
                !decide (G.Adj x0 x2) && !decide (G.Adj x0 x3) && !decide (G.Adj x1 x2) && !decide (G.Adj x1 x3)) = false := by
              by_cases hv3 : G.Adj v x3
              · have : C3.beq (vcol G u v x3) .b = true := (C3.beq_eq_true _ _).mpr ((vcol_eq_b G hTF u v huv x3).mpr hv3)
                simp [this]
              · by_cases a : G.Adj x0 x3 <;> by_cases b : G.Adj x1 x3 <;> simp_all
            simp [mkR4, hfalse]
        rw [Finset.sum_congr rfl h1]
        simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]
        rw [crossEdges_eq_sum_ite]; push_cast; ring
      · intro x2 _ hx2
        refine Finset.sum_eq_zero fun x3 _ => ?_
        have hm' : matchPair (mkR4 G u v x0 x1 x2 x3) t0 t1 false = true := hm
        dsimp only [term_Rv01_c]; rw [hm']
        have h2 : ¬ (¬ G.Adj v x2 ∧ ¬ G.Adj x0 x2 ∧ ¬ G.Adj x1 x2) :=
          fun h => hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hfalse : (!C3.beq (vcol G u v x2) .b && !C3.beq (vcol G u v x3) .b &&
            !decide (G.Adj x0 x2) && !decide (G.Adj x0 x3) && !decide (G.Adj x1 x2) && !decide (G.Adj x1 x3)) = false := by
          by_cases hv2 : G.Adj v x2
          · have : C3.beq (vcol G u v x2) .b = true := (C3.beq_eq_true _ _).mpr ((vcol_eq_b G hTF u v huv x2).mpr hv2)
            simp [this]
          · by_cases a : G.Adj x0 x2 <;> by_cases b : G.Adj x1 x2 <;> simp_all
        simp [mkR4, hfalse]
    rw [hsum]
    rw [← hcardWf] at hcomp
    have hcompz : 4 * (#Wf : ℤ) ^ 2 < 25 * (crossEdges G Wf Wf : ℤ) := by
      exact_mod_cast (show 4 * #Wf ^ 2 < 25 * crossEdges G Wf Wf by omega)
    nlinarith
  · have hzero : ∀ x2 x3 : V, term_Rv01_c c t0 t1 (mkR4 G u v x0 x1 x2 x3) = 0 := by
      intro x2 x3; dsimp only [term_Rv01_c]
      have : matchPair (mkR4 G u v x0 x1 x2 x3) t0 t1 false = false := by
        cases h : matchPair (mkR4 G u v x0 x1 x2 x3) t0 t1 false
        · rfl
        · exact absurd h hm
      simp [this]
    simp [hzero]

-- Helper for PSD bilinear forms Q(i, j) = sum_{(m, w) in ws} m * (w i * w j)
private def psdSum (ws : List (ℤ × (Nat → ℤ))) (i j : Nat) : ℤ :=
  (ws.map (fun cw => cw.1 * (cw.2 i * cw.2 j))).sum

private lemma sum_psdSum_nonneg {α : Type} [Fintype α] (idx : α → Nat)
    (ws : List (ℤ × (Nat → ℤ))) (hpos : ∀ cw ∈ ws, 0 ≤ cw.1) :
    0 ≤ ∑ a : α, ∑ b : α, psdSum ws (idx a) (idx b) := by
  induction ws with
  | nil => simp [psdSum]
  | cons cw rest ih =>
    have hcw : 0 ≤ cw.1 := hpos cw (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, 0 ≤ x.1 := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    have hsplit : ∀ a b : α, psdSum (cw :: rest) (idx a) (idx b) =
        cw.1 * (cw.2 (idx a) * cw.2 (idx b)) + psdSum rest (idx a) (idx b) := by
      intro a b; simp [psdSum]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hsq : 0 ≤ ∑ a : α, ∑ b : α, cw.1 * (cw.2 (idx a) * cw.2 (idx b)) := by
      have hfac : (∑ a : α, ∑ b : α, cw.1 * (cw.2 (idx a) * cw.2 (idx b))) =
          cw.1 * (∑ a : α, cw.2 (idx a)) ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
      rw [hfac]
      exact mul_nonneg hcw (sq_nonneg _)
    linarith [ih hrest]

private lemma sum_psd_nonneg {α : Type} [Fintype α] (idx : α → Nat) (dim : Nat)
    (hidx : ∀ a : α, idx a < dim)
    (Q : Nat → Nat → ℤ) (ws : List (ℤ × (Nat → ℤ)))
    (hpos : ∀ cw ∈ ws, 0 ≤ cw.1)
    (heq : (List.range dim).all (fun i => (List.range dim).all (fun j => Q i j == psdSum ws i j)) = true) :
    0 ≤ ∑ a : α, ∑ b : α, Q (idx a) (idx b) := by
  have hQ : ∀ a b : α, Q (idx a) (idx b) = psdSum ws (idx a) (idx b) := by
    intro a b
    have h1 := List.all_eq_true.mp heq (idx a) (List.mem_range.mpr (hidx a))
    have h2 := List.all_eq_true.mp h1 (idx b) (List.mem_range.mpr (hidx b))
    exact beq_iff_eq.mp h2
  simp_rw [hQ]
  exact sum_psdSum_nonneg idx ws hpos

-- 11. term_Q0v
private def term_Q0v (Q : Nat → Nat → ℤ) (g : R4) : ℤ :=
  Q (ptIdx g.c0 g.c1 g.e01) (ptIdx g.c2 g.c3 g.e23)

private lemma sum_term_Q0v_nonneg {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (Q : Nat → Nat → ℤ) (ws : List (ℤ × (Nat → ℤ)))
    (hpos : ∀ cw ∈ ws, 0 ≤ cw.1)
    (heq : (List.range 16).all (fun i => (List.range 16).all (fun j => Q i j == psdSum ws i j)) = true) :
    0 ≤ ∑ f : Fin 4 → V, term_Q0v Q (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  have h1 : (∑ x0 : V, ∑ x1 : V, ∑ x2 : V, ∑ x3 : V, term_Q0v Q (mkR4 G u v x0 x1 x2 x3)) =
      ∑ p : V × V, ∑ q : V × V,
        Q (ptIdx (vcol G u v p.1) (vcol G u v p.2) (decide (G.Adj p.1 p.2)))
          (ptIdx (vcol G u v q.1) (vcol G u v q.2) (decide (G.Adj q.1 q.2))) := by
    simp only [Fintype.sum_prod_type, term_Q0v, mkR4]
  rw [h1]
  exact sum_psd_nonneg (fun p : V × V => ptIdx (vcol G u v p.1) (vcol G u v p.2) (decide (G.Adj p.1 p.2)))
    16 (fun p => ptIdx_lt _ _ _) Q ws hpos heq

-- 12. term_Q2v_all
private def Q_zero (_ _ : Nat) : ℤ := 0

private def term_Q2v_all (Qaa0 Qab0 Qab1 Qar0 Qar1 Qrr0 Qrr1 : Nat → Nat → ℤ) (g : R4) : ℤ :=
  match g.c0, g.c1, g.e01 with
  | .a, .a, false => Qaa0 (feat2 g.c2 g.e02 g.e12) (feat2 g.c3 g.e03 g.e13)
  | .a, .b, false => Qab0 (feat2 g.c2 g.e02 g.e12) (feat2 g.c3 g.e03 g.e13)
  | .a, .b, true  => Qab1 (feat2 g.c2 g.e02 g.e12) (feat2 g.c3 g.e03 g.e13)
  | .a, .r, false => Qar0 (feat2 g.c2 g.e02 g.e12) (feat2 g.c3 g.e03 g.e13)
  | .a, .r, true  => Qar1 (feat2 g.c2 g.e02 g.e12) (feat2 g.c3 g.e03 g.e13)
  | .r, .r, false => Qrr0 (feat2 g.c2 g.e02 g.e12) (feat2 g.c3 g.e03 g.e13)
  | .r, .r, true  => Qrr1 (feat2 g.c2 g.e02 g.e12) (feat2 g.c3 g.e03 g.e13)
  | _, _, _ => 0

private lemma sum_term_Q2v_all_nonneg {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (Qaa0 Qab0 Qab1 Qar0 Qar1 Qrr0 Qrr1 : Nat → Nat → ℤ)
    (haa0 : ∀ (x0 x1 : V), 0 ≤ ∑ x2 : V, ∑ x3 : V,
      Qaa0 (feat2 (vcol G u v x2) (decide (G.Adj x0 x2)) (decide (G.Adj x1 x2)))
           (feat2 (vcol G u v x3) (decide (G.Adj x0 x3)) (decide (G.Adj x1 x3))))
    (hab0 : ∀ (x0 x1 : V), 0 ≤ ∑ x2 : V, ∑ x3 : V,
      Qab0 (feat2 (vcol G u v x2) (decide (G.Adj x0 x2)) (decide (G.Adj x1 x2)))
           (feat2 (vcol G u v x3) (decide (G.Adj x0 x3)) (decide (G.Adj x1 x3))))
    (hab1 : ∀ (x0 x1 : V), 0 ≤ ∑ x2 : V, ∑ x3 : V,
      Qab1 (feat2 (vcol G u v x2) (decide (G.Adj x0 x2)) (decide (G.Adj x1 x2)))
           (feat2 (vcol G u v x3) (decide (G.Adj x0 x3)) (decide (G.Adj x1 x3))))
    (har0 : ∀ (x0 x1 : V), 0 ≤ ∑ x2 : V, ∑ x3 : V,
      Qar0 (feat2 (vcol G u v x2) (decide (G.Adj x0 x2)) (decide (G.Adj x1 x2)))
           (feat2 (vcol G u v x3) (decide (G.Adj x0 x3)) (decide (G.Adj x1 x3))))
    (har1 : ∀ (x0 x1 : V), 0 ≤ ∑ x2 : V, ∑ x3 : V,
      Qar1 (feat2 (vcol G u v x2) (decide (G.Adj x0 x2)) (decide (G.Adj x1 x2)))
           (feat2 (vcol G u v x3) (decide (G.Adj x0 x3)) (decide (G.Adj x1 x3))))
    (hrr0 : ∀ (x0 x1 : V), 0 ≤ ∑ x2 : V, ∑ x3 : V,
      Qrr0 (feat2 (vcol G u v x2) (decide (G.Adj x0 x2)) (decide (G.Adj x1 x2)))
           (feat2 (vcol G u v x3) (decide (G.Adj x0 x3)) (decide (G.Adj x1 x3))))
    (hrr1 : ∀ (x0 x1 : V), 0 ≤ ∑ x2 : V, ∑ x3 : V,
      Qrr1 (feat2 (vcol G u v x2) (decide (G.Adj x0 x2)) (decide (G.Adj x1 x2)))
           (feat2 (vcol G u v x3) (decide (G.Adj x0 x3)) (decide (G.Adj x1 x3)))) :
    0 ≤ ∑ f : Fin 4 → V, term_Q2v_all Qaa0 Qab0 Qab1 Qar0 Qar1 Qrr0 Qrr1 (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  refine Finset.sum_nonneg fun x0 _ => Finset.sum_nonneg fun x1 _ => ?_
  dsimp only [term_Q2v_all, mkR4]
  generalize hv0 : vcol G u v x0 = c0
  generalize hv1 : vcol G u v x1 = c1
  generalize he01 : decide (G.Adj x0 x1) = e01
  cases c0 <;> cases c1 <;> cases e01
  all_goals first
    | exact haa0 x0 x1 | exact hab0 x0 x1 | exact hab1 x0 x1
    | exact har0 x0 x1 | exact har1 x0 x1 | exact hrr0 x0 x1 | exact hrr1 x0 x1
    | (simp [Finset.sum_const_zero])

private lemma Q2v_psd_nonneg {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (Q : Nat → Nat → ℤ) (ws : List (ℤ × (Nat → ℤ)))
    (hpos : ∀ cw ∈ ws, 0 ≤ cw.1)
    (heq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q i j == psdSum ws i j)) = true) :
    ∀ (x0 x1 : V), 0 ≤ ∑ x2 : V, ∑ x3 : V,
      Q (feat2 (vcol G u v x2) (decide (G.Adj x0 x2)) (decide (G.Adj x1 x2)))
        (feat2 (vcol G u v x3) (decide (G.Adj x0 x3)) (decide (G.Adj x1 x3))) :=
  fun x0 x1 => sum_psd_nonneg (fun x => feat2 (vcol G u v x) (decide (G.Adj x0 x)) (decide (G.Adj x1 x)))
    12 (fun _ => feat2_lt _ _ _) Q ws hpos heq

private lemma Q2v_zero_nonneg {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    ∀ (x0 x1 : V), 0 ≤ ∑ x2 : V, ∑ x3 : V,
      Q_zero (feat2 (vcol G u v x2) (decide (G.Adj x0 x2)) (decide (G.Adj x1 x2)))
             (feat2 (vcol G u v x3) (decide (G.Adj x0 x3)) (decide (G.Adj x1 x3))) :=
  fun _ _ => by simp [Q_zero]

-- 13. term_Q1w (4 weight kinds: he, cbv0, d0, du)
private def term_Q1w_he (c0 : C3) (Q : Nat → Nat → ℤ) (g : R4) : ℤ :=
  if C3.beq g.c0 c0 then
    let v := Q (feat1 g.c1 g.e01) (feat1 g.c2 g.e02)
    if !C3.beq g.c3 .r then v else -v
  else 0

private def term_Q1w_cbv0 (c0 : C3) (Q : Nat → Nat → ℤ) (g : R4) : ℤ :=
  if C3.beq g.c0 c0 then
    let v := Q (feat1 g.c1 g.e01) (feat1 g.c2 g.e02)
    if C3.beq g.c3 .b || g.e03 then -v else v
  else 0

private def term_Q1w_d0 (c0 : C3) (Q : Nat → Nat → ℤ) (g : R4) : ℤ :=
  if C3.beq g.c0 c0 then
    let v := Q (feat1 g.c1 g.e01) (feat1 g.c2 g.e02)
    if g.e03 then -(3 * v) else 2 * v
  else 0

private def term_Q1w_du (c0 : C3) (Q : Nat → Nat → ℤ) (g : R4) : ℤ :=
  if C3.beq g.c0 c0 then
    let v := Q (feat1 g.c1 g.e01) (feat1 g.c2 g.e02)
    if C3.beq g.c3 .a then -(3 * v) else 2 * v
  else 0

private lemma sum_Q1w_generic {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (c0 : C3) (Q : Nat → Nat → ℤ) (ws : List (ℤ × (Nat → ℤ)))
    (hpos : ∀ cw ∈ ws, 0 ≤ cw.1)
    (heq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q i j == psdSum ws i j)) = true)
    (W : V → V → ℤ) (hW : ∀ x0 : V, C3.beq (vcol G u v x0) c0 = true → 0 ≤ ∑ x3 : V, W x0 x3) :
    0 ≤ ∑ x0 : V, ∑ x1 : V, ∑ x2 : V, ∑ x3 : V,
      if C3.beq (vcol G u v x0) c0 then
        Q (feat1 (vcol G u v x1) (decide (G.Adj x0 x1)))
          (feat1 (vcol G u v x2) (decide (G.Adj x0 x2))) * W x0 x3
      else 0 := by
  refine Finset.sum_nonneg fun x0 _ => ?_
  by_cases hx0 : C3.beq (vcol G u v x0) c0 = true
  · simp_rw [hx0, if_true, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_nonneg (sum_psd_nonneg (fun x => feat1 (vcol G u v x) (decide (G.Adj x0 x)))
      6 (fun _ => feat1_lt _ _) Q ws hpos heq) (hW x0 hx0)
  · simp [Bool.eq_false_iff.mpr hx0]

private lemma sum_term_Q1w_he_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (c0 : C3) (Q : Nat → Nat → ℤ) (ws : List (ℤ × (Nat → ℤ)))
    (hpos : ∀ cw ∈ ws, 0 ≤ cw.1)
    (heq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q i j == psdSum ws i j)) = true) :
    0 ≤ ∑ f : Fin 4 → V, term_Q1w_he c0 Q (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  have hrew : ∀ x0 x1 x2 x3 : V, term_Q1w_he c0 Q (mkR4 G u v x0 x1 x2 x3) =
      if C3.beq (vcol G u v x0) c0 then
        Q (feat1 (vcol G u v x1) (decide (G.Adj x0 x1)))
          (feat1 (vcol G u v x2) (decide (G.Adj x0 x2))) *
          (if !C3.beq (vcol G u v x3) .r then (1 : ℤ) else -1)
      else 0 := by
    intro x0 x1 x2 x3; dsimp only [term_Q1w_he, mkR4]
    split_ifs <;> ring
  simp_rw [hrew]
  refine sum_Q1w_generic G u v c0 Q ws hpos heq
    (fun _ x3 => if !C3.beq (vcol G u v x3) .r then (1 : ℤ) else -1) (fun _ _ => ?_)
  have h1 : ∀ x3 : V, (if !C3.beq (vcol G u v x3) .r then (1 : ℤ) else -1) =
      2 * (if !C3.beq (vcol G u v x3) .r then (1 : ℤ) else 0) - 1 := by
    intro x3; split_ifs <;> ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_vcol_ne_r G hTF u v huv,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcovz : (Fintype.card V : ℤ) < 2 * (((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ)) := by
    exact_mod_cast hcov
  omega

private lemma sum_term_Q1w_cbv0_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hB : ∀ u w : V, ¬ G.Adj u w →
      2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (u v : V) (huv : G.Adj u v) (c0 : C3) (hc0 : c0 ≠ .b)
    (Q : Nat → Nat → ℤ) (ws : List (ℤ × (Nat → ℤ)))
    (hpos : ∀ cw ∈ ws, 0 ≤ cw.1)
    (heq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q i j == psdSum ws i j)) = true) :
    0 ≤ ∑ f : Fin 4 → V, term_Q1w_cbv0 c0 Q (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  have hrew : ∀ x0 x1 x2 x3 : V, term_Q1w_cbv0 c0 Q (mkR4 G u v x0 x1 x2 x3) =
      if C3.beq (vcol G u v x0) c0 then
        Q (feat1 (vcol G u v x1) (decide (G.Adj x0 x1)))
          (feat1 (vcol G u v x2) (decide (G.Adj x0 x2))) *
          (if C3.beq (vcol G u v x3) .b || decide (G.Adj x0 x3) then (-1 : ℤ) else 1)
      else 0 := by
    intro x0 x1 x2 x3; dsimp only [term_Q1w_cbv0, mkR4]
    split_ifs <;> ring
  simp_rw [hrew]
  refine sum_Q1w_generic G u v c0 Q ws hpos heq
    (fun x0 x3 => if C3.beq (vcol G u v x3) .b || decide (G.Adj x0 x3) then (-1 : ℤ) else 1) (fun x0 hx0 => ?_)
  have hnv0 : ¬ G.Adj v x0 := fun h =>
    hc0 (((C3.beq_eq_true _ _).mp hx0).symm.trans ((vcol_eq_b G hTF u v huv x0).mpr h))
  let U : Finset V := Finset.univ.filter (fun x => G.Adj v x ∨ G.Adj x0 x)
  have hU_set : (U : Set V) = G.neighborSet v ∪ G.neighborSet x0 := by
    ext x; simp [U, SimpleGraph.mem_neighborSet]
  have h2U : 2 * #U < Fintype.card V := by
    have := hB v x0 hnv0; rwa [← hU_set, Set.ncard_coe_finset] at this
  have h1 : ∀ x3 : V, (if C3.beq (vcol G u v x3) .b || decide (G.Adj x0 x3) then (-1 : ℤ) else 1) =
      1 - 2 * (if x3 ∈ U then (1 : ℤ) else 0) := by
    intro x3
    have hmem : (C3.beq (vcol G u v x3) .b || decide (G.Adj x0 x3)) = true ↔ x3 ∈ U := by
      simp [U, C3.beq_eq_true, vcol_eq_b G hTF u v huv]
    by_cases h : x3 ∈ U
    · simp [h, hmem.mpr h]
    · simp [h, Bool.eq_false_iff.mpr (mt hmem.mp h)]
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, sum_ite_mem_int_eq_card]
  have h2Uz : 2 * (#U : ℤ) < (Fintype.card V : ℤ) := by exact_mod_cast h2U
  omega

private lemma sum_term_Q1w_d0_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (u v : V) (c0 : C3)
    (Q : Nat → Nat → ℤ) (ws : List (ℤ × (Nat → ℤ)))
    (hpos : ∀ cw ∈ ws, 0 ≤ cw.1)
    (heq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q i j == psdSum ws i j)) = true) :
    0 ≤ ∑ f : Fin 4 → V, term_Q1w_d0 c0 Q (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  have hrew : ∀ x0 x1 x2 x3 : V, term_Q1w_d0 c0 Q (mkR4 G u v x0 x1 x2 x3) =
      if C3.beq (vcol G u v x0) c0 then
        Q (feat1 (vcol G u v x1) (decide (G.Adj x0 x1)))
          (feat1 (vcol G u v x2) (decide (G.Adj x0 x2))) *
          (if decide (G.Adj x0 x3) then (-3 : ℤ) else 2)
      else 0 := by
    intro x0 x1 x2 x3; dsimp only [term_Q1w_d0, mkR4]
    split_ifs <;> ring
  simp_rw [hrew]
  refine sum_Q1w_generic G u v c0 Q ws hpos heq
    (fun x0 x3 => if decide (G.Adj x0 x3) then (-3 : ℤ) else 2) (fun x0 _ => ?_)
  have h5d := deg_lt_two_fifths_of_alpha G hTF hα x0
  have h1 : ∀ x3 : V, (if decide (G.Adj x0 x3) then (-3 : ℤ) else 2) =
      2 - 5 * (if G.Adj x0 x3 then (1 : ℤ) else 0) := by
    intro x3; simp only [decide_eq_true_eq]; split_ifs <;> ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, sum_ite_int_eq_card, ← ncard_neighborSet_eq_card_filter G x0]
  have h5dz : 5 * ((G.neighborSet x0).ncard : ℤ) < 2 * (Fintype.card V : ℤ) := by exact_mod_cast h5d
  omega

private lemma sum_term_Q1w_du_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (u v : V) (c0 : C3)
    (Q : Nat → Nat → ℤ) (ws : List (ℤ × (Nat → ℤ)))
    (hpos : ∀ cw ∈ ws, 0 ≤ cw.1)
    (heq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q i j == psdSum ws i j)) = true) :
    0 ≤ ∑ f : Fin 4 → V, term_Q1w_du c0 Q (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  have hrew : ∀ x0 x1 x2 x3 : V, term_Q1w_du c0 Q (mkR4 G u v x0 x1 x2 x3) =
      if C3.beq (vcol G u v x0) c0 then
        Q (feat1 (vcol G u v x1) (decide (G.Adj x0 x1)))
          (feat1 (vcol G u v x2) (decide (G.Adj x0 x2))) *
          (if C3.beq (vcol G u v x3) .a then (-3 : ℤ) else 2)
      else 0 := by
    intro x0 x1 x2 x3; dsimp only [term_Q1w_du, mkR4]
    split_ifs <;> ring
  simp_rw [hrew]
  refine sum_Q1w_generic G u v c0 Q ws hpos heq
    (fun _ x3 => if C3.beq (vcol G u v x3) .a then (-3 : ℤ) else 2) (fun _ _ => ?_)
  have h5d := deg_lt_two_fifths_of_alpha G hTF hα u
  have h1 : ∀ x3 : V, (if C3.beq (vcol G u v x3) .a then (-3 : ℤ) else 2) =
      2 - 5 * (if G.Adj u x3 then (1 : ℤ) else 0) := by
    intro x3; simp only [C3.beq_eq_true, vcol_eq_a]; split_ifs <;> ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, sum_ite_int_eq_card, ← ncard_neighborSet_eq_card_filter G u]
  have h5dz : 5 * ((G.neighborSet u).ncard : ℤ) < 2 * (Fintype.card V : ℤ) := by exact_mod_cast h5d
  omega

-- Target terms (6 targets)
private def term_target_e_ge_29_250 (c : ℤ) (g : R4) : ℤ :=
  if g.e01 then 96 * c else -(29 * c)

private lemma sum_target_e_ge_29_250_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (c : ℤ) (hc : 0 ≤ c)
    (h : 29 * Fintype.card V ^ 2 ≤ 250 * G.edgeSet.ncard) :
    0 ≤ ∑ f : Fin 4 → V, term_target_e_ge_29_250 c (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  have hrew : ∀ x0 x1 x2 x3 : V, term_target_e_ge_29_250 c (mkR4 G u v x0 x1 x2 x3) =
      c * (125 * (if G.Adj x0 x1 then (1 : ℤ) else 0) - 29) := by
    intro x0 x1 x2 x3; dsimp only [term_target_e_ge_29_250, mkR4]
    simp only [decide_eq_true_eq]; split_ifs <;> ring
  simp_rw [hrew, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hedge : (∑ x0 : V, ∑ x1 : V, if G.Adj x0 x1 then (1 : ℤ) else 0) = 2 * (G.edgeSet.ncard : ℤ) := by
    have hnat : (∑ x0 : V, ∑ x1 : V, if G.Adj x0 x1 then 1 else 0) = 2 * G.edgeSet.ncard := by
      rw [← crossEdges_eq_sum_ite, crossEdges_univ_eq_two_mul]
    exact_mod_cast hnat
  rw [hedge]
  have hz : 29 * (Fintype.card V : ℤ) ^ 2 ≤ 250 * (G.edgeSet.ncard : ℤ) := by exact_mod_cast h
  have hnn : 0 ≤ (Fintype.card V : ℤ) ^ 2 * c := mul_nonneg (sq_nonneg _) hc
  nlinarith

private def term_target_e_le_1_10 (c : ℤ) (g : R4) : ℤ :=
  if g.e01 then -(4 * c) else c

private lemma sum_target_e_le_1_10_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (c : ℤ) (hc : 0 ≤ c)
    (h : 10 * G.edgeSet.ncard ≤ Fintype.card V ^ 2) :
    0 ≤ ∑ f : Fin 4 → V, term_target_e_le_1_10 c (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  have hrew : ∀ x0 x1 x2 x3 : V, term_target_e_le_1_10 c (mkR4 G u v x0 x1 x2 x3) =
      c * (1 - 5 * (if G.Adj x0 x1 then (1 : ℤ) else 0)) := by
    intro x0 x1 x2 x3; dsimp only [term_target_e_le_1_10, mkR4]
    simp only [decide_eq_true_eq]; split_ifs <;> ring
  simp_rw [hrew, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hedge : (∑ x0 : V, ∑ x1 : V, if G.Adj x0 x1 then (1 : ℤ) else 0) = 2 * (G.edgeSet.ncard : ℤ) := by
    have hnat : (∑ x0 : V, ∑ x1 : V, if G.Adj x0 x1 then 1 else 0) = 2 * G.edgeSet.ncard := by
      rw [← crossEdges_eq_sum_ite, crossEdges_univ_eq_two_mul]
    exact_mod_cast hnat
  rw [hedge]
  have hz : 10 * (G.edgeSet.ncard : ℤ) ≤ (Fintype.card V : ℤ) ^ 2 := by exact_mod_cast h
  have hnn : 0 ≤ (Fintype.card V : ℤ) ^ 2 * c := mul_nonneg (sq_nonneg _) hc
  nlinarith

private def term_target_ab_ge_261_500 (c : ℤ) (g : R4) : ℤ :=
  if !C3.beq g.c0 .r then 239 * c else -(261 * c)

private lemma sum_target_ab_ge_261_500_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (u v : V) (huv : G.Adj u v) (c : ℤ) (hc : 0 ≤ c)
    (h : 261 * Fintype.card V ≤ 500 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard)) :
    0 ≤ ∑ f : Fin 4 → V, term_target_ab_ge_261_500 c (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  have hrew : ∀ x0 x1 x2 x3 : V, term_target_ab_ge_261_500 c (mkR4 G u v x0 x1 x2 x3) =
      c * (500 * (if !C3.beq (vcol G u v x0) .r then (1 : ℤ) else 0) - 261) := by
    intro x0 x1 x2 x3; dsimp only [term_target_ab_ge_261_500, mkR4]
    split_ifs <;> ring
  simp_rw [hrew, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, sum_vcol_ne_r G hTF u v huv,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hz : 261 * (Fintype.card V : ℤ) ≤
      500 * (((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ)) := by exact_mod_cast h
  have hnn : 0 ≤ (Fintype.card V : ℤ) ^ 3 * c := mul_nonneg (by positivity) hc
  nlinarith

private lemma sum_eR_edges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (∑ x0 : V, ∑ x1 : V,
      if C3.beq (vcol G u v x0) .r && C3.beq (vcol G u v x1) .r && decide (G.Adj x0 x1) then (1 : ℤ) else 0) =
      2 * ((G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard : ℤ) := by
  let Rf : Finset V := Finset.univ.filter (fun x => ¬ G.Adj u x ∧ ¬ G.Adj v x)
  have hRf_set : (Rf : Set V) = Set.univ \ (G.neighborSet u ∪ G.neighborSet v) := by
    ext x; simp [Rf, SimpleGraph.mem_neighborSet, not_or]
  have hmemR : ∀ x : V, C3.beq (vcol G u v x) .r = true ↔ x ∈ Rf := fun x => by
    simp [Rf, C3.beq_eq_true, vcol_eq_r]
  have h1 : (∑ x0 : V, ∑ x1 : V,
      if C3.beq (vcol G u v x0) .r && C3.beq (vcol G u v x1) .r && decide (G.Adj x0 x1) then (1 : ℤ) else 0) =
      (crossEdges G Rf Rf : ℤ) := by
    rw [crossEdges_eq_sum_ite]; push_cast
    rw [← Finset.sum_subset (Finset.subset_univ Rf)]
    · refine Finset.sum_congr rfl fun x0 hx0 => ?_
      rw [← Finset.sum_subset (Finset.subset_univ Rf)]
      · refine Finset.sum_congr rfl fun x1 hx1 => ?_
        simp [(hmemR x0).mpr hx0, (hmemR x1).mpr hx1]
      · intro x1 _ hx1; simp [Bool.eq_false_iff.mpr (mt (hmemR x1).mp hx1)]
    · intro x0 _ hx0
      refine Finset.sum_eq_zero fun x1 _ => ?_
      simp [Bool.eq_false_iff.mpr (mt (hmemR x0).mp hx0)]
  rw [h1, crossEdges_self_eq_two_mul_induce, hRf_set]
  push_cast; rfl

private def term_target_eR_le_17_1000 (c : ℤ) (g : R4) : ℤ :=
  if C3.beq g.c0 .r && C3.beq g.c1 .r && g.e01 then -(483 * c) else 17 * c

private lemma sum_target_eR_le_17_1000_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (c : ℤ) (hc : 0 ≤ c)
    (h : 1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard ≤
      17 * Fintype.card V ^ 2) :
    0 ≤ ∑ f : Fin 4 → V, term_target_eR_le_17_1000 c (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  have hrew : ∀ x0 x1 x2 x3 : V, term_target_eR_le_17_1000 c (mkR4 G u v x0 x1 x2 x3) =
      c * (17 - 500 * (if C3.beq (vcol G u v x0) .r && C3.beq (vcol G u v x1) .r && decide (G.Adj x0 x1) then (1 : ℤ) else 0)) := by
    intro x0 x1 x2 x3; dsimp only [term_target_eR_le_17_1000, mkR4]
    split_ifs <;> ring
  simp_rw [hrew, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, sum_eR_edges G u v,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hz : 1000 * ((G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard : ℤ) ≤
      17 * (Fintype.card V : ℤ) ^ 2 := by exact_mod_cast h
  have hnn : 0 ≤ (Fintype.card V : ℤ) ^ 2 * c := mul_nonneg (sq_nonneg _) hc
  nlinarith

private def term_target_eR_ge_22_1000 (c : ℤ) (g : R4) : ℤ :=
  if C3.beq g.c0 .r && C3.beq g.c1 .r && g.e01 then 478 * c else -(22 * c)

private lemma sum_target_eR_ge_22_1000_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (c : ℤ) (hc : 0 ≤ c)
    (h : 22 * Fintype.card V ^ 2 ≤
      1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard) :
    0 ≤ ∑ f : Fin 4 → V, term_target_eR_ge_22_1000 c (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  have hrew : ∀ x0 x1 x2 x3 : V, term_target_eR_ge_22_1000 c (mkR4 G u v x0 x1 x2 x3) =
      c * (500 * (if C3.beq (vcol G u v x0) .r && C3.beq (vcol G u v x1) .r && decide (G.Adj x0 x1) then (1 : ℤ) else 0) - 22) := by
    intro x0 x1 x2 x3; dsimp only [term_target_eR_ge_22_1000, mkR4]
    split_ifs <;> ring
  simp_rw [hrew, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, sum_eR_edges G u v,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hz : 22 * (Fintype.card V : ℤ) ^ 2 ≤
      1000 * ((G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard : ℤ) := by exact_mod_cast h
  have hnn : 0 ≤ (Fintype.card V : ℤ) ^ 2 * c := mul_nonneg (sq_nonneg _) hc
  nlinarith

private def term_target_Rbip_sep (c : ℤ) (g : R4) : ℤ :=
  (if g.e01 then 5000 * c else 0) + (if !C3.beq g.c0 .r then 900 * c else 0) - 1615 * c

private lemma sum_target_Rbip_sep_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (u v : V) (huv : G.Adj u v) (c : ℤ) (hc : 0 ≤ c)
    (h : 1615 * Fintype.card V ^ 2 ≤
      10000 * G.edgeSet.ncard + 900 * Fintype.card V * ((G.neighborSet u).ncard + (G.neighborSet v).ncard)) :
    0 ≤ ∑ f : Fin 4 → V, term_target_Rbip_sep c (ofVerts G u v f) := by
  rw [sum_fin4_eq]
  have hrew : ∀ x0 x1 x2 x3 : V, term_target_Rbip_sep c (mkR4 G u v x0 x1 x2 x3) =
      c * (5000 * (if G.Adj x0 x1 then (1 : ℤ) else 0) +
           900 * (if !C3.beq (vcol G u v x0) .r then (1 : ℤ) else 0) - 1615) := by
    intro x0 x1 x2 x3; dsimp only [term_target_Rbip_sep, mkR4]
    simp only [decide_eq_true_eq]; split_ifs <;> ring
  simp_rw [hrew, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hedge : (∑ x0 : V, ∑ x1 : V, if G.Adj x0 x1 then (1 : ℤ) else 0) = 2 * (G.edgeSet.ncard : ℤ) := by
    have hnat : (∑ x0 : V, ∑ x1 : V, if G.Adj x0 x1 then 1 else 0) = 2 * G.edgeSet.ncard := by
      rw [← crossEdges_eq_sum_ite, crossEdges_univ_eq_two_mul]
    exact_mod_cast hnat
  have hcol : (∑ x0 : V, (Fintype.card V : ℤ) * (if !C3.beq (vcol G u v x0) .r then (1 : ℤ) else 0)) =
      (Fintype.card V : ℤ) * (((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ)) := by
    rw [← Finset.mul_sum, sum_vcol_ne_r G hTF u v huv]
  rw [hedge, hcol]
  have hz : 1615 * (Fintype.card V : ℤ) ^ 2 ≤
      10000 * (G.edgeSet.ncard : ℤ) +
      900 * (Fintype.card V : ℤ) * (((G.neighborSet u).ncard : ℤ) + ((G.neighborSet v).ncard : ℤ)) := by
    exact_mod_cast h
  have hnn : 0 ≤ (Fintype.card V : ℤ) ^ 2 * c := mul_nonneg (sq_nonneg _) hc
  nlinarith


/- ## Section 5: Exact certified 79-state flag algebra bounds -/

private def v4 (a0 a1 a2 a3 : ℤ) : Nat → ℤ
  | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3

private def v6 (a0 a1 a2 a3 a4 a5 : ℤ) : Nat → ℤ
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | _ => a5

private def v12 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℤ) (i : Nat) : ℤ :=
  if i < 6 then v6 a0 a1 a2 a3 a4 a5 i else v6 a6 a7 a8 a9 a10 a11 (i - 6)

private def v16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : ℤ) (i : Nat) : ℤ :=
  if i < 8 then (if i < 4 then v4 a0 a1 a2 a3 i else v4 a4 a5 a6 a7 (i - 4))
  else (if i < 12 then v4 a8 a9 a10 a11 (i - 8) else v4 a12 a13 a14 a15 (i - 12))

private def Q0v_e_lt_29_250 : Nat → Nat → ℤ
  | 0 => v16 23113427 (-4987590) (-8030541) (-5344747) (-11166963) (-4987590) (-8030541) (-8155885) 2472581 9679245 (-5344747) (-11166963) 2472581 9679245 2158081 (-962052)
  | 1 => v16 (-4987590) 22107721 6817860 (-10423654) 1109527 22107721 6817860 (-4987590) (-10423654) 1109527 (-10423654) 1109527 (-10423654) 1109527 7666909 21686862
  | 2 => v16 (-8030541) 6817860 9142317 86565 1030818 6817860 9142317 (-8030541) 86565 1030818 86565 1030818 86565 1030818 (-1088528) 4207352
  | 3 => v16 (-5344747) (-10423654) 86565 9832337 1539431 (-10423654) 86565 2472581 7878005 (-3672121) 9832337 1539431 7878005 (-3672121) (-7121269) (-18576228)
  | 4 => v16 (-11166963) 1109527 1030818 1539431 7528034 1109527 1030818 9679245 (-3672121) (-6369438) 1539431 7528034 (-3672121) (-6369438) 588432 4091593
  | 5 => v16 (-4987590) 22107721 6817860 (-10423654) 1109527 22107721 6817860 (-4987590) (-10423654) 1109527 (-10423654) 1109527 (-10423654) 1109527 7666909 21686862
  | 6 => v16 (-8030541) 6817860 9142317 86565 1030818 6817860 9142317 (-8030541) 86565 1030818 86565 1030818 86565 1030818 (-1088528) 4207352
  | 7 => v16 (-8155885) (-4987590) (-8030541) 2472581 9679245 (-4987590) (-8030541) 23113427 (-5344747) (-11166963) 2472581 9679245 (-5344747) (-11166963) 2158081 (-962052)
  | 8 => v16 2472581 (-10423654) 86565 7878005 (-3672121) (-10423654) 86565 (-5344747) 9832337 1539431 7878005 (-3672121) 9832337 1539431 (-7121269) (-18576228)
  | 9 => v16 9679245 1109527 1030818 (-3672121) (-6369438) 1109527 1030818 (-11166963) 1539431 7528034 (-3672121) (-6369438) 1539431 7528034 588432 4091593
  | 10 => v16 (-5344747) (-10423654) 86565 9832337 1539431 (-10423654) 86565 2472581 7878005 (-3672121) 9832337 1539431 7878005 (-3672121) (-7121269) (-18576228)
  | 11 => v16 (-11166963) 1109527 1030818 1539431 7528034 1109527 1030818 9679245 (-3672121) (-6369438) 1539431 7528034 (-3672121) (-6369438) 588432 4091593
  | 12 => v16 2472581 (-10423654) 86565 7878005 (-3672121) (-10423654) 86565 (-5344747) 9832337 1539431 7878005 (-3672121) 9832337 1539431 (-7121269) (-18576228)
  | 13 => v16 9679245 1109527 1030818 (-3672121) (-6369438) 1109527 1030818 (-11166963) 1539431 7528034 (-3672121) (-6369438) 1539431 7528034 588432 4091593
  | 14 => v16 2158081 7666909 (-1088528) (-7121269) 588432 7666909 (-1088528) 2158081 (-7121269) 588432 (-7121269) 588432 (-7121269) 588432 5986414 13774559
  | _ => v16 (-962052) 21686862 4207352 (-18576228) 4091593 21686862 4207352 (-962052) (-18576228) 4091593 (-18576228) 4091593 (-18576228) 4091593 13774559 46656906
private def Q0v_e_lt_29_250_ws : List (ℤ × (Nat → ℤ)) := [(108574, (v16 (-12) 0 0 3 8 0 0 12 (-3) (-8) 3 8 (-3) (-8) 0 0)), (10061, (v16 5 (-12) (-2) 3 (-1) (-12) (-2) 5 3 (-1) 3 (-1) 3 (-1) (-1) (-11))), (109273, (v16 5 (-12) (-6) 3 0 (-12) (-6) 5 3 0 3 0 3 0 (-2) (-5))), (274100, (v16 1 4 0 (-5) 1 4 0 1 (-5) 1 (-5) 1 (-5) 1 4 12)), (21521, (v16 (-10) (-5) 12 6 1 (-5) 12 (-10) 6 1 6 1 6 1 (-5) (-6))), (17101, (v16 11 0 (-11) (-3) (-4) 0 (-11) 11 (-3) (-4) (-3) (-4) (-3) (-4) 6 (-12)))]
private lemma Q0v_e_lt_29_250_pos : ∀ cw ∈ Q0v_e_lt_29_250_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q0v_e_lt_29_250_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q0v_e_lt_29_250_eq : (List.range 16).all (fun i => (List.range 16).all (fun j => Q0v_e_lt_29_250 i j == psdSum Q0v_e_lt_29_250_ws i j)) = true := by decide +kernel
private def Q2v_e_lt_29_250_aa0 : Nat → Nat → ℤ
  | 0 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 1 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 0 0 0 0 23581472 (-23643624) (-23643624) 2978760 (-12783656) 23953880 23953880 (-15079752)
  | 5 => v12 0 0 0 0 (-23643624) 26668998 26668998 (-4468140) 13311192 (-26157000) (-26157000) 15777954
  | 6 => v12 0 0 0 0 (-23643624) 26668998 26668998 (-4468140) 13311192 (-26157000) (-26157000) 15777954
  | 7 => v12 0 0 0 0 2978760 (-4468140) (-4468140) 1117035 (-1861725) 4095795 4095795 (-2234070)
  | 8 => v12 0 0 0 0 (-12783656) 13311192 13311192 (-1861725) 7012403 (-13342205) (-13342205) 8284566
  | 9 => v12 0 0 0 0 23953880 (-26157000) (-26157000) 4095795 (-13342205) 25877715 25877715 (-15793450)
  | 10 => v12 0 0 0 0 23953880 (-26157000) (-26157000) 4095795 (-13342205) 25877715 25877715 (-15793450)
  | _ => v12 0 0 0 0 (-15079752) 15777954 15777954 (-2234070) 8284566 (-15793450) (-15793450) 9789442
private def Q2v_e_lt_29_250_aa0_ws : List (ℤ × (Nat → ℤ)) := [(124115, (v12 0 0 0 0 8 (-12) (-12) 3 (-5) 11 11 (-6))), (108598, (v12 0 0 0 0 12 (-9) (-9) 0 (-6) 10 10 (-7)))]
private lemma Q2v_e_lt_29_250_aa0_pos : ∀ cw ∈ Q2v_e_lt_29_250_aa0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_e_lt_29_250_aa0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl <;> norm_num
private theorem Q2v_e_lt_29_250_aa0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_e_lt_29_250_aa0 i j == psdSum Q2v_e_lt_29_250_aa0_ws i j)) = true := by decide +kernel
private def Q2v_e_lt_29_250_ab0 : Nat → Nat → ℤ
  | 0 => v12 54468501 60866258 0 0 (-30043467) 0 (-45875182) 0 (-23502686) 73566652 (-15384548) (-38525010)
  | 1 => v12 60866258 74427826 0 0 (-45875182) 0 (-63837230) 0 (-16147724) 79471492 (-35749388) (-26261532)
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-30043467) (-45875182) 0 0 54468501 0 60866258 0 (-23502686) (-15384548) 73566652 (-38525010)
  | 5 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 6 => v12 (-45875182) (-63837230) 0 0 60866258 0 74427826 0 (-16147724) (-35749388) 79471492 (-26261532)
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 (-23502686) (-16147724) 0 0 (-23502686) 0 (-16147724) 0 49975092 (-67122888) (-67122888) 81832812
  | 9 => v12 73566652 79471492 0 0 (-15384548) 0 (-35749388) 0 (-67122888) 143471364 47453964 (-109922664)
  | 10 => v12 (-15384548) (-35749388) 0 0 73566652 0 79471492 0 (-67122888) 47453964 143471364 (-109922664)
  | _ => v12 (-38525010) (-26261532) 0 0 (-38525010) 0 (-26261532) 0 81832812 (-109922664) (-109922664) 134449620
private def Q2v_e_lt_29_250_ab0_ws : List (ℤ × (Nat → ℤ)) := [(269637, (v12 (-1) (-2) 0 0 (-1) 0 (-2) 0 6 (-12) (-12) 10)), (277799, (v12 8 12 0 0 (-8) 0 (-12) 0 0 10 (-10) 0)), (500224, (v12 (-4) (-2) 0 0 (-4) 0 (-2) 0 7 (-8) (-8) 12)), (202288, (v12 11 12 0 0 (-11) 0 (-12) 0 0 10 (-10) 0)), (246206, (v12 4 3 0 0 4 0 3 0 (-8) 10 10 (-12)))]
private lemma Q2v_e_lt_29_250_ab0_pos : ∀ cw ∈ Q2v_e_lt_29_250_ab0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_e_lt_29_250_ab0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_e_lt_29_250_ab0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_e_lt_29_250_ab0 i j == psdSum Q2v_e_lt_29_250_ab0_ws i j)) = true := by decide +kernel
private def Q2v_e_lt_29_250_ab1 : Nat → Nat → ℤ
  | 0 => v12 35154414 (-2242190) 0 0 31593546 0 9627370 0 7244510 (-51432816) (-37189344) 0
  | 1 => v12 (-2242190) 24900018 0 0 9627370 0 (-24072702) 0 857648 22695024 (-32622816) 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 31593546 9627370 0 0 35154414 0 (-2242190) 0 7244510 (-37189344) (-51432816) 0
  | 5 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 6 => v12 9627370 (-24072702) 0 0 (-2242190) 0 24900018 0 857648 (-32622816) 22695024 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 7244510 857648 0 0 7244510 0 857648 0 2189618 (-10291776) (-10291776) 0
  | 9 => v12 (-51432816) 22695024 0 0 (-37189344) 0 (-32622816) 0 (-10291776) 91320196 27813308 0
  | 10 => v12 (-37189344) (-32622816) 0 0 (-51432816) 0 22695024 0 (-10291776) 27813308 91320196 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_e_lt_29_250_ab1_ws : List (ℤ × (Nat → ℤ)) := [(191663, (v12 (-10) (-1) 0 0 (-10) 0 (-1) 0 (-1) 12 12 0)), (221995, (v12 (-8) (-1) 0 0 (-8) 0 (-1) 0 (-3) 12 12 0)), (32665, (v12 0 12 0 0 0 0 (-12) 0 0 10 (-10) 0)), (197826, (v12 (-3) 10 0 0 3 0 (-10) 0 0 12 (-12) 0))]
private lemma Q2v_e_lt_29_250_ab1_pos : ∀ cw ∈ Q2v_e_lt_29_250_ab1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_e_lt_29_250_ab1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_e_lt_29_250_ab1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_e_lt_29_250_ab1 i j == psdSum Q2v_e_lt_29_250_ab1_ws i j)) = true := by decide +kernel
private def Q2v_e_lt_29_250_ar0 : Nat → Nat → ℤ
  | 0 => v12 52107433 (-20001580) 0 0 (-66175) (-9719754) 18187890 (-88804500) 21890202 (-81777750) (-68181074) (-76492945)
  | 1 => v12 (-20001580) 9539860 0 0 1693570 2675490 (-12957030) 36495900 (-5290920) 26214360 19289930 33018670
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-66175) 1693570 0 0 23634040 (-52335525) (-9033885) (-2735550) 32022450 (-56898030) (-67106245) (-20306960)
  | 5 => v12 (-9719754) 2675490 0 0 (-52335525) 121754187 8486775 26821530 (-73787436) 139765860 158310147 67174125
  | 6 => v12 18187890 (-12957030) 0 0 (-9033885) 8486775 26127555 (-37896990) (-7179060) (-3282660) 8366655 (-34520955)
  | 7 => v12 (-88804500) 36495900 0 0 (-2735550) 26821530 (-37896990) 155591340 (-39898680) 144515880 121097130 140445870
  | 8 => v12 21890202 (-5290920) 0 0 32022450 (-73787436) (-7179060) (-39898680) 53073348 (-112216860) (-120805116) (-57322770)
  | 9 => v12 (-81777750) 26214360 0 0 (-56898030) 139765860 (-3282660) 144515880 (-112216860) 266585220 270477300 165892110
  | 10 => v12 (-68181074) 19289930 0 0 (-67106245) 158310147 8366655 121097130 (-120805116) 270477300 282868867 151849805
  | _ => v12 (-76492945) 33018670 0 0 (-20306960) 67174125 (-34520955) 140445870 (-57322770) 165892110 151849805 144797800
private def Q2v_e_lt_29_250_ar0_ws : List (ℤ × (Nat → ℤ)) := [(720693, (v12 (-1) 0 0 0 5 (-12) 0 0 6 (-10) (-12) (-5))), (172360, (v12 5 (-5) 0 0 (-5) 6 12 (-12) (-6) 6 11 (-11))), (1307715, (v12 6 (-2) 0 0 1 (-3) 1 (-10) 4 (-12) (-11) (-9)))]
private lemma Q2v_e_lt_29_250_ar0_pos : ∀ cw ∈ Q2v_e_lt_29_250_ar0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_e_lt_29_250_ar0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q2v_e_lt_29_250_ar0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_e_lt_29_250_ar0 i j == psdSum Q2v_e_lt_29_250_ar0_ws i j)) = true := by decide +kernel
private def Q2v_e_lt_29_250_ar1 : Nat → Nat → ℤ
  | 0 => v12 112136660 151567436 0 0 (-101986219) 115844416 (-153157471) 0 (-2774501) 109621705 (-163397265) 0
  | 1 => v12 151567436 334548855 0 0 (-125968511) 188880110 (-231507752) 0 (-3618689) 256188191 (-340808880) 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-101986219) (-125968511) 0 0 134912410 (-94707111) 156623095 0 (-5769025) (-104378945) 127881510 0
  | 5 => v12 115844416 188880110 0 0 (-94707111) 130670940 (-163344407) 0 (-4058639) 138044721 (-200447145) 0
  | 6 => v12 (-153157471) (-231507752) 0 0 156623095 (-163344407) 229037481 0 (-1135690) (-177310564) 240661244 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 (-2774501) (-3618689) 0 0 (-5769025) (-4058639) (-1135690) 0 1933090 203480 6038485 0
  | 9 => v12 109621705 256188191 0 0 (-104378945) 138044721 (-177310564) 0 203480 203247208 (-256505595) 0
  | 10 => v12 (-163397265) (-340808880) 0 0 127881510 (-200447145) 240661244 0 6038485 (-256505595) 351522339 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_e_lt_29_250_ar1_ws : List (ℤ × (Nat → ℤ)) := [(1060226, (v12 (-9) (-8) 0 0 10 (-8) 12 0 0 (-6) 9 0)), (105175, (v12 (-1) (-12) 0 0 (-1) (-7) 7 0 0 (-12) 12 0)), (486706, (v12 (-1) (-12) 0 0 6 (-2) 5 0 (-1) (-12) 10 0)), (280481, (v12 5 12 0 0 (-6) 7 (-12) 0 1 9 (-11) 0)), (1165903, (v12 (-4) (-11) 0 0 (-1) (-6) 4 0 1 (-7) 12 0))]
private lemma Q2v_e_lt_29_250_ar1_pos : ∀ cw ∈ Q2v_e_lt_29_250_ar1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_e_lt_29_250_ar1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_e_lt_29_250_ar1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_e_lt_29_250_ar1 i j == psdSum Q2v_e_lt_29_250_ar1_ws i j)) = true := by decide +kernel
private def Q2v_e_lt_29_250_rr0 : Nat → Nat → ℤ
  | 0 => v12 44647632 (-31640100) (-31640100) 9480864 (-27860688) 10656420 10656420 (-38858016) 10491840 (-25180416) (-25180416) (-20983680)
  | 1 => v12 (-31640100) 25451285 25451285 4261880 10656420 778315 778315 32459560 (-13114800) 31475520 31475520 26229600
  | 2 => v12 (-31640100) 25451285 25451285 4261880 10656420 778315 778315 32459560 (-13114800) 31475520 31475520 26229600
  | 3 => v12 9480864 4261880 4261880 41817968 (-38858016) 32459560 32459560 9592048 (-18360720) 44065728 44065728 36721440
  | 4 => v12 (-27860688) 10656420 10656420 (-38858016) 44647632 (-31640100) (-31640100) 9480864 10491840 (-25180416) (-25180416) (-20983680)
  | 5 => v12 10656420 778315 778315 32459560 (-31640100) 25451285 25451285 4261880 (-13114800) 31475520 31475520 26229600
  | 6 => v12 10656420 778315 778315 32459560 (-31640100) 25451285 25451285 4261880 (-13114800) 31475520 31475520 26229600
  | 7 => v12 (-38858016) 32459560 32459560 9592048 9480864 4261880 4261880 41817968 (-18360720) 44065728 44065728 36721440
  | 8 => v12 10491840 (-13114800) (-13114800) (-18360720) 10491840 (-13114800) (-13114800) (-18360720) 13114800 (-31475520) (-31475520) (-26229600)
  | 9 => v12 (-25180416) 31475520 31475520 44065728 (-25180416) 31475520 31475520 44065728 (-31475520) 75541248 75541248 62951040
  | 10 => v12 (-25180416) 31475520 31475520 44065728 (-25180416) 31475520 31475520 44065728 (-31475520) 75541248 75541248 62951040
  | _ => v12 (-20983680) 26229600 26229600 36721440 (-20983680) 26229600 26229600 36721440 (-26229600) 62951040 62951040 52459200
private def Q2v_e_lt_29_250_rr0_ws : List (ℤ × (Nat → ℤ)) := [(251765, (v12 12 (-7) (-7) 8 (-12) 7 7 (-8) 0 0 0 0)), (524592, (v12 4 (-5) (-5) (-7) 4 (-5) (-5) (-7) 5 (-12) (-12) (-10)))]
private lemma Q2v_e_lt_29_250_rr0_pos : ∀ cw ∈ Q2v_e_lt_29_250_rr0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_e_lt_29_250_rr0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl <;> norm_num
private theorem Q2v_e_lt_29_250_rr0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_e_lt_29_250_rr0 i j == psdSum Q2v_e_lt_29_250_rr0_ws i j)) = true := by decide +kernel
private def Q2v_e_lt_29_250_rr1 : Nat → Nat → ℤ
  | 0 => v12 196391952 11304528 11304528 0 (-170001648) (-14219376) (-14219376) 0 (-2570076) (-12102084) (-12102084) 0
  | 1 => v12 11304528 4607347 (-1508739) 0 (-14219376) (-3162141) 2006765 0 121452 (-1748472) 3934608 0
  | 2 => v12 11304528 (-1508739) 4607347 0 (-14219376) 2006765 (-3162141) 0 121452 3934608 (-1748472) 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-170001648) (-14219376) (-14219376) 0 196391952 11304528 11304528 0 (-2570076) (-12102084) (-12102084) 0
  | 5 => v12 (-14219376) (-3162141) 2006765 0 11304528 4607347 (-1508739) 0 121452 (-1748472) 3934608 0
  | 6 => v12 (-14219376) 2006765 (-3162141) 0 11304528 (-1508739) 4607347 0 121452 3934608 (-1748472) 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 (-2570076) 121452 121452 0 (-2570076) 121452 121452 0 581793 2478987 2478987 0
  | 9 => v12 (-12102084) (-1748472) 3934608 0 (-12102084) (-1748472) 3934608 0 2478987 45380763 (-22816197) 0
  | 10 => v12 (-12102084) 3934608 (-1748472) 0 (-12102084) 3934608 (-1748472) 0 2478987 (-22816197) 45380763 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_e_lt_29_250_rr1_ws : List (ℤ × (Nat → ℤ)) := [(236795, (v12 0 (-1) 1 0 0 (-1) 1 0 0 12 (-12) 0)), (208704, (v12 12 0 0 0 (-12) 0 0 0 0 0 0 0)), (19592, (v12 0 (-12) 12 0 0 12 (-12) 0 0 0 0 0)), (61270, (v12 12 0 0 0 12 0 0 0 (-3) (-12) (-12) 0)), (30363, (v12 12 (-4) (-4) 0 12 (-4) (-4) 0 (-1) (-9) (-9) 0)), (1063496, (v12 (-12) (-1) (-1) 0 12 1 1 0 0 0 0 0))]
private lemma Q2v_e_lt_29_250_rr1_pos : ∀ cw ∈ Q2v_e_lt_29_250_rr1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_e_lt_29_250_rr1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_e_lt_29_250_rr1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_e_lt_29_250_rr1 i j == psdSum Q2v_e_lt_29_250_rr1_ws i j)) = true := by decide +kernel
private def Q1w_e_lt_29_250_cbv0_a : Nat → Nat → ℤ
  | 0 => v6 28053471 0 54272268 40988648 (-54272268) 12650730
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 54272268 0 111579984 88808064 (-111579984) 29412720
  | 3 => v6 40988648 0 88808064 73626784 (-88808064) 25617400
  | 4 => v6 (-54272268) 0 (-111579984) (-88808064) 111579984 (-29412720)
  | _ => v6 12650730 0 29412720 25617400 (-29412720) 9408810
private def Q1w_e_lt_29_250_cbv0_a_ws : List (ℤ × (Nat → ℤ)) := [(474415, (v6 (-7) 0 (-12) (-8) 12 (-2))), (300446, (v6 4 0 12 12 (-12) 5))]
private lemma Q1w_e_lt_29_250_cbv0_a_pos : ∀ cw ∈ Q1w_e_lt_29_250_cbv0_a_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_e_lt_29_250_cbv0_a_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl <;> norm_num
private theorem Q1w_e_lt_29_250_cbv0_a_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_e_lt_29_250_cbv0_a i j == psdSum Q1w_e_lt_29_250_cbv0_a_ws i j)) = true := by decide +kernel
private def Q1w_e_lt_29_250_cbv0_r : Nat → Nat → ℤ
  | 0 => v6 91440378 (-34351444) 627947 10799564 (-19971391) (-85951748)
  | 1 => v6 (-34351444) 137307824 75423812 129220146 (-70795174) 69166736
  | 2 => v6 627947 75423812 55453689 83957029 (-51160951) 16545482
  | 3 => v6 10799564 129220146 83957029 164066958 (-91209421) 34125410
  | 4 => v6 (-19971391) (-70795174) (-51160951) (-91209421) 55722657 (-4184960)
  | _ => v6 (-85951748) 69166736 16545482 34125410 (-4184960) 99899626
private def Q1w_e_lt_29_250_cbv0_r_ws : List (ℤ × (Nat → ℤ)) := [(148423, (v6 3 (-12) (-6) (-1) 4 (-4))), (55661, (v6 (-1) 12 (-5) 11 (-3) 10)), (343133, (v6 (-1) 9 5 12 (-6) 7)), (606689, (v6 7 7 7 12 (-8) (-5))), (416514, (v6 12 (-11) (-5) (-7) 2 (-12)))]
private lemma Q1w_e_lt_29_250_cbv0_r_pos : ∀ cw ∈ Q1w_e_lt_29_250_cbv0_r_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_e_lt_29_250_cbv0_r_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q1w_e_lt_29_250_cbv0_r_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_e_lt_29_250_cbv0_r i j == psdSum Q1w_e_lt_29_250_cbv0_r_ws i j)) = true := by decide +kernel
private def Q1w_e_lt_29_250_d0_r : Nat → Nat → ℤ
  | 0 => v6 3887424 (-3692400) 3887424 (-3692400) (-1198840) (-5831136)
  | 1 => v6 (-3692400) 3934548 (-3692400) 3934548 996234 5538600
  | 2 => v6 3887424 (-3692400) 3887424 (-3692400) (-1198840) (-5831136)
  | 3 => v6 (-3692400) 3934548 (-3692400) 3934548 996234 5538600
  | 4 => v6 (-1198840) 996234 (-1198840) 996234 417197 1798260
  | _ => v6 (-5831136) 5538600 (-5831136) 5538600 1798260 8746704
private def Q1w_e_lt_29_250_d0_r_ws : List (ℤ × (Nat → ℤ)) := [(16184, (v6 8 (-12) 8 (-12) (-1) (-12))), (44557, (v6 (-8) 6 (-8) 6 3 12))]
private lemma Q1w_e_lt_29_250_d0_r_pos : ∀ cw ∈ Q1w_e_lt_29_250_d0_r_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_e_lt_29_250_d0_r_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl <;> norm_num
private theorem Q1w_e_lt_29_250_d0_r_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_e_lt_29_250_d0_r i j == psdSum Q1w_e_lt_29_250_d0_r_ws i j)) = true := by decide +kernel
private def Q1w_e_lt_29_250_he_a : Nat → Nat → ℤ
  | 0 => v6 12147364 0 14638748 (-17947384) 6188832 (-20089584)
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 14638748 0 17841956 (-22218328) 8324304 (-24360528)
  | 3 => v6 (-17947384) 0 (-22218328) 28249859 (-11688177) 30124284
  | 4 => v6 6188832 0 8324304 (-11688177) 6888411 (-10884852)
  | _ => v6 (-20089584) 0 (-24360528) 30124284 (-10884852) 33337584
private def Q1w_e_lt_29_250_he_a_ws : List (ℤ × (Nat → ℤ)) := [(53555, (v6 8 0 8 (-7) (-3) (-12))), (177956, (v6 7 0 9 (-12) 6 (-12)))]
private lemma Q1w_e_lt_29_250_he_a_pos : ∀ cw ∈ Q1w_e_lt_29_250_he_a_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_e_lt_29_250_he_a_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl <;> norm_num
private theorem Q1w_e_lt_29_250_he_a_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_e_lt_29_250_he_a i j == psdSum Q1w_e_lt_29_250_he_a_ws i j)) = true := by decide +kernel
private def Q1w_e_lt_29_250_he_r : Nat → Nat → ℤ
  | 0 => v6 46515291 8224664 (-45928965) (-14886400) 2944161 2719480
  | 1 => v6 8224664 40988419 (-14886400) 35210653 (-33833228) (-30388704)
  | 2 => v6 (-45928965) (-14886400) 46515291 8224664 2944161 2719480
  | 3 => v6 (-14886400) 35210653 8224664 40988419 (-33833228) (-30388704)
  | 4 => v6 2944161 (-33833228) 2944161 (-33833228) 30140715 26546696
  | _ => v6 2719480 (-30388704) 2719480 (-30388704) 26546696 26245952
private def Q1w_e_lt_29_250_he_r_ws : List (ℤ × (Nat → ℤ)) := [(320987, (v6 12 3 (-12) (-3) 0 0)), (93544, (v6 1 (-10) 1 (-10) 8 12)), (199619, (v6 1 (-12) 1 (-12) 11 8))]
private lemma Q1w_e_lt_29_250_he_r_pos : ∀ cw ∈ Q1w_e_lt_29_250_he_r_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_e_lt_29_250_he_r_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q1w_e_lt_29_250_he_r_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_e_lt_29_250_he_r i j == psdSum Q1w_e_lt_29_250_he_r_ws i j)) = true := by decide +kernel
private def cert_e_lt_29_250 (g : R4) : ℤ :=
  term_target_e_ge_29_250 197336 g +
  term_he_c 66337255 .a .r .r false false true g +
  term_he_c 122164439 .a .r .r false true true g +
  term_he_c 76407720 .r .r .r false false true g +
  term_maxedge_c 124566736 .a .b .a false true g +
  term_maxedge_c 165946172 .a .b .r false false g +
  term_maxedge_c 130607667 .a .r .a false true g +
  term_fcut_xR1_A_c 5908008 .b g +
  term_fcut_xR1_A_c 1126037 .r g +
  term_fcut_ARx_c 3004559 .r g +
  term_cb3_012_c 18374013 .a .a .b g +
  term_cb3_012_c 228716774 .a .a .r g +
  term_cb3_012_c 25261442 .a .b .r g +
  term_cb3_v01_c 127615531 .a .r .a false true g +
  term_cb3_v01_c 47957606 .a .r .b false false g +
  term_cb3_v01_c 300388989 .a .r .b false true g +
  term_cb3_v01_c 76439274 .a .r .b true false g +
  term_cb3_v01_c 98540261 .a .r .b true true g +
  term_cb3_v01_c 856425690 .a .r .r true true g +
  term_cb3_v01_c 190917666 .r .r .b false false g +
  term_cb3_v01_c 660337618 .r .r .b false true g +
  term_cb3_v01_c 173926941 .r .r .r true true g +
  term_Rv01_c 18745586 .a .a g +
  term_R01_c 5771868 .a .b g +
  term_Rv01_c 24591448 .a .r g +
  term_Rv01_c 9948731 .r .r g +
  term_Q0v Q0v_e_lt_29_250 g +
  term_Q2v_all Q2v_e_lt_29_250_aa0 Q2v_e_lt_29_250_ab0 Q2v_e_lt_29_250_ab1 Q2v_e_lt_29_250_ar0 Q2v_e_lt_29_250_ar1 Q2v_e_lt_29_250_rr0 Q2v_e_lt_29_250_rr1 g +
  term_Q1w_cbv0 .a Q1w_e_lt_29_250_cbv0_a g +
  term_Q1w_cbv0 .r Q1w_e_lt_29_250_cbv0_r g +
  term_Q1w_d0 .r Q1w_e_lt_29_250_d0_r g +
  term_Q1w_he .a Q1w_e_lt_29_250_he_a g +
  term_Q1w_he .r Q1w_e_lt_29_250_he_r g

set_option maxHeartbeats 4000000 in
private theorem cert_e_lt_29_250_neg : allCanons.all (fun g => isNegInt (symEval cert_e_lt_29_250 g)) = true := by decide +kernel

private lemma sum_cert_e_lt_29_250_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hB : ∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (hcomp_lb : ∀ U : Set V, 2 * U.ncard ≤ Fintype.card V → 2 * (Fintype.card V - U.ncard) ^ 2 < 25 * (G.induce (Set.univ \ U)).edgeSet.ncard)
    (hcut_all : ∀ u v : V, G.Adj u v → Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) → Fintype.card V ^ 2 * (G.neighborSet v).ncard < 25 * (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard * (Fintype.card V - 2 * (G.neighborSet u).ncard))
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (hmax : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (hneg : 29 * Fintype.card V ^ 2 ≤ 250 * G.edgeSet.ncard) :
    0 ≤ ∑ f : Fin 4 → V, cert_e_lt_29_250 (ofVerts G u v f) := by
  have _ := hH; have _ := hα; have _ := hB; have _ := hB3; have _ := hcomp_lb; have _ := hcut_all; have _ := hmax
  dsimp only [cert_e_lt_29_250]
  exact (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum_target_e_ge_29_250_nonneg G u v 197336 (by norm_num) hneg) (sum_term_he_c_nonneg G hTF u v huv hcov 66337255 (by norm_num) .a .r .r false false true)) (sum_term_he_c_nonneg G hTF u v huv hcov 122164439 (by norm_num) .a .r .r false true true)) (sum_term_he_c_nonneg G hTF u v huv hcov 76407720 (by norm_num) .r .r .r false false true)) (sum_term_maxedge_c_nonneg G hTF u v huv hmax 124566736 (by norm_num) .a .b .a false true)) (sum_term_maxedge_c_nonneg G hTF u v huv hmax 165946172 (by norm_num) .a .b .r false false)) (sum_term_maxedge_c_nonneg G hTF u v huv hmax 130607667 (by norm_num) .a .r .a false true)) (sum_term_fcut_xR1_A_c_nonneg G hTF hH hα u v huv hcov 5908008 (by norm_num) .b)) (sum_term_fcut_xR1_A_c_nonneg G hTF hH hα u v huv hcov 1126037 (by norm_num) .r)) (sum_term_fcut_ARx_c_nonneg G hTF hH hB u v huv hcov 3004559 (by norm_num) .r (by intro h; cases h))) (sum_term_cb3_012_c_nonneg G hB3 u v 18374013 (by norm_num) .a .a .b)) (sum_term_cb3_012_c_nonneg G hB3 u v 228716774 (by norm_num) .a .a .r)) (sum_term_cb3_012_c_nonneg G hB3 u v 25261442 (by norm_num) .a .b .r)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 127615531 (by norm_num) .a .r .a (by intro h; cases h) (by intro h; cases h) false true)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 47957606 (by norm_num) .a .r .b (by intro h; cases h) (by intro h; cases h) false false)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 300388989 (by norm_num) .a .r .b (by intro h; cases h) (by intro h; cases h) false true)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 76439274 (by norm_num) .a .r .b (by intro h; cases h) (by intro h; cases h) true false)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 98540261 (by norm_num) .a .r .b (by intro h; cases h) (by intro h; cases h) true true)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 856425690 (by norm_num) .a .r .r (by intro h; cases h) (by intro h; cases h) true true)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 190917666 (by norm_num) .r .r .b (by intro h; cases h) (by intro h; cases h) false false)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 660337618 (by norm_num) .r .r .b (by intro h; cases h) (by intro h; cases h) false true)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 173926941 (by norm_num) .r .r .r (by intro h; cases h) (by intro h; cases h) true true)) (sum_term_Rv01_c_nonneg G hTF hB3 hcomp_lb u v huv 18745586 (by norm_num) .a .a (by intro h; cases h) (by intro h; cases h))) (sum_term_R01_c_nonneg G hB hcomp_lb u v 5771868 (by norm_num) .a .b)) (sum_term_Rv01_c_nonneg G hTF hB3 hcomp_lb u v huv 24591448 (by norm_num) .a .r (by intro h; cases h) (by intro h; cases h))) (sum_term_Rv01_c_nonneg G hTF hB3 hcomp_lb u v huv 9948731 (by norm_num) .r .r (by intro h; cases h) (by intro h; cases h))) (sum_term_Q0v_nonneg G u v Q0v_e_lt_29_250 Q0v_e_lt_29_250_ws Q0v_e_lt_29_250_pos Q0v_e_lt_29_250_eq)) (sum_term_Q2v_all_nonneg G u v Q2v_e_lt_29_250_aa0 Q2v_e_lt_29_250_ab0 Q2v_e_lt_29_250_ab1 Q2v_e_lt_29_250_ar0 Q2v_e_lt_29_250_ar1 Q2v_e_lt_29_250_rr0 Q2v_e_lt_29_250_rr1 (Q2v_psd_nonneg G u v Q2v_e_lt_29_250_aa0 Q2v_e_lt_29_250_aa0_ws Q2v_e_lt_29_250_aa0_pos Q2v_e_lt_29_250_aa0_eq) (Q2v_psd_nonneg G u v Q2v_e_lt_29_250_ab0 Q2v_e_lt_29_250_ab0_ws Q2v_e_lt_29_250_ab0_pos Q2v_e_lt_29_250_ab0_eq) (Q2v_psd_nonneg G u v Q2v_e_lt_29_250_ab1 Q2v_e_lt_29_250_ab1_ws Q2v_e_lt_29_250_ab1_pos Q2v_e_lt_29_250_ab1_eq) (Q2v_psd_nonneg G u v Q2v_e_lt_29_250_ar0 Q2v_e_lt_29_250_ar0_ws Q2v_e_lt_29_250_ar0_pos Q2v_e_lt_29_250_ar0_eq) (Q2v_psd_nonneg G u v Q2v_e_lt_29_250_ar1 Q2v_e_lt_29_250_ar1_ws Q2v_e_lt_29_250_ar1_pos Q2v_e_lt_29_250_ar1_eq) (Q2v_psd_nonneg G u v Q2v_e_lt_29_250_rr0 Q2v_e_lt_29_250_rr0_ws Q2v_e_lt_29_250_rr0_pos Q2v_e_lt_29_250_rr0_eq) (Q2v_psd_nonneg G u v Q2v_e_lt_29_250_rr1 Q2v_e_lt_29_250_rr1_ws Q2v_e_lt_29_250_rr1_pos Q2v_e_lt_29_250_rr1_eq))) (sum_term_Q1w_cbv0_nonneg G hTF hB u v huv .a (by intro h; cases h) Q1w_e_lt_29_250_cbv0_a Q1w_e_lt_29_250_cbv0_a_ws Q1w_e_lt_29_250_cbv0_a_pos Q1w_e_lt_29_250_cbv0_a_eq)) (sum_term_Q1w_cbv0_nonneg G hTF hB u v huv .r (by intro h; cases h) Q1w_e_lt_29_250_cbv0_r Q1w_e_lt_29_250_cbv0_r_ws Q1w_e_lt_29_250_cbv0_r_pos Q1w_e_lt_29_250_cbv0_r_eq)) (sum_term_Q1w_d0_nonneg G hTF hα u v .r Q1w_e_lt_29_250_d0_r Q1w_e_lt_29_250_d0_r_ws Q1w_e_lt_29_250_d0_r_pos Q1w_e_lt_29_250_d0_r_eq)) (sum_term_Q1w_he_nonneg G hTF u v huv hcov .a Q1w_e_lt_29_250_he_a Q1w_e_lt_29_250_he_a_ws Q1w_e_lt_29_250_he_a_pos Q1w_e_lt_29_250_he_a_eq)) (sum_term_Q1w_he_nonneg G hTF u v huv hcov .r Q1w_e_lt_29_250_he_r Q1w_e_lt_29_250_he_r_ws Q1w_e_lt_29_250_he_r_pos Q1w_e_lt_29_250_he_r_eq))

private theorem bound_e_lt_29_250 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hB : ∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (hcomp_lb : ∀ U : Set V, 2 * U.ncard ≤ Fintype.card V → 2 * (Fintype.card V - U.ncard) ^ 2 < 25 * (G.induce (Set.univ \ U)).edgeSet.ncard)
    (hcut_all : ∀ u v : V, G.Adj u v → Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) → Fintype.card V ^ 2 * (G.neighborSet v).ncard < 25 * (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard * (Fintype.card V - 2 * (G.neighborSet u).ncard))
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (hmax : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard) :
    250 * G.edgeSet.ncard < 29 * Fintype.card V ^ 2 := by
  by_contra hneg
  push Not at hneg
  have hcov_vu : Fintype.card V < 2 * ((G.neighborSet v).ncard + (G.neighborSet u).ncard) := by omega
  have hmax_vu : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet v).ncard + (G.neighborSet u).ncard := by
    intro x y hxy; have := hmax x y hxy; omega
  have hneg_vu := hneg
  exact flagR4_refute G hTF hn u v huv cert_e_lt_29_250
    (sum_cert_e_lt_29_250_nonneg G hTF hH hα hB hB3 hcomp_lb hcut_all u v huv hcov hmax hneg)
    (sum_cert_e_lt_29_250_nonneg G hTF hH hα hB hB3 hcomp_lb hcut_all v u huv.symm hcov_vu hmax_vu hneg_vu)
    cert_e_lt_29_250_neg

private def Q0v_e_gt_1_10 : Nat → Nat → ℤ
  | 0 => v16 128288509 4974775 7706381 (-30614662) (-153458465) 4974775 7706381 (-108914831) 24983558 164595135 (-30614662) (-153458465) 24983558 164595135 761288 (-37422764)
  | 1 => v16 4974775 3787565 2483013 (-4349464) 9823369 3787565 2483013 4974775 (-4349464) 9823369 (-4349464) 9823369 (-4349464) 9823369 (-1996610) (-1918572)
  | 2 => v16 7706381 2483013 7994412 2427004 (-4881018) 2483013 7994412 7706381 2427004 (-4881018) 2427004 (-4881018) 2427004 (-4881018) 1330590 (-48023872)
  | 3 => v16 (-30614662) (-4349464) 2427004 29107894 (-4254828) (-4349464) 2427004 24983558 14850730 (-55315468) 29107894 (-4254828) 14850730 (-55315468) (-20172848) (-545104)
  | 4 => v16 (-153458465) 9823369 (-4881018) (-4254828) 490528130 9823369 (-4881018) 164595135 (-55315468) (-386122270) (-4254828) 490528130 (-55315468) (-386122270) 7958264 52128840
  | 5 => v16 4974775 3787565 2483013 (-4349464) 9823369 3787565 2483013 4974775 (-4349464) 9823369 (-4349464) 9823369 (-4349464) 9823369 (-1996610) (-1918572)
  | 6 => v16 7706381 2483013 7994412 2427004 (-4881018) 2483013 7994412 7706381 2427004 (-4881018) 2427004 (-4881018) 2427004 (-4881018) 1330590 (-48023872)
  | 7 => v16 (-108914831) 4974775 7706381 24983558 164595135 4974775 7706381 128288509 (-30614662) (-153458465) 24983558 164595135 (-30614662) (-153458465) 761288 (-37422764)
  | 8 => v16 24983558 (-4349464) 2427004 14850730 (-55315468) (-4349464) 2427004 (-30614662) 29107894 (-4254828) 14850730 (-55315468) 29107894 (-4254828) (-20172848) (-545104)
  | 9 => v16 164595135 9823369 (-4881018) (-55315468) (-386122270) 9823369 (-4881018) (-153458465) (-4254828) 490528130 (-55315468) (-386122270) (-4254828) 490528130 7958264 52128840
  | 10 => v16 (-30614662) (-4349464) 2427004 29107894 (-4254828) (-4349464) 2427004 24983558 14850730 (-55315468) 29107894 (-4254828) 14850730 (-55315468) (-20172848) (-545104)
  | 11 => v16 (-153458465) 9823369 (-4881018) (-4254828) 490528130 9823369 (-4881018) 164595135 (-55315468) (-386122270) (-4254828) 490528130 (-55315468) (-386122270) 7958264 52128840
  | 12 => v16 24983558 (-4349464) 2427004 14850730 (-55315468) (-4349464) 2427004 (-30614662) 29107894 (-4254828) 14850730 (-55315468) 29107894 (-4254828) (-20172848) (-545104)
  | 13 => v16 164595135 9823369 (-4881018) (-55315468) (-386122270) 9823369 (-4881018) (-153458465) (-4254828) 490528130 (-55315468) (-386122270) (-4254828) 490528130 7958264 52128840
  | 14 => v16 761288 (-1996610) 1330590 (-20172848) 7958264 (-1996610) 1330590 761288 (-20172848) 7958264 (-20172848) 7958264 (-20172848) 7958264 50354186 (-88817160)
  | _ => v16 (-37422764) (-1918572) (-48023872) (-545104) 52128840 (-1918572) (-48023872) (-37422764) (-545104) 52128840 (-545104) 52128840 (-545104) 52128840 (-88817160) 447418944
private def Q0v_e_gt_1_10_ws : List (ℤ × (Nat → ℤ)) := [(965083, (v16 10 0 0 (-2) (-20) 0 0 (-10) 2 20 (-2) (-20) 2 20 0 0)), (849257, (v16 3 1 3 0 (-1) 1 3 3 0 (-1) 0 (-1) 0 (-1) 2 (-20))), (130730, (v16 (-13) 0 0 5 (-20) 0 0 13 (-5) 20 5 (-20) (-5) 20 0 0)), (127826, (v16 (-3) (-4) 1 12 (-20) (-4) 1 (-3) 12 (-20) 12 (-20) 12 (-20) (-5) (-12))), (223273, (v16 2 2 1 4 1 2 1 2 4 1 4 1 4 1 (-14) 20))]
private lemma Q0v_e_gt_1_10_pos : ∀ cw ∈ Q0v_e_gt_1_10_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q0v_e_gt_1_10_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q0v_e_gt_1_10_eq : (List.range 16).all (fun i => (List.range 16).all (fun j => Q0v_e_gt_1_10 i j == psdSum Q0v_e_gt_1_10_ws i j)) = true := by decide +kernel
private def Q2v_e_gt_1_10_aa0 : Nat → Nat → ℤ
  | 0 => v12 3234192 0 0 0 (-3718616) (-590950) (-590950) (-1859878) 420096 (-2163314) (-2163314) 216046
  | 1 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-3718616) 0 0 0 33993808 (-12241452) (-12241452) 19395980 (-26540320) 31206644 31206644 (-9640204)
  | 5 => v12 (-590950) 0 0 0 (-12241452) 68992504 (-57518046) (-7247817) 11244808 240949117 (-265093083) 3999677
  | 6 => v12 (-590950) 0 0 0 (-12241452) (-57518046) 68992504 (-7247817) 11244808 (-265093083) 240949117 3999677
  | 7 => v12 (-1859878) 0 0 0 19395980 (-7247817) (-7247817) 11711643 (-15316928) 17779265 17779265 (-5252985)
  | 8 => v12 420096 0 0 0 (-26540320) 11244808 11244808 (-15316928) 22907040 (-25475344) (-25475344) 8292392
  | 9 => v12 (-2163314) 0 0 0 31206644 240949117 (-265093083) 17779265 (-25475344) 1041317995 (-982850805) (-9295151)
  | 10 => v12 (-2163314) 0 0 0 31206644 (-265093083) 240949117 17779265 (-25475344) (-982850805) 1041317995 (-9295151)
  | _ => v12 216046 0 0 0 (-9640204) 3999677 3999677 (-5252985) 8292392 (-9295151) (-9295151) 3152849
private def Q2v_e_gt_1_10_aa0_ws : List (ℤ × (Nat → ℤ)) := [(2530211, (v12 0 0 0 0 0 5 (-5) 0 0 20 (-20) 0)), (32414, (v12 6 0 0 0 (-20) 5 5 (-14) 12 (-16) (-16) 3)), (15532, (v12 11 0 0 0 12 (-13) (-13) 10 (-20) 16 16 (-6))), (46979, (v12 (-2) 0 0 0 20 (-7) (-7) 9 (-16) 19 19 (-7)))]
private lemma Q2v_e_gt_1_10_aa0_pos : ∀ cw ∈ Q2v_e_gt_1_10_aa0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_e_gt_1_10_aa0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_e_gt_1_10_aa0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_e_gt_1_10_aa0 i j == psdSum Q2v_e_gt_1_10_aa0_ws i j)) = true := by decide +kernel
private def Q2v_e_gt_1_10_ab0 : Nat → Nat → ℤ
  | 0 => v12 6985077 18571775 0 0 6985077 0 18571775 0 (-39361715) 58133472 58133472 (-31254292)
  | 1 => v12 18571775 119577293 0 0 18571775 0 119577293 0 (-210898777) 337630520 337630520 (-196320716)
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 6985077 18571775 0 0 6985077 0 18571775 0 (-39361715) 58133472 58133472 (-31254292)
  | 5 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 6 => v12 18571775 119577293 0 0 18571775 0 119577293 0 (-210898777) 337630520 337630520 (-196320716)
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 (-39361715) (-210898777) 0 0 (-39361715) 0 (-210898777) 0 384959253 (-623475920) (-623475920) 389003064
  | 9 => v12 58133472 337630520 0 0 58133472 0 337630520 0 (-623475920) 1111782492 1111782492 (-887553352)
  | 10 => v12 58133472 337630520 0 0 58133472 0 337630520 0 (-623475920) 1111782492 1111782492 (-887553352)
  | _ => v12 (-31254292) (-196320716) 0 0 (-31254292) 0 (-196320716) 0 389003064 (-887553352) (-887553352) 1055320359
private def Q2v_e_gt_1_10_ab0_ws : List (ℤ × (Nat → ℤ)) := [(297932, (v12 4 10 0 0 4 0 10 0 (-20) 19 19 11)), (1090947, (v12 0 8 0 0 0 0 8 0 (-12) 20 20 (-11))), (2218165, (v12 (-1) (-3) 0 0 (-1) 0 (-3) 0 7 (-16) (-16) 20))]
private lemma Q2v_e_gt_1_10_ab0_pos : ∀ cw ∈ Q2v_e_gt_1_10_ab0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_e_gt_1_10_ab0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q2v_e_gt_1_10_ab0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_e_gt_1_10_ab0 i j == psdSum Q2v_e_gt_1_10_ab0_ws i j)) = true := by decide +kernel
private def Q2v_e_gt_1_10_ab1 : Nat → Nat → ℤ
  | 0 => v12 214168284 136700800 0 0 41645396 0 (-46804520) 0 179586080 (-243872700) (-583579660) 0
  | 1 => v12 136700800 157538974 0 0 (-46804520) 0 (-116010914) 0 36736760 153274990 (-389779490) 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 41645396 (-46804520) 0 0 214168284 0 136700800 0 179586080 (-583579660) (-243872700) 0
  | 5 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 6 => v12 (-46804520) (-116010914) 0 0 136700800 0 157538974 0 36736760 (-389779490) 153274990 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 179586080 36736760 0 0 179586080 0 36736760 0 392120920 (-724919800) (-724919800) 0
  | 9 => v12 (-243872700) 153274990 0 0 (-583579660) 0 (-389779490) 0 (-724919800) 2055621470 917262270 0
  | 10 => v12 (-583579660) (-389779490) 0 0 (-243872700) 0 153274990 0 (-724919800) 917262270 2055621470 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_e_gt_1_10_ab1_ws : List (ℤ × (Nat → ℤ)) := [(3523320, (v12 (-6) (-2) 0 0 (-6) 0 (-2) 0 (-9) 20 20 0)), (869129, (v12 8 9 0 0 (-8) 0 (-9) 0 0 20 (-20) 0)), (99071, (v12 12 (-3) 0 0 (-12) 0 3 0 0 (-20) 20 0)), (266830, (v12 (-2) (-5) 0 0 (-2) 0 (-5) 0 20 (-17) (-17) 0)), (454749, (v12 (-6) (-12) 0 0 6 0 12 0 0 (-20) 20 0))]
private lemma Q2v_e_gt_1_10_ab1_pos : ∀ cw ∈ Q2v_e_gt_1_10_ab1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_e_gt_1_10_ab1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_e_gt_1_10_ab1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_e_gt_1_10_ab1 i j == psdSum Q2v_e_gt_1_10_ab1_ws i j)) = true := by decide +kernel
private def Q2v_e_gt_1_10_ar0 : Nat → Nat → ℤ
  | 0 => v12 160341607 (-453355359) 0 0 70697929 (-83091876) 76620358 (-251135539) 163540227 (-587855924) (-303743711) 226006905
  | 1 => v12 (-453355359) 1332566014 0 0 (-212889415) 216919758 (-205188668) 794781885 (-492146781) 1661452381 917954019 (-559339528)
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 70697929 (-212889415) 0 0 84719941 (-72170644) (-8977066) (-94274313) 113386213 (-310788298) (-320484991) 272053823
  | 5 => v12 (-83091876) 216919758 0 0 (-72170644) 91917223 (-21679212) 67718248 (-90020184) 348635366 227137995 (-266069360)
  | 6 => v12 76620358 (-205188668) 0 0 (-8977066) (-21679212) 80659704 (-128757522) 34197266 (-246280610) 49684962 (-54959184)
  | 7 => v12 (-251135539) 794781885 0 0 (-94274313) 67718248 (-128757522) 564733395 (-282323539) 876056466 454318471 (-77081731)
  | 8 => v12 163540227 (-492146781) 0 0 113386213 (-90020184) 34197266 (-282323539) 218661595 (-630622394) (-509203955) 348203999
  | 9 => v12 (-587855924) 1661452381 0 0 (-310788298) 348635366 (-246280610) 876056466 (-630622394) 2232255775 1267549748 (-1040713089)
  | 10 => v12 (-303743711) 917954019 0 0 (-320484991) 227137995 49684962 454318471 (-509203955) 1267549748 1441887302 (-1133273911)
  | _ => v12 226006905 (-559339528) 0 0 272053823 (-266069360) (-54959184) (-77081731) 348203999 (-1040713089) (-1133273911) 1309617606
private def Q2v_e_gt_1_10_ar0_ws : List (ℤ × (Nat → ℤ)) := [(4594969, (v12 5 (-13) 0 0 3 (-4) 2 (-5) 5 (-20) (-11) 13)), (833010, (v12 (-5) 20 0 0 (-5) 2 0 17 (-9) 17 20 1)), (285109, (v12 8 (-20) 0 0 (-6) 5 8 (-16) 4 (-16) 3 (-12))), (1176178, (v12 (-2) 7 0 0 3 (-1) (-6) 8 2 5 (-18) 20)), (422611, (v12 2 (-11) 0 0 2 4 (-2) (-12) 8 (-11) (-20) 7))]
private lemma Q2v_e_gt_1_10_ar0_pos : ∀ cw ∈ Q2v_e_gt_1_10_ar0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_e_gt_1_10_ar0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_e_gt_1_10_ar0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_e_gt_1_10_ar0 i j == psdSum Q2v_e_gt_1_10_ar0_ws i j)) = true := by decide +kernel
private def Q2v_e_gt_1_10_ar1 : Nat → Nat → ℤ
  | 0 => v12 1197971280 (-1367739510) 0 0 (-262396840) (-393094800) 74442190 0 (-479828090) (-2118557190) 1895230620 0
  | 1 => v12 (-1367739510) 1780719045 0 0 (-62750920) 1079961900 (-222327455) 0 445554655 2988582105 (-2321599740) 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-262396840) (-62750920) 0 0 656530864 (-957417296) 210756512 0 274187480 (-478028600) (-154240936) 0
  | 5 => v12 (-393094800) 1079961900 0 0 (-957417296) 1946729664 (-419954188) 0 (-137093740) 2336187180 (-1076324616) 0
  | 6 => v12 74442190 (-222327455) 0 0 210756512 (-419954188) 90689641 0 34273435 (-488720755) 216651832 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 (-479828090) 445554655 0 0 274187480 (-137093740) 34273435 0 239914045 582648395 (-685468700) 0
  | 9 => v12 (-2118557190) 2988582105 0 0 (-478028600) 2336187180 (-488720755) 0 582648395 5228044845 (-3761882580) 0
  | 10 => v12 1895230620 (-2321599740) 0 0 (-154240936) (-1076324616) 216651832 0 (-685468700) (-3761882580) 3111927084 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_e_gt_1_10_ar1_ws : List (ℤ × (Nat → ℤ)) := [(4896205, (v12 14 (-13) 0 0 (-8) 4 (-1) 0 (-7) (-17) 20 0)), (9532604, (v12 5 (-10) 0 0 6 (-14) 3 0 0 (-20) 11 0))]
private lemma Q2v_e_gt_1_10_ar1_pos : ∀ cw ∈ Q2v_e_gt_1_10_ar1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_e_gt_1_10_ar1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl <;> norm_num
private theorem Q2v_e_gt_1_10_ar1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_e_gt_1_10_ar1 i j == psdSum Q2v_e_gt_1_10_ar1_ws i j)) = true := by decide +kernel
private def Q2v_e_gt_1_10_rr0 : Nat → Nat → ℤ
  | 0 => v12 658203680 (-517477354) (-517477354) (-121017466) (-302227400) 220830454 220830454 (-709593854) 118658760 (-355976280) (-355976280) (-593293800)
  | 1 => v12 (-517477354) 722224015 722224015 130487596 220830454 (-475018265) (-475018265) 561688504 (-98882300) 296646900 296646900 494411500
  | 2 => v12 (-517477354) 722224015 722224015 130487596 220830454 (-475018265) (-475018265) 561688504 (-98882300) 296646900 296646900 494411500
  | 3 => v12 (-121017466) 130487596 130487596 1534119460 (-709593854) 561688504 561688504 403973620 (-276870440) 830611320 830611320 1384352200
  | 4 => v12 (-302227400) 220830454 220830454 (-709593854) 658203680 (-517477354) (-517477354) (-121017466) 118658760 (-355976280) (-355976280) (-593293800)
  | 5 => v12 220830454 (-475018265) (-475018265) 561688504 (-517477354) 722224015 722224015 130487596 (-98882300) 296646900 296646900 494411500
  | 6 => v12 220830454 (-475018265) (-475018265) 561688504 (-517477354) 722224015 722224015 130487596 (-98882300) 296646900 296646900 494411500
  | 7 => v12 (-709593854) 561688504 561688504 403973620 (-121017466) 130487596 130487596 1534119460 (-276870440) 830611320 830611320 1384352200
  | 8 => v12 118658760 (-98882300) (-98882300) (-276870440) 118658760 (-98882300) (-98882300) (-276870440) 79105840 (-237317520) (-237317520) (-395529200)
  | 9 => v12 (-355976280) 296646900 296646900 830611320 (-355976280) 296646900 296646900 830611320 (-237317520) 711952560 711952560 1186587600
  | 10 => v12 (-355976280) 296646900 296646900 830611320 (-355976280) 296646900 296646900 830611320 (-237317520) 711952560 711952560 1186587600
  | _ => v12 (-593293800) 494411500 494411500 1384352200 (-593293800) 494411500 494411500 1384352200 (-395529200) 1186587600 1186587600 1977646000
private def Q2v_e_gt_1_10_rr0_ws : List (ℤ × (Nat → ℤ)) := [(677377, (v12 (-20) 18 18 (-9) 20 (-18) (-18) 9 0 0 0 0)), (633962, (v12 0 (-20) (-20) 10 0 20 20 (-10) 0 0 0 0)), (916712, (v12 13 (-4) (-4) 20 (-13) 4 4 (-20) 0 0 0 0)), (277247, (v12 (-14) 20 20 17 14 (-20) (-20) (-17) 0 0 0 0)), (4944115, (v12 (-6) 5 5 14 (-6) 5 5 14 (-4) 12 12 20))]
private lemma Q2v_e_gt_1_10_rr0_pos : ∀ cw ∈ Q2v_e_gt_1_10_rr0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_e_gt_1_10_rr0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_e_gt_1_10_rr0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_e_gt_1_10_rr0 i j == psdSum Q2v_e_gt_1_10_rr0_ws i j)) = true := by decide +kernel
private def Q2v_e_gt_1_10_rr1 : Nat → Nat → ℤ
  | 0 => v12 1591465280 436247110 436247110 0 (-1428673560) (-610666810) (-610666810) 0 52325910 (-116279800) (-116279800) 0
  | 1 => v12 436247110 2682344823 (-1515648753) 0 (-610666810) (-710828997) (-82110573) 0 (-56063475) 1211903220 (-962732220) 0
  | 2 => v12 436247110 (-1515648753) 2682344823 0 (-610666810) (-82110573) (-710828997) 0 (-56063475) (-962732220) 1211903220 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-1428673560) (-610666810) (-610666810) 0 1591465280 436247110 436247110 0 52325910 (-116279800) (-116279800) 0
  | 5 => v12 (-610666810) (-710828997) (-82110573) 0 436247110 2682344823 (-1515648753) 0 (-56063475) 1211903220 (-962732220) 0
  | 6 => v12 (-610666810) (-82110573) (-710828997) 0 436247110 (-1515648753) 2682344823 0 (-56063475) (-962732220) 1211903220 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 52325910 (-56063475) (-56063475) 0 52325910 (-56063475) (-56063475) 0 33638085 (-74751300) (-74751300) 0
  | 9 => v12 (-116279800) 1211903220 (-962732220) 0 (-116279800) 1211903220 (-962732220) 0 (-74751300) 1511176800 (-1178948800) 0
  | 10 => v12 (-116279800) (-962732220) 1211903220 0 (-116279800) (-962732220) 1211903220 0 (-74751300) (-1178948800) 1511176800 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_e_gt_1_10_rr1_ws : List (ℤ × (Nat → ℤ)) := [(522395, (v12 6 20 20 0 (-6) (-20) (-20) 0 0 0 0 0)), (657184, (v12 (-20) 7 7 0 20 (-7) (-7) 0 0 0 0 0)), (3016695, (v12 0 (-20) 20 0 0 20 (-20) 0 0 0 0 0)), (3070974, (v12 (-20) (-9) (-9) 0 20 9 9 0 0 0 0 0)), (415285, (v12 14 (-15) (-15) 0 14 (-15) (-15) 0 9 (-20) (-20) 0)), (1822172, (v12 0 (-18) 18 0 0 (-18) 18 0 0 (-20) 20 0)), (1540485, (v12 0 (-14) 14 0 0 (-14) 14 0 0 (-20) 20 0))]
private lemma Q2v_e_gt_1_10_rr1_pos : ∀ cw ∈ Q2v_e_gt_1_10_rr1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_e_gt_1_10_rr1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_e_gt_1_10_rr1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_e_gt_1_10_rr1 i j == psdSum Q2v_e_gt_1_10_rr1_ws i j)) = true := by decide +kernel
private def Q1w_e_gt_1_10_cbv0_a : Nat → Nat → ℤ
  | 0 => v6 176565507 0 (-88687212) 22852041 (-177245745) 305551740
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 (-88687212) 0 49630192 6440724 69838940 (-110266640)
  | 3 => v6 22852041 0 6440724 66122430 (-90584652) 191858400
  | 4 => v6 (-177245745) 0 69838940 (-90584652) 250370662 (-469843480)
  | _ => v6 305551740 0 (-110266640) 191858400 (-469843480) 896044000
private def Q1w_e_gt_1_10_cbv0_a_ws : List (ℤ × (Nat → ℤ)) := [(287259, (v6 (-8) 0 8 13 (-7) 20)), (1952851, (v6 9 0 (-4) 3 (-11) 20))]
private lemma Q1w_e_gt_1_10_cbv0_a_pos : ∀ cw ∈ Q1w_e_gt_1_10_cbv0_a_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_e_gt_1_10_cbv0_a_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl <;> norm_num
private theorem Q1w_e_gt_1_10_cbv0_a_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_e_gt_1_10_cbv0_a i j == psdSum Q1w_e_gt_1_10_cbv0_a_ws i j)) = true := by decide +kernel
private def Q1w_e_gt_1_10_cbv0_r : Nat → Nat → ℤ
  | 0 => v6 744243075 (-992324100) (-545778255) (-347313435) 248081025 (-744243075)
  | 1 => v6 (-992324100) 1323098800 727704340 463084580 (-330774700) 992324100
  | 2 => v6 (-545778255) 727704340 400237387 254696519 (-181926085) 545778255
  | 3 => v6 (-347313435) 463084580 254696519 162079603 (-115771145) 347313435
  | 4 => v6 248081025 (-330774700) (-181926085) (-115771145) 82693675 (-248081025)
  | _ => v6 (-744243075) 992324100 545778255 347313435 (-248081025) 744243075
private def Q1w_e_gt_1_10_cbv0_r_ws : List (ℤ × (Nat → ℤ)) := [(3307747, (v6 15 (-20) (-11) (-7) 5 (-15)))]
private lemma Q1w_e_gt_1_10_cbv0_r_pos : ∀ cw ∈ Q1w_e_gt_1_10_cbv0_r_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_e_gt_1_10_cbv0_r_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl <;> norm_num
private theorem Q1w_e_gt_1_10_cbv0_r_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_e_gt_1_10_cbv0_r i j == psdSum Q1w_e_gt_1_10_cbv0_r_ws i j)) = true := by decide +kernel
private def Q1w_e_gt_1_10_d0_a : Nat → Nat → ℤ
  | 0 => v6 2809625 0 (-1123850) 3933475 (-5619250) 11238500
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 (-1123850) 0 449540 (-1573390) 2247700 (-4495400)
  | 3 => v6 3933475 0 (-1573390) 5506865 (-7866950) 15733900
  | 4 => v6 (-5619250) 0 2247700 (-7866950) 11238500 (-22477000)
  | _ => v6 11238500 0 (-4495400) 15733900 (-22477000) 44954000
private def Q1w_e_gt_1_10_d0_a_ws : List (ℤ × (Nat → ℤ)) := [(112385, (v6 (-5) 0 2 (-7) 10 (-20)))]
private lemma Q1w_e_gt_1_10_d0_a_pos : ∀ cw ∈ Q1w_e_gt_1_10_d0_a_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_e_gt_1_10_d0_a_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl <;> norm_num
private theorem Q1w_e_gt_1_10_d0_a_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_e_gt_1_10_d0_a i j == psdSum Q1w_e_gt_1_10_d0_a_ws i j)) = true := by decide +kernel
private def Q1w_e_gt_1_10_d0_r : Nat → Nat → ℤ
  | 0 => v6 68648888 (-100300816) (-1821512) (-33353936) 11137896 (-111378960)
  | 1 => v6 (-100300816) 165454520 (-33353936) 101854984 (-22275792) 222757920
  | 2 => v6 (-1821512) (-33353936) 68648888 (-100300816) 11137896 (-111378960)
  | 3 => v6 (-33353936) 101854984 (-100300816) 165454520 (-22275792) 222757920
  | 4 => v6 11137896 (-22275792) 11137896 (-22275792) 3712632 (-37126320)
  | _ => v6 (-111378960) 222757920 (-111378960) 222757920 (-37126320) 371263200
private def Q1w_e_gt_1_10_d0_r_ws : List (ℤ × (Nat → ℤ)) := [(88088, (v6 20 (-19) (-20) 19 0 0)), (928158, (v6 (-6) 12 (-6) 12 (-2) 20))]
private lemma Q1w_e_gt_1_10_d0_r_pos : ∀ cw ∈ Q1w_e_gt_1_10_d0_r_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_e_gt_1_10_d0_r_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl <;> norm_num
private theorem Q1w_e_gt_1_10_d0_r_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_e_gt_1_10_d0_r i j == psdSum Q1w_e_gt_1_10_d0_r_ws i j)) = true := by decide +kernel
private def Q1w_e_gt_1_10_du_a : Nat → Nat → ℤ
  | 0 => v6 14784400 0 (-10349080) (-11827520) (-739220) (-5913760)
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 (-10349080) 0 7244356 8279264 517454 4139632
  | 3 => v6 (-11827520) 0 8279264 9462016 591376 4731008
  | 4 => v6 (-739220) 0 517454 591376 36961 295688
  | _ => v6 (-5913760) 0 4139632 4731008 295688 2365504
private def Q1w_e_gt_1_10_du_a_ws : List (ℤ × (Nat → ℤ)) := [(36961, (v6 20 0 (-14) (-16) (-1) (-8)))]
private lemma Q1w_e_gt_1_10_du_a_pos : ∀ cw ∈ Q1w_e_gt_1_10_du_a_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_e_gt_1_10_du_a_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl <;> norm_num
private theorem Q1w_e_gt_1_10_du_a_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_e_gt_1_10_du_a i j == psdSum Q1w_e_gt_1_10_du_a_ws i j)) = true := by decide +kernel
private def Q1w_e_gt_1_10_he_a : Nat → Nat → ℤ
  | 0 => v6 198259816 0 (-64248508) 300749926 (-125142296) (-147559280)
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 (-64248508) 0 22999642 (-97253065) 34963316 64639880
  | 3 => v6 300749926 0 (-97253065) 495244681 (-237477845) (-115425380)
  | 4 => v6 (-125142296) 0 34963316 (-237477845) 150231346 (-79016240)
  | _ => v6 (-147559280) 0 64639880 (-115425380) (-79016240) 532146400
private def Q1w_e_gt_1_10_he_a_ws : List (ℤ × (Nat → ℤ)) := [(826221, (v6 (-14) 0 5 (-19) 5 20)), (15597, (v6 (-18) 0 (-5) (-10) 17 (-20))), (488548, (v6 8 0 (-2) 20 (-16) 20))]
private lemma Q1w_e_gt_1_10_he_a_pos : ∀ cw ∈ Q1w_e_gt_1_10_he_a_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_e_gt_1_10_he_a_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q1w_e_gt_1_10_he_a_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_e_gt_1_10_he_a i j == psdSum Q1w_e_gt_1_10_he_a_ws i j)) = true := by decide +kernel
private def Q1w_e_gt_1_10_he_r : Nat → Nat → ℤ
  | 0 => v6 1011167762 (-291842660) (-786989038) (-33120420) (-53653094) (-9154132)
  | 1 => v6 (-291842660) 429722492 (-33120420) 153853388 48931720 43740290
  | 2 => v6 (-786989038) (-33120420) 1011167762 (-291842660) (-53653094) (-9154132)
  | 3 => v6 (-33120420) 153853388 (-291842660) 429722492 48931720 43740290
  | 4 => v6 (-53653094) 48931720 (-53653094) 48931720 44124068 (-5542766)
  | _ => v6 (-9154132) 43740290 (-9154132) 43740290 (-5542766) 26128127
private def Q1w_e_gt_1_10_he_r_ws : List (ℤ × (Nat → ℤ)) := [(1702648, (v6 20 (-7) (-20) 7 0 0)), (545048, (v6 20 10 (-20) (-10) 0 0)), (77865, (v6 (-18) 14 (-18) 14 20 3)), (255974, (v6 (-16) 20 (-16) 20 7 (-4))), (435342, (v6 7 (-20) 7 (-20) 1 (-7)))]
private lemma Q1w_e_gt_1_10_he_r_pos : ∀ cw ∈ Q1w_e_gt_1_10_he_r_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_e_gt_1_10_he_r_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q1w_e_gt_1_10_he_r_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_e_gt_1_10_he_r i j == psdSum Q1w_e_gt_1_10_he_r_ws i j)) = true := by decide +kernel
private def cert_e_gt_1_10 (g : R4) : ℤ :=
  term_target_e_le_1_10 63013904 g +
  term_he_c 377311017 .a .a .b false false true g +
  term_he_c 1942766556 .a .a .r false true true g +
  term_he_c 1803017115 .a .b .r true false true g +
  term_he_c 131999244 .a .r .r false false true g +
  term_he_c 3296115869 .a .r .r false true true g +
  term_he_c 596274659 .a .r .r true true false g +
  term_he_c 396697682 .r .r .r false false true g +
  term_he_c 1536447611 .r .r .r false true true g +
  term_hcut_c 89899412 .a g +
  term_hcut_c 69659917 .b g +
  term_hcut_c 25040813 .r g +
  term_fcut_10R_c 13298391 g +
  term_cb3_v01_c 1059952471 .r .r .r false true g +
  term_cb3_v01_c 1789911796 .r .r .r true true g +
  term_Rv01_c 163067696 .a .a g +
  term_R01_c 3586527 .a .b g +
  term_Rv01_c 245771980 .a .r g +
  term_Rv01_c 33020472 .r .r g +
  term_Q0v Q0v_e_gt_1_10 g +
  term_Q2v_all Q2v_e_gt_1_10_aa0 Q2v_e_gt_1_10_ab0 Q2v_e_gt_1_10_ab1 Q2v_e_gt_1_10_ar0 Q2v_e_gt_1_10_ar1 Q2v_e_gt_1_10_rr0 Q2v_e_gt_1_10_rr1 g +
  term_Q1w_cbv0 .a Q1w_e_gt_1_10_cbv0_a g +
  term_Q1w_cbv0 .r Q1w_e_gt_1_10_cbv0_r g +
  term_Q1w_d0 .a Q1w_e_gt_1_10_d0_a g +
  term_Q1w_d0 .r Q1w_e_gt_1_10_d0_r g +
  term_Q1w_du .a Q1w_e_gt_1_10_du_a g +
  term_Q1w_he .a Q1w_e_gt_1_10_he_a g +
  term_Q1w_he .r Q1w_e_gt_1_10_he_r g

set_option maxHeartbeats 4000000 in
private theorem cert_e_gt_1_10_neg : allCanons.all (fun g => isNegInt (symEval cert_e_gt_1_10 g)) = true := by decide +kernel

private lemma sum_cert_e_gt_1_10_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hB : ∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (hcomp_lb : ∀ U : Set V, 2 * U.ncard ≤ Fintype.card V → 2 * (Fintype.card V - U.ncard) ^ 2 < 25 * (G.induce (Set.univ \ U)).edgeSet.ncard)
    (hcut_all : ∀ u v : V, G.Adj u v → Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) → Fintype.card V ^ 2 * (G.neighborSet v).ncard < 25 * (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard * (Fintype.card V - 2 * (G.neighborSet u).ncard))
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (hmax : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (hneg : 10 * G.edgeSet.ncard ≤ Fintype.card V ^ 2) :
    0 ≤ ∑ f : Fin 4 → V, cert_e_gt_1_10 (ofVerts G u v f) := by
  have _ := hH; have _ := hα; have _ := hB; have _ := hB3; have _ := hcomp_lb; have _ := hcut_all; have _ := hmax
  dsimp only [cert_e_gt_1_10]
  exact (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum_target_e_le_1_10_nonneg G u v 63013904 (by norm_num) hneg) (sum_term_he_c_nonneg G hTF u v huv hcov 377311017 (by norm_num) .a .a .b false false true)) (sum_term_he_c_nonneg G hTF u v huv hcov 1942766556 (by norm_num) .a .a .r false true true)) (sum_term_he_c_nonneg G hTF u v huv hcov 1803017115 (by norm_num) .a .b .r true false true)) (sum_term_he_c_nonneg G hTF u v huv hcov 131999244 (by norm_num) .a .r .r false false true)) (sum_term_he_c_nonneg G hTF u v huv hcov 3296115869 (by norm_num) .a .r .r false true true)) (sum_term_he_c_nonneg G hTF u v huv hcov 596274659 (by norm_num) .a .r .r true true false)) (sum_term_he_c_nonneg G hTF u v huv hcov 396697682 (by norm_num) .r .r .r false false true)) (sum_term_he_c_nonneg G hTF u v huv hcov 1536447611 (by norm_num) .r .r .r false true true)) (sum_term_hcut_c_nonneg G hTF u v huv (hcut_all u v huv hcov) (by have := deg_lt_two_fifths_of_alpha G hTF hα u; omega) 89899412 (by norm_num) .a)) (sum_term_hcut_c_nonneg G hTF u v huv (hcut_all u v huv hcov) (by have := deg_lt_two_fifths_of_alpha G hTF hα u; omega) 69659917 (by norm_num) .b)) (sum_term_hcut_c_nonneg G hTF u v huv (hcut_all u v huv hcov) (by have := deg_lt_two_fifths_of_alpha G hTF hα u; omega) 25040813 (by norm_num) .r)) (sum_term_fcut_10R_c_nonneg G hTF hH hα u v huv 13298391 (by norm_num))) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 1059952471 (by norm_num) .r .r .r (by intro h; cases h) (by intro h; cases h) false true)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 1789911796 (by norm_num) .r .r .r (by intro h; cases h) (by intro h; cases h) true true)) (sum_term_Rv01_c_nonneg G hTF hB3 hcomp_lb u v huv 163067696 (by norm_num) .a .a (by intro h; cases h) (by intro h; cases h))) (sum_term_R01_c_nonneg G hB hcomp_lb u v 3586527 (by norm_num) .a .b)) (sum_term_Rv01_c_nonneg G hTF hB3 hcomp_lb u v huv 245771980 (by norm_num) .a .r (by intro h; cases h) (by intro h; cases h))) (sum_term_Rv01_c_nonneg G hTF hB3 hcomp_lb u v huv 33020472 (by norm_num) .r .r (by intro h; cases h) (by intro h; cases h))) (sum_term_Q0v_nonneg G u v Q0v_e_gt_1_10 Q0v_e_gt_1_10_ws Q0v_e_gt_1_10_pos Q0v_e_gt_1_10_eq)) (sum_term_Q2v_all_nonneg G u v Q2v_e_gt_1_10_aa0 Q2v_e_gt_1_10_ab0 Q2v_e_gt_1_10_ab1 Q2v_e_gt_1_10_ar0 Q2v_e_gt_1_10_ar1 Q2v_e_gt_1_10_rr0 Q2v_e_gt_1_10_rr1 (Q2v_psd_nonneg G u v Q2v_e_gt_1_10_aa0 Q2v_e_gt_1_10_aa0_ws Q2v_e_gt_1_10_aa0_pos Q2v_e_gt_1_10_aa0_eq) (Q2v_psd_nonneg G u v Q2v_e_gt_1_10_ab0 Q2v_e_gt_1_10_ab0_ws Q2v_e_gt_1_10_ab0_pos Q2v_e_gt_1_10_ab0_eq) (Q2v_psd_nonneg G u v Q2v_e_gt_1_10_ab1 Q2v_e_gt_1_10_ab1_ws Q2v_e_gt_1_10_ab1_pos Q2v_e_gt_1_10_ab1_eq) (Q2v_psd_nonneg G u v Q2v_e_gt_1_10_ar0 Q2v_e_gt_1_10_ar0_ws Q2v_e_gt_1_10_ar0_pos Q2v_e_gt_1_10_ar0_eq) (Q2v_psd_nonneg G u v Q2v_e_gt_1_10_ar1 Q2v_e_gt_1_10_ar1_ws Q2v_e_gt_1_10_ar1_pos Q2v_e_gt_1_10_ar1_eq) (Q2v_psd_nonneg G u v Q2v_e_gt_1_10_rr0 Q2v_e_gt_1_10_rr0_ws Q2v_e_gt_1_10_rr0_pos Q2v_e_gt_1_10_rr0_eq) (Q2v_psd_nonneg G u v Q2v_e_gt_1_10_rr1 Q2v_e_gt_1_10_rr1_ws Q2v_e_gt_1_10_rr1_pos Q2v_e_gt_1_10_rr1_eq))) (sum_term_Q1w_cbv0_nonneg G hTF hB u v huv .a (by intro h; cases h) Q1w_e_gt_1_10_cbv0_a Q1w_e_gt_1_10_cbv0_a_ws Q1w_e_gt_1_10_cbv0_a_pos Q1w_e_gt_1_10_cbv0_a_eq)) (sum_term_Q1w_cbv0_nonneg G hTF hB u v huv .r (by intro h; cases h) Q1w_e_gt_1_10_cbv0_r Q1w_e_gt_1_10_cbv0_r_ws Q1w_e_gt_1_10_cbv0_r_pos Q1w_e_gt_1_10_cbv0_r_eq)) (sum_term_Q1w_d0_nonneg G hTF hα u v .a Q1w_e_gt_1_10_d0_a Q1w_e_gt_1_10_d0_a_ws Q1w_e_gt_1_10_d0_a_pos Q1w_e_gt_1_10_d0_a_eq)) (sum_term_Q1w_d0_nonneg G hTF hα u v .r Q1w_e_gt_1_10_d0_r Q1w_e_gt_1_10_d0_r_ws Q1w_e_gt_1_10_d0_r_pos Q1w_e_gt_1_10_d0_r_eq)) (sum_term_Q1w_du_nonneg G hTF hα u v .a Q1w_e_gt_1_10_du_a Q1w_e_gt_1_10_du_a_ws Q1w_e_gt_1_10_du_a_pos Q1w_e_gt_1_10_du_a_eq)) (sum_term_Q1w_he_nonneg G hTF u v huv hcov .a Q1w_e_gt_1_10_he_a Q1w_e_gt_1_10_he_a_ws Q1w_e_gt_1_10_he_a_pos Q1w_e_gt_1_10_he_a_eq)) (sum_term_Q1w_he_nonneg G hTF u v huv hcov .r Q1w_e_gt_1_10_he_r Q1w_e_gt_1_10_he_r_ws Q1w_e_gt_1_10_he_r_pos Q1w_e_gt_1_10_he_r_eq))

private theorem bound_e_gt_1_10 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hB : ∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (hcomp_lb : ∀ U : Set V, 2 * U.ncard ≤ Fintype.card V → 2 * (Fintype.card V - U.ncard) ^ 2 < 25 * (G.induce (Set.univ \ U)).edgeSet.ncard)
    (hcut_all : ∀ u v : V, G.Adj u v → Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) → Fintype.card V ^ 2 * (G.neighborSet v).ncard < 25 * (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard * (Fintype.card V - 2 * (G.neighborSet u).ncard))
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (hmax : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard) :
    Fintype.card V ^ 2 < 10 * G.edgeSet.ncard := by
  by_contra hneg
  push Not at hneg
  have hcov_vu : Fintype.card V < 2 * ((G.neighborSet v).ncard + (G.neighborSet u).ncard) := by omega
  have hmax_vu : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet v).ncard + (G.neighborSet u).ncard := by
    intro x y hxy; have := hmax x y hxy; omega
  have hneg_vu := hneg
  exact flagR4_refute G hTF hn u v huv cert_e_gt_1_10
    (sum_cert_e_gt_1_10_nonneg G hTF hH hα hB hB3 hcomp_lb hcut_all u v huv hcov hmax hneg)
    (sum_cert_e_gt_1_10_nonneg G hTF hH hα hB hB3 hcomp_lb hcut_all v u huv.symm hcov_vu hmax_vu hneg_vu)
    cert_e_gt_1_10_neg

private def Q0v_ab_lt_261_500 : Nat → Nat → ℤ
  | 0 => v16 71087846 2899656 2899656 (-33998532) (-47151744) 2899656 2899656 (-44990942) 22399908 12355872 (-33998532) (-47151744) 22399908 12355872 13048452 (-8698968)
  | 1 => v16 2899656 644368 644368 (-1288736) (-3866208) 644368 644368 2899656 (-1288736) (-3866208) (-1288736) (-3866208) (-1288736) (-3866208) 2899656 (-1933104)
  | 2 => v16 2899656 644368 644368 (-1288736) (-3866208) 644368 644368 2899656 (-1288736) (-3866208) (-1288736) (-3866208) (-1288736) (-3866208) 2899656 (-1933104)
  | 3 => v16 (-33998532) (-1288736) (-1288736) 17380348 21202788 (-1288736) (-1288736) 22399908 (-12225404) (-5737956) 17380348 21202788 (-12225404) (-5737956) (-5799312) 3866208
  | 4 => v16 (-47151744) (-3866208) (-3866208) 21202788 39332628 (-3866208) (-3866208) 12355872 (-5737956) 7061868 21202788 39332628 (-5737956) 7061868 (-17397936) 11598624
  | 5 => v16 2899656 644368 644368 (-1288736) (-3866208) 644368 644368 2899656 (-1288736) (-3866208) (-1288736) (-3866208) (-1288736) (-3866208) 2899656 (-1933104)
  | 6 => v16 2899656 644368 644368 (-1288736) (-3866208) 644368 644368 2899656 (-1288736) (-3866208) (-1288736) (-3866208) (-1288736) (-3866208) 2899656 (-1933104)
  | 7 => v16 (-44990942) 2899656 2899656 22399908 12355872 2899656 2899656 71087846 (-33998532) (-47151744) 22399908 12355872 (-33998532) (-47151744) 13048452 (-8698968)
  | 8 => v16 22399908 (-1288736) (-1288736) (-12225404) (-5737956) (-1288736) (-1288736) (-33998532) 17380348 21202788 (-12225404) (-5737956) 17380348 21202788 (-5799312) 3866208
  | 9 => v16 12355872 (-3866208) (-3866208) (-5737956) 7061868 (-3866208) (-3866208) (-47151744) 21202788 39332628 (-5737956) 7061868 21202788 39332628 (-17397936) 11598624
  | 10 => v16 (-33998532) (-1288736) (-1288736) 17380348 21202788 (-1288736) (-1288736) 22399908 (-12225404) (-5737956) 17380348 21202788 (-12225404) (-5737956) (-5799312) 3866208
  | 11 => v16 (-47151744) (-3866208) (-3866208) 21202788 39332628 (-3866208) (-3866208) 12355872 (-5737956) 7061868 21202788 39332628 (-5737956) 7061868 (-17397936) 11598624
  | 12 => v16 22399908 (-1288736) (-1288736) (-12225404) (-5737956) (-1288736) (-1288736) (-33998532) 17380348 21202788 (-12225404) (-5737956) 17380348 21202788 (-5799312) 3866208
  | 13 => v16 12355872 (-3866208) (-3866208) (-5737956) 7061868 (-3866208) (-3866208) (-47151744) 21202788 39332628 (-5737956) 7061868 21202788 39332628 (-17397936) 11598624
  | 14 => v16 13048452 2899656 2899656 (-5799312) (-17397936) 2899656 2899656 13048452 (-5799312) (-17397936) (-5799312) (-17397936) (-5799312) (-17397936) 13048452 (-8698968)
  | _ => v16 (-8698968) (-1933104) (-1933104) 3866208 11598624 (-1933104) (-1933104) (-8698968) 3866208 11598624 3866208 11598624 3866208 11598624 (-8698968) 5799312
private def Q0v_ab_lt_261_500_ws : List (ℤ × (Nat → ℤ)) := [(12338, (v16 7 0 0 6 (-12) 0 0 (-7) (-6) 12 6 (-12) (-6) 12 0 0)), (398853, (v16 12 0 0 (-6) (-6) 0 0 (-12) 6 6 (-6) (-6) 6 6 0 0)), (161092, (v16 9 2 2 (-4) (-12) 2 2 9 (-4) (-12) (-4) (-12) (-4) (-12) 9 (-6)))]
private lemma Q0v_ab_lt_261_500_pos : ∀ cw ∈ Q0v_ab_lt_261_500_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q0v_ab_lt_261_500_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q0v_ab_lt_261_500_eq : (List.range 16).all (fun i => (List.range 16).all (fun j => Q0v_ab_lt_261_500 i j == psdSum Q0v_ab_lt_261_500_ws i j)) = true := by decide +kernel
private def Q2v_ab_lt_261_500_aa0 : Nat → Nat → ℤ
  | 0 => v12 747408 0 0 0 (-1121112) 1307964 1307964 (-560556) 747408 (-2242224) (-2242224) 1121112
  | 1 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-1121112) 0 0 0 1681668 (-1961946) (-1961946) 840834 (-1121112) 3363336 3363336 (-1681668)
  | 5 => v12 1307964 0 0 0 (-1961946) 3030978 1546896 (-980973) 1307964 (-2934504) (-4913280) 1961946
  | 6 => v12 1307964 0 0 0 (-1961946) 1546896 3030978 (-980973) 1307964 (-4913280) (-2934504) 1961946
  | 7 => v12 (-560556) 0 0 0 840834 (-980973) (-980973) 420417 (-560556) 1681668 1681668 (-840834)
  | 8 => v12 747408 0 0 0 (-1121112) 1307964 1307964 (-560556) 747408 (-2242224) (-2242224) 1121112
  | 9 => v12 (-2242224) 0 0 0 3363336 (-2934504) (-4913280) 1681668 (-2242224) 8045856 5407488 (-3363336)
  | 10 => v12 (-2242224) 0 0 0 3363336 (-4913280) (-2934504) 1681668 (-2242224) 5407488 8045856 (-3363336)
  | _ => v12 1121112 0 0 0 (-1681668) 1961946 1961946 (-840834) 1121112 (-3363336) (-3363336) 1681668
private def Q2v_ab_lt_261_500_aa0_ws : List (ℤ × (Nat → ℤ)) := [(9161, (v12 0 0 0 0 0 9 (-9) 0 0 12 (-12) 0)), (46713, (v12 (-4) 0 0 0 6 (-7) (-7) 3 (-4) 12 12 (-6)))]
private lemma Q2v_ab_lt_261_500_aa0_pos : ∀ cw ∈ Q2v_ab_lt_261_500_aa0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_ab_lt_261_500_aa0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl <;> norm_num
private theorem Q2v_ab_lt_261_500_aa0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_ab_lt_261_500_aa0 i j == psdSum Q2v_ab_lt_261_500_aa0_ws i j)) = true := by decide +kernel
private def Q2v_ab_lt_261_500_ab0 : Nat → Nat → ℤ
  | 0 => v12 8398814 (-4647158) 0 0 5393838 0 (-4935002) 0 9001572 (-38061896) (-33950680) 20688978
  | 1 => v12 (-4647158) 16952204 0 0 (-4935002) 0 (-7972966) 0 (-8097189) 45222944 13545272 (-23387184)
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 5393838 (-4935002) 0 0 8398814 0 (-4647158) 0 9001572 (-33950680) (-38061896) 20688978
  | 5 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 6 => v12 (-4935002) (-7972966) 0 0 (-4647158) 0 16952204 0 (-8097189) 13545272 45222944 (-23387184)
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 9001572 (-8097189) 0 0 9001572 0 (-8097189) 0 18919899 (-66665652) (-66665652) 54046548
  | 9 => v12 (-38061896) 45222944 0 0 (-33950680) 0 13545272 0 (-66665652) 266093984 219156864 (-180130416)
  | 10 => v12 (-33950680) 13545272 0 0 (-38061896) 0 45222944 0 (-66665652) 219156864 266093984 (-180130416)
  | _ => v12 20688978 (-23387184) 0 0 20688978 0 (-23387184) 0 54046548 (-180130416) (-180130416) 170234262
private def Q2v_ab_lt_261_500_ab0_ws : List (ℤ × (Nat → ℤ)) := [(298426, (v12 (-3) 3 0 0 (-3) 0 3 0 (-3) 12 12 (-9))), (146697, (v12 (-2) 7 0 0 2 0 (-7) 0 0 12 (-12) 0)), (751162, (v12 0 1 0 0 0 0 1 0 (-3) 8 8 (-12))), (36628, (v12 5 12 0 0 (-5) 0 (-12) 0 0 8 (-8) 0)), (1052623, (v12 2 (-1) 0 0 2 0 (-1) 0 3 (-12) (-12) 6))]
private lemma Q2v_ab_lt_261_500_ab0_pos : ∀ cw ∈ Q2v_ab_lt_261_500_ab0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_ab_lt_261_500_ab0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_ab_lt_261_500_ab0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_ab_lt_261_500_ab0 i j == psdSum Q2v_ab_lt_261_500_ab0_ws i j)) = true := by decide +kernel
private def Q2v_ab_lt_261_500_ab1 : Nat → Nat → ℤ
  | 0 => v12 23282531 5199587 0 0 9818755 0 (-5581213) 0 12195780 (-30920408) (-37613056) 0
  | 1 => v12 5199587 22572635 0 0 (-5581213) 0 (-22107485) 0 (-616772) 21832932 (-20452908) 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 9818755 (-5581213) 0 0 23282531 0 5199587 0 12195780 (-37613056) (-30920408) 0
  | 5 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 6 => v12 (-5581213) (-22107485) 0 0 5199587 0 22572635 0 (-616772) (-20452908) 21832932 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 12195780 (-616772) 0 0 12195780 0 (-616772) 0 10297792 (-26252160) (-26252160) 0
  | 9 => v12 (-30920408) 21832932 0 0 (-37613056) 0 (-20452908) 0 (-26252160) 92371823 51217489 0
  | 10 => v12 (-37613056) (-20452908) 0 0 (-30920408) 0 21832932 0 (-26252160) 51217489 92371823 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_ab_lt_261_500_ab1_ws : List (ℤ × (Nat → ℤ)) := [(149915, (v12 4 12 0 0 (-4) 0 (-12) 0 0 11 (-11) 0)), (30092, (v12 (-12) 5 0 0 12 0 (-5) 0 0 9 (-9) 0)), (39191, (v12 (-5) (-1) 0 0 (-5) 0 (-1) 0 (-4) 12 12 0)), (411037, (v12 6 0 0 0 6 0 0 0 4 (-12) (-12) 0)), (48346, (v12 4 (-2) 0 0 4 0 (-2) 0 8 (-12) (-12) 0))]
private lemma Q2v_ab_lt_261_500_ab1_pos : ∀ cw ∈ Q2v_ab_lt_261_500_ab1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_ab_lt_261_500_ab1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_ab_lt_261_500_ab1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_ab_lt_261_500_ab1 i j == psdSum Q2v_ab_lt_261_500_ab1_ws i j)) = true := by decide +kernel
private def Q2v_ab_lt_261_500_ar0 : Nat → Nat → ℤ
  | 0 => v12 193293421 (-166388397) 0 0 (-6816908) (-94047248) (-5548118) (-44513352) 55424851 (-268319868) (-257485400) 22388651
  | 1 => v12 (-166388397) 179676711 0 0 12978720 64847028 (-15205404) 30464016 (-32797959) 224601420 163413000 (-23020959)
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-6816908) 12978720 0 0 43996966 (-32819606) 28251664 (-72219372) 14281132 (-36959262) (-60964712) (-11768098)
  | 5 => v12 (-94047248) 64847028 0 0 (-32819606) 80358262 (-8249984) 73717068 (-47422784) 173749086 207239944 (-18395362)
  | 6 => v12 (-5548118) (-15205404) 0 0 28251664 (-8249984) 52332598 (-74083776) (-11819822) (-4384884) 32193904 (-66738898)
  | 7 => v12 (-44513352) 30464016 0 0 (-72219372) 73717068 (-74083776) 172299864 (-20987136) 113228748 117684144 101386452
  | 8 => v12 55424851 (-32797959) 0 0 14281132 (-47422784) (-11819822) (-20987136) 34798045 (-106971972) (-142619336) 44777261
  | 9 => v12 (-268319868) 224601420 0 0 (-36959262) 173749086 (-4384884) 113228748 (-106971972) 442101246 470941224 (-85788510)
  | 10 => v12 (-257485400) 163413000 0 0 (-60964712) 207239944 32193904 117684144 (-142619336) 470941224 598996000 (-142496992)
  | _ => v12 22388651 (-23020959) 0 0 (-11768098) (-18395362) (-66738898) 101386452 44777261 (-85788510) (-142496992) 221548771
private def Q2v_ab_lt_261_500_ar0_ws : List (ℤ × (Nat → ℤ)) := [(34419, (v12 (-1) 1 0 0 (-2) (-2) (-6) 12 1 2 0 7)), (1504248, (v12 1 0 0 0 5 (-5) 2 (-7) 3 (-8) (-12) 3)), (872586, (v12 (-8) 11 0 0 2 2 1 (-4) (-2) 12 8 (-10))), (1871538, (v12 (-5) 1 0 0 1 3 4 (-2) (-3) 7 12 (-4))), (891208, (v12 10 (-9) 0 0 1 (-5) 4 (-9) 1 (-12) (-8) (-10)))]
private lemma Q2v_ab_lt_261_500_ar0_pos : ∀ cw ∈ Q2v_ab_lt_261_500_ar0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_ab_lt_261_500_ar0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_ab_lt_261_500_ar0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_ab_lt_261_500_ar0 i j == psdSum Q2v_ab_lt_261_500_ar0_ws i j)) = true := by decide +kernel
private def Q2v_ab_lt_261_500_ar1 : Nat → Nat → ℤ
  | 0 => v12 121857059 291903591 0 0 (-45721783) 108443658 (-149642997) 0 (-17505630) 190125365 (-332898684) 0
  | 1 => v12 291903591 847608263 0 0 (-26236079) 231541032 (-332906277) 0 (-70109670) 542151275 (-937911564) 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-45721783) (-26236079) 0 0 127723327 (-99337896) 89598021 0 (-17012100) (-40216695) 28375302 0
  | 5 => v12 108443658 231541032 0 0 (-99337896) 155946171 (-178306944) 0 (-987060) 173622075 (-267153408) 0
  | 6 => v12 (-149642997) (-332906277) 0 0 89598021 (-178306944) 229894335 0 5835210 (-226706985) 390620700 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 (-17505630) (-70109670) 0 0 (-17012100) (-987060) 5835210 0 12163950 (-44794710) 74464290 0
  | 9 => v12 190125365 542151275 0 0 (-40216695) 173622075 (-226706985) 0 (-44794710) 363249550 (-598899840) 0
  | 10 => v12 (-332898684) (-937911564) 0 0 28375302 (-267153408) 390620700 0 74464290 (-598899840) 1051040250 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_ab_lt_261_500_ar1_ws : List (ℤ × (Nat → ℤ)) := [(493530, (v12 0 (-12) 0 0 1 (-2) 0 0 1 (-8) 9 0)), (993460, (v12 7 11 0 0 (-10) 9 (-9) 0 0 9 (-12) 0)), (406338, (v12 (-3) (-9) 0 0 2 (-11) 11 0 0 (-10) 12 0)), (2703877, (v12 4 10 0 0 0 3 (-6) 0 0 5 (-12) 0)), (2917605, (v12 (-3) (-11) 0 0 (-3) 0 1 0 2 (-7) 12 0))]
private lemma Q2v_ab_lt_261_500_ar1_pos : ∀ cw ∈ Q2v_ab_lt_261_500_ar1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_ab_lt_261_500_ar1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_ab_lt_261_500_ar1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_ab_lt_261_500_ar1 i j == psdSum Q2v_ab_lt_261_500_ar1_ws i j)) = true := by decide +kernel
private def Q2v_ab_lt_261_500_rr0 : Nat → Nat → ℤ
  | 0 => v12 46060917 (-66734199) (-66734199) (-25291484) 23746847 (-36470937) (-36470937) (-87243716) 26546958 (-52661932) (-52661932) (-105384588)
  | 1 => v12 (-66734199) 109143565 109143565 38255862 (-36470937) 54125143 54125143 144015582 (-45667535) 85851860 85851860 156602216
  | 2 => v12 (-66734199) 109143565 109143565 38255862 (-36470937) 54125143 54125143 144015582 (-45667535) 85851860 85851860 156602216
  | 3 => v12 (-25291484) 38255862 38255862 208049420 (-87243716) 144015582 144015582 2232812 (-53002542) 97497796 97497796 171494568
  | 4 => v12 23746847 (-36470937) (-36470937) (-87243716) 46060917 (-66734199) (-66734199) (-25291484) 26546958 (-52661932) (-52661932) (-105384588)
  | 5 => v12 (-36470937) 54125143 54125143 144015582 (-66734199) 109143565 109143565 38255862 (-45667535) 85851860 85851860 156602216
  | 6 => v12 (-36470937) 54125143 54125143 144015582 (-66734199) 109143565 109143565 38255862 (-45667535) 85851860 85851860 156602216
  | 7 => v12 (-87243716) 144015582 144015582 2232812 (-25291484) 38255862 38255862 208049420 (-53002542) 97497796 97497796 171494568
  | 8 => v12 26546958 (-45667535) (-45667535) (-53002542) 26546958 (-45667535) (-45667535) (-53002542) 28071469 (-49862146) (-49862146) (-81211072)
  | 9 => v12 (-52661932) 85851860 85851860 97497796 (-52661932) 85851860 85851860 97497796 (-49862146) 91881624 91881624 160228936
  | 10 => v12 (-52661932) 85851860 85851860 97497796 (-52661932) 85851860 85851860 97497796 (-49862146) 91881624 91881624 160228936
  | _ => v12 (-105384588) 156602216 156602216 171494568 (-105384588) 156602216 156602216 171494568 (-81211072) 160228936 160228936 318396904
private def Q2v_ab_lt_261_500_rr0_ws : List (ℤ × (Nat → ℤ)) := [(675038, (v12 (-4) 6 6 (-12) 4 (-6) (-6) 12 0 0 0 0)), (224314, (v12 3 (-8) (-8) (-12) 3 (-8) (-8) (-12) 7 (-10) (-10) (-10))), (39603, (v12 3 9 9 (-12) (-3) (-9) (-9) 12 0 0 0 0)), (282473, (v12 4 (-3) (-3) (-4) 4 (-3) (-3) (-4) 0 (-2) (-2) (-12))), (1702562, (v12 4 (-6) (-6) (-6) 4 (-6) (-6) (-6) 3 (-6) (-6) (-12))), (70281, (v12 4 (-7) (-7) (-10) 4 (-7) (-7) (-10) 5 (-10) (-10) (-12)))]
private lemma Q2v_ab_lt_261_500_rr0_pos : ∀ cw ∈ Q2v_ab_lt_261_500_rr0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_ab_lt_261_500_rr0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_ab_lt_261_500_rr0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_ab_lt_261_500_rr0 i j == psdSum Q2v_ab_lt_261_500_rr0_ws i j)) = true := by decide +kernel
private def Q2v_ab_lt_261_500_rr1 : Nat → Nat → ℤ
  | 0 => v12 292324176 44589276 44589276 0 (-213405840) (-77471916) (-77471916) 0 0 (-39459168) (-39459168) 0
  | 1 => v12 44589276 365749280 (-321897158) 0 (-77471916) 19978194 (-36428116) 0 0 190342644 (-157460004) 0
  | 2 => v12 44589276 (-321897158) 365749280 0 (-77471916) (-36428116) 19978194 0 0 (-157460004) 190342644 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-213405840) (-77471916) (-77471916) 0 292324176 44589276 44589276 0 0 (-39459168) (-39459168) 0
  | 5 => v12 (-77471916) 19978194 (-36428116) 0 44589276 365749280 (-321897158) 0 0 190342644 (-157460004) 0
  | 6 => v12 (-77471916) (-36428116) 19978194 0 44589276 (-321897158) 365749280 0 0 (-157460004) 190342644 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 9 => v12 (-39459168) 190342644 (-157460004) 0 (-39459168) 190342644 (-157460004) 0 0 204984576 (-126066240) 0
  | 10 => v12 (-39459168) (-157460004) 190342644 0 (-39459168) (-157460004) 190342644 0 0 (-126066240) 204984576 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_ab_lt_261_500_rr1_ws : List (ℤ × (Nat → ℤ)) := [(1095903, (v12 0 12 (-12) 0 0 (-12) 12 0 0 0 0 0)), (1664938, (v12 (-12) (-3) (-3) 0 12 3 3 0 0 0 0 0)), (606107, (v12 0 11 (-11) 0 0 11 (-11) 0 0 12 (-12) 0)), (91069, (v12 (-12) (-1) (-1) 0 12 1 1 0 0 0 0 0)), (782460, (v12 0 (-12) 12 0 0 (-12) 12 0 0 (-10) 10 0)), (274022, (v12 12 (-5) (-5) 0 12 (-5) (-5) 0 0 (-12) (-12) 0))]
private lemma Q2v_ab_lt_261_500_rr1_pos : ∀ cw ∈ Q2v_ab_lt_261_500_rr1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_ab_lt_261_500_rr1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_ab_lt_261_500_rr1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_ab_lt_261_500_rr1 i j == psdSum Q2v_ab_lt_261_500_rr1_ws i j)) = true := by decide +kernel
private def Q1w_ab_lt_261_500_cbv0_a : Nat → Nat → ℤ
  | 0 => v6 4771624 0 (-12726458) (-12818370) 14686108 (-28056744)
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 (-12726458) 0 36129013 37623525 (-42292870) 78578988
  | 3 => v6 (-12818370) 0 37623525 39961989 (-44631334) 81945228
  | 4 => v6 14686108 0 (-42292870) (-44631334) 50234548 (-93151656)
  | _ => v6 (-28056744) 0 78578988 81945228 (-93151656) 175044240
private def Q1w_ab_lt_261_500_cbv0_a_ws : List (ℤ × (Nat → ℤ)) := [(94304, (v6 3 0 (-8) (-7) 7 (-12))), (933869, (v6 (-2) 0 5 5 (-6) 12)), (187412, (v6 (-1) 0 6 8 (-8) 12))]
private lemma Q1w_ab_lt_261_500_cbv0_a_pos : ∀ cw ∈ Q1w_ab_lt_261_500_cbv0_a_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_ab_lt_261_500_cbv0_a_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q1w_ab_lt_261_500_cbv0_a_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_ab_lt_261_500_cbv0_a i j == psdSum Q1w_ab_lt_261_500_cbv0_a_ws i j)) = true := by decide +kernel
private def Q1w_ab_lt_261_500_cbv0_r : Nat → Nat → ℤ
  | 0 => v6 125983212 (-216958684) (-65471672) (-124875262) 54356166 (-158514798)
  | 1 => v6 (-216958684) 404254094 115260894 229863440 (-103594956) 284070366
  | 2 => v6 (-65471672) 115260894 41045047 52630806 (-28701855) 75418548
  | 3 => v6 (-124875262) 229863440 52630806 165115397 (-61915977) 185905827
  | 4 => v6 54356166 (-103594956) (-28701855) (-61915977) 27551034 (-75029703)
  | _ => v6 (-158514798) 284070366 75418548 185905827 (-75029703) 220767747
private def Q1w_ab_lt_261_500_cbv0_r_ws : List (ℤ × (Nat → ℤ)) := [(350242, (v6 (-2) 9 (-2) 12 (-3) 9)), (576167, (v6 (-8) 10 3 10 (-3) 12)), (2134817, (v6 6 (-12) (-4) (-5) 3 (-7))), (75376, (v6 12 (-12) (-2) (-7) 0 (-8)))]
private lemma Q1w_ab_lt_261_500_cbv0_r_pos : ∀ cw ∈ Q1w_ab_lt_261_500_cbv0_r_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_ab_lt_261_500_cbv0_r_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl <;> norm_num
private theorem Q1w_ab_lt_261_500_cbv0_r_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_ab_lt_261_500_cbv0_r i j == psdSum Q1w_ab_lt_261_500_cbv0_r_ws i j)) = true := by decide +kernel
private def Q1w_ab_lt_261_500_d0_r : Nat → Nat → ℤ
  | 0 => v6 5571152 (-5037320) (-4993552) 3766600 57760 (-693120)
  | 1 => v6 (-5037320) 5066092 3766600 (-2270508) (-127072) 1524864
  | 2 => v6 (-4993552) 3766600 5571152 (-5037320) 57760 (-693120)
  | 3 => v6 3766600 (-2270508) (-5037320) 5066092 (-127072) 1524864
  | 4 => v6 57760 (-127072) 57760 (-127072) 11552 (-138624)
  | _ => v6 (-693120) 1524864 (-693120) 1524864 (-138624) 1663488
private def Q1w_ab_lt_261_500_d0_r_ws : List (ℤ × (Nat → ℤ)) := [(36683, (v6 (-12) 10 12 (-10) 0 0)), (11552, (v6 (-5) 11 (-5) 11 (-1) 12))]
private lemma Q1w_ab_lt_261_500_d0_r_pos : ∀ cw ∈ Q1w_ab_lt_261_500_d0_r_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_ab_lt_261_500_d0_r_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl <;> norm_num
private theorem Q1w_ab_lt_261_500_d0_r_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_ab_lt_261_500_d0_r i j == psdSum Q1w_ab_lt_261_500_d0_r_ws i j)) = true := by decide +kernel
private def Q1w_ab_lt_261_500_he_a : Nat → Nat → ℤ
  | 0 => v6 2826318 0 (-513876) 2826318 (-3083256) (-2055504)
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 (-513876) 0 93432 (-513876) 560592 373728
  | 3 => v6 2826318 0 (-513876) 2826318 (-3083256) (-2055504)
  | 4 => v6 (-3083256) 0 560592 (-3083256) 3363552 2242368
  | _ => v6 (-2055504) 0 373728 (-2055504) 2242368 1494912
private def Q1w_ab_lt_261_500_he_a_ws : List (ℤ × (Nat → ℤ)) := [(23358, (v6 (-11) 0 2 (-11) 12 8))]
private lemma Q1w_ab_lt_261_500_he_a_pos : ∀ cw ∈ Q1w_ab_lt_261_500_he_a_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_ab_lt_261_500_he_a_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl <;> norm_num
private theorem Q1w_ab_lt_261_500_he_a_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_ab_lt_261_500_he_a i j == psdSum Q1w_ab_lt_261_500_he_a_ws i j)) = true := by decide +kernel
private def Q1w_ab_lt_261_500_he_r : Nat → Nat → ℤ
  | 0 => v6 175466985 (-86132736) (-115419191) 4493736 (-11110573) (-14723421)
  | 1 => v6 (-86132736) 86804830 4493736 29011160 14704758 6938163
  | 2 => v6 (-115419191) 4493736 175466985 (-86132736) (-11110573) (-14723421)
  | 3 => v6 4493736 29011160 (-86132736) 86804830 14704758 6938163
  | 4 => v6 (-11110573) 14704758 (-11110573) 14704758 4263484 6425163
  | _ => v6 (-14723421) 6938163 (-14723421) 6938163 6425163 98626272
private def Q1w_ab_lt_261_500_he_r_ws : List (ℤ × (Nat → ℤ)) := [(34381, (v6 (-8) (-12) 8 12 0 0)), (102506, (v6 (-12) (-4) 12 4 0 0)), (386242, (v6 3 (-6) 3 (-6) (-1) 12)), (270609, (v6 8 (-10) 8 (-10) (-3) (-12))), (892235, (v6 12 (-5) (-12) 5 0 0)), (9871, (v6 12 (-9) 12 (-9) (-8) (-9))), (72321, (v6 (-9) 12 (-9) 12 3 5)), (39782, (v6 7 (-12) 7 (-12) (-2) 6))]
private lemma Q1w_ab_lt_261_500_he_r_pos : ∀ cw ∈ Q1w_ab_lt_261_500_he_r_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_ab_lt_261_500_he_r_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q1w_ab_lt_261_500_he_r_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_ab_lt_261_500_he_r i j == psdSum Q1w_ab_lt_261_500_he_r_ws i j)) = true := by decide +kernel
private def cert_ab_lt_261_500 (g : R4) : ℤ :=
  term_target_ab_ge_261_500 25985 g +
  term_maxedge_c 5605873 .a .b .a false true g +
  term_hcut_c 1553982 .a g +
  term_hcut_c 150855 .r g +
  term_fcut_xR1_A_c 3971129 .b g +
  term_fcut_xR1_A_c 1103549 .r g +
  term_cb3_v01_c 37303511 .a .a .b false true g +
  term_cb3_v01_c 5750024 .a .r .a false false g +
  term_cb3_v01_c 161459969 .a .r .a false true g +
  term_cb3_v01_c 266622091 .a .r .b false false g +
  term_cb3_v01_c 535531113 .a .r .b false true g +
  term_cb3_v01_c 319071834 .a .r .b true false g +
  term_cb3_v01_c 97333700 .a .r .b true true g +
  term_cb3_v01_c 147483462 .a .r .r true true g +
  term_cb3_v01_c 6992029 .r .r .b false false g +
  term_cb3_v01_c 771276078 .r .r .b false true g +
  term_cb3_v01_c 334074847 .r .r .r true true g +
  term_Rv01_c 40735626 .a .a g +
  term_R01_c 498047 .a .b g +
  term_Rv01_c 26828809 .a .r g +
  term_Rv01_c 14412134 .r .r g +
  term_Q0v Q0v_ab_lt_261_500 g +
  term_Q2v_all Q2v_ab_lt_261_500_aa0 Q2v_ab_lt_261_500_ab0 Q2v_ab_lt_261_500_ab1 Q2v_ab_lt_261_500_ar0 Q2v_ab_lt_261_500_ar1 Q2v_ab_lt_261_500_rr0 Q2v_ab_lt_261_500_rr1 g +
  term_Q1w_cbv0 .a Q1w_ab_lt_261_500_cbv0_a g +
  term_Q1w_cbv0 .r Q1w_ab_lt_261_500_cbv0_r g +
  term_Q1w_d0 .r Q1w_ab_lt_261_500_d0_r g +
  term_Q1w_he .a Q1w_ab_lt_261_500_he_a g +
  term_Q1w_he .r Q1w_ab_lt_261_500_he_r g

set_option maxHeartbeats 4000000 in
private theorem cert_ab_lt_261_500_neg : allCanons.all (fun g => isNegInt (symEval cert_ab_lt_261_500 g)) = true := by decide +kernel

private lemma sum_cert_ab_lt_261_500_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hB : ∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (hcomp_lb : ∀ U : Set V, 2 * U.ncard ≤ Fintype.card V → 2 * (Fintype.card V - U.ncard) ^ 2 < 25 * (G.induce (Set.univ \ U)).edgeSet.ncard)
    (hcut_all : ∀ u v : V, G.Adj u v → Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) → Fintype.card V ^ 2 * (G.neighborSet v).ncard < 25 * (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard * (Fintype.card V - 2 * (G.neighborSet u).ncard))
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (hmax : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (hneg : 261 * Fintype.card V ≤ 500 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard)) :
    0 ≤ ∑ f : Fin 4 → V, cert_ab_lt_261_500 (ofVerts G u v f) := by
  have _ := hH; have _ := hα; have _ := hB; have _ := hB3; have _ := hcomp_lb; have _ := hcut_all; have _ := hmax
  dsimp only [cert_ab_lt_261_500]
  exact (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum_target_ab_ge_261_500_nonneg G hTF u v huv 25985 (by norm_num) hneg) (sum_term_maxedge_c_nonneg G hTF u v huv hmax 5605873 (by norm_num) .a .b .a false true)) (sum_term_hcut_c_nonneg G hTF u v huv (hcut_all u v huv hcov) (by have := deg_lt_two_fifths_of_alpha G hTF hα u; omega) 1553982 (by norm_num) .a)) (sum_term_hcut_c_nonneg G hTF u v huv (hcut_all u v huv hcov) (by have := deg_lt_two_fifths_of_alpha G hTF hα u; omega) 150855 (by norm_num) .r)) (sum_term_fcut_xR1_A_c_nonneg G hTF hH hα u v huv hcov 3971129 (by norm_num) .b)) (sum_term_fcut_xR1_A_c_nonneg G hTF hH hα u v huv hcov 1103549 (by norm_num) .r)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 37303511 (by norm_num) .a .a .b (by intro h; cases h) (by intro h; cases h) false true)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 5750024 (by norm_num) .a .r .a (by intro h; cases h) (by intro h; cases h) false false)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 161459969 (by norm_num) .a .r .a (by intro h; cases h) (by intro h; cases h) false true)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 266622091 (by norm_num) .a .r .b (by intro h; cases h) (by intro h; cases h) false false)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 535531113 (by norm_num) .a .r .b (by intro h; cases h) (by intro h; cases h) false true)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 319071834 (by norm_num) .a .r .b (by intro h; cases h) (by intro h; cases h) true false)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 97333700 (by norm_num) .a .r .b (by intro h; cases h) (by intro h; cases h) true true)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 147483462 (by norm_num) .a .r .r (by intro h; cases h) (by intro h; cases h) true true)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 6992029 (by norm_num) .r .r .b (by intro h; cases h) (by intro h; cases h) false false)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 771276078 (by norm_num) .r .r .b (by intro h; cases h) (by intro h; cases h) false true)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 334074847 (by norm_num) .r .r .r (by intro h; cases h) (by intro h; cases h) true true)) (sum_term_Rv01_c_nonneg G hTF hB3 hcomp_lb u v huv 40735626 (by norm_num) .a .a (by intro h; cases h) (by intro h; cases h))) (sum_term_R01_c_nonneg G hB hcomp_lb u v 498047 (by norm_num) .a .b)) (sum_term_Rv01_c_nonneg G hTF hB3 hcomp_lb u v huv 26828809 (by norm_num) .a .r (by intro h; cases h) (by intro h; cases h))) (sum_term_Rv01_c_nonneg G hTF hB3 hcomp_lb u v huv 14412134 (by norm_num) .r .r (by intro h; cases h) (by intro h; cases h))) (sum_term_Q0v_nonneg G u v Q0v_ab_lt_261_500 Q0v_ab_lt_261_500_ws Q0v_ab_lt_261_500_pos Q0v_ab_lt_261_500_eq)) (sum_term_Q2v_all_nonneg G u v Q2v_ab_lt_261_500_aa0 Q2v_ab_lt_261_500_ab0 Q2v_ab_lt_261_500_ab1 Q2v_ab_lt_261_500_ar0 Q2v_ab_lt_261_500_ar1 Q2v_ab_lt_261_500_rr0 Q2v_ab_lt_261_500_rr1 (Q2v_psd_nonneg G u v Q2v_ab_lt_261_500_aa0 Q2v_ab_lt_261_500_aa0_ws Q2v_ab_lt_261_500_aa0_pos Q2v_ab_lt_261_500_aa0_eq) (Q2v_psd_nonneg G u v Q2v_ab_lt_261_500_ab0 Q2v_ab_lt_261_500_ab0_ws Q2v_ab_lt_261_500_ab0_pos Q2v_ab_lt_261_500_ab0_eq) (Q2v_psd_nonneg G u v Q2v_ab_lt_261_500_ab1 Q2v_ab_lt_261_500_ab1_ws Q2v_ab_lt_261_500_ab1_pos Q2v_ab_lt_261_500_ab1_eq) (Q2v_psd_nonneg G u v Q2v_ab_lt_261_500_ar0 Q2v_ab_lt_261_500_ar0_ws Q2v_ab_lt_261_500_ar0_pos Q2v_ab_lt_261_500_ar0_eq) (Q2v_psd_nonneg G u v Q2v_ab_lt_261_500_ar1 Q2v_ab_lt_261_500_ar1_ws Q2v_ab_lt_261_500_ar1_pos Q2v_ab_lt_261_500_ar1_eq) (Q2v_psd_nonneg G u v Q2v_ab_lt_261_500_rr0 Q2v_ab_lt_261_500_rr0_ws Q2v_ab_lt_261_500_rr0_pos Q2v_ab_lt_261_500_rr0_eq) (Q2v_psd_nonneg G u v Q2v_ab_lt_261_500_rr1 Q2v_ab_lt_261_500_rr1_ws Q2v_ab_lt_261_500_rr1_pos Q2v_ab_lt_261_500_rr1_eq))) (sum_term_Q1w_cbv0_nonneg G hTF hB u v huv .a (by intro h; cases h) Q1w_ab_lt_261_500_cbv0_a Q1w_ab_lt_261_500_cbv0_a_ws Q1w_ab_lt_261_500_cbv0_a_pos Q1w_ab_lt_261_500_cbv0_a_eq)) (sum_term_Q1w_cbv0_nonneg G hTF hB u v huv .r (by intro h; cases h) Q1w_ab_lt_261_500_cbv0_r Q1w_ab_lt_261_500_cbv0_r_ws Q1w_ab_lt_261_500_cbv0_r_pos Q1w_ab_lt_261_500_cbv0_r_eq)) (sum_term_Q1w_d0_nonneg G hTF hα u v .r Q1w_ab_lt_261_500_d0_r Q1w_ab_lt_261_500_d0_r_ws Q1w_ab_lt_261_500_d0_r_pos Q1w_ab_lt_261_500_d0_r_eq)) (sum_term_Q1w_he_nonneg G hTF u v huv hcov .a Q1w_ab_lt_261_500_he_a Q1w_ab_lt_261_500_he_a_ws Q1w_ab_lt_261_500_he_a_pos Q1w_ab_lt_261_500_he_a_eq)) (sum_term_Q1w_he_nonneg G hTF u v huv hcov .r Q1w_ab_lt_261_500_he_r Q1w_ab_lt_261_500_he_r_ws Q1w_ab_lt_261_500_he_r_pos Q1w_ab_lt_261_500_he_r_eq))

private theorem bound_ab_lt_261_500 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hB : ∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (hcomp_lb : ∀ U : Set V, 2 * U.ncard ≤ Fintype.card V → 2 * (Fintype.card V - U.ncard) ^ 2 < 25 * (G.induce (Set.univ \ U)).edgeSet.ncard)
    (hcut_all : ∀ u v : V, G.Adj u v → Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) → Fintype.card V ^ 2 * (G.neighborSet v).ncard < 25 * (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard * (Fintype.card V - 2 * (G.neighborSet u).ncard))
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (hmax : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard) :
    500 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) < 261 * Fintype.card V := by
  by_contra hneg
  push Not at hneg
  have hcov_vu : Fintype.card V < 2 * ((G.neighborSet v).ncard + (G.neighborSet u).ncard) := by omega
  have hmax_vu : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet v).ncard + (G.neighborSet u).ncard := by
    intro x y hxy; have := hmax x y hxy; omega
  have hneg_vu : 261 * Fintype.card V ≤ 500 * ((G.neighborSet v).ncard + (G.neighborSet u).ncard) := by
    rw [add_comm (G.neighborSet v).ncard (G.neighborSet u).ncard]; exact hneg
  exact flagR4_refute G hTF hn u v huv cert_ab_lt_261_500
    (sum_cert_ab_lt_261_500_nonneg G hTF hH hα hB hB3 hcomp_lb hcut_all u v huv hcov hmax hneg)
    (sum_cert_ab_lt_261_500_nonneg G hTF hH hα hB hB3 hcomp_lb hcut_all v u huv.symm hcov_vu hmax_vu hneg_vu)
    cert_ab_lt_261_500_neg

private def Q0v_eR_gt_17_1000 : Nat → Nat → ℤ
  | 0 => v16 101890935 6893280 10339920 (-36756390) (-101650380) 6893280 10339920 (-39851415) 29863110 (-1748820) (-36756390) (-101650380) 29863110 (-1748820) 20679840 (-41359680)
  | 1 => v16 6893280 1531840 2297760 (-765920) (-11488800) 1531840 2297760 6893280 (-765920) (-11488800) (-765920) (-11488800) (-765920) (-11488800) 4595520 (-9191040)
  | 2 => v16 10339920 2297760 3446640 (-1148880) (-17233200) 2297760 3446640 10339920 (-1148880) (-17233200) (-1148880) (-17233200) (-1148880) (-17233200) 6893280 (-13786560)
  | 3 => v16 (-36756390) (-765920) (-1148880) 16652090 28794248 (-765920) (-1148880) 29863110 (-15886170) (-17305448) 16652090 28794248 (-15886170) (-17305448) (-2297760) 4595520
  | 4 => v16 (-101650380) (-11488800) (-17233200) 28794248 121686946 (-11488800) (-17233200) (-1748820) (-17305448) 50645054 28794248 121686946 (-17305448) 50645054 (-34466400) 68932800
  | 5 => v16 6893280 1531840 2297760 (-765920) (-11488800) 1531840 2297760 6893280 (-765920) (-11488800) (-765920) (-11488800) (-765920) (-11488800) 4595520 (-9191040)
  | 6 => v16 10339920 2297760 3446640 (-1148880) (-17233200) 2297760 3446640 10339920 (-1148880) (-17233200) (-1148880) (-17233200) (-1148880) (-17233200) 6893280 (-13786560)
  | 7 => v16 (-39851415) 6893280 10339920 29863110 (-1748820) 6893280 10339920 101890935 (-36756390) (-101650380) 29863110 (-1748820) (-36756390) (-101650380) 20679840 (-41359680)
  | 8 => v16 29863110 (-765920) (-1148880) (-15886170) (-17305448) (-765920) (-1148880) (-36756390) 16652090 28794248 (-15886170) (-17305448) 16652090 28794248 (-2297760) 4595520
  | 9 => v16 (-1748820) (-11488800) (-17233200) (-17305448) 50645054 (-11488800) (-17233200) (-101650380) 28794248 121686946 (-17305448) 50645054 28794248 121686946 (-34466400) 68932800
  | 10 => v16 (-36756390) (-765920) (-1148880) 16652090 28794248 (-765920) (-1148880) 29863110 (-15886170) (-17305448) 16652090 28794248 (-15886170) (-17305448) (-2297760) 4595520
  | 11 => v16 (-101650380) (-11488800) (-17233200) 28794248 121686946 (-11488800) (-17233200) (-1748820) (-17305448) 50645054 28794248 121686946 (-17305448) 50645054 (-34466400) 68932800
  | 12 => v16 29863110 (-765920) (-1148880) (-15886170) (-17305448) (-765920) (-1148880) (-36756390) 16652090 28794248 (-15886170) (-17305448) 16652090 28794248 (-2297760) 4595520
  | 13 => v16 (-1748820) (-11488800) (-17233200) (-17305448) 50645054 (-11488800) (-17233200) (-101650380) 28794248 121686946 (-17305448) 50645054 28794248 121686946 (-34466400) 68932800
  | 14 => v16 20679840 4595520 6893280 (-2297760) (-34466400) 4595520 6893280 20679840 (-2297760) (-34466400) (-2297760) (-34466400) (-2297760) (-34466400) 13786560 (-27573120)
  | _ => v16 (-41359680) (-9191040) (-13786560) 4595520 68932800 (-9191040) (-13786560) (-41359680) 4595520 68932800 4595520 68932800 4595520 68932800 (-27573120) 55146240
private def Q0v_eR_gt_17_1000_ws : List (ℤ × (Nat → ℤ)) := [(195991, (v16 15 0 0 (-8) (-10) 0 0 (-15) 8 10 (-8) (-10) 8 10 0 0)), (99738, (v16 (-15) 0 0 5 12 0 0 15 (-5) (-12) 5 12 (-5) (-12) 0 0)), (19254, (v16 (-15) 0 0 8 9 0 0 15 (-8) (-9) 8 9 (-8) (-9) 0 0)), (382960, (v16 (-9) (-2) (-3) 1 15 (-2) (-3) (-9) 1 15 1 15 1 15 (-6) 12))]
private lemma Q0v_eR_gt_17_1000_pos : ∀ cw ∈ Q0v_eR_gt_17_1000_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q0v_eR_gt_17_1000_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl <;> norm_num
private theorem Q0v_eR_gt_17_1000_eq : (List.range 16).all (fun i => (List.range 16).all (fun j => Q0v_eR_gt_17_1000 i j == psdSum Q0v_eR_gt_17_1000_ws i j)) = true := by decide +kernel
private def Q2v_eR_gt_17_1000_aa0 : Nat → Nat → ℤ
  | 0 => v12 556515 0 0 0 (-2411565) 1669545 1669545 (-742020) 1298535 (-2597070) (-2597070) 2782575
  | 1 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-2411565) 0 0 0 10450115 (-7234695) (-7234695) 3215420 (-5626985) 11253970 11253970 (-12057825)
  | 5 => v12 1669545 0 0 0 (-7234695) 5008635 5008635 (-2226060) 3895605 (-7791210) (-7791210) 8347725
  | 6 => v12 1669545 0 0 0 (-7234695) 5008635 5008635 (-2226060) 3895605 (-7791210) (-7791210) 8347725
  | 7 => v12 (-742020) 0 0 0 3215420 (-2226060) (-2226060) 989360 (-1731380) 3462760 3462760 (-3710100)
  | 8 => v12 1298535 0 0 0 (-5626985) 3895605 3895605 (-1731380) 3029915 (-6059830) (-6059830) 6492675
  | 9 => v12 (-2597070) 0 0 0 11253970 (-7791210) (-7791210) 3462760 (-6059830) 12119660 12119660 (-12985350)
  | 10 => v12 (-2597070) 0 0 0 11253970 (-7791210) (-7791210) 3462760 (-6059830) 12119660 12119660 (-12985350)
  | _ => v12 2782575 0 0 0 (-12057825) 8347725 8347725 (-3710100) 6492675 (-12985350) (-12985350) 13912875
private def Q2v_eR_gt_17_1000_aa0_ws : List (ℤ × (Nat → ℤ)) := [(61835, (v12 (-3) 0 0 0 13 (-9) (-9) 4 (-7) 14 14 (-15)))]
private lemma Q2v_eR_gt_17_1000_aa0_pos : ∀ cw ∈ Q2v_eR_gt_17_1000_aa0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_eR_gt_17_1000_aa0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl <;> norm_num
private theorem Q2v_eR_gt_17_1000_aa0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_eR_gt_17_1000_aa0 i j == psdSum Q2v_eR_gt_17_1000_aa0_ws i j)) = true := by decide +kernel
private def Q2v_eR_gt_17_1000_ab0 : Nat → Nat → ℤ
  | 0 => v12 39322707 21585001 0 0 19858731 0 (-22927475) 0 23859663 (-99571431) (-134637951) 25069305
  | 1 => v12 21585001 67684267 0 0 (-22927475) 0 (-53274339) 0 (-3063378) 53366250 (-44668710) (-17066335)
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 19858731 (-22927475) 0 0 39322707 0 21585001 0 23859663 (-134637951) (-99571431) 25069305
  | 5 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 6 => v12 (-22927475) (-53274339) 0 0 21585001 0 67684267 0 (-3063378) (-44668710) 53366250 (-17066335)
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 23859663 (-3063378) 0 0 23859663 0 (-3063378) 0 21320118 (-100019718) (-100019718) 33304665
  | 9 => v12 (-99571431) 53366250 0 0 (-134637951) 0 (-44668710) 0 (-100019718) 524636532 444849912 (-133618965)
  | 10 => v12 (-134637951) (-44668710) 0 0 (-99571431) 0 53366250 0 (-100019718) 444849912 524636532 (-133618965)
  | _ => v12 25069305 (-17066335) 0 0 25069305 0 (-17066335) 0 33304665 (-133618965) (-133618965) 103663815
private def Q2v_eR_gt_17_1000_ab0_ws : List (ℤ × (Nat → ℤ)) := [(1744810, (v12 (-4) 0 0 0 (-4) 0 0 0 (-3) 15 15 (-2))), (349889, (v12 2 1 0 0 2 0 1 0 3 (-15) (-15) 10)), (11918, (v12 6 (-14) 0 0 (-6) 0 14 0 0 (-15) 15 0)), (258415, (v12 (-6) (-15) 0 0 6 0 15 0 0 (-12) 12 0)), (274203, (v12 1 (-5) 0 0 1 0 (-5) 0 3 (-7) (-7) 15))]
private lemma Q2v_eR_gt_17_1000_ab0_pos : ∀ cw ∈ Q2v_eR_gt_17_1000_ab0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_eR_gt_17_1000_ab0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_eR_gt_17_1000_ab0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_eR_gt_17_1000_ab0 i j == psdSum Q2v_eR_gt_17_1000_ab0_ws i j)) = true := by decide +kernel
private def Q2v_eR_gt_17_1000_ab1 : Nat → Nat → ℤ
  | 0 => v12 75326266 15285880 0 0 72978070 0 21219136 0 20536780 (-143605794) (-138747846) 0
  | 1 => v12 15285880 31615390 0 0 21219136 0 (-22584314) 0 4896250 (-6347910) (-62812830) 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 72978070 21219136 0 0 75326266 0 15285880 0 20536780 (-138747846) (-143605794) 0
  | 5 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 6 => v12 21219136 (-22584314) 0 0 15285880 0 31615390 0 4896250 (-62812830) (-6347910) 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 20536780 4896250 0 0 20536780 0 4896250 0 6799810 (-40291050) (-40291050) 0
  | 9 => v12 (-143605794) (-6347910) 0 0 (-138747846) 0 (-62812830) 0 (-40291050) 299988126 240132474 0
  | 10 => v12 (-138747846) (-62812830) 0 0 (-143605794) 0 (-6347910) 0 (-40291050) 240132474 299988126 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_eR_gt_17_1000_ab1_ws : List (ℤ × (Nat → ℤ)) := [(95178, (v12 (-6) (-1) 0 0 (-6) 0 (-1) 0 (-5) 15 15 0)), (5316, (v12 14 (-15) 0 0 (-14) 0 15 0 0 (-6) 6 0)), (132162, (v12 (-1) 14 0 0 1 0 (-14) 0 0 15 (-15) 0)), (1105090, (v12 8 2 0 0 8 0 2 0 2 (-15) (-15) 0))]
private lemma Q2v_eR_gt_17_1000_ab1_pos : ∀ cw ∈ Q2v_eR_gt_17_1000_ab1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_eR_gt_17_1000_ab1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_eR_gt_17_1000_ab1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_eR_gt_17_1000_ab1 i j == psdSum Q2v_eR_gt_17_1000_ab1_ws i j)) = true := by decide +kernel
private def Q2v_eR_gt_17_1000_ar0 : Nat → Nat → ℤ
  | 0 => v12 378675797 (-175802574) 0 0 65105628 (-213382486) 84060957 (-225392887) 65774409 (-455441163) (-539805597) (-111447641)
  | 1 => v12 (-175802574) 92734577 0 0 (-23052655) 86356095 (-51408939) 107305321 (-16141538) 189361809 205770279 77182178
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 65105628 (-23052655) 0 0 68631581 (-126568017) 65787858 (-138984884) 42931219 (-188283645) (-188344689) (-41649880)
  | 5 => v12 (-213382486) 86356095 0 0 (-126568017) 308837627 (-140619753) 260575037 (-103250760) 468775413 488764629 84338080
  | 6 => v12 84060957 (-51408939) 0 0 65787858 (-140619753) 125051235 (-201902541) 22489353 (-188324265) (-124659453) (-159213666)
  | 7 => v12 (-225392887) 107305321 0 0 (-138984884) 260575037 (-201902541) 422842159 (-60079477) 417277209 366835689 280917206
  | 8 => v12 65774409 (-16141538) 0 0 42931219 (-103250760) 22489353 (-60079477) 46429028 (-164056554) (-199424442) 20965984
  | 9 => v12 (-455441163) 189361809 0 0 (-188283645) 468775413 (-188324265) 417277209 (-164056554) 803999946 899376996 114249981
  | 10 => v12 (-539805597) 205770279 0 0 (-188344689) 488764629 (-124659453) 366835689 (-199424442) 899376996 1100008722 (-115581)
  | _ => v12 (-111447641) 77182178 0 0 (-41649880) 84338080 (-159213666) 280917206 20965984 114249981 (-115581) 335629087
private def Q2v_eR_gt_17_1000_ar0_ws : List (ℤ × (Nat → ℤ)) := [(46949, (v12 15 (-4) 0 0 (-4) 6 (-3) (-11) 1 (-9) (-15) (-7))), (2150271, (v12 (-4) 1 0 0 (-5) 11 (-5) 9 (-4) 15 15 2)), (847035, (v12 14 (-8) 0 0 (-1) (-6) 2 0 1 (-13) (-15) (-1))), (192126, (v12 (-3) 3 0 0 (-5) 1 1 2 (-1) 9 12 (-15))), (941493, (v12 (-12) 6 0 0 (-3) 4 (-5) 15 0 11 11 13)), (1215398, (v12 (-5) 0 0 0 0 1 6 (-5) (-3) 6 15 (-10)))]
private lemma Q2v_eR_gt_17_1000_ar0_pos : ∀ cw ∈ Q2v_eR_gt_17_1000_ar0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_eR_gt_17_1000_ar0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_eR_gt_17_1000_ar0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_eR_gt_17_1000_ar0 i j == psdSum Q2v_eR_gt_17_1000_ar0_ws i j)) = true := by decide +kernel
private def Q2v_eR_gt_17_1000_ar1 : Nat → Nat → ℤ
  | 0 => v12 160835665 421950904 0 0 19271859 85543345 (-119700600) 0 (-40514948) 191852385 (-470278713) 0
  | 1 => v12 421950904 1307236606 0 0 (-31648116) 470825014 (-467038878) 0 (-94996184) 680508744 (-1443830910) 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 19271859 (-31648116) 0 0 53080154 (-87363118) 52001116 0 (-24443353) (-22064235) 32766600 0
  | 5 => v12 85543345 470825014 0 0 (-87363118) 388006780 (-224549110) 0 (-13054187) 329297119 (-544964466) 0
  | 6 => v12 (-119700600) (-467038878) 0 0 52001116 (-224549110) 236428170 0 16276664 (-275349848) 482244762 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 (-40514948) (-94996184) 0 0 (-24443353) (-13054187) 16276664 0 25501537 (-67718942) 106153233 0
  | 9 => v12 191852385 680508744 0 0 (-22064235) 329297119 (-275349848) 0 (-67718942) 452769493 (-742807515) 0
  | 10 => v12 (-470278713) (-1443830910) 0 0 32766600 (-544964466) 482244762 0 106153233 (-742807515) 1632374772 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_eR_gt_17_1000_ar1_ws : List (ℤ × (Nat → ℤ)) := [(426119, (v12 (-2) 10 0 0 (-9) 15 (-10) 0 3 8 (-9) 0)), (89820, (v12 (-7) (-8) 0 0 (-6) 3 (-6) 0 7 (-15) 14 0)), (1651600, (v12 5 11 0 0 1 2 1 0 (-1) 2 (-15) 0)), (1614228, (v12 5 15 0 0 2 3 (-6) 0 (-3) 11 (-14) 0)), (1085634, (v12 1 11 0 0 (-2) 15 (-5) 0 (-1) 11 (-15) 0)), (2879947, (v12 (-5) (-14) 0 0 1 (-3) 6 0 0 (-5) 15 0))]
private lemma Q2v_eR_gt_17_1000_ar1_pos : ∀ cw ∈ Q2v_eR_gt_17_1000_ar1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_eR_gt_17_1000_ar1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_eR_gt_17_1000_ar1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_eR_gt_17_1000_ar1 i j == psdSum Q2v_eR_gt_17_1000_ar1_ws i j)) = true := by decide +kernel
private def Q2v_eR_gt_17_1000_rr0 : Nat → Nat → ℤ
  | 0 => v12 39529330 (-52524714) (-52524714) (-2257268) 12417266 (-1689594) (-1689594) (-49703380) 6782058 (-21465978) (-21465978) (-73405548)
  | 1 => v12 (-52524714) 117253717 117253717 4470402 (-1689594) (-5423533) (-5423533) 134473962 (-45752544) 81335514 81335514 93184794
  | 2 => v12 (-52524714) 117253717 117253717 4470402 (-1689594) (-5423533) (-5423533) 134473962 (-45752544) 81335514 81335514 93184794
  | 3 => v12 (-2257268) 4470402 4470402 163232741 (-49703380) 134473962 134473962 18638895 (-66084666) 111834868 111834868 98840022
  | 4 => v12 12417266 (-1689594) (-1689594) (-49703380) 39529330 (-52524714) (-52524714) (-2257268) 6782058 (-21465978) (-21465978) (-73405548)
  | 5 => v12 (-1689594) (-5423533) (-5423533) 134473962 (-52524714) 117253717 117253717 4470402 (-45752544) 81335514 81335514 93184794
  | 6 => v12 (-1689594) (-5423533) (-5423533) 134473962 (-52524714) 117253717 117253717 4470402 (-45752544) 81335514 81335514 93184794
  | 7 => v12 (-49703380) 134473962 134473962 18638895 (-2257268) 4470402 4470402 163232741 (-66084666) 111834868 111834868 98840022
  | 8 => v12 6782058 (-45752544) (-45752544) (-66084666) 6782058 (-45752544) (-45752544) (-66084666) 55915092 (-88110546) (-88110546) (-42372054)
  | 9 => v12 (-21465978) 81335514 81335514 111834868 (-21465978) 81335514 81335514 111834868 (-88110546) 143463394 143463394 96026460
  | 10 => v12 (-21465978) 81335514 81335514 111834868 (-21465978) 81335514 81335514 111834868 (-88110546) 143463394 143463394 96026460
  | _ => v12 (-73405548) 93184794 93184794 98840022 (-73405548) 93184794 93184794 98840022 (-42372054) 96026460 96026460 217403082
private def Q2v_eR_gt_17_1000_rr0_ws : List (ℤ × (Nat → ℤ)) := [(211813, (v12 8 (-15) (-15) 14 (-8) 15 15 (-14) 0 0 0 0)), (136807, (v12 0 (-10) (-10) 15 0 10 10 (-15) 0 0 0 0)), (627578, (v12 3 (-9) (-9) (-12) 3 (-9) (-9) (-12) 9 (-15) (-15) (-12))), (564586, (v12 (-6) 3 3 1 (-6) 3 3 1 3 (-2) (-2) 15))]
private lemma Q2v_eR_gt_17_1000_rr0_pos : ∀ cw ∈ Q2v_eR_gt_17_1000_rr0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_eR_gt_17_1000_rr0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_eR_gt_17_1000_rr0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_eR_gt_17_1000_rr0 i j == psdSum Q2v_eR_gt_17_1000_rr0_ws i j)) = true := by decide +kernel
private def Q2v_eR_gt_17_1000_rr1 : Nat → Nat → ℤ
  | 0 => v12 552706427 91843817 91843817 0 (-236132323) (-114456253) (-114456253) 0 (-33918654) (-169593270) (-169593270) 0
  | 1 => v12 91843817 630927428 (-574569364) 0 (-114456253) 161578838 (-214706554) 0 2422761 416930295 (-392702685) 0
  | 2 => v12 91843817 (-574569364) 630927428 0 (-114456253) (-214706554) 161578838 0 2422761 (-392702685) 416930295 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-236132323) (-114456253) (-114456253) 0 552706427 91843817 91843817 0 (-33918654) (-169593270) (-169593270) 0
  | 5 => v12 (-114456253) 161578838 (-214706554) 0 91843817 630927428 (-574569364) 0 2422761 416930295 (-392702685) 0
  | 6 => v12 (-114456253) (-214706554) 161578838 0 91843817 (-574569364) 630927428 0 2422761 (-392702685) 416930295 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 (-33918654) 2422761 2422761 0 (-33918654) 2422761 2422761 0 7268283 36341415 36341415 0
  | 9 => v12 (-169593270) 416930295 (-392702685) 0 (-169593270) 416930295 (-392702685) 0 36341415 599302125 (-235887975) 0
  | 10 => v12 (-169593270) (-392702685) 416930295 0 (-169593270) (-392702685) 416930295 0 36341415 (-235887975) 599302125 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_eR_gt_17_1000_rr1_ws : List (ℤ × (Nat → ℤ)) := [(921346, (v12 0 (-15) 15 0 0 15 (-15) 0 0 0 0 0)), (45077, (v12 (-15) (-1) (-1) 0 15 1 1 0 0 0 0 0)), (212976, (v12 0 (-11) 11 0 0 (-11) 11 0 0 (-15) 15 0)), (1707898, (v12 15 4 4 0 (-15) (-4) (-4) 0 0 0 0 0)), (1643002, (v12 0 15 (-15) 0 0 15 (-15) 0 0 15 (-15) 0)), (807587, (v12 14 (-1) (-1) 0 14 (-1) (-1) 0 (-3) (-15) (-15) 0))]
private lemma Q2v_eR_gt_17_1000_rr1_pos : ∀ cw ∈ Q2v_eR_gt_17_1000_rr1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_eR_gt_17_1000_rr1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_eR_gt_17_1000_rr1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_eR_gt_17_1000_rr1 i j == psdSum Q2v_eR_gt_17_1000_rr1_ws i j)) = true := by decide +kernel
private def Q1w_eR_gt_17_1000_cbv0_a : Nat → Nat → ℤ
  | 0 => v6 1337149 0 (-2325244) (-3139194) 2790522 (-6104625)
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 (-2325244) 0 68871312 62175888 (-85459848) 130951620
  | 3 => v6 (-3139194) 0 62175888 56990841 (-77081010) 119633535
  | 4 => v6 2790522 0 (-85459848) (-77081010) 106491048 (-163617840)
  | _ => v6 (-6104625) 0 130951620 119633535 (-163617840) 254803050
private def Q1w_eR_gt_17_1000_cbv0_a_ws : List (ℤ × (Nat → ℤ)) := [(96917, (v6 (-3) 0 4 6 (-6) 15)), (29056, (v6 (-4) 0 10 12 (-9) 15)), (1006485, (v6 0 0 8 7 (-10) 15))]
private lemma Q1w_eR_gt_17_1000_cbv0_a_pos : ∀ cw ∈ Q1w_eR_gt_17_1000_cbv0_a_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_eR_gt_17_1000_cbv0_a_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q1w_eR_gt_17_1000_cbv0_a_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_eR_gt_17_1000_cbv0_a i j == psdSum Q1w_eR_gt_17_1000_cbv0_a_ws i j)) = true := by decide +kernel
private def Q1w_eR_gt_17_1000_cbv0_r : Nat → Nat → ℤ
  | 0 => v6 234694410 (-346691844) (-52767818) (-203869921) 67235171 (-356359125)
  | 1 => v6 (-346691844) 590901426 74167050 367544067 (-134506911) 603442125
  | 2 => v6 (-52767818) 74167050 14625172 38183320 (-13860010) 74167050
  | 3 => v6 (-203869921) 367544067 38183320 245699889 (-88365292) 377014932
  | 4 => v6 67235171 (-134506911) (-13860010) (-88365292) 35368231 (-136204983)
  | _ => v6 (-356359125) 603442125 74167050 377014932 (-136204983) 620359473
private def Q1w_eR_gt_17_1000_cbv0_r_ws : List (ℤ × (Nat → ℤ)) := [(194680, (v6 2 15 (-1) 14 (-8) 15)), (457254, (v6 8 (-12) 0 (-9) 2 (-15))), (493479, (v6 (-11) 15 2 12 (-3) 15)), (1384064, (v6 10 (-15) (-3) (-7) 3 (-15))), (261363, (v6 5 (-15) 0 (-11) 4 (-14)))]
private lemma Q1w_eR_gt_17_1000_cbv0_r_pos : ∀ cw ∈ Q1w_eR_gt_17_1000_cbv0_r_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_eR_gt_17_1000_cbv0_r_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q1w_eR_gt_17_1000_cbv0_r_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_eR_gt_17_1000_cbv0_r i j == psdSum Q1w_eR_gt_17_1000_cbv0_r_ws i j)) = true := by decide +kernel
private def Q1w_eR_gt_17_1000_du_a : Nat → Nat → ℤ
  | 0 => v6 1336960 0 167120 (-334240) (-167120) (-2506800)
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 167120 0 20890 (-41780) (-20890) (-313350)
  | 3 => v6 (-334240) 0 (-41780) 83560 41780 626700
  | 4 => v6 (-167120) 0 (-20890) 41780 20890 313350
  | _ => v6 (-2506800) 0 (-313350) 626700 313350 4700250
private def Q1w_eR_gt_17_1000_du_a_ws : List (ℤ × (Nat → ℤ)) := [(20890, (v6 (-8) 0 (-1) 2 1 15))]
private lemma Q1w_eR_gt_17_1000_du_a_pos : ∀ cw ∈ Q1w_eR_gt_17_1000_du_a_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_eR_gt_17_1000_du_a_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl <;> norm_num
private theorem Q1w_eR_gt_17_1000_du_a_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_eR_gt_17_1000_du_a i j == psdSum Q1w_eR_gt_17_1000_du_a_ws i j)) = true := by decide +kernel
private def Q1w_eR_gt_17_1000_he_a : Nat → Nat → ℤ
  | 0 => v6 915038 0 496030 (-1488090) 125578 (-1386790)
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 496030 0 3399300 (-10197900) 4325430 (-4883900)
  | 3 => v6 (-1488090) 0 (-10197900) 30593700 (-12976290) 14651700
  | 4 => v6 125578 0 4325430 (-12976290) 5807238 (-5810030)
  | _ => v6 (-1386790) 0 (-4883900) 14651700 (-5810030) 7556180
private def Q1w_eR_gt_17_1000_he_a_ws : List (ℤ × (Nat → ℤ)) := [(74230, (v6 (-3) 0 (-5) 15 (-5) 9)), (61742, (v6 2 0 (-5) 15 (-8) 5))]
private lemma Q1w_eR_gt_17_1000_he_a_pos : ∀ cw ∈ Q1w_eR_gt_17_1000_he_a_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_eR_gt_17_1000_he_a_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl <;> norm_num
private theorem Q1w_eR_gt_17_1000_he_a_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_eR_gt_17_1000_he_a i j == psdSum Q1w_eR_gt_17_1000_he_a_ws i j)) = true := by decide +kernel
private def Q1w_eR_gt_17_1000_he_r : Nat → Nat → ℤ
  | 0 => v6 122840722 (-62736048) (-118017278) 65721552 (-1378455) (-16877460)
  | 1 => v6 (-62736048) 35536042 65721552 (-32974678) (-318105) (-17937810)
  | 2 => v6 (-118017278) 65721552 122840722 (-62736048) (-1378455) (-16877460)
  | 3 => v6 65721552 (-32974678) (-62736048) 35536042 (-318105) (-17937810)
  | 4 => v6 (-1378455) (-318105) (-1378455) (-318105) 1590525 (-1590525)
  | _ => v6 (-16877460) (-17937810) (-16877460) (-17937810) (-1590525) 275429250
private def Q1w_eR_gt_17_1000_he_r_ws : List (ℤ × (Nat → ℤ)) := [(7069, (v6 (-13) (-3) (-13) (-3) 15 (-15))), (1217061, (v6 (-1) (-1) (-1) (-1) 0 15)), (535240, (v6 (-15) 8 15 (-8) 0 0))]
private lemma Q1w_eR_gt_17_1000_he_r_pos : ∀ cw ∈ Q1w_eR_gt_17_1000_he_r_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_eR_gt_17_1000_he_r_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q1w_eR_gt_17_1000_he_r_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_eR_gt_17_1000_he_r i j == psdSum Q1w_eR_gt_17_1000_he_r_ws i j)) = true := by decide +kernel
private def cert_eR_gt_17_1000 (g : R4) : ℤ :=
  term_target_eR_le_17_1000 159209 g +
  term_maxedge_c 36964031 .a .b .a false true g +
  term_hcut_c 2560335 .a g +
  term_fcut_xR1_A_c 5715601 .a g +
  term_fcut_xR1_A_c 10725276 .b g +
  term_fcut_xR1_A_c 9560607 .r g +
  term_cb3_v01_c 315164855 .a .r .a false true g +
  term_cb3_v01_c 241969028 .a .r .b false false g +
  term_cb3_v01_c 1199608654 .a .r .b false true g +
  term_cb3_v01_c 230620835 .a .r .b true false g +
  term_cb3_v01_c 606287628 .a .r .b true true g +
  term_cb3_v01_c 514947479 .a .r .r true true g +
  term_cb3_v01_c 148178624 .r .r .a true true g +
  term_cb3_v01_c 87943891 .r .r .b false false g +
  term_cb3_v01_c 1000024554 .r .r .b false true g +
  term_cb3_v01_c 346790788 .r .r .r true true g +
  term_Rv01_c 49140485 .a .a g +
  term_R01_c 1487364 .a .b g +
  term_Rv01_c 37362594 .a .r g +
  term_Rv01_c 26546529 .r .r g +
  term_Q0v Q0v_eR_gt_17_1000 g +
  term_Q2v_all Q2v_eR_gt_17_1000_aa0 Q2v_eR_gt_17_1000_ab0 Q2v_eR_gt_17_1000_ab1 Q2v_eR_gt_17_1000_ar0 Q2v_eR_gt_17_1000_ar1 Q2v_eR_gt_17_1000_rr0 Q2v_eR_gt_17_1000_rr1 g +
  term_Q1w_cbv0 .a Q1w_eR_gt_17_1000_cbv0_a g +
  term_Q1w_cbv0 .r Q1w_eR_gt_17_1000_cbv0_r g +
  term_Q1w_du .a Q1w_eR_gt_17_1000_du_a g +
  term_Q1w_he .a Q1w_eR_gt_17_1000_he_a g +
  term_Q1w_he .r Q1w_eR_gt_17_1000_he_r g

set_option maxHeartbeats 4000000 in
private theorem cert_eR_gt_17_1000_neg : allCanons.all (fun g => isNegInt (symEval cert_eR_gt_17_1000 g)) = true := by decide +kernel

private lemma sum_cert_eR_gt_17_1000_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hB : ∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (hcomp_lb : ∀ U : Set V, 2 * U.ncard ≤ Fintype.card V → 2 * (Fintype.card V - U.ncard) ^ 2 < 25 * (G.induce (Set.univ \ U)).edgeSet.ncard)
    (hcut_all : ∀ u v : V, G.Adj u v → Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) → Fintype.card V ^ 2 * (G.neighborSet v).ncard < 25 * (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard * (Fintype.card V - 2 * (G.neighborSet u).ncard))
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (hmax : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (hneg : 1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard ≤ 17 * Fintype.card V ^ 2) :
    0 ≤ ∑ f : Fin 4 → V, cert_eR_gt_17_1000 (ofVerts G u v f) := by
  have _ := hH; have _ := hα; have _ := hB; have _ := hB3; have _ := hcomp_lb; have _ := hcut_all; have _ := hmax
  dsimp only [cert_eR_gt_17_1000]
  exact (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum_target_eR_le_17_1000_nonneg G u v 159209 (by norm_num) hneg) (sum_term_maxedge_c_nonneg G hTF u v huv hmax 36964031 (by norm_num) .a .b .a false true)) (sum_term_hcut_c_nonneg G hTF u v huv (hcut_all u v huv hcov) (by have := deg_lt_two_fifths_of_alpha G hTF hα u; omega) 2560335 (by norm_num) .a)) (sum_term_fcut_xR1_A_c_nonneg G hTF hH hα u v huv hcov 5715601 (by norm_num) .a)) (sum_term_fcut_xR1_A_c_nonneg G hTF hH hα u v huv hcov 10725276 (by norm_num) .b)) (sum_term_fcut_xR1_A_c_nonneg G hTF hH hα u v huv hcov 9560607 (by norm_num) .r)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 315164855 (by norm_num) .a .r .a (by intro h; cases h) (by intro h; cases h) false true)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 241969028 (by norm_num) .a .r .b (by intro h; cases h) (by intro h; cases h) false false)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 1199608654 (by norm_num) .a .r .b (by intro h; cases h) (by intro h; cases h) false true)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 230620835 (by norm_num) .a .r .b (by intro h; cases h) (by intro h; cases h) true false)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 606287628 (by norm_num) .a .r .b (by intro h; cases h) (by intro h; cases h) true true)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 514947479 (by norm_num) .a .r .r (by intro h; cases h) (by intro h; cases h) true true)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 148178624 (by norm_num) .r .r .a (by intro h; cases h) (by intro h; cases h) true true)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 87943891 (by norm_num) .r .r .b (by intro h; cases h) (by intro h; cases h) false false)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 1000024554 (by norm_num) .r .r .b (by intro h; cases h) (by intro h; cases h) false true)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 346790788 (by norm_num) .r .r .r (by intro h; cases h) (by intro h; cases h) true true)) (sum_term_Rv01_c_nonneg G hTF hB3 hcomp_lb u v huv 49140485 (by norm_num) .a .a (by intro h; cases h) (by intro h; cases h))) (sum_term_R01_c_nonneg G hB hcomp_lb u v 1487364 (by norm_num) .a .b)) (sum_term_Rv01_c_nonneg G hTF hB3 hcomp_lb u v huv 37362594 (by norm_num) .a .r (by intro h; cases h) (by intro h; cases h))) (sum_term_Rv01_c_nonneg G hTF hB3 hcomp_lb u v huv 26546529 (by norm_num) .r .r (by intro h; cases h) (by intro h; cases h))) (sum_term_Q0v_nonneg G u v Q0v_eR_gt_17_1000 Q0v_eR_gt_17_1000_ws Q0v_eR_gt_17_1000_pos Q0v_eR_gt_17_1000_eq)) (sum_term_Q2v_all_nonneg G u v Q2v_eR_gt_17_1000_aa0 Q2v_eR_gt_17_1000_ab0 Q2v_eR_gt_17_1000_ab1 Q2v_eR_gt_17_1000_ar0 Q2v_eR_gt_17_1000_ar1 Q2v_eR_gt_17_1000_rr0 Q2v_eR_gt_17_1000_rr1 (Q2v_psd_nonneg G u v Q2v_eR_gt_17_1000_aa0 Q2v_eR_gt_17_1000_aa0_ws Q2v_eR_gt_17_1000_aa0_pos Q2v_eR_gt_17_1000_aa0_eq) (Q2v_psd_nonneg G u v Q2v_eR_gt_17_1000_ab0 Q2v_eR_gt_17_1000_ab0_ws Q2v_eR_gt_17_1000_ab0_pos Q2v_eR_gt_17_1000_ab0_eq) (Q2v_psd_nonneg G u v Q2v_eR_gt_17_1000_ab1 Q2v_eR_gt_17_1000_ab1_ws Q2v_eR_gt_17_1000_ab1_pos Q2v_eR_gt_17_1000_ab1_eq) (Q2v_psd_nonneg G u v Q2v_eR_gt_17_1000_ar0 Q2v_eR_gt_17_1000_ar0_ws Q2v_eR_gt_17_1000_ar0_pos Q2v_eR_gt_17_1000_ar0_eq) (Q2v_psd_nonneg G u v Q2v_eR_gt_17_1000_ar1 Q2v_eR_gt_17_1000_ar1_ws Q2v_eR_gt_17_1000_ar1_pos Q2v_eR_gt_17_1000_ar1_eq) (Q2v_psd_nonneg G u v Q2v_eR_gt_17_1000_rr0 Q2v_eR_gt_17_1000_rr0_ws Q2v_eR_gt_17_1000_rr0_pos Q2v_eR_gt_17_1000_rr0_eq) (Q2v_psd_nonneg G u v Q2v_eR_gt_17_1000_rr1 Q2v_eR_gt_17_1000_rr1_ws Q2v_eR_gt_17_1000_rr1_pos Q2v_eR_gt_17_1000_rr1_eq))) (sum_term_Q1w_cbv0_nonneg G hTF hB u v huv .a (by intro h; cases h) Q1w_eR_gt_17_1000_cbv0_a Q1w_eR_gt_17_1000_cbv0_a_ws Q1w_eR_gt_17_1000_cbv0_a_pos Q1w_eR_gt_17_1000_cbv0_a_eq)) (sum_term_Q1w_cbv0_nonneg G hTF hB u v huv .r (by intro h; cases h) Q1w_eR_gt_17_1000_cbv0_r Q1w_eR_gt_17_1000_cbv0_r_ws Q1w_eR_gt_17_1000_cbv0_r_pos Q1w_eR_gt_17_1000_cbv0_r_eq)) (sum_term_Q1w_du_nonneg G hTF hα u v .a Q1w_eR_gt_17_1000_du_a Q1w_eR_gt_17_1000_du_a_ws Q1w_eR_gt_17_1000_du_a_pos Q1w_eR_gt_17_1000_du_a_eq)) (sum_term_Q1w_he_nonneg G hTF u v huv hcov .a Q1w_eR_gt_17_1000_he_a Q1w_eR_gt_17_1000_he_a_ws Q1w_eR_gt_17_1000_he_a_pos Q1w_eR_gt_17_1000_he_a_eq)) (sum_term_Q1w_he_nonneg G hTF u v huv hcov .r Q1w_eR_gt_17_1000_he_r Q1w_eR_gt_17_1000_he_r_ws Q1w_eR_gt_17_1000_he_r_pos Q1w_eR_gt_17_1000_he_r_eq))

private theorem bound_eR_gt_17_1000 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hB : ∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (hcomp_lb : ∀ U : Set V, 2 * U.ncard ≤ Fintype.card V → 2 * (Fintype.card V - U.ncard) ^ 2 < 25 * (G.induce (Set.univ \ U)).edgeSet.ncard)
    (hcut_all : ∀ u v : V, G.Adj u v → Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) → Fintype.card V ^ 2 * (G.neighborSet v).ncard < 25 * (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard * (Fintype.card V - 2 * (G.neighborSet u).ncard))
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (hmax : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard) :
    17 * Fintype.card V ^ 2 < 1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard := by
  by_contra hneg
  push Not at hneg
  have hcov_vu : Fintype.card V < 2 * ((G.neighborSet v).ncard + (G.neighborSet u).ncard) := by omega
  have hmax_vu : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet v).ncard + (G.neighborSet u).ncard := by
    intro x y hxy; have := hmax x y hxy; omega
  have hneg_vu : 1000 * (G.induce (Set.univ \ (G.neighborSet v ∪ G.neighborSet u))).edgeSet.ncard ≤ 17 * Fintype.card V ^ 2 := by
    rw [Set.union_comm]; exact hneg
  exact flagR4_refute G hTF hn u v huv cert_eR_gt_17_1000
    (sum_cert_eR_gt_17_1000_nonneg G hTF hH hα hB hB3 hcomp_lb hcut_all u v huv hcov hmax hneg)
    (sum_cert_eR_gt_17_1000_nonneg G hTF hH hα hB hB3 hcomp_lb hcut_all v u huv.symm hcov_vu hmax_vu hneg_vu)
    cert_eR_gt_17_1000_neg

private def Q0v_eR_lt_22_1000 : Nat → Nat → ℤ
  | 0 => v16 3870119 (-2509200) (-1337256) 5372097 (-7621023) (-2509200) (-1337256) (-441371) (-9218553) 6785607 5372097 (-7621023) (-9218553) 6785607 6187392 (-10660410)
  | 1 => v16 (-2509200) 4182000 836400 2509200 0 4182000 836400 (-2509200) 2509200 0 2509200 0 2509200 0 (-7527600) 12546000
  | 2 => v16 (-1337256) 836400 3508944 2172672 1670832 836400 3508944 (-1337256) 2172672 1670832 2172672 1670832 2172672 1670832 (-8188848) 15040440
  | 3 => v16 5372097 2509200 2172672 30437586 (-26571159) 2509200 2172672 (-9218553) (-25755714) 28241991 30437586 (-26571159) (-25755714) 28241991 (-7858224) 13793220
  | 4 => v16 (-7621023) 0 1670832 (-26571159) 27597921 0 1670832 6785607 28241991 (-25927089) (-26571159) 27597921 28241991 (-25927089) (-3341664) 6265620
  | 5 => v16 (-2509200) 4182000 836400 2509200 0 4182000 836400 (-2509200) 2509200 0 2509200 0 2509200 0 (-7527600) 12546000
  | 6 => v16 (-1337256) 836400 3508944 2172672 1670832 836400 3508944 (-1337256) 2172672 1670832 2172672 1670832 2172672 1670832 (-8188848) 15040440
  | 7 => v16 (-441371) (-2509200) (-1337256) (-9218553) 6785607 (-2509200) (-1337256) 3870119 5372097 (-7621023) (-9218553) 6785607 5372097 (-7621023) 6187392 (-10660410)
  | 8 => v16 (-9218553) 2509200 2172672 (-25755714) 28241991 2509200 2172672 5372097 30437586 (-26571159) (-25755714) 28241991 30437586 (-26571159) (-7858224) 13793220
  | 9 => v16 6785607 0 1670832 28241991 (-25927089) 0 1670832 (-7621023) (-26571159) 27597921 28241991 (-25927089) (-26571159) 27597921 (-3341664) 6265620
  | 10 => v16 5372097 2509200 2172672 30437586 (-26571159) 2509200 2172672 (-9218553) (-25755714) 28241991 30437586 (-26571159) (-25755714) 28241991 (-7858224) 13793220
  | 11 => v16 (-7621023) 0 1670832 (-26571159) 27597921 0 1670832 6785607 28241991 (-25927089) (-26571159) 27597921 28241991 (-25927089) (-3341664) 6265620
  | 12 => v16 (-9218553) 2509200 2172672 (-25755714) 28241991 2509200 2172672 5372097 30437586 (-26571159) (-25755714) 28241991 30437586 (-26571159) (-7858224) 13793220
  | 13 => v16 6785607 0 1670832 28241991 (-25927089) 0 1670832 (-7621023) (-26571159) 27597921 28241991 (-25927089) (-26571159) 27597921 (-3341664) 6265620
  | 14 => v16 6187392 (-7527600) (-8188848) (-7858224) (-3341664) (-7527600) (-8188848) 6187392 (-7858224) (-3341664) (-7858224) (-3341664) (-7858224) (-3341664) 26916336 (-47645280)
  | _ => v16 (-10660410) 12546000 15040440 13793220 6265620 12546000 15040440 (-10660410) 13793220 6265620 13793220 6265620 13793220 6265620 (-47645280) 84630150
private def Q0v_eR_lt_22_1000_ws : List (ℤ × (Nat → ℤ)) := [(78869, (v16 (-5) 0 0 (-15) 15 0 0 5 15 (-15) (-15) 15 15 (-15) 0 0)), (167280, (v16 3 (-5) (-1) (-3) 0 (-5) (-1) 3 (-3) 0 (-3) 0 (-3) 0 9 (-15))), (208854, (v16 1 0 (-4) (-2) (-2) 0 (-4) 1 (-2) (-2) (-2) (-2) (-2) (-2) 8 (-15))), (46005, (v16 (-2) 0 0 (-15) 14 0 0 2 15 (-14) (-15) 14 15 (-14) 0 0))]
private lemma Q0v_eR_lt_22_1000_pos : ∀ cw ∈ Q0v_eR_lt_22_1000_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q0v_eR_lt_22_1000_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl <;> norm_num
private theorem Q0v_eR_lt_22_1000_eq : (List.range 16).all (fun i => (List.range 16).all (fun j => Q0v_eR_lt_22_1000 i j == psdSum Q0v_eR_lt_22_1000_ws i j)) = true := by decide +kernel
private def Q2v_eR_lt_22_1000_aa0 : Nat → Nat → ℤ
  | 0 => v12 291428 0 0 0 (-3205708) (-291428) (-291428) (-2622852) 4079992 (-4371420) (-4371420) (-1748568)
  | 1 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-3205708) 0 0 0 35262788 3205708 3205708 28851372 (-44879912) 48085620 48085620 19234248
  | 5 => v12 (-291428) 0 0 0 3205708 14495750 (-13912894) 2622852 (-4079992) 28045290 (-19302450) 1748568
  | 6 => v12 (-291428) 0 0 0 3205708 (-13912894) 14495750 2622852 (-4079992) (-19302450) 28045290 1748568
  | 7 => v12 (-2622852) 0 0 0 28851372 2622852 2622852 23605668 (-36719928) 39342780 39342780 15737112
  | 8 => v12 4079992 0 0 0 (-44879912) (-4079992) (-4079992) (-36719928) 57119888 (-61199880) (-61199880) (-24479952)
  | 9 => v12 (-4371420) 0 0 0 48085620 28045290 (-19302450) 39342780 (-61199880) 105027750 26114850 26228520
  | 10 => v12 (-4371420) 0 0 0 48085620 (-19302450) 28045290 39342780 (-61199880) 26114850 105027750 26228520
  | _ => v12 (-1748568) 0 0 0 19234248 1748568 1748568 15737112 (-24479952) 26228520 26228520 10491408
private def Q2v_eR_lt_22_1000_aa0_ws : List (ℤ × (Nat → ℤ)) := [(175362, (v12 0 0 0 0 0 (-9) 9 0 0 (-15) 15 0)), (291428, (v12 (-1) 0 0 0 11 1 1 9 (-14) 15 15 6))]
private lemma Q2v_eR_lt_22_1000_aa0_pos : ∀ cw ∈ Q2v_eR_lt_22_1000_aa0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_eR_lt_22_1000_aa0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl <;> norm_num
private theorem Q2v_eR_lt_22_1000_aa0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_eR_lt_22_1000_aa0 i j == psdSum Q2v_eR_lt_22_1000_aa0_ws i j)) = true := by decide +kernel
private def Q2v_eR_lt_22_1000_ab0 : Nat → Nat → ℤ
  | 0 => v12 14973922 15263005 0 0 3858620 0 105775 0 (-29590688) 31935057 31935057 10877039
  | 1 => v12 15263005 76006823 0 0 105775 0 27307027 0 (-87688475) 172889205 117584775 (-55755715)
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 3858620 105775 0 0 14973922 0 15263005 0 (-29590688) 31935057 31935057 10877039
  | 5 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 6 => v12 105775 27307027 0 0 15263005 0 76006823 0 (-87688475) 117584775 172889205 (-55755715)
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 (-29590688) (-87688475) 0 0 (-29590688) 0 (-87688475) 0 181945241 (-267201900) (-267201900) 56303923
  | 9 => v12 31935057 172889205 0 0 31935057 0 117584775 0 (-267201900) 508589894 359342444 (-163007655)
  | 10 => v12 31935057 117584775 0 0 31935057 0 172889205 0 (-267201900) 359342444 508589894 (-163007655)
  | _ => v12 10877039 (-55755715) 0 0 10877039 0 (-55755715) 0 56303923 (-163007655) (-163007655) 176203208
private def Q2v_eR_lt_22_1000_ab0_ws : List (ℤ × (Nat → ℤ)) := [(45931, (v12 (-11) (-15) 0 0 11 0 15 0 0 0 0 0)), (1417358, (v12 (-2) (-5) 0 0 (-2) 0 (-5) 0 11 (-15) (-15) 1)), (210447, (v12 0 (-3) 0 0 0 0 3 0 0 (-15) 15 0)), (121214, (v12 0 10 0 0 0 0 (-10) 0 0 15 (-15) 0)), (127907, (v12 3 0 0 0 3 0 0 0 (-6) 13 13 (-15))), (648919, (v12 (-2) 5 0 0 (-2) 0 5 0 (-3) 12 12 (-15)))]
private lemma Q2v_eR_lt_22_1000_ab0_pos : ∀ cw ∈ Q2v_eR_lt_22_1000_ab0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_eR_lt_22_1000_ab0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_eR_lt_22_1000_ab0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_eR_lt_22_1000_ab0 i j == psdSum Q2v_eR_lt_22_1000_ab0_ws i j)) = true := by decide +kernel
private def Q2v_eR_lt_22_1000_ab1 : Nat → Nat → ℤ
  | 0 => v12 47120490 41269904 0 0 (-25746974) 0 (-19469358) 0 13104507 11481008 (-86980672) 0
  | 1 => v12 41269904 87835892 0 0 (-19469358) 0 (-35544518) 0 (-47900177) 144698800 (-96861950) 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-25746974) (-19469358) 0 0 47120490 0 41269904 0 13104507 (-86980672) 11481008 0
  | 5 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 6 => v12 (-19469358) (-35544518) 0 0 41269904 0 87835892 0 (-47900177) (-96861950) 144698800 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 13104507 (-47900177) 0 0 13104507 0 (-47900177) 0 265848067 (-300781905) (-300781905) 0
  | 9 => v12 11481008 144698800 0 0 (-86980672) 0 (-96861950) 0 (-300781905) 638924714 146356514 0
  | 10 => v12 (-86980672) (-96861950) 0 0 11481008 0 144698800 0 (-300781905) 146356514 638924714 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_eR_lt_22_1000_ab1_ws : List (ℤ × (Nat → ℤ)) := [(130536, (v12 15 7 0 0 (-15) 0 (-7) 0 0 10 (-10) 0)), (1090603, (v12 3 2 0 0 3 0 2 0 8 (-15) (-15) 0)), (283261, (v12 1 (-5) 0 0 (-1) 0 5 0 0 (-15) 15 0)), (871331, (v12 (-1) (-5) 0 0 (-1) 0 (-5) 0 15 (-13) (-13) 0)), (753319, (v12 3 8 0 0 (-3) 0 (-8) 0 0 15 (-15) 0))]
private lemma Q2v_eR_lt_22_1000_ab1_pos : ∀ cw ∈ Q2v_eR_lt_22_1000_ab1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_eR_lt_22_1000_ab1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_eR_lt_22_1000_ab1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_eR_lt_22_1000_ab1 i j == psdSum Q2v_eR_lt_22_1000_ab1_ws i j)) = true := by decide +kernel
private def Q2v_eR_lt_22_1000_ar0 : Nat → Nat → ℤ
  | 0 => v12 43245458 24073052 0 0 (-7387909) (-21973866) (-60619014) (-55541571) 59386340 (-21777913) (-222302463) 100144325
  | 1 => v12 24073052 50570578 0 0 669361 (-31625518) (-80054384) 41075189 29492558 40224087 (-169543725) 91545767
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-7387909) 669361 0 0 28907305 (-45728965) 26390794 5566148 (-6579373) (-23086197) 10022163 27959738
  | 5 => v12 (-21973866) (-31625518) 0 0 (-45728965) 119178982 7926972 27777991 (-49151404) 54654197 199194571 (-143953419)
  | 6 => v12 (-60619014) (-80054384) 0 0 26390794 7926972 166461388 (-29260278) (-68537350) (-70278102) 338846032 (-147204942)
  | 7 => v12 (-55541571) 41075189 0 0 5566148 27777991 (-29260278) 232102849 (-97124101) 153650048 227494108 (-76843179)
  | 8 => v12 59386340 29492558 0 0 (-6579373) (-49151404) (-68537350) (-97124101) 94808455 (-50701698) (-326065262) 143655224
  | 9 => v12 (-21777913) 40224087 0 0 (-23086197) 54654197 (-70278102) 153650048 (-50701698) 140034162 94436366 (-60642547)
  | 10 => v12 (-222302463) (-169543725) 0 0 10022163 199194571 338846032 227494108 (-326065262) 94436366 1256897468 (-599794875)
  | _ => v12 100144325 91545767 0 0 27959738 (-143953419) (-147204942) (-76843179) 143655224 (-60642547) (-599794875) 341379662
private def Q2v_eR_lt_22_1000_ar0_ws : List (ℤ × (Nat → ℤ)) := [(36043, (v12 (-3) (-1) 0 0 (-1) 4 (-3) 4 (-1) 8 7 (-15))), (1557866, (v12 (-2) (-2) 0 0 1 3 3 3 (-5) 1 15 (-5))), (2908299, (v12 (-3) (-3) 0 0 1 0 7 0 (-3) (-2) 15 (-7))), (411355, (v12 (-3) 5 0 0 2 (-3) (-4) 15 (-5) 12 8 (-3))), (442971, (v12 0 (-4) 0 0 (-6) 12 0 (-6) (-1) 3 11 (-15))), (756969, (v12 3 (-1) 0 0 3 (-7) 2 (-12) 5 (-9) (-15) 8))]
private lemma Q2v_eR_lt_22_1000_ar0_pos : ∀ cw ∈ Q2v_eR_lt_22_1000_ar0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_eR_lt_22_1000_ar0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_eR_lt_22_1000_ar0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_eR_lt_22_1000_ar0 i j == psdSum Q2v_eR_lt_22_1000_ar0_ws i j)) = true := by decide +kernel
private def Q2v_eR_lt_22_1000_ar1 : Nat → Nat → ℤ
  | 0 => v12 215247881 (-255764010) 0 0 (-63541809) (-28679263) 40404271 0 (-101406130) (-371905517) 358594146 0
  | 1 => v12 (-255764010) 349790496 0 0 76011318 5810442 (-80227158) 0 139314216 471107970 (-491607084) 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-63541809) 76011318 0 0 48744021 (-18422493) (-38277039) 0 33720414 66872349 (-90594210) 0
  | 5 => v12 (-28679263) 5810442 0 0 (-18422493) 47186479 35336577 0 (-1920684) 70114985 (-20490772) 0
  | 6 => v12 40404271 (-80227158) 0 0 (-38277039) 35336577 54702163 0 (-34746148) (-53027757) 98453168 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 (-101406130) 139314216 0 0 33720414 (-1920684) (-34746148) 0 56106010 181966104 (-194210330) 0
  | 9 => v12 (-371905517) 471107970 0 0 66872349 70114985 (-53027757) 0 181966104 723541483 (-684229748) 0
  | 10 => v12 358594146 (-491607084) 0 0 (-90594210) (-20490772) 98453168 0 (-194210330) (-684229748) 699982526 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_eR_lt_22_1000_ar1_ws : List (ℤ × (Nat → ℤ)) := [(1168778, (v12 10 (-12) 0 0 (-6) 1 5 0 (-5) (-13) 15 0)), (1262688, (v12 (-4) 10 0 0 0 (-2) (-3) 0 4 12 (-15) 0)), (1528113, (v12 7 (-6) 0 0 1 (-5) (-3) 0 (-2) (-15) 10 0)), (22844, (v12 12 (-3) 0 0 (-15) 11 (-4) 0 (-5) 4 2 0))]
private lemma Q2v_eR_lt_22_1000_ar1_pos : ∀ cw ∈ Q2v_eR_lt_22_1000_ar1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_eR_lt_22_1000_ar1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_eR_lt_22_1000_ar1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_eR_lt_22_1000_ar1 i j == psdSum Q2v_eR_lt_22_1000_ar1_ws i j)) = true := by decide +kernel
private def Q2v_eR_lt_22_1000_rr0 : Nat → Nat → ℤ
  | 0 => v12 490069100 (-302046225) (-302046225) 35407435 (-430859500) 213231825 213231825 (-183431435) 44407200 (-96215600) (-96215600) (-111018000)
  | 1 => v12 (-302046225) 212860861 212860861 47837742 213231825 (-79639261) (-79639261) 174198258 (-66610800) 144323400 144323400 166527000
  | 2 => v12 (-302046225) 212860861 212860861 47837742 213231825 (-79639261) (-79639261) 174198258 (-66610800) 144323400 144323400 166527000
  | 3 => v12 35407435 47837742 47837742 213844517 (-183431435) 174198258 174198258 156215483 (-111018000) 240539000 240539000 277545000
  | 4 => v12 (-430859500) 213231825 213231825 (-183431435) 490069100 (-302046225) (-302046225) 35407435 44407200 (-96215600) (-96215600) (-111018000)
  | 5 => v12 213231825 (-79639261) (-79639261) 174198258 (-302046225) 212860861 212860861 47837742 (-66610800) 144323400 144323400 166527000
  | 6 => v12 213231825 (-79639261) (-79639261) 174198258 (-302046225) 212860861 212860861 47837742 (-66610800) 144323400 144323400 166527000
  | 7 => v12 (-183431435) 174198258 174198258 156215483 35407435 47837742 47837742 213844517 (-111018000) 240539000 240539000 277545000
  | 8 => v12 44407200 (-66610800) (-66610800) (-111018000) 44407200 (-66610800) (-66610800) (-111018000) 66610800 (-144323400) (-144323400) (-166527000)
  | 9 => v12 (-96215600) 144323400 144323400 240539000 (-96215600) 144323400 144323400 240539000 (-144323400) 312700700 312700700 360808500
  | 10 => v12 (-96215600) 144323400 144323400 240539000 (-96215600) 144323400 144323400 240539000 (-144323400) 312700700 312700700 360808500
  | _ => v12 (-111018000) 166527000 166527000 277545000 (-111018000) 166527000 166527000 277545000 (-166527000) 360808500 360808500 416317500
private def Q2v_eR_lt_22_1000_rr0_ws : List (ℤ × (Nat → ℤ)) := [(267957, (v12 15 (-11) (-11) 6 (-15) 11 11 (-6) 0 0 0 0)), (1850300, (v12 4 (-6) (-6) (-10) 4 (-6) (-6) (-10) 6 (-13) (-13) (-15))), (1661473, (v12 15 (-8) (-8) 3 (-15) 8 8 (-3) 0 0 0 0)), (117078, (v12 15 (-8) (-8) 6 (-15) 8 8 (-6) 0 0 0 0))]
private lemma Q2v_eR_lt_22_1000_rr0_pos : ∀ cw ∈ Q2v_eR_lt_22_1000_rr0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_eR_lt_22_1000_rr0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_eR_lt_22_1000_rr0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_eR_lt_22_1000_rr0 i j == psdSum Q2v_eR_lt_22_1000_rr0_ws i j)) = true := by decide +kernel
private def Q2v_eR_lt_22_1000_rr1 : Nat → Nat → ℤ
  | 0 => v12 72111150 (-33651870) (-33651870) 0 (-72111150) 33651870 33651870 0 0 0 0 0
  | 1 => v12 (-33651870) 78244008 (-46835596) 0 33651870 46835596 (-78244008) 0 0 110807490 (-110807490) 0
  | 2 => v12 (-33651870) (-46835596) 78244008 0 33651870 (-78244008) 46835596 0 0 (-110807490) 110807490 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-72111150) 33651870 33651870 0 72111150 (-33651870) (-33651870) 0 0 0 0 0
  | 5 => v12 33651870 46835596 (-78244008) 0 (-33651870) 78244008 (-46835596) 0 0 110807490 (-110807490) 0
  | 6 => v12 33651870 (-78244008) 46835596 0 (-33651870) (-46835596) 78244008 0 0 (-110807490) 110807490 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 9 => v12 0 110807490 (-110807490) 0 0 110807490 (-110807490) 0 0 214238250 (-214238250) 0
  | 10 => v12 0 (-110807490) 110807490 0 0 (-110807490) 110807490 0 0 (-214238250) 214238250 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_eR_lt_22_1000_rr1_ws : List (ℤ × (Nat → ℤ)) := [(90247, (v12 0 15 (-15) 0 0 15 (-15) 0 0 15 (-15) 0)), (861923, (v12 0 (-7) 7 0 0 (-7) 7 0 0 (-15) 15 0)), (320494, (v12 15 (-7) (-7) 0 (-15) 7 7 0 0 0 0 0))]
private lemma Q2v_eR_lt_22_1000_rr1_pos : ∀ cw ∈ Q2v_eR_lt_22_1000_rr1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_eR_lt_22_1000_rr1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q2v_eR_lt_22_1000_rr1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_eR_lt_22_1000_rr1 i j == psdSum Q2v_eR_lt_22_1000_rr1_ws i j)) = true := by decide +kernel
private def Q1w_eR_lt_22_1000_cbv0_a : Nat → Nat → ℤ
  | 0 => v6 6342534 0 (-8456712) (-16913424) 12685068 (-31712670)
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 (-8456712) 0 11275616 22551232 (-16913424) 42283560
  | 3 => v6 (-16913424) 0 22551232 45102464 (-33826848) 84567120
  | 4 => v6 12685068 0 (-16913424) (-33826848) 25370136 (-63425340)
  | _ => v6 (-31712670) 0 42283560 84567120 (-63425340) 158563350
private def Q1w_eR_lt_22_1000_cbv0_a_ws : List (ℤ × (Nat → ℤ)) := [(704726, (v6 (-3) 0 4 8 (-6) 15))]
private lemma Q1w_eR_lt_22_1000_cbv0_a_pos : ∀ cw ∈ Q1w_eR_lt_22_1000_cbv0_a_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_eR_lt_22_1000_cbv0_a_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl <;> norm_num
private theorem Q1w_eR_lt_22_1000_cbv0_a_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_eR_lt_22_1000_cbv0_a i j == psdSum Q1w_eR_lt_22_1000_cbv0_a_ws i j)) = true := by decide +kernel
private def Q1w_eR_lt_22_1000_cbv0_r : Nat → Nat → ℤ
  | 0 => v6 78157230 (-132392112) (-31666230) (-97114245) 44581932 (-161871570)
  | 1 => v6 (-132392112) 266344608 29526984 159291861 (-77355006) 312172920
  | 2 => v6 (-31666230) 29526984 27278766 40000320 (-16597350) 42294690
  | 3 => v6 (-97114245) 159291861 40000320 129922125 (-56691711) 202074435
  | 4 => v6 44581932 (-77355006) (-16597350) (-56691711) 25780110 (-94990500)
  | _ => v6 (-161871570) 312172920 42294690 202074435 (-94990500) 373222350
private def Q1w_eR_lt_22_1000_cbv0_r_ws : List (ℤ × (Nat → ℤ)) := [(678201, (v6 9 (-11) (-6) (-12) 5 (-15))), (53799, (v6 (-1) 7 (-6) 13 (-3) 15)), (926766, (v6 (-5) 14 (-1) 5 (-3) 15))]
private lemma Q1w_eR_lt_22_1000_cbv0_r_pos : ∀ cw ∈ Q1w_eR_lt_22_1000_cbv0_r_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_eR_lt_22_1000_cbv0_r_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q1w_eR_lt_22_1000_cbv0_r_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_eR_lt_22_1000_cbv0_r i j == psdSum Q1w_eR_lt_22_1000_cbv0_r_ws i j)) = true := by decide +kernel
private def Q1w_eR_lt_22_1000_d0_a : Nat → Nat → ℤ
  | 0 => v6 1724652 0 3449304 4311630 (-3736746) 574884
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 3449304 0 6898608 8623260 (-7473492) 1149768
  | 3 => v6 4311630 0 8623260 10779075 (-9341865) 1437210
  | 4 => v6 (-3736746) 0 (-7473492) (-9341865) 8096283 (-1245582)
  | _ => v6 574884 0 1149768 1437210 (-1245582) 191628
private def Q1w_eR_lt_22_1000_d0_a_ws : List (ℤ × (Nat → ℤ)) := [(47907, (v6 6 0 12 15 (-13) 2))]
private lemma Q1w_eR_lt_22_1000_d0_a_pos : ∀ cw ∈ Q1w_eR_lt_22_1000_d0_a_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_eR_lt_22_1000_d0_a_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl <;> norm_num
private theorem Q1w_eR_lt_22_1000_d0_a_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_eR_lt_22_1000_d0_a i j == psdSum Q1w_eR_lt_22_1000_d0_a_ws i j)) = true := by decide +kernel
private def Q1w_eR_lt_22_1000_d0_r : Nat → Nat → ℤ
  | 0 => v6 387668 (-2907510) (-387668) 2907510 0 0
  | 1 => v6 (-2907510) 21806325 2907510 (-21806325) 0 0
  | 2 => v6 (-387668) 2907510 387668 (-2907510) 0 0
  | 3 => v6 2907510 (-21806325) (-2907510) 21806325 0 0
  | 4 => v6 0 0 0 0 0 0
  | _ => v6 0 0 0 0 0 0
private def Q1w_eR_lt_22_1000_d0_r_ws : List (ℤ × (Nat → ℤ)) := [(96917, (v6 2 (-15) (-2) 15 0 0))]
private lemma Q1w_eR_lt_22_1000_d0_r_pos : ∀ cw ∈ Q1w_eR_lt_22_1000_d0_r_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_eR_lt_22_1000_d0_r_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl <;> norm_num
private theorem Q1w_eR_lt_22_1000_d0_r_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_eR_lt_22_1000_d0_r i j == psdSum Q1w_eR_lt_22_1000_d0_r_ws i j)) = true := by decide +kernel
private def Q1w_eR_lt_22_1000_du_a : Nat → Nat → ℤ
  | 0 => v6 4124857 0 (-4020434) (-4456930) 1613977 (-4969295)
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 (-4020434) 0 14033093 17100880 (-11272149) 12813345
  | 3 => v6 (-4456930) 0 17100880 20921210 (-14018670) 15545880
  | 4 => v6 1613977 0 (-11272149) (-14018670) 10041602 (-9912160)
  | _ => v6 (-4969295) 0 12813345 15545880 (-9912160) 13233560
private def Q1w_eR_lt_22_1000_du_a_ws : List (ℤ × (Nat → ℤ)) := [(19205, (v6 (-10) 0 7 8 (-3) 15)), (9435, (v6 (-15) 0 12 12 (-1) 9)), (81482, (v6 (-1) 0 12 15 (-11) 10))]
private lemma Q1w_eR_lt_22_1000_du_a_pos : ∀ cw ∈ Q1w_eR_lt_22_1000_du_a_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_eR_lt_22_1000_du_a_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q1w_eR_lt_22_1000_du_a_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_eR_lt_22_1000_du_a i j == psdSum Q1w_eR_lt_22_1000_du_a_ws i j)) = true := by decide +kernel
private def Q1w_eR_lt_22_1000_he_a : Nat → Nat → ℤ
  | 0 => v6 7318575 0 0 (-6342765) 487905 (-487905)
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 0 0 0 0 0 0
  | 3 => v6 (-6342765) 0 0 5497063 (-422851) 422851
  | 4 => v6 487905 0 0 (-422851) 32527 (-32527)
  | _ => v6 (-487905) 0 0 422851 (-32527) 32527
private def Q1w_eR_lt_22_1000_he_a_ws : List (ℤ × (Nat → ℤ)) := [(32527, (v6 (-15) 0 0 13 (-1) 1))]
private lemma Q1w_eR_lt_22_1000_he_a_pos : ∀ cw ∈ Q1w_eR_lt_22_1000_he_a_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_eR_lt_22_1000_he_a_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl <;> norm_num
private theorem Q1w_eR_lt_22_1000_he_a_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_eR_lt_22_1000_he_a i j == psdSum Q1w_eR_lt_22_1000_he_a_ws i j)) = true := by decide +kernel
private def Q1w_eR_lt_22_1000_he_r : Nat → Nat → ℤ
  | 0 => v6 169189346 (-127928175) (-23666254) (-69182745) 33054374 (-34414786)
  | 1 => v6 (-127928175) 164935086 (-69182745) 130426464 (-53684700) 60275355
  | 2 => v6 (-23666254) (-69182745) 169189346 (-127928175) 33054374 (-34414786)
  | 3 => v6 (-69182745) 130426464 (-127928175) 164935086 (-53684700) 60275355
  | 4 => v6 33054374 (-53684700) 33054374 (-53684700) 26830250 (-30216622)
  | _ => v6 (-34414786) 60275355 (-34414786) 60275355 (-30216622) 35224777
private def Q1w_eR_lt_22_1000_he_r_ws : List (ℤ × (Nat → ℤ)) := [(258611, (v6 15 (-1) (-15) 1 0 0)), (306512, (v6 (-9) 15 (-9) 15 (-9) 10)), (229169, (v6 14 (-15) 14 (-15) 2 (-1))), (169957, (v6 (-15) 10 15 (-10) 0 0)), (120678, (v6 5 (-15) 5 (-15) 3 (-6)))]
private lemma Q1w_eR_lt_22_1000_he_r_pos : ∀ cw ∈ Q1w_eR_lt_22_1000_he_r_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_eR_lt_22_1000_he_r_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q1w_eR_lt_22_1000_he_r_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_eR_lt_22_1000_he_r i j == psdSum Q1w_eR_lt_22_1000_he_r_ws i j)) = true := by decide +kernel
private def cert_eR_lt_22_1000 (g : R4) : ℤ :=
  term_target_eR_ge_22_1000 256933 g +
  term_he_c 17260463 .a .a .b false false true g +
  term_he_c 508383118 .a .a .r false false true g +
  term_he_c 126589571 .a .b .r false false false g +
  term_he_c 410285846 .a .r .r false false false g +
  term_he_c 93325877 .a .r .r false false true g +
  term_he_c 79046427 .a .r .r false true false g +
  term_he_c 391335405 .a .r .r false true true g +
  term_he_c 279989900 .r .r .r false false true g +
  term_he_c 280482557 .r .r .r false true true g +
  term_hcut_c 3266222 .a g +
  term_cb3_v01_c 368442198 .a .r .b false true g +
  term_cb3_v01_c 316004007 .a .r .r false true g +
  term_cb3_v01_c 1088587952 .a .r .r true true g +
  term_cb3_v01_c 830041288 .r .r .b false false g +
  term_cb3_v01_c 284493140 .r .r .b false true g +
  term_cb3_v01_c 413225426 .r .r .r false true g +
  term_cb3_v01_c 731922830 .r .r .r true true g +
  term_Rv01_c 365653 .a .a g +
  term_R01_c 1997548 .a .b g +
  term_Rv01_c 112370928 .a .r g +
  term_Rv01_c 21706137 .r .r g +
  term_Q0v Q0v_eR_lt_22_1000 g +
  term_Q2v_all Q2v_eR_lt_22_1000_aa0 Q2v_eR_lt_22_1000_ab0 Q2v_eR_lt_22_1000_ab1 Q2v_eR_lt_22_1000_ar0 Q2v_eR_lt_22_1000_ar1 Q2v_eR_lt_22_1000_rr0 Q2v_eR_lt_22_1000_rr1 g +
  term_Q1w_cbv0 .a Q1w_eR_lt_22_1000_cbv0_a g +
  term_Q1w_cbv0 .r Q1w_eR_lt_22_1000_cbv0_r g +
  term_Q1w_d0 .a Q1w_eR_lt_22_1000_d0_a g +
  term_Q1w_d0 .r Q1w_eR_lt_22_1000_d0_r g +
  term_Q1w_du .a Q1w_eR_lt_22_1000_du_a g +
  term_Q1w_he .a Q1w_eR_lt_22_1000_he_a g +
  term_Q1w_he .r Q1w_eR_lt_22_1000_he_r g

set_option maxHeartbeats 4000000 in
private theorem cert_eR_lt_22_1000_neg : allCanons.all (fun g => isNegInt (symEval cert_eR_lt_22_1000 g)) = true := by decide +kernel

private lemma sum_cert_eR_lt_22_1000_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hB : ∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (hcomp_lb : ∀ U : Set V, 2 * U.ncard ≤ Fintype.card V → 2 * (Fintype.card V - U.ncard) ^ 2 < 25 * (G.induce (Set.univ \ U)).edgeSet.ncard)
    (hcut_all : ∀ u v : V, G.Adj u v → Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) → Fintype.card V ^ 2 * (G.neighborSet v).ncard < 25 * (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard * (Fintype.card V - 2 * (G.neighborSet u).ncard))
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (hmax : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (hneg : 22 * Fintype.card V ^ 2 ≤ 1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard) :
    0 ≤ ∑ f : Fin 4 → V, cert_eR_lt_22_1000 (ofVerts G u v f) := by
  have _ := hH; have _ := hα; have _ := hB; have _ := hB3; have _ := hcomp_lb; have _ := hcut_all; have _ := hmax
  dsimp only [cert_eR_lt_22_1000]
  exact (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum_target_eR_ge_22_1000_nonneg G u v 256933 (by norm_num) hneg) (sum_term_he_c_nonneg G hTF u v huv hcov 17260463 (by norm_num) .a .a .b false false true)) (sum_term_he_c_nonneg G hTF u v huv hcov 508383118 (by norm_num) .a .a .r false false true)) (sum_term_he_c_nonneg G hTF u v huv hcov 126589571 (by norm_num) .a .b .r false false false)) (sum_term_he_c_nonneg G hTF u v huv hcov 410285846 (by norm_num) .a .r .r false false false)) (sum_term_he_c_nonneg G hTF u v huv hcov 93325877 (by norm_num) .a .r .r false false true)) (sum_term_he_c_nonneg G hTF u v huv hcov 79046427 (by norm_num) .a .r .r false true false)) (sum_term_he_c_nonneg G hTF u v huv hcov 391335405 (by norm_num) .a .r .r false true true)) (sum_term_he_c_nonneg G hTF u v huv hcov 279989900 (by norm_num) .r .r .r false false true)) (sum_term_he_c_nonneg G hTF u v huv hcov 280482557 (by norm_num) .r .r .r false true true)) (sum_term_hcut_c_nonneg G hTF u v huv (hcut_all u v huv hcov) (by have := deg_lt_two_fifths_of_alpha G hTF hα u; omega) 3266222 (by norm_num) .a)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 368442198 (by norm_num) .a .r .b (by intro h; cases h) (by intro h; cases h) false true)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 316004007 (by norm_num) .a .r .r (by intro h; cases h) (by intro h; cases h) false true)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 1088587952 (by norm_num) .a .r .r (by intro h; cases h) (by intro h; cases h) true true)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 830041288 (by norm_num) .r .r .b (by intro h; cases h) (by intro h; cases h) false false)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 284493140 (by norm_num) .r .r .b (by intro h; cases h) (by intro h; cases h) false true)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 413225426 (by norm_num) .r .r .r (by intro h; cases h) (by intro h; cases h) false true)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 731922830 (by norm_num) .r .r .r (by intro h; cases h) (by intro h; cases h) true true)) (sum_term_Rv01_c_nonneg G hTF hB3 hcomp_lb u v huv 365653 (by norm_num) .a .a (by intro h; cases h) (by intro h; cases h))) (sum_term_R01_c_nonneg G hB hcomp_lb u v 1997548 (by norm_num) .a .b)) (sum_term_Rv01_c_nonneg G hTF hB3 hcomp_lb u v huv 112370928 (by norm_num) .a .r (by intro h; cases h) (by intro h; cases h))) (sum_term_Rv01_c_nonneg G hTF hB3 hcomp_lb u v huv 21706137 (by norm_num) .r .r (by intro h; cases h) (by intro h; cases h))) (sum_term_Q0v_nonneg G u v Q0v_eR_lt_22_1000 Q0v_eR_lt_22_1000_ws Q0v_eR_lt_22_1000_pos Q0v_eR_lt_22_1000_eq)) (sum_term_Q2v_all_nonneg G u v Q2v_eR_lt_22_1000_aa0 Q2v_eR_lt_22_1000_ab0 Q2v_eR_lt_22_1000_ab1 Q2v_eR_lt_22_1000_ar0 Q2v_eR_lt_22_1000_ar1 Q2v_eR_lt_22_1000_rr0 Q2v_eR_lt_22_1000_rr1 (Q2v_psd_nonneg G u v Q2v_eR_lt_22_1000_aa0 Q2v_eR_lt_22_1000_aa0_ws Q2v_eR_lt_22_1000_aa0_pos Q2v_eR_lt_22_1000_aa0_eq) (Q2v_psd_nonneg G u v Q2v_eR_lt_22_1000_ab0 Q2v_eR_lt_22_1000_ab0_ws Q2v_eR_lt_22_1000_ab0_pos Q2v_eR_lt_22_1000_ab0_eq) (Q2v_psd_nonneg G u v Q2v_eR_lt_22_1000_ab1 Q2v_eR_lt_22_1000_ab1_ws Q2v_eR_lt_22_1000_ab1_pos Q2v_eR_lt_22_1000_ab1_eq) (Q2v_psd_nonneg G u v Q2v_eR_lt_22_1000_ar0 Q2v_eR_lt_22_1000_ar0_ws Q2v_eR_lt_22_1000_ar0_pos Q2v_eR_lt_22_1000_ar0_eq) (Q2v_psd_nonneg G u v Q2v_eR_lt_22_1000_ar1 Q2v_eR_lt_22_1000_ar1_ws Q2v_eR_lt_22_1000_ar1_pos Q2v_eR_lt_22_1000_ar1_eq) (Q2v_psd_nonneg G u v Q2v_eR_lt_22_1000_rr0 Q2v_eR_lt_22_1000_rr0_ws Q2v_eR_lt_22_1000_rr0_pos Q2v_eR_lt_22_1000_rr0_eq) (Q2v_psd_nonneg G u v Q2v_eR_lt_22_1000_rr1 Q2v_eR_lt_22_1000_rr1_ws Q2v_eR_lt_22_1000_rr1_pos Q2v_eR_lt_22_1000_rr1_eq))) (sum_term_Q1w_cbv0_nonneg G hTF hB u v huv .a (by intro h; cases h) Q1w_eR_lt_22_1000_cbv0_a Q1w_eR_lt_22_1000_cbv0_a_ws Q1w_eR_lt_22_1000_cbv0_a_pos Q1w_eR_lt_22_1000_cbv0_a_eq)) (sum_term_Q1w_cbv0_nonneg G hTF hB u v huv .r (by intro h; cases h) Q1w_eR_lt_22_1000_cbv0_r Q1w_eR_lt_22_1000_cbv0_r_ws Q1w_eR_lt_22_1000_cbv0_r_pos Q1w_eR_lt_22_1000_cbv0_r_eq)) (sum_term_Q1w_d0_nonneg G hTF hα u v .a Q1w_eR_lt_22_1000_d0_a Q1w_eR_lt_22_1000_d0_a_ws Q1w_eR_lt_22_1000_d0_a_pos Q1w_eR_lt_22_1000_d0_a_eq)) (sum_term_Q1w_d0_nonneg G hTF hα u v .r Q1w_eR_lt_22_1000_d0_r Q1w_eR_lt_22_1000_d0_r_ws Q1w_eR_lt_22_1000_d0_r_pos Q1w_eR_lt_22_1000_d0_r_eq)) (sum_term_Q1w_du_nonneg G hTF hα u v .a Q1w_eR_lt_22_1000_du_a Q1w_eR_lt_22_1000_du_a_ws Q1w_eR_lt_22_1000_du_a_pos Q1w_eR_lt_22_1000_du_a_eq)) (sum_term_Q1w_he_nonneg G hTF u v huv hcov .a Q1w_eR_lt_22_1000_he_a Q1w_eR_lt_22_1000_he_a_ws Q1w_eR_lt_22_1000_he_a_pos Q1w_eR_lt_22_1000_he_a_eq)) (sum_term_Q1w_he_nonneg G hTF u v huv hcov .r Q1w_eR_lt_22_1000_he_r Q1w_eR_lt_22_1000_he_r_ws Q1w_eR_lt_22_1000_he_r_pos Q1w_eR_lt_22_1000_he_r_eq))

private theorem bound_eR_lt_22_1000 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hB : ∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (hcomp_lb : ∀ U : Set V, 2 * U.ncard ≤ Fintype.card V → 2 * (Fintype.card V - U.ncard) ^ 2 < 25 * (G.induce (Set.univ \ U)).edgeSet.ncard)
    (hcut_all : ∀ u v : V, G.Adj u v → Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) → Fintype.card V ^ 2 * (G.neighborSet v).ncard < 25 * (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard * (Fintype.card V - 2 * (G.neighborSet u).ncard))
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (hmax : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard) :
    1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard < 22 * Fintype.card V ^ 2 := by
  by_contra hneg
  push Not at hneg
  have hcov_vu : Fintype.card V < 2 * ((G.neighborSet v).ncard + (G.neighborSet u).ncard) := by omega
  have hmax_vu : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet v).ncard + (G.neighborSet u).ncard := by
    intro x y hxy; have := hmax x y hxy; omega
  have hneg_vu : 22 * Fintype.card V ^ 2 ≤ 1000 * (G.induce (Set.univ \ (G.neighborSet v ∪ G.neighborSet u))).edgeSet.ncard := by
    rw [Set.union_comm]; exact hneg
  exact flagR4_refute G hTF hn u v huv cert_eR_lt_22_1000
    (sum_cert_eR_lt_22_1000_nonneg G hTF hH hα hB hB3 hcomp_lb hcut_all u v huv hcov hmax hneg)
    (sum_cert_eR_lt_22_1000_nonneg G hTF hH hα hB hB3 hcomp_lb hcut_all v u huv.symm hcov_vu hmax_vu hneg_vu)
    cert_eR_lt_22_1000_neg

private def Q0v_Rbip_sep : Nat → Nat → ℤ
  | 0 => v16 304207537 (-71921756) (-131783422) (-67260264) (-145824405) (-71921756) (-131783422) (-53382063) 68763976 73403755 (-67260264) (-145824405) 68763976 73403755 16021383 (-72570767)
  | 1 => v16 (-71921756) 148434173 70676384 (-55686463) 34929741 148434173 70676384 (-71921756) (-55686463) 34929741 (-55686463) 34929741 (-55686463) 34929741 19201402 174698108
  | 2 => v16 (-131783422) 70676384 143804813 (-433191) 33625769 70676384 143804813 (-131783422) (-433191) 33625769 (-433191) 33625769 (-433191) 33625769 (-12491772) 67369378
  | 3 => v16 (-67260264) (-55686463) (-433191) 56217787 34811454 (-55686463) (-433191) 68763976 3560991 (-47971690) 56217787 34811454 3560991 (-47971690) (-16940876) (-70331939)
  | 4 => v16 (-145824405) 34929741 33625769 34811454 83550349 34929741 33625769 73403755 (-47971690) (-51258627) 34811454 83550349 (-47971690) (-51258627) (-5038749) 43596499
  | 5 => v16 (-71921756) 148434173 70676384 (-55686463) 34929741 148434173 70676384 (-71921756) (-55686463) 34929741 (-55686463) 34929741 (-55686463) 34929741 19201402 174698108
  | 6 => v16 (-131783422) 70676384 143804813 (-433191) 33625769 70676384 143804813 (-131783422) (-433191) 33625769 (-433191) 33625769 (-433191) 33625769 (-12491772) 67369378
  | 7 => v16 (-53382063) (-71921756) (-131783422) 68763976 73403755 (-71921756) (-131783422) 304207537 (-67260264) (-145824405) 68763976 73403755 (-67260264) (-145824405) 16021383 (-72570767)
  | 8 => v16 68763976 (-55686463) (-433191) 3560991 (-47971690) (-55686463) (-433191) (-67260264) 56217787 34811454 3560991 (-47971690) 56217787 34811454 (-16940876) (-70331939)
  | 9 => v16 73403755 34929741 33625769 (-47971690) (-51258627) 34929741 33625769 (-145824405) 34811454 83550349 (-47971690) (-51258627) 34811454 83550349 (-5038749) 43596499
  | 10 => v16 (-67260264) (-55686463) (-433191) 56217787 34811454 (-55686463) (-433191) 68763976 3560991 (-47971690) 56217787 34811454 3560991 (-47971690) (-16940876) (-70331939)
  | 11 => v16 (-145824405) 34929741 33625769 34811454 83550349 34929741 33625769 73403755 (-47971690) (-51258627) 34811454 83550349 (-47971690) (-51258627) (-5038749) 43596499
  | 12 => v16 68763976 (-55686463) (-433191) 3560991 (-47971690) (-55686463) (-433191) (-67260264) 56217787 34811454 3560991 (-47971690) 56217787 34811454 (-16940876) (-70331939)
  | 13 => v16 73403755 34929741 33625769 (-47971690) (-51258627) 34929741 33625769 (-145824405) 34811454 83550349 (-47971690) (-51258627) 34811454 83550349 (-5038749) 43596499
  | 14 => v16 16021383 19201402 (-12491772) (-16940876) (-5038749) 19201402 (-12491772) 16021383 (-16940876) (-5038749) (-16940876) (-5038749) (-16940876) (-5038749) 15859347 22621485
  | _ => v16 (-72570767) 174698108 67369378 (-70331939) 43596499 174698108 67369378 (-72570767) (-70331939) 43596499 (-70331939) 43596499 (-70331939) 43596499 22621485 225171098
private def Q0v_Rbip_sep_ws : List (ℤ × (Nat → ℤ)) := [(388557, (v16 20 0 0 (-8) (-12) 0 0 (-20) 8 12 (-8) (-12) 8 12 0 0)), (233501, (v16 (-17) 12 20 (-2) 3 12 20 (-17) (-2) 3 (-2) 3 (-2) 3 1 11)), (229341, (v16 (-2) (-14) 5 7 (-3) (-14) 5 (-2) 7 (-3) 7 (-3) 7 (-3) (-2) (-20))), (58430, (v16 20 0 0 (-5) (-14) 0 0 (-20) 5 14 (-5) (-14) 5 14 0 0)), (37427, (v16 20 3 (-16) (-11) (-7) 3 (-16) 20 (-11) (-7) (-11) (-7) (-11) (-7) 12 16)), (135606, (v16 (-8) 15 9 (-7) 5 15 9 (-8) (-7) 5 (-7) 5 (-7) 5 3 20)), (76675, (v16 0 (-20) 0 9 0 (-20) 0 0 9 0 9 0 9 0 (-6) (-15))), (83410, (v16 (-20) 10 17 2 9 10 17 (-20) 2 9 2 9 2 9 (-8) 17))]
private lemma Q0v_Rbip_sep_pos : ∀ cw ∈ Q0v_Rbip_sep_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q0v_Rbip_sep_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q0v_Rbip_sep_eq : (List.range 16).all (fun i => (List.range 16).all (fun j => Q0v_Rbip_sep i j == psdSum Q0v_Rbip_sep_ws i j)) = true := by decide +kernel
private def Q2v_Rbip_sep_aa0 : Nat → Nat → ℤ
  | 0 => v12 603811 0 0 0 12076220 (-9660976) (-9660976) 1811433 (-7245732) 10868598 10868598 (-6038110)
  | 1 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 12076220 0 0 0 241524400 (-193219520) (-193219520) 36228660 (-144914640) 217371960 217371960 (-120762200)
  | 5 => v12 (-9660976) 0 0 0 (-193219520) 154575616 154575616 (-28982928) 115931712 (-173897568) (-173897568) 96609760
  | 6 => v12 (-9660976) 0 0 0 (-193219520) 154575616 154575616 (-28982928) 115931712 (-173897568) (-173897568) 96609760
  | 7 => v12 1811433 0 0 0 36228660 (-28982928) (-28982928) 5434299 (-21737196) 32605794 32605794 (-18114330)
  | 8 => v12 (-7245732) 0 0 0 (-144914640) 115931712 115931712 (-21737196) 86948784 (-130423176) (-130423176) 72457320
  | 9 => v12 10868598 0 0 0 217371960 (-173897568) (-173897568) 32605794 (-130423176) 195634764 195634764 (-108685980)
  | 10 => v12 10868598 0 0 0 217371960 (-173897568) (-173897568) 32605794 (-130423176) 195634764 195634764 (-108685980)
  | _ => v12 (-6038110) 0 0 0 (-120762200) 96609760 96609760 (-18114330) 72457320 (-108685980) (-108685980) 60381100
private def Q2v_Rbip_sep_aa0_ws : List (ℤ × (Nat → ℤ)) := [(603811, (v12 (-1) 0 0 0 (-20) 16 16 (-3) 12 (-18) (-18) 10))]
private lemma Q2v_Rbip_sep_aa0_pos : ∀ cw ∈ Q2v_Rbip_sep_aa0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_Rbip_sep_aa0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl <;> norm_num
private theorem Q2v_Rbip_sep_aa0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_Rbip_sep_aa0 i j == psdSum Q2v_Rbip_sep_aa0_ws i j)) = true := by decide +kernel
private def Q2v_Rbip_sep_ab0 : Nat → Nat → ℤ
  | 0 => v12 507208492 650351120 0 0 (-281437748) 0 (-457832080) 0 (-230890580) 825256072 (-163100768) (-522298564)
  | 1 => v12 650351120 913532118 0 0 (-457832080) 0 (-727212682) 0 (-208043846) 1017721152 (-423313048) (-468462258)
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-281437748) (-457832080) 0 0 507208492 0 650351120 0 (-230890580) (-163100768) 825256072 (-522298564)
  | 5 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 6 => v12 (-457832080) (-727212682) 0 0 650351120 0 913532118 0 (-208043846) (-423313048) 1017721152 (-468462258)
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 (-230890580) (-208043846) 0 0 (-230890580) 0 (-208043846) 0 492665474 (-710536464) (-710536464) 1090559230
  | 9 => v12 825256072 1017721152 0 0 (-163100768) 0 (-423313048) 0 (-710536464) 1663523583 392243393 (-1561405240)
  | 10 => v12 (-163100768) (-423313048) 0 0 825256072 0 1017721152 0 (-710536464) 392243393 1663523583 (-1561405240)
  | _ => v12 (-522298564) (-468462258) 0 0 (-522298564) 0 (-468462258) 0 1090559230 (-1561405240) (-1561405240) 2468067986
private def Q2v_Rbip_sep_ab0_ws : List (ℤ × (Nat → ℤ)) := [(4021828, (v12 (-4) (-4) 0 0 (-4) 0 (-4) 0 8 (-11) (-11) 20)), (56344, (v12 (-3) (-2) 0 0 (-3) 0 (-2) 0 11 (-20) (-20) 19)), (1664255, (v12 12 20 0 0 (-12) 0 (-20) 0 0 17 (-17) 0)), (1883164, (v12 5 3 0 0 5 0 3 0 (-10) 15 15 (-20))), (237482, (v12 (-2) (-7) 0 0 (-2) 0 (-7) 0 13 (-20) (-20) 19)), (386676, (v12 20 20 0 0 (-20) 0 (-20) 0 0 20 (-20) 0))]
private lemma Q2v_Rbip_sep_ab0_pos : ∀ cw ∈ Q2v_Rbip_sep_ab0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_Rbip_sep_ab0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_Rbip_sep_ab0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_Rbip_sep_ab0 i j == psdSum Q2v_Rbip_sep_ab0_ws i j)) = true := by decide +kernel
private def Q2v_Rbip_sep_ab1 : Nat → Nat → ℤ
  | 0 => v12 169486894 66814740 0 0 147215314 0 (-66814740) 0 39587776 (-123700280) (-272177480) 0
  | 1 => v12 66814740 400888440 0 0 (-66814740) 0 (-400888440) 0 0 445431600 (-445431600) 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 147215314 (-66814740) 0 0 169486894 0 66814740 0 39587776 (-272177480) (-123700280) 0
  | 5 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 6 => v12 (-66814740) (-400888440) 0 0 66814740 0 400888440 0 0 (-445431600) 445431600 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 39587776 0 0 0 39587776 0 0 0 9896944 (-49484720) (-49484720) 0
  | 9 => v12 (-123700280) 445431600 0 0 (-272177480) 0 (-445431600) 0 (-49484720) 742347600 (-247500400) 0
  | 10 => v12 (-272177480) (-445431600) 0 0 (-123700280) 0 445431600 0 (-49484720) (-247500400) 742347600 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_Rbip_sep_ab1_ws : List (ℤ × (Nat → ℤ)) := [(618559, (v12 (-16) 0 0 0 (-16) 0 0 0 (-4) 20 20 0)), (1237310, (v12 3 18 0 0 (-3) 0 (-18) 0 0 20 (-20) 0))]
private lemma Q2v_Rbip_sep_ab1_pos : ∀ cw ∈ Q2v_Rbip_sep_ab1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_Rbip_sep_ab1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl <;> norm_num
private theorem Q2v_Rbip_sep_ab1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_Rbip_sep_ab1 i j == psdSum Q2v_Rbip_sep_ab1_ws i j)) = true := by decide +kernel
private def Q2v_Rbip_sep_ar0 : Nat → Nat → ℤ
  | 0 => v12 911193466 (-578557794) 0 0 208117613 (-661593225) 111355231 (-1053932712) 508296697 (-1589698427) (-1532569440) (-1134179353)
  | 1 => v12 (-578557794) 460252713 0 0 (-36268010) 254691822 (-137325172) 651526430 (-227797839) 859472152 681915728 787309117
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 208117613 (-36268010) 0 0 445694047 (-645397909) 123108353 (-401814934) 339354790 (-920121204) (-1120109638) (-307631922)
  | 5 => v12 (-661593225) 254691822 0 0 (-645397909) 1377977173 66719350 730889301 (-788761634) 2020203752 2317561252 620024339
  | 6 => v12 111355231 (-137325172) 0 0 123108353 66719350 388603566 (-446289037) (-45352536) (-171698758) (-57519326) (-500366055)
  | 7 => v12 (-1053932712) 651526430 0 0 (-401814934) 730889301 (-446289037) 1715331636 (-599112789) 1992435354 1894547220 1695382346
  | 8 => v12 508296697 (-227797839) 0 0 339354790 (-788761634) (-45352536) (-599112789) 504699167 (-1309173593) (-1452160362) (-523115863)
  | 9 => v12 (-1589698427) 859472152 0 0 (-920121204) 2020203752 (-171698758) 1992435354 (-1309173593) 3707458226 3912317718 1920532998
  | 10 => v12 (-1532569440) 681915728 0 0 (-1120109638) 2317561252 (-57519326) 1894547220 (-1452160362) 3912317718 4393628312 1711639878
  | _ => v12 (-1134179353) 787309117 0 0 (-307631922) 620024339 (-500366055) 1695382346 (-523115863) 1920532998 1711639878 1821084809
private def Q2v_Rbip_sep_ar0_ws : List (ℤ × (Nat → ℤ)) := [(234389, (v12 (-6) 13 0 0 10 (-14) (-2) 15 2 1 (-20) 15)), (791981, (v12 (-11) 13 0 0 6 (-14) (-9) 12 5 (-1) (-8) 20)), (955225, (v12 15 (-8) 0 0 (-6) (-10) (-13) (-6) 10 (-20) (-20) (-6))), (2232889, (v12 5 1 0 0 6 (-6) 1 (-13) 6 (-14) (-20) (-8))), (147527, (v12 (-6) 2 0 0 13 (-20) 2 (-1) 9 (-15) (-20) (-2))), (1560391, (v12 5 (-2) 0 0 7 (-13) (-2) 1 6 (-16) (-20) 1)), (286566, (v12 (-6) 3 0 0 10 (-15) (-5) 6 9 (-16) (-20) 14)), (5944948, (v12 9 (-6) 0 0 5 (-10) 4 (-13) 6 (-20) (-19) (-14))), (300205, (v12 0 0 0 0 1 (-8) (-13) 20 3 (-3) (-10) 13))]
private lemma Q2v_Rbip_sep_ar0_pos : ∀ cw ∈ Q2v_Rbip_sep_ar0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_Rbip_sep_ar0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_Rbip_sep_ar0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_Rbip_sep_ar0 i j == psdSum Q2v_Rbip_sep_ar0_ws i j)) = true := by decide +kernel
private def Q2v_Rbip_sep_ar1 : Nat → Nat → ℤ
  | 0 => v12 1147519296 1937937302 0 0 (-596480230) 1208607988 (-1346969594) 0 (-51445744) 1187119840 (-2243792480) 0
  | 1 => v12 1937937302 4304670633 0 0 (-963716531) 2889696115 (-2579474484) 0 (-127363209) 2958864475 (-4942022540) 0
  | 2 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-596480230) (-963716531) 0 0 474473263 (-553813023) 755014874 0 (-15374095) (-535365553) 1045380700 0
  | 5 => v12 1208607988 2889696115 0 0 (-553813023) 1982807144 (-1656677883) 0 (-96081966) 2047637194 (-3327998360) 0
  | 6 => v12 (-1346969594) (-2579474484) 0 0 755014874 (-1656677883) 1703534095 0 54318935 (-1661502805) 2943691940 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 (-51445744) (-127363209) 0 0 (-15374095) (-96081966) 54318935 0 14267880 (-99933664) 163869840 0
  | 9 => v12 1187119840 2958864475 0 0 (-535365553) 2047637194 (-1661502805) 0 (-99933664) 2123697930 (-3405032320) 0
  | 10 => v12 (-2243792480) (-4942022540) 0 0 1045380700 (-3327998360) 2943691940 0 163869840 (-3405032320) 5707152000 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_Rbip_sep_ar1_ws : List (ℤ × (Nat → ℤ)) := [(2162273, (v12 10 20 0 0 (-12) 11 (-15) 0 1 11 (-20) 0)), (7541192, (v12 4 17 0 0 0 13 (-7) 0 (-1) 14 (-20) 0)), (874921, (v12 10 19 0 0 (-9) 13 (-16) 0 1 13 (-20) 0)), (3689494, (v12 14 16 0 0 (-5) 9 (-13) 0 (-1) 8 (-20) 0))]
private lemma Q2v_Rbip_sep_ar1_pos : ∀ cw ∈ Q2v_Rbip_sep_ar1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_Rbip_sep_ar1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_Rbip_sep_ar1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_Rbip_sep_ar1 i j == psdSum Q2v_Rbip_sep_ar1_ws i j)) = true := by decide +kernel
private def Q2v_Rbip_sep_rr0 : Nat → Nat → ℤ
  | 0 => v12 404082399 (-453335036) (-453335036) 18397827 (-163951823) 144595724 144595724 (-430050243) 137217472 (-343043680) (-343043680) (-343043680)
  | 1 => v12 (-453335036) 513175672 513175672 28608396 144595724 (-116225128) (-116225128) 500658996 (-176422464) 441056160 441056160 441056160
  | 2 => v12 (-453335036) 513175672 513175672 28608396 144595724 (-116225128) (-116225128) 500658996 (-176422464) 441056160 441056160 441056160
  | 3 => v12 18397827 28608396 28608396 529863903 (-430050243) 500658996 500658996 175825953 (-235229952) 588074880 588074880 588074880
  | 4 => v12 (-163951823) 144595724 144595724 (-430050243) 404082399 (-453335036) (-453335036) 18397827 137217472 (-343043680) (-343043680) (-343043680)
  | 5 => v12 144595724 (-116225128) (-116225128) 500658996 (-453335036) 513175672 513175672 28608396 (-176422464) 441056160 441056160 441056160
  | 6 => v12 144595724 (-116225128) (-116225128) 500658996 (-453335036) 513175672 513175672 28608396 (-176422464) 441056160 441056160 441056160
  | 7 => v12 (-430050243) 500658996 500658996 175825953 18397827 28608396 28608396 529863903 (-235229952) 588074880 588074880 588074880
  | 8 => v12 137217472 (-176422464) (-176422464) (-235229952) 137217472 (-176422464) (-176422464) (-235229952) 156819968 (-392049920) (-392049920) (-392049920)
  | 9 => v12 (-343043680) 441056160 441056160 588074880 (-343043680) 441056160 441056160 588074880 (-392049920) 980124800 980124800 980124800
  | 10 => v12 (-343043680) 441056160 441056160 588074880 (-343043680) 441056160 441056160 588074880 (-392049920) 980124800 980124800 980124800
  | _ => v12 (-343043680) 441056160 441056160 588074880 (-343043680) 441056160 441056160 588074880 (-392049920) 980124800 980124800 980124800
private def Q2v_Rbip_sep_rr0_ws : List (ℤ × (Nat → ℤ)) := [(786751, (v12 (-19) 20 20 (-15) 19 (-20) (-20) 15 0 0 0 0)), (2450312, (v12 (-7) 9 9 12 (-7) 9 9 12 (-8) 20 20 20))]
private lemma Q2v_Rbip_sep_rr0_pos : ∀ cw ∈ Q2v_Rbip_sep_rr0_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_Rbip_sep_rr0_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl <;> norm_num
private theorem Q2v_Rbip_sep_rr0_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_Rbip_sep_rr0 i j == psdSum Q2v_Rbip_sep_rr0_ws i j)) = true := by decide +kernel
private def Q2v_Rbip_sep_rr1 : Nat → Nat → ℤ
  | 0 => v12 2070663600 170150820 170150820 0 (-1499310800) (-185872300) (-185872300) 0 (-96203000) (-214843820) (-214843820) 0
  | 1 => v12 170150820 530203238 (-385691764) 0 (-185872300) (-431385998) 469285400 0 (-24050750) (-11837783) (-8376303) 0
  | 2 => v12 170150820 (-385691764) 530203238 0 (-185872300) 469285400 (-431385998) 0 (-24050750) (-8376303) (-11837783) 0
  | 3 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 4 => v12 (-1499310800) (-185872300) (-185872300) 0 2070663600 170150820 170150820 0 (-96203000) (-214843820) (-214843820) 0
  | 5 => v12 (-185872300) (-431385998) 469285400 0 170150820 530203238 (-385691764) 0 (-24050750) (-11837783) (-8376303) 0
  | 6 => v12 (-185872300) 469285400 (-431385998) 0 170150820 (-385691764) 530203238 0 (-24050750) (-8376303) (-11837783) 0
  | 7 => v12 0 0 0 0 0 0 0 0 0 0 0 0
  | 8 => v12 (-96203000) (-24050750) (-24050750) 0 (-96203000) (-24050750) (-24050750) 0 48101500 81772550 81772550 0
  | 9 => v12 (-214843820) (-11837783) (-8376303) 0 (-214843820) (-11837783) (-8376303) 0 81772550 415185231 (-80729969) 0
  | 10 => v12 (-214843820) (-8376303) (-11837783) 0 (-214843820) (-8376303) (-11837783) 0 81772550 (-80729969) 415185231 0
  | _ => v12 0 0 0 0 0 0 0 0 0 0 0 0
private def Q2v_Rbip_sep_rr1_ws : List (ℤ × (Nat → ℤ)) := [(2983098, (v12 20 1 1 0 (-20) (-1) (-1) 0 0 0 0 0)), (1135354, (v12 0 (-20) 20 0 0 20 (-20) 0 0 0 0 0)), (354629, (v12 0 2 (-2) 0 0 2 (-2) 0 0 20 (-20) 0)), (481015, (v12 (-20) (-5) (-5) 0 (-20) (-5) (-5) 0 10 17 17 0)), (233176, (v12 (-20) 12 12 0 (-20) 12 12 0 0 11 11 0)), (265265, (v12 0 3 (-3) 0 0 3 (-3) 0 0 (-20) 20 0)), (1479370, (v12 20 4 4 0 (-20) (-4) (-4) 0 0 0 0 0))]
private lemma Q2v_Rbip_sep_rr1_pos : ∀ cw ∈ Q2v_Rbip_sep_rr1_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q2v_Rbip_sep_rr1_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem Q2v_Rbip_sep_rr1_eq : (List.range 12).all (fun i => (List.range 12).all (fun j => Q2v_Rbip_sep_rr1 i j == psdSum Q2v_Rbip_sep_rr1_ws i j)) = true := by decide +kernel
private def Q1w_Rbip_sep_cbv0_a : Nat → Nat → ℤ
  | 0 => v6 173209176 0 373684977 303435621 (-411839280) 215008515
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 373684977 0 850983129 710484417 (-932745060) 500910255
  | 3 => v6 303435621 0 710484417 601207641 (-776635380) 422855415
  | 4 => v6 (-411839280) 0 (-932745060) (-776635380) 1022918400 (-547814700)
  | _ => v6 215008515 0 500910255 422855415 (-547814700) 297538425
private def Q1w_Rbip_sep_cbv0_a_ws : List (ℤ × (Nat → ℤ)) := [(605925, (v6 5 0 19 19 (-20) 13)), (1951371, (v6 9 0 18 14 (-20) 10))]
private lemma Q1w_Rbip_sep_cbv0_a_pos : ∀ cw ∈ Q1w_Rbip_sep_cbv0_a_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_Rbip_sep_cbv0_a_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl <;> norm_num
private theorem Q1w_Rbip_sep_cbv0_a_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_Rbip_sep_cbv0_a i j == psdSum Q1w_Rbip_sep_cbv0_a_ws i j)) = true := by decide +kernel
private def Q1w_Rbip_sep_cbv0_r : Nat → Nat → ℤ
  | 0 => v6 564483112 (-521854912) (-27708640) (-89605052) (-32802084) (-587475272)
  | 1 => v6 (-521854912) 1831940542 891913578 1460278962 (-834877112) 950756644
  | 2 => v6 (-27708640) 891913578 689426754 896842572 (-602328650) 246528728
  | 3 => v6 (-89605052) 1460278962 896842572 1422574569 (-881245405) 506170090
  | 4 => v6 (-32802084) (-834877112) (-602328650) (-881245405) 574514147 (-210963090)
  | _ => v6 (-587475272) 950756644 246528728 506170090 (-210963090) 749311652
private def Q1w_Rbip_sep_cbv0_r_ws : List (ℤ × (Nat → ℤ)) := [(2121416, (v6 9 (-20) (-11) (-13) 8 (-12))), (710233, (v6 4 14 20 19 (-15) (-2))), (2090032, (v6 3 (-20) (-6) (-18) 9 (-10))), (906186, (v6 (-20) 3 (-9) (-12) 11 16))]
private lemma Q1w_Rbip_sep_cbv0_r_pos : ∀ cw ∈ Q1w_Rbip_sep_cbv0_r_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_Rbip_sep_cbv0_r_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl | rfl <;> norm_num
private theorem Q1w_Rbip_sep_cbv0_r_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_Rbip_sep_cbv0_r i j == psdSum Q1w_Rbip_sep_cbv0_r_ws i j)) = true := by decide +kernel
private def Q1w_Rbip_sep_d0_r : Nat → Nat → ℤ
  | 0 => v6 81291222 (-87379240) (-37396778) 7571160 0 (-39904040)
  | 1 => v6 (-87379240) 110532960 7571160 34572640 0 72552800
  | 2 => v6 (-37396778) 7571160 81291222 (-87379240) 0 (-39904040)
  | 3 => v6 7571160 34572640 (-87379240) 110532960 0 72552800
  | 4 => v6 0 0 0 0 0 0
  | _ => v6 (-39904040) 72552800 (-39904040) 72552800 0 72552800
private def Q1w_Rbip_sep_d0_r_ws : List (ℤ × (Nat → ℤ)) := [(181382, (v6 (-11) 20 (-11) 20 0 20)), (148360, (v6 (-20) 16 20 (-16) 0 0))]
private lemma Q1w_Rbip_sep_d0_r_pos : ∀ cw ∈ Q1w_Rbip_sep_d0_r_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_Rbip_sep_d0_r_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl <;> norm_num
private theorem Q1w_Rbip_sep_d0_r_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_Rbip_sep_d0_r i j == psdSum Q1w_Rbip_sep_d0_r_ws i j)) = true := by decide +kernel
private def Q1w_Rbip_sep_he_a : Nat → Nat → ℤ
  | 0 => v6 139272990 0 111051238 (-129108838) (-21811188) (-208411480)
  | 1 => v6 0 0 0 0 0 0
  | 2 => v6 111051238 0 93921130 (-115499558) (-2455588) (-168641960)
  | 3 => v6 (-129108838) 0 (-115499558) 149383326 (-15682364) 199156440
  | 4 => v6 (-21811188) 0 (-2455588) (-15682364) 47679576 25242640
  | _ => v6 (-208411480) 0 (-168641960) 199156440 25242640 313111200
private def Q1w_Rbip_sep_he_a_ws : List (ℤ × (Nat → ℤ)) := [(191544, (v6 12 0 13 (-20) 10 (-20))), (436004, (v6 (-14) 0 (-9) 8 8 20)), (155230, (v6 13 0 13 (-17) 2 (-20)))]
private lemma Q1w_Rbip_sep_he_a_pos : ∀ cw ∈ Q1w_Rbip_sep_he_a_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_Rbip_sep_he_a_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q1w_Rbip_sep_he_a_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_Rbip_sep_he_a i j == psdSum Q1w_Rbip_sep_he_a_ws i j)) = true := by decide +kernel
private def Q1w_Rbip_sep_he_r : Nat → Nat → ℤ
  | 0 => v6 763485319 (-189016444) (-753290681) 114338756 30189080 12122597
  | 1 => v6 (-189016444) 322898472 114338756 262227432 (-238184424) (-147951660)
  | 2 => v6 (-753290681) 114338756 763485319 (-189016444) 30189080 12122597
  | 3 => v6 114338756 262227432 (-189016444) 322898472 (-238184424) (-147951660)
  | 4 => v6 30189080 (-238184424) 30189080 (-238184424) 194045592 124721424
  | _ => v6 12122597 (-147951660) 12122597 (-147951660) 124721424 212510679
private def Q1w_Rbip_sep_he_r_ws : List (ℤ × (Nat → ℤ)) := [(1895970, (v6 (-20) 4 20 (-4) 0 0)), (507479, (v6 (-3) 20 (-3) 20 (-16) (-1))), (530008, (v6 1 (-13) 1 (-13) 11 20))]
private lemma Q1w_Rbip_sep_he_r_pos : ∀ cw ∈ Q1w_Rbip_sep_he_r_ws, (0 : ℤ) ≤ cw.1 := by
  intro cw hcw; simp only [Q1w_Rbip_sep_he_r_ws, List.mem_cons, List.not_mem_nil, or_false] at hcw
  rcases hcw with rfl | rfl | rfl <;> norm_num
private theorem Q1w_Rbip_sep_he_r_eq : (List.range 6).all (fun i => (List.range 6).all (fun j => Q1w_Rbip_sep_he_r i j == psdSum Q1w_Rbip_sep_he_r_ws i j)) = true := by decide +kernel
private def cert_Rbip_sep (g : R4) : ℤ :=
  term_target_Rbip_sep 39448 g +
  term_he_c 1405613497 .a .r .r false false true g +
  term_he_c 831429889 .r .r .r false false true g +
  term_maxedge_c 794472926 .a .b .a false true g +
  term_maxedge_c 1230599352 .a .b .r false false g +
  term_maxedge_c 206600696 .a .r .a false true g +
  term_fcut_xR1_A_c 44339128 .b g +
  term_fcut_xR1_A_c 23560367 .r g +
  term_fcut_ARx_c 7161014 .r g +
  term_cb3_012_c 77617053 .a .a .b g +
  term_cb3_012_c 1958967004 .a .a .r g +
  term_cb3_v01_c 1843042475 .a .r .a false true g +
  term_cb3_v01_c 813186660 .a .r .b false false g +
  term_cb3_v01_c 3095468826 .a .r .b false true g +
  term_cb3_v01_c 1300839495 .a .r .b true false g +
  term_cb3_v01_c 467290858 .a .r .b true true g +
  term_cb3_v01_c 7527399707 .a .r .r true true g +
  term_cb3_v01_c 1711771067 .r .r .b false false g +
  term_cb3_v01_c 6909130644 .r .r .b false true g +
  term_cb3_v01_c 2343002191 .r .r .r true true g +
  term_Rv01_c 216272897 .a .a g +
  term_R01_c 39536504 .a .b g +
  term_Rv01_c 280786406 .a .r g +
  term_Rv01_c 122359917 .r .r g +
  term_Q0v Q0v_Rbip_sep g +
  term_Q2v_all Q2v_Rbip_sep_aa0 Q2v_Rbip_sep_ab0 Q2v_Rbip_sep_ab1 Q2v_Rbip_sep_ar0 Q2v_Rbip_sep_ar1 Q2v_Rbip_sep_rr0 Q2v_Rbip_sep_rr1 g +
  term_Q1w_cbv0 .a Q1w_Rbip_sep_cbv0_a g +
  term_Q1w_cbv0 .r Q1w_Rbip_sep_cbv0_r g +
  term_Q1w_d0 .r Q1w_Rbip_sep_d0_r g +
  term_Q1w_he .a Q1w_Rbip_sep_he_a g +
  term_Q1w_he .r Q1w_Rbip_sep_he_r g

set_option maxHeartbeats 4000000 in
private theorem cert_Rbip_sep_neg : allCanons.all (fun g => isNegInt (symEval cert_Rbip_sep g)) = true := by decide +kernel

private lemma sum_cert_Rbip_sep_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hB : ∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (hcomp_lb : ∀ U : Set V, 2 * U.ncard ≤ Fintype.card V → 2 * (Fintype.card V - U.ncard) ^ 2 < 25 * (G.induce (Set.univ \ U)).edgeSet.ncard)
    (hcut_all : ∀ u v : V, G.Adj u v → Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) → Fintype.card V ^ 2 * (G.neighborSet v).ncard < 25 * (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard * (Fintype.card V - 2 * (G.neighborSet u).ncard))
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (hmax : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (hneg : 1615 * Fintype.card V ^ 2 ≤ 10000 * G.edgeSet.ncard + 900 * Fintype.card V * ((G.neighborSet u).ncard + (G.neighborSet v).ncard)) :
    0 ≤ ∑ f : Fin 4 → V, cert_Rbip_sep (ofVerts G u v f) := by
  have _ := hH; have _ := hα; have _ := hB; have _ := hB3; have _ := hcomp_lb; have _ := hcut_all; have _ := hmax
  dsimp only [cert_Rbip_sep]
  exact (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum4_add_nonneg (sum_target_Rbip_sep_nonneg G hTF u v huv 39448 (by norm_num) hneg) (sum_term_he_c_nonneg G hTF u v huv hcov 1405613497 (by norm_num) .a .r .r false false true)) (sum_term_he_c_nonneg G hTF u v huv hcov 831429889 (by norm_num) .r .r .r false false true)) (sum_term_maxedge_c_nonneg G hTF u v huv hmax 794472926 (by norm_num) .a .b .a false true)) (sum_term_maxedge_c_nonneg G hTF u v huv hmax 1230599352 (by norm_num) .a .b .r false false)) (sum_term_maxedge_c_nonneg G hTF u v huv hmax 206600696 (by norm_num) .a .r .a false true)) (sum_term_fcut_xR1_A_c_nonneg G hTF hH hα u v huv hcov 44339128 (by norm_num) .b)) (sum_term_fcut_xR1_A_c_nonneg G hTF hH hα u v huv hcov 23560367 (by norm_num) .r)) (sum_term_fcut_ARx_c_nonneg G hTF hH hB u v huv hcov 7161014 (by norm_num) .r (by intro h; cases h))) (sum_term_cb3_012_c_nonneg G hB3 u v 77617053 (by norm_num) .a .a .b)) (sum_term_cb3_012_c_nonneg G hB3 u v 1958967004 (by norm_num) .a .a .r)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 1843042475 (by norm_num) .a .r .a (by intro h; cases h) (by intro h; cases h) false true)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 813186660 (by norm_num) .a .r .b (by intro h; cases h) (by intro h; cases h) false false)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 3095468826 (by norm_num) .a .r .b (by intro h; cases h) (by intro h; cases h) false true)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 1300839495 (by norm_num) .a .r .b (by intro h; cases h) (by intro h; cases h) true false)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 467290858 (by norm_num) .a .r .b (by intro h; cases h) (by intro h; cases h) true true)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 7527399707 (by norm_num) .a .r .r (by intro h; cases h) (by intro h; cases h) true true)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 1711771067 (by norm_num) .r .r .b (by intro h; cases h) (by intro h; cases h) false false)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 6909130644 (by norm_num) .r .r .b (by intro h; cases h) (by intro h; cases h) false true)) (sum_term_cb3_v01_c_nonneg G hTF hB3 u v huv 2343002191 (by norm_num) .r .r .r (by intro h; cases h) (by intro h; cases h) true true)) (sum_term_Rv01_c_nonneg G hTF hB3 hcomp_lb u v huv 216272897 (by norm_num) .a .a (by intro h; cases h) (by intro h; cases h))) (sum_term_R01_c_nonneg G hB hcomp_lb u v 39536504 (by norm_num) .a .b)) (sum_term_Rv01_c_nonneg G hTF hB3 hcomp_lb u v huv 280786406 (by norm_num) .a .r (by intro h; cases h) (by intro h; cases h))) (sum_term_Rv01_c_nonneg G hTF hB3 hcomp_lb u v huv 122359917 (by norm_num) .r .r (by intro h; cases h) (by intro h; cases h))) (sum_term_Q0v_nonneg G u v Q0v_Rbip_sep Q0v_Rbip_sep_ws Q0v_Rbip_sep_pos Q0v_Rbip_sep_eq)) (sum_term_Q2v_all_nonneg G u v Q2v_Rbip_sep_aa0 Q2v_Rbip_sep_ab0 Q2v_Rbip_sep_ab1 Q2v_Rbip_sep_ar0 Q2v_Rbip_sep_ar1 Q2v_Rbip_sep_rr0 Q2v_Rbip_sep_rr1 (Q2v_psd_nonneg G u v Q2v_Rbip_sep_aa0 Q2v_Rbip_sep_aa0_ws Q2v_Rbip_sep_aa0_pos Q2v_Rbip_sep_aa0_eq) (Q2v_psd_nonneg G u v Q2v_Rbip_sep_ab0 Q2v_Rbip_sep_ab0_ws Q2v_Rbip_sep_ab0_pos Q2v_Rbip_sep_ab0_eq) (Q2v_psd_nonneg G u v Q2v_Rbip_sep_ab1 Q2v_Rbip_sep_ab1_ws Q2v_Rbip_sep_ab1_pos Q2v_Rbip_sep_ab1_eq) (Q2v_psd_nonneg G u v Q2v_Rbip_sep_ar0 Q2v_Rbip_sep_ar0_ws Q2v_Rbip_sep_ar0_pos Q2v_Rbip_sep_ar0_eq) (Q2v_psd_nonneg G u v Q2v_Rbip_sep_ar1 Q2v_Rbip_sep_ar1_ws Q2v_Rbip_sep_ar1_pos Q2v_Rbip_sep_ar1_eq) (Q2v_psd_nonneg G u v Q2v_Rbip_sep_rr0 Q2v_Rbip_sep_rr0_ws Q2v_Rbip_sep_rr0_pos Q2v_Rbip_sep_rr0_eq) (Q2v_psd_nonneg G u v Q2v_Rbip_sep_rr1 Q2v_Rbip_sep_rr1_ws Q2v_Rbip_sep_rr1_pos Q2v_Rbip_sep_rr1_eq))) (sum_term_Q1w_cbv0_nonneg G hTF hB u v huv .a (by intro h; cases h) Q1w_Rbip_sep_cbv0_a Q1w_Rbip_sep_cbv0_a_ws Q1w_Rbip_sep_cbv0_a_pos Q1w_Rbip_sep_cbv0_a_eq)) (sum_term_Q1w_cbv0_nonneg G hTF hB u v huv .r (by intro h; cases h) Q1w_Rbip_sep_cbv0_r Q1w_Rbip_sep_cbv0_r_ws Q1w_Rbip_sep_cbv0_r_pos Q1w_Rbip_sep_cbv0_r_eq)) (sum_term_Q1w_d0_nonneg G hTF hα u v .r Q1w_Rbip_sep_d0_r Q1w_Rbip_sep_d0_r_ws Q1w_Rbip_sep_d0_r_pos Q1w_Rbip_sep_d0_r_eq)) (sum_term_Q1w_he_nonneg G hTF u v huv hcov .a Q1w_Rbip_sep_he_a Q1w_Rbip_sep_he_a_ws Q1w_Rbip_sep_he_a_pos Q1w_Rbip_sep_he_a_eq)) (sum_term_Q1w_he_nonneg G hTF u v huv hcov .r Q1w_Rbip_sep_he_r Q1w_Rbip_sep_he_r_ws Q1w_Rbip_sep_he_r_pos Q1w_Rbip_sep_he_r_eq))

private theorem bound_Rbip_sep {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3) (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V → 50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hB : ∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < Fintype.card V)
    (hB3 : ∀ a b c : V, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (hcomp_lb : ∀ U : Set V, 2 * U.ncard ≤ Fintype.card V → 2 * (Fintype.card V - U.ncard) ^ 2 < 25 * (G.induce (Set.univ \ U)).edgeSet.ncard)
    (hcut_all : ∀ u v : V, G.Adj u v → Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) → Fintype.card V ^ 2 * (G.neighborSet v).ncard < 25 * (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard * (Fintype.card V - 2 * (G.neighborSet u).ncard))
    (u v : V) (huv : G.Adj u v)
    (hcov : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (hmax : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard) :
    10000 * G.edgeSet.ncard + 900 * Fintype.card V * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) < 1615 * Fintype.card V ^ 2 := by
  by_contra hneg
  push Not at hneg
  have hcov_vu : Fintype.card V < 2 * ((G.neighborSet v).ncard + (G.neighborSet u).ncard) := by omega
  have hmax_vu : ∀ x y : V, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤ (G.neighborSet v).ncard + (G.neighborSet u).ncard := by
    intro x y hxy; have := hmax x y hxy; omega
  have hneg_vu : 1615 * Fintype.card V ^ 2 ≤ 10000 * G.edgeSet.ncard + 900 * Fintype.card V * ((G.neighborSet v).ncard + (G.neighborSet u).ncard) := by
    rw [add_comm (G.neighborSet v).ncard (G.neighborSet u).ncard]; exact hneg
  exact flagR4_refute G hTF hn u v huv cert_Rbip_sep
    (sum_cert_Rbip_sep_nonneg G hTF hH hα hB hB3 hcomp_lb hcut_all u v huv hcov hmax hneg)
    (sum_cert_Rbip_sep_nonneg G hTF hH hα hB hB3 hcomp_lb hcut_all v u huv.symm hcov_vu hmax_vu hneg_vu)
    cert_Rbip_sep_neg


end Helpers

/- ## Section 6: Main reduction theorem -/

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1.H2 := by
  intro hH1 hH2
  intro V _ G hTF hn12 _he_lo _he_hi hq1 hα hcol3 hcol4 hC5 hB hq2 hq3 hcomp_ub _hmin63 hheavy hB3
  classical
  by_contra hno
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := by
    intro V' hV'
    by_contra hle
    exact hno ⟨V', hV', by omega⟩
  have hn_pos : 0 < Fintype.card V := by omega
  have hcomp_lb : ∀ U : Set V, 2 * U.ncard ≤ Fintype.card V →
      2 * (Fintype.card V - U.ncard) ^ 2 < 25 * (G.induce (Set.univ \ U)).edgeSet.ncard :=
    fun U hU => complement_edge_lower_bound G hn_pos hH U hU
  have hcut_all : ∀ u v : V, G.Adj u v →
      Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) →
      Fintype.card V ^ 2 * (G.neighborSet v).ncard <
        25 * (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard *
          (Fintype.card V - 2 * (G.neighborSet u).ncard) :=
    fun u v huv hcov => heavy_edge_bipartite_cut G hTF hH hα u v huv hcov
  obtain ⟨u, v, huv, hcov, hmax⟩ := exists_max_heavy_edge G hheavy
  have he29 : 250 * G.edgeSet.ncard < 29 * Fintype.card V ^ 2 :=
    bound_e_lt_29_250 G hTF hn_pos hH hα hB hB3 hcomp_lb hcut_all u v huv hcov hmax
  have he10 : Fintype.card V ^ 2 < 10 * G.edgeSet.ncard :=
    bound_e_gt_1_10 G hTF hn_pos hH hα hB hB3 hcomp_lb hcut_all u v huv hcov hmax
  have hab261 : 500 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) < 261 * Fintype.card V :=
    bound_ab_lt_261_500 G hTF hn_pos hH hα hB hB3 hcomp_lb hcut_all u v huv hcov hmax
  have heR17 : 17 * Fintype.card V ^ 2 <
      1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard :=
    bound_eR_gt_17_1000 G hTF hn_pos hH hα hB hB3 hcomp_lb hcut_all u v huv hcov hmax
  have heR22 : 1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard <
      22 * Fintype.card V ^ 2 :=
    bound_eR_lt_22_1000 G hTF hn_pos hH hα hB hB3 hcomp_lb hcut_all u v huv hcov hmax
  have hsep : 10000 * G.edgeSet.ncard + 900 * Fintype.card V *
      ((G.neighborSet u).ncard + (G.neighborSet v).ncard) < 1615 * Fintype.card V ^ 2 :=
    bound_Rbip_sep G hTF hn_pos hH hα hB hB3 hcomp_lb hcut_all u v huv hcov hmax
  have hnot3 : ¬ G.Colorable 3 := by
    intro h3; have := hcol3 h3; omega
  have hα358 : ∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 358 * Fintype.card V :=
    fun I hI => alpha_lt_358_1000 G hn_pos hH hα hcomp_lb he29 I hI
  have hmin29 : ∃ w : V, 125 * (G.neighborSet w).ncard < 29 * Fintype.card V := by
    by_contra hall
    push Not at hall
    have hsum_deg : ∑ w : V, (G.neighborSet w).ncard = 2 * G.edgeSet.ncard :=
      (two_mul_edgeSet_ncard G).symm
    have hsum_ge : 29 * Fintype.card V ^ 2 ≤ 125 * (∑ w : V, (G.neighborSet w).ncard) := by
      calc 29 * Fintype.card V ^ 2
          = ∑ _w : V, 29 * Fintype.card V := by simp [sq]; ring
        _ ≤ ∑ w : V, 125 * (G.neighborSet w).ncard := Finset.sum_le_sum fun w _ => hall w
        _ = 125 * (∑ w : V, (G.neighborSet w).ncard) := (Finset.mul_sum ..).symm
    rw [hsum_deg] at hsum_ge
    omega
  have hab_all : ∀ x y : V, G.Adj x y →
      500 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) < 261 * Fintype.card V := by
    intro x y hxy; have := hmax x y hxy; omega
  have hRbip : ¬ (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).Colorable 2 :=
    R_not_bipartite G hTF hn_pos hH hα358 he29 u v huv hcov hab261 hsep heR17
  have hC4_pack := exists_C4_of_heavy_edge G hTF u v huv hcov hab261
    (hcut_all u v huv hcov) (hcut_all v u huv.symm (by omega))
  have hmax_pack : ∃ u v : V, G.Adj u v ∧
      Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) ∧
      (∀ x y : V, G.Adj x y →
        (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
          (G.neighborSet u).ncard + (G.neighborSet v).ncard) ∧
      17 * Fintype.card V ^ 2 <
        1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard ∧
      1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard <
        22 * Fintype.card V ^ 2 ∧
      ¬ (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).Colorable 2 :=
    ⟨u, v, huv, hcov, hmax, heR17, heR22, hRbip⟩
  by_cases h4 : G.Colorable 4
  · exact hno (hH1 V G hTF hC4_pack.1 h4 hnot3 (hcol4 h4) he29 hq1 hα358 hC5 hB hq2 hq3
      hcomp_ub hmin29 hab_all hmax_pack hB3 hC4_pack.2)
  · exact hno (hH2 V G hTF hC4_pack.1 h4 hnot3 he10 he29 hq1 hα358 hC5 hB hq2 hq3
      hcomp_ub hmin29 hab_all hmax_pack hB3 hC4_pack.2)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1
