import OMAStatements.S_oeis_a087982

/-!
# Kräuter's maximal permanent theorem for nonsingular sign matrices

OEIS A087982 credits Arnold R. Kräuter and Norbert Seifter with the conjecture. Mikhail V.
Budrevich and Alexander E. Guterman proved the stronger rank bound in arXiv:1810.04439,
answering a problem of Edward Tzu-Hsia Wang. N. J. A. Sloane created the OEIS entry,
Jaap Spies supplied the values for orders five and six, and Sergei Shteiner recorded the proof.
Robertboy18 contributed the registered Lean statement.

The induction bounds the absolute permanent using the rational rank. In the nonsingular case,
expansion along two rows cancels terms where one column agrees and the other disagrees.
If every pair of rows has large absolute correlation, sign changes reduce the matrix to one
with at most one negative entry in each row. For the base cases we sort normalized sign rows.
In order six the sum of the absolute cofactors bounds every possible last row at once. When
this sum exceeds 128, we check each remaining row and exclude matrices with repeated columns.
https://oeis.org/A087982
https://arxiv.org/abs/1810.04439
-/

section

open Finset Matrix
open scoped BigOperators

namespace Kraeuter

/-- Expand an integer permanent by the first column. The permutation decomposition
and its indexing follow Mathlib's determinant expansion in Determinant.Basic. -/
theorem permanent_first_column {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) :
    A.permanent = ∑ i, A i 0 * (A.submatrix i.succAbove Fin.succ).permanent := by
  rw [Matrix.permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.prod_univ_succ, Matrix.permanent, Finset.mul_sum,
      Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.swap_self, id,
      Equiv.Perm.decomposeFin_symm_apply_succ, Fin.succAbove_zero,
      Equiv.coe_refl, Matrix.submatrix_apply]
  · rw [← Matrix.permanent_permute_cols (Fin.cycleRange i)
          (A.submatrix (Fin.succ i).succAbove Fin.succ), Matrix.permanent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ, Matrix.submatrix_apply, id,
      Fin.succAbove_cycleRange]

theorem permanent_first_row {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) :
    A.permanent = ∑ j, A 0 j * (A.submatrix Fin.succ j.succAbove).permanent := by
  simpa only [Matrix.permanent_transpose, Matrix.transpose_apply, ← Matrix.transpose_submatrix]
    using permanent_first_column Aᵀ

abbrev ColumnPair (n : ℕ) := Fin (n+2) × Fin (n+1)

def other {n : ℕ} (p : ColumnPair n) := p.1.succAbove p.2

def swapPair {n : ℕ} (p : ColumnPair n) : ColumnPair n :=
  (other p, p.2.predAbove p.1)

@[simp] theorem other_swap {n : ℕ} (p : ColumnPair n) : other (swapPair p) = p.1 :=
  Fin.succAbove_succAbove_predAbove p.1 p.2

@[simp] theorem swap_swap {n : ℕ} (p : ColumnPair n) : swapPair (swapPair p) = p := by
  rcases p with ⟨i,j⟩
  exact Prod.ext (Fin.succAbove_succAbove_predAbove i j) (Fin.predAbove_predAbove_succAbove i j)

def pairEquiv (n : ℕ) : ColumnPair n ≃ ColumnPair n :=
  ⟨swapPair, swapPair, swap_swap, swap_swap⟩

def increasing {n : ℕ} (p : ColumnPair n) := p.1 < other p

instance {n : ℕ} (p : ColumnPair n) : Decidable (increasing p) := inferInstanceAs (Decidable (p.1 < other p))

@[simp] theorem increasing_swap {n : ℕ} (p : ColumnPair n) :
    increasing (swapPair p) ↔ ¬ increasing p := by
  change other p < other (swapPair p) ↔ ¬ p.1 < other p
  rw [other_swap, not_lt]
  exact lt_iff_le_and_ne.trans (and_iff_left (Fin.succAbove_ne p.1 p.2))

theorem sum_over_pairs {n : ℕ} (f : ColumnPair n → ℤ) :
    ∑ p, f p = ∑ p ∈ univ.filter increasing, (f p + f (swapPair p)) := by
  classical
  let g (p : ColumnPair n) := if increasing p then 0 else f p
  have hswap : (∑ p, g p) = ∑ p, if increasing p then f (swapPair p) else 0 := by
    rw [← (pairEquiv n).sum_comp g]
    apply sum_congr rfl
    intro p _
    change (if increasing (swapPair p) then 0 else _) = _
    by_cases h : increasing p <;> simp [h, pairEquiv]
  calc
    _ = (∑ p, if increasing p then f p else 0) + ∑ p, g p := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro p _
      by_cases h : increasing p <;> simp [g, h]
    _ = _ := by
      rw [hswap, ← sum_add_distrib, sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases h : increasing p <;> simp [h]

def skipPair {n : ℕ} (p : ColumnPair n) (k : Fin n) := p.1.succAbove (p.2.succAbove k)

@[simp] theorem skipPair_swap {n : ℕ} (p : ColumnPair n) : skipPair (swapPair p) = skipPair p :=
  funext (Fin.succAbove_succAbove_succAbove_predAbove p.1 p.2)

def twoMinor {n : ℕ} (A : Matrix (Fin (n+2)) (Fin (n+2)) ℤ) (p : ColumnPair n) :=
  A.submatrix (fun i : Fin n => i.succ.succ) (skipPair p)

/-- Laplace expansion along two rows, with one summand for each unordered column pair. -/
theorem permanent_first_two_rows {n : ℕ} (A : Matrix (Fin (n+2)) (Fin (n+2)) ℤ) :
    A.permanent = ∑ p ∈ univ.filter (@increasing n),
      (A 0 p.1 * A 1 (other p) + A 0 (other p) * A 1 p.1) * (twoMinor A p).permanent := by
  let f (p : ColumnPair n) := A 0 p.1 * A 1 (other p) * (twoMinor A p).permanent
  have ordered : A.permanent = ∑ p, f p := by
    rw [permanent_first_row, ← univ_product_univ, sum_product]
    apply sum_congr rfl
    intro i _
    rw [permanent_first_row, mul_sum]
    apply sum_congr rfl
    intro j _
    change _ * (_ * _) = _ * _ * _
    rw [← mul_assoc]
    rfl
  rw [ordered, sum_over_pairs]
  apply sum_congr rfl
  intro p _
  simp only [f, twoMinor, skipPair_swap, other_swap, add_mul]
  rfl

end Kraeuter

end

section

namespace Kraeuter

/-- Permanent of an all-one square of order n with k disjoint entries changed to -1. -/
def P (n k : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun t => t.factorial)
    (fun _ prev t => prev t - 2*prev (t-1)) k n

@[simp] theorem P_zero (n : ℕ) : P n 0 = n.factorial := rfl

theorem P_step (n k : ℕ) : P (n+1) (k+1) = P (n+1) k - 2*P n k := rfl

abbrev T (n : ℕ) := P n n

theorem factorial_relation (n k : ℕ) (hk : k ≤ n) :
    P (n+2) (k+1) = ((n : ℤ) + 2)*P (n+1) (k+1) + 2*((k : ℤ)+1)*P n k := by
  induction k generalizing n with
  | zero =>
    simp only [P_step, P_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_zero]
    ring
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h₁ := ih (n+1) (by omega)
      have h₂ := ih n (by omega)
      rw [P_step (n+2) (k+1), P_step (n+1) (k+1)]
      push_cast at *
      have h₃ := P_step n k
      linear_combination h₁ - 2*h₂ - 2*(k:ℤ)*h₃ - 2*h₃

theorem diag_rec (n : ℕ) :
    T (n+2) = (n : ℤ)*T (n+1) + 2*((n : ℤ)+1)*T n := by
  have h₁ := factorial_relation n n (by omega)
  have h₂ := P_step (n+1) (n+1)
  change P (n+2) (n+2) = _ * P (n+1) (n+1) + _ * P n n
  linear_combination h₁ + h₂

theorem positive_diag (n : ℕ) (hn : 4 ≤ n) : 0 < T n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 => omega
    | 4 | 5 => decide
    | m+6 =>
      have h₁ := ih (m+5) (by omega) (by omega)
      have h₂ := ih (m+4) (by omega) (by omega)
      rw [diag_rec (m+4)]
      positivity

theorem positive_P (n : ℕ) (hn : 4 ≤ n) (k : ℕ) (hk : k ≤ n) : 0 < P n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    by_cases h : n < 4
    · have eq : n = 3 := by omega
      subst n
      interval_cases k <;> decide
    have prev := ih (by omega)
    have back (d t : ℕ) (ht : t + d = n+1) : 0 < P (n+1) t := by
      induction d generalizing t with
      | zero =>
        have eq : t = n+1 := by omega
        subst t
        exact positive_diag _ hn
      | succ d id =>
        have h₁ := id (t+1) (by omega)
        have h₂ := prev t (by omega)
        have h₃ := P_step n t
        omega
    exact back (n+1-k) k (by omega)

theorem P_antitone (n i j : ℕ) (hn : 5 ≤ n) (hij : i ≤ j) (hj : j ≤ n) :
    P n j ≤ P n i := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have h₁ := ih (by omega)
    have h₂ := positive_P m (by omega) j (by omega)
    rw [show m.succ = m + 1 from rfl, P_step]
    linarith

theorem P_unmarked (n k : ℕ) (hk : k ≤ n) :
    P (n+1) k = (k:ℤ)*P n (k-1) + ((n:ℤ)+1-k)*P n k := by
  cases k with
  | zero => simp [Nat.factorial_succ]
  | succ k =>
    cases n with
    | zero => omega
    | succ n =>
      have h₁ := factorial_relation n k (by omega)
      have h₂ := P_step n k
      push_cast
      linear_combination h₁ + ((k:ℤ)+1)*h₂

theorem one_unmarked (m : ℕ) : P (m+1) m = T (m+1)+2*T m := by
  have := P_step m m
  unfold T
  omega

theorem three_unmarked (m : ℕ) :
    P (m+3) m = T (m+3)+6*T (m+2)+12*T (m+1)+8*T m := by
  have h₁ := P_step (m+2) m
  have h₂ := P_step (m+2) (m+1)
  have h₃ := P_step (m+1) m
  have h₄ := one_unmarked (m+2)
  have h₅ := one_unmarked (m+1)
  have h₆ := one_unmarked m
  linear_combination -h₁ - h₂ - 2*h₃ + h₄ + 4*h₅ + 4*h₆

theorem balanced_scalar (q : ℕ) :
    ((q:ℤ)^2 + 7*q + 18) * P (q+5) (q+2) ≤ P (q+7) (q+6) := by
  match q with
  | 0 | 1 => decide
  | m+2 =>
    let q : ℕ := m+2
    change ((q:ℤ)^2 + 7*q + 18) * P (q+5) (q+2) ≤ P (q+7) (q+6)
    rw [three_unmarked (q+2), one_unmarked (q+6)]
    have nonneg₁ : 0 ≤ T (q+3) := (positive_diag _ (by dsimp [q]; omega)).le
    have nonneg₂ : 0 ≤ T (q+2) := (positive_diag _ (by dsimp [q]; omega)).le
    have factor : T (q+7) + 2*T (q+6) - ((q:ℤ)^2+7*q+18) *
        (T (q+5)+6*T (q+4)+12*T (q+3)+8*T (q+2)) =
        (2*(q:ℤ)^3+26*q^2+80*q+16)*T (q+3) +
        (4*(q:ℤ)^3+48*q^2+132*q+24)*T (q+2) := by
      rw [diag_rec (q+5), diag_rec (q+4), diag_rec (q+3), diag_rec (q+2)]
      push_cast
      ring
    apply sub_nonneg.mp
    rw [factor]
    positivity

end Kraeuter

end

section

namespace Kraeuter

def entry (a : ℕ) : ℕ → ℤ
  | 0 => 1
  | j+1 => if a.testBit j then -1 else 1

@[simp] theorem entry_zero (j : ℕ) : entry 0 j = 1 := by cases j <;> simp [entry]

def ev1 (u : ℕ) : ℤ :=
  entry 0 u

def ev2 (a u v : ℕ) : ℤ :=
  entry a u * ev1 v
  + entry a v * ev1 u

def ev3 (a b u v w : ℕ) : ℤ :=
  entry b u * ev2 a v w
  + entry b v * ev2 a u w
  + entry b w * ev2 a u v

def ev4 (a b c u v w x : ℕ) : ℤ :=
  entry c u * ev3 a b v w x
  + entry c v * ev3 a b u w x
  + entry c w * ev3 a b u v x
  + entry c x * ev3 a b u v w

def ev5 (a b c d u v w x y : ℕ) : ℤ :=
  entry d u * ev4 a b c v w x y
  + entry d v * ev4 a b c u w x y
  + entry d w * ev4 a b c u v x y
  + entry d x * ev4 a b c u v w y
  + entry d y * ev4 a b c u v w x

def ev6 (a b c d e u v w x y z : ℕ) : ℤ :=
  entry e u * ev5 a b c d v w x y z
  + entry e v * ev5 a b c d u w x y z
  + entry e w * ev5 a b c d u v x y z
  + entry e x * ev5 a b c d u v w y z
  + entry e y * ev5 a b c d u v w x z
  + entry e z * ev5 a b c d u v w x y

def sig5 (a b c d j : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  (entry a j, entry b j, entry c j, entry d j)

def cols5 (a b c d : ℕ) : ℕ :=
  [sig5 a b c d 0, sig5 a b c d 1, sig5 a b c d 2, sig5 a b c d 3, sig5 a b c d 4].toFinset.card

def sig6 (a b c d e j : ℕ) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  (entry a j, entry b j, entry c j, entry d j, entry e j)

def cols6 (a b c d e : ℕ) : ℕ :=
  [sig6 a b c d e 0, sig6 a b c d e 1, sig6 a b c d e 2, sig6 a b c d e 3, sig6 a b c d e 4, sig6 a b c d e 5].toFinset.card

def rows5 (a b c d : ℕ) := [0,a,b,c,d].toFinset.card

def cap5 : ℕ → ℤ
  | 0 | 1 => 120
  | 2 => 72
  | 3 => 48
  | 4 => 32
  | _ => 24

def allFrom (limit lo : ℕ) (p : ℕ → Bool) : Bool :=
  (List.range' lo (limit-lo)).all p

theorem allFrom_true {limit lo k : ℕ} {p : ℕ → Bool} (h : allFrom limit lo p = true)
    (lower : lo ≤ k) (upper : k < limit) : p k = true := by
  apply List.all_eq_true.mp h k
  exact List.mem_range'_1.mpr ⟨lower,by omega⟩

def check5 (a : ℕ) :=
  allFrom 16 a fun b => allFrom 16 b fun c => allFrom 16 c fun d =>
    decide (|ev5 a b c d 0 1 2 3 4| ≤ cap5 (min (rows5 a b c d) (cols5 a b c d)))

def cof6 (a b c d : ℕ) : ℤ :=
  |ev5 a b c d 1 2 3 4 5|
  + |ev5 a b c d 0 2 3 4 5|
  + |ev5 a b c d 0 1 3 4 5|
  + |ev5 a b c d 0 1 2 4 5|
  + |ev5 a b c d 0 1 2 3 5|
  + |ev5 a b c d 0 1 2 3 4|

def check6 (a : ℕ) :=
  allFrom 29 (a+1) fun b => allFrom 30 (b+1) fun c => allFrom 31 (c+1) fun d =>
    decide (cof6 a b c d ≤ 128) || allFrom 32 (d+1) fun e =>
      decide (|ev6 a b c d e 0 1 2 3 4 5| ≤ 128) || decide (cols6 a b c d e < 6)

end Kraeuter

end

section

open Set Submodule

namespace Kraeuter

/-- A dependent, finite family of nonzero vectors has strictly fewer
indispensable columns than the dimension of its span. -/
theorem indispensable_columns_lt {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℚ V]
    (v : ι → V) (nonzero : ∀ i, v i ≠ 0)
    (dependent : Module.finrank ℚ (span ℚ (range v)) < Fintype.card ι) :
    {i | v i ∉ span ℚ (v '' ({i}ᶜ : Set ι))}.ncard <
      Module.finrank ℚ (span ℚ (range v)) := by
  classical
  let required := {i | v i ∉ span ℚ (v '' ({i}ᶜ : Set ι))}
  change required.ncard < _
  have card_basis (B : Set ι) (hB : LinearIndepOn ℚ v B)
      (covers : range v ⊆ span ℚ (v '' B)) :
      B.ncard = Module.finrank ℚ (span ℚ (range v)) := by
    let _ := Fintype.ofFinite B
    have same : span ℚ (range v) = span ℚ (v '' B) :=
      le_antisymm (span_le.mpr covers) (span_mono (image_subset_range v B))
    rw [same, Set.image_eq_range, finrank_span_eq_card hB,
      ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have contains_required (B : Set ι) (covers : range v ⊆ span ℚ (v '' B)) :
      required ⊆ B := by
    intro i hi
    by_contra hout
    apply hi
    have included : B ⊆ ({i}ᶜ : Set ι) := by
      intro j hj
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact fun e => hout (e ▸ hj)
    exact (span_mono (Set.image_mono included)) (covers (Set.mem_range_self i))
  obtain ⟨B, _, _, hspan, hB⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty ℚ v) (Set.empty_subset (Set.univ : Set ι))
  rw [Set.image_univ] at hspan
  have smaller : B.ncard < (Set.univ : Set ι).ncard := by
    simpa [card_basis B hB hspan] using dependent
  obtain ⟨i, _, hi⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard smaller
  obtain ⟨C, _, hiC, hspanC, hC⟩ :=
    exists_linearIndepOn_extension ((linearIndepOn_singleton_iff ℚ).mpr (nonzero i) :
      LinearIndepOn ℚ v {i}) (Set.subset_univ _)
  rw [Set.image_univ] at hspanC
  have strict : required ⊂ C := by
    apply (contains_required C hspanC).ssubset_of_ne
    intro eq
    have hmem : i ∈ C := hiC (Set.mem_singleton _)
    exact hi (contains_required B hspan (eq.symm ▸ hmem))
  exact (Set.ncard_lt_ncard strict).trans_eq (card_basis C hC hspanC)

open Matrix

section Columns

variable {m : Type*} [Fintype m] {n : ℕ}

abbrev dropCol (A : Matrix m (Fin (n+1)) ℚ) (i : Fin (n+1)) := A.submatrix id i.succAbove

omit [Fintype m] in
theorem range_delete (A : Matrix m (Fin (n+1)) ℚ) (i : Fin (n+1)) :
    range (dropCol A i).col = A.col '' ({i}ᶜ : Set (Fin (n+1))) := by
  change range (A.col ∘ i.succAbove) = _
  rw [Set.range_comp, Fin.range_succAbove]

theorem span_delete (A : Matrix m (Fin (n+1)) ℚ) (i : Fin (n+1)) :
    span ℚ (range A.col) = span ℚ {A.col i} ⊔ span ℚ (range (dropCol A i).col) := by
  rw [← span_union, range_delete]
  congr 1
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    by_cases e : j = i
    · exact Or.inl (by simp [e])
    · exact Or.inr ⟨j, by simpa using e, rfl⟩
  · rintro (hx | ⟨j,_,rfl⟩)
    · exact ⟨i, (Set.mem_singleton_iff.mp hx).symm⟩
    · exact ⟨j, rfl⟩

theorem rank_le_delete_col_add_one (A : Matrix m (Fin (n+1)) ℚ) (i : Fin (n+1)) :
    A.rank ≤ (dropCol A i).rank + 1 := by
  rw [Matrix.rank_eq_finrank_span_cols, span_delete A i, Matrix.rank_eq_finrank_span_cols]
  have h := Submodule.finrank_add_le_finrank_add_finrank
    (span ℚ {A.col i}) (span ℚ (range (dropCol A i).col))
  have one : Module.finrank ℚ (span ℚ {A.col i}) ≤ 1 := by
    classical
    simpa using (finrank_span_le_card (R := ℚ) ({A.col i} : Set (m → ℚ)))
  omega

theorem rank_loss_indispensable (A : Matrix m (Fin (n+1)) ℚ) (i : Fin (n+1))
    (loss : (dropCol A i).rank < A.rank) :
    A.col i ∉ span ℚ (A.col '' ({i}ᶜ : Set (Fin (n+1)))) := by
  intro hin
  rw [← range_delete] at hin
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols,
    span_delete A i, sup_eq_right.mpr ((span_singleton_le_iff_mem _ _).mpr hin)] at loss
  exact (lt_irrefl _ loss)

theorem rank_losing_columns_lt (A : Matrix m (Fin (n+1)) ℚ)
    (nonzero : ∀ i, A.col i ≠ 0) (dependent : A.rank < n+1) :
    {i | (dropCol A i).rank < A.rank}.ncard < A.rank := by
  have dep : Module.finrank ℚ (span ℚ (range A.col)) < Fintype.card (Fin (n+1)) := by
    simpa only [Fintype.card_fin, ← Matrix.rank_eq_finrank_span_cols] using dependent
  have included : {i | (dropCol A i).rank < A.rank} ⊆
      {i | A.col i ∉ span ℚ (A.col '' ({i}ᶜ : Set (Fin (n+1))))} :=
    fun i hi => rank_loss_indispensable A i hi
  have h := indispensable_columns_lt A.col nonzero dep
  rw [← Matrix.rank_eq_finrank_span_cols] at h
  exact (Set.ncard_le_ncard included).trans_lt h

end Columns

abbrev dropRow {n : ℕ} {m : Type*} (A : Matrix (Fin (n+1)) m ℚ) (i : Fin (n+1)) :=
  A.submatrix i.succAbove id

theorem rank_le_delete_row_add_one {n : ℕ} {m : Type*} [Fintype m]
    (A : Matrix (Fin (n+1)) m ℚ) (i : Fin (n+1)) : A.rank ≤ (dropRow A i).rank + 1 := by
  simpa only [dropCol, dropRow, ← Matrix.transpose_submatrix, Matrix.rank_transpose] using
    rank_le_delete_col_add_one Aᵀ i

theorem exists_rank_preserving_row {n : ℕ} {m : Type*} [Fintype m]
    (A : Matrix (Fin (n+1)) m ℚ) (nonzero : ∀ i, A.row i ≠ 0) (dep : A.rank < n+1) :
    ∃ i, (dropRow A i).rank = A.rank := by
  classical
  have fewer := rank_losing_columns_lt Aᵀ (by simpa only [Matrix.col_transpose] using nonzero) (by simpa only [Matrix.rank_transpose] using dep)
  by_contra! smaller
  have all : {i | (dropCol Aᵀ i).rank < Aᵀ.rank} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro i
    change (dropCol Aᵀ i).rank < Aᵀ.rank
    have h := (A.rank_submatrix_le i.succAbove id).lt_of_ne (smaller i)
    simpa only [dropCol, dropRow, ← Matrix.transpose_submatrix, Matrix.rank_transpose] using h
  rw [all] at fewer
  simp at fewer
  omega

end Kraeuter

end

section

open Finset Matrix
open scoped BigOperators

namespace Kraeuter

def Sign (x : ℤ) : Prop := x = 1 ∨ x = -1

def Signed {ι κ : Type*} (A : Matrix ι κ ℤ) := ∀ i j, Sign (A i j)

theorem Sign.abs_eq {x : ℤ} (h : Sign x) : |x| = 1 := by rcases h with rfl | rfl <;> decide

theorem Sign.mul {x y : ℤ} (h : Sign x) (g : Sign y) : Sign (x*y) := by
  rcases h with rfl | rfl <;> rcases g with rfl | rfl <;> unfold Sign <;> decide

theorem Sign.sq {x : ℤ} (h : Sign x) : x*x = 1 := by rcases h with rfl | rfl <;> decide

theorem Sign.ne_zero {x : ℤ} (h : Sign x) : x ≠ 0 := by rcases h with rfl | rfl <;> decide

def toQ {ι κ : Type*} (A : Matrix ι κ ℤ) : Matrix ι κ ℚ := A.map (Int.castRingHom ℚ)

noncomputable def rk {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℤ) := (toQ A).rank

theorem rk_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : rk A ≤ n := (toQ A).rank_le_width

theorem rk_of_det_ne {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (h : A.det ≠ 0) : rk A = n := by
  have det : (toQ A).det ≠ 0 := by
    change ((Int.castRingHom ℚ).mapMatrix A).det ≠ 0
    rw [← RingHom.map_det]
    change (A.det : ℚ) ≠ 0
    exact_mod_cast h
  simpa [rk] using Matrix.rank_of_det_ne_zero det

def scale {ι κ : Type*} (A : Matrix ι κ ℤ) (r : ι → ℤ) (c : κ → ℤ) : Matrix ι κ ℤ :=
  Matrix.of fun i j => r i * A i j * c j

theorem Signed.scale {ι κ : Type*} {A : Matrix ι κ ℤ} (hA : Signed A) {r : ι → ℤ} {c : κ → ℤ}
    (hr : ∀ i, Sign (r i)) (hc : ∀ j, Sign (c j)) : Signed (scale A r c) :=
  fun i j => ((hr i).mul (hA i j)).mul (hc j)

theorem permanent_scale {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (r c : ι → ℤ) :
    (scale A r c).permanent = (∏ i, r i) * A.permanent * (∏ j, c j) := by
  classical
  simp only [Matrix.permanent, scale, Matrix.of_apply, prod_mul_distrib, mul_sum, sum_mul]
  apply sum_congr rfl
  intro σ _
  rw [Equiv.prod_comp σ r]

theorem abs_permanent_scale {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) {r c : ι → ℤ} (hr : ∀ i, Sign (r i)) (hc : ∀ j, Sign (c j)) :
    |(scale A r c).permanent| = |A.permanent| := by
  simp [permanent_scale, abs_mul, Finset.abs_prod, fun i => (hr i).abs_eq, fun j => (hc j).abs_eq]

theorem isUnit_sign_diag {τ : Type*} [Fintype τ] [DecidableEq τ] (s : τ → ℤ) (hs : ∀ i, Sign (s i)) :
    IsUnit (diagonal fun i => (s i : ℚ)).det := by
    rw [det_diagonal, isUnit_iff_ne_zero]
    exact prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast (hs i).ne_zero)

theorem rk_scale {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ ℤ) {r : ι → ℤ} {c : κ → ℤ} (hr : ∀ i, Sign (r i)) (hc : ∀ j, Sign (c j)) :
    rk (scale A r c) = rk A := by
  let R : Matrix ι ι ℚ := diagonal fun i => (r i : ℚ)
  let C : Matrix κ κ ℚ := diagonal fun j => (c j : ℚ)
  have eq : toQ (scale A r c) = R * toQ A * C := by
    ext i j
    simp [R, C, toQ, scale]
  unfold rk
  rw [eq, Matrix.rank_mul_eq_left_of_isUnit_det C _ (isUnit_sign_diag c hc),
    Matrix.rank_mul_eq_right_of_isUnit_det R _ (isUnit_sign_diag r hr)]

theorem permanent_reorder {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    (e f : Equiv.Perm ι) : (A.submatrix e f).permanent = A.permanent := by
  change ((A.submatrix e id).submatrix id f).permanent = _
  rw [Matrix.permanent_permute_rows, Matrix.permanent_permute_cols]

theorem rk_reorder {ι : Type*} [Fintype ι] (A : Matrix ι ι ℤ) (e f : Equiv.Perm ι) :
    rk (A.submatrix e f) = rk A :=
  (toQ A).rank_submatrix e f

theorem rk_le_row_count {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    rk A ≤ (univ.image A.row).card := by
  classical
  rw [rk, Matrix.rank_eq_finrank_span_row]
  have h := finrank_span_le_card (R := ℚ) (Set.range (toQ A).row)
  have eq : (Set.range (toQ A).row).toFinset = (univ.image A.row).image (fun v i => (v i : ℚ)) := by
    apply Finset.coe_injective
    simp only [Set.coe_toFinset, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact Set.range_comp (fun (v : Fin n → ℤ) i => (v i : ℚ)) A.row
  rw [eq] at h
  exact h.trans Finset.card_image_le

theorem rk_le_col_count {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    rk A ≤ (univ.image A.col).card := by
  have ht : rk Aᵀ = rk A := (toQ A).rank_transpose
  simpa only [ht, Matrix.row_transpose] using rk_le_row_count Aᵀ

theorem row_injective {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (full : rk A = n) :
    Function.Injective A.row := by
  classical
  have eq : (univ.image A.row).card = (univ : Finset (Fin n)).card := by
    have h := rk_le_row_count A
    rw [full] at h
    exact le_antisymm card_image_le (by simpa using h)
  exact Set.injOn_univ.mp (by simpa only [Finset.coe_univ] using Finset.card_image_iff.mp eq)

theorem abs_permanent_le_factorial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hs : Signed A) :
    |A.permanent| ≤ n.factorial := by
  rw [Matrix.permanent]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs ..
    _ = _ := by simp [Finset.abs_prod, fun i j => (hs i j).abs_eq, Fintype.card_perm]

end Kraeuter

end

section

open Finset

namespace Kraeuter

/-- If four or more distinct two-element supports meet pairwise, they have a
common element. This is the set-family step of the sign-row classification. -/
theorem intersecting_pairs_have_center {ι : Type*} [DecidableEq ι]
    (F : Finset (Finset ι)) (size : 4 ≤ F.card)
    (pairs : ∀ e ∈ F, e.card = 2)
    (meet : ∀ e ∈ F, ∀ f ∈ F, ∃ x, x ∈ e ∧ x ∈ f) :
    ∃ x, ∀ e ∈ F, x ∈ e := by
  classical
  obtain ⟨E, hE, H, hH, ne⟩ := Finset.one_lt_card.mp (show 1 < F.card by omega)
  obtain ⟨a, haE, haH⟩ := meet E hE H hH
  have second (X : Finset ι) (nX : X.card = 2) (ha : a ∈ X) :
      ∃ b, a ≠ b ∧ X = {a, b} := by
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp nX
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact ⟨y, hxy, rfl⟩
    · exact ⟨x, hxy.symm, Finset.pair_comm ..⟩
  obtain ⟨b, hab, rfl⟩ := second E (pairs E hE) haE
  obtain ⟨c, hac, rfl⟩ := second H (pairs H hH) haH
  have hbc : b ≠ c := by
    intro equal
    apply ne
    rw [equal]
  by_cases all : ∀ e ∈ F, a ∈ e
  · exact ⟨a, all⟩
  push Not at all
  obtain ⟨J, hJ, haJ⟩ := all
  have contains (X : Finset ι) (hX : X ∈ F) (aX : a ∉ X) :
      X = {b,c} := by
    obtain ⟨v, hv, hvX⟩ := meet _ hE X hX
    obtain ⟨w, hw, hwX⟩ := meet _ hH X hX
    simp only [mem_insert, mem_singleton] at hv hw
    have hbX : b ∈ X := by rcases hv with rfl | rfl <;> tauto
    have hcX : c ∈ X := by rcases hw with rfl | rfl <;> tauto
    exact (Finset.eq_of_subset_of_card_le (s := ({b,c} : Finset ι)) (t := X)
      (Finset.insert_subset hbX (Finset.singleton_subset_iff.mpr hcX)) (by simp [pairs X hX, hbc])).symm
  have hj : J = {b,c} := contains J hJ haJ
  subst J
  have small : F ⊆ {({a,b} : Finset ι), {a,c}, {b,c}} := by
    intro X hX
    by_cases haX : a ∈ X
    · obtain ⟨v, hv, hvX⟩ := meet _ hJ X hX
      simp only [mem_insert, mem_singleton] at hv
      have forces (y : ι) (ay : a ≠ y) (hy : y ∈ X) : X = {a,y} := by
        exact (Finset.eq_of_subset_of_card_le (s := ({a,y} : Finset ι)) (t := X)
          (Finset.insert_subset haX (Finset.singleton_subset_iff.mpr hy)) (by simp [pairs X hX, ay])).symm
      rcases hv with rfl | rfl
      · simp [forces _ hab hvX]
      · simp [forces _ hac hvX]
    · simp [contains X hX haX]
  have lim : ({({a,b} : Finset ι), {a,c}, {b,c}} : Finset (Finset ι)).card ≤ 3 := by
    calc
      _ ≤ ({({a,c} : Finset ι), {b,c}} : Finset (Finset ι)).card + 1 := card_insert_le _ _
      _ ≤ 3 := by
        have htwo := card_insert_le ({a,c} : Finset ι) {({b,c} : Finset ι)}
        simp only [card_singleton] at htwo
        omega
  have := (card_le_card small).trans lim
  omega

/-- A large family of distinct small supports of pairwise diameter at most two
can be made into singletons and empty sets using at most one column flip. -/
theorem small_support_family {ι : Type*} [DecidableEq ι] (F : Finset (Finset ι))
    (size : 7 ≤ F.card) (small : ∀ e ∈ F, e.card ≤ 2)
    (disj : ∀ e ∈ F, ∀ f ∈ F, Disjoint e f → e.card + f.card ≤ 2) :
    (∀ e ∈ F, e.card ≤ 1) ∨
    ∃ c, ∀ e ∈ F, (if c ∈ e then (e.erase c).card else (insert c e).card) ≤ 1 := by
  classical
  by_cases h : ∀ e ∈ F, e.card ≤ 1
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨E,hE,hbig⟩ := h
  have ne : E.card = 2 := by have := small E hE; omega
  let D := F.filter fun e => e.card = 2
  have double (e : Finset ι) (he : e ∈ D) : e.card = 2 := (mem_filter.mp he).2
  have meet (e f : Finset ι) (he : e ∈ F) (hf : f ∈ F) (hcard : 2 < e.card+f.card) :
      ∃ x, x∈e ∧ x∈f := by
    by_contra! empty
    have hd : Disjoint e f := Finset.disjoint_left.mpr empty
    have := disj e he f hf hd
    omega
  have part : F \ D ⊆ insert ∅ (E.image (fun x => ({x} : Finset ι))) := by
    intro e he
    have ef := (mem_sdiff.mp he).1
    have ed := (mem_sdiff.mp he).2
    have lt : e.card ≤ 1 := by
      have := small e ef
      have ee : ¬e.card = 2 := fun h => ed (mem_filter.mpr ⟨ef,h⟩)
      omega
    by_cases hz : e = ∅
    · simp [hz]
    have one : e.card = 1 := by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hz); omega
    obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp one
    obtain ⟨v,hv,hvE⟩ := meet {x} E ef hE (by simp [ne])
    exact mem_insert_of_mem (mem_image.mpr ⟨v,hvE,by rw [mem_singleton.mp hv]⟩)
  have rem : (F \ D).card ≤ 3 := by
    have h₁ := card_le_card part
    have h₂ := card_insert_le (∅ : Finset ι) (E.image fun x => ({x} : Finset ι))
    have h₃ : (E.image fun x => ({x} : Finset ι)).card ≤ E.card := card_image_le
    omega
  have dsub : D ⊆ F := filter_subset _ _
  have hD : 4 ≤ D.card := by have := card_sdiff_of_subset dsub; omega
  obtain ⟨c,hc⟩ := intersecting_pairs_have_center D hD double (fun e he f hf =>
    meet e f (dsub he) (dsub hf) (by rw [double e he, double f hf]; decide))
  refine ⟨c, fun e he => ?_⟩
  by_cases hce : c ∈ e
  · rw [if_pos hce, card_erase_of_mem hce]
    have := small e he
    omega
  rw [if_neg hce, card_insert_of_notMem hce]
  suffices hzero : e = ∅ by simp [hzero]
  by_contra hz
  obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr hz
  have hne : x ≠ c := fun ex => hce (ex ▸ hx)
  have hone : e.card = 1 := by
    have hpos := Finset.card_pos.mpr ⟨x,hx⟩
    have hh := small e he
    have hh' : e.card ≠ 2 := fun ed => hce (hc e (mem_filter.mpr ⟨he,ed⟩))
    omega
  have ex : e = {x} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx)
    (by simp [hone])).symm
  have dsmall : D ⊆ {({c,x} : Finset ι)} := by
    intro f hf
    have fc := hc f hf
    obtain ⟨v,hv,hvf⟩ := meet e f he (dsub hf) (by rw [hone, double f hf]; decide)
    have vx : v = x := by simpa only [ex, mem_singleton] using hv
    have fx : x ∈ f := vx ▸ hvf
    have efx : ({c,x} : Finset ι) = f := Finset.eq_of_subset_of_card_le
      (insert_subset fc (singleton_subset_iff.mpr fx)) (by simp [double f hf, hne.symm])
    exact mem_singleton.mpr efx.symm
  have := card_le_card dsmall
  simp at this
  omega

end Kraeuter

end

section

open Finset Matrix
open scoped BigOperators

namespace Kraeuter

theorem permanent_row {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (i : Fin (n+1)) :
    A.permanent = ∑ j, A i j * (A.submatrix i.succAbove j.succAbove).permanent := by
  rw [← Matrix.permanent_permute_cols i.cycleRange.symm A, permanent_first_row]
  simp only [Matrix.submatrix_apply, id_eq, Fin.cycleRange_symm_zero]
  apply sum_congr rfl
  intro j _
  congr 2
  ext a b
  simp [Matrix.submatrix, Fin.cycleRange_symm_succ]

abbrev Cell (n : ℕ) := Fin n × Fin n

def Matches {n : ℕ} (s : Finset (Cell n)) : Prop :=
  Set.InjOn Prod.fst (s : Set (Cell n)) ∧ Set.InjOn Prod.snd (s : Set (Cell n))

def marked {n : ℕ} (s : Finset (Cell n)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if (i,j) ∈ s then -1 else 1

def omitCell {n : ℕ} (p : Cell (n+1)) : Cell n ↪ Cell (n+1) where
  toFun x := (p.1.succAbove x.1, p.2.succAbove x.2)
  inj' _ _ eq := Prod.ext (Fin.succAbove_right_injective (p := p.1) (congrArg Prod.fst eq))
    (Fin.succAbove_right_injective (p := p.2) (congrArg Prod.snd eq))

noncomputable def cut {n : ℕ} (p : Cell (n+1)) (s : Finset (Cell (n+1))) : Finset (Cell n) :=
  s.preimage (omitCell p) (omitCell p).injective.injOn

@[simp] theorem mem_cut {n : ℕ} (p : Cell (n+1)) (s : Finset (Cell (n+1))) (x : Cell n) :
    x ∈ cut p s ↔ omitCell p x ∈ s := Finset.mem_preimage

theorem matches_cut {n : ℕ} {s : Finset (Cell (n+1))} (hs : Matches s) (p : Cell (n+1)) :
    Matches (cut p s) := by
  constructor
  · intro x hx y hy e
    apply (omitCell p).injective
    exact hs.1 ((mem_cut ..).mp hx) ((mem_cut ..).mp hy) (congrArg p.1.succAbove e)
  · intro x hx y hy e
    apply (omitCell p).injective
    exact hs.2 ((mem_cut ..).mp hx) ((mem_cut ..).mp hy) (congrArg p.2.succAbove e)

theorem cut_card {n : ℕ} {s : Finset (Cell (n+1))} (hs : Matches s) {p : Cell (n+1)}
    (hp : p ∈ s) : (cut p s).card = (s.erase p).card := by
  classical
  rw [cut, Finset.card_preimage]
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hx, y, rfl⟩
    exact ⟨fun e => Fin.succAbove_ne p.1 y.1 (congrArg Prod.fst e), hx⟩
  · rintro ⟨hne,hx⟩
    have hrow : x.1 ≠ p.1 := fun er => hne (hs.1 hx hp er)
    have hcol : x.2 ≠ p.2 := fun ec => hne (hs.2 hx hp ec)
    obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq hrow
    obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq hcol
    exact ⟨hx, (a,b), Prod.ext ha hb⟩

theorem minor_marked {n : ℕ} (s : Finset (Cell (n+1))) (p : Cell (n+1)) :
    (marked s).submatrix p.1.succAbove p.2.succAbove = marked (cut p s) := by
  ext i j
  simp [marked, Matrix.submatrix_apply, omitCell] <;> rfl

theorem permanent_erase {n : ℕ} {s : Finset (Cell (n+1))} {p : Cell (n+1)} (hp : p ∈ s) :
    (marked s).permanent = (marked (s.erase p)).permanent - 2*(marked (cut p s)).permanent := by
  classical
  have same (j : Fin (n+1)) :
      (marked (s.erase p)).submatrix p.1.succAbove j.succAbove =
      (marked s).submatrix p.1.succAbove j.succAbove := by
    ext a b
    have ne : (p.1.succAbove a, j.succAbove b) ≠ p :=
      fun e => Fin.succAbove_ne p.1 a (congrArg Prod.fst e)
    simp [marked, Matrix.submatrix_apply, ne]
  have diff : (marked (s.erase p)).permanent - (marked s).permanent =
      2*(marked (cut p s)).permanent := by
    rw [permanent_row _ p.1, permanent_row (marked s) p.1, ← sum_sub_distrib]
    calc
      _ = ∑ j, if j = p.2 then 2*(marked (cut p s)).permanent else 0 := by
        apply sum_congr rfl
        intro j _
        rw [same]
        by_cases eq : j = p.2
        · subst j
          rw [minor_marked s p]
          simp [marked, hp]
          ring
        · have ne : (p.1,j) ≠ p := fun e => eq (congrArg Prod.snd e)
          simp [marked, eq, ne]
      _ = _ := by simp
  omega

theorem permanent_marked {n : ℕ} (s : Finset (Cell n)) (hs : Matches s) :
    (marked s).permanent = P n s.card := by
  classical
  generalize hk : s.card = k
  induction k generalizing n with
  | zero =>
    have eq := Finset.card_eq_zero.mp hk
    subst s
    simp [marked, Matrix.permanent, Fintype.card_perm]
  | succ k ih =>
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    cases n with
    | zero => exact Fin.elim0 p.1
    | succ n =>
      have herase : (s.erase p).card = k := by rw [Finset.card_erase_of_mem hp, hk]; rfl
      have matches_erase : Matches (s.erase p) :=
        ⟨hs.1.mono (Finset.erase_subset _ _), hs.2.mono (Finset.erase_subset _ _)⟩
      rw [permanent_erase hp, ih _ matches_erase herase,
        ih _ (matches_cut hs p) ((cut_card hs hp).trans herase), P_step]

end Kraeuter

end

section

open Matrix Finset
open scoped BigOperators

namespace Kraeuter

def block {n : ℕ} (r c : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => entry (r i) (c j)

def coded {w : ℕ} (r : Fin w → ℕ) := block (Fin.cons 0 r) Fin.val

def mask {w : ℕ} (v : Fin w → ℤ) :=
  (BitVec.ofBoolListLE (List.ofFn fun j => decide (v j = -1))).toNat

theorem mask_lt {w : ℕ} (v : Fin w → ℤ) : mask v < 2^w := by
  simpa [mask] using (BitVec.ofBoolListLE (List.ofFn fun j => decide (v j = -1))).isLt

theorem entry_mask {w : ℕ} (v : Fin w → ℤ) (hs : ∀ j, Sign (v j)) (j : Fin w) :
    entry (mask v) (j.val+1) = v j := by
  rw [entry, mask, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE]
  have bit : (List.ofFn fun k => decide (v k = -1)).getD j.val false = decide (v j = -1) := by
    simp [List.getD, j.isLt]
  rw [bit]
  rcases hs j with h|h <;> simp [h]

theorem sorted_form {w : ℕ} (A : Matrix (Fin (w+1)) (Fin (w+1)) ℤ) (hs : Signed A) :
    ∃ r : Fin w → ℕ, Monotone r ∧ (∀ i, r i < 2^w) ∧
      rk (coded r) = rk A ∧ |(coded r).permanent| = |A.permanent| := by
  let row (i : Fin (w+1)) := A i 0*A 0 0
  let col (j : Fin (w+1)) := A 0 j
  have hr (i) : Sign (row i) := (hs i 0).mul (hs 0 0)
  have hc (j) : Sign (col j) := hs 0 j
  let B := scale A row col
  have b0 (j) : B 0 j = 1 := by
    change (A 0 0 * A 0 0) * A 0 j * A 0 j = 1
    rw [(hs 0 0).sq, one_mul, (hs 0 j).sq]
  have b1 (i) : B i 0 = 1 := by
    change A i 0 * A 0 0 * A i 0 * A 0 0 = 1
    calc
      _ = (A i 0 * A i 0) * (A 0 0 * A 0 0) := by ring
      _ = _ := by rw [(hs i 0).sq, (hs 0 0).sq, one_mul]
  let v (i : Fin w) := mask fun j : Fin w => B i.succ j.succ
  let e := Tuple.sort v
  let f : Equiv.Perm (Fin (w+1)) := Equiv.Perm.decomposeFin.symm (0,e)
  refine ⟨v ∘ e, Tuple.monotone_sort v, fun i => mask_lt _, ?_, ?_⟩
  all_goals
    have eq : coded (v ∘ e) = B.submatrix f (Equiv.refl _) := by
      ext i j
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j <;> simp [coded, block, entry, f, b0]
      · refine Fin.cases ?_ (fun j => ?_) j
        · simp [coded, block, entry, f, b1]
        · change entry (v (e i)) (j.val+1) = B (f i.succ) j.succ
          simpa [f, v] using entry_mask (fun k : Fin w => B (e i).succ k.succ)
            (fun k => hs.scale hr hc _ _) j
    rw [eq]
  · exact (rk_reorder B f _).trans (rk_scale A hr hc)
  · rw [permanent_reorder, abs_permanent_scale A hr hc]

end Kraeuter

end

section

open Finset Matrix
open scoped BigOperators

namespace Kraeuter

theorem twice_permanent {n : ℕ} (A : Matrix (Fin (n+2)) (Fin (n+2)) ℤ) :
    2*A.permanent = ∑ p : ColumnPair n,
      (A 0 p.1 * A 1 (other p) + A 0 (other p)* A 1 p.1)*(twoMinor A p).permanent := by
  rw [permanent_first_two_rows, mul_sum, sum_over_pairs]
  apply sum_congr rfl
  intro p _
  have swapfst (u : ColumnPair n) : (swapPair u).1 = other u := rfl
  simp only [swapfst, other_swap, twoMinor, skipPair_swap]
  ring

theorem signed_pair_sum {n : ℕ} (a : Fin (n+2) → ℤ) (ha : ∀ i, Sign (a i)) :
    (∑ p : ColumnPair n, (1+a p.1 * a (other p))) =
      (n:ℤ)*((n:ℤ)+2) + (∑ i, a i)^2 := by
  let S := ∑ i, a i
  have row (i : Fin (n+2)) :
      (∑ j : Fin (n+1), (1+a i*a (i.succAbove j))) = (n:ℤ) + a i*S := by
    have split := Fin.sum_univ_succAbove (fun j : Fin (n+2) => 1+a i*a j) i
    have all : (∑ j : Fin (n+2), (1+a i*a j)) = ((n:ℤ)+2)+a i*S := by
      rw [sum_add_distrib, ← mul_sum]
      simp [S]
    rw [all, (ha i).sq] at split
    omega
  rw [← univ_product_univ, sum_product]
  change (∑ i, ∑ j, (1+a i*a (i.succAbove j))) = _
  simp_rw [row]
  rw [sum_add_distrib, ← sum_mul]
  simp [S, pow_two, mul_comm]

theorem balanced_rows_bound (q : ℕ) (A : Matrix (Fin (q+7)) (Fin (q+7)) ℤ)
    (first : ∀ j, A 0 j = 1) (second : ∀ j, Sign (A 1 j))
    (balance : |∑ j, A 1 j| ≤ (q:ℤ)+1)
    (B : ℤ) (hB : 0 ≤ B) (minors : ∀ p : ColumnPair (q+5), |(twoMinor A p).permanent| ≤ B) :
    |A.permanent| ≤ ((q:ℤ)^2 + 7*q+18)*B := by
  let a := A 1
  have weight (i j : Fin (q+7)) : |a i+a j| = 1+a i*a j := by
    rcases second i with hi|hi <;> rcases second j with hj|hj <;> simp [a,hi,hj]
  have ordered := twice_permanent (n := q+5) A
  simp only [first, one_mul] at ordered
  have bound : 2*|A.permanent| ≤
      (∑ p : ColumnPair (q+5), (1+a p.1*a (other p)))*B := by
    calc
      2*|A.permanent| = |2*A.permanent| := by rw [abs_mul]; rfl
      _ ≤ ∑ p : ColumnPair (q+5), |(a (other p)+a p.1)*(twoMinor A p).permanent| := by
        rw [ordered]
        exact Finset.abs_sum_le_sum_abs ..
      _ ≤ _ := by
        rw [sum_mul]
        apply sum_le_sum
        intro p _
        rw [abs_mul, add_comm (a (other p)), weight]
        apply mul_le_mul_of_nonneg_left (minors p)
        rw [← weight]
        exact abs_nonneg _
  rw [signed_pair_sum a second] at bound
  have low := (abs_le.mp balance).1
  have high := (abs_le.mp balance).2
  change -((q:ℤ)+1) ≤ ∑ i, a i at low
  change (∑ i, a i) ≤ (q:ℤ)+1 at high
  have bound_factor : ((q+5:ℕ):ℤ)*(((q+5:ℕ):ℤ)+2)+(∑ i, a i)^2 ≤ 2*((q:ℤ)^2+7*q+18) := by
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr high) (show 0 ≤ ((q:ℤ)+1)+(∑ i, a i) by omega)]
  linarith [mul_le_mul_of_nonneg_right bound_factor hB]

def negSupport {ι : Type*} [Fintype ι] (v : ι → ℤ) := univ.filter fun i => v i = -1

theorem sign_sum {ι : Type*} [Fintype ι] (v : ι → ℤ) (hs : ∀ i, Sign (v i)) :
    (∑ i, v i) = (Fintype.card ι : ℤ) - 2*(negSupport v).card := by
  classical
  have e (i : ι) : v i = 1 - 2*(if v i = -1 then (1:ℤ) else 0) := by
    rcases hs i with h|h <;> simp [h]
  calc
    _ = ∑ i, (1-2*(if v i = -1 then (1:ℤ) else 0)) := sum_congr rfl (fun i _ => e i)
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, ← sum_filter]
      simp [negSupport]

end Kraeuter

end

section

open Matrix Finset
open scoped BigOperators Matrix

namespace Kraeuter

theorem ev1_eq (u : ℕ) :
    (block ![0] ![u]).permanent = ev1 u := by
  rw [Matrix.permanent_unique] <;> rfl

theorem ev2_eq (a u v : ℕ) :
    (block ![0, a] ![u, v]).permanent = ev2 a u v := by
  have d0 : (block ![0, a] ![u, v]).submatrix (Fin.last 1).succAbove ((0 : Fin 2)).succAbove =
      block ![0] ![v] := by
    ext k l
    fin_cases k <;> fin_cases l <;> rfl
  have d1 : (block ![0, a] ![u, v]).submatrix (Fin.last 1).succAbove ((0 : Fin 1).succ).succAbove =
      block ![0] ![u] := by
    ext k l
    fin_cases k <;> fin_cases l <;> rfl
  rw [permanent_row _ (Fin.last 1)]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change entry a u * _ + (entry a v * _) = _
  rw [d0, ev1_eq, d1, ev1_eq] <;> unfold ev2 <;> ring

theorem ev3_eq (a b u v w : ℕ) :
    (block ![0, a, b] ![u, v, w]).permanent = ev3 a b u v w := by
  have d0 : (block ![0, a, b] ![u, v, w]).submatrix (Fin.last 2).succAbove ((0 : Fin 3)).succAbove =
      block ![0, a] ![v, w] := by
    ext k l
    fin_cases k <;> fin_cases l <;> rfl
  have d1 : (block ![0, a, b] ![u, v, w]).submatrix (Fin.last 2).succAbove ((0 : Fin 2).succ).succAbove =
      block ![0, a] ![u, w] := by
    ext k l
    fin_cases k <;> fin_cases l <;> rfl
  have d2 : (block ![0, a, b] ![u, v, w]).submatrix (Fin.last 2).succAbove ((0 : Fin 1).succ.succ).succAbove =
      block ![0, a] ![u, v] := by
    ext k l
    fin_cases k <;> fin_cases l <;> rfl
  rw [permanent_row _ (Fin.last 2)]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change entry b u * _ + (entry b v * _ + (entry b w * _)) = _
  rw [d0, ev2_eq, d1, ev2_eq, d2, ev2_eq] <;> unfold ev3 <;> ring

theorem ev4_eq (a b c u v w x : ℕ) :
    (block ![0, a, b, c] ![u, v, w, x]).permanent = ev4 a b c u v w x := by
  have d0 : (block ![0, a, b, c] ![u, v, w, x]).submatrix (Fin.last 3).succAbove ((0 : Fin 4)).succAbove =
      block ![0, a, b] ![v, w, x] := by
    ext k l
    fin_cases k <;> fin_cases l <;> rfl
  have d1 : (block ![0, a, b, c] ![u, v, w, x]).submatrix (Fin.last 3).succAbove ((0 : Fin 3).succ).succAbove =
      block ![0, a, b] ![u, w, x] := by
    ext k l
    fin_cases k <;> fin_cases l <;> rfl
  have d2 : (block ![0, a, b, c] ![u, v, w, x]).submatrix (Fin.last 3).succAbove ((0 : Fin 2).succ.succ).succAbove =
      block ![0, a, b] ![u, v, x] := by
    ext k l
    fin_cases k <;> fin_cases l <;> rfl
  have d3 : (block ![0, a, b, c] ![u, v, w, x]).submatrix (Fin.last 3).succAbove ((0 : Fin 1).succ.succ.succ).succAbove =
      block ![0, a, b] ![u, v, w] := by
    ext k l
    fin_cases k <;> fin_cases l <;> rfl
  rw [permanent_row _ (Fin.last 3)]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change entry c u * _ + (entry c v * _ + (entry c w * _ + (entry c x * _))) = _
  rw [d0, ev3_eq, d1, ev3_eq, d2, ev3_eq, d3, ev3_eq] <;> unfold ev4 <;> ring

theorem ev5_eq (a b c d u v w x y : ℕ) :
    (block ![0, a, b, c, d] ![u, v, w, x, y]).permanent = ev5 a b c d u v w x y := by
  have d0 : (block ![0, a, b, c, d] ![u, v, w, x, y]).submatrix (Fin.last 4).succAbove ((0 : Fin 5)).succAbove =
      block ![0, a, b, c] ![v, w, x, y] := by
    ext k l
    fin_cases k <;> fin_cases l <;> rfl
  have d1 : (block ![0, a, b, c, d] ![u, v, w, x, y]).submatrix (Fin.last 4).succAbove ((0 : Fin 4).succ).succAbove =
      block ![0, a, b, c] ![u, w, x, y] := by
    ext k l
    fin_cases k <;> fin_cases l <;> rfl
  have d2 : (block ![0, a, b, c, d] ![u, v, w, x, y]).submatrix (Fin.last 4).succAbove ((0 : Fin 3).succ.succ).succAbove =
      block ![0, a, b, c] ![u, v, x, y] := by
    ext k l
    fin_cases k <;> fin_cases l <;> rfl
  have d3 : (block ![0, a, b, c, d] ![u, v, w, x, y]).submatrix (Fin.last 4).succAbove ((0 : Fin 2).succ.succ.succ).succAbove =
      block ![0, a, b, c] ![u, v, w, y] := by
    ext k l
    fin_cases k <;> fin_cases l <;> rfl
  have d4 : (block ![0, a, b, c, d] ![u, v, w, x, y]).submatrix (Fin.last 4).succAbove ((0 : Fin 1).succ.succ.succ.succ).succAbove =
      block ![0, a, b, c] ![u, v, w, x] := by
    ext k l
    fin_cases k <;> fin_cases l <;> rfl
  rw [permanent_row _ (Fin.last 4)]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change entry d u * _ + (entry d v * _ + (entry d w * _ + (entry d x * _ + (entry d y * _)))) = _
  rw [d0, ev4_eq, d1, ev4_eq, d2, ev4_eq, d3, ev4_eq, d4, ev4_eq] <;> unfold ev5 <;> ring

theorem ev6_eq (a b c d e u v w x y z : ℕ) :
    (block ![0, a, b, c, d, e] ![u, v, w, x, y, z]).permanent = ev6 a b c d e u v w x y z := by
  have d0 : (block ![0, a, b, c, d, e] ![u, v, w, x, y, z]).submatrix (Fin.last 5).succAbove ((0 : Fin 6)).succAbove =
      block ![0, a, b, c, d] ![v, w, x, y, z] := by
    ext k l
    fin_cases k <;> fin_cases l <;> rfl
  have d1 : (block ![0, a, b, c, d, e] ![u, v, w, x, y, z]).submatrix (Fin.last 5).succAbove ((0 : Fin 5).succ).succAbove =
      block ![0, a, b, c, d] ![u, w, x, y, z] := by
    ext k l
    fin_cases k <;> fin_cases l <;> rfl
  have d2 : (block ![0, a, b, c, d, e] ![u, v, w, x, y, z]).submatrix (Fin.last 5).succAbove ((0 : Fin 4).succ.succ).succAbove =
      block ![0, a, b, c, d] ![u, v, x, y, z] := by
    ext k l
    fin_cases k <;> fin_cases l <;> rfl
  have d3 : (block ![0, a, b, c, d, e] ![u, v, w, x, y, z]).submatrix (Fin.last 5).succAbove ((0 : Fin 3).succ.succ.succ).succAbove =
      block ![0, a, b, c, d] ![u, v, w, y, z] := by
    ext k l
    fin_cases k <;> fin_cases l <;> rfl
  have d4 : (block ![0, a, b, c, d, e] ![u, v, w, x, y, z]).submatrix (Fin.last 5).succAbove ((0 : Fin 2).succ.succ.succ.succ).succAbove =
      block ![0, a, b, c, d] ![u, v, w, x, z] := by
    ext k l
    fin_cases k <;> fin_cases l <;> rfl
  have d5 : (block ![0, a, b, c, d, e] ![u, v, w, x, y, z]).submatrix (Fin.last 5).succAbove ((0 : Fin 1).succ.succ.succ.succ.succ).succAbove =
      block ![0, a, b, c, d] ![u, v, w, x, y] := by
    ext k l
    fin_cases k <;> fin_cases l <;> rfl
  rw [permanent_row _ (Fin.last 5)]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change entry e u * _ + (entry e v * _ + (entry e w * _ + (entry e x * _ + (entry e y * _ + (entry e z * _))))) = _
  rw [d0, ev5_eq, d1, ev5_eq, d2, ev5_eq, d3, ev5_eq, d4, ev5_eq, d5, ev5_eq] <;> unfold ev6 <;> ring

end Kraeuter

end

section

open Matrix Finset
open scoped BigOperators

namespace Kraeuter

def corr {ι : Type*} [Fintype ι] (A : Matrix ι ι ℤ) (i k : ι) := ∑ j, A i j * A k j

theorem abs_corr_scale {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℤ) {r c : ι → ℤ} (hr : ∀ i, Sign (r i)) (hc : ∀ j, Sign (c j)) (i k : ι) :
    |corr (scale A r c) i k| = |corr A i k| := by
  have eq : corr (scale A r c) i k = (r i*r k)*corr A i k := by
    unfold corr
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    change (r i * A i j * c j)*(r k * A k j * c j) = _
    calc
      _ = (c j*c j)*((r i*r k)*(A i j*A k j)) := by ring
      _ = _ := by rw [(hc j).sq, one_mul]
  rw [eq, abs_mul, ((hr i).mul (hr k)).abs_eq, one_mul]

theorem support_injective {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hs : Signed A) (full : rk A = n) :
    Function.Injective (fun i => negSupport (A i)) := by
  intro i k eq
  apply row_injective full
  funext j
  have mem : A i j = -1 ↔ A k j = -1 := by
    exact (by simpa [negSupport] using Finset.ext_iff.mp eq j)
  change A i j = A k j
  rcases hs i j with hi|hi <;> rcases hs k j with hk|hk <;> omega

theorem corr_disjoint {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hs : Signed A) (i k : Fin n)
    (hd : Disjoint (negSupport (A i)) (negSupport (A k))) :
    corr A i k = (n:ℤ) - 2*((negSupport (A i)).card+(negSupport (A k)).card) := by
  have eq : negSupport (fun j => A i j * A k j) = negSupport (A i) ∪ negSupport (A k) := by
    ext j
    have excl : ¬(A i j = -1 ∧ A k j = -1) := by
      rintro ⟨hi,hk⟩
      exact Finset.disjoint_left.mp hd (by simp [negSupport,hi] : j ∈ _) (by simp [negSupport,hk])
    rcases hs i j with h|h <;> rcases hs k j with g|g <;> simp_all [negSupport]
  rw [corr, sign_sum _ (fun j => (hs i j).mul (hs k j)), eq, card_union_of_disjoint hd,
    Fintype.card_fin, Nat.cast_add]

/-- If every row pair has large absolute correlation, normalize one reference
row and orient all rows toward it. Their small negative supports form a star. -/
theorem near_normal_form (q : ℕ) (A : Matrix (Fin (q+7)) (Fin (q+7)) ℤ)
    (hs : Signed A) (full : rk A = q+7) (near : ∀ i k, (q:ℤ)+1 < |corr A i k|) :
    ∃ B : Matrix (Fin (q+7)) (Fin (q+7)) ℤ, Signed B ∧ rk B = q+7 ∧
      |B.permanent| = |A.permanent| ∧ ∀ i, (negSupport (B i)).card ≤ 1 := by
  classical
  let one : Fin (q+7) → ℤ := fun _ => 1
  have ho : ∀ i, Sign (one i) := fun _ => Or.inl rfl
  let M := scale A one (A 0)
  have hm : Signed M := hs.scale ho (hs 0)
  have hm0 (j) : M 0 j = 1 := by simpa [M,scale,one] using (hs 0 j).sq
  let orient (i : Fin (q+7)) : ℤ := if (∑ j, M i j) < 0 then -1 else 1
  have hor (i) : Sign (orient i) := by dsimp [orient]; split <;> simp [Sign]
  let B := scale M orient one
  have hb : Signed B := hm.scale hor ho
  have rb : rk B = q+7 := (rk_scale M hor ho).trans ((rk_scale A ho (hs 0)).trans full)
  have pb : |B.permanent| = |A.permanent| :=
    (abs_permanent_scale M hor ho).trans (abs_permanent_scale A ho (hs 0))
  have large (i k) : (q:ℤ)+1 < |corr B i k| := by
    rw [abs_corr_scale M hor ho, abs_corr_scale A ho (hs 0)]
    exact near i k
  have sumM0 : 0 ≤ ∑ j, M 0 j := sum_nonneg fun j _ => by rw [hm0]; decide
  have hb0 (j) : B 0 j = 1 := by
    change (if (∑ t, M 0 t) < 0 then -1 else 1)*M 0 j*1 = 1
    rw [if_neg (not_lt.mpr sumM0),hm0 j]; decide
  have sumNonneg (i) : 0 ≤ ∑ j, B i j := by
    change 0 ≤ ∑ j, orient i * M i j * 1
    simp only [mul_one, ← mul_sum]
    by_cases neg : (∑ j, M i j) < 0 <;> simp [orient, neg] <;> omega
  let S (i : Fin (q+7)) := negSupport (B i)
  have small (i) : (S i).card ≤ 2 := by
    have h := large 0 i
    have eq : corr B 0 i = ∑ j, B i j := by simp [corr, hb0]
    rw [eq, abs_of_nonneg (sumNonneg i), sign_sum _ (hb i), Fintype.card_fin] at h
    change (negSupport (B i)).card ≤ 2
    push_cast at h
    omega
  have sep (i k) (dis : Disjoint (S i) (S k)) : (S i).card + (S k).card ≤ 2 := by
    have h := large i k
    rw [corr_disjoint hb i k dis] at h
    change (q:ℤ)+1 < |(↑(q+7:ℕ):ℤ)-2*((S i).card+(S k).card)| at h
    push_cast at h
    have h₁ := small i
    have h₂ := small k
    rcases lt_abs.mp h with h|h <;> omega
  let F := univ.image S
  have inj : Function.Injective S := support_injective hb rb
  have sz : F.card = q+7 := by simp [F, card_image_of_injective _ inj]
  obtain all | ⟨c,hc⟩ := small_support_family F (by omega)
    (by rintro e he; obtain ⟨i,_,rfl⟩ := mem_image.mp he; exact small i)
    (by rintro e he f hf hd; obtain ⟨i,_,rfl⟩ := mem_image.mp he
        obtain ⟨k,_,rfl⟩ := mem_image.mp hf; exact sep i k hd)
  · exact ⟨B,hb,rb,pb,fun i => all _ (mem_image_of_mem _ (mem_univ i))⟩
  let col (j : Fin (q+7)) : ℤ := if j = c then -1 else 1
  have hcol (j) : Sign (col j) := by dsimp [col]; split <;> simp [Sign]
  let C := scale B one col
  refine ⟨C,hb.scale ho hcol,(rk_scale B ho hcol).trans rb,(abs_permanent_scale B ho hcol).trans pb,?_⟩
  intro i
  have h := hc (S i) (mem_image_of_mem _ (mem_univ i))
  have sup : negSupport (C i) = if c ∈ S i then (S i).erase c else insert c (S i) := by
    ext j
    by_cases hj : j=c
    · subst j
      rcases hb i c with h|h <;> simp [S,C,col,one,scale,negSupport,h]
    · by_cases hc' : B i c = -1 <;> simp [S,C,col,one,scale,negSupport,hj,hc']
  rw [sup]
  split <;> rename_i hmem <;> simpa [hmem] using h

end Kraeuter

end

section

open Matrix Finset
open scoped BigOperators

namespace Kraeuter

def RankBound (n : ℕ) : Prop := ∀ A : Matrix (Fin n) (Fin n) ℤ, Signed A →
  |A.permanent| ≤ P n (rk A - 1)

theorem singular_induction (n : ℕ) (hn : 5 ≤ n) (smaller : RankBound n)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (hs : Signed A) (sing : rk A < n+1) :
    |A.permanent| ≤ P (n+1) (rk A - 1) := by
  classical
  by_cases low : rk A ≤ 1
  · rw [show rk A - 1 = 0 by omega, P_zero]
    exact abs_permanent_le_factorial A hs
  obtain ⟨t,hr⟩ : ∃ t, rk A = t+2 := ⟨rk A-2, by omega⟩
  rw [hr, show t+2-1=t+1 by omega, P_unmarked _ _ (by omega)]
  let Q := toQ A
  have nzrow (i : Fin (n+1)) : Q.row i ≠ 0 := by
    intro h
    have zero : (A i 0 : ℚ) = 0 := congrFun h 0
    exact (hs i 0).ne_zero (by exact_mod_cast zero)
  obtain ⟨i,hi⟩ := exists_rank_preserving_row Q nzrow sing
  let B := dropRow Q i
  have hB : B.rank = t+2 := hi.trans hr
  have nzcol (j : Fin (n+1)) : B.col j ≠ 0 := by
    let r : Fin n := ⟨0, by omega⟩
    intro h
    have zero : (A (i.succAbove r) j : ℚ) = 0 := congrFun h r
    exact (hs _ _).ne_zero (by exact_mod_cast zero)
  let minor (j : Fin (n+1)) := A.submatrix i.succAbove j.succAbove
  let bad := univ.filter fun j => (dropCol B j).rank < B.rank
  have count : bad.card ≤ t+1 := by
    have c := rank_losing_columns_lt B nzcol (by omega)
    have e : (bad : Set (Fin (n+1))) = {j | (dropCol B j).rank < B.rank} := by
      ext j
      simp [bad]
    rw [← e, Set.ncard_coe_finset, hB] at c
    omega
  let x := P n t
  let y := P n (t+1)
  have hxy : y ≤ x := P_antitone _ _ _ hn (by omega) (by omega)
  have term (j : Fin (n+1)) :
      |A i j*(minor j).permanent| ≤ y + (if j ∈ bad then x-y else 0) := by
    rw [abs_mul, (hs i j).abs_eq, one_mul]
    have m := smaller (minor j) (fun a b => hs _ _)
    have me : rk (minor j) = (dropCol B j).rank := rfl
    have high := B.rank_submatrix_le id j.succAbove
    have lo := rank_le_delete_col_add_one B j
    change (dropCol B j).rank ≤ B.rank at high
    by_cases hj : j ∈ bad
    · have hj' : (dropCol B j).rank < B.rank := (mem_filter.mp hj).2
      have mr : rk (minor j) - 1 = t := by omega
      rw [mr] at m
      simpa only [if_pos hj, add_sub_cancel] using (show |(minor j).permanent| ≤ y+(x-y) by omega)
    · have hj' : ¬ (dropCol B j).rank < B.rank := fun hh => hj (mem_filter.mpr ⟨mem_univ _,hh⟩)
      have mr : rk (minor j) - 1 = t+1 := by omega
      simpa only [mr, if_neg hj, add_zero] using m
  have expansion : |A.permanent| ≤ ((n:ℤ)+1)*y + (bad.card:ℤ)*(x-y) := by
    rw [permanent_row A i]
    calc
      _ ≤ _ := Finset.abs_sum_le_sum_abs ..
      _ ≤ _ := sum_le_sum fun j _ => term j
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter]
        simp <;> ring
  have bound := mul_le_mul_of_nonneg_right (show (bad.card:ℤ) ≤ (t:ℤ)+1 by exact_mod_cast count)
    (sub_nonneg.mpr hxy)
  change |A.permanent| ≤ _*x+_*y
  push_cast
  linear_combination (norm := linarith) expansion + bound

end Kraeuter

end

section

open Finset Matrix
open scoped BigOperators

namespace Kraeuter

theorem one_per_row_bound (n : ℕ) (hn : 5 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ)
    (hs : Signed A) (full : rk A = n) (one : ∀ i, (negSupport (A i)).card ≤ 1) :
    |A.permanent| ≤ P n (n-1) := by
  classical
  let s : Finset (Cell n) := univ.filter fun p => A p.1 p.2 = -1
  have hmem (p : Cell n) : p ∈ s ↔ p.2 ∈ negSupport (A p.1) := by simp [s,negSupport]
  have areMarked : A = marked s := by
    ext i j
    rcases hs i j with h|h <;> simp [s,marked,h]
  have supp_eq {i : Fin n} {j : Fin n} (hj : j ∈ negSupport (A i)) :
      negSupport (A i) = {j} := by
    exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hj) (by simpa using one i)).symm
  have matchS : Matches s := by
    constructor
    · rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl e
      change i = k at e
      subst k
      exact Prod.ext rfl ((card_le_one_iff.mp (one i)) ((hmem _).mp hij) ((hmem _).mp hkl))
    · rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl e
      change j = l at e
      subst l
      have same := (supp_eq ((hmem _).mp hij)).trans (supp_eq ((hmem _).mp hkl)).symm
      exact Prod.ext ((support_injective hs full) same) rfl
  let rows := s.image Prod.fst
  have rc : rows.card = s.card := card_image_of_injOn matchS.1
  have memRows (i : Fin n) : i ∈ rows ↔ (negSupport (A i)).Nonempty := by
    constructor
    · rintro hi
      obtain ⟨⟨k,j⟩,hj,rfl⟩ := mem_image.mp hi
      exact ⟨j,(hmem _).mp hj⟩
    · rintro ⟨j,hj⟩
      exact mem_image.mpr ⟨(i,j),(hmem _).mpr hj,rfl⟩
  have miss : rowsᶜ.card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro i k hi hk
    apply support_injective hs full
    have ei : negSupport (A i) = ∅ := not_nonempty_iff_eq_empty.mp
      (fun h => (mem_compl.mp hi) ((memRows i).mpr h))
    have ek : negSupport (A k) = ∅ := not_nonempty_iff_eq_empty.mp
      (fun h => (mem_compl.mp hk) ((memRows k).mpr h))
    exact ei.trans ek.symm
  have sum := card_add_card_compl rows
  rw [Fintype.card_fin, rc] at sum
  rw [areMarked, permanent_marked s matchS, abs_of_pos (positive_P _ (by omega) _ (by omega))]
  exact P_antitone _ _ _ hn (by omega) (by omega)

def diagMarks (m : ℕ) : Finset (Cell (m+1)) :=
  univ.image fun i : Fin m => (i.castSucc,i.castSucc)

theorem diagMarks_card (m : ℕ) : (diagMarks m).card = m := by
  have inj : Function.Injective (fun i : Fin m => (i.castSucc,i.castSucc)) :=
    fun _ _ h => Fin.castSucc_injective _ (congrArg Prod.fst h)
  simp [diagMarks, card_image_of_injective _ inj]

theorem diagMarks_matches (m : ℕ) : Matches (diagMarks m) := by
  have diag (p : Cell (m+1)) (hp : p ∈ diagMarks m) : p.1 = p.2 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    rfl
  constructor
  · exact fun p hp q hq e => Prod.ext e ((diag _ hp).symm.trans (e.trans (diag _ hq)))
  · exact fun p hp q hq e => Prod.ext ((diag _ hp).trans (e.trans (diag _ hq).symm)) e

theorem diagMarks_mem (m : ℕ) (i j : Fin (m+1)) :
    (i,j) ∈ diagMarks m ↔ i = j ∧ i.val+1 < m+1 := by
  constructor
  · intro h
    obtain ⟨k,_,e⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨rfl,by change k.val+1 < m+1; omega⟩
  · rintro ⟨rfl,h⟩
    exact mem_image.mpr ⟨⟨i.val,by omega⟩,mem_univ _,rfl⟩

end Kraeuter

end

section

open Matrix Finset
open scoped BigOperators

namespace Kraeuter

theorem minor_rank_loss {n : ℕ} (A : Matrix (Fin (n+2)) (Fin (n+2)) ℤ) (p : ColumnPair n) :
    rk A ≤ rk (twoMinor A p) + 4 := by
  let R := dropRow (toQ A) 0
  let S := dropRow R 0
  let U := dropCol S p.1
  have h₁ : rk A ≤ R.rank+1 := rank_le_delete_row_add_one (toQ A) 0
  have h₂ : R.rank ≤ S.rank+1 := rank_le_delete_row_add_one R 0
  have h₃ : S.rank ≤ U.rank+1 := rank_le_delete_col_add_one S p.1
  have h₄ := rank_le_delete_col_add_one U p.2
  have eq : rk (twoMinor A p) = (dropCol U p.2).rank := by
    apply congrArg Matrix.rank
    ext i j
    simp [R,S,U,dropCol,dropRow,twoMinor,skipPair,toQ,Matrix.submatrix_apply]
  omega

theorem perm_for_two (q : ℕ) (i k : Fin (q+7)) (ne : i ≠ k) :
    ∃ e : Equiv.Perm (Fin (q+7)), e 0 = i ∧ e 1 = k := by
  let f := Equiv.swap (0 : Fin (q+7)) i
  have f0 : f 0 = i := Equiv.swap_apply_left ..
  have h01 : (0 : Fin (q+7)) ≠ 1 := by intro h; have := congrArg Fin.val h; simp at this
  have n₁ : i ≠ f 1 := by rw [← f0]; exact f.injective.ne h01
  refine ⟨f.trans (Equiv.swap (f 1) k), ?_, ?_⟩
  · change Equiv.swap (f 1) k (f 0) = i
    rw [f0,Equiv.swap_apply_of_ne_of_ne n₁ ne]
  · exact Equiv.swap_apply_left ..

theorem full_order_induction (q : ℕ) (smaller : RankBound (q+5))
    (A : Matrix (Fin (q+7)) (Fin (q+7)) ℤ) (hs : Signed A) (full : rk A = q+7) :
    |A.permanent| ≤ P (q+7) (q+6) := by
  classical
  by_cases pair : ∃ i k, |corr A i k| ≤ (q:ℤ)+1
  · obtain ⟨i,k,hc⟩ := pair
    have distinct : i ≠ k := by
      rintro rfl
      have eq : corr A i i = (q:ℤ)+7 := by simp [corr,fun j => (hs i j).sq]
      rw [eq,abs_of_nonneg (by positivity)] at hc
      omega
    obtain ⟨e,h0,h1⟩ := perm_for_two q i k distinct
    let M := A.submatrix e (Equiv.refl _)
    let one : Fin (q+7) → ℤ := fun _ => 1
    have ho (u) : Sign (one u) := Or.inl rfl
    have hm : Signed M := fun i j => hs _ _
    let B := scale M one (M 0)
    have hb : Signed B := hm.scale ho (hm 0)
    have first (j) : B 0 j = 1 := by simpa [B,one,scale] using (hm 0 j).sq
    have eq : (∑ j, B 1 j) = corr A i k := by
      unfold corr
      apply sum_congr rfl
      intro j _
      simp [B,one,scale,M,h0,h1,mul_comm]
    have pb : |B.permanent| = |A.permanent| := by
      rw [abs_permanent_scale M ho (hm 0), show M.permanent = A.permanent from permanent_reorder A e _]
    have rb : rk B = q+7 := (rk_scale M ho (hm 0)).trans ((rk_reorder A e _).trans full)
    rw [← pb]
    apply le_trans (balanced_rows_bound q B first (hb 1) (by simpa only [eq] using hc)
      _ (positive_P (q+5) (by omega) (q+2) (by omega)).le ?_) (balanced_scalar q)
    intro p
    let C := twoMinor B p
    have rankle : rk C ≤ q+5 := rk_le C
    have loss := minor_rank_loss B p
    change rk B ≤ rk C + 4 at loss
    exact (smaller C (fun i j => hb _ _)).trans (P_antitone _ _ _ (by omega) (by omega) (by omega))
  · push Not at pair
    obtain ⟨B,hB,rb,pb,one⟩ := near_normal_form q A hs full pair
    rw [← pb]
    exact one_per_row_bound _ (by omega) B hB rb one

end Kraeuter

end

section

namespace Kraeuter

set_option maxHeartbeats 0 in
theorem all_check5 (a : ℕ) (ha : a < 16) : check5 a = true := by
  interval_cases a <;> decide +kernel

end Kraeuter

end

section

open Finset Matrix
open scoped BigOperators Matrix

namespace Kraeuter

theorem image_count_le {ι α β : Type*} [Fintype ι] [DecidableEq α] [DecidableEq β]
    [Inhabited α] (f : ι → α) (g : ι → β) (fib : ∀ i j, g i = g j → f i = f j) :
    (univ.image f).card ≤ (univ.image g).card := by
  classical
  let lift (v : β) := if h : ∃ i, g i = v then f (Classical.choose h) else default
  have hl (i) : lift (g i) = f i := by
    let h : ∃ j, g j = g i := ⟨i,rfl⟩
    simp only [lift,dif_pos h]
    exact fib _ _ (Classical.choose_spec h)
  have eq : (univ.image g).image lift = univ.image f := by
    rw [image_image]
    exact Finset.image_congr (fun i _ => hl i)
  rw [← eq]
  exact card_image_le

theorem image5 {α : Type*} [DecidableEq α] (f : Fin 5 → α) :
    univ.image f = [f 0,f 1,f 2,f 3,f 4].toFinset := by
  rw [show (univ : Finset (Fin 5)) = {0,1,2,3,4} by decide]
  simp

theorem image6 {α : Type*} [DecidableEq α] (f : Fin 6 → α) :
    univ.image f = [f 0,f 1,f 2,f 3,f 4,f 5].toFinset := by
  rw [show (univ : Finset (Fin 6)) = {0,1,2,3,4,5} by decide]
  simp

theorem entry_sign (a j : ℕ) : Sign (entry a j) := by
  cases j with
  | zero => exact Or.inl rfl
  | succ j => unfold entry; split <;> simp [Sign]

theorem cap5_eq (k : ℕ) (hk : k ≤ 5) : cap5 k = P 5 (k-1) := by
  interval_cases k <;> decide

abbrev raw5 (a b c d : ℕ) := block ![0,a,b,c,d] ![0,1,2,3,4]
abbrev raw6 (a b c d e : ℕ) := block ![0,a,b,c,d,e] ![0,1,2,3,4,5]

theorem raw5_bound (a b c d : ℕ) (h₁ : a ≤ b) (h₂ : b ≤ c) (h₃ : c ≤ d) (hd : d < 16) :
    |(raw5 a b c d).permanent| ≤ P 5 (rk (raw5 a b c d)-1) := by
  classical
  let R : Fin 5 → ℕ := ![0,a,b,c,d]
  let V : Fin 5 → ℤ × ℤ × ℤ × ℤ := fun j => sig5 a b c d j.val
  let A := raw5 a b c d
  have row : rk A ≤ rows5 a b c d := by
    apply (rk_le_row_count A).trans
    have h := image_count_le A.row R (fun i j e => by funext k; change entry (R i) _ = entry (R j) _; rw [e])
    rw [image5 R] at h
    exact h
  have col : rk A ≤ cols5 a b c d := by
    apply (rk_le_col_count A).trans
    have h := image_count_le A.col V (fun i j e => by
      change sig5 a b c d i.val = sig5 a b c d j.val at e
      simp only [sig5, Prod.mk.injEq] at e
      have labels (k : Fin 5) : (![0,1,2,3,4] : Fin 5 → ℕ) k = k.val := by fin_cases k <;> rfl
      funext t
      change entry (R t) _ = entry (R t) _
      rw [labels,labels]
      fin_cases t <;> simp_all [R])
    rw [image5 V] at h
    exact h
  let k := min (rows5 a b c d) (cols5 a b c d)
  have hk : k ≤ 5 := by
    have h := min_le_left (rows5 a b c d) (cols5 a b c d)
    have hle : rows5 a b c d ≤ [0,a,b,c,d].length := List.toFinset_card_le _
    exact h.trans hle
  have h := all_check5 a (by omega)
  have hb := allFrom_true h h₁ (show b < 16 by omega)
  have hc := allFrom_true hb h₂ (show c < 16 by omega)
  have result := of_decide_eq_true (allFrom_true hc h₃ hd)
  change |ev5 a b c d 0 1 2 3 4| ≤ cap5 k at result
  rw [ev5_eq]
  apply result.trans
  rw [cap5_eq k hk]
  have rk_le_k : rk A ≤ k := le_min row col
  exact P_antitone _ _ _ (by decide) (Nat.sub_le_sub_right rk_le_k 1) (by omega)

theorem small5 : RankBound 5 := by
  intro A hs
  obtain ⟨r,mono,bound,rank,per⟩ := sorted_form (w := 4) A hs
  let B := raw5 (r 0) (r 1) (r 2) (r 3)
  have eq : coded r = B := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [← per, ← rank, eq]
  exact raw5_bound _ _ _ _ (mono (by decide)) (mono (by decide)) (mono (by decide)) (bound 3)

end Kraeuter

end

section

namespace Kraeuter

end Kraeuter

end

section

namespace Kraeuter

end Kraeuter

end

section

namespace Kraeuter

end Kraeuter

end

section

namespace Kraeuter

end Kraeuter

end

section

namespace Kraeuter

set_option maxHeartbeats 0 in
theorem all_check6 (a : ℕ) (lo : 0 < a) (ha : a < 28) : check6 a = true := by
  interval_cases a <;> decide +kernel

end Kraeuter

end

section

open Finset Matrix
open scoped BigOperators Matrix

namespace Kraeuter

theorem cofactor_bound (a b c d e : ℕ) : |ev6 a b c d e 0 1 2 3 4 5| ≤ cof6 a b c d := by
  let t0 := entry e 0 * ev5 a b c d 1 2 3 4 5
  let t1 := entry e 1 * ev5 a b c d 0 2 3 4 5
  let t2 := entry e 2 * ev5 a b c d 0 1 3 4 5
  let t3 := entry e 3 * ev5 a b c d 0 1 2 4 5
  let t4 := entry e 4 * ev5 a b c d 0 1 2 3 5
  let t5 := entry e 5 * ev5 a b c d 0 1 2 3 4
  have h : |t0+t1+t2+t3+t4+t5| ≤ |t0|+|t1|+|t2|+|t3|+|t4|+|t5| := by
    linear_combination abs_add_le (t0) t1 + abs_add_le (t0+t1) t2 + abs_add_le (t0+t1+t2) t3 + abs_add_le (t0+t1+t2+t3) t4 + abs_add_le (t0+t1+t2+t3+t4) t5
  simpa only [ev6,cof6,t0,t1,t2,t3,t4,t5,abs_mul,fun j => (entry_sign e j).abs_eq,one_mul] using h

theorem raw6_bound (a b c d e : ℕ) (lo : 0 < a) (h₁ : a < b) (h₂ : b < c) (h₃ : c < d)
    (h₄ : d < e) (hi : e < 32) (full : rk (raw6 a b c d e) = 6) :
    |(raw6 a b c d e).permanent| ≤ 128 := by
  classical
  let A := raw6 a b c d e
  let V : Fin 6 → ℤ × ℤ × ℤ × ℤ × ℤ := fun j => sig6 a b c d e j.val
  have col : 6 ≤ cols6 a b c d e := by
    rw [← full]
    apply (rk_le_col_count A).trans
    have h := image_count_le A.col V (fun i j eq => by
      change sig6 a b c d e i.val = sig6 a b c d e j.val at eq
      simp only [sig6,Prod.mk.injEq] at eq
      have labels (k : Fin 6) : (![0,1,2,3,4,5] : Fin 6 → ℕ) k = k.val := by fin_cases k <;> rfl
      funext t
      change entry (![0,a,b,c,d,e] t) _ = entry (![0,a,b,c,d,e] t) _
      rw [labels,labels]
      fin_cases t <;> simp_all)
    rw [image6 V] at h
    exact h
  have h := all_check6 a lo (by omega)
  have hb := allFrom_true h h₁ (show b < 29 by omega)
  have hc := allFrom_true hb h₂ (show c < 30 by omega)
  have hd := allFrom_true hc h₃ (show d < 31 by omega)
  rw [ev6_eq]
  rcases Bool.or_eq_true_iff.mp hd with small | exceptions
  · exact (cofactor_bound a b c d e).trans (of_decide_eq_true small)
  · rcases Bool.or_eq_true_iff.mp (allFrom_true exceptions h₄ hi) with h|h
    · exact of_decide_eq_true h
    · exact False.elim ((not_lt_of_ge col) (of_decide_eq_true h))

theorem small6_full (A : Matrix (Fin 6) (Fin 6) ℤ) (hs : Signed A) (full : rk A = 6) :
    |A.permanent| ≤ 128 := by
  obtain ⟨r,mono,bound,rank,per⟩ := sorted_form (w := 5) A hs
  let B := raw6 (r 0) (r 1) (r 2) (r 3) (r 4)
  have eq : coded r = B := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  let R : Fin 6 → ℕ := Fin.cons 0 r
  have inj : Function.Injective R := by
    intro i j h
    apply row_injective (rank.trans full)
    funext k
    change entry (R i) k.val = entry (R j) k.val
    rw [h]
  have distinct : Function.Injective r := by
    intro i j e
    exact Fin.succ_injective _ (inj (show R i.succ = R j.succ by simpa [R] using e))
  have strict := mono.strictMono_of_injective distinct
  have lo : 0 < r 0 := by
    by_contra! hz
    have eq0 : R 0 = R 1 := by
      change 0 = r 0
      omega
    exact (by decide : (0:Fin 6) ≠ 1) (inj eq0)
  have fullB : rk B = 6 := by rw [← eq]; exact rank.trans full
  rw [← per,eq]
  exact raw6_bound _ _ _ _ _ lo (strict (by decide)) (strict (by decide)) (strict (by decide))
    (strict (by decide)) (bound 4) fullB

end Kraeuter

end

section

open Matrix Finset
open scoped BigOperators

namespace OMA.S_oeis_a087982

theorem model_nonsingular (m : ℕ) : (kraeuterMatrix (m+1)).det ≠ 0 := by
  intro hz
  obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hsum : ∑ j, v j = 0 := by
    simpa [mulVec, dotProduct, kraeuterMatrix] using congrFun h (Fin.last m)
  have hleft (i : Fin m) : v i.castSucc = 0 := by
    have hi : i.val + 1 < m + 1 := by omega
    have he := congrFun h i.castSucc
    have hvrow : (∑ j, (if i.castSucc = j then (-1:ℤ) else 1) * v j) = 0 := by
      simpa [mulVec, dotProduct, kraeuterMatrix, hi] using he
    have hrewrite : (∑ j, (if i.castSucc = j then (-1:ℤ) else 1) * v j)
        = (∑ j, v j) - 2 * v i.castSucc := by
      calc
        _ = ∑ j, (v j - if i.castSucc = j then 2 * v j else 0) := by
          refine sum_congr rfl fun j _ => ?_
          by_cases eq : i.castSucc = j
          · simp [eq]; ring
          · simp [eq]
        _ = _ := by simp [sum_sub_distrib]
    omega
  have hlast : v (Fin.last m) = 0 := by
    simpa [Fin.sum_univ_castSucc, hleft] using hsum
  exact hv (funext fun i => Fin.lastCases hlast hleft i)

theorem model_attains (m : ℕ) :
    (kraeuterMatrix (m+1)).permanent ∈
      {p : ℤ | ∃ A : Matrix (Fin (m+1)) (Fin (m+1)) ℤ,
        (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A.det ≠ 0 ∧ A.permanent = p} := by
  refine ⟨_, ?_, model_nonsingular m, rfl⟩
  intro i j
  simp only [kraeuterMatrix, Matrix.of_apply]
  split <;> simp

open Kraeuter in
theorem model_value (m : ℕ) : (kraeuterMatrix (m+1)).permanent = P (m+1) m := by
  have eq : kraeuterMatrix (m+1) = marked (diagMarks m) := by
    ext i j
    simp [kraeuterMatrix,marked,diagMarks_mem]
  rw [eq,permanent_marked _ (diagMarks_matches m),diagMarks_card]

end OMA.S_oeis_a087982

namespace Kraeuter

theorem all_rank_bounds (n : ℕ) (hn : 5 ≤ n) : RankBound n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 => omega
    | 5 => exact small5
    | 6 =>
      intro A hs
      by_cases full : rk A = 6
      · rw [full]
        exact (small6_full A hs full).trans_eq (by decide : (128:ℤ) = P 6 (6-1))
      · exact singular_induction 5 (by decide) small5 A hs (lt_of_le_of_ne (rk_le A) full)
    | q+7 =>
      intro A hs
      by_cases full : rk A = q+7
      · rw [full]
        exact full_order_induction q (ih (q+5) (by omega) (by omega)) A hs full
      · exact singular_induction (q+6) (by omega) (ih (q+6) (by omega) (by omega)) A hs
          (lt_of_le_of_ne (rk_le A) full)

theorem greatest_permanent (n : ℕ) (hn : 5 ≤ n) :
    IsGreatest {p : ℤ | ∃ A : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A.det ≠ 0 ∧ A.permanent = p}
      (OMA.S_oeis_a087982.kraeuterMatrix n).permanent := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  refine ⟨OMA.S_oeis_a087982.model_attains _, ?_⟩
  rintro p ⟨A,hs,det,rfl⟩
  rw [OMA.S_oeis_a087982.model_value]
  have bound := all_rank_bounds _ hn A hs
  rw [rk_of_det_ne A det] at bound
  exact (le_abs_self _).trans bound

end Kraeuter

end

theorem OMA.solution : type_of% @OMA.S_oeis_a087982.main := Kraeuter.greatest_permanent
