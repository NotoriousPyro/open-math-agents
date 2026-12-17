import OMAStatements.S_oeis_a319371
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

namespace A319371Proof

open Polynomial Matrix Finset OMA.S_oeis_a319371

noncomputable def U : ℕ → ℤ[X]
  | 0 => 1
  | 1 => X
  | j + 2 => X * U (j + 1) - U j

lemma cassini : ∀ j, U (j + 1) ^ 2 + U j ^ 2 - X * U (j + 1) * U j = 1
  | 0 => by simp [U]; ring
  | j + 1 => by
    show U (j + 2) ^ 2 + U (j + 1) ^ 2 - X * U (j + 2) * U (j + 1) = 1
    rw [U]; linear_combination cassini j

abbrev Sgn (hi d : ℕ) : ℤ := (-1) ^ ((hi - d) / 2)
abbrev Sup (lo hi d : ℕ) : Prop := lo ≤ d ∧ d ≤ hi ∧ d % 2 = hi % 2

def Alt (p : ℤ[X]) (lo hi : ℕ) : Prop :=
  ∀ d, 0 ≤ Sgn hi d * p.coeff d ∧ (0 < Sgn hi d * p.coeff d ↔ Sup lo hi d)

lemma Alt.zero_iff {p : ℤ[X]} {lo hi : ℕ} (h : Alt p lo hi) (d : ℕ) :
    p.coeff d = 0 ↔ ¬Sup lo hi d := by
  have ⟨h0, h1⟩ := h d
  rw [← h1, ← mul_eq_zero_iff_left (show Sgn hi d ≠ 0 from pow_ne_zero _ (by norm_num))]
  omega

lemma Alt.mul {p q : ℤ[X]} {l1 h1 l2 h2 : ℕ} (hp : Alt p l1 h1) (hq : Alt q l2 h2)
    (h12 : l1 ≤ h1 ∧ l1 % 2 = h1 % 2 ∧ l2 ≤ h2 ∧ l2 % 2 = h2 % 2 := by omega) :
    Alt (p * q) (l1 + l2) (h1 + h2) := fun d => by
  rw [coeff_mul, mul_sum]
  have hpair : ∀ a b, a + b = d → 0 ≤ Sgn (h1 + h2) d * (p.coeff a * q.coeff b) ∧
      (0 < Sgn (h1 + h2) d * (p.coeff a * q.coeff b) ↔ Sup l1 h1 a ∧ Sup l2 h2 b) := by
    intro a b hab
    by_cases ha : Sup l1 h1 a
    · by_cases hb : Sup l2 h2 b
      · rw [Sgn, show (h1 + h2 - d) / 2 = (h1 - a) / 2 + (h2 - b) / 2 by omega, pow_add,
          show (-1 : ℤ) ^ ((h1 - a) / 2) * (-1) ^ ((h2 - b) / 2) * (p.coeff a * q.coeff b) =
            (Sgn h1 a * p.coeff a) * (Sgn h2 b * q.coeff b) by ring]
        have hpos := mul_pos ((hp a).2.2 ha) ((hq b).2.2 hb)
        exact ⟨le_of_lt hpos, iff_of_true hpos ⟨ha, hb⟩⟩
      · rw [(hq.zero_iff b).2 hb, mul_zero, mul_zero]; exact ⟨le_rfl, by simp [hb]⟩
    · rw [(hp.zero_iff a).2 ha, zero_mul, mul_zero]; exact ⟨le_rfl, by simp [ha]⟩
  have hnn : ∀ x ∈ antidiagonal d, 0 ≤ Sgn (h1 + h2) d * (p.coeff x.1 * q.coeff x.2) :=
    fun x hx => (hpair x.1 x.2 (mem_antidiagonal.mp hx)).1
  refine ⟨sum_nonneg hnn, ?_⟩
  rw [sum_pos_iff_of_nonneg hnn]
  refine ⟨fun ⟨x, hx, hpos⟩ => ?_, fun ⟨hlo, hhi, hpar⟩ =>
    ⟨(min h1 (d - l2), d - min h1 (d - l2)), mem_antidiagonal.mpr (by omega),
      (hpair _ _ (by omega)).2.2 ⟨by omega, by omega⟩⟩⟩
  have ⟨ha, hb⟩ := (hpair x.1 x.2 (mem_antidiagonal.mp hx)).2.1 hpos
  have := mem_antidiagonal.mp hx; omega

lemma alt_U : ∀ j, Alt (U j) (j % 2) j
  | 0 => fun d => by rcases d with _ | d <;> simp [U, coeff_one]
  | 1 => fun d => by rcases d with _ | _ | d <;> simp [U, coeff_X]
  | j + 2 => fun d => by
    have h1 := alt_U (j + 1); have h0 := alt_U j
    rw [U, coeff_sub]
    rcases d with _ | e
    · rw [coeff_X_mul_zero, zero_sub, Sgn, show (j + 2 - 0) / 2 = (j - 0) / 2 + 1 by omega, pow_succ,
        show (-1 : ℤ) ^ ((j - 0) / 2) * -1 * -(U j).coeff 0 = Sgn j 0 * (U j).coeff 0 by ring]
      have ⟨a, b⟩ := h0 0; exact ⟨a, by rw [b]; omega⟩
    · rw [coeff_X_mul]
      have ⟨a1, b1⟩ := h1 e; have ⟨a0, b0⟩ := h0 (e + 1)
      have hterm : Sgn (j + 2) (e + 1) * ((U (j + 1)).coeff e - (U j).coeff (e + 1)) =
          Sgn (j + 1) e * (U (j + 1)).coeff e + Sgn j (e + 1) * (U j).coeff (e + 1) := by
        simp only [Sgn]
        by_cases he : e + 1 ≤ j
        · rw [show j + 2 - (e + 1) = j + 1 - e by omega,
            show (j + 1 - e) / 2 = (j - (e + 1)) / 2 + 1 by omega, pow_succ]; ring
        · rw [(h0.zero_iff (e + 1)).2 (by omega), show j + 2 - (e + 1) = j + 1 - e by omega]; ring
      rw [hterm]; omega

lemma alt_T {c : ℤ} (hc : 0 < c) : Alt (X ^ 3 - C c * X) 1 3 := fun d => by
  rw [coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X]
  split_ifs <;> subst_vars <;> norm_num <;> omega

def Sh (R : Type*) [Zero R] [One R] (n : ℕ) : Matrix (Fin (n + 3)) (Fin (n + 3)) R :=
  of fun i j => if j = i + 1 then 1 else 0

lemma fin_add_one_val {n : ℕ} (i : Fin (n + 3)) :
    (i + 1).val = if i.val = n + 2 then 0 else i.val + 1 := by
  have := i.isLt; rw [Fin.val_add, Fin.val_one]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

lemma wheel_adj_succ (n : ℕ) (i j : Fin (n + 3)) :
    ((wheel (n + 4)).adjMatrix ℤ) i.succ j.succ = Sh ℤ n i j + Sh ℤ n j i := by
  have hi := i.isLt; have hj := j.isLt
  have h1 : (wheel (n + 4)).Adj i.succ j.succ ↔ j = i + 1 ∨ i = j + 1 := by
    have ha : (wheel (n + 4)).Adj i.succ j.succ ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val = 0 ∧ j.val = n + 2) ∨ (j.val = 0 ∧ i.val = n + 2) := by
      simp only [wheel, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff, Fin.val_succ]; omega
    rw [ha]; simp only [Fin.ext_iff, fin_add_one_val]; split_ifs <;> omega
  have h2 : ¬(j = i + 1 ∧ i = j + 1) := by
    simp only [Fin.ext_iff, fin_add_one_val]; split_ifs <;> omega
  simp only [SimpleGraph.adjMatrix_apply, h1, Sh, of_apply]
  split_ifs <;> tauto

lemma hub_det (n : ℕ) :
    charPoly (n + 4) * (X - 2) =
      (X ^ 2 - 2 * X - C ((n : ℤ) + 3)) * (Sh ℤ n + (Sh ℤ n)ᵀ).charpoly := by
  rw [charPoly, Matrix.charpoly]
  set A := (wheel (n + 4)).adjMatrix ℤ
  set M := A.charmatrix
  set E : Matrix (Fin (n + 4)) (Fin (n + 4)) ℤ[X] := of fun i j =>
    if j = 0 then (if i = 0 then X - 2 else 1) else (if i = j then 1 else 0)
  have hElow : E.IsLowerTriangular := fun i j h => by
    have h' : i < j := OrderDual.toDual_lt_toDual.mp h
    simp [E, ne_of_lt h', ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) h')]
  have hE : E.det = X - 2 := by
    rw [det_of_isLowerTriangular E hElow, Fin.prod_univ_succ]; simp [E, Fin.succ_ne_zero]
  have hMe : ∀ i j, M i j = (if i = j then X else 0) - C (A i j) :=
    fun i j => by simp [M, charmatrix_apply, diagonal_apply]
  have hcol0 : ∀ i, (M * E) i 0 = M i 0 * (X - 2) + ∑ l : Fin (n + 3), M i l.succ := fun i => by
    rw [mul_apply, Fin.sum_univ_succ]; simp [E, Fin.succ_ne_zero]
  have hME0 : ∀ a : Fin (n + 3), (M * E) a.succ 0 = 0 := fun a => by
    have hAs0 : A a.succ 0 = 1 := by
      simp [A, SimpleGraph.adjMatrix_apply, wheel, SimpleGraph.fromRel_adj, Fin.succ_ne_zero a]
    have hsr : ∑ b, Sh ℤ n a b = 1 := by simp [Sh]
    have hsc : ∑ b, Sh ℤ n b a = 1 := by simp [Sh, ← sub_eq_iff_eq_add]
    rw [hcol0, hMe, hAs0, if_neg (Fin.succ_ne_zero a)]
    simp only [hMe, Fin.succ_inj, A, wheel_adj_succ, map_add, sum_sub_distrib, sum_add_distrib,
      sum_ite_eq, mem_univ, if_true, ← map_sum, hsr, hsc, map_one]; ring
  have h00 : (M * E) 0 0 = X ^ 2 - 2 * X - C ((n : ℤ) + 3) := by
    have hA0s : ∀ l : Fin (n + 3), A 0 l.succ = 1 := fun l => by
      simp [A, SimpleGraph.adjMatrix_apply, wheel, SimpleGraph.fromRel_adj, (Fin.succ_ne_zero l).symm]
    have hA00 : A 0 0 = 0 := by simp [A, SimpleGraph.adjMatrix_apply]
    rw [hcol0, hMe, hA00, if_pos rfl]
    simp only [map_zero, sub_zero, hMe, hA0s, if_neg (Fin.succ_ne_zero _).symm, map_one, zero_sub,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, map_add, map_natCast, map_ofNat]
    push_cast; ring
  have hsub : (M * E).submatrix Fin.succ Fin.succ = (Sh ℤ n + (Sh ℤ n)ᵀ).charmatrix := by
    ext a b; rw [submatrix_apply, mul_apply]
    simp only [E, of_apply, Fin.succ_ne_zero, ite_false, mul_ite, mul_one, mul_zero, sum_ite_eq',
      mem_univ, ite_true, hMe, A, wheel_adj_succ, Fin.succ_inj, charmatrix_apply, diagonal_apply,
      Matrix.add_apply, Matrix.transpose_apply, map_add]
  rw [← hE, ← det_mul, det_succ_column_zero, Fin.sum_univ_succ]
  simp only [hME0, mul_zero, zero_mul, sum_const_zero, add_zero, Fin.succAbove_zero, hsub, h00,
    Fin.val_zero, pow_zero, one_mul, Matrix.charpoly]

lemma det_shift (n : ℕ) (z : ℚ) :
    (z • (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) ℚ) - Sh ℚ n).det = z ^ (n + 3) - 1 := by
  set A := z • (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) ℚ) - Sh ℚ n
  have hA : ∀ i j : Fin (n + 3), A i j = (if i.val = j.val then z else 0) -
      if j.val = (if i.val = n + 2 then 0 else i.val + 1) then 1 else 0 := fun i j => by
    simp [A, Sh, one_apply, Fin.ext_iff, fin_add_one_val]
  have hupT : (A.submatrix Fin.succ Fin.succ).IsUpperTriangular := fun a b h => by
    have := a.isLt; have : b.val < a.val := Fin.lt_def.mp h
    simp [hA]; split_ifs <;> first | contradiction | omega | ring
  have hlowT : (A.submatrix Fin.castSucc Fin.succ).IsLowerTriangular := fun a b h => by
    have := a.isLt; have := b.isLt; have : a.val < b.val := Fin.lt_def.mp (OrderDual.toDual_lt_toDual.mp h)
    simp [hA]; split_ifs <;> first | contradiction | omega | ring
  rw [det_succ_column_zero, Fin.sum_univ_succ, sum_eq_single (Fin.last (n + 1))]
  · rw [Fin.succAbove_zero, det_of_isUpperTriangular hupT, Fin.succ_last, Fin.succAbove_last,
      det_of_isLowerTriangular _ hlowT]
    have d1 : ∀ a : Fin (n + 2), A a.succ a.succ = z := fun a => by
      have := a.isLt; rw [hA]; simp only [Fin.val_succ]; split_ifs <;> first | contradiction | omega | ring
    have d2 : ∀ a : Fin (n + 2), A a.castSucc a.succ = -1 := fun a => by
      have := a.isLt; simp [hA, show a.val ≠ n + 2 by omega]
    have h00 : A 0 0 = z := by simp [hA]
    have hl0 : A (Fin.last (n + 2)) 0 = -1 := by simp [hA]
    simp only [submatrix_apply, d1, d2, h00, hl0, prod_const, card_univ, Fintype.card_fin,
      Fin.val_zero, Fin.val_last, Nat.succ_eq_add_one, pow_zero, one_mul]
    linear_combination (-1 : ℚ) * (by rw [← mul_pow]; norm_num : (-1 : ℚ) ^ (n + 2) * (-1) ^ (n + 2) = 1)
  · intro b _ hb
    have : b.val ≠ n + 1 := fun e => hb (Fin.ext (by simpa using e))
    have h0 : A b.succ 0 = 0 := by simp [hA, this]
    simp [h0]
  · simp

noncomputable abbrev ev (p : ℤ[X]) (x : ℚ) : ℚ := eval₂ (Int.castRingHom ℚ) x p

lemma cyc_det (n : ℕ) (z : ℚ) (hz : z ≠ 0) :
    z ^ (n + 3) * ev (Sh ℤ n + (Sh ℤ n)ᵀ).charpoly (z + z⁻¹) = (z ^ (n + 3) - 1) ^ 2 := by
  let I : Matrix (Fin (n + 3)) (Fin (n + 3)) ℚ := 1
  have hm : ((Sh ℤ n + (Sh ℤ n)ᵀ).charpoly).map (Int.castRingHom ℚ) =
      (Sh ℚ n + (Sh ℚ n)ᵀ).charpoly := by
    rw [← charpoly_map]; congr 1; ext i j; simp [Sh]
  have hS : Sh ℚ n * (Sh ℚ n)ᵀ = I := by ext i j; simp [I, mul_apply, one_apply, Sh, eq_comm]
  have key : (z • I - Sh ℚ n) * (z • I - (Sh ℚ n)ᵀ) =
      z • ((z + z⁻¹) • I - (Sh ℚ n + (Sh ℚ n)ᵀ)) := by
    rw [sub_mul, mul_sub, mul_sub, hS]
    simp only [I, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul, smul_sub, smul_add,
      add_smul, mul_inv_cancel₀ hz, one_smul]; abel
  have hdet := congrArg Matrix.det key
  rw [det_mul, show z • I - (Sh ℚ n)ᵀ = (z • I - Sh ℚ n)ᵀ by simp [I], det_transpose, det_shift,
    det_smul, Fintype.card_fin] at hdet
  rw [ev, ← eval_map, hm, eval_charpoly, scalar_apply, ← smul_one_eq_diagonal, ← hdet]; ring

lemma U_eval (z : ℚ) (hz : z ≠ 0) :
    ∀ j, ev (U j) (z + z⁻¹) * (z - z⁻¹) = z ^ (j + 1) - (z ^ (j + 1))⁻¹
  | 0 => by simp [ev, U]
  | 1 => by simp [ev, U]; field_simp; ring
  | j + 2 => by
    have h1 := U_eval z hz (j + 1); have h0 := U_eval z hz j
    rw [U, ev, eval₂_sub, eval₂_mul, eval₂_X]
    have hs : ((z + z⁻¹) * ev (U (j + 1)) (z + z⁻¹) - ev (U j) (z + z⁻¹)) * (z - z⁻¹) =
        (z + z⁻¹) * (z ^ (j + 2) - (z ^ (j + 2))⁻¹) - (z ^ (j + 1) - (z ^ (j + 1))⁻¹) := by
      linear_combination (z + z⁻¹) * h1 - h0
    rw [hs, show z ^ (j + 3) = z * z * z ^ (j + 1) by ring,
      show z ^ (j + 2) = z * z ^ (j + 1) by ring]
    field_simp; ring

lemma poly_eq {p q : ℤ[X]}
    (h : ∀ z : ℚ, z ≠ 0 → z - z⁻¹ ≠ 0 → ev p (z + z⁻¹) = ev q (z + z⁻¹)) : p = q := by
  have hmono : StrictMono (fun t : ℕ => ((t : ℚ) + 2) + ((t : ℚ) + 2)⁻¹) := fun s t hst => by
    have hst' : (s : ℚ) < t := Nat.cast_lt.mpr hst
    have hs : (0 : ℚ) < s + 2 := by positivity
    have ht : (0 : ℚ) < t + 2 := by positivity
    rw [← sub_pos]; field_simp
    nlinarith [mul_pos (show (0 : ℚ) < t - s by linarith) (show (0 : ℚ) < (s + 2) * (t + 2) - 1 by nlinarith [show (0 : ℚ) ≤ s by positivity])]
  apply map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective hmono.injective).mono ?_
  rintro _ ⟨t, rfl⟩
  have hz : (t : ℚ) + 2 ≠ 0 := by positivity
  show eval _ _ = eval _ _
  simp only [eval_map]
  refine h _ hz fun h0 => ?_
  have : ((t : ℚ) + 2) * ((t : ℚ) + 2) = 1 := by field_simp at h0; linarith
  nlinarith [show (0 : ℚ) ≤ t by positivity]

lemma cyc_even (j : ℕ) :
    (Sh ℤ (2 * j + 1) + (Sh ℤ (2 * j + 1))ᵀ).charpoly = (X - 2) * (X + 2) * U (j + 1) ^ 2 := by
  refine poly_eq fun z hz _ => ?_
  have hχ := cyc_det (2 * j + 1) z hz; have hU := U_eval z hz (j + 1)
  set u := ev (U (j + 1)) (z + z⁻¹)
  simp only [ev, eval₂_mul, eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_ofNat]
  apply mul_left_cancel₀ (pow_ne_zero (2 * j + 1 + 3) hz)
  rw [show ev _ _ = eval₂ (Int.castRingHom ℚ) (z + z⁻¹) _ from rfl] at hχ
  rw [hχ, show (z + z⁻¹ - 2) * (z + z⁻¹ + 2) * u ^ 2 = (u * (z - z⁻¹)) ^ 2 by field_simp; ring,
    hU, show z ^ (2 * j + 1 + 3) = z ^ (j + 2) * z ^ (j + 2) by ring]
  field_simp

lemma cyc_odd (j : ℕ) :
    (Sh ℤ (2 * j) + (Sh ℤ (2 * j))ᵀ).charpoly = (X - 2) * (U (j + 1) + U j) ^ 2 := by
  refine poly_eq fun z hz hz2 => ?_
  have hχ := cyc_det (2 * j) z hz
  have h1 := U_eval z hz (j + 1); have h0 := U_eval z hz j
  set u1 := ev (U (j + 1)) (z + z⁻¹); set u0 := ev (U j) (z + z⁻¹)
  simp only [ev, eval₂_mul, eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_ofNat]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hz2) (pow_ne_zero (2 * j + 3) hz))
  rw [show ev _ _ = eval₂ (Int.castRingHom ℚ) (z + z⁻¹) _ from rfl] at hχ
  rw [mul_assoc, hχ,
    show (z - z⁻¹) ^ 2 * z ^ (2 * j + 3) * ((z + z⁻¹ - 2) * (u1 + u0) ^ 2) =
      z ^ (2 * j + 3) * (z + z⁻¹ - 2) * (u1 * (z - z⁻¹) + u0 * (z - z⁻¹)) ^ 2 by ring, h1, h0,
    show z ^ (2 * j + 3) = z * z ^ (j + 1) * z ^ (j + 1) by ring,
    show z ^ (j + 2) = z * z ^ (j + 1) by ring]
  field_simp; ring

lemma X_sub_two_ne : (X - 2 : ℤ[X]) ≠ 0 := fun h => by
  have := congrArg (fun p => p.coeff 1) h; simp at this

lemma charPoly_even (j : ℕ) :
    charPoly (2 * j + 5) =
      (X ^ 3 - C (2 * (j : ℤ) + 8) * X) * U (j + 1) ^ 2 - C (4 * (j : ℤ) + 8) * U (j + 1) ^ 2 := by
  apply mul_right_cancel₀ X_sub_two_ne
  rw [show 2 * j + 5 = (2 * j + 1) + 4 by omega, hub_det, cyc_even]
  simp only [map_add, map_mul, map_natCast, map_ofNat]; push_cast; ring

lemma charPoly_odd (j : ℕ) :
    charPoly (2 * j + 4) =
      (X ^ 2 - C 2 * X - C (2 * (j : ℤ) + 3)) +
      (X ^ 3 - C (2 * (j : ℤ) + 7) * X) * (U (j + 1) * U j) -
      C (4 * (j : ℤ) + 6) * (U (j + 1) * U j) := by
  apply mul_right_cancel₀ X_sub_two_ne
  rw [hub_det, cyc_odd]
  have hc := cassini j
  simp only [map_add, map_mul, map_natCast, map_ofNat]; push_cast
  linear_combination (X - 2) * (X ^ 2 - 2 * X - (2 * (j : ℤ[X]) + 3)) * hc

lemma even_zero (j d : ℕ) :
    (charPoly (2 * j + 5)).coeff d = 0 ↔
      ¬Sup (2 * ((j + 1) % 2)) (2 * j + 2) d ∧ ¬Sup (1 + 2 * ((j + 1) % 2)) (2 * j + 5) d := by
  have hU := alt_U (j + 1)
  have hU2 : Alt (U (j + 1) ^ 2) (2 * ((j + 1) % 2)) (2 * j + 2) := by
    rw [sq]; convert hU.mul hU using 1 <;> omega
  have hTU := (alt_T (by omega : 0 < 2 * (j : ℤ) + 8)).mul hU2
  rw [charPoly_even, coeff_sub, coeff_C_mul]
  have z1 := hTU.zero_iff d; have z2 := hU2.zero_iff d
  rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
  · rw [z1.2 (by omega), zero_sub, neg_eq_zero, mul_eq_zero_iff_left (by omega), z2]; omega
  · rw [z2.2 (by omega), mul_zero, sub_zero, z1]; omega

lemma odd_zero (j d : ℕ) (hd : d ≤ 2 * j + 4) :
    (charPoly (2 * j + 4)).coeff d = 0 ↔ d = 2 * j + 3 := by
  set P := U (j + 1) * U j
  have hP : Alt P 1 (2 * j + 1) := by
    convert (alt_U (j + 1)).mul (alt_U j) using 1 <;> omega
  have hTP := (alt_T (by omega : 0 < 2 * (j : ℤ) + 7)).mul hP
  have hP1 : P.coeff 1 ≠ 0 := by rw [ne_eq, hP.zero_iff 1]; omega
  rw [charPoly_odd, coeff_sub, coeff_add, coeff_sub, coeff_sub, coeff_X_pow, coeff_C_mul,
    coeff_X, coeff_C, coeff_C_mul]
  rcases show d = 0 ∨ d = 1 ∨ d = 2 ∨ 3 ≤ d by omega with rfl | rfl | rfl | h3
  · rw [hTP.zero_iff 0 |>.2 (by omega), hP.zero_iff 0 |>.2 (by omega)]; simp; omega
  · rw [hTP.zero_iff 1 |>.2 (by omega)]
    refine iff_of_false (fun h => ?_) (by omega)
    simp at h; rcases lt_or_gt_of_ne hP1 with hlt | hgt <;> nlinarith
  · rw [hP.zero_iff 2 |>.2 (by omega), sub_mul, coeff_sub, coeff_X_pow_mul',
      if_neg (show ¬(3 ≤ 2) by omega), zero_sub, mul_assoc, coeff_C_mul, coeff_X_mul]
    refine iff_of_false (fun h => ?_) (by omega)
    simp at h; rcases lt_or_gt_of_ne hP1 with hlt | hgt <;> nlinarith
  · simp only [show d ≠ 2 by omega, show 1 ≠ d by omega, show d ≠ 0 by omega, ite_false,
      mul_zero, sub_zero, zero_add]
    have z1 := hTP.zero_iff d; have z2 := hP.zero_iff d
    rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
    · rw [z2.2 (by omega), mul_zero, sub_zero, z1]; omega
    · rw [z1.2 (by omega), zero_sub, neg_eq_zero, mul_eq_zero_iff_left (by omega), z2]; omega

lemma isTerm_of {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ d ≤ k, (charPoly k).coeff d = 0 ↔ d = k - 1) : IsTerm k := by
  rw [IsTerm, zeroCount, show (range (k + 1)).filter (fun d => (charPoly k).coeff d = 0) = {k - 1} by
    ext d; simp only [mem_filter, mem_range, mem_singleton]
    exact ⟨fun ⟨hd, h0⟩ => (h d (by omega)).1 h0, fun hd => ⟨by omega, (h d (by omega)).2 hd⟩⟩]
  simp

abbrev rr (k : ℕ) : Prop := k = 1 ∨ (k ≠ 0 ∧ k % 4 ≠ 1)

lemma term_iff (k : ℕ) : IsTerm k ↔ rr k := by
  rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases k
    · refine iff_of_false ?_ (by decide)
      rw [IsTerm, zeroCount, charPoly, charpoly_isEmpty]; simp [range_one, filter_singleton]
    · refine iff_of_true (isTerm_of le_rfl fun d hd => ?_) (by decide)
      have h : (wheel 1).adjMatrix ℤ = 0 := by ext i j; simp [SimpleGraph.adjMatrix_apply, Subsingleton.elim i j]
      rw [charPoly, h, charpoly_zero, Fintype.card_fin, pow_one, coeff_X]; split_ifs <;> omega
    · refine iff_of_true (isTerm_of (by omega) fun d hd => ?_) (by decide)
      have hc : charPoly 2 = X ^ 2 - 1 := by
        rw [charPoly, Matrix.charpoly, det_fin_two]; simp [SimpleGraph.adjMatrix_apply, wheel]; ring
      rw [hc, coeff_sub, coeff_X_pow, coeff_one]; split_ifs <;> omega
    · refine iff_of_true (isTerm_of (by omega) fun d hd => ?_) (by decide)
      have hc : charPoly 3 = X ^ 3 - C 3 * X - C 2 := by
        rw [charPoly, Matrix.charpoly, det_fin_three]; simp [SimpleGraph.adjMatrix_apply, wheel]; ring
      rw [hc, coeff_sub, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; split_ifs <;> omega
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 4 := ⟨k - 4, by omega⟩
    rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
    · refine iff_of_true (isTerm_of (by omega) fun d hd => ?_) (by unfold rr; omega)
      rw [odd_zero j d hd]; omega
    · rw [show 2 * j + 1 + 4 = 2 * j + 5 by omega]
      rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
      · set m := 2 * (2 * t) + 5
        refine iff_of_false (fun hc => ?_) (by unfold rr; omega)
        have hsub : ({0, m - 1} : Finset ℕ) ⊆
            (range (m + 1)).filter fun d => (charPoly m).coeff d = 0 := by
          intro d hd; simp only [mem_insert, mem_singleton] at hd
          simp only [mem_filter, mem_range]
          rcases hd with rfl | rfl <;> exact ⟨by omega, (even_zero (2 * t) _).2 (by omega)⟩
        have hcard := card_le_card hsub
        rw [card_pair (by omega)] at hcard; unfold IsTerm zeroCount at hc; omega
      · refine iff_of_true (isTerm_of (by omega) fun d hd => ?_) (by unfold rr; omega)
        rw [even_zero]; omega

lemma count_rr (n : ℕ) : Nat.count rr n = if n ≤ 1 then 0 else n - (n + 2) / 4 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.count_succ, ih]; simp only [rr]; split_ifs <;> omega

lemma count_q (n : ℕ) : Nat.count (fun j => j % 4 ≠ 1) n = n - (n + 2) / 4 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.count_succ, ih]; split_ifs <;> omega

lemma a_eq_nth (n : ℕ) : a n = Nat.nth rr (n - 1) := by
  rw [a, show IsTerm = rr from funext fun k => propext (term_iff k)]

lemma a_val {n : ℕ} (hn : 2 ≤ n) : a n = (4 * n - 2) / 3 := by
  rw [a_eq_nth]
  have hc := Nat.nth_count (p := rr) (Or.inr (by omega : (4 * n - 2) / 3 ≠ 0 ∧ (4 * n - 2) / 3 % 4 ≠ 1))
  rw [count_rr, if_neg (by omega), show (4 * n - 2) / 3 - ((4 * n - 2) / 3 + 2) / 4 = n - 1 by omega] at hc
  exact hc

lemma A_val {n : ℕ} (hn : 1 ≤ n) : A004772 n = (4 * n - 2) / 3 := by
  have hc := Nat.nth_count (p := fun j => j % 4 ≠ 1) (by omega : (4 * n - 2) / 3 % 4 ≠ 1)
  rw [count_q, show (4 * n - 2) / 3 - ((4 * n - 2) / 3 + 2) / 4 = n - 1 by omega] at hc
  exact hc

lemma a_rec {n : ℕ} (hn : 5 < n) : (a n : ℤ) = a (n - 1) + a (n - 3) - a (n - 4) := by
  rw [a_val (by omega), a_val (by omega), a_val (by omega), a_val (by omega)]
  have : (4 * n - 2) / 3 = (4 * (n - 3) - 2) / 3 + 4 := by omega
  have : (4 * (n - 1) - 2) / 3 = (4 * (n - 4) - 2) / 3 + 4 := by omega
  omega

end A319371Proof

open A319371Proof OMA.S_oeis_a319371 in
theorem OMA.solution : type_of% @OMA.S_oeis_a319371.main := by
  refine ⟨fun n hn => by rw [a_val hn, A_val (by omega)], ?_, fun n hn => a_rec hn⟩
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  set F := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
  set x : PowerSeries ℚ := PowerSeries.X
  rw [show F * ((1 - x) ^ 2 * (1 + x + x ^ 2)) = F - F * x ^ 1 - F * x ^ 3 + F * x ^ 4 by ring,
    show x * (1 + x + x ^ 2 + x ^ 4) = x ^ 1 + x ^ 2 + x ^ 3 + x ^ 5 by ring]
  ext n
  simp only [map_add, map_sub, x, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, F,
    PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 6 with hn | hn
  · have a1 : a 1 = 1 := by rw [a_eq_nth]; simpa [count_rr] using Nat.nth_count (p := rr) (Or.inl rfl)
    interval_cases n <;> simp [a1, a_val] <;> norm_num
  · split_ifs <;> try omega
    have h : (a n : ℚ) = a (n - 1) + a (n - 3) - a (n - 4) := by exact_mod_cast a_rec hn
    linarith
