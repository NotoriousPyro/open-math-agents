import OMAStatements.S_oeis_a224013
import Mathlib

namespace A224013

open OMA.S_oeis_a224013 PowerSeries Finset

def mkRow (p q : ℕ) (j : Fin n) : Fin 3 :=
  if (j : ℕ) < p then 0 else if (j : ℕ) < q then 1 else 2

abbrev Bad (n a0 a1 a2 : ℕ) : Prop :=
  a0 < min n (a1 + 1) ∧ a2 < min (n - 2) (a1 - 1)

abbrev P (n : ℕ) := Fin (n + 1) × Fin (n + 1)

abbrev GoodT (n : ℕ) (t : P n × P n × P n) : Prop :=
  (t.1.1 : ℕ) ≤ t.1.2 ∧ (t.2.1.1 : ℕ) ≤ t.2.1.2 ∧ (t.2.2.1 : ℕ) ≤ t.2.2.2 ∧
  ¬ Bad n t.2.1.1 t.1.1 t.2.2.1 ∧ ¬ Bad n t.2.1.2 t.1.2 t.2.2.2

lemma bad_iff (n a0 a1 a2 : ℕ) :
    (∃ i : ℕ, i + 2 < n ∧ i + 1 < a1 ∧ a2 ≤ i ∧ a0 ≤ i + 2) ↔ Bad n a0 a1 a2 :=
  ⟨fun ⟨_, _, _, _, _⟩ => by omega,
   fun ⟨_, _⟩ => ⟨max a2 (a0 - 2), by omega, by omega, by omega, by omega⟩⟩

lemma card_lt_fin (n k : ℕ) (hk : k ≤ n) :
    (univ.filter (fun j : Fin n => (j : ℕ) < k)).card = k := by
  rw [card_filter, Fin.sum_univ_eq_sum_range (fun j => if j < k then 1 else 0),
    ← sum_filter, sum_const, smul_eq_mul, mul_one,
    show (range n).filter (· < k) = range k by ext; simp; omega, card_range]

lemma lt_card_iff {n : ℕ} {Q : Fin n → Prop} [DecidablePred Q]
    (hQ : ∀ i j : Fin n, i ≤ j → Q j → Q i) (j : Fin n) :
    Q j ↔ (j : ℕ) < (univ.filter Q).card := by
  constructor <;> intro hj
  · have := card_le_card (show univ.filter (fun i : Fin n => (i : ℕ) < j + 1) ⊆ univ.filter Q from
      fun i hi => mem_filter.mpr ⟨mem_univ _, hQ i j (by simp at hi; exact hi) hj⟩)
    rw [card_lt_fin n (j + 1) j.2] at this; omega
  · by_contra hnj
    have := card_le_card (show univ.filter Q ⊆ univ.filter (fun i : Fin n => (i : ℕ) < j) from
      fun i hi => mem_filter.mpr ⟨mem_univ _, by
        by_contra h; exact hnj (hQ j i (Nat.le_of_not_lt h) (mem_filter.mp hi).2)⟩)
    rw [card_lt_fin n j (by omega)] at this; omega

lemma mono_of_step {n : ℕ} {f : Fin n → Fin 3}
    (h : ∀ i j : Fin n, (j : ℕ) = i + 1 → f i ≤ f j) : Monotone f := by
  intro a b hab
  have aux : ∀ d (i j : Fin n), (j : ℕ) = i + d → f i ≤ f j := fun d => by
    induction d with
    | zero => intro i j hij; rw [show i = j from Fin.ext (by omega)]
    | succ d ih =>
      intro i j hij
      exact (ih i ⟨i + d, by omega⟩ rfl).trans (h ⟨i + d, by omega⟩ j (by simp; omega))
  exact aux (b.1 - a.1) a b (by omega)

def cnt {n : ℕ} (x : Fin n → Fin 3 → Fin 3) (r : Fin 3) (k : ℕ) : Fin (n + 1) :=
  ⟨(univ.filter (fun j : Fin n => (x j r : ℕ) < k)).card,
    Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (Fintype.card_fin n))⟩

lemma lt_cnt_iff {n : ℕ} {x : Fin n → Fin 3 → Fin 3} (hx : Good x) (r : Fin 3) (k : ℕ) (j : Fin n) :
    (x j r : ℕ) < k ↔ (j : ℕ) < cnt x r k :=
  lt_card_iff (fun _ _ hab hb => Nat.lt_of_le_of_lt (mono_of_step (fun i l hil => hx.1 i l hil r) hab) hb) j

lemma mkRow_lt {p q : ℕ} (hpq : p ≤ q) (j : Fin n) :
    ((mkRow p q j : ℕ) < 1 ↔ (j : ℕ) < p) ∧ ((mkRow p q j : ℕ) < 2 ↔ (j : ℕ) < q) := by
  unfold mkRow; constructor <;> (split_ifs <;> simp <;> omega)

lemma tri_iff (a b c : Fin 3) :
    (b < a ∧ b < c) ↔ ((b : ℕ) < 1 ∧ 1 ≤ (a : ℕ) ∧ 1 ≤ (c : ℕ)) ∨
      ((b : ℕ) < 2 ∧ 2 ≤ (a : ℕ) ∧ 2 ≤ (c : ℕ)) := by
  simp only [Fin.lt_def]; omega

def equivGood (n : ℕ) : {x : Fin n → Fin 3 → Fin 3 // Good x} ≃ {t : P n × P n × P n // GoodT n t} where
  toFun := fun ⟨x, hx⟩ =>
    have hle : ∀ r : Fin 3, (cnt x r 1 : ℕ) ≤ cnt x r 2 := fun r => by
      dsimp only [cnt]; exact card_le_card (fun j hj => by simp at hj ⊢; omega)
    have hnb : ∀ k, k = 1 ∨ k = 2 → ¬ Bad n (cnt x 0 k) (cnt x 1 k) (cnt x 2 k) := by
      intro k hk hb
      obtain ⟨i, h1, h2, h3, h4⟩ := (bad_iff n _ _ _).mpr hb
      apply hx.2 ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ⟨i + 2, h1⟩ rfl rfl
      rw [tri_iff]
      have c1 := (lt_cnt_iff hx 1 k ⟨i + 1, by omega⟩).mpr h2
      have c2 := (lt_cnt_iff hx 2 k ⟨i, by omega⟩).not.mpr (by simp; omega)
      have c0 := (lt_cnt_iff hx 0 k ⟨i + 2, h1⟩).not.mpr (by simp; omega)
      rcases hk with rfl | rfl
      · exact Or.inl ⟨c1, by omega, by omega⟩
      · exact Or.inr ⟨c1, by omega, by omega⟩
    ⟨((cnt x 1 1, cnt x 1 2), (cnt x 0 1, cnt x 0 2), (cnt x 2 1, cnt x 2 2)),
      hle 1, hle 0, hle 2, hnb 1 (Or.inl rfl), hnb 2 (Or.inr rfl)⟩
  invFun := fun ⟨((p1, q1), (p0, q0), (p2, q2)), h1, h0, h2, hbp, hbq⟩ =>
    ⟨fun j => ![mkRow p0 q0 j, mkRow p1 q1 j, mkRow p2 q2 j], by
      dsimp only at h1 h0 h2 hbp hbq
      refine ⟨fun i j hij r => ?_, fun i j l hij hjl ht => ?_⟩
      · fin_cases r <;> (dsimp [mkRow]; split_ifs <;> simp <;> omega)
      · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ht
        rw [tri_iff] at ht
        rcases ht with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
        · apply hbp; rw [← bad_iff]
          exact ⟨i.1, by omega, by have := (mkRow_lt h1 j).1.mp ha; omega,
            by have := (mkRow_lt h2 i).1.not.mp (by omega); omega,
            by have := (mkRow_lt h0 l).1.not.mp (by omega); omega⟩
        · apply hbq; rw [← bad_iff]
          exact ⟨i.1, by omega, by have := (mkRow_lt h1 j).2.mp ha; omega,
            by have := (mkRow_lt h2 i).2.not.mp (by omega); omega,
            by have := (mkRow_lt h0 l).2.not.mp (by omega); omega⟩⟩
  left_inv := fun ⟨x, hx⟩ => by
    ext j r
    fin_cases r <;> dsimp [mkRow] <;> simp only [← lt_cnt_iff hx] <;> split_ifs <;> simp <;> omega
  right_inv := fun ⟨((p1, q1), (p0, q0), (p2, q2)), h1, h0, h2, _, _⟩ => by
    dsimp only at h1 h0 h2
    ext <;> dsimp [cnt] <;>
      simp only [(mkRow_lt h1 _).1, (mkRow_lt h1 _).2, (mkRow_lt h0 _).1, (mkRow_lt h0 _).2,
        (mkRow_lt h2 _).1, (mkRow_lt h2 _).2] <;>
      exact card_lt_fin _ _ (by omega)

def g (u v : ℕ) : ℚ := (u : ℚ) * (2 * (v : ℚ) - (u : ℚ) + 1) / 2

def I {n : ℕ} (r : P n) (u v : ℕ) : ℚ :=
  if (r.1 : ℕ) ≤ r.2 ∧ (r.1 : ℕ) < u ∧ (r.2 : ℕ) < v then 1 else 0

lemma sum_min_eq (u v : ℕ) :
    (∑ q ∈ range v, ((min u (q + 1) : ℕ) : ℚ)) = g (min u v) v := by
  induction v with
  | zero => simp [g]
  | succ v ih =>
    rw [sum_range_succ, ih]; unfold g
    by_cases h : u ≤ v
    · rw [min_eq_left (by omega : u ≤ v + 1), min_eq_left h]; push_cast; ring
    · rw [min_eq_right (by omega : v + 1 ≤ u), min_eq_right (by omega : v ≤ u)]; push_cast; ring

lemma sum_fin2 (n : ℕ) (f : ℕ → ℕ → ℚ) :
    (∑ q : Fin n, ∑ p : Fin n, f (p : ℕ) (q : ℕ)) = ∑ q ∈ range n, ∑ p ∈ range n, f p q := by
  rw [Fin.sum_univ_eq_sum_range (fun q => ∑ p : Fin n, f (p : ℕ) q)]
  exact sum_congr rfl (fun q _ => Fin.sum_univ_eq_sum_range (fun p => f p q) n)

lemma sum_pq (n u v : ℕ) (huv : u ≤ v) (hvn : v ≤ n + 1) : (∑ r : P n, I r u v) = g u v := by
  unfold I
  rw [Fintype.sum_prod_type, sum_comm,
    sum_fin2 (n + 1) (fun p q => if p ≤ q ∧ p < u ∧ q < v then (1 : ℚ) else 0)]
  have hq : ∀ q ∈ range (n + 1),
      (∑ p ∈ range (n + 1), if p ≤ q ∧ p < u ∧ q < v then (1 : ℚ) else 0) =
        if q < v then ((min u (q + 1) : ℕ) : ℚ) else 0 := by
    intro q hq; rw [mem_range] at hq
    split_ifs with hqv
    · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one,
        show (range (n + 1)).filter (fun p => p ≤ q ∧ p < u ∧ q < v) = range (min u (q + 1)) by
          ext; simp; omega, card_range]
    · exact sum_eq_zero (fun p _ => if_neg (fun h => hqv h.2.2))
  rw [sum_congr rfl hq, ← sum_filter,
    show (range (n + 1)).filter (· < v) = range v by ext; simp; omega,
    sum_min_eq, min_eq_left huv]

lemma ie4 (A B C D : Prop) [Decidable A] [Decidable B] [Decidable C] [Decidable D] :
    (if ¬ (A ∧ B) ∧ ¬ (C ∧ D) then (1 : ℚ) else 0) =
      1 - (if A then 1 else 0) * (if B then 1 else 0) -
        (if C then 1 else 0) * (if D then 1 else 0) +
        (if A ∧ C then 1 else 0) * (if B ∧ D then 1 else 0) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hD : D <;>
    simp [hA, hB, hC, hD]

def F (n p q : ℕ) : ℚ :=
  let u0 := min n (p + 1); let v0 := min n (q + 1)
  let u2 := min (n - 2) (p - 1); let v2 := min (n - 2) (q - 1)
  g (n + 1) (n + 1) * g (n + 1) (n + 1) - g u0 (n + 1) * g u2 (n + 1) -
    g v0 v0 * g v2 v2 + g u0 v0 * g u2 v2

lemma a_sum (n : ℕ) : (a n : ℚ) = ∑ q ∈ range (n + 1), ∑ p ∈ range (q + 1), F n p q := by
  have hc : a n = ∑ t : P n × P n × P n, if GoodT n t then 1 else 0 := by
    unfold a
    rw [Nat.card_congr (equivGood n), Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  rw [hc, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Fintype.sum_prod_type]
  trans (∑ r1 : P n, if (r1.1 : ℕ) ≤ r1.2 then F n r1.1 r1.2 else 0)
  · refine sum_congr rfl (fun r1 _ => ?_)
    rw [Fintype.sum_prod_type]
    split_ifs with hr1
    · set u0 := min n ((r1.1 : ℕ) + 1) with hu0; set v0 := min n ((r1.2 : ℕ) + 1) with hv0
      set u2 := min (n - 2) ((r1.1 : ℕ) - 1) with hu2; set v2 := min (n - 2) ((r1.2 : ℕ) - 1) with hv2
      have hterm : ∀ r0 r2 : P n,
          (if GoodT n (r1, r0, r2) then (1 : ℚ) else 0) =
            I r0 (n + 1) (n + 1) * I r2 (n + 1) (n + 1) - I r0 u0 (n + 1) * I r2 u2 (n + 1) -
            I r0 v0 v0 * I r2 v2 v2 + I r0 u0 v0 * I r2 u2 v2 := by
        intro r0 r2
        by_cases h0 : (r0.1 : ℕ) ≤ r0.2 <;> by_cases h2 : (r2.1 : ℕ) ≤ r2.2
        · simp only [I, GoodT, Bad, hr1, h0, h2, r0.1.2, r0.2.2, r2.1.2, r2.2.2,
            true_and, and_true, if_true, mul_one, ← hu0, ← hv0, ← hu2, ← hv2,
            show ((r0.1 : ℕ) < v0 ∧ (r0.2 : ℕ) < v0) ↔ (r0.2 : ℕ) < v0 by omega,
            show ((r2.1 : ℕ) < v2 ∧ (r2.2 : ℕ) < v2) ↔ (r2.2 : ℕ) < v2 by omega]
          exact ie4 _ _ _ _
        · simp [I, h2]
        · simp [I, h0]
        · simp [I, h0]
      have s := sum_pq n
      simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← sum_mul_sum]
      rw [s (n + 1) (n + 1) le_rfl le_rfl, s u0 (n + 1) (by omega) le_rfl,
        s u2 (n + 1) (by omega) le_rfl, s v0 v0 le_rfl (by omega),
        s v2 v2 le_rfl (by omega), s u0 v0 (by omega) (by omega), s u2 v2 (by omega) (by omega)]
      rfl
    · exact sum_eq_zero (fun _ _ => sum_eq_zero (fun _ _ => if_neg (fun h => hr1 h.1)))
  rw [Fintype.sum_prod_type, sum_comm, sum_fin2 (n + 1) (fun p q => if p ≤ q then F n p q else 0)]
  exact sum_congr rfl (fun q hq => by
    rw [mem_range] at hq
    rw [← sum_filter, show (range (n + 1)).filter (· ≤ q) = range (q + 1) by ext; simp; omega])

lemma sum_poly (k : ℕ) (a b c d e f : ℚ) :
    (∑ i ∈ range k, (a * (i : ℚ) ^ 5 + b * (i : ℚ) ^ 4 + c * (i : ℚ) ^ 3 +
      d * (i : ℚ) ^ 2 + e * (i : ℚ) + f)) =
    a * (k : ℚ) ^ 2 * (k - 1) ^ 2 * (2 * (k : ℚ) ^ 2 - 2 * k - 1) / 12 +
    b * (k : ℚ) * (k - 1) * (2 * k - 1) * (3 * (k : ℚ) ^ 2 - 3 * k - 1) / 30 +
    c * (k : ℚ) ^ 2 * (k - 1) ^ 2 / 4 + d * (k : ℚ) * (k - 1) * (2 * k - 1) / 6 +
    e * (k : ℚ) * (k - 1) / 2 + f * k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

lemma inner_eval (m q : ℕ) (hq : q ≤ m) :
    (∑ p ∈ range (q + 2), F (m + 2) p (q + 1)) =
      -(1 / 6 : ℚ) * (q : ℚ) ^ 5 + ((m : ℚ) / 4 - 1 / 2) * q ^ 4 +
      (-(m : ℚ) ^ 2 / 3 - 5 * m / 6 - 19 / 6) * q ^ 3 +
      (-(3 : ℚ) * m ^ 2 / 2 - 31 * m / 4 - 29 / 2) * q ^ 2 +
      ((m : ℚ) ^ 4 / 4 + 7 * m ^ 3 / 2 + 205 * m ^ 2 / 12 + 106 * m / 3 + 73 / 3) * q +
      ((m : ℚ) ^ 4 / 2 + 7 * m ^ 3 + 73 * m ^ 2 / 2 + 84 * m + 72) := by
  rw [sum_range_succ']
  have h0 : F (m + 2) 0 (q + 1) = g (m + 3) (m + 3) * g (m + 3) (m + 3) - g (q + 2) (q + 2) * g q q := by
    unfold F
    rw [show min (m + 2) 1 = 1 by omega, show min (m + 2) (q + 2) = q + 2 by omega,
      show min (m + 2 - 2) (0 - 1) = 0 by omega, show min (m + 2 - 2) (q + 1 - 1) = q by omega]
    simp [g]; ring
  have hs : ∀ p ∈ range (q + 1), F (m + 2) (p + 1) (q + 1) =
      (0 : ℚ) * (p : ℚ) ^ 5 + 0 * p ^ 4 + ((m : ℚ) - q + 2) * p ^ 3 +
      (-(m : ℚ) ^ 2 - 4 * m + q ^ 2 - 4) * p ^ 2 +
      (-2 * (m : ℚ) ^ 2 - 12 * m + 2 * q ^ 2 + 4 * q - 16) * p +
      ((m : ℚ) ^ 4 / 4 + 7 * m ^ 3 / 2 + 73 * m ^ 2 / 4 + 42 * m -
        (q : ℚ) ^ 4 / 4 - 3 * q ^ 3 / 2 - 11 * q ^ 2 / 4 - 3 * q / 2 + 36) := by
    intro p hp; rw [mem_range] at hp; unfold F
    rw [show min (m + 2) (p + 2) = p + 2 by omega, show min (m + 2) (q + 2) = q + 2 by omega,
      show min (m + 2 - 2) (p + 1 - 1) = p by omega, show min (m + 2 - 2) (q + 1 - 1) = q by omega]
    unfold g; push_cast; ring
  rw [h0, sum_congr rfl hs, sum_poly]; unfold g; push_cast; ring

theorem closed0 : ∀ n : ℕ, 2 ≤ n →
    (a n : ℚ) = (23 / 360) * (n : ℚ) ^ 6 + (27 / 40) * (n : ℚ) ^ 5 + (271 / 72) * (n : ℚ) ^ 4 +
      (65 / 8) * (n : ℚ) ^ 3 + (2101 / 180) * (n : ℚ) ^ 2 + (97 / 10) * (n : ℚ) - 1 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [a_sum, sum_range_succ, sum_range_succ', sum_range_one]
  have hq0 : F (m + 2) 0 0 = g (m + 3) (m + 3) * g (m + 3) (m + 3) := by unfold F; simp [g]; ring
  have h1 : min (m + 2) (m + 3) = m + 2 := by omega
  have h2 : min (m + 2 - 2) (m + 2 - 1) = m := by omega
  have htop : (∑ p ∈ range (m + 3), F (m + 2) p (m + 2)) =
      (∑ p ∈ range (m + 2), F (m + 2) p (m + 1)) +
      (g (m + 3) (m + 3) * g (m + 3) (m + 3) - g (m + 2) (m + 3) * g m (m + 3)) := by
    rw [sum_range_succ]
    congr 1
    · exact sum_congr rfl (fun p _ => by
        unfold F; rw [h1, h2, show min (m + 2) (m + 2) = m + 2 by omega,
          show min (m + 2 - 2) (m + 1 - 1) = m by omega])
    · unfold F; rw [h1, h2]; ring
  rw [hq0, htop, inner_eval m m le_rfl,
    sum_congr rfl (fun q hq => inner_eval m q (by rw [mem_range] at hq; omega)), sum_poly]
  unfold g; push_cast; ring

end A224013

open OMA.S_oeis_a224013 A224013 PowerSeries Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a224013.main := by
  have ha1 : (a 1 : ℚ) = 27 := by rw [a_sum]; simp [sum_range_succ, F, g]; norm_num
  have hdiff : ∀ k : ℕ, (a (k + 9) : ℚ) - 7 * a (k + 8) + 21 * a (k + 7) - 35 * a (k + 6) +
      35 * a (k + 5) - 21 * a (k + 4) + 7 * a (k + 3) - a (k + 2) = 0 := fun k => by
    have c (j : ℕ) (h : 2 ≤ j := by decide) := closed0 (k + j) (by omega)
    rw [c 9, c 8, c 7, c 6, c 5, c 4, c 3, c 2]; push_cast; ring
  refine ⟨fun n hn => ?_, ?_, closed0⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    apply Int.cast_injective (α := ℚ); push_cast; linear_combination hdiff k
  · rw [G, eq_mul_inv_iff_mul_eq (by simp)]
    set F' := mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
    refine (show _ = F' - C 7 * (X ^ 1 * F') + C 21 * (X ^ 2 * F') - C 35 * (X ^ 3 * F') +
        C 35 * (X ^ 4 * F') - C 21 * (X ^ 5 * F') + C 7 * (X ^ 6 * F') - X ^ 7 * F' by
      simp only [map_ofNat]; ring).trans (Eq.trans ?_ (show C 27 * X ^ 1 + C 27 * X ^ 2 -
        C 77 * X ^ 3 + C 176 * X ^ 4 - C 199 * X ^ 5 + C 129 * X ^ 6 - C 43 * X ^ 7 +
        C 6 * X ^ 8 = _ by simp only [map_ofNat]; ring))
    ext n
    simp only [F', map_sub, map_add, coeff_C_mul, coeff_mk, coeff_X_pow_mul', coeff_X_pow]
    by_cases hn : n ≤ 8
    · interval_cases n <;> simp [ha1, closed0] <;> norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
      simp; exact hdiff k
