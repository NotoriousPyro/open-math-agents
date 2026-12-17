import OMAStatements.S_oeis_a153367
set_option maxHeartbeats 4000000 in
section
set_option maxRecDepth 100000 in
section
open Real
open Finset

private def adjWalk : ℕ → Fin 9 → ℤ
  | 0, _ => 1
  | n + 1, b =>
    ∑ d : Fin 9, (if b.1 = d.1 + 1 ∨ d.1 = b.1 + 1 then 1 else 0) * adjWalk n d

private theorem initialRecurrence : ∀ b, adjWalk 5 b - 5 * adjWalk 3 b + 5 * adjWalk 1 b = 0 := by
  decide +kernel

open OMA.S_oeis_a153367 in
theorem OMA.solution : type_of% @OMA.S_oeis_a153367.main := by
  have Lcons : ∀ (n : ℕ) (b : Fin 9) (y : Fin (n + 1) → Fin 9),
      (∀ i : Fin (n + 1), (((Fin.cons b y : Fin (n + 2) → Fin 9) i.castSucc).1 = ((Fin.cons b y : Fin (n + 2) → Fin 9) i.succ).1 + 1 ∨ ((Fin.cons b y : Fin (n + 2) → Fin 9) i.succ).1 = ((Fin.cons b y : Fin (n + 2) → Fin 9) i.castSucc).1 + 1)) ↔
        ((b).1 = (y 0).1 + 1 ∨ (y 0).1 = (b).1 + 1) ∧ ∀ i : Fin n, ((y i.castSucc).1 = (y i.succ).1 + 1 ∨ (y i.succ).1 = (y i.castSucc).1 + 1) := by
    intro n b y
    constructor
    · intro h
      refine ⟨by simpa using h 0, fun i => ?_⟩
      have := h i.succ
      rw [← Fin.succ_castSucc] at this
      simpa using this
    · rintro ⟨h0, hy⟩ i
      refine Fin.cases ?_ (fun i' => ?_) i
      · simpa using h0
      · have := hy i'
        rw [← Fin.succ_castSucc]
        simpa using this
  obtain ⟨c, hc⟩ : ∃ c : (n : ℕ) → Fin 9 → ℤ, c = fun n b =>
      ((univ.filter (fun x : Fin (n + 1) → Fin 9 =>
        (∀ i : Fin n, ((x i.castSucc).1 = (x i.succ).1 + 1 ∨ (x i.succ).1 = (x i.castSucc).1 + 1)) ∧ x 0 = b)).card : ℤ) :=
    ⟨_, rfl⟩
  have L2 : ∀ b : Fin 9, c 0 b = 1 := by
    intro b
    rw [hc]
    beta_reduce
    have : (univ.filter (fun x : Fin (0 + 1) → Fin 9 =>
        (∀ i : Fin 0, ((x i.castSucc).1 = (x i.succ).1 + 1 ∨ (x i.succ).1 = (x i.castSucc).1 + 1)) ∧ x 0 = b)) = {fun _ => b} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨-, hx⟩
        funext i
        have hi : i = 0 := Fin.ext (by omega)
        rw [hi, hx]
      · rintro rfl
        exact ⟨fun i => i.elim0, rfl⟩
    rw [this]
    simp
  have L3 : ∀ (n : ℕ) (b : Fin 9), c (n + 1) b =
      ∑ a' : Fin 9, (if ((b).1 = (a').1 + 1 ∨ (a').1 = (b).1 + 1) then 1 else 0) * c n a' := by
    intro n b
    rw [hc]
    simp only
    rw [card_eq_sum_card_fiberwise (f := fun x => x (Fin.succ 0)) (t := univ)
      (fun _ _ => mem_coe.2 (mem_univ _))]
    push_cast
    refine sum_congr rfl (fun a' _ => ?_)
    rw [filter_filter]
    split_ifs with h
    · rw [one_mul]
      congr 1
      refine card_nbij' (fun x => Fin.tail x) (fun y => Fin.cons b y) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
        obtain ⟨⟨hg, h0⟩, h1⟩ := hx
        rw [← Fin.cons_self_tail x, h0] at hg
        exact ⟨((Lcons n b _).1 hg).2, h1⟩
      · intro y hy
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
        obtain ⟨hg, h0⟩ := hy
        refine ⟨⟨(Lcons n b y).2 ⟨h0 ▸ h, hg⟩, rfl⟩, h0⟩
      · intro x hx
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
        obtain ⟨⟨hg, h0⟩, h1⟩ := hx
        show Fin.cons b (Fin.tail x) = x
        rw [← h0]
        exact Fin.cons_self_tail x
      · intro y hy
        simp
    · rw [zero_mul]
      have : (univ.filter (fun x : Fin (n + 1 + 1) → Fin 9 =>
          ((∀ i : Fin (n + 1), ((x i.castSucc).1 = (x i.succ).1 + 1 ∨ (x i.succ).1 = (x i.castSucc).1 + 1)) ∧ x 0 = b) ∧
            x (Fin.succ 0) = a')) = ∅ := by
        ext x
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        rintro ⟨⟨hg, h0⟩, h1⟩
        rw [← Fin.cons_self_tail x, h0] at hg
        have := (Lcons n b _).1 hg
        exact h (h1 ▸ this.1)
      rw [this]
      simp
  have L1 : ∀ k : ℕ, (a (k + 1) : ℤ) = ∑ b : Fin 9, (if b.1 % 2 = 1 then c (2 * k) b else 0) := by
    intro k
    have e : a (k + 1) = (univ.filter fun p : Fin (2 * k + 1) → Fin 9 =>
        (∀ i j : Fin (2 * k + 1), j.1 = i.1 + 1 →
          (p i).1 = (p j).1 + 1 ∨ (p j).1 = (p i).1 + 1) ∧
        ∀ i : Fin (2 * k + 1), (i.1 + (p i).1) % 2 = 1).card := rfl
    have e2 : (univ.filter fun p : Fin (2 * k + 1) → Fin 9 =>
        (∀ i j : Fin (2 * k + 1), j.1 = i.1 + 1 →
          (p i).1 = (p j).1 + 1 ∨ (p j).1 = (p i).1 + 1) ∧
        ∀ i : Fin (2 * k + 1), (i.1 + (p i).1) % 2 = 1) =
        (univ.filter fun x : Fin (2 * k + 1) → Fin 9 =>
          (∀ i : Fin (2 * k), ((x i.castSucc).1 = (x i.succ).1 + 1 ∨ (x i.succ).1 = (x i.castSucc).1 + 1)) ∧ (x 0).1 % 2 = 1) := by
      apply filter_congr
      intro x _
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun i => h1 i.castSucc i.succ (by simp), ?_⟩
        have := h2 0
        simpa using this
      · rintro ⟨h1, h2⟩
        have hadj : ∀ i j : Fin (2 * k + 1), j.1 = i.1 + 1 →
            (x i).1 = (x j).1 + 1 ∨ (x j).1 = (x i).1 + 1 := by
          intro i j hij
          have hi : i.1 < 2 * k := by omega
          have := h1 ⟨i.1, hi⟩
          have e1 : (⟨i.1, hi⟩ : Fin (2 * k)).castSucc = i := Fin.ext rfl
          have e2 : (⟨i.1, hi⟩ : Fin (2 * k)).succ = j := Fin.ext (by simp [hij])
          rw [e1, e2] at this
          exact this
        refine ⟨hadj, ?_⟩
        have hpar : ∀ (m : ℕ) (hm : m < 2 * k + 1), (m + (x ⟨m, hm⟩).1) % 2 = 1 := by
          intro m
          induction m with
          | zero =>
            intro hm
            have : (⟨0, hm⟩ : Fin (2 * k + 1)) = 0 := Fin.ext rfl
            rw [this]
            omega
          | succ m ih =>
            intro hm
            have h3 := ih (by omega)
            have h4 := hadj ⟨m, by omega⟩ ⟨m + 1, hm⟩ rfl
            omega
        intro i
        exact hpar i.1 i.isLt
    rw [e, e2, card_eq_sum_card_fiberwise (f := fun x => x 0) (t := univ)
      (fun _ _ => mem_coe.2 (mem_univ _)), hc]
    push_cast
    refine sum_congr rfl (fun b _ => ?_)
    rw [filter_filter]
    split_ifs with hb
    · congr 2
      apply filter_congr
      intro x _
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, h3 ▸ hb⟩, h3⟩
    · have : (univ.filter fun x : Fin (2 * k + 1) → Fin 9 =>
          ((∀ i : Fin (2 * k), ((x i.castSucc).1 = (x i.succ).1 + 1 ∨ (x i.succ).1 = (x i.castSucc).1 + 1)) ∧ (x 0).1 % 2 = 1) ∧ x 0 = b) = ∅ := by
        ext x
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        rintro ⟨⟨-, h2⟩, h3⟩
        exact hb (h3 ▸ h2)
      rw [this]
      simp
  have table (n : ℕ) (b : Fin 9) : c n b = adjWalk n b := by
    induction n generalizing b with
    | zero => exact L2 b
    | succ n ih => rw [L3, adjWalk]; simp only [ih]
  have hrec : ∀ (n : ℕ) (b : Fin 9), c (n + 5) b - 5 * c (n + 3) b + 5 * c (n + 1) b = 0 := by
    intro n
    induction n with
    | zero =>
      intro b
      simpa only [Nat.zero_add, table] using initialRecurrence b
    | succ n ih =>
      intro b
      show c (n + 5 + 1) b - 5 * c (n + 3 + 1) b + 5 * c (n + 1 + 1) b = 0
      rw [L3 (n + 5) b, L3 (n + 3) b, L3 (n + 1) b]
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_eq_zero (fun a' _ => ?_)
      have := ih a'
      generalize (if ((b).1 = (a').1 + 1 ∨ (a').1 = (b).1 + 1) then (1 : ℤ) else 0) = m
      linear_combination m * this
  have ha1 : (a 1 : ℤ) = 4 := by
    rw [show a 1 = a (0 + 1) from rfl, L1]
    simp only [table]
    decide +kernel
  have ha2 : (a 2 : ℤ) = 14 := by
    rw [show a 2 = a (1 + 1) from rfl, L1]
    simp only [table]
    decide +kernel
  have ha3 : (a 3 : ℤ) = 50 := by
    rw [show a 3 = a (2 + 1) from rfl, L1]
    simp only [table]
    decide +kernel
  have hR3 : ∀ n : ℕ, (a (n + 3) : ℤ) = 5 * a (n + 2) - 5 * a (n + 1) := by
    intro n
    cases n with
    | zero => rw [ha1, ha2, ha3]; norm_num
    | succ k =>
      rw [show k + 1 + 3 = (k + 3) + 1 from rfl, show k + 1 + 2 = (k + 2) + 1 from rfl,
        show k + 1 + 1 = (k + 1) + 1 from rfl, L1, L1, L1,
        show 2 * (k + 3) = 2 * k + 1 + 5 by ring, show 2 * (k + 2) = 2 * k + 1 + 3 by ring,
        show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
      rw [← sub_eq_zero, mul_sum, mul_sum, ← sum_sub_distrib,
        ← sum_sub_distrib]
      refine sum_eq_zero (fun b _ => ?_)
      have := hrec (2 * k + 1) b
      split_ifs
      · linear_combination this
      · ring
  clear table hrec L1 L2 L3 Lcons hc
  have hs : sqrt 5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have hs0 : sqrt 5 ≠ 0 := (sqrt_pos.2 (by norm_num)).ne'
  obtain ⟨s, hsdef⟩ : ∃ s, sqrt 5 = s := ⟨_, rfl⟩
  rw [hsdef] at hs hs0 ⊢
  have hg : ∀ n : ℕ, ((2 : ℝ) ^ n)⁻¹ * ((5 - s) ^ n * (-5 + 3 * s) +
      (5 + s) ^ n * (5 + 3 * s)) / (5 * s) =
      ((5 - s) / 2) ^ n * ((-5 + 3 * s) / (5 * s)) + ((5 + s) / 2) ^ n * ((5 + 3 * s) / (5 * s)) := by
    intro n
    rw [div_pow, div_pow]
    field_simp
  have hu : ((5 - s) / 2) ^ 2 = 5 * ((5 - s) / 2) - 5 := by linear_combination (1 / 4 : ℝ) * hs
  have hv : ((5 + s) / 2) ^ 2 = 5 * ((5 + s) / 2) - 5 := by linear_combination (1 / 4 : ℝ) * hs
  have hcl : ∀ n : ℕ,
      (a (n + 1) : ℝ) = ((5 - s) / 2) ^ (n + 1) * ((-5 + 3 * s) / (5 * s)) +
        ((5 + s) / 2) ^ (n + 1) * ((5 + 3 * s) / (5 * s)) ∧
      (a (n + 2) : ℝ) = ((5 - s) / 2) ^ (n + 2) * ((-5 + 3 * s) / (5 * s)) +
        ((5 + s) / 2) ^ (n + 2) * ((5 + 3 * s) / (5 * s)) := by
    intro n
    induction n with
    | zero =>
      have e1 : (a 1 : ℝ) = 4 := mod_cast ha1
      have e2 : (a 2 : ℝ) = 14 := mod_cast ha2
      constructor
      · rw [e1]
        field_simp
        ring
      · rw [e2]
        field_simp
        linear_combination (-3 / 2 * s) * hs
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h3 : (a (n + 3) : ℝ) = 5 * a (n + 2) - 5 * a (n + 1) := by exact_mod_cast hR3 n
      rw [show n + 1 + 2 = n + 3 from rfl, h3, ih.1, ih.2]
      linear_combination (-((5 - s) / 2) ^ (n + 1) * ((-5 + 3 * s) / (5 * s))) * hu +
        (-((5 + s) / 2) ^ (n + 1) * ((5 + 3 * s) / (5 * s))) * hv
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [hg]
    exact (hcl k).1
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    exact hR3 k
