import OMAStatements.S_mo_467258
open Finset

open scoped BigOperators
open OMA.S_mo_467258

namespace MO467258Disproof

/-! ### Part 1: Finite Affine Plane `𝔽_p²` -/

abbrev Pt (p : ℕ) := ZMod p × ZMod p

/-- Lines in `𝔽_p²`: `inl (m, b)` is `y = m*x + b`; `inr c` is `x = c`. -/
abbrev Line (p : ℕ) := (ZMod p × ZMod p) ⊕ ZMod p

def onLine {p : ℕ} (ℓ : Line p) (x : Pt p) : Prop :=
  match ℓ with
  | Sum.inl (m, b) => x.2 = m * x.1 + b
  | Sum.inr c => x.1 = c

instance {p : ℕ} [NeZero p] (ℓ : Line p) (x : Pt p) : Decidable (onLine ℓ x) := by
  cases ℓ with
  | inl mb => exact inferInstanceAs (Decidable (x.2 = mb.1 * x.1 + mb.2))
  | inr c => exact inferInstanceAs (Decidable (x.1 = c))

def linePts {p : ℕ} [NeZero p] (ℓ : Line p) : Finset (Pt p) :=
  univ.filter (onLine ℓ)

private lemma card_linePts {p : ℕ} [NeZero p] (ℓ : Line p) : (linePts ℓ).card = p := by
  cases ℓ with
  | inl mb =>
    rcases mb with ⟨m, b⟩
    have hbij : linePts (Sum.inl (m, b)) = univ.image (fun x : ZMod p => (x, m * x + b)) := by
      ext ⟨x, y⟩
      simp only [linePts, mem_filter, mem_univ, true_and, onLine, mem_image]
      constructor
      · intro hy; exact ⟨x, Prod.ext rfl hy.symm⟩
      · rintro ⟨x', hx'⟩; rcases Prod.mk.inj hx' with ⟨rfl, rfl⟩; rfl
    rw [hbij, card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1),
      card_univ, ZMod.card]
  | inr c =>
    have hbij : linePts (Sum.inr c) = univ.image (fun y : ZMod p => (c, y)) := by
      ext ⟨x, y⟩
      simp only [linePts, mem_filter, mem_univ, true_and, onLine, mem_image]
      constructor
      · intro hx; exact ⟨y, Prod.ext hx.symm rfl⟩
      · rintro ⟨y', hy'⟩; rcases Prod.mk.inj hy' with ⟨rfl, rfl⟩; rfl
    rw [hbij, card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2),
      card_univ, ZMod.card]

private lemma card_lines_through {p : ℕ} [NeZero p] (x : Pt p) :
    (univ.filter (fun ℓ : Line p => onLine ℓ x)).card = p + 1 := by
  let f : Option (ZMod p) → Line p := fun o =>
    match o with
    | some m => Sum.inl (m, x.2 - m * x.1)
    | none => Sum.inr x.1
  have hbij : univ.filter (fun ℓ : Line p => onLine ℓ x) = univ.image f := by
    ext ℓ
    simp only [mem_filter, mem_univ, true_and, mem_image]
    cases ℓ with
    | inl mb =>
      rcases mb with ⟨m, b⟩
      simp only [onLine]
      constructor
      · intro h
        refine ⟨some m, ?_⟩
        simp only [f, Sum.inl.injEq, Prod.mk.injEq, true_and]
        rw [h]; ring
      · rintro ⟨o, ho⟩
        cases o with
        | none => simp [f] at ho
        | some m' =>
          simp only [f, Sum.inl.injEq, Prod.mk.injEq] at ho
          rcases ho with ⟨rfl, rfl⟩
          ring
    | inr c =>
      simp only [onLine]
      constructor
      · intro h; exact ⟨none, by simp [f, h]⟩
      · rintro ⟨o, ho⟩
        cases o with
        | none => simpa [f] using ho
        | some m' => simp [f] at ho
  have hf_inj : Function.Injective f := by
    intro o₁ o₂ h
    cases o₁ <;> cases o₂ <;> simp [f] at h ⊢
    exact h.1
  rw [hbij, card_image_of_injective _ hf_inj, card_univ, Fintype.card_option, ZMod.card]

private lemma existsUnique_line {p : ℕ} [Fact p.Prime] {x y : Pt p} (hxy : x ≠ y) :
    ∃! ℓ : Line p, onLine ℓ x ∧ onLine ℓ y := by
  by_cases hx : x.1 = y.1
  · refine ⟨Sum.inr x.1, ⟨rfl, hx.symm⟩, ?_⟩
    intro ℓ ⟨h1, h2⟩
    cases ℓ with
    | inr c => simp only [onLine] at h1; rw [h1]
    | inl mb =>
      rcases mb with ⟨m, b⟩
      simp only [onLine] at h1 h2
      rw [← hx] at h2
      exact absurd (Prod.ext hx (h1.trans h2.symm)) hxy
  · have hsub : x.1 - y.1 ≠ 0 := sub_ne_zero.mpr hx
    let m : ZMod p := (x.2 - y.2) * (x.1 - y.1)⁻¹
    let b : ZMod p := x.2 - m * x.1
    refine ⟨Sum.inl (m, b), ⟨?_, ?_⟩, ?_⟩
    · simp only [onLine, b]; ring
    · simp only [onLine, b]
      have hm : m * (x.1 - y.1) = x.2 - y.2 := by
        simp only [m, mul_assoc, inv_mul_cancel₀ hsub, mul_one]
      linear_combination hm
    · intro ℓ ⟨h1, h2⟩
      cases ℓ with
      | inr c =>
        simp only [onLine] at h1 h2
        exact absurd (h1.trans h2.symm) hx
      | inl mb =>
        rcases mb with ⟨m', b'⟩
        simp only [onLine] at h1 h2
        have hdiff : x.2 - y.2 = m' * (x.1 - y.1) := by linear_combination h1 - h2
        have hm' : m' = m := by
          simp only [m, hdiff, mul_assoc, mul_inv_cancel₀ hsub, mul_one]
        have hb' : b' = b := by
          simp only [b, ← hm']; linear_combination -h1
        rw [hm', hb']

/-! ### Part 2: Lemma 7.1 (Incidence Double Counting + Cauchy–Schwarz) -/

private lemma incidence_identities {p : ℕ} [Fact p.Prime] (T : Finset (Pt p)) :
    (∑ ℓ : Line p, (T ∩ linePts ℓ).card = T.card * (p + 1)) ∧
    (∑ ℓ : Line p, (T ∩ linePts ℓ).card * ((T ∩ linePts ℓ).card - 1) = T.card * (T.card - 1)) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  constructor
  · calc
      ∑ ℓ : Line p, (T ∩ linePts ℓ).card
          = ∑ ℓ : Line p, ∑ x ∈ T, if onLine ℓ x then 1 else 0 := by
              congr 1; ext ℓ
              rw [sum_boole, Nat.cast_id]
              congr 1; ext x; simp [linePts]
      _ = ∑ x ∈ T, ∑ ℓ : Line p, if onLine ℓ x then 1 else 0 := sum_comm
      _ = ∑ x ∈ T, (p + 1) := by
            congr 1; ext x
            rw [sum_boole, Nat.cast_id, card_lines_through]
      _ = T.card * (p + 1) := by simp
  · have hpair : ∀ s : Finset (Pt p),
        s.card * (s.card - 1) = ((s ×ˢ s).filter (fun xy => xy.1 ≠ xy.2)).card := by
      intro s
      have hdisj : Disjoint ((s ×ˢ s).filter (fun xy => xy.1 ≠ xy.2))
          ((s ×ˢ s).filter (fun xy => xy.1 = xy.2)) :=
        disjoint_filter.mpr (fun _ _ h1 h2 => h1 h2)
      have hunion : (s ×ˢ s).filter (fun xy => xy.1 ≠ xy.2) ∪
          (s ×ˢ s).filter (fun xy => xy.1 = xy.2) = s ×ˢ s := by
        ext xy; simp; tauto
      have hdiag : ((s ×ˢ s).filter (fun xy => xy.1 = xy.2)).card = s.card := by
        have hbij : (s ×ˢ s).filter (fun xy => xy.1 = xy.2) = s.image (fun x => (x, x)) := by
          ext ⟨x, y⟩; simp only [mem_filter, mem_product, mem_image]
          constructor
          · rintro ⟨⟨hx, _⟩, rfl⟩; exact ⟨x, hx, rfl⟩
          · rintro ⟨z, hz, h⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨⟨hz, hz⟩, rfl⟩
        rw [hbij, card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]
      have htot := card_union_of_disjoint hdisj
      rw [hunion, card_product, hdiag] at htot
      cases hsc : s.card with
      | zero => rw [hsc] at htot; omega
      | succ k => rw [hsc] at htot; simp only [Nat.add_sub_cancel]; nlinarith
    rw [hpair T]
    calc
      ∑ ℓ : Line p, (T ∩ linePts ℓ).card * ((T ∩ linePts ℓ).card - 1)
          = ∑ ℓ : Line p, (((T ∩ linePts ℓ) ×ˢ (T ∩ linePts ℓ)).filter (fun xy => xy.1 ≠ xy.2)).card := by
              congr 1; ext ℓ; exact hpair _
      _ = ∑ ℓ : Line p, ∑ xy ∈ (T ×ˢ T).filter (fun xy => xy.1 ≠ xy.2),
            if onLine ℓ xy.1 ∧ onLine ℓ xy.2 then 1 else 0 := by
              congr 1; ext ℓ
              rw [sum_boole, Nat.cast_id]
              congr 1; ext ⟨x, y⟩
              simp [linePts]; tauto
      _ = ∑ xy ∈ (T ×ˢ T).filter (fun xy => xy.1 ≠ xy.2),
            ∑ ℓ : Line p, if onLine ℓ xy.1 ∧ onLine ℓ xy.2 then 1 else 0 := sum_comm
      _ = ∑ xy ∈ (T ×ˢ T).filter (fun xy => xy.1 ≠ xy.2), 1 := by
            apply sum_congr rfl
            rintro ⟨x, y⟩ hmem
            have hne : x ≠ y := (mem_filter.mp hmem).2
            obtain ⟨ℓ₀, hℓ₀, huniq⟩ := existsUnique_line hne
            rw [sum_boole, Nat.cast_id]
            have hsing : univ.filter (fun ℓ : Line p => onLine ℓ x ∧ onLine ℓ y) = {ℓ₀} := by
              ext ℓ; simp only [mem_filter, mem_univ, true_and, mem_singleton]
              exact ⟨huniq ℓ, fun h => h ▸ hℓ₀⟩
            rw [hsing, card_singleton]
      _ = ((T ×ˢ T).filter (fun xy => xy.1 ≠ xy.2)).card := by simp

private lemma many_short_traces {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (T : Finset (Pt p)) (hT_lo : 2 * p ≤ T.card) (hT_hi : T.card ≤ 4 * p) :
    (p + 1) ^ 2 ≤ 12 * (univ.filter (fun ℓ : Line p =>
      2 ≤ (T ∩ linePts ℓ).card ∧ (T ∩ linePts ℓ).card ≤ 47)).card := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨hsum1, hsum2⟩ := incidence_identities T
  let j : Line p → ℕ := fun ℓ => (T ∩ linePts ℓ).card
  have hsq : ∑ ℓ : Line p, j ℓ ^ 2 = T.card * (T.card + p) := by
    have hsplit : ∑ ℓ : Line p, j ℓ ^ 2 =
        (∑ ℓ : Line p, j ℓ * (j ℓ - 1)) + ∑ ℓ : Line p, j ℓ := by
      rw [← sum_add_distrib]
      congr 1; ext ℓ
      cases h : j ℓ with
      | zero => simp
      | succ k => simp [Nat.succ_sub_one]; ring
    rw [hsplit, hsum2, hsum1]
    have ht1 : 1 ≤ T.card := by omega
    zify [ht1]
    ring
  let Nset := univ.filter (fun ℓ : Line p => 2 ≤ j ℓ)
  let Hset := univ.filter (fun ℓ : Line p => 48 ≤ j ℓ)
  let Sset := univ.filter (fun ℓ : Line p => 2 ≤ j ℓ ∧ j ℓ ≤ 47)
  have hcard_lines : Fintype.card (Line p) = p ^ 2 + p := by
    simp [Line, ZMod.card, sq]
  have hsumN : (p + 1) * (T.card - p) ≤ ∑ ℓ ∈ Nset, j ℓ := by
    have hcomp : ∑ ℓ ∈ univ \ Nset, j ℓ ≤ p ^ 2 + p := by
      calc
        ∑ ℓ ∈ univ \ Nset, j ℓ ≤ ∑ _ℓ ∈ univ \ Nset, 1 := by
          apply sum_le_sum
          intro ℓ hℓ
          simp only [mem_sdiff, mem_univ, true_and, Nset, mem_filter] at hℓ
          omega
        _ = (univ \ Nset).card := by simp
        _ ≤ Fintype.card (Line p) := card_le_univ _
        _ = p ^ 2 + p := hcard_lines
    have htot : (∑ ℓ ∈ Nset, j ℓ) + ∑ ℓ ∈ univ \ Nset, j ℓ = T.card * (p + 1) := by
      rw [add_comm, sum_sdiff (subset_univ Nset), hsum1]
    have : T.card * (p + 1) = (p + 1) * (T.card - p) + (p ^ 2 + p) := by
      zify [show p ≤ T.card by omega]; ring
    omega
  have hcs : (∑ ℓ ∈ Nset, j ℓ) ^ 2 ≤ Nset.card * ∑ ℓ ∈ Nset, j ℓ ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq Nset (fun _ => (1 : ℤ)) (fun ℓ => (j ℓ : ℤ))
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h
  have hN_bound : (p + 1) ^ 2 ≤ 6 * Nset.card := by
    have h1 : ((p + 1) * (T.card - p)) ^ 2 ≤ Nset.card * (T.card * (T.card + p)) := by
      calc
        ((p + 1) * (T.card - p)) ^ 2 ≤ (∑ ℓ ∈ Nset, j ℓ) ^ 2 := Nat.pow_le_pow_left hsumN 2
        _ ≤ Nset.card * ∑ ℓ ∈ Nset, j ℓ ^ 2 := hcs
        _ ≤ Nset.card * ∑ ℓ : Line p, j ℓ ^ 2 :=
              Nat.mul_le_mul_left _ (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))
        _ = Nset.card * (T.card * (T.card + p)) := by rw [hsq]
    have h2 : T.card ≤ 2 * (T.card - p) := by omega
    have h3 : 2 * (T.card + p) ≤ 3 * T.card := by omega
    have h2sq : T.card ^ 2 ≤ 4 * (T.card - p) ^ 2 := by nlinarith
    have h4 : (p + 1) ^ 2 * T.card ^ 2 ≤ 6 * Nset.card * T.card ^ 2 := by
      calc
        (p + 1) ^ 2 * T.card ^ 2 ≤ (p + 1) ^ 2 * (4 * (T.card - p) ^ 2) := Nat.mul_le_mul_left _ h2sq
        _ = 4 * ((p + 1) * (T.card - p)) ^ 2 := by ring
        _ ≤ 4 * (Nset.card * (T.card * (T.card + p))) := Nat.mul_le_mul_left 4 h1
        _ = 2 * Nset.card * T.card * (2 * (T.card + p)) := by ring
        _ ≤ 2 * Nset.card * T.card * (3 * T.card) := Nat.mul_le_mul_left _ h3
        _ = 6 * Nset.card * T.card ^ 2 := by ring
    have hT2 : 0 < T.card ^ 2 := by nlinarith
    exact Nat.le_of_mul_le_mul_right h4 hT2
  have hH_bound : 12 * Hset.card ≤ p * (p + 1) := by
    have h1 : 48 * Hset.card ≤ ∑ ℓ : Line p, j ℓ := by
      calc
        48 * Hset.card = ∑ _ℓ ∈ Hset, 48 := by simp [mul_comm]
        _ ≤ ∑ ℓ ∈ Hset, j ℓ := sum_le_sum (fun ℓ hℓ => (mem_filter.mp hℓ).2)
        _ ≤ ∑ ℓ : Line p, j ℓ := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    rw [hsum1] at h1
    nlinarith
  have hN_split : Nset.card = Sset.card + Hset.card := by
    have hdisj : Disjoint Sset Hset :=
      disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have hunion : Sset ∪ Hset = Nset := by
      ext ℓ; simp only [mem_union, Sset, Hset, Nset, mem_filter, mem_univ, true_and]
      omega
    rw [← hunion, card_union_of_disjoint hdisj]
  have hlt : p * (p + 1) < (p + 1) ^ 2 := by nlinarith
  change (p + 1) ^ 2 ≤ 12 * Sset.card
  nlinarith

/-! ### Part 3: Lemma 7.2 (First-Moment Counting in Pure `ℕ`) -/

abbrev Marking (p w : ℕ) [NeZero p] :=
  (ℓ : Line p) → { s : Finset (Pt p) // s ⊆ linePts ℓ ∧ s.card = w }

noncomputable instance {p w : ℕ} [NeZero p] : Fintype (Marking p w) := by
  unfold Marking; infer_instance

def Admissible {p w : ℕ} [NeZero p] (m : Marking p w) (T : Finset (Pt p)) : Prop :=
  ∀ ℓ : Line p, 2 ≤ (T ∩ linePts ℓ).card → (T ∩ (m ℓ).1).Nonempty

private lemma card_subsets_hit {p w : ℕ} [NeZero p] (hp : 1 ≤ p) (hw : 1 ≤ w) (hwp : w ≤ p)
    (ℓ : Line p) (A : Finset (Pt p)) (hA : A ⊆ linePts ℓ) :
    p * ((linePts ℓ).powersetCard w |>.filter (fun s => (A ∩ s).Nonempty)).card ≤
      A.card * w * p.choose w := by
  have hcardℓ : (linePts ℓ).card = p := card_linePts ℓ
  -- Union bound over x ∈ A
  have hsub : ((linePts ℓ).powersetCard w).filter (fun s => (A ∩ s).Nonempty) ⊆
      A.biUnion (fun x => ((linePts ℓ).powersetCard w).filter (fun s => x ∈ s)) := by
    intro s hs
    simp only [mem_filter, mem_biUnion] at hs ⊢
    rcases hs.2 with ⟨x, hx⟩
    rw [mem_inter] at hx
    exact ⟨x, hx.1, hs.1, hx.2⟩
  have h1 : (((linePts ℓ).powersetCard w).filter (fun s => (A ∩ s).Nonempty)).card ≤
      ∑ x ∈ A, (((linePts ℓ).powersetCard w).filter (fun s => x ∈ s)).card :=
    (card_le_card hsub).trans card_biUnion_le
  -- For each x ∈ A ⊆ linePts ℓ, exact count is (p - 1).choose (w - 1)
  have hsingle : ∀ x ∈ A, (((linePts ℓ).powersetCard w).filter (fun s => x ∈ s)).card =
      (p - 1).choose (w - 1) := by
    intro x hx
    have hxℓ : x ∈ linePts ℓ := hA hx
    have hbij : ((linePts ℓ).powersetCard w).filter (fun s => x ∈ s) =
        (((linePts ℓ).erase x).powersetCard (w - 1)).image (insert x) := by
      ext s
      simp only [mem_filter, mem_powersetCard, mem_image]
      constructor
      · rintro ⟨⟨hs_sub, hs_card⟩, hxs⟩
        refine ⟨s.erase x, ⟨?_, ?_⟩, insert_erase hxs⟩
        · exact erase_subset_erase x hs_sub
        · rw [card_erase_of_mem hxs, hs_card]
      · rintro ⟨t, ⟨ht_sub, ht_card⟩, rfl⟩
        have hxt : x ∉ t := fun h => (mem_erase.mp (ht_sub h)).1 rfl
        refine ⟨⟨insert_subset hxℓ (ht_sub.trans (erase_subset x _)), ?_⟩,
          mem_insert_self x t⟩
        rw [card_insert_of_notMem hxt, ht_card]; omega
    rw [hbij, card_image_of_injOn]
    · rw [card_powersetCard, card_erase_of_mem hxℓ, hcardℓ]
    · intro t₁ ht₁ t₂ ht₂ heq
      have ht₁' : x ∉ t₁ := fun h => (mem_erase.mp ((mem_powersetCard.mp ht₁).1 h)).1 rfl
      have ht₂' : x ∉ t₂ := fun h => (mem_erase.mp ((mem_powersetCard.mp ht₂).1 h)).1 rfl
      have := congr_arg (fun s => s.erase x) heq
      simpa [erase_insert ht₁', erase_insert ht₂'] using this
  have hsum_eq : ∑ x ∈ A, (((linePts ℓ).powersetCard w).filter (fun s => x ∈ s)).card =
      A.card * (p - 1).choose (w - 1) := by
    rw [sum_congr rfl hsingle, sum_const, smul_eq_mul]
  have hchoose : p * (p - 1).choose (w - 1) = w * p.choose w := by
    have h := Nat.add_one_mul_choose_eq (p - 1) (w - 1)
    rw [Nat.sub_add_cancel hp, Nat.sub_add_cancel hw] at h
    linarith
  calc
    p * (((linePts ℓ).powersetCard w).filter (fun s => (A ∩ s).Nonempty)).card
        ≤ p * (A.card * (p - 1).choose (w - 1)) := Nat.mul_le_mul_left p (hsum_eq ▸ h1)
    _ = A.card * (p * (p - 1).choose (w - 1)) := by ring
    _ = A.card * (w * p.choose w) := by rw [hchoose]
    _ = A.card * w * p.choose w := by ring

private lemma exists_good_marking {p : ℕ} [Fact p.Prime] (hp : 10 ^ 10 ≤ p) :
    let w := Nat.sqrt (2 * p) + 2
    ∃ m : Marking p w, ∀ T : Finset (Pt p), 2 * p ≤ T.card → T.card ≤ 4 * p → ¬ Admissible m T := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro w
  have hw_lo : 4 ≤ w := by
    have : 2 ≤ Nat.sqrt (2 * p) := Nat.le_sqrt.mpr (by omega)
    omega
  have hw_sq : w ^ 2 ≤ 3 * p := by
    have hsq : Nat.sqrt (2 * p) ^ 2 ≤ 2 * p := by rw [sq]; exact Nat.sqrt_le (2 * p)
    have hs_le : 4 * Nat.sqrt (2 * p) + 4 ≤ p := by
      have : Nat.sqrt (2 * p) ≤ p / 5 := by
        by_contra hlt
        have h1 : (p / 5 + 1) * (p / 5 + 1) ≤ 2 * p := Nat.le_sqrt.mp (by omega)
        have h2 := Nat.div_add_mod p 5
        have h3 : p % 5 < 5 := Nat.mod_lt p (by omega)
        nlinarith
      omega
    have : w ^ 2 = Nat.sqrt (2 * p) ^ 2 + 4 * Nat.sqrt (2 * p) + 4 := by dsimp [w]; ring
    omega
  have hwp : w ≤ p := by nlinarith
  have h47w : (47 * w) ^ 4 < p ^ 3 := by
    have h1 : (47 * w) ^ 2 ≤ 47 ^ 2 * (3 * p) := by nlinarith
    have h2 : (47 * w) ^ 4 ≤ (47 ^ 2 * 3) ^ 2 * p ^ 2 := by nlinarith
    have h3 : (47 ^ 2 * 3) ^ 2 < p := by omega
    nlinarith
  -- Cardinality of Marking p w
  have hcard_fiber : ∀ ℓ : Line p,
      Fintype.card { s : Finset (Pt p) // s ⊆ linePts ℓ ∧ s.card = w } = p.choose w := by
    intro ℓ
    rw [Fintype.card_subtype]
    have heq : univ.filter (fun s : Finset (Pt p) => s ⊆ linePts ℓ ∧ s.card = w) =
        (linePts ℓ).powersetCard w := by
      ext s; simp [mem_powersetCard]
    rw [heq, card_powersetCard, card_linePts]
  have hcard_mark : Fintype.card (Marking p w) = (p.choose w) ^ (p ^ 2 + p) := by
    unfold Marking
    rw [Fintype.card_pi]
    simp_rw [hcard_fiber]
    rw [prod_const, card_univ]
    have : Fintype.card (Line p) = p ^ 2 + p := by simp [Line, ZMod.card, sq]
    rw [this]
  let K : ℕ := p ^ 2 / 48
  have h4K : 4 * K ≤ p ^ 2 / 12 := by omega
  -- Bound markings admitting a fixed T of size 2p ≤ |T| ≤ 4p
  have hbad_T : ∀ T : Finset (Pt p), 2 * p ≤ T.card → T.card ≤ 4 * p →
      p ^ (4 * K) * (univ.filter (fun m : Marking p w => Admissible m T)).card ≤
        (47 * w) ^ (4 * K) * Fintype.card (Marking p w) := by
    intro T hT_lo hT_hi
    let Sfull := univ.filter (fun ℓ : Line p =>
      2 ≤ (T ∩ linePts ℓ).card ∧ (T ∩ linePts ℓ).card ≤ 47)
    have hSfull : (p + 1) ^ 2 ≤ 12 * Sfull.card := many_short_traces (by omega) T hT_lo hT_hi
    have h4K_le : 4 * K ≤ Sfull.card := by
      have : p ^ 2 ≤ (p + 1) ^ 2 := by nlinarith
      omega
    obtain ⟨S, hS_sub, hS_card⟩ := exists_subset_card_eq h4K_le
    -- If m is admissible for T, then for every ℓ ∈ S, (T ∩ (m ℓ).1).Nonempty
    let goodFib : (ℓ : Line p) → Finset { s : Finset (Pt p) // s ⊆ linePts ℓ ∧ s.card = w } := fun ℓ =>
      if ℓ ∈ S then univ.filter (fun s => ((T ∩ linePts ℓ) ∩ s.1).Nonempty)
      else univ
    have hsub_adm : univ.filter (fun m : Marking p w => Admissible m T) ⊆
        Fintype.piFinset goodFib := by
      intro m hm
      rw [Fintype.mem_piFinset]
      intro ℓ
      dsimp only [goodFib]
      split_ifs with hℓ
      · rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        have hℓfull := hS_sub hℓ
        have hge2 : 2 ≤ (T ∩ linePts ℓ).card := (mem_filter.mp hℓfull).2.1
        rcases (mem_filter.mp hm).2 ℓ hge2 with ⟨x, hx⟩
        rw [mem_inter] at hx
        exact ⟨x, mem_inter.mpr ⟨mem_inter.mpr ⟨hx.1, (m ℓ).2.1 hx.2⟩, hx.2⟩⟩
      · exact mem_univ _
    have hcard_adm : (univ.filter (fun m : Marking p w => Admissible m T)).card ≤
        ∏ ℓ : Line p, (goodFib ℓ).card := by
      calc
        (univ.filter (fun m : Marking p w => Admissible m T)).card
            ≤ (Fintype.piFinset goodFib).card := card_le_card hsub_adm
        _ = ∏ ℓ : Line p, (goodFib ℓ).card := Fintype.card_piFinset goodFib
    -- Bound each factor ℓ ∈ S
    have hfib_bound : ∀ ℓ ∈ S, p * (goodFib ℓ).card ≤ 47 * w * p.choose w := by
      intro ℓ hℓ
      dsimp only [goodFib]
      rw [if_pos hℓ]
      have hcard_eq : (univ.filter (fun s : { s : Finset (Pt p) // s ⊆ linePts ℓ ∧ s.card = w } =>
          ((T ∩ linePts ℓ) ∩ s.1).Nonempty)).card =
          (((linePts ℓ).powersetCard w).filter (fun s => ((T ∩ linePts ℓ) ∩ s).Nonempty)).card := by
        apply card_bij (fun s _ => s.1)
        · intro s hs
          simp only [mem_filter, mem_univ, true_and, mem_powersetCard] at hs ⊢
          exact ⟨s.2, hs⟩
        · intro s₁ _ s₂ _ h; exact Subtype.ext h
        · intro s hs
          simp only [mem_filter, mem_powersetCard] at hs
          refine ⟨⟨s, hs.1⟩, ?_, rfl⟩
          simp only [mem_filter, mem_univ, true_and]
          exact hs.2
      rw [hcard_eq]
      have hle47 : (T ∩ linePts ℓ).card ≤ 47 := (mem_filter.mp (hS_sub hℓ)).2.2
      have hhit := card_subsets_hit (by omega) (by omega) hwp ℓ (T ∩ linePts ℓ) inter_subset_right
      calc
        p * (((linePts ℓ).powersetCard w).filter (fun s => ((T ∩ linePts ℓ) ∩ s).Nonempty)).card
            ≤ (T ∩ linePts ℓ).card * w * p.choose w := hhit
        _ ≤ 47 * w * p.choose w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle47)
    have hfib_other : ∀ ℓ : Line p, ℓ ∉ S → (goodFib ℓ).card = p.choose w := by
      intro ℓ hℓ
      dsimp only [goodFib]; rw [if_neg hℓ, card_univ, hcard_fiber]
    -- Combine product over S and univ \ S
    have hprod_S : p ^ (4 * K) * ∏ ℓ ∈ S, (goodFib ℓ).card ≤
        (47 * w) ^ (4 * K) * (p.choose w) ^ (4 * K) := by
      rw [← hS_card, ← prod_const, ← prod_mul_distrib]
      calc
        ∏ ℓ ∈ S, p * (goodFib ℓ).card
            ≤ ∏ _ℓ ∈ S, (47 * w * p.choose w) := prod_le_prod' hfib_bound
        _ = (47 * w * p.choose w) ^ S.card := by rw [prod_const]
        _ = (47 * w) ^ S.card * (p.choose w) ^ S.card := Nat.mul_pow _ _ _
    have hprod_compl : ∏ ℓ ∈ univ \ S, (goodFib ℓ).card =
        (p.choose w) ^ (p ^ 2 + p - 4 * K) := by
      rw [prod_congr rfl (fun ℓ hℓ => hfib_other ℓ (mem_sdiff.mp hℓ).2),
        prod_const, card_sdiff, inter_eq_left.mpr (subset_univ S), card_univ]
      have htot : Fintype.card (Line p) = p ^ 2 + p := by simp [Line, ZMod.card, sq]
      rw [htot, hS_card]
    have hprod_all : ∏ ℓ : Line p, (goodFib ℓ).card =
        (∏ ℓ ∈ S, (goodFib ℓ).card) * (∏ ℓ ∈ univ \ S, (goodFib ℓ).card) := by
      rw [mul_comm, prod_sdiff (subset_univ S)]
    have hpow_add : (p.choose w) ^ (4 * K) * (p.choose w) ^ (p ^ 2 + p - 4 * K) =
        Fintype.card (Marking p w) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega : 4 * K ≤ p ^ 2 + p), hcard_mark]
    calc
      p ^ (4 * K) * (univ.filter (fun m : Marking p w => Admissible m T)).card
          ≤ p ^ (4 * K) * ∏ ℓ : Line p, (goodFib ℓ).card := Nat.mul_le_mul_left _ hcard_adm
      _ = (p ^ (4 * K) * ∏ ℓ ∈ S, (goodFib ℓ).card) * ∏ ℓ ∈ univ \ S, (goodFib ℓ).card := by
            rw [hprod_all]; ring
      _ ≤ ((47 * w) ^ (4 * K) * (p.choose w) ^ (4 * K)) * (p.choose w) ^ (p ^ 2 + p - 4 * K) := by
            rw [hprod_compl]; exact Nat.mul_le_mul_right _ hprod_S
      _ = (47 * w) ^ (4 * K) * Fintype.card (Marking p w) := by
            rw [mul_assoc, hpow_add]
  -- Count medium sets T: |T_med| < p^(8p + 2)
  let Tmed := (univ : Finset (Finset (Pt p))).filter (fun T => 2 * p ≤ T.card ∧ T.card ≤ 4 * p)
  have hTmed_card : Tmed.card ≤ (2 * p + 1) * p ^ (8 * p) := by
    have hsub : Tmed ⊆ (Finset.Icc (2 * p) (4 * p)).biUnion
        (fun t => (univ : Finset (Pt p)).powersetCard t) := by
      intro T hT
      simp only [Tmed, mem_filter, mem_univ, true_and] at hT
      simp only [mem_biUnion, mem_Icc, mem_powersetCard, subset_univ, true_and]
      exact ⟨T.card, hT, rfl⟩
    calc
      Tmed.card ≤ ∑ t ∈ Finset.Icc (2 * p) (4 * p), ((univ : Finset (Pt p)).powersetCard t).card :=
        (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _t ∈ Finset.Icc (2 * p) (4 * p), p ^ (8 * p) := by
            apply sum_le_sum
            intro t ht
            rw [card_powersetCard, card_univ]
            have hpt : Fintype.card (Pt p) = p ^ 2 := by simp [Pt, ZMod.card, sq]
            rw [hpt]
            have ht_le : t ≤ 4 * p := (mem_Icc.mp ht).2
            have hch : ∀ k, (p ^ 2).choose k ≤ (p ^ 2) ^ k := by
              intro k
              induction k with
              | zero => simp
              | succ k ih =>
                have hmul := Nat.choose_succ_right_eq (p ^ 2) k
                have hle : (p ^ 2).choose (k + 1) * (k + 1) ≤ (p ^ 2) ^ (k + 1) * (k + 1) := by
                  calc
                    (p ^ 2).choose (k + 1) * (k + 1) = (p ^ 2).choose k * (p ^ 2 - k) := hmul
                    _ ≤ (p ^ 2) ^ k * p ^ 2 := Nat.mul_le_mul ih (Nat.sub_le _ _)
                    _ = (p ^ 2) ^ (k + 1) := (pow_succ _ _).symm
                    _ ≤ (p ^ 2) ^ (k + 1) * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
                exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos k)
            calc
              (p ^ 2).choose t ≤ (p ^ 2) ^ t := hch t
              _ ≤ (p ^ 2) ^ (4 * p) := Nat.pow_le_pow_right (by nlinarith) ht_le
              _ = p ^ (8 * p) := by rw [← pow_mul]; ring_nf
      _ = (2 * p + 1) * p ^ (8 * p) := by
            rw [sum_const, Nat.card_Icc, smul_eq_mul]
            have : 4 * p + 1 - 2 * p = 2 * p + 1 := by omega
            rw [this]
  -- Compare: Tmed.card * (47 * w)^(4K) < p^(4K)
  have hstrict : Tmed.card * (47 * w) ^ (4 * K) < p ^ (4 * K) := by
    have hK_pos : 0 < K := Nat.div_pos (by nlinarith) (by norm_num)
    have hpow_lt : (47 * w) ^ (4 * K) < p ^ (3 * K) := by
      have : (47 * w) ^ (4 * K) = ((47 * w) ^ 4) ^ K := by rw [← pow_mul]
      rw [this, show p ^ (3 * K) = (p ^ 3) ^ K by rw [← pow_mul]]
      exact Nat.pow_lt_pow_left h47w (by omega)
    have hTmed_lt : Tmed.card ≤ p ^ K := by
      have h1 : 2 * p + 1 ≤ p ^ 2 := by nlinarith
      have h2 : 8 * p + 2 ≤ K := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith)
      calc
        Tmed.card ≤ (2 * p + 1) * p ^ (8 * p) := hTmed_card
        _ ≤ p ^ 2 * p ^ (8 * p) := Nat.mul_le_mul_right _ h1
        _ = p ^ (8 * p + 2) := by rw [← pow_add, add_comm]
        _ ≤ p ^ K := Nat.pow_le_pow_right (by omega) h2
    calc
      Tmed.card * (47 * w) ^ (4 * K) < Tmed.card * p ^ (3 * K) := by
        have hTmed_pos : 0 < Tmed.card := by
          obtain ⟨s, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Pt p))) (n := 2 * p) (by
            have : (univ : Finset (Pt p)).card = p ^ 2 := by simp [Pt, ZMod.card, sq]
            rw [this]; nlinarith)
          exact card_pos.mpr ⟨s, by simp [Tmed, hs]; omega⟩
        exact Nat.mul_lt_mul_of_pos_left hpow_lt hTmed_pos
      _ ≤ p ^ K * p ^ (3 * K) := Nat.mul_le_mul_right _ hTmed_lt
      _ = p ^ (4 * K) := by rw [← pow_add]; congr 1; omega
  -- Union of bad markings has cardinality < Fintype.card (Marking p w)
  let Bad := Tmed.biUnion (fun T => univ.filter (fun m : Marking p w => Admissible m T))
  have hBad_lt : Bad.card < Fintype.card (Marking p w) := by
    have hmark_pos : 0 < Fintype.card (Marking p w) := by
      rw [hcard_mark]
      exact pow_pos (Nat.choose_pos hwp) _
    have h1 : p ^ (4 * K) * Bad.card ≤ Tmed.card * (47 * w) ^ (4 * K) * Fintype.card (Marking p w) := by
      calc
        p ^ (4 * K) * Bad.card
            ≤ p ^ (4 * K) * ∑ T ∈ Tmed, (univ.filter (fun m : Marking p w => Admissible m T)).card :=
              Nat.mul_le_mul_left _ card_biUnion_le
        _ = ∑ T ∈ Tmed, p ^ (4 * K) * (univ.filter (fun m : Marking p w => Admissible m T)).card :=
              mul_sum _ _ _
        _ ≤ ∑ _T ∈ Tmed, (47 * w) ^ (4 * K) * Fintype.card (Marking p w) := by
              apply sum_le_sum
              intro T hT
              simp only [Tmed, mem_filter, mem_univ, true_and] at hT
              exact hbad_T T hT.1 hT.2
        _ = Tmed.card * (47 * w) ^ (4 * K) * Fintype.card (Marking p w) := by
              rw [sum_const, smul_eq_mul, mul_assoc]
    have h2 : p ^ (4 * K) * Bad.card < p ^ (4 * K) * Fintype.card (Marking p w) :=
      lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_right hstrict hmark_pos)
    exact Nat.lt_of_mul_lt_mul_left h2
  obtain ⟨m, _, hm_not⟩ := exists_mem_notMem_of_card_lt_card
    (show Bad.card < (univ : Finset (Marking p w)).card by simpa using hBad_lt)
  refine ⟨m, fun T hlo hhi hadm => hm_not ?_⟩
  rw [mem_biUnion]
  exact ⟨T, by simp [Tmed, hlo, hhi], by simp [hadm]⟩

/-! ### Part 4: Covering Marked Points by `p - 1` Distinct Pairs -/

private lemma exists_covering_pairs {p w : ℕ} [NeZero p] (hp : 5 ≤ p) (hw : 4 ≤ w) (hwp : w ≤ p)
    (hw_sq : 2 * p ≤ w * (w - 1)) (s : Finset (Pt p)) (hs : s.card = w) :
    ∃ pairs : Fin (p - 1) → Finset (Pt p),
      Function.Injective pairs ∧
      (∀ z, pairs z ⊆ s ∧ (pairs z).card = 2) ∧
      (∀ x ∈ s, ∃ z, x ∈ pairs z) := by
  classical
  let e : Fin w ≃ { x // x ∈ s } := (Fintype.equivFinOfCardEq (by simp [hs])).symm
  let consec : Finset (Finset (Pt p)) :=
    (range (w - 1)).image (fun i =>
      if h : i + 1 < w then {(e ⟨i, by omega⟩).1, (e ⟨i + 1, h⟩).1} else ∅)
  have hconsec_sub : consec ⊆ s.powersetCard 2 := by
    intro P hP
    simp only [consec, mem_image, mem_range] at hP
    rcases hP with ⟨i, hi, rfl⟩
    have hlt : i + 1 < w := by omega
    rw [dif_pos hlt, mem_powersetCard]
    have hne : (e ⟨i, by omega⟩).1 ≠ (e ⟨i + 1, hlt⟩).1 := by
      intro heq
      have := e.injective (Subtype.ext heq)
      simp at this
    refine ⟨insert_subset (e ⟨i, by omega⟩).2 (singleton_subset_iff.mpr (e ⟨i + 1, hlt⟩).2),
      card_pair hne⟩
  have hconsec_card : consec.card ≤ p - 1 := by
    calc
      consec.card ≤ (range (w - 1)).card := card_image_le
      _ = w - 1 := card_range _
      _ ≤ p - 1 := by omega
  have hpow_card : p - 1 ≤ (s.powersetCard 2).card := by
    rw [card_powersetCard, hs, Nat.choose_two_right]
    omega
  have hrem_card : p - 1 - consec.card ≤ ((s.powersetCard 2) \ consec).card := by
    rw [card_sdiff, inter_eq_left.mpr hconsec_sub]
    omega
  obtain ⟨extra, hextra_sub, hextra_card⟩ := exists_subset_card_eq hrem_card
  have hdisj : Disjoint consec extra :=
    disjoint_left.mpr (fun P hP hPe => (mem_sdiff.mp (hextra_sub hPe)).2 hP)
  let allP : Finset (Finset (Pt p)) := consec ∪ extra
  have hallP_card : allP.card = p - 1 := by
    rw [card_union_of_disjoint hdisj, hextra_card]; omega
  have hallP_sub : allP ⊆ s.powersetCard 2 :=
    union_subset hconsec_sub (hextra_sub.trans sdiff_subset)
  let eqv : Fin (p - 1) ≃ { P // P ∈ allP } := (Fintype.equivFinOfCardEq (by simp [hallP_card])).symm
  refine ⟨fun z => (eqv z).1, fun z₁ z₂ h => eqv.injective (Subtype.ext h), fun z => ?_, fun x hx => ?_⟩
  · exact mem_powersetCard.mp (hallP_sub (eqv z).2)
  · let idx : Fin w := e.symm ⟨x, hx⟩
    have hx_eq : (e idx).1 = x := congr_arg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    by_cases hlast : idx.val + 1 < w
    · let P : Finset (Pt p) := {(e idx).1, (e ⟨idx.val + 1, hlast⟩).1}
      have hP_mem : P ∈ consec := by
        simp only [consec, mem_image, mem_range]
        exact ⟨idx.val, by omega, by rw [dif_pos hlast]⟩
      have hP_all : P ∈ allP := mem_union_left _ hP_mem
      refine ⟨eqv.symm ⟨P, hP_all⟩, ?_⟩
      dsimp only
      rw [show (eqv (eqv.symm ⟨P, hP_all⟩)).1 = P from congr_arg Subtype.val (eqv.apply_symm_apply _)]
      simp [P, hx_eq]
    · have hprev : idx.val - 1 + 1 < w := by omega
      have hidx_eq : (⟨idx.val - 1 + 1, hprev⟩ : Fin w) = idx := Fin.ext (by dsimp; omega)
      let P : Finset (Pt p) := {(e ⟨idx.val - 1, by omega⟩).1, (e ⟨idx.val - 1 + 1, hprev⟩).1}
      have hP_mem : P ∈ consec := by
        simp only [consec, mem_image, mem_range]
        exact ⟨idx.val - 1, by omega, by rw [dif_pos hprev]⟩
      have hP_all : P ∈ allP := mem_union_left _ hP_mem
      refine ⟨eqv.symm ⟨P, hP_all⟩, ?_⟩
      dsimp only
      rw [show (eqv (eqv.symm ⟨P, hP_all⟩)).1 = P from congr_arg Subtype.val (eqv.apply_symm_apply _)]
      simp [P, hidx_eq, hx_eq]

/-! ### Part 5: Counterexample Ground Set, Family `S`, Linear Invariant & Refutation -/

inductive Elem (p : ℕ) where
  | pt (x : Pt p)
  | pair (ℓ : Line p) (z : Fin (p - 1))
  | line (ℓ : Line p)
  | bot
  deriving DecidableEq

noncomputable instance {p : ℕ} [NeZero p] : Fintype (Elem p) := by
  let e : Elem p ≃ Pt p ⊕ (Line p × Fin (p - 1)) ⊕ Line p ⊕ Unit :=
    { toFun := fun
        | .pt x => Sum.inl x
        | .pair ℓ z => Sum.inr (Sum.inl (ℓ, z))
        | .line ℓ => Sum.inr (Sum.inr (Sum.inl ℓ))
        | .bot => Sum.inr (Sum.inr (Sum.inr ()))
      invFun := fun
        | Sum.inl x => .pt x
        | Sum.inr (Sum.inl (ℓ, z)) => .pair ℓ z
        | Sum.inr (Sum.inr (Sum.inl ℓ)) => .line ℓ
        | Sum.inr (Sum.inr (Sum.inr ())) => .bot
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with x | ⟨ℓ, z⟩ | ℓ | ⟨⟩ <;> rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Signed alternating sum over subsets of size ≥ 2 of a `p`-element set is `1 - p`. -/
private lemma sum_alt_ge_two {α : Type*} [DecidableEq α] (L : Finset α) (hL : 1 ≤ L.card) :
    (∑ I ∈ L.powerset.filter (fun I => 2 ≤ I.card), (-1 : ℤ) ^ (I.card + 1)) = 1 - (L.card : ℤ) := by
  have htot : ∑ I ∈ L.powerset, (-1 : ℤ) ^ (I.card + 1) = 0 := by
    have h := sum_powerset_neg_one_pow_card (x := L)
    have hne : L ≠ ∅ := nonempty_iff_ne_empty.mp (card_pos.mp (by omega))
    rw [if_neg hne] at h
    have hshift : ∑ I ∈ L.powerset, (-1 : ℤ) ^ (I.card + 1) =
        (-1 : ℤ) * ∑ I ∈ L.powerset, (-1 : ℤ) ^ I.card := by
      rw [mul_sum]
      congr 1; ext I; ring
    rw [hshift, h, mul_zero]
  have h0 : ∑ I ∈ L.powerset.filter (fun I => I.card = 0), (-1 : ℤ) ^ (I.card + 1) = -1 := by
    have hsing : L.powerset.filter (fun I => I.card = 0) = {∅} := by
      ext I; simp only [mem_filter, mem_powerset, card_eq_zero, mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ empty_subset L, h⟩⟩
    rw [hsing, sum_singleton]; simp
  have h1 : ∑ I ∈ L.powerset.filter (fun I => I.card = 1), (-1 : ℤ) ^ (I.card + 1) = (L.card : ℤ) := by
    have heq : L.powerset.filter (fun I => I.card = 1) = L.powersetCard 1 := by
      ext I; simp [mem_powersetCard]
    rw [heq]
    have hconst : ∀ I ∈ L.powersetCard 1, (-1 : ℤ) ^ (I.card + 1) = 1 := by
      intro I hI; rw [(mem_powersetCard.mp hI).2]; norm_num
    rw [sum_congr rfl hconst, sum_const, card_powersetCard, Nat.choose_one_right,
      nsmul_eq_mul, mul_one]
  have hpart : L.powerset =
      L.powerset.filter (fun I => I.card = 0) ∪
      (L.powerset.filter (fun I => I.card = 1) ∪
       L.powerset.filter (fun I => 2 ≤ I.card)) := by
    ext I
    simp only [mem_union, mem_filter]
    constructor
    · intro hI; by_cases hc0 : I.card = 0
      · exact Or.inl ⟨hI, hc0⟩
      · by_cases hc1 : I.card = 1
        · exact Or.inr (Or.inl ⟨hI, hc1⟩)
        · exact Or.inr (Or.inr ⟨hI, by omega⟩)
    · rintro (⟨hI, _⟩ | ⟨hI, _⟩ | ⟨hI, _⟩) <;> exact hI
  have hd1 : Disjoint (L.powerset.filter (fun I => I.card = 0))
      (L.powerset.filter (fun I => I.card = 1) ∪ L.powerset.filter (fun I => 2 ≤ I.card)) := by
    rw [disjoint_union_right]
    exact ⟨disjoint_filter.mpr (fun _ _ a b => by omega),
      disjoint_filter.mpr (fun _ _ a b => by omega)⟩
  have hd2 : Disjoint (L.powerset.filter (fun I => I.card = 1))
      (L.powerset.filter (fun I => 2 ≤ I.card)) :=
    disjoint_filter.mpr (fun _ _ a b => by omega)
  rw [hpart, sum_union hd1, sum_union hd2, h0, h1] at htot
  linarith

private lemma buildable_image_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (avail : Finset α → Prop) {A : Finset α} (h : Buildable avail A) :
    Buildable (fun B => avail (B.image e.symm)) (A.image e) := by
  induction h with
  | @base A hA =>
    apply Buildable.base
    have : (A.image e).image e.symm = A := by
      ext x; simp [mem_image]
    rwa [this]
  | @disjointUnion A B hA hB hdisj ihA ihB =>
    rw [image_union]
    refine Buildable.disjointUnion ihA ihB (disjoint_left.mpr ?_)
    intro y hyA hyB
    rw [mem_image] at hyA hyB
    rcases hyA with ⟨x, hxA, rfl⟩
    rcases hyB with ⟨x', hxB, heq⟩
    rw [e.injective heq] at hxB
    exact disjoint_left.mp hdisj hxA hxB
  | @subsetComplement A B hA hB hsub ihA ihB =>
    have hsdiff : (A \ B).image e = A.image e \ B.image e := by
      ext y
      simp only [mem_image, mem_sdiff]
      constructor
      · rintro ⟨x, ⟨hxA, hxB⟩, rfl⟩
        refine ⟨⟨x, hxA, rfl⟩, ?_⟩
        rintro ⟨x', hx', heq⟩
        exact hxB (e.injective heq ▸ hx')
      · rintro ⟨⟨x, hxA, rfl⟩, hnot⟩
        exact ⟨x, ⟨hxA, fun hxB => hnot ⟨x, hxB, rfl⟩⟩, rfl⟩
    rw [hsdiff]
    exact Buildable.subsetComplement ihA ihB (image_subset_image hsub)

theorem disproof_main : ¬ (∀ (α : Type u) [DecidableEq α] (n : ℕ), 0 < n → ∀ S : Fin n → Finset α,
      (∀ i j, i ≠ j → ¬ S i ⊆ S j) →
      Buildable (fun A => coefficient S A ≠ 0) (univ.biUnion S)) := by
  intro hmain
  classical
  -- Step 1: Pick prime p ≥ 10^10 and good marking m
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (10 ^ 10)
  haveI : Fact p.Prime := ⟨hp_prime⟩
  haveI : NeZero p := ⟨hp_prime.ne_zero⟩
  let w : ℕ := Nat.sqrt (2 * p) + 2
  have hw_lo : 4 ≤ w := by
    have : 2 ≤ Nat.sqrt (2 * p) := Nat.le_sqrt.mpr (by omega)
    omega
  have hw_sq_hi : w ^ 2 ≤ 3 * p := by
    have hsq : Nat.sqrt (2 * p) ^ 2 ≤ 2 * p := by rw [sq]; exact Nat.sqrt_le (2 * p)
    have hs_le : 4 * Nat.sqrt (2 * p) + 4 ≤ p := by
      have : Nat.sqrt (2 * p) ≤ p / 5 := by
        by_contra hlt
        have h1 : (p / 5 + 1) * (p / 5 + 1) ≤ 2 * p := Nat.le_sqrt.mp (by omega)
        have h2 := Nat.div_add_mod p 5
        have h3 : p % 5 < 5 := Nat.mod_lt p (by omega)
        nlinarith
      omega
    have : w ^ 2 = Nat.sqrt (2 * p) ^ 2 + 4 * Nat.sqrt (2 * p) + 4 := by dsimp [w]; ring
    omega
  have hwp : w ≤ p := by nlinarith
  have hw_sq_lo : 2 * p ≤ w * (w - 1) := by
    have hlt : 2 * p < (Nat.sqrt (2 * p) + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt (2 * p)
    have hsub : w - 1 = Nat.sqrt (2 * p) + 1 := by omega
    have hw_ge : Nat.sqrt (2 * p) + 1 ≤ w := by omega
    rw [hsub]; nlinarith
  obtain ⟨m, hm_no_adm⟩ := exists_good_marking (p := p) hp_ge
  -- Step 2: For each line ℓ, pick p - 1 distinct covering pairs inside m ℓ
  have hpairs_ex : ∀ ℓ : Line p, ∃ pairs : Fin (p - 1) → Finset (Pt p),
      Function.Injective pairs ∧
      (∀ z, pairs z ⊆ (m ℓ).1 ∧ (pairs z).card = 2) ∧
      (∀ x ∈ (m ℓ).1, ∃ z, x ∈ pairs z) :=
    fun ℓ => exists_covering_pairs (by omega) hw_lo hwp hw_sq_lo (m ℓ).1 (m ℓ).2.2
  choose pairs hpairs_inj hpairs_spec hpairs_cov using hpairs_ex
  -- Step 3: Build family S_pt : Pt p → Finset (Elem p)
  let S_pt : Pt p → Finset (Elem p) := fun x =>
    univ.filter fun e =>
      match e with
      | .pt y => y = x
      | .pair ℓ z => x ∈ pairs ℓ z
      | .line ℓ => onLine ℓ x
      | .bot => True
  have hS_pt_mem : ∀ x e, e ∈ S_pt x ↔
      match e with
      | .pt y => y = x
      | .pair ℓ z => x ∈ pairs ℓ z
      | .line ℓ => onLine ℓ x
      | .bot => True := by
    intro x e; simp [S_pt]
  -- Full union is Finset.univ
  have hbiUnion_pt : univ.biUnion S_pt = univ := by
    ext e
    simp only [mem_biUnion, mem_univ, true_and, iff_true]
    cases e with
    | pt x => exact ⟨x, by simp [S_pt]⟩
    | pair ℓ z =>
      have hne : (pairs ℓ z).Nonempty := card_pos.mp (by rw [(hpairs_spec ℓ z).2]; omega)
      rcases hne with ⟨x, hx⟩
      exact ⟨x, by simp [S_pt, hx]⟩
    | line ℓ =>
      have hne : (linePts ℓ).Nonempty := card_pos.mp (by rw [card_linePts]; omega)
      rcases hne with ⟨x, hx⟩
      exact ⟨x, by simp [S_pt, (mem_filter.mp hx).2]⟩
    | bot => exact ⟨(0, 0), by simp [S_pt]⟩
  -- Step 4: Index by Fin (p * p) and lift to ULift.{u} (Elem p)
  let ePt : Fin (p * p) ≃ Pt p := (Fintype.equivFinOfCardEq (by simp [Pt, ZMod.card])).symm
  let eUp : Elem p ≃ ULift.{u} (Elem p) := Equiv.ulift.symm
  let S_fin : Fin (p * p) → Finset (Elem p) := fun i => S_pt (ePt i)
  let S_u : Fin (p * p) → Finset (ULift.{u} (Elem p)) := fun i => (S_fin i).image eUp
  have hS_u_incomp : ∀ i j : Fin (p * p), i ≠ j → ¬ S_u i ⊆ S_u j := by
    intro i j hij hsub
    have hmem : eUp (Elem.pt (ePt i)) ∈ S_u i :=
      mem_image_of_mem eUp (by simp [S_fin, S_pt])
    have hmemj := hsub hmem
    rw [mem_image] at hmemj
    rcases hmemj with ⟨e, he, heq⟩
    have he_eq : e = Elem.pt (ePt i) := eUp.injective heq
    rw [he_eq] at he
    simp only [S_fin, hS_pt_mem] at he
    exact hij (ePt.injective he)
  -- Apply hmain to S_u
  have hbuild_u : Buildable (fun A => coefficient S_u A ≠ 0) (univ.biUnion S_u) :=
    hmain (ULift.{u} (Elem p)) (p * p) (by nlinarith) S_u hS_u_incomp
  -- Transfer Buildable back to Elem p via eUp.symm
  have hcoeff_eq : ∀ A : Finset (Elem p), coefficient S_u (A.image eUp) = coefficient S_fin A := by
    intro A
    unfold coefficient
    congr 1; ext I
    have hinter : intersection S_u I = (intersection S_fin I).image eUp := by
      unfold intersection
      have hbi : univ.biUnion S_u = (univ.biUnion S_fin).image eUp := by
        ext y; simp only [mem_biUnion, mem_univ, true_and, mem_image, S_u]
        exact ⟨fun ⟨i, x, hx, hxy⟩ => ⟨x, ⟨i, hx⟩, hxy⟩, fun ⟨x, ⟨i, hx⟩, hxy⟩ => ⟨i, x, hx, hxy⟩⟩
      rw [hbi]
      ext y
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hall⟩
        refine ⟨x, ⟨hx, fun i hi => ?_⟩, rfl⟩
        have := hall i hi
        rw [mem_image] at this
        rcases this with ⟨x', hx', heq⟩
        rwa [← eUp.injective heq]
      · rintro ⟨x, ⟨hx, hall⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, fun i hi => mem_image_of_mem eUp (hall i hi)⟩
    rw [hinter]
    have himg_inj : (intersection S_fin I).image eUp = A.image eUp ↔ intersection S_fin I = A := by
      constructor
      · intro h; ext x; have := Finset.ext_iff.mp h (eUp x); simpa [mem_image] using this
      · intro h; rw [h]
    simp [himg_inj]
  have hbuild_fin : Buildable (fun A => coefficient S_fin A ≠ 0) univ := by
    have h1 := buildable_image_equiv eUp.symm (fun A => coefficient S_u A ≠ 0) hbuild_u
    have hbi_eq : (univ.biUnion S_u).image eUp.symm = univ := by
      have : univ.biUnion S_fin = univ := by
        rw [← hbiUnion_pt]
        ext e; simp only [mem_biUnion, mem_univ, true_and, S_fin]
        exact ⟨fun ⟨i, hi⟩ => ⟨ePt i, hi⟩, fun ⟨x, hx⟩ => ⟨ePt.symm x, by simpa using hx⟩⟩
      rw [← this]
      ext e
      simp [S_u, eUp]
    rw [hbi_eq] at h1
    have havail : (fun B : Finset (Elem p) => coefficient S_u (B.image eUp.symm.symm) ≠ 0) =
        (fun B : Finset (Elem p) => coefficient S_fin B ≠ 0) := by
      ext B; simp [hcoeff_eq]
    exact havail ▸ h1
  -- Step 5: Characterize nonempty intersections of S_fin
  have hbi_fin : univ.biUnion S_fin = univ := by
    rw [← hbiUnion_pt]
    ext e; simp only [mem_biUnion, mem_univ, true_and, S_fin]
    exact ⟨fun ⟨i, hi⟩ => ⟨ePt i, hi⟩, fun ⟨x, hx⟩ => ⟨ePt.symm x, by simpa using hx⟩⟩
  have hinter_eq : ∀ I : Finset (Fin (p * p)),
      intersection S_fin I = univ.filter (fun e => ∀ i ∈ I, e ∈ S_pt (ePt i)) := by
    intro I; unfold intersection; rw [hbi_fin]
  -- Classify intersection S_fin I for nonempty I
  let pairSet : Line p → Fin (p - 1) → Finset (Elem p) :=
    fun ℓ z => {Elem.pair ℓ z, Elem.line ℓ, Elem.bot}
  let lineSet : Line p → Finset (Elem p) :=
    fun ℓ => {Elem.line ℓ, Elem.bot}
  have hinter_classify : ∀ I : Finset (Fin (p * p)), I.Nonempty →
      (∃ x : Pt p, intersection S_fin I = S_pt x) ∨
      (∃ ℓ z, intersection S_fin I = pairSet ℓ z) ∨
      (∃ ℓ, intersection S_fin I = lineSet ℓ) ∨
      intersection S_fin I = {Elem.bot} := by
    intro I hI
    let J : Finset (Pt p) := I.image ePt
    have hJ_card : J.card = I.card := card_image_of_injective I ePt.injective
    have hmem_inter : ∀ e, e ∈ intersection S_fin I ↔ ∀ x ∈ J, e ∈ S_pt x := by
      intro e
      rw [hinter_eq]
      simp only [mem_filter, mem_univ, true_and, J, mem_image]
      constructor
      · rintro h x ⟨i, hi, rfl⟩; exact h i hi
      · intro h i hi; exact h (ePt i) ⟨i, hi, rfl⟩
    by_cases hJ1 : J.card = 1
    · rcases card_eq_one.mp hJ1 with ⟨x, hx⟩
      left; refine ⟨x, ?_⟩
      ext e; rw [hmem_inter, hx]; simp
    · have hJ2 : 2 ≤ J.card := by
        have : 1 ≤ J.card := by rw [hJ_card]; exact card_pos.mpr hI
        omega
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < J.card)
      obtain ⟨ℓ₀, ⟨hxℓ₀, hyℓ₀⟩, huniq⟩ := existsUnique_line hxy
      by_cases hall_on : ∀ u ∈ J, onLine ℓ₀ u
      · by_cases hpair : ∃ z : Fin (p - 1), pairs ℓ₀ z = J
        · rcases hpair with ⟨z₀, hz₀⟩
          right; left; refine ⟨ℓ₀, z₀, ?_⟩
          ext e; rw [hmem_inter]
          cases e with
          | pt u =>
            simp only [hS_pt_mem, pairSet, mem_insert, mem_singleton, reduceCtorEq, or_self, iff_false]
            intro hall; exact hxy ((hall x hx).symm.trans (hall y hy))
          | pair ℓ z =>
            simp only [hS_pt_mem, pairSet, mem_insert, mem_singleton, Elem.pair.injEq,
              reduceCtorEq, or_false]
            constructor
            · intro hall
              have hsub : J ⊆ pairs ℓ z := hall
              have hle : J.card ≤ (pairs ℓ z).card := card_le_card hsub
              have hEq : J = pairs ℓ z := eq_of_subset_of_card_le hsub (by rw [(hpairs_spec ℓ z).2]; omega)
              have hℓ_eq : ℓ = ℓ₀ := by
                have hx' : onLine ℓ x := (mem_filter.mp ((m ℓ).2.1 ((hpairs_spec ℓ z).1 (hEq ▸ hx)))).2
                have hy' : onLine ℓ y := (mem_filter.mp ((m ℓ).2.1 ((hpairs_spec ℓ z).1 (hEq ▸ hy)))).2
                exact huniq ℓ ⟨hx', hy'⟩
              subst hℓ_eq
              exact ⟨rfl, hpairs_inj ℓ (hEq.symm.trans hz₀.symm)⟩
            · rintro ⟨rfl, rfl⟩ u hu; exact hz₀ ▸ hu
          | line ℓ =>
            simp only [hS_pt_mem, pairSet, mem_insert, mem_singleton, reduceCtorEq,
              Elem.line.injEq, false_or, or_false]
            exact ⟨fun hall => huniq ℓ ⟨hall x hx, hall y hy⟩, fun h => h ▸ hall_on⟩
          | bot => simp [hS_pt_mem, pairSet]
        · right; right; left; refine ⟨ℓ₀, ?_⟩
          ext e; rw [hmem_inter]
          cases e with
          | pt u =>
            simp only [hS_pt_mem, lineSet, mem_insert, mem_singleton, reduceCtorEq, or_self, iff_false]
            intro hall; exact hxy ((hall x hx).symm.trans (hall y hy))
          | pair ℓ z =>
            simp only [hS_pt_mem, lineSet, mem_insert, mem_singleton, reduceCtorEq, or_self, iff_false]
            intro hall
            have hsub : J ⊆ pairs ℓ z := hall
            have hEq : J = pairs ℓ z := eq_of_subset_of_card_le hsub (by rw [(hpairs_spec ℓ z).2]; omega)
            have hℓ_eq : ℓ = ℓ₀ := by
              have hx' : onLine ℓ x := (mem_filter.mp ((m ℓ).2.1 ((hpairs_spec ℓ z).1 (hEq ▸ hx)))).2
              have hy' : onLine ℓ y := (mem_filter.mp ((m ℓ).2.1 ((hpairs_spec ℓ z).1 (hEq ▸ hy)))).2
              exact huniq ℓ ⟨hx', hy'⟩
            subst hℓ_eq
            exact hpair ⟨z, hEq.symm⟩
          | line ℓ =>
            simp only [hS_pt_mem, lineSet, mem_insert, mem_singleton, Elem.line.injEq,
              reduceCtorEq, or_false]
            exact ⟨fun hall => huniq ℓ ⟨hall x hx, hall y hy⟩, fun h => h ▸ hall_on⟩
          | bot => simp [hS_pt_mem, lineSet]
      · right; right; right
        ext e; rw [hmem_inter]
        cases e with
        | pt u =>
          simp only [hS_pt_mem, mem_singleton, reduceCtorEq, iff_false]
          intro hall; exact hxy ((hall x hx).symm.trans (hall y hy))
        | pair ℓ z =>
          simp only [hS_pt_mem, mem_singleton, reduceCtorEq, iff_false]
          intro hall
          have hℓ_eq : ℓ = ℓ₀ := by
            have hx' : onLine ℓ x := (mem_filter.mp ((m ℓ).2.1 ((hpairs_spec ℓ z).1 (hall x hx)))).2
            have hy' : onLine ℓ y := (mem_filter.mp ((m ℓ).2.1 ((hpairs_spec ℓ z).1 (hall y hy)))).2
            exact huniq ℓ ⟨hx', hy'⟩
          subst hℓ_eq
          exact hall_on (fun u hu => (mem_filter.mp ((m ℓ).2.1 ((hpairs_spec ℓ z).1 (hall u hu)))).2)
        | line ℓ =>
          simp only [hS_pt_mem, mem_singleton, reduceCtorEq, iff_false]
          intro hall
          have hℓ_eq : ℓ = ℓ₀ := huniq ℓ ⟨hall x hx, hall y hy⟩
          exact hall_on (hℓ_eq ▸ hall)
        | bot => simp [hS_pt_mem]
  -- Step 6: Prove coefficient S_fin (lineSet ℓ) = 0 for every line ℓ!
  have hcoeff_line_zero : ∀ ℓ : Line p, coefficient S_fin (lineSet ℓ) = 0 := by
    intro ℓ
    unfold coefficient
    -- Reindex powerset of Fin (p * p) to powerset of Pt p via ePt
    let imgI : Finset (Fin (p * p)) → Finset (Pt p) := fun I => I.image ePt
    have hchar : ∀ I : Finset (Fin (p * p)),
        (I.Nonempty ∧ intersection S_fin I = lineSet ℓ) ↔
        (imgI I ⊆ linePts ℓ ∧ 2 ≤ (imgI I).card ∧ ∀ z : Fin (p - 1), pairs ℓ z ≠ imgI I) := by
      intro I
      have hcard_eq : (imgI I).card = I.card := card_image_of_injective I ePt.injective
      have hmem_inter : ∀ e, e ∈ intersection S_fin I ↔ ∀ x ∈ imgI I, e ∈ S_pt x := by
        intro e; rw [hinter_eq]
        simp only [mem_filter, mem_univ, true_and, imgI, mem_image]
        exact ⟨fun h x hx => by rcases hx with ⟨i, hi, rfl⟩; exact h i hi, fun h i hi => h (ePt i) ⟨i, hi, rfl⟩⟩
      constructor
      · rintro ⟨hIne, hEq⟩
        have hsub : imgI I ⊆ linePts ℓ := by
          intro x hx
          have hline : Elem.line ℓ ∈ intersection S_fin I := by rw [hEq]; simp [lineSet]
          have := (hmem_inter (Elem.line ℓ)).mp hline x hx
          simp only [hS_pt_mem] at this
          exact mem_filter.mpr ⟨mem_univ _, this⟩
        have hge2 : 2 ≤ (imgI I).card := by
          by_contra hlt
          have h1 : (imgI I).card = 1 := by
            have : 1 ≤ (imgI I).card := by rw [hcard_eq]; exact card_pos.mpr hIne
            omega
          rcases card_eq_one.mp h1 with ⟨x, hx⟩
          have hpt : Elem.pt x ∈ intersection S_fin I := by
            rw [hmem_inter, hx]; simp [S_pt]
          rw [hEq] at hpt; simp [lineSet] at hpt
        refine ⟨hsub, hge2, fun z hz => ?_⟩
        have hp_mem : Elem.pair ℓ z ∈ intersection S_fin I := by
          rw [hmem_inter]; intro x hx; rw [hS_pt_mem]; dsimp only; rw [hz]; exact hx
        rw [hEq] at hp_mem; simp [lineSet] at hp_mem
      · rintro ⟨hsub, hge2, hnopair⟩
        have hIne : I.Nonempty := card_pos.mp (by omega)
        refine ⟨hIne, ?_⟩
        obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < (imgI I).card)
        have hxℓ : onLine ℓ x := (mem_filter.mp (hsub hx)).2
        have hyℓ : onLine ℓ y := (mem_filter.mp (hsub hy)).2
        obtain ⟨ℓ₀, _, huniq⟩ := existsUnique_line hxy
        have hℓ_eq : ℓ = ℓ₀ := huniq ℓ ⟨hxℓ, hyℓ⟩
        ext e; rw [hmem_inter]
        cases e with
        | pt u =>
          simp only [hS_pt_mem, lineSet, mem_insert, mem_singleton, reduceCtorEq, or_self, iff_false]
          intro hall; exact hxy ((hall x hx).symm.trans (hall y hy))
        | pair ℓ' z =>
          simp only [hS_pt_mem, lineSet, mem_insert, mem_singleton, reduceCtorEq, or_self, iff_false]
          intro hall
          have hEqJ : imgI I = pairs ℓ' z := eq_of_subset_of_card_le hall (by rw [(hpairs_spec ℓ' z).2]; omega)
          have hℓ' : ℓ' = ℓ := by
            have hx' : onLine ℓ' x := (mem_filter.mp ((m ℓ').2.1 ((hpairs_spec ℓ' z).1 (hEqJ ▸ hx)))).2
            have hy' : onLine ℓ' y := (mem_filter.mp ((m ℓ').2.1 ((hpairs_spec ℓ' z).1 (hEqJ ▸ hy)))).2
            exact (huniq ℓ' ⟨hx', hy'⟩).trans hℓ_eq.symm
          subst hℓ'
          exact hnopair z hEqJ.symm
        | line ℓ' =>
          simp only [hS_pt_mem, lineSet, mem_insert, mem_singleton, Elem.line.injEq,
            reduceCtorEq, or_false]
          constructor
          · intro hall; exact (huniq ℓ' ⟨hall x hx, hall y hy⟩).trans hℓ_eq.symm
          · rintro rfl u hu; exact (mem_filter.mp (hsub hu)).2
        | bot => simp [hS_pt_mem, lineSet]
    -- Reindex the sum from I : Finset (Fin (p * p)) to J : Finset (Pt p)
    have hsum_pt : (∑ I ∈ (univ : Finset (Fin (p * p))).powerset,
        if I.Nonempty ∧ intersection S_fin I = lineSet ℓ then (-1 : ℤ) ^ (I.card + 1) else 0) =
        ∑ J ∈ (linePts ℓ).powerset.filter (fun J => 2 ≤ J.card ∧ ∀ z, pairs ℓ z ≠ J),
          (-1 : ℤ) ^ (J.card + 1) := by
      rw [← sum_filter]
      apply sum_bij (fun I _ => imgI I)
      · intro I hI
        have hcond := (hchar I).mp (mem_filter.mp hI).2
        simp only [mem_filter, mem_powerset]
        exact ⟨hcond.1, hcond.2.1, hcond.2.2⟩
      · intro I₁ _ I₂ _ h
        ext i; have := Finset.ext_iff.mp h (ePt i); simpa [imgI, mem_image] using this
      · intro J hJ
        simp only [mem_filter, mem_powerset] at hJ
        refine ⟨J.image ePt.symm, ?_, ?_⟩
        · have himg : imgI (J.image ePt.symm) = J := by
            ext ⟨a, b⟩; simp [imgI, mem_image]
          rw [mem_filter]
          exact ⟨mem_powerset.mpr (subset_univ _), (hchar _).mpr (by rw [himg]; exact hJ)⟩
        · ext ⟨a, b⟩; simp [imgI, mem_image]
      · intro I _; rw [card_image_of_injective I ePt.injective]
    rw [hsum_pt]
    let Aset := (linePts ℓ).powerset.filter (fun J => 2 ≤ J.card)
    let Pset := univ.image (pairs ℓ)
    have hPsub : Pset ⊆ Aset := by
      intro J hJ
      simp only [Pset, mem_image, mem_univ, true_and] at hJ
      rcases hJ with ⟨z, rfl⟩
      simp only [Aset, mem_filter, mem_powerset]
      exact ⟨(hpairs_spec ℓ z).1.trans (m ℓ).2.1, by rw [(hpairs_spec ℓ z).2]⟩
    have hsdiff_eq : (linePts ℓ).powerset.filter (fun J => 2 ≤ J.card ∧ ∀ z, pairs ℓ z ≠ J) =
        Aset \ Pset := by
      ext J; simp [Aset, Pset, and_assoc]
    rw [hsdiff_eq, sum_sdiff_eq_sub hPsub]
    have hA_sum : ∑ J ∈ Aset, (-1 : ℤ) ^ (J.card + 1) = 1 - (p : ℤ) := by
      have := sum_alt_ge_two (linePts ℓ) (by rw [card_linePts]; omega)
      rwa [card_linePts] at this
    have hP_sum : ∑ J ∈ Pset, (-1 : ℤ) ^ (J.card + 1) = 1 - (p : ℤ) := by
      rw [sum_image (fun z₁ _ z₂ _ h => hpairs_inj ℓ h)]
      have hterm : ∀ z : Fin (p - 1), (-1 : ℤ) ^ ((pairs ℓ z).card + 1) = -1 := by
        intro z; rw [(hpairs_spec ℓ z).2]; norm_num
      simp_rw [hterm]
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : 1 ≤ p := by omega
      zify [this]; ring
    rw [hA_sum, hP_sum, sub_self]
  -- Step 7: Linear invariant L_ℓ(X) = 0 for every Buildable X!
  let deg : Line p → Pt p → ℤ := fun ℓ x =>
    ((univ.filter (fun z : Fin (p - 1) => x ∈ pairs ℓ z)).card : ℤ)
  let wt : Line p → Elem p → ℤ := fun ℓ e =>
    match e with
    | .line ℓ' => if ℓ' = ℓ then 1 else 0
    | .pair ℓ' _ => if ℓ' = ℓ then -1 else 0
    | .pt x => if onLine ℓ x then deg ℓ x - 1 else 0
    | .bot => 0
  let L_inv : Line p → Finset (Elem p) → ℤ := fun ℓ X => ∑ e ∈ X, wt ℓ e
  have hL_Spt : ∀ ℓ x, L_inv ℓ (S_pt x) = 0 := by
    intro ℓ x
    unfold L_inv
    by_cases hx : onLine ℓ x
    · -- S_pt x has wt ℓ ≠ 0 only on: pt x, line ℓ, and pair ℓ z (for x ∈ pairs ℓ z)
      let Zx := univ.filter (fun z : Fin (p - 1) => x ∈ pairs ℓ z)
      let supp : Finset (Elem p) := {Elem.pt x, Elem.line ℓ} ∪ Zx.image (Elem.pair ℓ)
      have hsub : supp ⊆ S_pt x := by
        intro e he
        simp only [supp, mem_union, mem_insert, mem_singleton, mem_image,
          Zx, mem_filter, mem_univ, true_and] at he
        rcases he with (rfl | rfl) | ⟨z, hz, rfl⟩
        · simp [S_pt]
        · simp [S_pt, hx]
        · simp [S_pt, hz]
      have hzero : ∀ e ∈ S_pt x, e ∉ supp → wt ℓ e = 0 := by
        intro e he hnot
        cases e with
        | pt y =>
          have hyx : y = x := (hS_pt_mem x (.pt y)).mp he
          subst hyx; exact absurd (by simp [supp]) hnot
        | line ℓ' =>
          by_cases hℓ : ℓ' = ℓ
          · subst hℓ; exact absurd (by simp [supp]) hnot
          · simp [wt, hℓ]
        | pair ℓ' z =>
          by_cases hℓ : ℓ' = ℓ
          · subst hℓ
            have hxz : x ∈ pairs ℓ' z := (hS_pt_mem x (.pair ℓ' z)).mp he
            exact absurd (by simp [supp, Zx, hxz]) hnot
          · simp [wt, hℓ]
        | bot => rfl
      rw [← sum_subset hsub hzero]
      have hd1 : Disjoint ({Elem.pt x, Elem.line ℓ} : Finset (Elem p)) (Zx.image (Elem.pair ℓ)) := by
        rw [disjoint_left]
        intro e he1 he2
        simp only [mem_insert, mem_singleton] at he1
        simp only [mem_image] at he2
        rcases he2 with ⟨z, _, rfl⟩
        rcases he1 with h | h <;> cases h
      rw [sum_union hd1, sum_pair (by intro h; cases h),
        sum_image (fun z₁ _ z₂ _ h => by injection h)]
      simp [wt, hx, deg, Zx]
    · apply sum_eq_zero
      intro e he
      cases e with
      | pt y =>
        have hyx : y = x := (hS_pt_mem x (.pt y)).mp he
        subst hyx; simp [wt, hx]
      | line ℓ' =>
        have hℓ' : onLine ℓ' x := (hS_pt_mem x (.line ℓ')).mp he
        have hne : ℓ' ≠ ℓ := fun h => hx (h ▸ hℓ')
        simp [wt, hne]
      | pair ℓ' z =>
        have hxz : x ∈ pairs ℓ' z := (hS_pt_mem x (.pair ℓ' z)).mp he
        have hℓ' : onLine ℓ' x := (mem_filter.mp ((m ℓ').2.1 ((hpairs_spec ℓ' z).1 hxz))).2
        have hne : ℓ' ≠ ℓ := fun h => hx (h ▸ hℓ')
        simp [wt, hne]
      | bot => rfl
  have hL_pair : ∀ ℓ ℓ' z, L_inv ℓ (pairSet ℓ' z) = 0 := by
    intro ℓ ℓ' z
    unfold L_inv pairSet
    rw [sum_insert (by simp), sum_pair (by intro h; cases h)]
    by_cases h : ℓ' = ℓ <;> simp [wt, h]
  have hL_bot : ∀ ℓ, L_inv ℓ {Elem.bot} = 0 := by
    intro ℓ; simp [L_inv, wt]
  have hL_buildable : ∀ ℓ X, Buildable (fun A => coefficient S_fin A ≠ 0) X → L_inv ℓ X = 0 := by
    intro ℓ X hX
    induction hX with
    | @base A hA =>
      have hex : ∃ I : Finset (Fin (p * p)), I.Nonempty ∧ intersection S_fin I = A := by
        by_contra hnone
        apply hA
        unfold coefficient
        apply sum_eq_zero
        intro I _
        rw [if_neg (fun h => hnone ⟨I, h⟩)]
      rcases hex with ⟨I, hIne, rfl⟩
      rcases hinter_classify I hIne with ⟨x, hEq⟩ | ⟨ℓ', z, hEq⟩ | ⟨ℓ', hEq⟩ | hEq
      · rw [hEq]; exact hL_Spt ℓ x
      · rw [hEq]; exact hL_pair ℓ ℓ' z
      · rw [hEq] at hA; exact absurd (hcoeff_line_zero ℓ') hA
      · rw [hEq]; exact hL_bot ℓ
    | disjointUnion _ _ hdisj ihA ihB =>
      dsimp only [L_inv] at ihA ihB ⊢; rw [sum_union hdisj, ihA, ihB, add_zero]
    | subsetComplement _ _ hsub ihA ihB =>
      dsimp only [L_inv] at ihA ihB ⊢; rw [sum_sdiff_eq_sub hsub, ihA, ihB, sub_self]
  -- Step 8: Every Buildable X has T_X := {x | pt x ∈ X} admissible for m!
  let ptsOf : Finset (Elem p) → Finset (Pt p) := fun X =>
    univ.filter (fun x => Elem.pt x ∈ X)
  have hadm_buildable : ∀ X, Buildable (fun A => coefficient S_fin A ≠ 0) X → Admissible m (ptsOf X) := by
    intro X hX ℓ hge2
    by_contra hno
    rw [not_nonempty_iff_eq_empty] at hno
    have hL0 := hL_buildable ℓ X hX
    -- Split L_inv ℓ X = (if line ℓ ∈ X then 1 else 0) - |X ∩ pt(ℓ \ m ℓ)| - |X ∩ pair(ℓ, _)|
    have hno_marked : ∀ x ∈ (m ℓ).1, Elem.pt x ∉ X := by
      intro x hx hmem
      have : x ∈ ptsOf X ∩ (m ℓ).1 := mem_inter.mpr ⟨by simp [ptsOf, hmem], hx⟩
      rw [hno] at this; exact notMem_empty x this
    have hdeg0 : ∀ x : Pt p, Elem.pt x ∈ X → onLine ℓ x → deg ℓ x = 0 := by
      intro x hxX _
      dsimp only [deg]
      rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
      intro z _ hxz
      exact hno_marked x ((hpairs_spec ℓ z).1 hxz) hxX
    have hwt_le : ∀ e ∈ X, wt ℓ e ≤ if e = Elem.line ℓ then 1 else if (∃ x, e = Elem.pt x ∧ onLine ℓ x) then -1 else 0 := by
      intro e he
      cases e with
      | line ℓ' => by_cases h : ℓ' = ℓ <;> simp [wt, h]
      | pair ℓ' z => by_cases h : ℓ' = ℓ <;> simp [wt, h]
      | pt x =>
        by_cases h : onLine ℓ x
        · simp [wt, h, hdeg0 x he h]
        · simp [wt, h]
      | bot => simp [wt]
    have hsum_le := sum_le_sum hwt_le
    rw [show ∑ e ∈ X, wt ℓ e = 0 from hL0] at hsum_le
    have hsplit : (∑ e ∈ X, if e = Elem.line ℓ then (1 : ℤ)
          else if (∃ x, e = Elem.pt x ∧ onLine ℓ x) then -1 else 0) =
        (if Elem.line ℓ ∈ X then (1 : ℤ) else 0) - ((ptsOf X ∩ linePts ℓ).card : ℤ) := by
      have h1 : ∀ e : Elem p, (if e = Elem.line ℓ then (1 : ℤ)
            else if (∃ x, e = Elem.pt x ∧ onLine ℓ x) then -1 else 0) =
          (if e = Elem.line ℓ then (1 : ℤ) else 0) - (if (∃ x, e = Elem.pt x ∧ onLine ℓ x) then 1 else 0) := by
        intro e; cases e with | pt x => by_cases h : onLine ℓ x <;> simp [h] | _ => simp
      simp_rw [h1, sum_sub_distrib, sum_ite_eq']
      congr 1
      rw [sum_boole]
      congr 1
      apply card_bij (fun e _ => match e with | .pt x => x | _ => (0, 0))
      · intro e he
        simp only [mem_filter] at he
        rcases he.2 with ⟨x, rfl, hxℓ⟩
        simp [ptsOf, linePts, he.1, hxℓ]
      · intro e₁ he₁ e₂ he₂ heq
        rcases (mem_filter.mp he₁).2 with ⟨x₁, rfl, _⟩
        rcases (mem_filter.mp he₂).2 with ⟨x₂, rfl, _⟩
        dsimp at heq; rw [heq]
      · intro x hx
        simp only [mem_inter, ptsOf, linePts, mem_filter, mem_univ, true_and] at hx
        exact ⟨Elem.pt x, mem_filter.mpr ⟨hx.1, ⟨x, rfl, hx.2⟩⟩, rfl⟩
    rw [hsplit] at hsum_le
    split_ifs at hsum_le <;> omega
  -- Step 9: Lemma 4.2 directly on Buildable: find Y with 2p ≤ (ptsOf Y).card ≤ 4p - 2
  have hbase_card : ∀ A, coefficient S_fin A ≠ 0 → (ptsOf A).card ≤ 1 := by
    intro A hA
    have hex : ∃ I : Finset (Fin (p * p)), I.Nonempty ∧ intersection S_fin I = A := by
      by_contra hnone; apply hA; unfold coefficient
      exact sum_eq_zero (fun I _ => if_neg (fun h => hnone ⟨I, h⟩))
    rcases hex with ⟨I, hIne, rfl⟩
    rcases hinter_classify I hIne with ⟨x, hEq⟩ | ⟨ℓ', z, hEq⟩ | ⟨ℓ', hEq⟩ | hEq
    · rw [hEq]
      have : ptsOf (S_pt x) = {x} := by ext y; simp [ptsOf, S_pt]
      rw [this, card_singleton]
    · rw [hEq]
      have : ptsOf (pairSet ℓ' z) = ∅ := by ext y; simp [ptsOf, pairSet]
      rw [this, card_empty]; omega
    · rw [hEq] at hA; exact absurd (hcoeff_line_zero ℓ') hA
    · rw [hEq]
      have : ptsOf {Elem.bot} = ∅ := by ext y; simp [ptsOf]
      rw [this, card_empty]; omega
  have hex_medium : ∀ X, Buildable (fun A => coefficient S_fin A ≠ 0) X →
      2 * p ≤ (ptsOf X).card →
      ∃ Y, Buildable (fun A => coefficient S_fin A ≠ 0) Y ∧
        2 * p ≤ (ptsOf Y).card ∧ (ptsOf Y).card ≤ 4 * p := by
    intro X hX
    induction hX with
    | base hA =>
      intro hge; have := hbase_card _ hA; omega
    | @disjointUnion A B hA hB hdisj ihA ihB =>
      intro hge
      have hcard_u : (ptsOf (A ∪ B)).card = (ptsOf A).card + (ptsOf B).card := by
        have hu : ptsOf (A ∪ B) = ptsOf A ∪ ptsOf B := by ext x; simp [ptsOf]
        have hd : Disjoint (ptsOf A) (ptsOf B) :=
          disjoint_left.mpr (fun x hxA hxB =>
            disjoint_left.mp hdisj (mem_filter.mp hxA).2 (mem_filter.mp hxB).2)
        rw [hu, card_union_of_disjoint hd]
      by_cases ha : 2 * p ≤ (ptsOf A).card
      · exact ihA ha
      · by_cases hb : 2 * p ≤ (ptsOf B).card
        · exact ihB hb
        · exact ⟨A ∪ B, Buildable.disjointUnion hA hB hdisj, hge, by omega⟩
    | @subsetComplement A B hA _ hsub ihA _ =>
      intro hge
      have hle : (ptsOf (A \ B)).card ≤ (ptsOf A).card := by
        apply card_le_card
        intro x hx
        simp only [ptsOf, mem_filter, mem_univ, true_and, mem_sdiff] at hx ⊢
        exact hx.1
      exact ihA (le_trans hge hle)
  -- Apply hex_medium to Finset.univ!
  have hcard_univ : (ptsOf (univ : Finset (Elem p))).card = p ^ 2 := by
    have : ptsOf (univ : Finset (Elem p)) = univ := by ext x; simp [ptsOf]
    rw [this, card_univ]
    simp [Pt, ZMod.card, sq]
  obtain ⟨Y, hY_build, hY_lo, hY_hi⟩ := hex_medium univ hbuild_fin (by rw [hcard_univ]; nlinarith)
  exact hm_no_adm (ptsOf Y) hY_lo hY_hi (hadm_buildable Y hY_build)

end MO467258Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_467258.main) :=
  MO467258Disproof.disproof_main
