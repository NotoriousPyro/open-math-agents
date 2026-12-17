import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R1
open Finset

namespace OMA.S101oe

open scoped Classical

/-- A strictly smaller rank forces a strictly smaller value. -/
lemma u_lt_of_rank_lt {α : Type} (V : Finset α) (u : α → ℝ) (p q : α)
    (h : (V.filter (fun x => u x < u p)).card < (V.filter (fun x => u x < u q)).card) :
    u p < u q := by
  by_contra hle
  rw [not_lt] at hle
  have hsub : V.filter (fun x => u x < u q) ⊆ V.filter (fun x => u x < u p) := by
    intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, lt_of_lt_of_le hx.2 hle⟩
  exact absurd (card_le_card hsub) (not_le.2 h)

/-- A strictly smaller value at a point of V gives a strictly smaller rank. -/
lemma rank_lt_of_u_lt {α : Type} (V : Finset α) (u : α → ℝ) (p q : α) (hp : p ∈ V)
    (h : u p < u q) :
    (V.filter (fun x => u x < u p)).card < (V.filter (fun x => u x < u q)).card := by
  apply card_lt_card
  have hsub : V.filter (fun x => u x < u p) ⊆ V.filter (fun x => u x < u q) := by
    intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, lt_trans hx.2 h⟩
  refine (ssubset_iff_of_subset hsub).2 ⟨p, ?_, ?_⟩
  · exact mem_filter.2 ⟨hp, h⟩
  · intro hmem
    exact lt_irrefl _ (mem_filter.1 hmem).2

/-- The rank is injective on V. -/
lemma rank_injOn {α : Type} (V : Finset α) (u : α → ℝ) (hu : Set.InjOn u V) :
    Set.InjOn (fun p => (V.filter (fun x => u x < u p)).card) V := by
  intro p hp q hq h
  by_contra hne
  have hne' : u p ≠ u q := fun he => hne (hu hp hq he)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact absurd h (ne_of_lt (rank_lt_of_u_lt V u p q hp hlt))
  · exact absurd h (ne_of_gt (rank_lt_of_u_lt V u q p hq hgt))

/-- Ranks are below the number of points. -/
lemma rank_lt_card {α : Type} (V : Finset α) (u : α → ℝ) (p : α) (hp : p ∈ V) :
    (V.filter (fun x => u x < u p)).card < V.card :=
  card_lt_card (filter_ssubset.2 ⟨p, hp, lt_irrefl _⟩)

/-- A block of an injective labelling has at most m points. -/
lemma block_card {α : Type} (V : Finset α) (r : α → ℕ) (hr : Set.InjOn r V) (m : ℕ)
    (hm : 0 < m) (b : ℕ) : (V.filter (fun q => r q / m = b)).card ≤ m := by
  have h := card_le_card_of_injOn (s := V.filter (fun q => r q / m = b))
    (t := Finset.Ico (m * b) (m * b + m)) r ?_ ?_
  · rw [Nat.card_Ico] at h
    omega
  · intro q hq
    have hq' := (mem_filter.1 (mem_coe.1 hq)).2
    rw [mem_coe, mem_Ico]
    have h1 := Nat.div_add_mod (r q) m
    have h2 := Nat.mod_lt (r q) hm
    rw [hq'] at h1
    omega
  · intro x hx y hy hxy
    exact hr (mem_filter.1 (mem_coe.1 hx)).1
      (mem_filter.1 (mem_coe.1 hy)).1 hxy

/-- The ordered pairs of distinct points in a common block. -/
lemma pairs_card {α : Type} (V : Finset α) (blk : α → ℕ) (m : ℕ)
    (hblk : ∀ b, (V.filter (fun q => blk q = b)).card ≤ m) :
    ∃ P : Finset (α × α),
      (∀ p q, p ∈ V → q ∈ V → p ≠ q → blk p = blk q → (p, q) ∈ P) ∧
      (∀ pq ∈ P, pq.1 ≠ pq.2) ∧ P.card ≤ (m - 1) * V.card := by
  refine ⟨(V ×ˢ V).filter (fun pq : α × α => pq.1 ≠ pq.2 ∧ blk pq.1 = blk pq.2), ?_, ?_, ?_⟩
  · intro p q hp hq hne hb
    exact mem_filter.2 ⟨mem_product.2 ⟨hp, hq⟩, hne, hb⟩
  · intro pq hpq
    exact (mem_filter.1 hpq).2.1
  · have h1 := card_le_mul_card_image (f := Prod.fst)
      ((V ×ˢ V).filter (fun pq : α × α => pq.1 ≠ pq.2 ∧ blk pq.1 = blk pq.2)) (m - 1) ?_
    · refine h1.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
      intro a ha
      obtain ⟨pq, hpq, rfl⟩ := mem_image.1 ha
      exact (mem_product.1 (mem_filter.1 hpq).1).1
    · intro a ha
      obtain ⟨pq, hpq, rfl⟩ := mem_image.1 ha
      have hpqV := mem_product.1 (mem_filter.1 hpq).1
      have hle : (((V ×ˢ V).filter (fun pq : α × α => pq.1 ≠ pq.2 ∧ blk pq.1 = blk pq.2)).filter
          (fun x => x.1 = pq.1)).card
          ≤ ((V.filter (fun q => blk q = blk pq.1)).erase pq.1).card := by
        apply card_le_card_of_injOn Prod.snd
        · intro x hx
          have hx' := mem_filter.1 (mem_coe.1 hx)
          have hxP := mem_filter.1 hx'.1
          have hxV := mem_product.1 hxP.1
          rw [mem_coe, mem_erase, mem_filter]
          refine ⟨?_, hxV.2, ?_⟩
          · intro he
            exact hxP.2.1 (hx'.2.trans he.symm)
          · rw [← hxP.2.2, hx'.2]
        · intro x hx y hy hxy
          have hx' := mem_filter.1 (mem_coe.1 hx)
          have hy' := mem_filter.1 (mem_coe.1 hy)
          exact Prod.ext (hx'.2.trans hy'.2.symm) hxy
      have hmem : pq.1 ∈ V.filter (fun q => blk q = blk pq.1) :=
        mem_filter.2 ⟨hpqV.1, rfl⟩
      rw [card_erase_of_mem hmem] at hle
      exact hle.trans (Nat.sub_le_sub_right (hblk _) 1)

/-- Pigeonhole with an explicit fibre. -/
lemma pigeon {ι κ : Type} (G : Finset ι) (keys : Finset κ) (key : ι → κ)
    (hne : keys.Nonempty) (hmaps : ∀ l ∈ G, key l ∈ keys) :
    ∃ K ∈ keys, ∃ D : Finset ι, D ⊆ G ∧ (∀ l ∈ D, key l = K) ∧
      G.card ≤ keys.card * D.card := by
  obtain ⟨K, hK, hmax⟩ := exists_max_image keys
    (fun K => (G.filter (fun l => key l = K)).card) hne
  refine ⟨K, hK, G.filter (fun l => key l = K), filter_subset _ _,
    fun l hl => (mem_filter.1 hl).2, ?_⟩
  have hsum := card_eq_sum_card_fiberwise (s := G) (t := keys) (f := key)
    (fun l hl => hmaps l hl)
  have hle := sum_le_card_nsmul keys
    (fun K => (G.filter (fun l => key l = K)).card) _ hmax
  rw [smul_eq_mul] at hle
  exact hsum.le.trans hle

/-- The combinatorial core for an abstract block labelling. -/
theorem core_blk (s T m : ℕ) {α ι : Type} (V : Finset α) (A : Finset ι)
    (E : ι → Finset α) (blk : α → ℕ)
    (hT4 : 4 ≤ T) (hTs : 4 * s ≤ T)
    (hblkT : ∀ p ∈ V, blk p < T)
    (hblkm : ∀ b, (V.filter (fun q => blk q = b)).card ≤ m)
    (hmT : T * (m - 1) ≤ V.card)
    (hE : ∀ l ∈ A, E l ⊆ V ∧ (E l).card = 4)
    (hlin : ∀ l ∈ A, ∀ k ∈ A, ∀ p ∈ E l, ∀ q ∈ E l,
      p ≠ q → p ∈ E k → q ∈ E k → l = k)
    (hcard : V.card ^ 2 ≤ s * A.card) :
    ∃ K : Finset ℕ, ∃ _hK : K.card = 4, ∃ D ⊆ A, (∀ l ∈ D, (E l).image blk = K) ∧
      V.card ^ 2 ≤ (2 * s * T.choose 4) * D.card := by
  obtain ⟨P, hPmem, hPne, hP⟩ := pairs_card V blk m hblkm
  obtain ⟨B, G, hBG, hBmem, hGmem⟩ : ∃ B G : Finset ι, B.card + G.card = A.card ∧
      (∀ l ∈ B, l ∈ A ∧ ∃ pq ∈ P, pq.1 ∈ E l ∧ pq.2 ∈ E l) ∧
      (∀ l ∈ G, l ∈ A ∧ ¬ ∃ pq ∈ P, pq.1 ∈ E l ∧ pq.2 ∈ E l) :=
    ⟨_, _, card_filter_add_card_filter_not (s := A)
      (fun l => ∃ pq ∈ P, pq.1 ∈ E l ∧ pq.2 ∈ E l),
      fun l hl => mem_filter.1 hl, fun l hl => mem_filter.1 hl⟩
  have hB : B.card ≤ P.card := by
    apply card_le_card_of_forall_subsingleton
      (fun (l : ι) (pq : α × α) => pq.1 ∈ E l ∧ pq.2 ∈ E l)
    · intro l hl
      obtain ⟨pq, hpq, h⟩ := (hBmem l hl).2
      exact ⟨pq, hpq, h⟩
    · intro pq hpq l hl k hk
      obtain ⟨hlB, hl1, hl2⟩ := hl
      obtain ⟨hkB, hk1, hk2⟩ := hk
      exact hlin l (hBmem l hlB).1 k (hBmem k hkB).1 pq.1 hl1 pq.2 hl2 (hPne pq hpq) hk1 hk2
  have hGinj : ∀ l ∈ G, Set.InjOn blk (E l) := by
    intro l hl
    obtain ⟨hlA, hgood⟩ := hGmem l hl
    intro p hp q hq hb
    by_contra hne
    exact hgood ⟨(p, q), hPmem p q ((hE l hlA).1 (mem_coe.1 hp))
      ((hE l hlA).1 (mem_coe.1 hq)) hne hb, mem_coe.1 hp, mem_coe.1 hq⟩
  have hkeys : ∀ l ∈ G, (E l).image blk ∈ (range T).powersetCard 4 := by
    intro l hl
    have hlA := (hGmem l hl).1
    rw [mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro b hb
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hb
      exact mem_range.2 (hblkT p ((hE l hlA).1 hp))
    · rw [card_image_of_injOn (hGinj l hl)]
      exact (hE l hlA).2
  have hne : ((range T).powersetCard 4).Nonempty := by
    rw [powersetCard_nonempty, card_range]
    exact hT4
  obtain ⟨K, hK, D, hDG, hDK, hpig⟩ := pigeon G ((range T).powersetCard 4)
    (fun l => (E l).image blk) hne hkeys
  rw [card_powersetCard, card_range] at hpig
  refine ⟨K, (mem_powersetCard.1 hK).2, D, fun l hl => (hGmem l (hDG hl)).1, hDK, ?_⟩
  have hTB : T * B.card ≤ V.card ^ 2 := by
    calc T * B.card ≤ T * ((m - 1) * V.card) := Nat.mul_le_mul_left _ (hB.trans hP)
      _ = (T * (m - 1)) * V.card := by ring
      _ ≤ V.card * V.card := Nat.mul_le_mul_right _ hmT
      _ = V.card ^ 2 := by ring
  have h4 : 4 * (s * B.card) ≤ V.card ^ 2 := by
    calc 4 * (s * B.card) = (4 * s) * B.card := by ring
      _ ≤ T * B.card := Nat.mul_le_mul_right _ hTs
      _ ≤ V.card ^ 2 := hTB
  have h1 : s * A.card = s * B.card + s * G.card := by rw [← hBG, Nat.mul_add]
  have h3 : s * G.card ≤ s * (T.choose 4 * D.card) := Nat.mul_le_mul_left _ hpig
  have h5 : 2 * s * T.choose 4 * D.card = 2 * (s * (T.choose 4 * D.card)) := by ring
  rw [h5]
  generalize V.card ^ 2 = X at *
  omega

/-- Ordered extraction with explicit constants. -/
theorem core (s : ℕ) {α ι : Type} (V : Finset α) (A : Finset ι)
    (E : ι → Finset α) (u : α → ℝ) (hu : Set.InjOn u V)
    (hE : ∀ l ∈ A, E l ⊆ V ∧ (E l).card = 4)
    (hlin : ∀ l ∈ A, ∀ k ∈ A, ∀ p ∈ E l, ∀ q ∈ E l,
      p ≠ q → p ∈ E k → q ∈ E k → l = k)
    (hcard : V.card ^ 2 ≤ s * A.card) :
    ∃ W : Fin 4 → Finset α, (∀ i, W i ⊆ V) ∧
      (∀ i j, i < j → ∀ p ∈ W i, ∀ q ∈ W j, u p < u q) ∧
      ∃ D ⊆ A, (∀ l ∈ D, ∀ i, ∃ p ∈ W i, p ∈ E l) ∧
        V.card ^ 2 ≤ (2 * s * (4 * s + 4).choose 4) * D.card := by
  have hm : 0 < V.card / (4 * s + 4) + 1 := Nat.succ_pos _
  have hT : 0 < 4 * s + 4 := by omega
  obtain ⟨K, hK, D, hDA, hDK, hfin⟩ := core_blk s (4 * s + 4) (V.card / (4 * s + 4) + 1) V A E
    (fun p => (V.filter (fun x => u x < u p)).card / (V.card / (4 * s + 4) + 1))
    (by omega) (by omega)
    (by
      intro p hp
      have h1 := rank_lt_card V u p hp
      have h2 := Nat.lt_mul_div_succ V.card hT
      exact (Nat.div_lt_iff_lt_mul hm).2 (lt_trans h1 h2))
    (fun b => block_card V _ (rank_injOn V u hu) _ hm b)
    (by rw [Nat.add_sub_cancel]; exact Nat.mul_div_le _ _)
    hE hlin hcard
  refine ⟨fun i => V.filter (fun p => (V.filter (fun x => u x < u p)).card /
    (V.card / (4 * s + 4) + 1) = K.orderEmbOfFin hK i), ?_, ?_, D, hDA, ?_, hfin⟩
  · intro i
    exact filter_subset _ _
  · intro i j hij p hp q hq
    have hp' := (mem_filter.1 hp).2
    have hq' := (mem_filter.1 hq).2
    have hlt : K.orderEmbOfFin hK i < K.orderEmbOfFin hK j :=
      (K.orderEmbOfFin hK).strictMono hij
    rw [← hp', ← hq'] at hlt
    exact u_lt_of_rank_lt V u p q (Nat.lt_of_div_lt_div hlt)
  · intro l hl i
    have hmem : K.orderEmbOfFin hK i ∈ (E l).image (fun p =>
        (V.filter (fun x => u x < u p)).card / (V.card / (4 * s + 4) + 1)) := by
      rw [hDK l hl]
      exact orderEmbOfFin_mem K hK i
    obtain ⟨p, hp, hpb⟩ := mem_image.1 hmem
    exact ⟨p, mem_filter.2 ⟨(hE l (hDA hl)).1 hp, hpb⟩, hp⟩

end OMA.S101oe

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R1.H1 := by
  intro s
  refine ⟨2 * s * (4 * s + 4).choose 4, 1, ?_⟩
  intro α ι V A E u _ hu hE hlin hcard
  exact OMA.S101oe.core s V A E u hu hE hlin hcard
