import OMAStatements.S_oeis_a360254
open Real

noncomputable def q8g (δ : ℝ) : ℝ := sqrt 6 * (1 + δ)
noncomputable def q8k (δ : ℝ) : ℝ := Real.pi * (1 - δ) ^ 2 / q8g δ
noncomputable def q8c (δ : ℝ) : ℝ := Real.pi * δ ^ 2 / q8g δ
noncomputable def q8h (δ : ℝ) : ℝ := Real.pi / q8g δ
noncomputable def q8s (n : ℕ) : ℝ := sqrt (sqrt n)
noncomputable def q8t (δ : ℝ) (n : ℕ) : ℝ := q8h δ * sqrt n - 3 - 2 * q8s n
noncomputable def q8r : ℝ := -2 * Real.pi / sqrt 3
noncomputable def q8e6 : ℝ := (sqrt 6 / Real.pi) * exp q8r
noncomputable def q8z (β R : ℝ) : ℝ := Real.pi ^ 2 / (6 * β) - 1 / (β * R) - 2 * sqrt R
noncomputable def q8w (n : ℕ) : Finset (Nat.Partition n) :=
  by classical exact Finset.univ.filter (fun p => p.parts.card ≤ 2 * p.parts.dedup.card)

namespace OMA.S_oeis_a360254_proof

open Filter Topology
open scoped Classical

private noncomputable def P (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

private lemma P_pos (n : ℕ) : 0 < P n :=
  Fintype.card_pos_iff.mpr ⟨Nat.Partition.indiscrete n⟩

private lemma P_mono_succ (n : ℕ) : P n ≤ P (n + 1) := by
  refine Fintype.card_le_of_injective
    (fun p : Nat.Partition n =>
      ⟨1 ::ₘ p.parts, fun hi => by
        rw [Multiset.mem_cons] at hi
        rcases hi with rfl | hi
        · exact Nat.zero_lt_one
        · exact p.parts_pos hi,
        by rw [Multiset.sum_cons, p.parts_sum, add_comm]⟩)
    fun p q h => by
      ext1
      have := congrArg Nat.Partition.parts h
      simpa using this

private lemma P_mono {m n : ℕ} (h : m ≤ n) : P m ≤ P n :=
  monotone_nat_of_le_succ P_mono_succ h

private lemma card_mul_le_two_sum_of_pos (S : Finset ℕ) (hS : ∀ x ∈ S, 1 ≤ x) :
    S.card * (S.card + 1) ≤ 2 * ∑ x ∈ S, x := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp at hcard; subst hcard; simp
    · set m := S.max' hne
      have hm_mem : m ∈ S := S.max'_mem hne
      have hm_ge : ∀ x ∈ S, x ≤ m := fun x hx => S.le_max' x hx
      have hsub : S ⊆ Finset.Icc 1 m := fun x hx => Finset.mem_Icc.mpr ⟨hS x hx, hm_ge x hx⟩
      have hcard_le_m : S.card ≤ m := by
        simpa using Finset.card_le_card hsub
      set S' := S.erase m
      have hS'_card : S'.card + 1 = S.card := Finset.card_erase_add_one hm_mem
      have hlt : S'.card < k := by omega
      have hih := ih S'.card hlt S' (fun x hx => hS x (Finset.erase_subset m S hx)) rfl
      have hsum : ∑ x ∈ S', x + m = ∑ x ∈ S, x := Finset.sum_erase_add S (fun x => x) hm_mem
      rw [← hcard, ← hS'_card]
      rw [← hS'_card] at hcard_le_m
      nlinarith

private lemma bad_parts_card_le {n : ℕ} {p : Nat.Partition n}
    (hp : p.parts.card ≤ 2 * p.parts.dedup.card) :
    p.parts.card ≤ Nat.sqrt (8 * n) := by
  have hS_pos : ∀ x ∈ p.parts.toFinset, 1 ≤ x := fun x hx =>
    p.parts_pos (Multiset.mem_toFinset.mp hx)
  have hcard_eq : p.parts.toFinset.card = p.parts.dedup.card := rfl
  have hsum_le : ∑ x ∈ p.parts.toFinset, x ≤ n := by
    calc ∑ x ∈ p.parts.toFinset, x
        = p.parts.dedup.sum := by
          rw [Finset.sum_eq_multiset_sum]
          change (p.parts.dedup.map id).sum = p.parts.dedup.sum
          simp
      _ ≤ p.parts.sum := by
          obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp (Multiset.dedup_le p.parts)
          conv_rhs => rw [ht, Multiset.sum_add]
          exact Nat.le_add_right _ _
      _ = n := p.parts_sum
  have h1 := card_mul_le_two_sum_of_pos p.parts.toFinset hS_pos
  have h2 : p.parts.dedup.card * p.parts.dedup.card ≤ 2 * n := by
    rw [← hcard_eq]
    nlinarith
  have h3 : p.parts.card * p.parts.card ≤ 8 * n := by nlinarith
  exact Nat.le_sqrt.mpr h3

private lemma multiset_filter_le_card (m : Multiset ℕ) (k : ℕ) :
    (m.filter (fun x => k ≤ x)).card = (m.map (fun x => if k ≤ x then 1 else 0)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases h : k ≤ a
    · simp [Multiset.filter_cons_of_pos, h, ih]; ring
    · simp [Multiset.filter_cons_of_neg, h, ih]

private lemma multiset_sum_map_sum_Icc (m : Multiset ℕ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (m.map (fun x => if k ≤ x then 1 else 0)).sum =
      (m.map (fun x => ∑ k ∈ Finset.Icc 1 n, if k ≤ x then 1 else 0)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, ih]

private noncomputable def conjParts (n : ℕ) (p : Nat.Partition n) : Multiset ℕ :=
  (Finset.Icc 1 n).val.map (fun k => (p.parts.filter (fun x => k ≤ x)).card)

private lemma conjParts_sum {n : ℕ} (p : Nat.Partition n) : (conjParts n p).sum = n := by
  unfold conjParts
  change ∑ k ∈ Finset.Icc 1 n, (p.parts.filter (fun x => k ≤ x)).card = n
  simp_rw [multiset_filter_le_card]
  rw [multiset_sum_map_sum_Icc]
  have hmap : p.parts.map (fun x => ∑ k ∈ Finset.Icc 1 n, if k ≤ x then 1 else 0) = p.parts := by
    conv_rhs => rw [← Multiset.map_id p.parts]
    refine Multiset.map_congr rfl fun x hx => ?_
    have hx1 : 1 ≤ x := p.parts_pos hx
    have hxn : x ≤ n := Nat.Partition.le_of_mem_parts hx
    have hfilt : (Finset.Icc 1 n).filter (· ≤ x) = Finset.Icc 1 x := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one,
      hfilt, Nat.card_Icc]
    simp only [id_eq]
    omega
  rw [hmap, p.parts_sum]

private noncomputable def conjPartition {n : ℕ} (p : Nat.Partition n) : Nat.Partition n :=
  Nat.Partition.ofSums n (conjParts n p) (conjParts_sum p)

private lemma conjPartition_parts_le {n K : ℕ} {p : Nat.Partition n}
    (hp : p.parts.card ≤ K) : ∀ y ∈ (conjPartition p).parts, y ≤ K := by
  intro y hy
  simp only [conjPartition, Nat.Partition.ofSums_parts, Multiset.mem_filter, conjParts,
    Multiset.mem_map, Finset.mem_val] at hy
  rcases hy with ⟨⟨k, _, rfl⟩, _⟩
  exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans hp

private lemma downward_closed_Icc_eq_of_card_eq {n : ℕ} {A B : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 n) (hB : B ⊆ Finset.Icc 1 n)
    (hAd : ∀ x y, 1 ≤ x → x ≤ y → y ∈ A → x ∈ A)
    (hBd : ∀ x y, 1 ≤ x → x ≤ y → y ∈ B → x ∈ B)
    (hcard : A.card = B.card) : A = B := by
  by_contra hne
  have hdiff : (A \ B).Nonempty ∨ (B \ A).Nonempty := by
    rw [Finset.sdiff_nonempty, Finset.sdiff_nonempty]
    by_contra h
    push Not at h
    exact hne (Finset.Subset.antisymm h.1 h.2)
  rcases hdiff with ⟨a, ha⟩ | ⟨b, hb⟩
  · rw [Finset.mem_sdiff] at ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (hA ha.1)).1
    have hsubA : Finset.Icc 1 a ⊆ A := fun x hx =>
      hAd x a (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2 ha.1
    have hsubB : B ⊆ Finset.Ico 1 a := fun y hy => by
      have hy1 : 1 ≤ y := (Finset.mem_Icc.mp (hB hy)).1
      refine Finset.mem_Ico.mpr ⟨hy1, ?_⟩
      by_contra hya
      push Not at hya
      exact ha.2 (hBd a y ha1 hya hy)
    have h1 := Finset.card_le_card hsubA
    have h2 := Finset.card_le_card hsubB
    simp only [Nat.card_Icc, Nat.card_Ico] at h1 h2
    omega
  · rw [Finset.mem_sdiff] at hb
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (hB hb.1)).1
    have hsubB : Finset.Icc 1 b ⊆ B := fun x hx =>
      hBd x b (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2 hb.1
    have hsubA : A ⊆ Finset.Ico 1 b := fun y hy => by
      have hy1 : 1 ≤ y := (Finset.mem_Icc.mp (hA hy)).1
      refine Finset.mem_Ico.mpr ⟨hy1, ?_⟩
      by_contra hyb
      push Not at hyb
      exact hb.2 (hAd b y hb1 hyb hy)
    have h1 := Finset.card_le_card hsubB
    have h2 := Finset.card_le_card hsubA
    simp only [Nat.card_Icc, Nat.card_Ico] at h1 h2
    omega

private lemma multiset_filter_le_eq_count_add (s : Multiset ℕ) (k : ℕ) :
    (s.filter (fun x => k ≤ x)).card = s.count k + (s.filter (fun x => k + 1 ≤ x)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases h1 : k = a
    · subst h1
      have ha : (Multiset.filter (fun x => k ≤ x) (k ::ₘ s)).card =
          (Multiset.filter (fun x => k ≤ x) s).card + 1 := by
        rw [Multiset.filter_cons_of_pos s (by omega : k ≤ k), Multiset.card_cons]
      have hb : (Multiset.filter (fun x => k + 1 ≤ x) (k ::ₘ s)).card =
          (Multiset.filter (fun x => k + 1 ≤ x) s).card := by
        rw [Multiset.filter_cons_of_neg s (by omega : ¬ (k + 1 ≤ k))]
      rw [ha, hb, Multiset.count_cons_self, ih]
      omega
    · by_cases h2 : k ≤ a
      · have h3 : k + 1 ≤ a := by omega
        have ha : (Multiset.filter (fun x => k ≤ x) (a ::ₘ s)).card =
            (Multiset.filter (fun x => k ≤ x) s).card + 1 := by
          rw [Multiset.filter_cons_of_pos s h2, Multiset.card_cons]
        have hb : (Multiset.filter (fun x => k + 1 ≤ x) (a ::ₘ s)).card =
            (Multiset.filter (fun x => k + 1 ≤ x) s).card + 1 := by
          rw [Multiset.filter_cons_of_pos s h3, Multiset.card_cons]
        rw [ha, hb, Multiset.count_cons_of_ne h1, ih]
        omega
      · have h3 : ¬ (k + 1 ≤ a) := by omega
        have ha : (Multiset.filter (fun x => k ≤ x) (a ::ₘ s)).card =
            (Multiset.filter (fun x => k ≤ x) s).card := by
          rw [Multiset.filter_cons_of_neg s h2]
        have hb : (Multiset.filter (fun x => k + 1 ≤ x) (a ::ₘ s)).card =
            (Multiset.filter (fun x => k + 1 ≤ x) s).card := by
          rw [Multiset.filter_cons_of_neg s h3]
        rw [ha, hb, Multiset.count_cons_of_ne h1, ih]

private lemma conjPartition_injective (n : ℕ) :
    Function.Injective (conjPartition (n := n)) := by
  intro p q hpq
  have hparts : (conjPartition p).parts = (conjPartition q).parts := congrArg Nat.Partition.parts hpq
  have hcount_eq : ∀ k ∈ Finset.Icc 1 n,
      (p.parts.filter (fun x => k ≤ x)).card = (q.parts.filter (fun x => k ≤ x)).card := by
    have hm : ∀ m : ℕ, 1 ≤ m → ∀ k ∈ Finset.Icc 1 n,
        m ≤ (p.parts.filter (fun x => k ≤ x)).card ↔ m ≤ (q.parts.filter (fun x => k ≤ x)).card := by
      intro m hm1
      set A := (Finset.Icc 1 n).filter (fun k => m ≤ (p.parts.filter (fun x => k ≤ x)).card)
      set B := (Finset.Icc 1 n).filter (fun k => m ≤ (q.parts.filter (fun x => k ≤ x)).card)
      have hcard_r : ∀ r : Nat.Partition n,
          ((conjPartition r).parts.filter (fun x => m ≤ x)).card =
            ((Finset.Icc 1 n).filter (fun k => m ≤ (r.parts.filter (fun x => k ≤ x)).card)).card := by
        intro r
        rw [conjPartition, Nat.Partition.ofSums_parts, Multiset.filter_filter]
        have hf : (conjParts n r).filter (fun a => m ≤ a ∧ a ≠ 0) =
            (conjParts n r).filter (fun a => m ≤ a) :=
          Multiset.filter_congr fun a _ => by constructor <;> intro ha <;> omega
        rw [hf, conjParts, Multiset.filter_map, Multiset.card_map]
        rfl
      have hcardAB : A.card = B.card := by
        rw [← hcard_r p, ← hcard_r q, hparts]
      have hAB : A = B := downward_closed_Icc_eq_of_card_eq
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (fun x y hx1 hxy hy => by
          rw [Finset.mem_filter, Finset.mem_Icc] at hy ⊢
          refine ⟨⟨hx1, hxy.trans hy.1.2⟩, hy.2.trans (Multiset.card_le_card ?_)⟩
          rw [Multiset.le_iff_count]
          intro z
          by_cases hxz : x ≤ z <;> by_cases hyz : y ≤ z <;> simp [hxz, hyz] <;> omega)
        (fun x y hx1 hxy hy => by
          rw [Finset.mem_filter, Finset.mem_Icc] at hy ⊢
          refine ⟨⟨hx1, hxy.trans hy.1.2⟩, hy.2.trans (Multiset.card_le_card ?_)⟩
          rw [Multiset.le_iff_count]
          intro z
          by_cases hxz : x ≤ z <;> by_cases hyz : y ≤ z <;> simp [hxz, hyz] <;> omega)
        hcardAB
      intro k hk
      have := Finset.ext_iff.mp hAB k
      simpa [A, B, hk] using this
    intro k hk
    apply Nat.le_antisymm
    · by_cases h0 : (p.parts.filter (fun x => k ≤ x)).card = 0
      · omega
      · exact (hm _ (Nat.pos_of_ne_zero h0) k hk).mp le_rfl
    · by_cases h0 : (q.parts.filter (fun x => k ≤ x)).card = 0
      · omega
      · exact (hm _ (Nat.pos_of_ne_zero h0) k hk).mpr le_rfl
  have hcount_ge1 : ∀ k, 1 ≤ k →
      (p.parts.filter (fun x => k ≤ x)).card = (q.parts.filter (fun x => k ≤ x)).card := by
    intro k hk1
    by_cases hkn : k ≤ n
    · exact hcount_eq k (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)
    · have hp0 : p.parts.filter (fun x => k ≤ x) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro x hx
        have := Nat.Partition.le_of_mem_parts hx
        omega
      have hq0 : q.parts.filter (fun x => k ≤ x) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro x hx
        have := Nat.Partition.le_of_mem_parts hx
        omega
      simp [hp0, hq0]
  ext1
  rw [Multiset.ext]
  intro k
  by_cases hk0 : k = 0
  · subst hk0
    have hp0 : p.parts.count 0 = 0 := Multiset.count_eq_zero.mpr fun h => Nat.ne_of_gt (p.parts_pos h) rfl
    have hq0 : q.parts.count 0 = 0 := Multiset.count_eq_zero.mpr fun h => Nat.ne_of_gt (q.parts_pos h) rfl
    rw [hp0, hq0]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have h1 := multiset_filter_le_eq_count_add p.parts k
    have h2 := multiset_filter_le_eq_count_add q.parts k
    have ha := hcount_ge1 k hk1
    have hb := hcount_ge1 (k + 1) (by omega)
    omega

private lemma bad_card_le_restricted (n K : ℕ) :
    (Finset.univ.filter (fun p : Nat.Partition n => p.parts.card ≤ K)).card ≤
      (Finset.univ.filter (fun q : Nat.Partition n => ∀ y ∈ q.parts, y ≤ K)).card := by
  refine Finset.card_le_card_of_injOn conjPartition ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, conjPartition_parts_le hp.2⟩
  · intro p _ q _ hpq
    exact conjPartition_injective n hpq

private lemma multiset_count_mul_le_sum (s : Multiset ℕ) (k : ℕ) :
    s.count k * k ≤ s.sum := by
  have hle : Multiset.replicate (s.count k) k ≤ s := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : k = x
    · subst hx; simp
    · simp [Multiset.count_replicate, hx]
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
  calc s.count k * k = (Multiset.replicate (s.count k) k).sum := by simp
    _ ≤ (Multiset.replicate (s.count k) k).sum + t.sum := Nat.le_add_right _ _
    _ = s.sum := by rw [← Multiset.sum_add, ← ht]

private lemma partition_sum_Icc_eq {n K : ℕ} (q : Nat.Partition n) (hq : ∀ y ∈ q.parts, y ≤ K) :
    ∑ x : {k // k ∈ Finset.Icc 1 K}, x.1 * q.parts.count x.1 = n := by
  have h1 : ∑ x : {k // k ∈ Finset.Icc 1 K}, x.1 * q.parts.count x.1 =
      ∑ k ∈ Finset.Icc 1 K, q.parts.count k * k := by
    rw [← Finset.sum_coe_sort (Finset.Icc 1 K) (fun k => q.parts.count k * k)]
    refine Finset.sum_congr rfl fun k _ => mul_comm k.1 _
  rw [h1]
  have h2 : ∑ k ∈ Finset.Icc 1 K, q.parts.count k * k = q.parts.sum := by
    have hsm : ∑ m ∈ q.parts.toFinset, q.parts.count m * m = q.parts.sum := by
      simpa [smul_eq_mul] using (Finset.sum_multiset_count q.parts).symm
    rw [← hsm]
    symm
    refine Finset.sum_subset (fun y hy => ?_) (fun k _ hk => ?_)
    · rw [Multiset.mem_toFinset] at hy
      exact Finset.mem_Icc.mpr ⟨q.parts_pos hy, hq y hy⟩
    · rw [Multiset.mem_toFinset] at hk
      simp [Multiset.count_eq_zero.mpr hk]
  exact h2.trans q.parts_sum

private noncomputable def partToFinFun {n K : ℕ} (q : Nat.Partition n)
    (x : {k // k ∈ Finset.Icc 1 K}) : Fin (n + 1) :=
  ⟨q.parts.count x.1, Nat.lt_succ_of_le (by
    have hx1 : 1 ≤ x.1 := (Finset.mem_Icc.mp x.2).1
    have hle := multiset_count_mul_le_sum q.parts x.1
    rw [q.parts_sum] at hle
    exact (Nat.le_mul_of_pos_right _ hx1).trans hle)⟩

private lemma restricted_card_mul_exp_le (n K : ℕ) (α : ℝ) :
    ((Finset.univ.filter (fun q : Nat.Partition n => ∀ y ∈ q.parts, y ≤ K)).card : ℝ) *
        exp (-α * n) ≤
      ∏ k ∈ Finset.Icc 1 K, ∑ j ∈ Finset.range (n + 1), (exp (-α * k)) ^ j := by
  set S := Finset.univ.filter (fun q : Nat.Partition n => ∀ y ∈ q.parts, y ≤ K)
  have hinj : Set.InjOn (partToFinFun (n := n) (K := K)) (S : Set (Nat.Partition n)) := by
    intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_filter] at hp hq
    ext1
    rw [Multiset.ext]
    intro k
    by_cases hk : k ∈ Finset.Icc 1 K
    · exact congrArg Fin.val (congrFun hpq ⟨k, hk⟩)
    · have hp0 : p.parts.count k = 0 := Multiset.count_eq_zero.mpr fun h =>
        hk (Finset.mem_Icc.mpr ⟨p.parts_pos h, hp.2 k h⟩)
      have hq0 : q.parts.count k = 0 := Multiset.count_eq_zero.mpr fun h =>
        hk (Finset.mem_Icc.mpr ⟨q.parts_pos h, hq.2 k h⟩)
      rw [hp0, hq0]
  have hval : ∀ q ∈ S,
      ∏ x : {k // k ∈ Finset.Icc 1 K}, (exp (-α * x.1)) ^ (partToFinFun q x : ℕ) =
        exp (-α * n) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    simp_rw [← exp_nat_mul]
    rw [← exp_sum]
    congr 1
    have hsum : ∑ x : {k // k ∈ Finset.Icc 1 K}, ((partToFinFun q x : ℕ) : ℝ) * (-α * x.1) =
        -α * ∑ x : {k // k ∈ Finset.Icc 1 K}, (x.1 : ℝ) * ((partToFinFun q x : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsum]
    have hnat : ∑ x : {k // k ∈ Finset.Icc 1 K}, x.1 * (partToFinFun q x : ℕ) = n :=
      partition_sum_Icc_eq q hq.2
    have hreal : ∑ x : {k // k ∈ Finset.Icc 1 K}, (x.1 : ℝ) * ((partToFinFun q x : ℕ) : ℝ) = (n : ℝ) :=
      mod_cast hnat
    rw [hreal]
  rw [← Finset.prod_coe_sort (Finset.Icc 1 K) (fun k => ∑ j ∈ Finset.range (n + 1), (exp (-α * k)) ^ j)]
  have hfin : ∀ x : {k // k ∈ Finset.Icc 1 K},
      ∑ j ∈ Finset.range (n + 1), (exp (-α * x.1)) ^ j =
        ∑ j : Fin (n + 1), (exp (-α * x.1)) ^ (j : ℕ) :=
    fun x => (Fin.sum_univ_eq_sum_range (fun j => (exp (-α * x.1)) ^ j) (n + 1)).symm
  simp_rw [hfin]
  rw [Fintype.prod_sum]
  have hS_eq : (S.card : ℝ) * exp (-α * n) =
      ∑ q ∈ S, ∏ x : {k // k ∈ Finset.Icc 1 K}, (exp (-α * x.1)) ^ (partToFinFun q x : ℕ) := by
    calc (S.card : ℝ) * exp (-α * n) = ∑ _q ∈ S, exp (-α * n) := by simp [nsmul_eq_mul]
      _ = ∑ q ∈ S, ∏ x : {k // k ∈ Finset.Icc 1 K}, (exp (-α * x.1)) ^ (partToFinFun q x : ℕ) :=
          Finset.sum_congr rfl fun q hq => (hval q hq).symm
  rw [hS_eq]
  calc ∑ q ∈ S, ∏ x : {k // k ∈ Finset.Icc 1 K}, (exp (-α * x.1)) ^ (partToFinFun q x : ℕ)
      = ∑ c ∈ S.image (partToFinFun (n := n) (K := K)),
          ∏ x : {k // k ∈ Finset.Icc 1 K}, (exp (-α * x.1)) ^ (c x : ℕ) :=
        (Finset.sum_image (f := fun c : {k // k ∈ Finset.Icc 1 K} → Fin (n + 1) =>
          ∏ x : {k // k ∈ Finset.Icc 1 K}, (exp (-α * x.1)) ^ (c x : ℕ)) hinj).symm
    _ ≤ ∑ c : {k // k ∈ Finset.Icc 1 K} → Fin (n + 1),
          ∏ x : {k // k ∈ Finset.Icc 1 K}, (exp (-α * x.1)) ^ (c x : ℕ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity

private lemma prod_geom_sum_le_exp (n K : ℕ) {α : ℝ} (hα : 0 < α) :
    ∏ k ∈ Finset.Icc 1 K, ∑ j ∈ Finset.range (n + 1), (exp (-α * k)) ^ j ≤
      exp (∑ k ∈ Finset.Icc 1 K, (-log (1 - exp (-α * k)))) := by
  rw [exp_sum]
  refine Finset.prod_le_prod (fun k _ => Finset.sum_nonneg fun _ _ => by positivity) fun k hk => ?_
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hr_lt : exp (-α * k) < 1 := exp_lt_one_iff.mpr (by nlinarith)
  have h1r : 0 < 1 - exp (-α * k) := sub_pos.mpr hr_lt
  calc ∑ j ∈ Finset.range (n + 1), (exp (-α * k)) ^ j
      = (1 - (exp (-α * k)) ^ (n + 1)) / (1 - exp (-α * k)) := by
        rw [geom_sum_eq hr_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    _ ≤ 1 / (1 - exp (-α * k)) := by
        gcongr
        exact sub_le_self 1 (by positivity)
    _ = exp (-log (1 - exp (-α * k))) := by
        rw [exp_neg, exp_log h1r, one_div]

private lemma mul_sum_exp_neg_eq (t : ℝ) (K : ℕ) :
    (exp t - 1) * ∑ k ∈ Finset.Icc 1 K, exp (-t * k) = 1 - exp (-t * K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : K + 1 ∉ Finset.Icc 1 K := by simp
    rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
    have hexp : exp t * exp (-t * ↑(K + 1)) = exp (-t * ↑K) := by
      rw [← exp_add]
      congr 1
      push_cast
      ring
    linarith

private lemma sum_exp_neg_le {t : ℝ} (ht : 0 < t) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, exp (-t * k) ≤ (1 - exp (-t * K)) / t := by
  have hexp_ge : t ≤ exp t - 1 := by linarith [add_one_le_exp t]
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 K, exp (-t * k) :=
    Finset.sum_nonneg fun _ _ => (exp_pos _).le
  have h1 : t * ∑ k ∈ Finset.Icc 1 K, exp (-t * k) ≤ 1 - exp (-t * K) := by
    calc t * ∑ k ∈ Finset.Icc 1 K, exp (-t * k)
        ≤ (exp t - 1) * ∑ k ∈ Finset.Icc 1 K, exp (-t * k) :=
          mul_le_mul_of_nonneg_right hexp_ge hsum_nn
      _ = 1 - exp (-t * K) := mul_sum_exp_neg_eq t K
  exact (le_div_iff₀ ht).mpr (by linarith)

private lemma hasSum_zeta_shifted :
    HasSum (fun r : ℕ => (1 : ℝ) / ((r : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
  have hz' : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)
      (Real.pi ^ 2 / 6 + ∑ i ∈ Finset.range 1, (1 : ℝ) / (i : ℝ) ^ 2) := by
    simpa using hasSum_zeta_two
  simpa [Nat.cast_add, Nat.cast_one] using (hasSum_nat_add_iff 1).mpr hz'

private lemma sum_neg_log_one_sub_exp_le {α : ℝ} (hα : 0 < α) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (-log (1 - exp (-α * k))) ≤
      Real.pi ^ 2 / (6 * α) - exp (-α * K) / α := by
  have hlog : ∀ k ∈ Finset.Icc 1 K,
      HasSum (fun r : ℕ => (exp (-α * k)) ^ (r + 1) / (r + 1))
        (-log (1 - exp (-α * k))) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    refine hasSum_pow_div_log_of_abs_lt_one ?_
    rw [abs_of_pos (exp_pos _), exp_lt_one_iff]
    nlinarith
  have hLHS : HasSum (fun r : ℕ => ∑ k ∈ Finset.Icc 1 K, (exp (-α * k)) ^ (r + 1) / (r + 1))
      (∑ k ∈ Finset.Icc 1 K, (-log (1 - exp (-α * k)))) :=
    hasSum_sum hlog
  have hz_alpha : HasSum (fun r : ℕ => 1 / (α * ((r : ℝ) + 1) ^ 2)) (Real.pi ^ 2 / (6 * α)) := by
    rw [show (fun r : ℕ => 1 / (α * ((r : ℝ) + 1) ^ 2)) =
          (fun r : ℕ => (1 / ((r : ℝ) + 1) ^ 2) / α) by ext r; field_simp,
        show Real.pi ^ 2 / (6 * α) = (Real.pi ^ 2 / 6) / α by ring]
    exact hasSum_zeta_shifted.div_const α
  have hpt : HasSum (fun r : ℕ => if r = 0 then exp (-α * K) / α else 0)
      (exp (-α * K) / α) := hasSum_ite_eq 0 (exp (-α * K) / α)
  have hRHS := hz_alpha.sub hpt
  refine hasSum_le (fun r => ?_) hLHS hRHS
  rcases r with _ | r
  · simp only [zero_add, pow_one, Nat.cast_zero, div_one, ↓reduceIte, mul_one, one_pow]
    have h1 := sum_exp_neg_le hα K
    linarith [div_sub_div_same (1 : ℝ) (exp (-α * K)) α]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero]
    have hmul : ∑ k ∈ Finset.Icc 1 K, (exp (-α * k)) ^ (r + 1 + 1) / ((r + 1 : ℕ) + 1 : ℝ) =
        (∑ k ∈ Finset.Icc 1 K, exp (-(α * (((r + 1 : ℕ) : ℝ) + 1)) * k)) /
          (((r + 1 : ℕ) : ℝ) + 1) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← exp_nat_mul]
      congr 2
      push_cast
      ring
    rw [hmul]
    have ht : 0 < α * (((r + 1 : ℕ) : ℝ) + 1) := by positivity
    have h1 := sum_exp_neg_le ht K
    have h2 : (1 - exp (-(α * (((r + 1 : ℕ) : ℝ) + 1)) * K)) /
          (α * (((r + 1 : ℕ) : ℝ) + 1)) ≤
        1 / (α * (((r + 1 : ℕ) : ℝ) + 1)) := by
      gcongr
      exact sub_le_self 1 (by positivity)
    calc (∑ k ∈ Finset.Icc 1 K, exp (-(α * (((r + 1 : ℕ) : ℝ) + 1)) * k)) /
            (((r + 1 : ℕ) : ℝ) + 1)
        ≤ (1 / (α * (((r + 1 : ℕ) : ℝ) + 1))) / (((r + 1 : ℕ) : ℝ) + 1) := by
          gcongr; exact h1.trans h2
      _ = 1 / (α * (((r + 1 : ℕ) : ℝ) + 1) ^ 2) := by
          field_simp

private lemma P_le_exp (m : ℕ) :
    (P m : ℝ) ≤ exp (Real.pi * sqrt (2 * m / 3)) := by
  by_cases hm : m = 0
  · subst hm
    have : P 0 = 1 := by simp [P]
    simp [this]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    set α := Real.pi / sqrt (6 * m)
    have hα : 0 < α := by positivity
    have hS : Finset.univ.filter (fun q : Nat.Partition m => ∀ y ∈ q.parts, y ≤ m) = Finset.univ := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact fun y hy => Nat.Partition.le_of_mem_parts hy
    have h1 := restricted_card_mul_exp_le m m α
    rw [hS, Finset.card_univ] at h1
    change (P m : ℝ) * exp (-α * m) ≤ _ at h1
    have h2 := h1.trans (prod_geom_sum_le_exp m m hα)
    have h3 := sum_neg_log_one_sub_exp_le hα m
    have h4 : ∑ k ∈ Finset.Icc 1 m, (-log (1 - exp (-α * k))) ≤ Real.pi ^ 2 / (6 * α) := by
      linarith [show 0 ≤ exp (-α * m) / α by positivity]
    have h5 : (P m : ℝ) ≤ exp (α * m + Real.pi ^ 2 / (6 * α)) := by
      calc (P m : ℝ) = (P m : ℝ) * exp (-α * m) * exp (α * m) := by
            rw [mul_assoc, ← exp_add]; simp
        _ ≤ exp (∑ k ∈ Finset.Icc 1 m, (-log (1 - exp (-α * k)))) * exp (α * m) :=
            mul_le_mul_of_nonneg_right h2 (exp_pos _).le
        _ ≤ exp (Real.pi ^ 2 / (6 * α)) * exp (α * m) :=
            mul_le_mul_of_nonneg_right (exp_le_exp.mpr h4) (exp_pos _).le
        _ = exp (α * m + Real.pi ^ 2 / (6 * α)) := by rw [← exp_add]; ring_nf
    refine h5.trans_eq (congrArg exp ?_)
    have hsq6 : sqrt (6 * m) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
    have hsq6_sq : sqrt (6 * m) ^ 2 = 6 * m := sq_sqrt (by positivity)
    have hsq23 : sqrt (6 * m) = 3 * sqrt (2 * m / 3) := by
      rw [show (6 * (m : ℝ)) = 9 * (2 * m / 3) by ring, sqrt_mul (by norm_num),
        show (9 : ℝ) = 3 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    dsimp [α]
    calc Real.pi / sqrt (6 * m) * m + Real.pi ^ 2 / (6 * (Real.pi / sqrt (6 * m)))
        = Real.pi * (6 * m + sqrt (6 * m) ^ 2) / (6 * sqrt (6 * m)) := by
          field_simp [pi_ne_zero, hsq6]
      _ = Real.pi * (12 * m) / (6 * sqrt (6 * m)) := by rw [hsq6_sq]; ring
      _ = Real.pi * (2 * m) / (3 * sqrt (2 * m / 3)) := by rw [hsq23]; ring
      _ = Real.pi * ((2 * m / 3) / sqrt (2 * m / 3)) := by ring
      _ = Real.pi * sqrt (2 * m / 3) := by rw [div_sqrt]

private lemma bad_le_exp {n : ℕ} (hn : 1 ≤ n) :
    ((q8w n).card : ℝ) ≤
      exp (Real.pi * sqrt (2 * n / 3) -
        q8e6 * sqrt n) := by
  set K := Nat.sqrt (8 * n)
  set α := Real.pi / sqrt (6 * n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hα : 0 < α := by positivity
  have hcard1 : (q8w n).card ≤
      (Finset.univ.filter (fun p : Nat.Partition n => p.parts.card ≤ K)).card :=
    Finset.card_le_card fun p hp => by
      unfold q8w at hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, bad_parts_card_le hp.2⟩
  have hcard2 := hcard1.trans (bad_card_le_restricted n K)
  have hcardR : ((q8w n).card : ℝ) ≤
      _ := Nat.cast_le.mpr hcard2
  have h1 := restricted_card_mul_exp_le n K α
  have h2 := h1.trans (prod_geom_sum_le_exp n K hα)
  have h3 := sum_neg_log_one_sub_exp_le hα K
  have hK_le : (K : ℝ) ≤ sqrt (8 * n) := by
    rw [le_sqrt (by positivity) (by positivity)]
    have hsq : K * K ≤ 8 * n := Nat.sqrt_le (8 * n)
    have hsqR : (K : ℝ) * (K : ℝ) ≤ 8 * (n : ℝ) := mod_cast hsq
    linarith [show (K : ℝ) ^ 2 = (K : ℝ) * (K : ℝ) by ring]
  have hαK : α * K ≤ 2 * Real.pi / sqrt 3 := by
    calc α * K ≤ α * sqrt (8 * n) := mul_le_mul_of_nonneg_left hK_le hα.le
      _ = Real.pi * (sqrt (8 * n) / sqrt (6 * n)) := by dsimp [α]; ring
      _ = Real.pi * (2 / sqrt 3) := by
          congr 1
          rw [← sqrt_div (by positivity)]
          have : (8 * (n : ℝ)) / (6 * n) = 4 / 3 := by field_simp [hn_pos.ne']; ring
          rw [this, sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
      _ = 2 * Real.pi / sqrt 3 := by ring
  have hexp_K : exp (q8r) ≤ exp (-α * K) := by
    apply exp_le_exp.mpr
    rw [show q8r = -(2 * Real.pi / sqrt 3) by unfold q8r; ring]
    linarith
  have h_inv_α : (1 : ℝ) / α = sqrt 6 / Real.pi * sqrt n := by
    dsimp [α]
    rw [one_div_div, sqrt_mul (by norm_num)]
    ring
  have h_tail : q8e6 * sqrt n ≤
      exp (-α * K) / α := by
    calc q8e6 * sqrt n
        = exp (q8r) * (1 / α) := by rw [h_inv_α]; unfold q8e6; ring
      _ ≤ exp (-α * K) * (1 / α) := mul_le_mul_of_nonneg_right hexp_K (by positivity)
      _ = exp (-α * K) / α := by ring
  have h_main : α * n + Real.pi ^ 2 / (6 * α) = Real.pi * sqrt (2 * n / 3) := by
    have hsq6 : sqrt (6 * n) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
    have hsq6_sq : sqrt (6 * n) ^ 2 = 6 * n := sq_sqrt (by positivity)
    have hsq23 : sqrt (6 * n) = 3 * sqrt (2 * n / 3) := by
      rw [show (6 * (n : ℝ)) = 9 * (2 * n / 3) by ring, sqrt_mul (by norm_num),
        show (9 : ℝ) = 3 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    dsimp [α]
    calc Real.pi / sqrt (6 * n) * n + Real.pi ^ 2 / (6 * (Real.pi / sqrt (6 * n)))
        = Real.pi * (6 * n + sqrt (6 * n) ^ 2) / (6 * sqrt (6 * n)) := by
          field_simp [pi_ne_zero, hsq6]
      _ = Real.pi * (12 * n) / (6 * sqrt (6 * n)) := by rw [hsq6_sq]; ring
      _ = Real.pi * (2 * n) / (3 * sqrt (2 * n / 3)) := by rw [hsq23]; ring
      _ = Real.pi * ((2 * n / 3) / sqrt (2 * n / 3)) := by ring
      _ = Real.pi * sqrt (2 * n / 3) := by rw [div_sqrt]
  calc ((q8w n).card : ℝ)
      ≤ ((Finset.univ.filter (fun q : Nat.Partition n => ∀ y ∈ q.parts, y ≤ K)).card : ℝ) := hcardR
    _ = ((Finset.univ.filter (fun q : Nat.Partition n => ∀ y ∈ q.parts, y ≤ K)).card : ℝ) *
          exp (-α * n) * exp (α * n) := by
        rw [mul_assoc, ← exp_add]; simp
    _ ≤ exp (∑ k ∈ Finset.Icc 1 K, (-log (1 - exp (-α * k)))) * exp (α * n) :=
        mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    _ = exp (α * n + ∑ k ∈ Finset.Icc 1 K, (-log (1 - exp (-α * k)))) := by
        rw [← exp_add]; ring_nf
    _ ≤ exp (Real.pi * sqrt (2 * n / 3) -
          q8e6 * sqrt n) := by
        apply exp_le_exp.mpr
        linarith

private lemma sum_P_exp_ge_prod (M : ℕ) (β : ℝ) :
    ∏ k ∈ Finset.Icc 1 M, ∑ j ∈ Finset.range (M + 1), (exp (-β * k)) ^ j ≤
      ∑ m ∈ Finset.range (M ^ 3 + 1), (P m : ℝ) * exp (-β * m) := by
  let weight : ({k // k ∈ Finset.Icc 1 M} → Fin (M + 1)) → ℕ :=
    fun c => ∑ x : {k // k ∈ Finset.Icc 1 M}, x.1 * (c x : ℕ)
  let partOf : (c : {k // k ∈ Finset.Icc 1 M} → Fin (M + 1)) → Nat.Partition (weight c) := fun c =>
    { parts := (Finset.Icc 1 M).attach.val.bind (fun x => Multiset.replicate (c x : ℕ) x.1)
      parts_pos := fun {y} hy => by
        rw [Multiset.mem_bind] at hy
        rcases hy with ⟨x, _, hy⟩
        rw [Multiset.mem_replicate] at hy
        rcases hy with ⟨_, rfl⟩
        exact (Finset.mem_Icc.mp x.2).1
      parts_sum := by
        rw [Multiset.sum_bind]
        change ∑ x : {k // k ∈ Finset.Icc 1 M}, (Multiset.replicate (c x : ℕ) x.1).sum = weight c
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Multiset.sum_replicate, smul_eq_mul, mul_comm] }
  have hweight_le : ∀ c : {k // k ∈ Finset.Icc 1 M} → Fin (M + 1), weight c ≤ M ^ 3 := by
    intro c
    calc weight c = ∑ x : {k // k ∈ Finset.Icc 1 M}, x.1 * (c x : ℕ) := rfl
      _ ≤ ∑ _x : {k // k ∈ Finset.Icc 1 M}, M * M := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hxM : x.1 ≤ M := (Finset.mem_Icc.mp x.2).2
          have hcM : (c x : ℕ) ≤ M := Nat.lt_succ_iff.mp (c x).isLt
          exact Nat.mul_le_mul hxM hcM
      _ = (Finset.Icc 1 M).card * (M * M) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
      _ = M * (M * M) := by simp [Nat.card_Icc]
      _ = M ^ 3 := by ring
  let toPair : ({k // k ∈ Finset.Icc 1 M} → Fin (M + 1)) → Σ m : ℕ, Nat.Partition m :=
    fun c => ⟨weight c, partOf c⟩
  have hcount : ∀ c (x : {k // k ∈ Finset.Icc 1 M}), (partOf c).parts.count x.1 = (c x : ℕ) := by
    intro c x
    dsimp [partOf]
    rw [Multiset.count_bind]
    change ∑ y : {k // k ∈ Finset.Icc 1 M}, (Multiset.replicate (c y : ℕ) y.1).count x.1 = (c x : ℕ)
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx
      have hne : x.1 ≠ y.1 := fun h => hyx (Subtype.ext h.symm)
      rw [Multiset.count_replicate, if_neg hne.symm]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  have hinj : Set.InjOn toPair (Finset.univ : Finset ({k // k ∈ Finset.Icc 1 M} → Fin (M + 1))) := by
    intro c₁ _ c₂ _ h12
    funext x
    apply Fin.ext
    have hc1 := hcount c₁ x
    have hc2 := hcount c₂ x
    have hceq : (partOf c₁).parts.count x.1 = (partOf c₂).parts.count x.1 :=
      congrArg (fun mp : Σ m : ℕ, Nat.Partition m => mp.2.parts.count x.1) h12
    omega
  set Target := (Finset.range (M ^ 3 + 1)).sigma (fun m => (Finset.univ : Finset (Nat.Partition m)))
  have hsub : (Finset.univ : Finset ({k // k ∈ Finset.Icc 1 M} → Fin (M + 1))).image toPair ⊆ Target := by
    intro mp hmp
    rw [Finset.mem_image] at hmp
    rcases hmp with ⟨c, _, rfl⟩
    rw [Finset.mem_sigma]
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hweight_le c)), Finset.mem_univ _⟩
  have hval : ∀ c : {k // k ∈ Finset.Icc 1 M} → Fin (M + 1),
      ∏ x : {k // k ∈ Finset.Icc 1 M}, (exp (-β * x.1)) ^ (c x : ℕ) =
        exp (-β * weight c) := by
    intro c
    simp_rw [← exp_nat_mul]
    rw [← exp_sum]
    congr 1
    have hsum : ∑ x : {k // k ∈ Finset.Icc 1 M}, ((c x : ℕ) : ℝ) * (-β * x.1) =
        -β * ∑ x : {k // k ∈ Finset.Icc 1 M}, (x.1 : ℝ) * ((c x : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsum]
    have hnat : (weight c : ℝ) = ∑ x : {k // k ∈ Finset.Icc 1 M}, (x.1 : ℝ) * ((c x : ℕ) : ℝ) := by
      dsimp [weight]
      push_cast
      rfl
    rw [← hnat]
  have hTarget : ∑ mp ∈ Target, exp (-β * mp.1) =
      ∑ m ∈ Finset.range (M ^ 3 + 1), (P m : ℝ) * exp (-β * m) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [P, nsmul_eq_mul]
  rw [← Finset.prod_coe_sort (Finset.Icc 1 M) (fun k => ∑ j ∈ Finset.range (M + 1), (exp (-β * k)) ^ j)]
  have hfin : ∀ x : {k // k ∈ Finset.Icc 1 M},
      ∑ j ∈ Finset.range (M + 1), (exp (-β * x.1)) ^ j =
        ∑ j : Fin (M + 1), (exp (-β * x.1)) ^ (j : ℕ) :=
    fun x => (Fin.sum_univ_eq_sum_range (fun j => (exp (-β * x.1)) ^ j) (M + 1)).symm
  simp_rw [hfin]
  rw [Fintype.prod_sum, ← hTarget]
  calc ∑ c : {k // k ∈ Finset.Icc 1 M} → Fin (M + 1),
          ∏ x : {k // k ∈ Finset.Icc 1 M}, (exp (-β * x.1)) ^ (c x : ℕ)
      = ∑ c : {k // k ∈ Finset.Icc 1 M} → Fin (M + 1), exp (-β * (toPair c).1) :=
        Finset.sum_congr rfl fun c _ => hval c
    _ = ∑ mp ∈ Finset.univ.image toPair, exp (-β * mp.1) :=
        (Finset.sum_image (f := fun mp : Σ m : ℕ, Nat.Partition m => exp (-β * mp.1)) hinj).symm
    _ ≤ ∑ mp ∈ Target, exp (-β * mp.1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (exp_pos _).le

private lemma one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have hai0 : 0 ≤ a i := ha0 i (Finset.mem_insert_self _ _)
    have hai1 : a i ≤ 1 := ha1 i (Finset.mem_insert_self _ _)
    have hs0 : ∀ j ∈ s, 0 ≤ a j := fun j hj => ha0 j (Finset.mem_insert_of_mem hj)
    have hs1 : ∀ j ∈ s, a j ≤ 1 := fun j hj => ha1 j (Finset.mem_insert_of_mem hj)
    have ihs := ih hs0 hs1
    have hsum_nn : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg hs0
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    calc 1 - (a i + ∑ j ∈ s, a j)
        ≤ (1 - a i) * (1 - ∑ j ∈ s, a j) := by nlinarith
      _ ≤ (1 - a i) * ∏ j ∈ s, (1 - a j) :=
          mul_le_mul_of_nonneg_left ihs (sub_nonneg.mpr hai1)

private lemma inv_exp_sub_one_ge {t : ℝ} (ht : 0 < t) :
    1 / t - 1 ≤ 1 / (exp t - 1) := by
  have h1 : 1 - t ≤ exp (-t) := by linarith [add_one_le_exp (-t)]
  have h2 : (1 - t) * exp t ≤ 1 := by
    calc (1 - t) * exp t ≤ exp (-t) * exp t :=
          mul_le_mul_of_nonneg_right h1 (exp_pos t).le
      _ = 1 := by rw [← exp_add]; simp
  have hexp_pos : 0 < exp t - 1 := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  rw [div_sub_one ht.ne', div_le_div_iff₀ ht hexp_pos]
  nlinarith

private lemma tsum_zeta_tail_le (R : ℕ) (hR : 1 ≤ R) :
    ∑' r : ℕ, (1 : ℝ) / ((r + R : ℝ) + 1) ^ 2 ≤ 1 / (R : ℝ) := by
  have hsumm : Summable (fun r : ℕ => (1 : ℝ) / ((r + R : ℝ) + 1) ^ 2) := by
    have hz := hasSum_zeta_shifted.summable
    have h := (summable_nat_add_iff R).mpr hz
    refine h.congr fun r => ?_
    push_cast
    ring_nf
  refine hsumm.tsum_le_of_sum_range_le fun N => ?_
  calc ∑ r ∈ Finset.range N, (1 : ℝ) / ((r + R : ℝ) + 1) ^ 2
      ≤ ∑ r ∈ Finset.range N, (1 / ((r : ℝ) + R) - 1 / ((r : ℝ) + R + 1)) := by
        refine Finset.sum_le_sum fun r _ => ?_
        have hr1 : (0 : ℝ) < (r : ℝ) + R := by positivity
        have hr2 : (0 : ℝ) < (r : ℝ) + R + 1 := by positivity
        rw [div_sub_div _ _ hr1.ne' hr2.ne', div_le_div_iff₀ (by positivity) (mul_pos hr1 hr2)]
        nlinarith
    _ = 1 / (R : ℝ) - 1 / ((N : ℝ) + R) := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast; ring
    _ ≤ 1 / (R : ℝ) := sub_le_self _ (by positivity)

private lemma sum_inv_succ_le_two_sqrt (R : ℕ) :
    ∑ r ∈ Finset.range R, (1 : ℝ) / ((r : ℝ) + 1) ≤ 2 * sqrt R := by
  calc ∑ r ∈ Finset.range R, (1 : ℝ) / ((r : ℝ) + 1)
      ≤ ∑ r ∈ Finset.range R, 2 * (sqrt ((r : ℝ) + 1) - sqrt r) := by
        refine Finset.sum_le_sum fun r _ => ?_
        have hpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
        have hsq : (sqrt ((r : ℝ) + 1) - sqrt r) *
            (sqrt ((r : ℝ) + 1) + sqrt r) = 1 := by
          have := mul_self_sqrt hpos.le
          have := mul_self_sqrt (Nat.cast_nonneg r)
          nlinarith
        have hsum_le : sqrt ((r : ℝ) + 1) + sqrt r ≤ 2 * ((r : ℝ) + 1) := by
          have h1 : sqrt r ≤ sqrt ((r : ℝ) + 1) := sqrt_le_sqrt (by linarith)
          have h2 : sqrt ((r : ℝ) + 1) ≤ (r : ℝ) + 1 := by
            rw [sqrt_le_left (by positivity)]
            nlinarith
          linarith
        have hsum_pos : 0 < sqrt ((r : ℝ) + 1) + sqrt r := by
          have := sqrt_pos.mpr hpos
          have := sqrt_nonneg r
          linarith
        rw [div_le_iff₀ hpos]
        nlinarith
    _ = 2 * sqrt R := by
        rw [← Finset.mul_sum]
        congr 1
        induction R with
        | zero => simp
        | succ R ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast; ring

private lemma sum_neg_log_one_sub_exp_ge {β : ℝ} (hβ : 0 < β) (M R : ℕ) (hR1 : 1 ≤ R)
    (hR : (R : ℝ) ≤ 1 / β) :
    (1 - exp (-β * M)) * (q8z β R) ≤
      ∑ k ∈ Finset.Icc 1 M, (-log (1 - exp (-β * k))) := by
  have h1 : ∀ k ∈ Finset.Icc 1 M,
      ∑ r ∈ Finset.range R, (exp (-β * k)) ^ (r + 1) / ((r : ℝ) + 1) ≤
        -log (1 - exp (-β * k)) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hlog := hasSum_pow_div_log_of_abs_lt_one (x := exp (-β * k)) (by
      rw [abs_of_pos (exp_pos _), exp_lt_one_iff]
      nlinarith)
    calc ∑ r ∈ Finset.range R, (exp (-β * k)) ^ (r + 1) / ((r : ℝ) + 1)
        ≤ ∑' r : ℕ, (exp (-β * k)) ^ (r + 1) / ((r : ℝ) + 1) :=
          hlog.summable.sum_le_tsum (Finset.range R) (fun _ _ => by positivity)
      _ = -log (1 - exp (-β * k)) := hlog.tsum_eq
  have h2 : ∑ r ∈ Finset.range R,
      (∑ k ∈ Finset.Icc 1 M, exp (-(β * ((r : ℝ) + 1)) * k)) / ((r : ℝ) + 1) ≤
      ∑ k ∈ Finset.Icc 1 M, (-log (1 - exp (-β * k))) := by
    have hswap : ∑ r ∈ Finset.range R,
          (∑ k ∈ Finset.Icc 1 M, exp (-(β * ((r : ℝ) + 1)) * k)) / ((r : ℝ) + 1) =
        ∑ k ∈ Finset.Icc 1 M, ∑ r ∈ Finset.range R,
          (exp (-β * k)) ^ (r + 1) / ((r : ℝ) + 1) := by
      simp_rw [Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => ?_
      congr 1
      rw [← exp_nat_mul]
      congr 1
      push_cast; ring
    rw [hswap]
    exact Finset.sum_le_sum h1
  have h3 : ∀ r ∈ Finset.range R,
      (1 - exp (-β * M)) * (1 / (β * ((r : ℝ) + 1) ^ 2) - 1 / ((r : ℝ) + 1)) ≤
        (∑ k ∈ Finset.Icc 1 M, exp (-(β * ((r : ℝ) + 1)) * k)) / ((r : ℝ) + 1) := by
    intro r hr
    have hr_lt : r < R := Finset.mem_range.mp hr
    have hr1_le : (r : ℝ) + 1 ≤ (R : ℝ) := mod_cast hr_lt
    set t := β * ((r : ℝ) + 1)
    have ht_pos : 0 < t := by positivity
    have ht_le1 : t ≤ 1 := by
      calc t = β * ((r : ℝ) + 1) := rfl
        _ ≤ β * (R : ℝ) := mul_le_mul_of_nonneg_left hr1_le hβ.le
        _ ≤ β * (1 / β) := mul_le_mul_of_nonneg_left hR hβ.le
        _ = 1 := mul_one_div_cancel hβ.ne'
    have hnum : 1 - exp (-β * M) ≤ 1 - exp (-t * M) := by
      gcongr
      dsimp [t]
      exact le_mul_of_one_le_right hβ.le (by exact_mod_cast Nat.succ_pos r)
    have hnum_nn : 0 ≤ 1 - exp (-β * M) := sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))
    have hexp_pos : 0 < exp t - 1 := sub_pos.mpr (one_lt_exp_iff.mpr ht_pos)
    have hsum_eq : ∑ k ∈ Finset.Icc 1 M, exp (-t * k) = (1 - exp (-t * M)) / (exp t - 1) :=
      eq_div_of_mul_eq hexp_pos.ne' (by rw [mul_comm]; exact mul_sum_exp_neg_eq t M)
    have hinv := inv_exp_sub_one_ge ht_pos
    have hinv_nn : 0 ≤ 1 / t - 1 := sub_nonneg.mpr ((one_le_div ht_pos).mpr ht_le1)
    have hterm : (1 - exp (-β * M)) * (1 / t - 1) ≤ ∑ k ∈ Finset.Icc 1 M, exp (-t * k) := by
      rw [hsum_eq, div_eq_mul_one_div (1 - exp (-t * M))]
      exact mul_le_mul hnum hinv hinv_nn (hnum_nn.trans hnum)
    have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    calc (1 - exp (-β * M)) * (1 / (β * ((r : ℝ) + 1) ^ 2) - 1 / ((r : ℝ) + 1))
        = (1 - exp (-β * M)) * (1 / t - 1) / ((r : ℝ) + 1) := by
          dsimp [t]; field_simp [hβ.ne', hr1_pos.ne']
      _ ≤ (∑ k ∈ Finset.Icc 1 M, exp (-t * k)) / ((r : ℝ) + 1) :=
          div_le_div_of_nonneg_right hterm hr1_pos.le
  have hzeta_split : Real.pi ^ 2 / 6 - 1 / (R : ℝ) ≤ ∑ r ∈ Finset.range R, (1 : ℝ) / ((r : ℝ) + 1) ^ 2 := by
    have hs := hasSum_zeta_shifted.summable
    have hsplit := hs.sum_add_tsum_nat_add R
    rw [hasSum_zeta_shifted.tsum_eq] at hsplit
    have htail := tsum_zeta_tail_le R hR1
    have htail_eq : ∑' r : ℕ, (1 : ℝ) / (((r + R : ℕ) : ℝ) + 1) ^ 2 =
        ∑' r : ℕ, (1 : ℝ) / ((r + R : ℝ) + 1) ^ 2 := by
      congr 1; ext r; push_cast; ring_nf
    linarith
  have hsum_bound : q8z β R ≤
      ∑ r ∈ Finset.range R, (1 / (β * ((r : ℝ) + 1) ^ 2) - 1 / ((r : ℝ) + 1)) := by
    rw [Finset.sum_sub_distrib]
    have hA : ∑ r ∈ Finset.range R, 1 / (β * ((r : ℝ) + 1) ^ 2) =
        (∑ r ∈ Finset.range R, (1 : ℝ) / ((r : ℝ) + 1) ^ 2) / β := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => by field_simp
    have hA_ge : Real.pi ^ 2 / (6 * β) - 1 / (β * R) ≤
        ∑ r ∈ Finset.range R, 1 / (β * ((r : ℝ) + 1) ^ 2) := by
      rw [hA]
      calc Real.pi ^ 2 / (6 * β) - 1 / (β * R)
          = (Real.pi ^ 2 / 6 - 1 / (R : ℝ)) / β := by field_simp [hβ.ne']
        _ ≤ (∑ r ∈ Finset.range R, (1 : ℝ) / ((r : ℝ) + 1) ^ 2) / β :=
            div_le_div_of_nonneg_right hzeta_split hβ.le
    have hB_le := sum_inv_succ_le_two_sqrt R
    unfold q8z
    linarith
  have hnum_nn : 0 ≤ 1 - exp (-β * M) := sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))
  calc (1 - exp (-β * M)) * (q8z β R)
      ≤ (1 - exp (-β * M)) *
          ∑ r ∈ Finset.range R, (1 / (β * ((r : ℝ) + 1) ^ 2) - 1 / ((r : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hsum_bound hnum_nn
    _ = ∑ r ∈ Finset.range R,
          (1 - exp (-β * M)) * (1 / (β * ((r : ℝ) + 1) ^ 2) - 1 / ((r : ℝ) + 1)) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ r ∈ Finset.range R,
          (∑ k ∈ Finset.Icc 1 M, exp (-(β * ((r : ℝ) + 1)) * k)) / ((r : ℝ) + 1) :=
        Finset.sum_le_sum h3
    _ ≤ ∑ k ∈ Finset.Icc 1 M, (-log (1 - exp (-β * k))) := h2

private lemma prod_geom_sum_ge_exp {β : ℝ} (hβ : 0 < β) (M R : ℕ) (hR1 : 1 ≤ R)
    (hR : (R : ℝ) ≤ 1 / β) (hM : (M : ℝ) * exp (-β * (M + 1)) ≤ 1 / 2) :
    (1 / 2 : ℝ) * exp ((1 - exp (-β * M)) *
        (q8z β R)) ≤
      ∏ k ∈ Finset.Icc 1 M, ∑ j ∈ Finset.range (M + 1), (exp (-β * k)) ^ j := by
  have hprod_eq : ∏ k ∈ Finset.Icc 1 M, ∑ j ∈ Finset.range (M + 1), (exp (-β * k)) ^ j =
      (∏ k ∈ Finset.Icc 1 M, (1 - (exp (-β * k)) ^ (M + 1))) *
        exp (∑ k ∈ Finset.Icc 1 M, (-log (1 - exp (-β * k)))) := by
    rw [exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hr_lt : exp (-β * k) < 1 := exp_lt_one_iff.mpr (by nlinarith)
    have h1r : 0 < 1 - exp (-β * k) := sub_pos.mpr hr_lt
    rw [geom_sum_eq hr_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub, exp_neg, exp_log h1r,
      div_eq_mul_inv]
  have hnum_ge : (1 / 2 : ℝ) ≤ ∏ k ∈ Finset.Icc 1 M, (1 - (exp (-β * k)) ^ (M + 1)) := by
    have h1 : 1 - ∑ k ∈ Finset.Icc 1 M, (exp (-β * k)) ^ (M + 1) ≤
        ∏ k ∈ Finset.Icc 1 M, (1 - (exp (-β * k)) ^ (M + 1)) := by
      refine one_sub_sum_le_prod _ _ (fun _ _ => by positivity) fun k hk => ?_
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      exact pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (by nlinarith))
    have h2 : ∑ k ∈ Finset.Icc 1 M, (exp (-β * k)) ^ (M + 1) ≤ (M : ℝ) * exp (-β * (M + 1)) := by
      calc ∑ k ∈ Finset.Icc 1 M, (exp (-β * k)) ^ (M + 1)
          ≤ ∑ _k ∈ Finset.Icc 1 M, exp (-β * (M + 1)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
            rw [← exp_nat_mul]
            apply exp_le_exp.mpr
            have hM1 : (0 : ℝ) ≤ (M + 1 : ℕ) := by positivity
            have hle : β * 1 ≤ β * k := mul_le_mul_of_nonneg_left hk1 hβ.le
            have hle2 : ((M + 1 : ℕ) : ℝ) * (β * 1) ≤ ((M + 1 : ℕ) : ℝ) * (β * k) :=
              mul_le_mul_of_nonneg_left hle hM1
            push_cast at hle2 ⊢
            linarith
        _ = (M : ℝ) * exp (-β * (M + 1)) := by simp [Nat.card_Icc]
    linarith
  have hnum_nn : 0 ≤ ∏ k ∈ Finset.Icc 1 M, (1 - (exp (-β * k)) ^ (M + 1)) := by
    refine Finset.prod_nonneg fun k hk => sub_nonneg.mpr ?_
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    exact pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (by nlinarith))
  have hden_ge := exp_le_exp.mpr (sum_neg_log_one_sub_exp_ge hβ M R hR1 hR)
  rw [hprod_eq]
  exact mul_le_mul hnum_ge hden_ge (exp_pos _).le hnum_nn

private lemma P_sqrt_window_bound {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    (P m : ℝ) * exp (-β * m) ≤
      exp (Real.pi ^ 2 / (6 * β) - β * (sqrt m - Real.pi / (β * sqrt 6)) ^ 2) := by
  calc (P m : ℝ) * exp (-β * m)
      ≤ exp (Real.pi * sqrt (2 * m / 3)) * exp (-β * m) :=
        mul_le_mul_of_nonneg_right (P_le_exp m) (exp_pos _).le
    _ = exp (Real.pi * sqrt (2 * m / 3) - β * m) := by
        rw [← exp_add]; ring_nf
    _ = exp (Real.pi ^ 2 / (6 * β) - β * (sqrt m - Real.pi / (β * sqrt 6)) ^ 2) := by
        congr 1
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hsq_m : sqrt m ^ 2 = m := sq_sqrt hm
        have hsq_6 : sqrt 6 ^ 2 = 6 := sq_sqrt (by norm_num)
        have hsq23 : sqrt (2 * m / 3) = sqrt 6 * sqrt m / 3 := by
          rw [show (2 * (m : ℝ) / 3) = (6 * m) / 9 by ring, sqrt_div (by positivity),
            sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, sqrt_sq (by norm_num)]
        rw [hsq23, sub_sq, div_pow, mul_pow, hsq_m, hsq_6]
        have hsq6_ne : sqrt 6 ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hβ.ne', hsq6_ne]
        calc sqrt 6 * β * (Real.pi * sqrt 6 * sqrt m - 3 * β * m) * 6
            = 6 * β * Real.pi * sqrt m * (sqrt 6 ^ 2) - 18 * sqrt 6 * β ^ 2 * m := by ring
          _ = 36 * β * Real.pi * sqrt m - 18 * sqrt 6 * β ^ 2 * m := by rw [hsq_6]; ring
          _ = 3 * (Real.pi ^ 2 * sqrt 6 -
                (β * 6 * (sqrt 6 * β * m - Real.pi * sqrt m * 2) +
                  Real.pi ^ 2 * sqrt 6)) := by ring

private lemma exp_neg_le_div_pow (k : ℕ) {x : ℝ} (hx : 0 < x) :
    exp (-x) ≤ (Nat.factorial k : ℝ) / x ^ k := by
  have h := pow_div_factorial_le_exp x hx.le k
  rw [exp_neg, le_div_iff₀ (pow_pos hx k), inv_mul_eq_div, div_le_iff₀ (exp_pos x)]
  have hfact : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [div_le_iff₀ hfact] at h
  linarith

private lemma two_sqrt_sqrt_le_mul_add {c : ℝ} (hc : 0 < c) {n : ℕ} (_hn : 1 ≤ n) :
    2 * q8s n ≤ (c / 2) * sqrt n + 2 / c := by
  have h1 : 0 ≤ (c * q8s n - 2) ^ 2 := sq_nonneg _
  have h2 : q8s n ^ 2 = sqrt n := sq_sqrt (sqrt_nonneg n)
  have h3 : 4 * c * q8s n ≤ c ^ 2 * sqrt n + 4 := by
    nlinarith [h1, h2]
  have h4 : (2 * q8s n) * (2 * c) ≤ ((c / 2) * sqrt n + 2 / c) * (2 * c) := by
    calc (2 * q8s n) * (2 * c) = 4 * c * q8s n := by ring
      _ ≤ c ^ 2 * sqrt n + 4 := h3
      _ = ((c / 2) * sqrt n + 2 / c) * (2 * c) := by field_simp [hc.ne']; ring
  exact le_of_mul_le_mul_right h4 (by positivity)

private lemma P_lower_bound_aux_tendsto (δ : ℝ) (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 1000) :
    ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n →
      100 ≤ n ∧
      (1 : ℝ) ≤ sqrt (6 * n) / (Real.pi * (1 + δ)) ∧
      (n : ℝ) * exp (-(Real.pi * (1 + δ) / sqrt 6) * sqrt n) ≤ 1 / 2 ∧
      exp (-(Real.pi * (1 + δ) / sqrt 6) * sqrt n) *
          (q8h δ * sqrt n) ≤ 1 ∧
      ((n : ℝ) ^ 3 + 1) * exp (-(q8c δ) * sqrt n) ≤
        (1 / 4 : ℝ) * exp (-3 - 2 * q8s n) := by
  set c_win : ℝ := q8c δ
  have hc_win : 0 < c_win := by rw [show c_win = q8c δ from rfl]; unfold q8c q8g; positivity
  set c_beta : ℝ := Real.pi * (1 + δ) / sqrt 6
  have hc_beta : 0 < c_beta := by positivity
  have ht1 : Tendsto (fun n : ℕ => (n : ℝ) * exp (-c_beta * sqrt n)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity)
      (g := fun n : ℕ => 24 / (c_beta ^ 4 * (n : ℝ))) ?_ ?_
    · refine (eventually_ge_atTop 1).mono fun n hn => ?_
      have hn_pos : (0 : ℝ) < n := mod_cast hn
      have h := exp_neg_le_div_pow 4 (mul_pos hc_beta (sqrt_pos.mpr hn_pos))
      have hsq4 : sqrt n ^ 4 = (n : ℝ) ^ 2 := by
        calc sqrt n ^ 4 = (sqrt n ^ 2) ^ 2 := by ring
          _ = (n : ℝ) ^ 2 := by rw [sq_sqrt hn_pos.le]
      rw [neg_mul]
      calc (n : ℝ) * exp (-(c_beta * sqrt n))
          ≤ (n : ℝ) * ((Nat.factorial 4 : ℝ) / (c_beta * sqrt n) ^ 4) :=
            mul_le_mul_of_nonneg_left h hn_pos.le
        _ = 24 / (c_beta ^ 4 * (n : ℝ)) := by
            rw [mul_pow, hsq4]
            norm_num [Nat.factorial]
            field_simp [hn_pos.ne', hc_beta.ne']
    · simpa using (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop (pow_pos hc_beta 4)))
  have ht2 : Tendsto (fun n : ℕ =>
      exp (-c_beta * sqrt n) * (q8h δ * sqrt n))
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => by unfold q8h q8g; positivity)
      (g := fun n : ℕ => (2 * Real.pi / (c_beta ^ 2 * q8g δ)) / sqrt n)
      ?_ ?_
    · refine (eventually_ge_atTop 1).mono fun n hn => ?_
      have hn_pos : (0 : ℝ) < n := mod_cast hn
      have h := exp_neg_le_div_pow 2 (mul_pos hc_beta (sqrt_pos.mpr hn_pos))
      have hsq_n : sqrt n ^ 2 = n := sq_sqrt hn_pos.le
      rw [neg_mul]
      calc exp (-(c_beta * sqrt n)) * (q8h δ * sqrt n)
          ≤ ((Nat.factorial 2 : ℝ) / (c_beta * sqrt n) ^ 2) *
              (q8h δ * sqrt n) :=
            mul_le_mul_of_nonneg_right h (by unfold q8h q8g; positivity)
        _ = (2 * Real.pi / (c_beta ^ 2 * q8g δ)) / sqrt n := by
            unfold q8h q8g
            rw [mul_pow, hsq_n]
            norm_num [Nat.factorial]
            field_simp [hn_pos.ne', (sqrt_pos.mpr hn_pos).ne', hsq_n]
            rw [hsq_n]
    · refine tendsto_const_nhds.div_atTop ?_
      exact tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have ht3 : Tendsto (fun n : ℕ =>
      ((n : ℝ) ^ 3 + 1) * exp (3 + 2 * q8s n - c_win * sqrt n))
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity)
      (g := fun n : ℕ =>
        (2 * exp (3 + 2 / c_win) * (Nat.factorial 8 : ℝ) / (c_win / 2) ^ 8) / (n : ℝ))
      ?_ ?_
    · refine (eventually_ge_atTop 1).mono fun n hn => ?_
      have hn_pos : (0 : ℝ) < n := mod_cast hn
      have h_ev := two_sqrt_sqrt_le_mul_add hc_win hn
      have hexp_le : exp (3 + 2 * q8s n - c_win * sqrt n) ≤
          exp (3 + 2 / c_win) * exp (-(c_win / 2 * sqrt n)) := by
        rw [← exp_add]
        apply exp_le_exp.mpr
        linarith
      have hpow := exp_neg_le_div_pow 8 (mul_pos (half_pos hc_win) (sqrt_pos.mpr hn_pos))
      have hsq8 : sqrt n ^ 8 = (n : ℝ) ^ 4 := by
        calc sqrt n ^ 8 = (sqrt n ^ 2) ^ 4 := by ring
          _ = (n : ℝ) ^ 4 := by rw [sq_sqrt hn_pos.le]
      have hn1 : ((n : ℝ) ^ 3 + 1) ≤ 2 * (n : ℝ) ^ 3 := by
        have : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hn)
        linarith
      calc ((n : ℝ) ^ 3 + 1) * exp (3 + 2 * q8s n - c_win * sqrt n)
          ≤ (2 * (n : ℝ) ^ 3) * (exp (3 + 2 / c_win) * exp (-(c_win / 2 * sqrt n))) :=
            mul_le_mul hn1 hexp_le (exp_pos _).le (by positivity)
        _ ≤ (2 * (n : ℝ) ^ 3) * (exp (3 + 2 / c_win) *
              ((Nat.factorial 8 : ℝ) / ((c_win / 2) * sqrt n) ^ 8)) := by
            gcongr
        _ = (2 * exp (3 + 2 / c_win) * (Nat.factorial 8 : ℝ) / (c_win / 2) ^ 8) / (n : ℝ) := by
            rw [mul_pow, hsq8]
            field_simp [hn_pos.ne']
    · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h1 := (eventually_ge_atTop 100)
  have h2 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ sqrt (6 * n) / (Real.pi * (1 + δ)) := by
    refine (eventually_ge_atTop 100).mono fun n hn => ?_
    rw [le_div_iff₀ (by positivity), one_mul]
    have hsq : Real.pi * (1 + δ) ≤ sqrt (6 * 100) := by
      have hpi_le : Real.pi < 3.15 := pi_lt_d2
      have h4 : (4 : ℝ) ≤ sqrt (6 * 100) := by
        rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
      nlinarith [hδ_le, hpi_le]
    exact hsq.trans (sqrt_le_sqrt (by linarith [show (100 : ℝ) ≤ n by exact_mod_cast hn]))
  have h3 := (ht1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))
  have h4 := (ht2.eventually_le_const (by norm_num : (0 : ℝ) < 1))
  have h5 := (ht3.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨N₁, hN₁⟩ := (h1.and (h2.and (h3.and (h4.and h5)))).exists_forall_of_atTop
  refine ⟨N₁, fun n hn => ?_⟩
  obtain ⟨a, b, c, d, e⟩ := hN₁ n hn
  refine ⟨a, b, c, d, ?_⟩
  calc ((n : ℝ) ^ 3 + 1) * exp (-c_win * sqrt n)
      = ((n : ℝ) ^ 3 + 1) * exp (3 + 2 * q8s n - c_win * sqrt n) *
          exp (-3 - 2 * q8s n) := by
        rw [mul_assoc, ← exp_add]; congr 2; ring
    _ ≤ (1 / 4 : ℝ) * exp (-3 - 2 * q8s n) :=
        mul_le_mul_of_nonneg_right e (exp_pos _).le

private lemma P_lower_bound_out_term {δ β : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hβ : 0 < β)
    {n m : ℕ} (hn_pos : (0 : ℝ) < n)
    (hβ_def : β = Real.pi * (1 + δ) / sqrt (6 * n))
    (hm_out : ¬ (((1 - δ) / (1 + δ)) ^ 2 * n ≤ (m : ℝ) ∧ m ≤ n)) :
    (P m : ℝ) * exp (-β * m) ≤
      exp ((q8h δ -
        q8c δ) * sqrt n) := by
  have hpi2_eq : Real.pi ^ 2 / (6 * β) = q8h δ * sqrt n := by
    unfold q8h q8g
    rw [hβ_def, sqrt_mul (by norm_num)]
    have hsq6 : sqrt 6 ^ 2 = 6 := sq_sqrt (by norm_num)
    field_simp [pi_ne_zero, sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 6)]
    rw [hsq6]
  have hcenter : Real.pi / (β * sqrt 6) = sqrt n / (1 + δ) := by
    rw [hβ_def, sqrt_mul (by norm_num)]
    field_simp [pi_ne_zero, sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 6)]
  have hgap : (δ / (1 + δ)) * sqrt n ≤ |sqrt m - sqrt n / (1 + δ)| := by
    by_cases hmn : m ≤ n
    · have hmlt : (m : ℝ) < ((1 - δ) / (1 + δ)) ^ 2 * n := by
        by_contra hge
        push Not at hge
        exact hm_out ⟨hge, hmn⟩
      have hsq_m : sqrt m < ((1 - δ) / (1 + δ)) * sqrt n := by
        rw [sqrt_lt' (by positivity)]
        calc (m : ℝ) < ((1 - δ) / (1 + δ)) ^ 2 * n := hmlt
          _ = (((1 - δ) / (1 + δ)) * sqrt n) ^ 2 := by
              rw [mul_pow, sq_sqrt hn_pos.le]
      have hneg : sqrt m - sqrt n / (1 + δ) < 0 := by
        have h1 : ((1 - δ) / (1 + δ)) * sqrt n ≤ (1 / (1 + δ)) * sqrt n := by
          gcongr; linarith
        have h2 : (1 / (1 + δ)) * sqrt n = sqrt n / (1 + δ) := by ring
        linarith
      rw [abs_of_neg hneg]
      linarith [show sqrt n / (1 + δ) - (1 - δ) / (1 + δ) * sqrt n =
        (δ / (1 + δ)) * sqrt n by ring]
    · have hmn' : (n : ℝ) < m := by exact_mod_cast (by omega : n < m)
      have hsq_m : sqrt n < sqrt m := sqrt_lt_sqrt hn_pos.le hmn'
      rw [abs_of_nonneg (by
        have : sqrt n / (1 + δ) ≤ sqrt n := div_le_self (sqrt_nonneg n) (by linarith)
        linarith)]
      linarith [show sqrt n - sqrt n / (1 + δ) = (δ / (1 + δ)) * sqrt n by
        field_simp; ring]
  have hsq_gap : β * (δ / (1 + δ) * sqrt n) ^ 2 ≤
      β * (sqrt m - Real.pi / (β * sqrt 6)) ^ 2 := by
    rw [hcenter]
    refine mul_le_mul_of_nonneg_left ?_ hβ.le
    rw [← sq_abs (sqrt m - sqrt n / (1 + δ))]
    exact sq_le_sq' (by linarith [abs_nonneg (sqrt m - sqrt n / (1 + δ)),
      show 0 ≤ δ / (1 + δ) * sqrt n by positivity]) hgap
  have h_win_eq : β * (δ / (1 + δ) * sqrt n) ^ 2 =
      (q8c δ) * sqrt n := by
    unfold q8c q8g
    rw [hβ_def, sqrt_mul (by norm_num)]
    have hsq6 : sqrt 6 ^ 2 = 6 := sq_sqrt (by norm_num)
    have hsqn : sqrt n ^ 2 = n := sq_sqrt hn_pos.le
    field_simp [(sqrt_pos.mpr hn_pos).ne', sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 6)]
  calc (P m : ℝ) * exp (-β * m)
      ≤ exp (Real.pi ^ 2 / (6 * β) - β * (sqrt m - Real.pi / (β * sqrt 6)) ^ 2) :=
        P_sqrt_window_bound hβ m
    _ ≤ exp (Real.pi ^ 2 / (6 * β) - β * (δ / (1 + δ) * sqrt n) ^ 2) := by
        apply exp_le_exp.mpr; linarith
    _ = exp ((q8h δ -
          q8c δ) * sqrt n) := by
        rw [hpi2_eq, h_win_eq]; congr 1; ring

private lemma P_lower_bound :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (1 / (4 * ((n : ℝ) + 1))) *
        exp (Real.pi / sqrt 6 * ((1 + (1 - (1 / 1000 : ℝ)) ^ 2) / (1 + 1 / 1000)) *
          sqrt n - 3 - 2 * q8s n) ≤ (P n : ℝ) := by
  set δ : ℝ := 1 / 1000
  have hδ : 0 < δ := by norm_num
  have hδ1 : δ < 1 := by norm_num
  have hδ_le : δ ≤ 1 / 1000 := le_rfl
  have hpi3 : (3 : ℝ) < Real.pi := pi_gt_three
  have hsq6_lt : sqrt 6 < 3 := by rw [sqrt_lt' (by norm_num)]; norm_num
  set c_win : ℝ := q8c δ
  set c_beta : ℝ := Real.pi * (1 + δ) / sqrt 6
  obtain ⟨N₁, hN₁⟩ := P_lower_bound_aux_tendsto δ hδ hδ_le
  refine ⟨N₁, fun n hn => ?_⟩
  obtain ⟨hn100, h_invβ_ge1, h_Mexp, h_tail1, h_out⟩ := hN₁ n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set β := Real.pi * (1 + δ) / sqrt (6 * n)
  have hβ : 0 < β := by positivity
  set R := Nat.floor (1 / β)
  have h_invβ_eq : 1 / β = sqrt (6 * n) / (Real.pi * (1 + δ)) := by
    dsimp [β]; rw [one_div_div]
  have hR_ge1 : 1 ≤ R := Nat.floor_pos.mpr (by rw [h_invβ_eq]; exact h_invβ_ge1)
  have hR_le : (R : ℝ) ≤ 1 / β := Nat.floor_le (by positivity)
  have hR_le_sqrt : (R : ℝ) ≤ sqrt n := by
    calc (R : ℝ) ≤ 1 / β := hR_le
      _ = (sqrt 6 / (Real.pi * (1 + δ))) * sqrt n := by
          rw [h_invβ_eq, sqrt_mul (by norm_num)]; ring
      _ ≤ 1 * sqrt n := by
          gcongr
          rw [div_le_one (by positivity)]
          nlinarith
      _ = sqrt n := one_mul _
  have hβR_ge : 1 / 2 ≤ β * R := by
    have hlt : 1 / β - 1 < R := Nat.sub_one_lt_floor (1 / β)
    have h_invβ_ge2 : 2 ≤ 1 / β := by
      rw [h_invβ_eq]
      have hsq : 2 * (Real.pi * (1 + δ)) ≤ sqrt (6 * 100) := by
        have hpi_le : Real.pi < 3.15 := pi_lt_d2
        have hlt7 : 2 * (Real.pi * (1 + δ)) < 7 := by
          calc 2 * (Real.pi * (1 + δ)) ≤ 2 * (3.15 * (1 + 1 / 1000)) := by
                gcongr
            _ < 7 := by norm_num
        have h7 : (7 : ℝ) ≤ sqrt (6 * 100) := by
          rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
        linarith
      rw [le_div_iff₀ (by positivity)]
      have hn100R : (100 : ℝ) ≤ (n : ℝ) := mod_cast hn100
      have h_arg : (6 : ℝ) * 100 ≤ 6 * (n : ℝ) := by linarith
      exact hsq.trans (sqrt_le_sqrt h_arg)
    have h_half : 1 / (2 * β) ≤ R := by
      rw [show (1 : ℝ) / (2 * β) = (1 / β) / 2 by ring]
      linarith
    calc (1 / 2 : ℝ) = β * (1 / (2 * β)) := by field_simp [hβ.ne']
      _ ≤ β * R := mul_le_mul_of_nonneg_left h_half hβ.le
  have h_inv_βR : 1 / (β * R) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h_sqrtR : sqrt R ≤ q8s n := sqrt_le_sqrt hR_le_sqrt
  have hβn_eq : β * n = c_beta * sqrt n := by
    dsimp [β, c_beta]
    rw [sqrt_mul (by norm_num)]
    have hsq : sqrt n ≠ 0 := (sqrt_pos.mpr hn_pos).ne'
    have hsqn : sqrt n ^ 2 = n := sq_sqrt hn_pos.le
    field_simp [hsq]
    rw [hsqn]
  have hM_cond : (n : ℝ) * exp (-β * (n + 1)) ≤ 1 / 2 := by
    calc (n : ℝ) * exp (-β * (n + 1))
        ≤ (n : ℝ) * exp (-β * n) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [hβ.le])) hn_pos.le
      _ = (n : ℝ) * exp (-c_beta * sqrt n) := by rw [neg_mul, hβn_eq, ← neg_mul]
      _ ≤ 1 / 2 := h_Mexp
  have hS_ge := prod_geom_sum_ge_exp hβ n R hR_ge1 hR_le hM_cond
  have hpi2_eq : Real.pi ^ 2 / (6 * β) = q8h δ * sqrt n := by
    unfold q8h q8g
    dsimp [β]
    rw [sqrt_mul (by norm_num)]
    have hsq6 : sqrt 6 ^ 2 = 6 := sq_sqrt (by norm_num)
    field_simp [pi_ne_zero, sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 6)]
    rw [hsq6]
  have hexp_main : q8t δ n ≤
      (1 - exp (-β * n)) * (q8z β R) := by
    have h1 : Real.pi ^ 2 / (6 * β) - 2 - 2 * q8s n ≤
        q8z β R := by unfold q8z; linarith
    have h2 : (1 - exp (-β * n)) * (Real.pi ^ 2 / (6 * β) - 2 - 2 * q8s n) ≥
        Real.pi ^ 2 / (6 * β) - 3 - 2 * q8s n := by
      have h_mul : exp (-β * n) * (Real.pi ^ 2 / (6 * β)) ≤ 1 := by
        rw [neg_mul, hβn_eq, ← neg_mul, hpi2_eq]; exact h_tail1
      have h_nn : 0 ≤ exp (-β * n) * (2 + 2 * q8s n) := by unfold q8s; positivity
      nlinarith
    have h3 : 0 ≤ 1 - exp (-β * n) := sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))
    calc q8t δ n
        = Real.pi ^ 2 / (6 * β) - 3 - 2 * q8s n := by unfold q8t; rw [hpi2_eq]
      _ ≤ (1 - exp (-β * n)) * (Real.pi ^ 2 / (6 * β) - 2 - 2 * q8s n) := h2
      _ ≤ (1 - exp (-β * n)) * (q8z β R) :=
          mul_le_mul_of_nonneg_left h1 h3
  have hS_ge2 : (1 / 2 : ℝ) *
      exp (q8t δ n) ≤
      ∑ m ∈ Finset.range (n ^ 3 + 1), (P m : ℝ) * exp (-β * m) := by
    calc (1 / 2 : ℝ) *
          exp (q8t δ n)
        ≤ (1 / 2 : ℝ) * exp ((1 - exp (-β * n)) *
            (q8z β R)) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp_main) (by norm_num)
      _ ≤ ∏ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range (n + 1), (exp (-β * k)) ^ j := hS_ge
      _ ≤ ∑ m ∈ Finset.range (n ^ 3 + 1), (P m : ℝ) * exp (-β * m) :=
          sum_P_exp_ge_prod n β
  set W := (Finset.range (n ^ 3 + 1)).filter (fun m : ℕ =>
    ((1 - δ) / (1 + δ)) ^ 2 * n ≤ (m : ℝ) ∧ m ≤ n)
  set Out := (Finset.range (n ^ 3 + 1)).filter (fun m : ℕ =>
    ¬ (((1 - δ) / (1 + δ)) ^ 2 * n ≤ (m : ℝ) ∧ m ≤ n))
  have hsplit : ∑ m ∈ Finset.range (n ^ 3 + 1), (P m : ℝ) * exp (-β * m) =
      (∑ m ∈ W, (P m : ℝ) * exp (-β * m)) + (∑ m ∈ Out, (P m : ℝ) * exp (-β * m)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n ^ 3 + 1))
      (fun m : ℕ => ((1 - δ) / (1 + δ)) ^ 2 * n ≤ (m : ℝ) ∧ m ≤ n)]
  have hOut_le : ∑ m ∈ Out, (P m : ℝ) * exp (-β * m) ≤
      (1 / 4 : ℝ) * exp (q8t δ n) := by
    have hterm : ∀ m ∈ Out, (P m : ℝ) * exp (-β * m) ≤
        exp ((q8h δ - c_win) * sqrt n) := fun m hm =>
      P_lower_bound_out_term hδ hδ1 hβ hn_pos rfl (Finset.mem_filter.mp hm).2
    calc ∑ m ∈ Out, (P m : ℝ) * exp (-β * m)
        ≤ ∑ _m ∈ Out, exp ((q8h δ - c_win) * sqrt n) :=
          Finset.sum_le_sum hterm
      _ = (Out.card : ℝ) * exp ((q8h δ - c_win) * sqrt n) := by
          simp [nsmul_eq_mul]
      _ ≤ ((n : ℝ) ^ 3 + 1) * exp ((q8h δ - c_win) * sqrt n) := by
          gcongr
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      _ = ((n : ℝ) ^ 3 + 1) * exp (-c_win * sqrt n) *
            exp (q8h δ * sqrt n) := by
          rw [mul_assoc, ← exp_add]; congr 2; ring
      _ ≤ ((1 / 4 : ℝ) * exp (-3 - 2 * q8s n)) *
            exp (q8h δ * sqrt n) :=
          mul_le_mul_of_nonneg_right h_out (exp_pos _).le
      _ = (1 / 4 : ℝ) * exp (q8t δ n) := by
          rw [mul_assoc, ← exp_add]; congr 2; unfold q8t q8h q8g; ring
  have hW_ge : (1 / 4 : ℝ) * exp (q8t δ n) ≤ ∑ m ∈ W, (P m : ℝ) * exp (-β * m) := by linarith
  have hW_le : ∑ m ∈ W, (P m : ℝ) * exp (-β * m) ≤
      ((n : ℝ) + 1) * (P n : ℝ) *
        exp (-q8k δ * sqrt n) := by
    have hW_term : ∀ m ∈ W, (P m : ℝ) * exp (-β * m) ≤
        (P n : ℝ) * exp (-q8k δ * sqrt n) := by
      intro m hm
      rw [Finset.mem_filter] at hm
      have hm_le : P m ≤ P n := P_mono hm.2.2
      have hm_exp : -β * m ≤ -q8k δ * sqrt n := by
        have hbm : β * (((1 - δ) / (1 + δ)) ^ 2 * n) ≤ β * m := mul_le_mul_of_nonneg_left hm.2.1 hβ.le
        have h_eq : β * (((1 - δ) / (1 + δ)) ^ 2 * n) =
            q8k δ * sqrt n := by
          dsimp [β, q8k, q8g]
          rw [sqrt_mul (by norm_num)]
          have hsq : sqrt n ≠ 0 := (sqrt_pos.mpr hn_pos).ne'
          have hsq6 : sqrt 6 ^ 2 = 6 := sq_sqrt (by norm_num)
          have hsqn : sqrt n ^ 2 = n := sq_sqrt hn_pos.le
          field_simp [hsq, sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 6)]
          rw [hsqn]
          ring
        rw [show -q8k δ * sqrt n =
          -(q8k δ * sqrt n) by ring]
        linarith
      exact mul_le_mul (Nat.cast_le.mpr hm_le) (exp_le_exp.mpr hm_exp) (exp_pos _).le
        (Nat.cast_nonneg _)
    have hW_card : W.card ≤ n + 1 := by
      have hsub : W ⊆ Finset.range (n + 1) := fun m hm =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hm).2.2)
      exact (Finset.card_le_card hsub).trans (by simp)
    calc ∑ m ∈ W, (P m : ℝ) * exp (-β * m)
        ≤ ∑ _m ∈ W, (P n : ℝ) * exp (-q8k δ * sqrt n) :=
          Finset.sum_le_sum hW_term
      _ = (W.card : ℝ) * ((P n : ℝ) *
            exp (-q8k δ * sqrt n)) := by
          simp [nsmul_eq_mul]
      _ ≤ ((n : ℝ) + 1) * ((P n : ℝ) *
            exp (-q8k δ * sqrt n)) := by
          gcongr; exact_mod_cast hW_card
      _ = ((n : ℝ) + 1) * (P n : ℝ) *
            exp (-q8k δ * sqrt n) := by ring
  have h_final_le : (1 / 4 : ℝ) * exp (q8t δ n) ≤ ((n : ℝ) + 1) * (P n : ℝ) *
        exp (-q8k δ * sqrt n) := hW_ge.trans hW_le
  have hdiv : (1 / (4 * ((n : ℝ) + 1))) *
      (exp (q8t δ n) *
        exp (q8k δ * sqrt n)) ≤ (P n : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right h_final_le
      (exp_pos (q8k δ * sqrt n)).le
    have hcan : exp (-q8k δ * sqrt n) *
        exp (q8k δ * sqrt n) = 1 := by
      rw [← exp_add, show -q8k δ * sqrt n +
        q8k δ * sqrt n = 0 by ring, exp_zero]
    calc 1 * (exp (q8t δ n) *
          exp (q8k δ * sqrt n))
        ≤ 4 * (((n : ℝ) + 1) * (P n : ℝ) *
            exp (-q8k δ * sqrt n) *
          exp (q8k δ * sqrt n)) := by
            linarith
      _ = (P n : ℝ) * (4 * ((n : ℝ) + 1)) := by
            rw [mul_assoc (((n : ℝ) + 1) * (P n : ℝ)), hcan]; ring
  refine le_trans (le_of_eq ?_) hdiv
  rw [← exp_add]
  congr 2
  unfold q8t q8k q8h q8g q8s
  field_simp
  ring

end OMA.S_oeis_a360254_proof

open Filter Topology
open scoped Classical

theorem OMA.solution : type_of% @OMA.S_oeis_a360254.main := by
  have hbad_zero : Tendsto (fun n : ℕ =>
      ((q8w n).card : ℝ) /
        (OMA.S_oeis_a360254_proof.P n : ℝ)) atTop (𝓝 0) := by
    obtain ⟨N, hN⟩ := OMA.S_oeis_a360254_proof.P_lower_bound
    set δ : ℝ := 1 / 1000
    set c_gap : ℝ := q8e6 +
      Real.pi / sqrt 6 * ((1 + (1 - δ) ^ 2) / (1 + δ)) - Real.pi * sqrt (2 / 3)
    have hc_gap : 0 < c_gap := by
      have hpi_gt : (3 : ℝ) < Real.pi := pi_gt_three
      have hpi_lt : Real.pi < 3.15 := pi_lt_d2
      have hsq6_gt : (2.4 : ℝ) < sqrt 6 := by rw [lt_sqrt (by norm_num)]; norm_num
      have hsq3_gt : (1.7 : ℝ) < sqrt 3 := by rw [lt_sqrt (by norm_num)]; norm_num
      have hexp_1 : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
      have hexp_4 : exp 4 < 81 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * (1 : ℝ) by norm_num, exp_nat_mul]
        calc exp 1 ^ 4 < 3 ^ 4 := pow_lt_pow_left₀ hexp_1 (exp_pos 1).le (by norm_num)
          _ = 81 := by norm_num
      have hexp_ge : (1 / 81 : ℝ) ≤ exp (q8r) := by
        calc (1 / 81 : ℝ) ≤ (exp 4)⁻¹ := by
              rw [one_div]; exact (inv_anti₀ (exp_pos 4) hexp_4.le)
          _ = exp (-4) := (exp_neg 4).symm
          _ ≤ exp (q8r) := by
              unfold q8r
              apply exp_le_exp.mpr
              rw [le_div_iff₀ (by positivity)]
              nlinarith
      have hterm1 : (2.4 / (3.15 * 81) : ℝ) ≤ q8e6 := by
        calc (2.4 / (3.15 * 81) : ℝ) = (2.4 / 3.15) * (1 / 81) := by ring
          _ ≤ q8e6 :=
              mul_le_mul (div_le_div₀ (by norm_num) hsq6_gt.le pi_pos hpi_lt.le) hexp_ge
                (by norm_num) (by positivity)
      have hsq23 : sqrt (2 / 3) = sqrt 6 / 3 := by
        rw [show (2 / 3 : ℝ) = 6 / 9 by norm_num, sqrt_div (by norm_num),
          show (9 : ℝ) = 3 ^ 2 by norm_num, sqrt_sq (by norm_num)]
      have hdiff_eq : Real.pi * sqrt (2 / 3) -
          Real.pi / sqrt 6 * ((1 + (1 - δ) ^ 2) / (1 + δ)) =
          (Real.pi / sqrt 6) * ((4 * δ - δ ^ 2) / (1 + δ)) := by
        rw [hsq23]
        have hsq6_sq : sqrt 6 ^ 2 = 6 := sq_sqrt (by norm_num)
        field_simp [sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 6)]
        ring_nf
        rw [hsq6_sq]
        ring
      have hterm2 : (Real.pi / sqrt 6) * ((4 * δ - δ ^ 2) / (1 + δ)) ≤ (3.15 / 2.4) * (4 * δ) := by
        refine mul_le_mul (div_le_div₀ (by positivity) hpi_lt.le (by norm_num) hsq6_gt.le) ?_
          (by norm_num [δ]) (by positivity)
        rw [div_le_iff₀ (by positivity)]
        nlinarith [show δ = 1 / 1000 by rfl]
      dsimp [c_gap]
      linarith [show (3.15 / 2.4 : ℝ) * (4 * (1 / 1000 : ℝ)) < 2.4 / (3.15 * 81) by norm_num]
    have hbound : ∀ᶠ n : ℕ in atTop,
        ((q8w n).card : ℝ) /
          (OMA.S_oeis_a360254_proof.P n : ℝ) ≤
        4 * ((n : ℝ) + 1) * exp (3 + 2 * q8s n - c_gap * sqrt n) := by
      refine (eventually_ge_atTop (max N 1)).mono fun n hn => ?_
      have hnN : N ≤ n := (le_max_left N 1).trans hn
      have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
      have hnum := OMA.S_oeis_a360254_proof.bad_le_exp hn1
      have hden := hN n hnN
      have hden_pos : (0 : ℝ) < (1 / (4 * ((n : ℝ) + 1))) *
          exp (Real.pi / sqrt 6 * ((1 + (1 - δ) ^ 2) / (1 + δ)) * sqrt n - 3 -
            2 * q8s n) := by unfold q8s; positivity
      calc ((q8w n).card : ℝ) /
            (OMA.S_oeis_a360254_proof.P n : ℝ)
          ≤ exp (Real.pi * sqrt (2 * n / 3) -
              q8e6 * sqrt n) /
            ((1 / (4 * ((n : ℝ) + 1))) *
              exp (Real.pi / sqrt 6 * ((1 + (1 - δ) ^ 2) / (1 + δ)) * sqrt n - 3 -
                2 * q8s n)) :=
            div_le_div₀ (exp_pos _).le hnum hden_pos hden
        _ = 4 * ((n : ℝ) + 1) * (exp (Real.pi * sqrt (2 * n / 3) -
              q8e6 * sqrt n) /
            exp (Real.pi / sqrt 6 * ((1 + (1 - δ) ^ 2) / (1 + δ)) * sqrt n - 3 -
              2 * q8s n)) := by unfold q8s; field_simp
        _ = 4 * ((n : ℝ) + 1) * exp (3 + 2 * q8s n - c_gap * sqrt n) := by
            rw [← exp_sub]
            have hsqn : sqrt (2 * (n : ℝ) / 3) = sqrt (2 / 3) * sqrt n := by
              rw [show (2 * (n : ℝ) / 3) = (2 / 3) * n by ring, sqrt_mul (by norm_num)]
            congr 2
            rw [hsqn]
            dsimp [c_gap]
            ring
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) hbound ?_
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ => (8 * exp (3 + 2 / c_gap) * (Nat.factorial 4 : ℝ) /
          (c_gap / 2) ^ 4) / (n : ℝ)) atTop (𝓝 0))
    refine (eventually_ge_atTop 1).mono fun n hn => ?_
    have hn_pos : (0 : ℝ) < n := mod_cast hn
    have h_ev := OMA.S_oeis_a360254_proof.two_sqrt_sqrt_le_mul_add hc_gap hn
    have hexp_le : exp (3 + 2 * q8s n - c_gap * sqrt n) ≤
        exp (3 + 2 / c_gap) * exp (-(c_gap / 2 * sqrt n)) := by
      rw [← exp_add]
      apply exp_le_exp.mpr
      linarith
    have hpow := OMA.S_oeis_a360254_proof.exp_neg_le_div_pow 4
      (mul_pos (half_pos hc_gap) (sqrt_pos.mpr hn_pos))
    have hsq4 : sqrt n ^ 4 = (n : ℝ) ^ 2 := by
      calc sqrt n ^ 4 = (sqrt n ^ 2) ^ 2 := by ring
        _ = (n : ℝ) ^ 2 := by rw [sq_sqrt hn_pos.le]
    have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ n := mod_cast hn
      linarith
    calc 4 * ((n : ℝ) + 1) * exp (3 + 2 * q8s n - c_gap * sqrt n)
        ≤ 4 * (2 * (n : ℝ)) * (exp (3 + 2 / c_gap) * exp (-(c_gap / 2 * sqrt n))) :=
          mul_le_mul (by linarith) hexp_le (exp_pos _).le (by positivity)
      _ ≤ 4 * (2 * (n : ℝ)) * (exp (3 + 2 / c_gap) *
            ((Nat.factorial 4 : ℝ) / ((c_gap / 2) * sqrt n) ^ 4)) := by gcongr
      _ = (8 * exp (3 + 2 / c_gap) * (Nat.factorial 4 : ℝ) / (c_gap / 2) ^ 4) / (n : ℝ) := by
          rw [mul_pow, hsq4]
          field_simp [hn_pos.ne']
          norm_num
  have heq : ∀ n : ℕ,
      (OMA.S_oeis_a360254.count n : ℝ) / Fintype.card (Nat.Partition n) =
        1 - ((q8w n).card : ℝ) /
          (OMA.S_oeis_a360254_proof.P n : ℝ) := by
    intro n
    have hP_pos : (OMA.S_oeis_a360254_proof.P n : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (OMA.S_oeis_a360254_proof.P_pos n).ne'
    have hsplit : OMA.S_oeis_a360254.count n +
        (q8w n).card =
        OMA.S_oeis_a360254_proof.P n := by
      unfold OMA.S_oeis_a360254.count OMA.S_oeis_a360254_proof.P
      have hnot : (Finset.univ.filter (fun p : Nat.Partition n => ¬ (2 * p.parts.dedup.card < p.parts.card))) =
          q8w n := by
        ext p; simp only [q8w, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [← hnot]
      have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Nat.Partition n))
        (fun p : Nat.Partition n => 2 * p.parts.dedup.card < p.parts.card) (fun _ => (1 : ℕ))
      simpa using hsum
    have hsplitR : (OMA.S_oeis_a360254.count n : ℝ) +
        ((q8w n).card : ℝ) =
        (OMA.S_oeis_a360254_proof.P n : ℝ) := mod_cast hsplit
    change (OMA.S_oeis_a360254.count n : ℝ) / (OMA.S_oeis_a360254_proof.P n : ℝ) = _
    field_simp [hP_pos]
    linarith
  simp_rw [heq]
  simpa using tendsto_const_nhds.sub hbad_zero
