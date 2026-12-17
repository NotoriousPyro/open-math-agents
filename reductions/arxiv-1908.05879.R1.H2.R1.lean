import OMAReductions.R_arxiv_1908_05879_R1
import Mathlib

/-!
# Disjoint balanced sets and essential landmarks
Credit: @qixingyiguan

A pair of vertices can have equal distance multisets on a block and agree
pointwise outside it. A resolving set must split every such block. Packing
these blocks gives a two-sided size bound, even without the tree assumption.
H1 is proved below. H2 concerns the remaining sparse packings and only
requires a resolving set with a collision certificate at every deletion.
-/

namespace OMA.R_arxiv_1908_05879_R1_H2_R1

open OMA.S_arxiv_1908_05879

/-- Each of m disjoint balanced blocks consumes a landmark and a non-landmark. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (W : Finset V), IsMResolving G W →
    ∀ (m : ℕ) (B : Fin m → Finset V), (∀ i, (∃ u v : V, u ≠ v ∧ (B i).val.map (G.dist u) = (B i).val.map (G.dist v) ∧
      ∀ w : V, w ∉ B i → G.dist u w = G.dist v w)) →
    Pairwise (fun i j => Disjoint (B i) (B j)) →
    m ≤ W.card ∧ W.card + m ≤ Fintype.card V

/-- A sparse packing forces us to use more than the block count.
Each landmark has a pair of profiles that coincide after its deletion. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.IsTree →
    ((∃ v : V, 4 ≤ (G.neighborSet v).ncard) ∨
      2 ≤ {v : V | 3 ≤ (G.neighborSet v).ncard}.ncard) →
    (∀ (m : ℕ) (B : Fin m → Finset V), (∀ i, (∃ u v : V, u ≠ v ∧ (B i).val.map (G.dist u) = (B i).val.map (G.dist v) ∧
      ∀ w : V, w ∉ B i → G.dist u w = G.dist v w)) →
      Pairwise (fun i j => Disjoint (B i) (B j)) → m + 1 < G.diam) →
    ∀ W : Finset V, IsMResolving G W →
    (∀ w ∈ W, ∃ u v : V, u ≠ v ∧ G.dist u w ≠ G.dist v w ∧
      (W.erase w).val.map (G.dist u) = (W.erase w).val.map (G.dist v)) →
    W.card + G.diam ≤ Fintype.card V + 1 ∨
    ∃ U : Finset V, IsMResolving G U ∧ U.card < W.card

theorem split_block {V : Type} {G : SimpleGraph V} {W B : Finset V}
    (hw : IsMResolving G W) (hb : (∃ u v : V, u ≠ v ∧ B.val.map (G.dist u) = B.val.map (G.dist v) ∧
      ∀ w : V, w ∉ B → G.dist u w = G.dist v w)) :
    (∃ x ∈ B, x ∈ W) ∧ (∃ x ∈ B, x ∉ W) := by
  classical
  obtain ⟨u, v, huv, eq, out⟩ := hb
  constructor
  · by_contra! h
    apply hw u v huv
    exact Multiset.map_congr rfl fun x hx => out x fun hxb => h x hxb hx
  · by_contra! h
    have sub : B ⊆ W := fun x hx => h x hx
    have rem : (W \ B).val.map (G.dist u) = (W \ B).val.map (G.dist v) :=
      Multiset.map_congr rfl fun x hx => out x (Finset.mem_sdiff.mp hx).2
    have dec : (W \ B).val + B.val = W.val :=
      Multiset.sub_add_cancel (Finset.val_le_iff.mpr sub)
    apply hw u v huv
    rw [← dec, Multiset.map_add, Multiset.map_add, rem, eq]

theorem packing : H1 := by
  classical
  intro V _ G W hw m B hb hd
  have count (T : Finset V) (h : ∀ i, ∃ x ∈ B i, x ∈ T) : m ≤ T.card := by
    choose f hf ht using h
    let g : Fin m → T := fun i => ⟨f i, ht i⟩
    have inj : Function.Injective g := by
      intro i j e
      have hfe : f i = f j := congrArg Subtype.val e
      by_contra hij
      exact Finset.disjoint_left.mp (hd hij) (hf i) (hfe.symm ▸ hf j)
    simpa using Fintype.card_le_of_injective g inj
  refine ⟨count W (fun i => (split_block hw (hb i)).1), ?_⟩
  have extra : m ≤ (Finset.univ \ W).card := by
    apply count
    intro i
    obtain ⟨x, hx, hn⟩ := (split_block hw (hb i)).2
    exact ⟨x, hx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩⟩
  have total := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W)
  rw [Finset.card_univ] at total
  omega

theorem main : H1 → H2 → OMA.R_arxiv_1908_05879_R1.H2 := by
  classical
  intro h1 h2 V _ G tree branch has
  let S := Finset.univ.filter (fun W : Finset V => IsMResolving G W)
  have mem (W : Finset V) : W ∈ S ↔ IsMResolving G W := by simp [S]
  obtain ⟨U, hu⟩ := has
  obtain ⟨W, hw, least⟩ := S.exists_min_image Finset.card ⟨U, (mem U).mpr hu⟩
  have res := (mem W).mp hw
  refine ⟨W, res, ?_⟩
  by_contra bad
  have sparse (m : ℕ) (B : Fin m → Finset V) (hb : ∀ i, (∃ u v : V, u ≠ v ∧ (B i).val.map (G.dist u) = (B i).val.map (G.dist v) ∧
      ∀ w : V, w ∉ B i → G.dist u w = G.dist v w))
      (hd : Pairwise (fun i j => Disjoint (B i) (B j))) : m + 1 < G.diam := by
    have := (h1 V G W res m B hb hd).2
    omega
  apply Or.elim (h2 V G tree branch sparse W res ?_) bad
  · rintro ⟨T, ht, lt⟩
    exact lt.not_ge (least T ((mem T).mpr ht))
  · intro w hw'
    have lose : ¬ IsMResolving G (W.erase w) := fun h =>
      (Finset.card_erase_lt_of_mem hw').not_ge (least _ ((mem _).mpr h))
    unfold IsMResolving at lose
    push Not at lose
    obtain ⟨u, v, huv, he⟩ := lose
    refine ⟨u, v, huv, ?_, he⟩
    intro same
    apply res u v huv
    have dec : w ::ₘ (W.erase w).val = W.val := Multiset.cons_erase hw'
    rw [← dec, Multiset.map_cons, Multiset.map_cons, he, same]

end OMA.R_arxiv_1908_05879_R1_H2_R1
