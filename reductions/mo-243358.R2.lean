import OMAStatements.S_mo_243358
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_243358_R2

open OMA.S_mo_243358
open scoped BigOperators

/-- For a partition into matchings with bipartite conflict graphs, retain a
larger side in every class. The one-cross-edge assumption is not needed. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (color : G.EdgeLabeling (Fin n))
    (side : G.edgeSet → Bool), Function.Surjective color →
    (∀ e f : G.edgeSet, e ≠ f → color e = color f →
      (∀ v : Fin n, v ∈ e.val → v ∉ f.val) ∧
      (side e = side f → ∀ u v : Fin n, u ∈ e.val → v ∈ f.val → ¬ G.Adj u v)) →
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧ HasMatchingPartition H 0 ∧
      Nat.card G.edgeSet ≤ 2 * Nat.card H.edgeSet

/-- In the remaining case, find a comparable graph of the same order that
admits a nearly induced partition with bipartite conflict graphs. This graph
need not be a subgraph, and need not have an induced matching partition. -/
def H2 : Prop :=
  let bipartiteNear := fun {n : ℕ} (G : SimpleGraph (Fin n)) =>
    ∃ (color : G.EdgeLabeling (Fin n)) (side : G.edgeSet → Bool),
      Function.Surjective color ∧
      ∀ e f : G.edgeSet, e ≠ f → color e = color f →
        (∀ v : Fin n, v ∈ e.val → v ∉ f.val) ∧
        (Nat.card {xy : Fin n × Fin n // xy.1 ∈ e.val ∧ xy.2 ∈ f.val ∧ G.Adj xy.1 xy.2} ≤ 1) ∧
        (side e = side f → ∀ u v : Fin n, u ∈ e.val → v ∈ f.val → ¬ G.Adj u v)
  ∃ D N : ℕ, 0 < D ∧
    ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n), HasMatchingPartition G 1 →
      ¬ bipartiteNear G → ∃ J : SimpleGraph (Fin n), bipartiteNear J ∧
        Nat.card G.edgeSet ≤ D * Nat.card J.edgeSet

theorem half_selection {α β : Type*} [Fintype α] [Fintype β]
    (c : α → β) (hc : Function.Surjective c) (side : α → Bool) :
    ∃ (b : β → Bool) (S : Finset α),
      (∀ e, e ∈ S ↔ side e = b (c e)) ∧
      (∀ i, ∃ e ∈ S, c e = i) ∧ Fintype.card α ≤ 2 * S.card := by
  classical
  let F := fun i : β => Finset.univ.filter fun e => c e = i
  let T := fun i : β => (F i).filter fun e => side e = true
  let U := fun i : β => (F i).filter fun e => side e ≠ true
  let b := fun i : β => if (U i).card ≤ (T i).card then true else false
  let S := Finset.univ.filter fun e => side e = b (c e)
  have hS (e : α) : e ∈ S ↔ side e = b (c e) := by simp [S]
  have hsplit (i : β) : (T i).card + (U i).card = (F i).card :=
    Finset.card_filter_add_card_filter_not (s := F i) (fun e => side e = true)
  have hbound (i : β) : (F i).card ≤ 2 * (S.filter fun e => c e = i).card := by
    by_cases h : (U i).card ≤ (T i).card
    · have heq : S.filter (fun e => c e = i) = T i := by
        ext e
        simp only [Finset.mem_filter, hS, T, F, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hs, rfl⟩
          exact ⟨rfl, by simpa [b, h] using hs⟩
        · rintro ⟨rfl, hs⟩
          exact ⟨by simpa [b, h] using hs, rfl⟩
      rw [heq, ← hsplit i]
      omega
    · have heq : S.filter (fun e => c e = i) = U i := by
        ext e
        simp only [Finset.mem_filter, hS, U, F, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hs, rfl⟩
          have hf : side e = false := by simpa [b, h] using hs
          simp [hf]
        · rintro ⟨rfl, hs⟩
          have hf : side e = false := by cases he : side e <;> simp_all
          exact ⟨by simpa [b, h] using hf, rfl⟩
      rw [heq, ← hsplit i]
      omega
  refine ⟨b, S, hS, ?_, ?_⟩
  · intro i
    obtain ⟨e, he⟩ := hc i
    have hp : 0 < (F i).card :=
      Finset.card_pos.mpr ⟨e, by simp [F, he]⟩
    have hk : 0 < (S.filter fun e => c e = i).card := by
      have := hbound i
      omega
    obtain ⟨f, hf⟩ := Finset.card_pos.mp hk
    exact ⟨f, (Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2⟩
  · have hcount (s : Finset α) : s.card = ∑ i : β, (s.filter fun e => c e = i).card :=
      Finset.card_eq_sum_card_fiberwise (f := c) (fun _ _ => Finset.mem_univ _)
    calc
      Fintype.card α = ∑ i : β, (F i).card := hcount Finset.univ
      _ ≤ ∑ i : β, 2 * (S.filter fun e => c e = i).card :=
        Finset.sum_le_sum fun i _ => hbound i
      _ = 2 * S.card := by rw [← Finset.mul_sum, ← hcount S]

/-- The bipartite-conflict special case. -/
theorem bipartite_case : H1 := by
  classical
  intro n G color side hsurj hsplit
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  obtain ⟨b, S, hS, hsurvives, hhalf⟩ := half_selection color hsurj side
  let A : Set (Sym2 (Fin n)) := Subtype.val '' (↑S : Set G.edgeSet)
  let H := SimpleGraph.fromEdgeSet A
  have hAG : A ⊆ G.edgeSet := by
    rintro _ ⟨e, _, rfl⟩
    exact e.property
  have hHA : H.edgeSet = A := by
    change (SimpleGraph.fromEdgeSet A).edgeSet = A
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext a
    exact ⟨fun h => h.1, fun h => ⟨h, G.not_isDiag_of_mem_edgeSet (hAG h)⟩⟩
  have hHG : H ≤ G := SimpleGraph.edgeSet_subset_edgeSet.mp (hHA ▸ hAG)
  let liftEdge (e : H.edgeSet) : G.edgeSet := ⟨e.val, hAG (hHA ▸ e.property)⟩
  have hlift (e : H.edgeSet) : liftEdge e ∈ S := by
    have he : e.val ∈ A := hHA ▸ e.property
    obtain ⟨f, hf, hfe⟩ := he
    have hEq : f = liftEdge e := Subtype.ext hfe
    exact hEq ▸ hf
  let pushEdge (e : G.edgeSet) (he : e ∈ S) : H.edgeSet :=
    ⟨e.val, hHA.symm ▸ ⟨e, he, rfl⟩⟩
  let E : H.edgeSet ≃ {e : G.edgeSet // e ∈ S} :=
    { toFun := fun e => ⟨liftEdge e, hlift e⟩
      invFun := fun e => pushEdge e.val e.property
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  have hcard : Nat.card H.edgeSet = S.card :=
    (Nat.card_congr E).trans (Nat.subtype_card S fun _ => Iff.rfl)
  refine ⟨H, hHG, ?_, ?_⟩
  · let colorH : H.EdgeLabeling (Fin n) := fun e => color (liftEdge e)
    refine ⟨colorH, ?_, ?_⟩
    · intro i
      obtain ⟨e, he, hi⟩ := hsurvives i
      exact ⟨pushEdge e he, hi⟩
    · intro e f hne hc
      have hne' : liftEdge e ≠ liftEdge f := fun h =>
        hne (Subtype.ext (congrArg (fun a : G.edgeSet => a.val) h))
      obtain ⟨hdisj, hno⟩ := hsplit _ _ hne' hc
      have hside : side (liftEdge e) = side (liftEdge f) := by
        rw [(hS _).mp (hlift e), (hS _).mp (hlift f)]
        exact congrArg b hc
      refine ⟨hdisj, ?_⟩
      have : IsEmpty {xy : Fin n × Fin n //
          xy.1 ∈ e.val ∧ xy.2 ∈ f.val ∧ H.Adj xy.1 xy.2} :=
        ⟨fun ⟨_, hu, hv, ha⟩ => hno hside _ _ hu hv (hHG ha)⟩
      rw [Nat.card_of_isEmpty]
  · rw [hcard, Nat.card_eq_fintype_card]
    exact hhalf

theorem main : H1 → H2 → type_of% @OMA.S_mo_243358.main := by
  intro h1 h2
  obtain ⟨D, N, hD, hrest⟩ := h2
  refine ⟨D * 2, N, by omega, ?_⟩
  intro n hn G hG
  by_cases hb : ∃ (color : G.EdgeLabeling (Fin n)) (side : G.edgeSet → Bool),
      Function.Surjective color ∧
      ∀ e f : G.edgeSet, e ≠ f → color e = color f →
        (∀ v : Fin n, v ∈ e.val → v ∉ f.val) ∧
        (Nat.card {xy : Fin n × Fin n // xy.1 ∈ e.val ∧ xy.2 ∈ f.val ∧ G.Adj xy.1 xy.2} ≤ 1) ∧
        (side e = side f → ∀ u v : Fin n, u ∈ e.val → v ∈ f.val → ¬ G.Adj u v)
  · obtain ⟨color, side, hs, hp⟩ := hb
    obtain ⟨H, _, hH, hh⟩ := h1 n G color side hs fun e f hne heq =>
      ⟨(hp e f hne heq).1, (hp e f hne heq).2.2⟩
    exact ⟨H, hH, hh.trans (by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (Nat.card H.edgeSet)
        (Nat.mul_le_mul_right 2 hD))⟩
  · obtain ⟨J, ⟨color, side, hs, hp⟩, hJ⟩ := hrest n hn G hG hb
    obtain ⟨H, _, hH, hh⟩ := h1 n J color side hs fun e f hne heq =>
      ⟨(hp e f hne heq).1, (hp e f hne heq).2.2⟩
    exact ⟨H, hH, hJ.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left D hh)⟩

end OMA.R_mo_243358_R2
