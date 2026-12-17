import OMAReductions.R_mo_332985_R1
import Mathlib

/-!
# Private points or complete pair traces in every critical edge
Credit: @qixingyiguan

Delete an edge and take a large colour class A on it. Recolour two
members of A with the two other colours. A surviving edge must lose
the old colour. Its trace on A is a singleton or precisely that pair.
Half of A thus supports all singletons or all pairs. This proves H1
without the hereditary assumption. H2 retains the matching problem on
families with this trace structure at every edge.
-/

namespace OMA.R_mo_332985_R1_H1_R1
open OMA.S_mo_332985

/-- A local obstruction in any minimal failure of polychromatic three-colouring. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Finset (Finset V)),
    Minimal (fun G : Finset (Finset V) =>
      ¬ ∃ c : V → Fin 3, ∀ f ∈ G, ∀ i, ∃ v ∈ f, c v = i) F →
    ∀ e ∈ F, 7 ≤ e.card →
    ∃ U ⊆ e, e.card ≤ 6 * U.card ∧
      ((∀ x ∈ U, ∃ f ∈ F.erase e, f ∩ U = {x}) ∨
       (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∃ f ∈ F.erase e, f ∩ U = {x, y}))

/-- Matching bound under the additional local trace constraint. -/
def H2 : Prop :=
  ∃ d r : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Finset (Finset V)),
    HasPolychromatic 2 3 F → (∀ f ∈ F, r ≤ f.card) →
    Minimal (fun G : Finset (Finset V) =>
      ¬ ∃ c : V → Fin 3, ∀ f ∈ G, ∀ i, ∃ v ∈ f, c v = i) F →
    (∀ e ∈ F, ∃ U ⊆ e, e.card ≤ 6 * U.card ∧
      ((∀ x ∈ U, ∃ f ∈ F.erase e, f ∩ U = {x}) ∨
       (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∃ f ∈ F.erase e, f ∩ U = {x, y}))) →
    ∀ M ⊆ F, (∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b) → M.card ≤ d

theorem trace_dichotomy : H1 := by
  classical
  intro V _ _ F minimal e he large
  obtain ⟨c, hc⟩ := not_not.mp (minimal.not_prop_of_lt (Finset.erase_ssubset he))
  obtain ⟨a, _, ha⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := e) (t := Finset.univ) (f := c) (n := (e.card - 1) / 3)
    (fun _ _ => Finset.mem_univ _) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  let A := e.filter (fun x => c x = a)
  change (e.card - 1) / 3 < A.card at ha
  have sub : A ⊆ e := Finset.filter_subset _ _
  have col (x) (hx : x ∈ A) : c x = a := (Finset.mem_filter.mp hx).2
  have block (x y : V) (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y) :
      ∃ f ∈ F.erase e, (f ∩ A).Nonempty ∧ f ∩ A ⊆ ({x,y} : Finset V) := by
    have other : ∃ z ∈ A, z ≠ x ∧ z ≠ y := by
      by_contra! h
      have hsub : A ⊆ ({x,y} : Finset V) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact or_iff_not_imp_left.mpr (h z hz)
      have card := Finset.card_le_card hsub
      simp [ne] at card
      omega
    obtain ⟨z, hz, hzx, hzy⟩ := other
    let d (v : V) := if v = x then a+1 else if v = y then a+2 else c v
    have full : ∀ i, ∃ v ∈ e, d v = i := by
      intro i
      have tr : ∀ p q : Fin 3, q = p ∨ q = p+1 ∨ q = p+2 := by decide
      rcases tr a i with rfl | rfl | rfl
      · exact ⟨z, sub hz, by simp [d, hzx, hzy, col z hz]⟩
      · exact ⟨x, sub hx, by simp [d]⟩
      · exact ⟨y, sub hy, by simp [d, ne.symm]⟩
    have fail : ¬ ∀ f ∈ F, ∀ i, ∃ v ∈ f, d v = i := fun h => minimal.1 ⟨d, h⟩
    push Not at fail
    obtain ⟨f, hf, i, miss⟩ := fail
    have fe : f ≠ e := by
      rintro rfl
      obtain ⟨v, hv, hv'⟩ := full i
      exact miss v hv hv'
    have hf' := Finset.mem_erase.mpr ⟨fe, hf⟩
    obtain ⟨v, hv, vi⟩ := hc f hf' i
    have only (u) (hu : u ∈ f) (hui : c u = i) : u = x ∨ u = y := by
      by_contra! h
      exact miss u hu (by simp [d, h.1, h.2, hui])
    have va : v ∈ A := by rcases only v hv vi with rfl | rfl <;> assumption
    have ia := vi.symm.trans (col v va)
    refine ⟨f, hf', ⟨v, Finset.mem_inter.mpr ⟨hv, va⟩⟩, ?_⟩
    intro u hu
    obtain ⟨huf, hua⟩ := Finset.mem_inter.mp hu
    simpa using only u huf ((col u hua).trans ia.symm)
  let P (x : V) := ∃ f ∈ F.erase e, f ∩ A = {x}
  let B := A.filter P
  let C := A.filter (fun x => ¬ P x)
  have count : B.card + C.card = A.card := Finset.card_filter_add_card_filter_not P
  have bs : B ⊆ A := Finset.filter_subset _ _
  have cs : C ⊆ A := Finset.filter_subset _ _
  by_cases big : A.card ≤ 2 * B.card
  · refine ⟨B, bs.trans sub, by omega, Or.inl ?_⟩
    intro x hx
    obtain ⟨f, hf, h⟩ := (Finset.mem_filter.mp hx).2
    refine ⟨f, hf, ?_⟩
    rw [← Finset.inter_eq_right.mpr bs, ← Finset.inter_assoc, h]
    simp [hx]
  · refine ⟨C, cs.trans sub, by omega, Or.inr ?_⟩
    intro x hx y hy ne
    obtain ⟨f, hf, hne, hsub⟩ := block x y (cs hx) (cs hy) ne
    have nx : f ∩ A ≠ {x} := fun h => (Finset.mem_filter.mp hx).2 ⟨f,hf,h⟩
    have ny : f ∩ A ≠ {y} := fun h => (Finset.mem_filter.mp hy).2 ⟨f,hf,h⟩
    have pair : f ∩ A = {x,y} := by
      obtain ⟨z, hz⟩ := hne
      have either (u) (hu : u ∈ f ∩ A) : u = x ∨ u = y := by simpa using hsub hu
      have both (p q : V) (ht : f ∩ A ≠ {q})
          (cases' : ∀ u ∈ f ∩ A, u = p ∨ u = q) : p ∈ f ∩ A := by
        by_contra hp
        have eq (u) (hu : u ∈ f ∩ A) : u = q :=
          (cases' u hu).resolve_left (fun h => hp (h ▸ hu))
        apply ht
        ext v
        rw [Finset.mem_singleton]
        exact ⟨eq v, fun h => (h.trans (eq z hz).symm).symm ▸ hz⟩
      apply Finset.Subset.antisymm hsub
      have xx := both x y ny either
      have yy := both y x nx (fun u h => (either u h).symm)
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact xx
      · exact yy
    refine ⟨f,hf,?_⟩
    rw [← Finset.inter_eq_right.mpr cs, ← Finset.inter_assoc, pair]
    apply Finset.inter_eq_left.mpr
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact hx
    · exact hy

theorem main : H1 → H2 → OMA.R_mo_332985_R1.H1 := by
  rintro h1 ⟨d,r,h⟩
  refine ⟨d, max 7 r, ?_⟩
  intro V _ _ F htwo large minimal
  exact h V F htwo (fun f hf => (le_max_right _ _).trans (large f hf)) minimal
    (fun e he => h1 V F minimal e he ((le_max_left _ _).trans (large e he)))

end OMA.R_mo_332985_R1_H1_R1
