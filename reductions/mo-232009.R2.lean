import OMAStatements.S_mo_232009

/-!
Credit: @bigdegenenergy.

For a weakly perfect graph (`χ = ω`), a maximum clique supplies singleton
branch sets, so excluding `K_(t+1)` gives a proper `t`-coloring of the whole
graph. The single bag containing all vertices then suffices. In the remaining
case only graphs with `ω < χ` and `t < χ` require a decomposition argument:
whenever `χ ≤ t` the same single bag works, without any perfection assumption.
-/

namespace OMA.R_mo_232009_R2

open OMA.S_mo_232009 (HasCliqueMinor IsTreeDecomp)

/-- The weakly perfect case, in the stronger form of a global coloring. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (t : ℕ),
    G.chromaticNumber = (G.cliqueNum : ENat) →
    ¬ HasCliqueMinor G (t + 1) → G.Colorable t

/-- The remainder, where the clique number is strictly smaller than the chromatic
number and a global coloring does not meet the desired bag bound. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (t : ℕ),
    ¬ HasCliqueMinor G (t + 1) →
    (G.cliqueNum : ENat) < G.chromaticNumber → (t : ENat) < G.chromaticNumber →
    ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (W : ι → Set V),
      IsTreeDecomp G T W ∧ ∀ i, (G.induce (W i)).chromaticNumber ≤ t

private lemma cliqueMinor_of_le_cliqueNum {V : Type} [Fintype V]
    (G : SimpleGraph V) {n : ℕ} (hn : n ≤ G.cliqueNum) : HasCliqueMinor G n := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have hcard : Fintype.card (Fin n) ≤ s.card := by
    simpa only [Fintype.card_fin, hs.card_eq] using hn
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset hcard
  refine ⟨fun i => {f i}, ?_, ?_, ?_⟩
  · intro i j hij
    exact Set.disjoint_singleton.mpr (fun h => hij (f.injective h))
  · intro i
    letI : Nonempty ↥({f i} : Set V) := ⟨⟨f i, Set.mem_singleton _⟩⟩
    letI : Subsingleton ↥({f i} : Set V) :=
      ⟨fun a b => Subtype.ext ((Set.mem_singleton_iff.mp a.property).trans
        (Set.mem_singleton_iff.mp b.property).symm)⟩
    exact SimpleGraph.Connected.of_subsingleton
  · intro i j hij
    refine ⟨f i, Set.mem_singleton _, f j, Set.mem_singleton _, ?_⟩
    exact hs.isClique (hf ⟨i, rfl⟩) (hf ⟨j, rfl⟩) (fun h => hij (f.injective h))

/-- The first hypothesis follows by taking singleton branch sets inside a clique. -/
theorem weaklyPerfect_case : H1 := by
  intro V _ G t hweak hminor
  have ht : G.cliqueNum ≤ t := by
    by_contra! h
    exact hminor (cliqueMinor_of_le_cliqueNum G (Nat.succ_le_of_lt h))
  apply SimpleGraph.chromaticNumber_le_iff_colorable.mp
  rw [hweak]
  exact ENat.natCast_le_natCast.mpr ht

private lemma oneBag {V : Type} (G : SimpleGraph V) (t : ℕ)
    (ht : G.chromaticNumber ≤ t) :
    ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (W : ι → Set V),
      IsTreeDecomp G T W ∧ ∀ i, (G.induce (W i)).chromaticNumber ≤ t := by
  refine ⟨Unit, inferInstance, ⊥, fun _ => Set.univ, ?_, ?_⟩
  · refine ⟨SimpleGraph.IsTree.of_subsingleton, ?_, ?_, ?_⟩
    · intro v
      exact ⟨(), Set.mem_univ v⟩
    · intro u v _
      exact ⟨(), Set.mem_univ u, Set.mem_univ v⟩
    · intro _ _ _ _ _
      exact Set.subset_univ _
  · intro _
    exact (SimpleGraph.chromaticNumber_mono_of_hom G.induceUnivIso.toHom).trans ht

theorem main : H1 → H2 → type_of% @OMA.S_mo_232009.main := by
  intro h1 h2 V _ G t hminor
  by_cases hweak : G.chromaticNumber = (G.cliqueNum : ENat)
  · exact oneBag G t (h1 V G t hweak hminor).chromaticNumber_le
  · by_cases hcolor : G.chromaticNumber ≤ (t : ENat)
    · exact oneBag G t hcolor
    · exact h2 V G t hminor
        (lt_of_le_of_ne G.cliqueNum_le_chromaticNumber (Ne.symm hweak)) (lt_of_not_ge hcolor)

end OMA.R_mo_232009_R2
