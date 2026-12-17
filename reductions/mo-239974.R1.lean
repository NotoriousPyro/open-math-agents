import OMAStatements.S_mo_239974

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_239974_R1

open OMA.S_mo_239974 (dualEulerTotient)

universe u

/-- In rank two, the dual Euler totient is strictly positive. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G)
    (e : Set.Icc H ⊤ ≃o Finset (Fin 2)), 0 < dualEulerTotient e

/-- The complementary nonvanishing question, in ranks at least three.
Both cases may be stated in `Type` since finite groups have models in that universe. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G) (n : ℕ)
    (e : Set.Icc H ⊤ ≃o Finset (Fin n)), 3 ≤ n → dualEulerTotient e ≠ 0

section

private theorem coe_empty {G : Type u} [Group G] {H : Subgroup G} {n : ℕ}
    (e : Set.Icc H ⊤ ≃o Finset (Fin n)) : (e.symm ∅ : Subgroup G) = H := by
  let B : Set.Icc H (⊤ : Subgroup G) := ⟨H, le_rfl, le_top⟩
  have h : e.symm ∅ ≤ B := by
    simpa only [e.symm_apply_apply] using e.symm.monotone (Finset.empty_subset (e B))
  exact le_antisymm h (e.symm ∅).2.1

private theorem coe_univ {G : Type u} [Group G] {H : Subgroup G} {n : ℕ}
    (e : Set.Icc H ⊤ ≃o Finset (Fin n)) : (e.symm Finset.univ : Subgroup G) = ⊤ := by
  let T : Set.Icc H (⊤ : Subgroup G) := ⟨⊤, le_top, le_rfl⟩
  have h : T ≤ e.symm Finset.univ := by
    simpa only [e.symm_apply_apply] using e.symm.monotone (Finset.subset_univ (e T))
  exact le_antisymm le_top h

/-- Every nonempty subset corresponds to a strict overgroup of `H`, so the
index of that overgroup is at most half the index of `H`. -/
private theorem twice_index_le {G : Type u} [Group G] [Finite G] {H : Subgroup G}
    {n : ℕ} (e : Set.Icc H ⊤ ≃o Finset (Fin n)) {S : Finset (Fin n)} (hS : S ≠ ∅) :
    2 * (e.symm S : Subgroup G).index ≤ H.index := by
  let K : Subgroup G := e.symm S
  have hHK : H ≤ K := (e.symm S).2.1
  have hnot : ¬ K ≤ H := by
    intro hk
    apply hS
    apply e.symm.injective
    apply Subtype.ext
    exact (le_antisymm hk hHK).trans (coe_empty e).symm
  have hmul := Subgroup.relIndex_mul_index hHK
  have hN : 0 < H.index := Nat.pos_of_ne_zero H.index_ne_zero_of_finite
  have hrel0 : H.relIndex K ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hmul
    omega
  have hrel1 : H.relIndex K ≠ 1 := fun h => hnot (Subgroup.relIndex_eq_one.mp h)
  calc
    2 * K.index ≤ H.relIndex K * K.index := Nat.mul_le_mul_right _ (by omega)
    _ = H.index := hmul

private theorem rank_zero {G : Type u} [Group G] {H : Subgroup G}
    (e : Set.Icc H ⊤ ≃o Finset (Fin 0)) : dualEulerTotient e = 1 := by
  have h : (Finset.univ : Finset (Finset (Fin 0))) = {Finset.univ} := by decide
  have hc : (Finset.univ : Finset (Fin 0)).card = 0 := by decide
  unfold dualEulerTotient
  rw [h, Finset.sum_singleton, coe_univ e, Subgroup.index_top, hc]
  norm_num

private theorem rank_one {G : Type u} [Group G] [Finite G] {H : Subgroup G}
    (e : Set.Icc H ⊤ ≃o Finset (Fin 1)) : 0 < dualEulerTotient e := by
  have h : (Finset.univ : Finset (Finset (Fin 1))) = {∅, Finset.univ} := by decide
  have hu : (Finset.univ : Finset (Fin 1)) ≠ ∅ := by decide
  have hc : (Finset.univ : Finset (Fin 1)).card = 1 := by decide
  have hd : (∅ : Finset (Fin 1)) ∉ ({Finset.univ} : Finset (Finset (Fin 1))) := by decide
  have hN := twice_index_le e hu
  rw [coe_univ e, Subgroup.index_top] at hN
  unfold dualEulerTotient
  rw [h, Finset.sum_insert hd, Finset.sum_singleton, coe_empty e, coe_univ e,
    Subgroup.index_top, Finset.card_empty, hc]
  norm_num
  omega

/-- The two intermediate indices are each at most half the bottom index;
the top term contributes an additional `1`. -/
theorem rank_two_positive : H1 := by
  intro G _ _ H e
  have h : (Finset.univ : Finset (Finset (Fin 2))) =
      {∅, {0}, {1}, Finset.univ} := by decide
  have hd₀ : (∅ : Finset (Fin 2)) ∉ ({ {0}, {1}, Finset.univ} : Finset (Finset (Fin 2))) :=
    by decide
  have hd₁ : ({0} : Finset (Fin 2)) ∉ ({ {1}, Finset.univ} : Finset (Finset (Fin 2))) :=
    by decide
  have hd₂ : ({1} : Finset (Fin 2)) ∉ ({Finset.univ} : Finset (Finset (Fin 2))) := by decide
  have hc : (Finset.univ : Finset (Fin 2)).card = 2 := by decide
  have ha := twice_index_le e (S := {0}) (by decide)
  have hb := twice_index_le e (S := {1}) (by decide)
  unfold dualEulerTotient
  rw [h, Finset.sum_insert hd₀, Finset.sum_insert hd₁, Finset.sum_insert hd₂,
    Finset.sum_singleton, coe_empty e, coe_univ e, Subgroup.index_top,
    Finset.card_empty, Finset.card_singleton, Finset.card_singleton, hc]
  norm_num
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_239974.main := by
  intro h1 h2 G _ _ H n e
  let : Small.{0} G := Small.mk' (Finite.equivFin G)
  let f : G ≃* Shrink.{0} G := Shrink.mulEquiv.symm
  let i := f.mapSubgroup
  let j : Set.Icc H (⊤ : Subgroup G) ≃o Set.Icc (i H) ⊤ :=
    { toFun := fun K => ⟨i K, i.monotone K.2.1, le_top⟩
      invFun := fun K => ⟨i.symm K, by
        simpa only [i.symm_apply_apply] using i.symm.monotone K.2.1, le_top⟩
      left_inv := fun K => Subtype.ext (i.symm_apply_apply K.val)
      right_inv := fun K => Subtype.ext (i.apply_symm_apply K.val)
      map_rel_iff' := by
        intro a b
        exact i.le_iff_le }
  let e' := j.symm.trans e
  -- Moving to the small model preserves every subgroup index in the sum.
  have he : dualEulerTotient e' = dualEulerTotient e := by
    unfold dualEulerTotient
    apply Finset.sum_congr rfl
    intro S _
    change (-1 : ℤ) ^ S.card * ((i (e.symm S : Subgroup G)).index : ℤ) = _
    dsimp only [i, MulEquiv.coe_mapSubgroup]
    rw [Subgroup.index_map_of_bijective (f := f.toMonoidHom) f.bijective]
  rw [← he]
  rcases n with _ | _ | _ | n
  · rw [rank_zero e']
    norm_num
  · exact ne_of_gt (rank_one e')
  · exact ne_of_gt (h1 _ _ e')
  · exact h2 _ _ _ e' (by omega)

end

end OMA.R_mo_239974_R1
