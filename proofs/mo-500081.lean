import OMAStatements.S_mo_500081
import Mathlib

namespace MixedProof
open OMA.S_mo_500081 Polynomial

private theorem stage_iff {S : Type} [CommRing S] (I : Ideal S) (f : S) :
    IsSMulRegular (S ⧸ (I • (⊤ : Submodule S S))) f ↔ elimination I f = ⊥ := by
  let B := S ⧸ I
  let a : B := Ideal.Quotient.mk I f
  let p : Polynomial B := C a * X - 1
  let D := AdjoinRoot p
  let : IsLocalization.Away a D := IsLocalization.adjoin_inv a
  have mem_iff (z : B) : z ∈ elimination I f ↔ algebraMap B D z = 0 := by
    change C z ∈ Ideal.span {p} ↔ AdjoinRoot.mk p (C z) = 0
    rw [Ideal.mem_span_singleton, AdjoinRoot.mk_eq_zero]
  have ht : I • (⊤ : Submodule S S) = I := by
    change I • (⊤ : Ideal S) = I
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  rw [ht, isSMulRegular_iff_right_eq_zero_of_smul]
  change (∀ z : B, a * z = 0 → z = 0) ↔ _
  constructor
  · intro h
    apply le_antisymm _ bot_le
    intro z hz
    change z = 0
    have hp : Submonoid.powers a ≤ nonZeroDivisors B :=
      Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_left.mpr h)
    exact (IsLocalization.to_map_eq_zero_iff D hp).mp ((mem_iff z).mp hz)
  · intro h z hz
    have hm : algebraMap B D z = 0 :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers a) D z).mpr
        ⟨⟨a, Submonoid.mem_powers a⟩, hz⟩
    have hmem := (mem_iff z).mpr hm
    rwa [h, Ideal.mem_bot] at hmem

private theorem mixed_constant_zero {R : Type} [CommRing R] {n : ℕ}
    (A : Fin n → Matrix (Fin n) (Fin n) R) (i : Fin n) :
    MvPolynomial.constantCoeff (mixed A i) = 0 := by
  classical
  unfold mixed
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro t ht
  have hcard := (Finset.mem_powersetCard.mp ht).2
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
  rw [map_prod]
  apply Finset.prod_eq_zero hj
  simp

private theorem mixed_regular_criterion {R : Type} [CommRing R] [Nontrivial R]
    {n : ℕ} (A : Fin n → Matrix (Fin n) (Fin n) R) :
    let F := List.ofFn (mixed A)
    RingTheory.Sequence.IsRegular (Poly R n) F ↔
      ∀ (i : ℕ) (h : i < F.length), elimination (Ideal.ofList (F.take i)) F[i] = ⊥ := by
  let F := List.ofFn (mixed A)
  change RingTheory.Sequence.IsRegular (Poly R n) F ↔ _
  have hker : Ideal.ofList F ≤
      RingHom.ker (MvPolynomial.constantCoeff : Poly R n →+* R) := by
    apply Ideal.span_le.mpr
    intro p hp
    change p ∈ List.ofFn (mixed A) at hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact mixed_constant_zero A i
  have hproper : Ideal.ofList F ≠ ⊤ :=
    ne_top_of_le_ne_top (RingHom.ker_ne_top _) hker
  constructor
  · intro h i hi
    exact (stage_iff (Ideal.ofList (F.take i)) F[i]).mp (h.regular_mod_prev i hi)
  · intro h
    refine ⟨⟨fun i hi => (stage_iff (Ideal.ofList (F.take i)) F[i]).mpr (h i hi)⟩, ?_⟩
    change (⊤ : Ideal (Poly R n)) ≠ Ideal.ofList F • ⊤
    rwa [Ideal.smul_eq_mul, Ideal.mul_top, ne_comm]

end MixedProof

/-! A dimension-four example separating regularity over ℚ from regularity over ℤ.
The characteristic-zero fiber consists of the origin. A nonzero integral class
annihilated by the fourth form proves failure of regularity directly. -/

theorem OMA.solution : type_of% @OMA.S_mo_500081.main :=
  fun _ _ _ _ A => MixedProof.mixed_regular_criterion A
