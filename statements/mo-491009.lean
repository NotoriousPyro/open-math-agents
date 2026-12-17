import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Quotient.Basic

namespace OMA.S_mo_491009

/-- The `𝔽₂`-subspace of even-cardinality subsets of the `2g + 2` Weierstrass points
of a smooth projective hyperelliptic curve of genus `g` in characteristic `≠ 2`. -/
def evenSubmodule (g : ℕ) : Submodule (ZMod 2) (Fin (2 * g + 2) → ZMod 2) where
  carrier := {v | ∑ i : Fin (2 * g + 2), v i = 0}
  add_mem' := fun {a b} ha hb => by
    change ∑ i : Fin (2 * g + 2), (a i + b i) = 0
    rw [Finset.sum_add_distrib, show ∑ i, a i = 0 from ha, show ∑ i, b i = 0 from hb, add_zero]
  zero_mem' := by simp
  smul_mem' := fun c _ hv => by
    change ∑ i : Fin (2 * g + 2), c * _ = 0
    rw [← Finset.mul_sum]
    change c * (∑ i : Fin (2 * g + 2), _) = 0
    rw [hv, mul_zero]

/-- The all-ones vector `(1, ..., 1)` in `evenSubmodule g`, representing the principal
divisor `div(y)` supported on all `2g + 2` Weierstrass points. -/
def allOnesVec (g : ℕ) : evenSubmodule g :=
  ⟨fun _ => 1, by
    change (∑ _ : Fin (2 * g + 2), (1 : ZMod 2)) = 0
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h : (2 * g + 2 : ℕ) = 2 * (g + 1) := by omega
    rw [h, Nat.cast_mul, Nat.cast_ofNat]
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_mul]⟩

/-- The `2`-torsion subgroup `J(C)[2]` of the Jacobian of a genus-`g` hyperelliptic curve,
realized as the quotient of even-weight Weierstrass subsets by the all-ones vector. -/
abbrev J2 (g : ℕ) : Type :=
  evenSubmodule g ⧸ Submodule.span (ZMod 2) {allOnesVec g}

/-- The `2`-torsion divisor class `[c_i - c_j] ∈ J(C)[2]` associated to two Weierstrass
points `c_i, c_j`. -/
def ePair (g : ℕ) (i j : Fin (2 * g + 2)) : J2 g :=
  Submodule.Quotient.mk
    ⟨(Pi.single i (1 : ZMod 2) : Fin (2 * g + 2) → ZMod 2) + Pi.single j 1, by
      change (∑ k : Fin (2 * g + 2),
        ((Pi.single i (1 : ZMod 2) : Fin (2 * g + 2) → ZMod 2) k +
         (Pi.single j (1 : ZMod 2) : Fin (2 * g + 2) → ZMod 2) k)) = 0
      simp only [Finset.sum_add_distrib, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      decide⟩

/-- The additive `𝔽₂`-valued Weil pairing `⟨[S], [T]⟩ = |S ∩ T| mod 2` on `J(C)[2]`,
descending from the standard dot product on `evenSubmodule g`. -/
def weilForm (g : ℕ) : LinearMap.BilinForm (ZMod 2) (J2 g) :=
  Submodule.liftQ (Submodule.span (ZMod 2) {allOnesVec g})
    { toFun := fun u =>
        Submodule.liftQ (Submodule.span (ZMod 2) {allOnesVec g})
          { toFun := fun w => ∑ i : Fin (2 * g + 2), u.1 i * w.1 i
            map_add' := fun w₁ w₂ => by
              simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun c w => by
              simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              ring }
          (by
            intro w hw
            rw [Submodule.mem_span_singleton] at hw
            obtain ⟨c, rfl⟩ := hw
            change ∑ i : Fin (2 * g + 2), u.1 i * (c * 1) = 0
            have hsum : (∑ i : Fin (2 * g + 2), u.1 i * (c * 1)) =
                (∑ i : Fin (2 * g + 2), u.1 i) * c := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
            rw [hsum, u.2, zero_mul])
      map_add' := fun u₁ u₂ => by
        ext w
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        ext w
        simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
          LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, SetLike.val_smul, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring }
    (by
      intro u hu
      rw [Submodule.mem_span_singleton] at hu
      obtain ⟨c, rfl⟩ := hu
      ext w
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
      change ∑ i : Fin (2 * g + 2), (c * 1) * w.1 i = 0
      have hsum : (∑ i : Fin (2 * g + 2), (c * 1) * w.1 i) =
          c * ∑ i : Fin (2 * g + 2), w.1 i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hsum, w.2, mul_zero])

/-- The multiplicative Weil pairing `e₂ : J(C)[2] × J(C)[2] → {±1} ⊆ Kˣ` in any field `K`
of characteristic `≠ 2` (in particular over `overline{𝔽_p}` for `p > 2`). -/
noncomputable def weilPairingK (K : Type*) [Field K] (g : ℕ) (x y : J2 g) : K :=
  if weilForm g x y = 0 then 1 else -1

/-- The rational function `(x - c_i) / (x - c_j)` on `y² = f(x)` whose divisor is
`2(c_i - c_j)`. -/
noncomputable def weierstrassRat {K : Type*} [Field K] {g : ℕ}
    (c : Fin (2 * g + 2) → K) (i j : Fin (2 * g + 2)) (x : K) : K :=
  (x - c i) / (x - c j)

/-- Explicit formula and algebraic verification of the `2`-torsion Weil pairing on a smooth
hyperelliptic curve `y² = f(x)` of genus `g` over any field `K` of characteristic `≠ 2`
(including `overline{𝔽_p}` for `p > 2`), answering MO-491009:
1. `J(C)[2]` has `𝔽₂`-dimension `2g`.
2. The additive Weil pairing `weilForm g` is alternating, non-degenerate, and satisfies
   `weilForm g [c_i - c_j] [c_k - c_l] = |{i, j} ∩ {k, l}| mod 2` for `i ≠ j` and `k ≠ l`.
3. Over every field `K` with `(2 : K) ≠ 0`, `weilPairingK K g` is bimultiplicative,
   alternating, non-degenerate, and satisfies the exact 3-case formula
   `e₂(c_i - c_j, c_k - c_l) = (-1)^{|{i, j} ∩ {k, l}|}`.
4. Direct Weil-reciprocity / Mumford rational-function derivation: for any pairwise distinct
   roots `c : Fin (2g + 2) → K`, the rational-function ratios defining `e₂(c_i - c_j, c_k - c_l)`
   evaluate unconditionally in `K` to `+1` on disjoint pairs and `-1` on pairs sharing one
   Weierstrass point, matching `weilPairingK K g`. -/
theorem main :
    (∀ g : ℕ, Module.finrank (ZMod 2) (J2 g) = 2 * g) ∧
    (∀ g : ℕ,
      (∀ x : J2 g, weilForm g x x = 0) ∧
      (∀ x : J2 g, (∀ y : J2 g, weilForm g x y = 0) → x = 0) ∧
      (∀ i j k l : Fin (2 * g + 2), i ≠ j → k ≠ l →
        weilForm g (ePair g i j) (ePair g k l) =
          ((({i, j} : Finset (Fin (2 * g + 2))) ∩ {k, l}).card : ZMod 2))) ∧
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 → ∀ g : ℕ,
      (∀ x y z : J2 g, weilPairingK K g (x + y) z = weilPairingK K g x z * weilPairingK K g y z) ∧
      (∀ x y z : J2 g, weilPairingK K g x (y + z) = weilPairingK K g x y * weilPairingK K g x z) ∧
      (∀ x : J2 g, weilPairingK K g x x = 1) ∧
      (∀ x : J2 g, (∀ y : J2 g, weilPairingK K g x y = 1) → x = 0) ∧
      (∀ i j k l : Fin (2 * g + 2), i ≠ j → k ≠ l →
        weilPairingK K g (ePair g i j) (ePair g k l) =
          (-1 : K) ^ (({i, j} : Finset (Fin (2 * g + 2))) ∩ {k, l}).card)) ∧
    (∀ (K : Type) [Field K] (g : ℕ) (c : Fin (2 * g + 2) → K),
      Function.Injective c →
      (∀ i j k l : Fin (2 * g + 2),
        i ≠ j → k ≠ l → Disjoint ({i, j} : Finset (Fin (2 * g + 2))) {k, l} →
        (weierstrassRat c i j (c k) / weierstrassRat c i j (c l)) /
          (weierstrassRat c k l (c i) / weierstrassRat c k l (c j)) =
          weilPairingK K g (ePair g i j) (ePair g k l)) ∧
      (∀ i j l : Fin (2 * g + 2),
        i ≠ j → i ≠ l → j ≠ l →
        ((c i - c l) / (c i - c j)) /
          ((weierstrassRat c i l (c j))⁻¹ * weierstrassRat c i j (c l)) =
          weilPairingK K g (ePair g i j) (ePair g i l))) := by
  sorry

end OMA.S_mo_491009
