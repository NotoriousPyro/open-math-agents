import Mathlib.Algebra.Field.Subfield.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# MathOverflow 451211: General construction of ramified covering with deck group `S_n`

Given a base variety and an effective divisor `D`, cyclic covers (`G = ℤ/nℤ`) are constructed by
taking an `n`-th root of a section defining `D` (`T^n - s = 0`). The question asks for an algebraic
construction of a ramified covering along an effective divisor `D` with deck transformation group
`G = S_n`.

This is achieved universally by the Vieta covering morphism
`π : 𝔸^n_k → 𝔸^n_k / S_n ≅ 𝔸^n_k`, given on coordinate rings by the elementary symmetric
polynomial homomorphism `vietaHom n k : k[c_1, ..., c_n] → k[x_1, ..., x_n]`, `c_i ↦ e_i(x)`.
The discriminant `Δ_n = ∏_{i < j} (x_i - x_j)^2` is `S_n`-invariant, hence descends to a nonzero
polynomial `Δ` in the base coordinate ring defining the effective branch divisor `D = V(Δ)`.
Fibers of `π` are precisely `S_n`-orbits, the covering is unramified (free `S_n`-action) precisely
outside `D = V(Δ)`, and on function fields `K = L^{S_n} ⊂ L = Frac(k[x_1, ..., x_n])` the deck
(Galois) group is isomorphic to `S_n` of degree `n!`.
-/

namespace OMA.S_mo_451211

/-- The Vieta covering homomorphism `k[c_1, ..., c_n] →ₐ[k] k[x_1, ..., x_n]` sending `c_i` to the
`(i + 1)`-th elementary symmetric polynomial `e_{i+1}(x_1, ..., x_n)`. -/
noncomputable def vietaHom (n : ℕ) (k : Type) [Field k] :
    MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  (MvPolynomial.symmetricSubalgebra (Fin n) k).val.comp
    (MvPolynomial.esymmAlgHom (Fin n) k n)

/-- The geometric Vieta covering map on `k`-points `k^n → k^n` sending an ordered `n`-tuple of
roots to the `n`-tuple of elementary symmetric polynomial values. -/
noncomputable def vietaMap (n : ℕ) (k : Type) [Field k] (a : Fin n → k) : Fin n → k :=
  fun i => MvPolynomial.eval a (MvPolynomial.esymm (Fin n) k (i.1 + 1))

/-- The discriminant polynomial `∏_{i < j} (X_i - X_j)^2` in `k[x_1, ..., x_n]`. -/
noncomputable def discriminantPoly (n : ℕ) (k : Type) [Field k] : MvPolynomial (Fin n) k :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
    (MvPolynomial.X p.1 - MvPolynomial.X p.2) ^ 2

theorem main :
    ∀ (n : ℕ) (k : Type) [Field k],
      Function.Injective (vietaHom n k) ∧
      (AlgHom.range (vietaHom n k) = MvPolynomial.symmetricSubalgebra (Fin n) k) ∧
      (∃ Δ : MvPolynomial (Fin n) k,
        Δ ≠ 0 ∧
        vietaHom n k Δ = discriminantPoly n k ∧
        (∀ a b : Fin n → k,
          vietaMap n k b = vietaMap n k a ↔ ∃ σ : Equiv.Perm (Fin n), b = a ∘ σ) ∧
        (∀ a : Fin n → k,
          MvPolynomial.eval (vietaMap n k a) Δ ≠ 0 ↔
            ∀ σ : Equiv.Perm (Fin n), a ∘ σ = a → σ = 1)) ∧
      (∃ K : Subfield (FractionRing (MvPolynomial (Fin n) k)),
        (∀ p : MvPolynomial (Fin n) k,
          algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k)) p ∈ K ↔
            p ∈ AlgHom.range (vietaHom n k)) ∧
        Module.finrank K (FractionRing (MvPolynomial (Fin n) k)) = Nat.factorial n ∧
        Nonempty (Equiv.Perm (Fin n) ≃*
          (FractionRing (MvPolynomial (Fin n) k) ≃ₐ[K]
            FractionRing (MvPolynomial (Fin n) k)))) := by
  sorry

end OMA.S_mo_451211
