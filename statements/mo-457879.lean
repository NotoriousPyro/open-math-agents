import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.KrullDimension

/-!
# Parabolic Springer Fibers Need Not Be Equidimensional (`mo-457879`)

We formalize Spaltenstein's counterexample in type `D₄` (`G = SO₈(ℂ)`):
for the isotropic partial flag variety `G / P = OFl(2, 3; 8)` (stabilizer of a flag
`0 ⊂ F₂ ⊂ F₃ ⊂ F₃⊥ ⊂ F₂⊥ ⊂ ℂ⁸`), the parabolic Springer map `μ : T*(G/P) → so₈(ℂ)`
is a resolution of singularities of the closure of the Richardson nilpotent orbit
`O_[5,3]` (specifically, `μ` restricts to a bijection over `O_[5,3]`).

For the nilpotent element `x ∈ O_[3,2,2,1] ⊂ cl(O_[5,3])`, the parabolic Springer
fiber `P_x = μ⁻¹(x)` (endowed with the canonical Plücker Zariski topology) is
connected, decomposes into exactly two irreducible components `X₃` and `Y₂`, and
satisfies `topologicalKrullDim X₃ = 3` and `topologicalKrullDim Y₂ = 2`.
-/

namespace OMA.S_mo_457879

/-- The nondegenerate anti-diagonal symmetric bilinear form on `ℂ⁸`. -/
def symForm (u v : Fin 8 → ℂ) : ℂ :=
  ∑ i : Fin 8, u i * v i.rev

/-- The orthogonal complement of a subspace of `ℂ⁸` with respect to `symForm`. -/
def ortho (W : Submodule ℂ (Fin 8 → ℂ)) : Submodule ℂ (Fin 8 → ℂ) where
  carrier := { v : Fin 8 → ℂ | ∀ u ∈ W, symForm u v = 0 }
  add_mem' {v₁ v₂} hv₁ hv₂ u hu := by
    have h1 : symForm u v₁ = 0 := hv₁ u hu
    have h2 : symForm u v₂ = 0 := hv₂ u hu
    change ∑ i : Fin 8, u i * (v₁ i.rev + v₂ i.rev) = 0
    simp only [mul_add, Finset.sum_add_distrib]
    exact by
      change symForm u v₁ + symForm u v₂ = 0
      rw [h1, h2, add_zero]
  zero_mem' u _ := by
    change ∑ i : Fin 8, u i * (0 : ℂ) = 0
    simp only [mul_zero, Finset.sum_const_zero]
  smul_mem' c {v} hv u hu := by
    have h1 : symForm u v = 0 := hv u hu
    change ∑ i : Fin 8, u i * (c * v i.rev) = 0
    calc ∑ i : Fin 8, u i * (c * v i.rev)
        = c * symForm u v := by
            simp only [symForm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
      _ = 0 := by rw [h1, mul_zero]

/-- Membership in the orthogonal Lie algebra `so₈(ℂ)`. -/
def IsSo8 (M : Matrix (Fin 8) (Fin 8) ℂ) : Prop :=
  ∀ u v : Fin 8 → ℂ, symForm (M.mulVec u) v + symForm u (M.mulVec v) = 0

/-- The isotropic partial flag variety `OFl(2, 3; 8) ≅ SO₈(ℂ) / P_{2,3}`. -/
def OFl23 : Type :=
  { p : Submodule ℂ (Fin 8 → ℂ) × Submodule ℂ (Fin 8 → ℂ) //
    Module.finrank ℂ p.1 = 2 ∧
    Module.finrank ℂ p.2 = 3 ∧
    p.1 ≤ p.2 ∧
    ∀ u ∈ p.2, ∀ v ∈ p.2, symForm u v = 0 }

/-- Nilradical condition for `M ∈ so₈(ℂ)` relative to the isotropic flag `p = (F₂, F₃)`. -/
def InNilradical (p : OFl23) (M : Matrix (Fin 8) (Fin 8) ℂ) : Prop :=
  IsSo8 M ∧
  (∀ v ∈ p.1.1, M.mulVec v = 0) ∧
  (∀ v ∈ p.1.2, M.mulVec v ∈ p.1.1) ∧
  (∀ v ∈ ortho p.1.2, M.mulVec v ∈ p.1.2)

/-- The cotangent bundle `T*(G / P)` of `OFl(2, 3; 8)`. -/
def CotangentOFl23 : Type :=
  { q : OFl23 × Matrix (Fin 8) (Fin 8) ℂ // InNilradical q.1 q.2 }

/-- The parabolic Springer map `μ : T*(G / P) → so₈(ℂ)`. -/
def springerMap (q : CotangentOFl23) : Matrix (Fin 8) (Fin 8) ℂ :=
  q.1.2

/-- The Richardson nilpotent orbit `O_[5,3] ⊂ so₈(ℂ)` of `P_{2,3}`. -/
def RichardsonOrbit : Set (Matrix (Fin 8) (Fin 8) ℂ) :=
  { M | IsSo8 M ∧ M ^ 5 = 0 ∧
    M.rank = 6 ∧ (M ^ 2).rank = 4 ∧ (M ^ 3).rank = 2 ∧ (M ^ 4).rank = 1 }

/-- Spaltenstein's nilpotent element `x ∈ O_[3,2,2,1] ⊂ cl(O_[5,3])`. -/
def spaltensteinX : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 1 => 1
    | 6, 7 => -1
    | 2, 3 => 1
    | 2, 4 => 1
    | 3, 5 => -1
    | 4, 5 => -1
    | _, _ => 0

/-- Indexing type for Plücker coordinates on `Gr(2, ℂ⁸) × Gr(3, ℂ⁸)`. -/
abbrev PluckerVar : Type :=
  (Fin 8 × Fin 8) ⊕ (Fin 8 × Fin 8 × Fin 8)

/-- The `2 × 2` Plücker minors of a pair of vectors in `ℂ⁸`. -/
def plucker2 (u v : Fin 8 → ℂ) : Fin 8 × Fin 8 → ℂ :=
  fun ij => u ij.1 * v ij.2 - u ij.2 * v ij.1

/-- The `3 × 3` Plücker minors of a triple of vectors in `ℂ⁸`. -/
def plucker3 (u v w : Fin 8 → ℂ) : Fin 8 × Fin 8 × Fin 8 → ℂ :=
  fun ijk =>
    u ijk.1 * (v ijk.2.1 * w ijk.2.2 - v ijk.2.2 * w ijk.2.1) -
    u ijk.2.1 * (v ijk.1 * w ijk.2.2 - v ijk.2.2 * w ijk.1) +
    u ijk.2.2 * (v ijk.1 * w ijk.2.1 - v ijk.2.1 * w ijk.1)

/-- Bihomogeneity of bidegree `(d₁, d₂)` in the Plücker coordinates. -/
def IsBihomogeneous (d₁ d₂ : ℕ) (P : MvPolynomial PluckerVar ℂ) : Prop :=
  ∀ (c₁ c₂ : ℂ) (x : PluckerVar → ℂ),
    MvPolynomial.eval
      (Sum.elim (fun ij => c₁ * x (Sum.inl ij)) (fun ijk => c₂ * x (Sum.inr ijk))) P =
    c₁ ^ d₁ * c₂ ^ d₂ * MvPolynomial.eval x P

/-- Plücker coordinates of an isotropic flag `p = (F₂, F₃) ∈ OFl(2, 3; 8)`. -/
noncomputable def pluckerOf (p : OFl23) : PluckerVar → ℂ :=
  let b₂ := Module.finBasisOfFinrankEq ℂ p.1.1 p.2.1
  let b₃ := Module.finBasisOfFinrankEq ℂ p.1.2 p.2.2.1
  Sum.elim
    (plucker2 (b₂ 0).1 (b₂ 1).1)
    (plucker3 (b₃ 0).1 (b₃ 1).1 (b₃ 2).1)

/-- The canonical Plücker Zariski topology on `OFl(2, 3; 8)`. -/
noncomputable instance : TopologicalSpace OFl23 :=
  TopologicalSpace.generateFrom
    { U : Set OFl23 | ∃ (P : MvPolynomial PluckerVar ℂ) (d₁ d₂ : ℕ),
        IsBihomogeneous d₁ d₂ P ∧
        U = { p : OFl23 | MvPolynomial.eval (pluckerOf p) P ≠ 0 } }

/-- The parabolic Springer fiber `P_x = μ⁻¹(x) ⊆ OFl(2, 3; 8)` with its subspace Zariski topology. -/
def parabolicSpringerFiber : Type :=
  { p : OFl23 // p ∈ (fun q : CotangentOFl23 => q.1.1) '' (springerMap ⁻¹' {spaltensteinX}) }

noncomputable instance : TopologicalSpace parabolicSpringerFiber :=
  instTopologicalSpaceSubtype

/-- The `3`-dimensional irreducible component `X₃ = {(F₂, F₃) ∈ P_x | e₂ ∈ F₂}`. -/
def componentX3 : Set parabolicSpringerFiber :=
  { p | Pi.single (2 : Fin 8) (1 : ℂ) ∈ p.1.1.1 }

/-- The `2`-dimensional irreducible component `Y₂ = {(F₂, F₃) ∈ P_x | F₃ = span(e₀, e₂, e₆)}`. -/
def componentY2 : Set parabolicSpringerFiber :=
  { p | p.1.1.2 = Submodule.span ℂ
      ({Pi.single (0 : Fin 8) (1 : ℂ), Pi.single 2 1, Pi.single 6 1} : Set (Fin 8 → ℂ)) }

/-- Main theorem: in `SO₈(ℂ)` with parabolic `P_{2,3}`, `μ : T*(G/P) → cl(O_[5,3])` is a
birational resolution of singularities (bijective over `O_[5,3]`), `x ∈ cl(O_[5,3])` is
nilpotent of Jordan type `(3, 2, 2, 1)`, and the parabolic Springer fiber `P_x = μ⁻¹(x)` is
connected with exactly two irreducible components `X₃` and `Y₂` of unequal dimensions `3` and `2`. -/
theorem main :
    RichardsonOrbit.Nonempty ∧
    Function.Bijective (fun q : springerMap ⁻¹' RichardsonOrbit =>
      (⟨springerMap q.1, q.2⟩ : RichardsonOrbit)) ∧
    (IsSo8 spaltensteinX ∧ spaltensteinX ^ 3 = 0 ∧
      spaltensteinX.rank = 4 ∧ (spaltensteinX ^ 2).rank = 1) ∧
    (∃ y : ℂ → Matrix (Fin 8) (Fin 8) ℂ,
      (∀ i j, ∃ a b : ℂ, ∀ t : ℂ, y t i j = a + b * t) ∧
      y 0 = spaltensteinX ∧
      ∀ t : ℂ, t ≠ 0 → y t ∈ RichardsonOrbit) ∧
    ConnectedSpace parabolicSpringerFiber ∧
    irreducibleComponents parabolicSpringerFiber = {componentX3, componentY2} ∧
    topologicalKrullDim componentX3 = 3 ∧
    topologicalKrullDim componentY2 = 2 := by
  sorry

end OMA.S_mo_457879
