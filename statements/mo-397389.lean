import Mathlib

/-!
Source: https://mathoverflow.net/questions/397389

The proposed replacement `ℤ'(n) = ℤ(n) ⊕ ℤ(n-1)` in Suslin's proof assumes that
`H^(m+p)(Δ̂^m, {Δ̂_i}; ℤ'(n))` vanishes for all sufficiently large `m` at fixed
`p,n`. The obstruction is at `n = 1, p = 0`: for every `m`, the weight-zero
summand `H^m(Δ̂^m, {Δ̂_i}; ℤ(0))` is nonzero. It survives in the cohomology
with coefficients in `ℤ'(1)` because cohomology preserves finite direct sums.

Here `Δ̂^m` is the algebraic simplex over any field, semilocalized at its
vertices, and `Δ̂_i` are its facets. We use the weight-zero cochain presentation
of this group. In Suslin, *On the Grayson Spectral Sequence*, Proposition 1.11,
Remark 1.12, and Lemma 3.4 reduce the calculation to the polyrelative complex of the
constant group ℤ in degree zero. Each proper intersection of facets is a
nonempty irreducible semilocal simplex and contributes one ℤ in the degree
given by the number of facets intersected. The intersection of all `m+1`
facets is empty. Thus degree `m` is indexed by the single omitted facet, and
degree `m-1` by the pair of omitted facets when `m > 0`.

For omitted indices `i < j`, the two incidence coefficients in degree `m`
are `(-1)^(j-1)` at `i` and `(-1)^i` at `j`. Multiplying row `k` by
`(-1)^k` and the column for `i,j` by `(-1)^(i+j-1)` gives the differential
below. For `m = 0` there are no pairs, and the incoming differential is zero.
The cokernel is the top polyrelative cohomology group.
-/

namespace OMA.S_mo_397389

open scoped BigOperators

/-- The two omitted facets at a term of degree `m-1`. -/
abbrev OmittedPair (m : ℕ) := {p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2}

/-- The incoming differential in signed bases for the top two degrees. -/
noncomputable def topDifferential (m : ℕ) :
    (OmittedPair m → ℤ) →ₗ[ℤ] (Fin (m + 1) → ℤ) where
  toFun a := ∑ p : OmittedPair m, a p • (Pi.single p.1.1 1 - Pi.single p.1.2 1)
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.smul_sum, mul_assoc]

/-- Top polyrelative cohomology of the semilocal simplex in weight zero. -/
abbrev WeightZeroTopCohomology (m : ℕ) :=
  (Fin (m + 1) → ℤ) ⧸ LinearMap.range (topDifferential m)

theorem main : ∀ m : ℕ, Nontrivial (WeightZeroTopCohomology m) := by
  sorry

end OMA.S_mo_397389
