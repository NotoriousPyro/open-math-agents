import OMAReductions.R_mo_350802_R1

/-! This proof of Kahn–Kalai–Linial on the Boolean cube uses the 19 Atlas modules
named below, from facebookresearch/atlas-lean at 55a85522cae8026c3cc59509d74b845b48ffda5f. Those files are
Copyright (c) Meta Platforms, Inc. and affiliates, licensed under the Apache
License, Version 2.0. Their source and license are available at https://github.com/facebookresearch/atlas-lean/tree/55a85522cae8026c3cc59509d74b845b48ffda5f.
The code is adapted to Lean 4.33.1, with a new equivalence to the finite
family predicates of this step. The analytic input is the hypercontractive
proof of J. Kahn, G. Kalai and N. Linial, “The influence of variables on
Boolean functions” (FOCS 1988). -/

/-! Original Atlas module `MathlibExt.Analysis.Fourier.BooleanCube`. -/
section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-!
# Fourier coefficients on the Boolean cube

The cube is represented by `Fin n → Bool`, with `true` representing `1` and
`false` representing `-1`. Fourier coefficients use the uniform probability measure.

The `FinsetFourier` section adds the `Finset`-indexed form of the same
transform (`fourierChar`/`fourierCoeff` over `E.powerset`), with bridges
(`fourierChar_eq_cubeChi`, `fourierCoeff_eq_boolFourierCoeff`) identifying
it with the canonical `Fin n` API after reindexing. The generic Fourier
laws for this transform — inversion (`fourier_inversion`) and Plancherel
(`fourier_plancherel`) — also live here, so callers needing only the
Fourier API do not import the KKL development.

These definitions are extracted, with their meanings unchanged, from
`OpenConjectures.ComputerScience.InversePolynomialInfluenceThreshold.Statement`,
originally formalized from the MFO-RIMS Tandem Workshop report, Oberwolfach Reports
(2025), DOI 10.4171/owr/2025/9, source record `OWR-14299088-012`.
-/


namespace BooleanCube

open scoped BigOperators

/-- **Boolean cube.** For $n \in \mathbb{N}$, the Boolean cube of dimension $n$ is the set of
functions $x : \{0, \dots, n-1\} \to \{\mathrm{true}, \mathrm{false}\}$. It represents
$\{-1, 1\}^n$, with true standing for $1$ and false for $-1$. -/
abbrev BoolCube (n : ℕ) : Type := Fin n → Bool

/-- **Sign of a Boolean coordinate.** The sign of a Boolean value $b$ is the real number
$\sigma(b)$ given by $\sigma(\text{true}) = 1$ and $\sigma(\text{false}) = -1$. -/
def cubeVal : Bool → ℝ
  | true => 1
  | false => -1

/-- **Fourier character on the Boolean cube.** For a set $S$ of coordinates among $n$, the Fourier
character $\chi_S$ is the real-valued function on the Boolean cube in $n$ coordinates given by
$\chi_S(x) = \prod_{i \in S} \sigma(x_i)$, where $\sigma$ is the sign of a coordinate:
$\sigma(\text{true}) = 1$ and $\sigma(\text{false}) = -1$. -/
def cubeChi (n : ℕ) (S : Finset (Fin n)) (x : BoolCube n) : ℝ :=
  ∏ i ∈ S, cubeVal (x i)

/-- **Fourier coefficient on the Boolean cube.** For $n \in \mathbb{N}$, a function
$f : \{-1, 1\}^n \to \mathbb{R}$ and a set $S \subseteq \{0, \dots, n-1\}$, the normalized Fourier
coefficient of $f$ at $S$ is
$\hat f(S) = \frac{1}{|\{-1, 1\}^n|} \sum_{x \in \{-1, 1\}^n} f(x) \chi_S(x)$, where
$\chi_S(x) = \prod_{i \in S} x_i$. That is, $\hat f(S)$ is the uniform expectation of $f \chi_S$. -/
noncomputable def boolFourierCoeff (n : ℕ) (f : BoolCube n → ℝ)
    (S : Finset (Fin n)) : ℝ :=
  (∑ x : BoolCube n, f x * cubeChi n S x) / (Fintype.card (BoolCube n) : ℝ)

/-- **Fourier degree at most $d$.** A real-valued function $f$ on the Boolean cube of dimension
$n$ has Fourier degree at most a natural number $d$ when its Fourier coefficient $\hat f(S)$
vanishes for every set $S$ of coordinates with $|S| > d$.

This is the degree of the multilinear polynomial representing the function on the cube. -/
def MultilinearDegreeLE (n : ℕ) (f : BoolCube n → ℝ) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), d < S.card → boolFourierCoeff n f S = 0

/-- **Sign of true.** The sign $\sigma(\text{true})$ of the Boolean value true equals $1$. -/
@[simp] theorem cubeVal_true : cubeVal true = 1 := rfl

/-- **Sign of false.** The sign $\sigma(\text{false})$ of the Boolean value false equals $-1$. -/
@[simp] theorem cubeVal_false : cubeVal false = -1 := rfl

/-- **Coordinate signs square to one.** For every Boolean value $b$, its sign $\sigma(b)$ satisfies
$\sigma(b) \cdot \sigma(b) = 1$. -/
@[simp] theorem cubeVal_mul_self (b : Bool) : cubeVal b * cubeVal b = 1 := by
  cases b <;> simp

/-- **The empty Fourier character is constant one.** For every $n$ and every point $x$ of the
Boolean cube in $n$ coordinates, the Fourier character $\chi_\emptyset$ of the empty set of
coordinates satisfies $\chi_\emptyset(x) = 1$. -/
@[simp] theorem cubeChi_empty (n : ℕ) (x : BoolCube n) : cubeChi n ∅ x = 1 := by
  simp [cubeChi]

/-- **Singleton Fourier characters are coordinate signs.** For every $n$, every coordinate $i$ and
every point $x$ of the Boolean cube in $n$ coordinates, the Fourier character $\chi_{\{i\}}$ of
the singleton $\{i\}$ satisfies $\chi_{\{i\}}(x) = \sigma(x_i)$, where $\sigma$ is the sign of a
coordinate: $\sigma(\text{true}) = 1$ and $\sigma(\text{false}) = -1$. -/
@[simp] theorem cubeChi_singleton (n : ℕ) (i : Fin n) (x : BoolCube n) :
    cubeChi n {i} x = cubeVal (x i) := by
  simp [cubeChi]

/-- **Fourier characters square to one.** For every $n$, every set $S$ of the $n$ coordinates and
every point $x$ of the Boolean cube in $n$ coordinates, the Fourier character $\chi_S$ satisfies
$\chi_S(x) \cdot \chi_S(x) = 1$. -/
@[simp] theorem cubeChi_mul_self (n : ℕ) (S : Finset (Fin n)) (x : BoolCube n) :
    cubeChi n S x * cubeChi n S x = 1 := by
  simp only [cubeChi, ← Finset.prod_mul_distrib, cubeVal_mul_self, Finset.prod_const_one]

/-- **The empty Fourier coefficient is the mean.** For every $n \in \mathbb{N}$ and every function
$f : \{-1, 1\}^n \to \mathbb{R}$, the normalized Fourier coefficient of $f$ at the empty set is the
uniform mean of $f$: $\hat f(\emptyset) = \frac{1}{|\{-1, 1\}^n|} \sum_{x \in \{-1, 1\}^n} f(x)$. -/
theorem boolFourierCoeff_empty (n : ℕ) (f : BoolCube n → ℝ) :
    boolFourierCoeff n f ∅ = (∑ x : BoolCube n, f x) / (Fintype.card (BoolCube n) : ℝ) := by
  simp [boolFourierCoeff]

/-- **Fourier coefficients of the zero function.** For every $n \in \mathbb{N}$ and every
$S \subseteq \{0, \dots, n-1\}$, the normalized Fourier coefficient at $S$ of the identically zero
function on $\{-1, 1\}^n$ is $0$. -/
@[simp] theorem boolFourierCoeff_zero (n : ℕ) (S : Finset (Fin n)) :
    boolFourierCoeff n (fun _ => 0) S = 0 := by
  simp [boolFourierCoeff]

/-- **A character's own Fourier coefficient.** For every $n \in \mathbb{N}$ and every
$S \subseteq \{0, \dots, n-1\}$, the normalized Fourier coefficient at $S$ of the character
$\chi_S(x) = \prod_{i \in S} x_i$ on $\{-1, 1\}^n$ equals $1$, that is,
$\widehat{\chi_S}(S) = 1$. -/
@[simp] theorem boolFourierCoeff_cubeChi_self (n : ℕ) (S : Finset (Fin n)) :
    boolFourierCoeff n (cubeChi n S) S = 1 := by
  simp [boolFourierCoeff, Fintype.card_ne_zero]

/-- **Empty Fourier coefficient of a constant function.** For every $n \in \mathbb{N}$ and every
real $c$, the normalized Fourier coefficient at the empty set of the constant function
$x \mapsto c$ on the Boolean cube $\{-1, 1\}^n$ equals $c$. This includes dimension $n = 0$. -/
@[simp] theorem boolFourierCoeff_const_empty (n : ℕ) (c : ℝ) :
    boolFourierCoeff n (fun _ => c) ∅ = c := by
  simp [boolFourierCoeff, Fintype.card_ne_zero]

/-- **The zero function satisfies every Fourier degree bound.** For all natural numbers $n$ and
$d$, the zero function on the Boolean cube of dimension $n$ has Fourier degree at most $d$. -/
@[simp] theorem multilinearDegreeLE_zero (n d : ℕ) :
    MultilinearDegreeLE n (fun _ => 0) d := by
  intro S _
  simp

/-- **Fourier degree bounds are monotone.** Let $f$ be a real-valued function on the Boolean
cube of dimension $n$, and let $d \le e$ be natural numbers. If $f$ has Fourier degree at most
$d$, then $f$ has Fourier degree at most $e$. -/
theorem MultilinearDegreeLE.mono {n d e : ℕ} {f : BoolCube n → ℝ}
    (h : MultilinearDegreeLE n f d) (hde : d ≤ e) : MultilinearDegreeLE n f e := by
  intro S hS
  exact h S (lt_of_le_of_lt hde hS)

/-- **Fourier degree is at most the dimension.** Let $f$ be a real-valued function on the
Boolean cube of dimension $n$, and let $d \ge n$ be a natural number. Then $f$ has Fourier
degree at most $d$. -/
theorem multilinearDegreeLE_of_dimension_le {n d : ℕ} (f : BoolCube n → ℝ)
    (hnd : n ≤ d) : MultilinearDegreeLE n f d := by
  intro S hS
  have hcard : S.card ≤ n := by
    simpa using Finset.card_le_univ S
  exact (Nat.not_lt_of_ge (hcard.trans hnd) hS).elim

/-- **Lagrange basis polynomial of a cube point.** Let $x$ be a point of the Boolean cube in $n$
coordinates, indexed by $i \in \{0, \dots, n-1\}$. Its cube basis polynomial is the real
polynomial $\prod_{i=0}^{n-1} \ell_i$ in the variables $X_0, \dots, X_{n-1}$, where $\ell_i = X_i$
if $x_i$ is true and $\ell_i = 1 - X_i$ if $x_i$ is false. Reading true as $1$ and false as $0$,
it is the Lagrange basis polynomial of $x$ on the grid $\{0,1\}^n$. -/
noncomputable def cubeBasis {n : ℕ}
    (x : BoolCube n) : MvPolynomial (Fin n) ℝ :=
  ∏ i : Fin n,
    if x i then MvPolynomial.X i else 1 - MvPolynomial.X i

/-- **Multilinear extension.** Let $f$ be a Boolean-valued function on the Boolean cube of
dimension $n$, and read each coordinate and each value as $1$ for true and $0$ for false. The real
multilinear extension of $f$ is the polynomial in $\mathbb{R}[X_0, \dots, X_{n-1}]$
$$\sum_{x \in \{0,1\}^n} f(x) \prod_{i < n} \bigl(x_i X_i + (1 - x_i)(1 - X_i)\bigr).$$

For each cube point $x$ the product is its Lagrange basis polynomial: it evaluates to $1$ at $x$
and to $0$ at every other point of $\{0,1\}^n$. Hence the extension agrees with $f$ on
$\{0,1\}^n$, and it is the unique polynomial of degree at most one in each variable that does. -/
noncomputable def multilinearExtension {n : ℕ}
    (f : BoolCube n → Bool) : MvPolynomial (Fin n) ℝ := by
  classical
  exact
  ∑ x : BoolCube n,
    MvPolynomial.C (if f x then (1 : ℝ) else 0) *
      cubeBasis x

/-- **Lagrange basis polynomials on the cube are point indicators.** Let $x$ and $y$ be points
of the Boolean cube of dimension $n$, and identify $y$ with the point of
$\{0,1\}^n \subseteq \mathbb{R}^n$ whose $i$-th coordinate is $1$ when $y_i$ is true and $0$
when it is false. Then the cube basis polynomial of $x$ evaluated at $y$ equals $1$ if $x = y$
and $0$ otherwise. -/
theorem eval_cubeBasis {n : ℕ} (x y : BoolCube n) :
    MvPolynomial.eval (fun i => if y i then (1 : ℝ) else 0) (cubeBasis x) =
      if x = y then 1 else 0 := by
  classical
  by_cases hxy : x = y
  · subst y
    simp only [cubeBasis, map_prod]
    apply Finset.prod_eq_one
    intro i _
    cases h : x i <;> simp [h]
  · simp only [cubeBasis, map_prod]
    rw [if_neg hxy]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hxi : x i <;> cases hyi : y i <;> simp_all

/-- **The multilinear extension agrees with its function on the cube.** Let $f$ be a Boolean
function on the Boolean cube of dimension $n$, and let $y$ be a point of the cube, identified
with the point of $\{0,1\}^n \subseteq \mathbb{R}^n$ whose $i$-th coordinate is $1$ when $y_i$
is true and $0$ when it is false. Then the real multilinear extension of $f$ evaluated at $y$
equals $1$ if $f(y)$ is true and $0$ if $f(y)$ is false. -/
theorem eval_multilinearExtension {n : ℕ}
    (f : BoolCube n → Bool) (y : BoolCube n) :
    MvPolynomial.eval (fun i => if y i then (1 : ℝ) else 0)
      (multilinearExtension f) = if f y then 1 else 0 := by
  classical
  simp only [multilinearExtension, map_sum, map_mul, MvPolynomial.eval_C]
  simp_rw [eval_cubeBasis]
  simp

private theorem sum_cubeBasis (n : ℕ) :
    ∑ x : BoolCube n, cubeBasis x = (1 : MvPolynomial (Fin n) ℝ) := by
  classical
  have h := Finset.sum_prod_piFinset (R := MvPolynomial (Fin n) ℝ)
    (Finset.univ : Finset Bool)
    (fun i b => if b then MvPolynomial.X i else 1 - MvPolynomial.X i)
  rw [Fintype.piFinset_univ] at h
  simpa [cubeBasis] using h

private theorem sum_projection_cubeBasis {n : ℕ} (i : Fin n) :
    ∑ x : BoolCube n,
      (if x i then (1 : MvPolynomial (Fin n) ℝ) else 0) * cubeBasis x =
        MvPolynomial.X i := by
  classical
  let g : Fin n → Bool → MvPolynomial (Fin n) ℝ := fun j b =>
    if b then MvPolynomial.X j else if j = i then 0 else 1 - MvPolynomial.X j
  have h := Finset.sum_prod_piFinset (R := MvPolynomial (Fin n) ℝ)
    (Finset.univ : Finset Bool) g
  rw [Fintype.piFinset_univ] at h
  have hl : (∑ x : BoolCube n, ∏ j, g j (x j)) =
      ∑ x : BoolCube n,
        (if x i then (1 : MvPolynomial (Fin n) ℝ) else 0) * cubeBasis x := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hxi : x i
    · simp only [hxi, ite_true, one_mul, g, cubeBasis]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hji : j = i <;> simp [hxi, hji]
    · simp [hxi, g, Finset.prod_eq_zero (Finset.mem_univ i)]
  rw [hl] at h
  calc
    _ = ∏ j : Fin n,
        (MvPolynomial.X j + if j = i then 0 else 1 - MvPolynomial.X j) := by
      simpa [g] using h
    _ = ∏ j : Fin n,
        if j = i then MvPolynomial.X i else (1 : MvPolynomial (Fin n) ℝ) := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases hji : j = i
      · subst j; simp
      · simp [hji]
    _ = MvPolynomial.X i := by simp

/-- **Multilinear extension of a constant function.** For every natural number $n$ and every
Boolean value $b$, the real multilinear extension of the constant function $b$ on the Boolean
cube of dimension $n$ is the constant polynomial $1$ if $b$ is true and the constant
polynomial $0$ if $b$ is false. -/
theorem multilinearExtension_const {n : ℕ} (b : Bool) :
    multilinearExtension (n := n) (fun _ => b) =
      MvPolynomial.C (if b then (1 : ℝ) else 0) := by
  classical
  cases b
  · simp [multilinearExtension]
  · simp [multilinearExtension, sum_cubeBasis]

/-- **Multilinear extension of a coordinate projection.** For every coordinate $i$ of the
Boolean cube of dimension $n$, the real multilinear extension of the projection $x \mapsto x_i$
is the variable $X_i$. -/
theorem multilinearExtension_projection {n : ℕ} (i : Fin n) :
    multilinearExtension (fun x => x i) = MvPolynomial.X i := by
  classical
  rw [multilinearExtension]
  convert sum_projection_cubeBasis i using 1
  apply Finset.sum_congr rfl
  intro x _
  cases x i <;> simp

/-- **Boolean degree.** Let $f$ be a Boolean-valued function on the Boolean cube in $n$
coordinates, and read true as $1$ and false as $0$. The Boolean degree of $f$ is the total degree
of the multilinear extension of $f$: the real multilinear polynomial in $n$ variables that takes
the value $f(x)$ at every point $x \in \{0,1\}^n$. -/
noncomputable def booleanDegree {n : ℕ}
    (f : BoolCube n → Bool) : ℕ :=
  (multilinearExtension f).totalDegree

/-- **Constant functions have Boolean degree zero.** For every $n \in \mathbb{N}$ and every Boolean
value $b$, the constant function $x \mapsto b$ on the Boolean cube of dimension $n$ has Boolean
degree $0$. -/
theorem booleanDegree_const {n : ℕ} (b : Bool) :
    booleanDegree (n := n) (fun _ => b) = 0 := by
  rw [booleanDegree, multilinearExtension_const]
  cases b <;> simp

/-- **Coordinate projections have Boolean degree one.** For every $n \in \mathbb{N}$ and every
$i < n$, the coordinate projection $x \mapsto x_i$ on the Boolean cube of dimension $n$ has
Boolean degree $1$. -/
theorem booleanDegree_projection {n : ℕ} (i : Fin n) :
    booleanDegree (fun x => x i) = 1 := by
  rw [booleanDegree, multilinearExtension_projection]
  simp

/-- **All-true function.** For $n \in \mathbb{N}$, the all-true function on the Boolean cube of
dimension $n$ is the Boolean AND of all coordinates: it sends $x = (x_0, \dots, x_{n-1})$ to true
exactly when $x_i$ is true for every $i < n$. In dimension $0$ it is constantly true. -/
def allTrueFunction {n : ℕ} (x : BoolCube n) : Bool :=
  decide (∀ i, x i = true)

private theorem sum_allTrue_cubeBasis (n : ℕ) :
    ∑ x : BoolCube n,
      (if allTrueFunction x then (1 : MvPolynomial (Fin n) ℝ) else 0) *
        cubeBasis x = ∏ i : Fin n, MvPolynomial.X i := by
  classical
  let g : Fin n → Bool → MvPolynomial (Fin n) ℝ := fun i b =>
    if b then MvPolynomial.X i else 0
  have h := Finset.sum_prod_piFinset (R := MvPolynomial (Fin n) ℝ)
    (Finset.univ : Finset Bool) g
  rw [Fintype.piFinset_univ] at h
  have hl : (∑ x : BoolCube n, ∏ i, g i (x i)) =
      ∑ x : BoolCube n,
        (if allTrueFunction x then (1 : MvPolynomial (Fin n) ℝ) else 0) *
          cubeBasis x := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : ∀ i, x i = true
    · simp [allTrueFunction, hx, g, cubeBasis]
    · simp only [allTrueFunction, decide_eq_true_eq, hx, ite_false, zero_mul]
      push Not at hx
      obtain ⟨i, hi⟩ := hx
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [g, hi]
  rw [hl] at h
  simpa [g] using h

/-- **Multilinear extension of the AND function.** For every natural number $n$, the real
multilinear extension of the AND function on the Boolean cube of dimension $n$ (true exactly
when every coordinate is true) is the monomial $\prod_{i=0}^{n-1} X_i$. -/
theorem multilinearExtension_allTrue (n : ℕ) :
    multilinearExtension (n := n) allTrueFunction =
      ∏ i : Fin n, MvPolynomial.X i := by
  classical
  rw [multilinearExtension]
  convert sum_allTrue_cubeBasis n using 1
  apply Finset.sum_congr rfl
  intro x _
  cases allTrueFunction x <;> simp

/-- **The two-bit AND has Boolean degree two.** The all-true function on the Boolean cube of
dimension $2$, $(x_0, x_1) \mapsto x_0 \wedge x_1$, has Boolean degree $2$; that is, its real
multilinear extension has total degree $2$. -/
theorem booleanDegree_allTrue_two :
    booleanDegree (allTrueFunction (n := 2)) = 2 := by
  rw [booleanDegree, multilinearExtension_allTrue, Fin.prod_univ_two]
  simp [MvPolynomial.X, Finsupp.sum_add_index]

private theorem sum_ind_pow_mul_cubeChi_eq_zero {n : ℕ} (m : Fin n →₀ ℕ)
    (S : Finset (Fin n)) (hS : m.sum (fun _ e => e) < S.card) :
    (∑ x : BoolCube n,
      (∏ i, (if x i then (1 : ℝ) else 0) ^ m i) * cubeChi n S x) = 0 := by
  classical
  obtain ⟨i, hiS, hi0⟩ : ∃ i ∈ S, m i = 0 := by
    by_contra hcon
    push Not at hcon
    have hsub : S ⊆ m.support := by
      intro j hj
      exact Finsupp.mem_support_iff.mpr (hcon j hj)
    have hle : S.card ≤ m.sum (fun _ e => e) := by
      rw [Finsupp.sum]
      calc S.card = ∑ _j ∈ S, 1 := by simp
        _ ≤ ∑ j ∈ S, m j :=
            Finset.sum_le_sum fun j hj => Nat.one_le_iff_ne_zero.mpr (hcon j hj)
        _ ≤ ∑ j ∈ m.support, m j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => Nat.zero_le _)
    exact (Nat.not_lt_of_ge hle) hS
  have hfac : (∑ x : BoolCube n,
        (∏ i, (if x i then (1 : ℝ) else 0) ^ m i) * cubeChi n S x) =
      ∏ i, ∑ b : Bool,
        ((if b then (1 : ℝ) else 0) ^ m i *
          (if i ∈ S then cubeVal b else 1)) := by
    have h := Finset.sum_prod_piFinset (R := ℝ) (Finset.univ : Finset Bool)
      (fun i b => (if b then (1 : ℝ) else 0) ^ m i *
        (if i ∈ S then cubeVal b else 1))
    rw [Fintype.piFinset_univ] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro x _
    have hchi : cubeChi n S x =
        ∏ i, (if i ∈ S then cubeVal (x i) else 1) := by
      simp [cubeChi, Finset.prod_ite_mem]
    rw [hchi, ← Finset.prod_mul_distrib]
  rw [hfac]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have hsum : (∑ b : Bool,
      ((if b then (1 : ℝ) else 0) ^ m i *
        (if i ∈ S then cubeVal b else 1))) = 0 := by
    have huniv : (Finset.univ : Finset Bool) = {false, true} := by decide
    rw [huniv, Finset.sum_pair (by decide : (false : Bool) ≠ true), hi0]
    simp [cubeVal, hiS]
  exact hsum

/-- **Fourier degree is at most Boolean degree.** Let $f$ be a Boolean function on the Boolean
cube of dimension $n$, and let $g$ be the real function with $g(x) = 1$ if $f(x)$ is true and
$g(x) = 0$ otherwise. Then $g$ has Fourier degree at most the Boolean degree of $f$: every
Fourier coefficient $\hat g(S)$ with $|S|$ greater than the total degree of the multilinear
extension of $f$ vanishes. -/
theorem multilinearDegreeLE_indicator {n : ℕ} (f : BoolCube n → Bool) :
    MultilinearDegreeLE n (fun x => if f x then (1 : ℝ) else 0)
      (booleanDegree f) := by
  classical
  intro S hS
  rw [boolFourierCoeff, div_eq_zero_iff]
  left
  have hsum : (∑ x : BoolCube n,
        (if f x then (1 : ℝ) else 0) * cubeChi n S x) =
      ∑ m ∈ (multilinearExtension f).support,
        (multilinearExtension f).coeff m *
          (∑ x : BoolCube n,
            (∏ i, (if x i then (1 : ℝ) else 0) ^ m i) * cubeChi n S x) := by
    have hpt : ∀ x : BoolCube n,
        (if f x then (1 : ℝ) else 0) * cubeChi n S x =
          ∑ m ∈ (multilinearExtension f).support,
            ((multilinearExtension f).coeff m *
              ∏ i, (if x i then (1 : ℝ) else 0) ^ m i) * cubeChi n S x := by
      intro x
      rw [← eval_multilinearExtension f x, MvPolynomial.eval_eq',
        Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_assoc]
  rw [hsum]
  apply Finset.sum_eq_zero
  intro m hm
  rw [sum_ind_pow_mul_cubeChi_eq_zero m S
    (lt_of_le_of_lt (MvPolynomial.le_totalDegree hm) hS)]
  simp

section FinsetFourier

variable {ι : Type*} [DecidableEq ι]

/-- The Fourier character on the subset lattice: `χ_S(T) = (−1)^|S ∩ T|`.
This is the `Finset`-indexed form of the uniform-cube transform;
`fourierChar_eq_cubeChi` identifies it with the canonical `cubeChi`
after reindexing. -/
noncomputable def fourierChar (S T : Finset ι) : ℝ :=
  (-1 : ℝ) ^ (S ∩ T).card

/-- The Fourier coefficient `f̂(S)`: the uniform average of `f · χ_S`
over the cube. `fourierCoeff_eq_boolFourierCoeff` identifies it with
the canonical `boolFourierCoeff` after reindexing. -/
noncomputable def fourierCoeff (E : Finset ι) (f : Finset ι → ℝ)
    (S : Finset ι) : ℝ :=
  (∑ U ∈ E.powerset, f U * fourierChar S U) / 2 ^ E.card

/-- The `n`-cube has `2 ^ n` points. -/
theorem card_boolCube (n : ℕ) : Fintype.card (BoolCube n) = 2 ^ n := by
  change Fintype.card (Fin n → Bool) = 2 ^ n
  rw [Fintype.card_pi, Finset.prod_const, Fintype.card_bool,
    Finset.card_univ, Fintype.card_fin]

/-- Subsets of `E` are indicator functions on `E` (members read `false`,
matching `cubeVal false = -1`). -/
noncomputable def powersetEquivIndicator (E : Finset ι) :
    ↥E.powerset ≃ (↥E → Bool) where
  toFun S i := decide (i.val ∉ S.val)
  invFun b :=
    ⟨E.filter (fun a => if h : a ∈ E then b ⟨a, h⟩ = false else False),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  left_inv S := by
    obtain ⟨T, hT⟩ := S
    have hsub : T ⊆ E := Finset.mem_powerset.mp hT
    refine Subtype.ext ?_
    change E.filter (fun a =>
      if _h : a ∈ E then decide (a ∉ T) = false else False) = T
    ext a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨haE, hdec⟩
      rw [dif_pos haE] at hdec
      revert hdec
      by_cases haT : a ∈ T
      · intro _; exact haT
      · intro hdec; simp [haT] at hdec
    · intro haT
      refine ⟨hsub haT, ?_⟩
      rw [dif_pos (hsub haT)]
      show decide (a ∉ T) = false
      simp [haT]
  right_inv b := by
    funext i
    change decide (i.val ∉ E.filter
      (fun a => if h : a ∈ E then b ⟨a, h⟩ = false else False)) = b i
    have h2 : (i.val ∈ E ∧
          (if h : i.val ∈ E then b ⟨i.val, h⟩ = false else False))
        ↔ b i = false := by
      constructor
      · rintro ⟨-, hite⟩
        rw [dif_pos i.property] at hite
        exact hite
      · intro hbi
        refine ⟨i.property, ?_⟩
        rw [dif_pos i.property]
        exact hbi
    have hmem : (i.val ∉ E.filter
          (fun a => if h : a ∈ E then b ⟨a, h⟩ = false else False))
        ↔ b i = true := by
      simp only [Finset.mem_filter, h2]
      cases b i <;> simp
    simp only [hmem]
    cases b i <;> simp

/-- The cube over `E`, reindexed by `Fin E.card`. -/
noncomputable def powersetEquivBoolCube (E : Finset ι) :
    ↥E.powerset ≃ BoolCube E.card :=
  (powersetEquivIndicator E).trans
    ((Finset.equivFin E).arrowCongr (Equiv.refl Bool))

/-- Applying the reindexing equivalence reads off subset membership. -/
theorem powersetEquivBoolCube_apply (E : Finset ι) (T : Finset ι)
    (hT : T ∈ E.powerset) (j : Fin E.card) :
    powersetEquivBoolCube E ⟨T, hT⟩ j
      = decide (((Finset.equivFin E).symm j).val ∉ T) := rfl

/-- Reindex a sub-cube of `E` as a `Fin`-indexed set. -/
noncomputable def reindexFinset (E S : Finset ι) (hS : S ⊆ E) :
    Finset (Fin E.card) :=
  S.attach.map
    ⟨fun a => Finset.equivFin E ⟨a.val, hS a.property⟩,
      fun a b h => by
        have h' := (Finset.equivFin E).injective h
        simp only [Subtype.mk.injEq] at h'
        exact Subtype.ext h'⟩

/-- Decode a `Fin`-indexed cube point back to a subset of `E`. -/
noncomputable def decodeBoolCube (E : Finset ι) (x : BoolCube E.card) :
    Finset ι :=
  ((powersetEquivBoolCube E).symm x).val

/-- Decoding after encoding is the identity. -/
@[simp] theorem decode_encode (E : Finset ι) (T : Finset ι)
    (hT : T ∈ E.powerset) :
    decodeBoolCube E (powersetEquivBoolCube E ⟨T, hT⟩) = T := by
  have h : (powersetEquivBoolCube E).symm
      ((powersetEquivBoolCube E) ⟨T, hT⟩) = ⟨T, hT⟩ :=
    Equiv.symm_apply_apply _ _
  exact congrArg Subtype.val h

/-- A product of membership-gated signs is a parity power. -/
private theorem prod_ite_neg_one (S T : Finset ι) :
    ∏ a ∈ S, (if a ∈ T then (-1 : ℝ) else 1)
      = (-1 : ℝ) ^ (S ∩ T).card := by
  have hsplit : (∏ x ∈ S.filter (· ∈ T),
          (if x ∈ T then (-1 : ℝ) else 1))
        * ∏ x ∈ S.filter (fun x => ¬x ∈ T),
          (if x ∈ T then (-1 : ℝ) else 1)
      = ∏ x ∈ S, (if x ∈ T then (-1 : ℝ) else 1) :=
    Finset.prod_filter_mul_prod_filter_not _ _ _
  have hpos : ∏ a ∈ S.filter (· ∈ T),
      (if a ∈ T then (-1 : ℝ) else 1)
      = (-1 : ℝ) ^ (S ∩ T).card := by
    rw [Finset.prod_congr rfl
      (fun a ha => if_pos (Finset.mem_filter.mp ha).2),
      Finset.prod_const, Finset.filter_mem_eq_inter]
  have hneg : ∏ a ∈ S.filter (fun a => a ∉ T),
      (if a ∈ T then (-1 : ℝ) else 1) = 1 :=
    Finset.prod_eq_one (fun a ha => if_neg (Finset.mem_filter.mp ha).2)
  rw [← hsplit, hpos, hneg, mul_one]

/-- Reindexing identifies `fourierChar` with the canonical `cubeChi`. -/
theorem fourierChar_eq_cubeChi (E : Finset ι) (S T : Finset ι)
    (hS : S ⊆ E) (hT : T ∈ E.powerset) :
    fourierChar S T
      = cubeChi E.card (reindexFinset E S hS)
        (powersetEquivBoolCube E ⟨T, hT⟩) := by
  have hfactor : ∀ a ∈ S.attach,
      cubeVal (powersetEquivBoolCube E ⟨T, hT⟩
        (Finset.equivFin E ⟨a.val, hS a.property⟩))
        = (if a.val ∈ T then (-1 : ℝ) else 1) := by
    intro a _
    rw [powersetEquivBoolCube_apply E T hT, Equiv.symm_apply_apply]
    by_cases haT : a.val ∈ T <;> simp [haT, cubeVal]
  have hprod : (∏ x ∈ S.attach, cubeVal
        (powersetEquivBoolCube E ⟨T, hT⟩
          (Finset.equivFin E ⟨x.val, hS x.property⟩)))
      = ∏ a ∈ S, (if a ∈ T then (-1 : ℝ) else 1) := by
    have h1 : (∏ x ∈ S.attach, cubeVal
          (powersetEquivBoolCube E ⟨T, hT⟩
            (Finset.equivFin E ⟨x.val, hS x.property⟩)))
        = ∏ x ∈ S.attach,
          (fun a : ι => if a ∈ T then (-1 : ℝ) else 1) x.val :=
      Finset.prod_congr rfl (fun a _ => hfactor a (Finset.mem_attach S a))
    rw [h1]
    exact Finset.prod_attach S (fun a => if a ∈ T then (-1 : ℝ) else 1)
  have hmap : cubeChi E.card (reindexFinset E S hS)
        (powersetEquivBoolCube E ⟨T, hT⟩)
      = ∏ x ∈ S.attach, cubeVal
        (powersetEquivBoolCube E ⟨T, hT⟩
          (Finset.equivFin E ⟨x.val, hS x.property⟩)) := by
    exact Finset.prod_map S.attach _ _
  calc fourierChar S T = (-1 : ℝ) ^ (S ∩ T).card := rfl
    _ = ∏ a ∈ S, (if a ∈ T then (-1 : ℝ) else 1) :=
        (prod_ite_neg_one S T).symm
    _ = ∏ x ∈ S.attach, cubeVal
          (powersetEquivBoolCube E ⟨T, hT⟩
            (Finset.equivFin E ⟨x.val, hS x.property⟩)) := hprod.symm
    _ = cubeChi E.card (reindexFinset E S hS)
          (powersetEquivBoolCube E ⟨T, hT⟩) := hmap.symm

/-- Reindexing identifies `fourierCoeff` with the canonical
`boolFourierCoeff`. -/
theorem fourierCoeff_eq_boolFourierCoeff (E : Finset ι)
    (f : Finset ι → ℝ) (S : Finset ι) (hS : S ⊆ E) :
    fourierCoeff E f S
      = boolFourierCoeff E.card (fun x => f (decodeBoolCube E x))
        (reindexFinset E S hS) := by
  have hcard : (Fintype.card (BoolCube E.card) : ℝ) = 2 ^ E.card := by
    exact_mod_cast card_boolCube E.card
  have hsum : (∑ U ∈ E.powerset, f U * fourierChar S U)
      = ∑ x : BoolCube E.card,
        f (decodeBoolCube E x)
          * cubeChi E.card (reindexFinset E S hS) x := by
    calc (∑ U ∈ E.powerset, f U * fourierChar S U)
        = ∑ U : ↥E.powerset,
          (fun V => f V * fourierChar S V) U.val :=
            (Finset.sum_coe_sort E.powerset _).symm
      _ = ∑ x : BoolCube E.card,
          f (decodeBoolCube E x)
            * cubeChi E.card (reindexFinset E S hS) x :=
            Fintype.sum_equiv _ _ _ (fun U => by
              obtain ⟨T, hT⟩ := U
              change f T * fourierChar S T
                = f (decodeBoolCube E (powersetEquivBoolCube E ⟨T, hT⟩))
                  * cubeChi E.card (reindexFinset E S hS)
                    (powersetEquivBoolCube E ⟨T, hT⟩)
              rw [decode_encode E T hT,
                fourierChar_eq_cubeChi E S T hS hT])
  unfold fourierCoeff boolFourierCoeff
  rw [hcard, hsum]

section FourierLaws

/-- Characters are symmetric in the two arguments. -/
private theorem fourierChar_comm (S T : Finset ι) :
    fourierChar S T = fourierChar T S := by
  unfold fourierChar
  rw [Finset.inter_comm]

/-- Even shifts do not change a `−1` power. -/
private theorem neg_one_pow_add_mul_two (c k : ℕ) :
    (-1 : ℝ) ^ (c + 2 * k) = (-1 : ℝ) ^ c := by
  rw [pow_add]
  have h2 : (-1 : ℝ) ^ (2 * k) = 1 := by
    rw [pow_mul]
    norm_num
  rw [h2, mul_one]

/-- Parity identity behind character multiplicativity, from disjoint
card decompositions. -/
private theorem card_inter_add_card_inter (S U T : Finset ι) :
    (S ∩ T).card + (U ∩ T).card
      = (((S \ U) ∪ (U \ S)) ∩ T).card + 2 * ((S ∩ U) ∩ T).card := by
  have hunion1 : (S \ U) ∩ T ∪ (S ∩ U) ∩ T = S ∩ T := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisj1 : Disjoint ((S \ U) ∩ T) ((S ∩ U) ∩ T) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_inter] at hx1 hx2
    obtain ⟨hxSU, -⟩ := hx1
    obtain ⟨hxIU, -⟩ := hx2
    exact (Finset.mem_sdiff.mp hxSU).2 (Finset.mem_inter.mp hxIU).2
  have h1 : (S ∩ T).card
      = ((S \ U) ∩ T).card + ((S ∩ U) ∩ T).card := by
    rw [← hunion1, Finset.card_union_of_disjoint hdisj1]
  have hunion2 : (U \ S) ∩ T ∪ (S ∩ U) ∩ T = U ∩ T := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisj2 : Disjoint ((U \ S) ∩ T) ((S ∩ U) ∩ T) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_inter] at hx1 hx2
    obtain ⟨hxUS, -⟩ := hx1
    obtain ⟨hxIU, -⟩ := hx2
    exact (Finset.mem_sdiff.mp hxUS).2 (Finset.mem_inter.mp hxIU).1
  have h2 : (U ∩ T).card
      = ((U \ S) ∩ T).card + ((S ∩ U) ∩ T).card := by
    rw [← hunion2, Finset.card_union_of_disjoint hdisj2]
  have hunion3 : (S \ U) ∩ T ∪ (U \ S) ∩ T
      = ((S \ U) ∪ (U \ S)) ∩ T := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisj3 : Disjoint ((S \ U) ∩ T) ((U \ S) ∩ T) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_inter] at hx1 hx2
    obtain ⟨hxSU, -⟩ := hx1
    obtain ⟨hxUS, -⟩ := hx2
    exact (Finset.mem_sdiff.mp hxSU).2 (Finset.mem_sdiff.mp hxUS).1
  have h3 : (((S \ U) ∪ (U \ S)) ∩ T).card
      = ((S \ U) ∩ T).card + ((U \ S) ∩ T).card := by
    rw [← hunion3, Finset.card_union_of_disjoint hdisj3]
  omega

/-- Characters multiply by symmetric difference. -/
private theorem fourierChar_mul (S U T : Finset ι) :
    fourierChar S T * fourierChar U T
      = fourierChar ((S \ U) ∪ (U \ S)) T := by
  unfold fourierChar
  rw [← pow_add, card_inter_add_card_inter S U T]
  exact neg_one_pow_add_mul_two _ _

/-- Inserting a fresh element of `V` flips the sign of `χ_V`. -/
private theorem fourierChar_insert_of_mem_of_notMem (V S : Finset ι) (v : ι)
    (hvV : v ∈ V) (hvS : v ∉ S) :
    fourierChar V (insert v S) = -fourierChar V S := by
  have hinter : V ∩ insert v S = insert v (V ∩ S) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨hxV, rfl | hxS⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hxV, hxS⟩
    · rintro (rfl | ⟨hxV, hxS⟩)
      · exact ⟨hvV, Or.inl rfl⟩
      · exact ⟨hxV, Or.inr hxS⟩
  have hnot : v ∉ V ∩ S := fun h => hvS (Finset.mem_inter.mp h |>.2)
  unfold fourierChar
  rw [hinter, Finset.card_insert_of_notMem hnot, pow_succ]
  ring

/-- Character sums over the cube: `∑ T, χ_V T` is `2 ^ |E|` if
`V ∩ E = ∅` and `0` otherwise (toggle-pairing). -/
private theorem sum_fourierChar (E V : Finset ι) :
    ∑ T ∈ E.powerset, fourierChar V T
      = if V ∩ E = ∅ then (2 ^ E.card : ℝ) else 0 := by
  by_cases hVE : V ∩ E = ∅
  · rw [if_pos hVE]
    have hterm : ∀ T ∈ E.powerset, fourierChar V T = 1 := by
      intro T hT
      have hsub : V ∩ T ⊆ V ∩ E :=
        Finset.inter_subset_inter (fun _ hx => hx)
          (Finset.mem_powerset.mp hT)
      rw [hVE] at hsub
      have hcard : (V ∩ T).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.subset_empty.mp hsub)
      unfold fourierChar
      rw [hcard, pow_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_powerset]
    norm_num
  · rw [if_neg hVE]
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hVE
    have hvV : v ∈ V := (Finset.mem_inter.mp hv).1
    have hvE : v ∈ E := (Finset.mem_inter.mp hv).2
    have hE : E = insert v (E.erase v) := (Finset.insert_erase hvE).symm
    have hne : v ∉ E.erase v := Finset.notMem_erase v E
    rw [hE, Finset.sum_powerset_insert hne, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero (fun S hS => ?_)
    have hvS : v ∉ S :=
      fun h => hne ((Finset.mem_powerset.mp hS) h)
    rw [fourierChar_insert_of_mem_of_notMem V S v hvV hvS]
    ring

/-- Orthogonality of distinct characters over the cube. -/
private theorem sum_fourierChar_mul (E S U : Finset ι) :
    ∑ T ∈ E.powerset, (fourierChar S T * fourierChar U T)
      = if ((S \ U) ∪ (U \ S)) ∩ E = ∅ then (2 ^ E.card : ℝ) else 0 := by
  have h : ∀ T ∈ E.powerset,
      fourierChar S T * fourierChar U T
        = fourierChar ((S \ U) ∪ (U \ S)) T :=
    fun T _ => fourierChar_mul S U T
  rw [Finset.sum_congr rfl h]
  exact sum_fourierChar E _

omit [DecidableEq ι] in
/-- `2 ^ |E|` as a real is nonzero. -/
private theorem two_pow_card_ne_zero (E : Finset ι) :
    (2 ^ E.card : ℝ) ≠ 0 :=
  pow_ne_zero _ (by norm_num)

/-- Clearing the denominator of a Fourier coefficient. -/
private theorem fourierCoeff_mul_two_pow (E : Finset ι) (f : Finset ι → ℝ)
    (S : Finset ι) :
    fourierCoeff E f S * 2 ^ E.card
      = ∑ U ∈ E.powerset, f U * fourierChar S U := by
  unfold fourierCoeff
  exact div_mul_cancel₀ _ (two_pow_card_ne_zero E)

/-- The symmetric difference of two subcubes of `E` meets `E` trivially
iff the two sets agree. -/
private theorem symmDiff_inter_eq_empty_iff (E S U : Finset ι)
    (hS : S ∈ E.powerset) (hU : U ∈ E.powerset) :
    ((S \ U) ∪ (U \ S)) ∩ E = ∅ ↔ S = U := by
  constructor
  · intro h
    have hS' : S ⊆ E := Finset.mem_powerset.mp hS
    have hU' : U ⊆ E := Finset.mem_powerset.mp hU
    ext x
    constructor
    · intro hxS
      by_contra hxU
      have hmem : x ∈ ((S \ U) ∪ (U \ S)) ∩ E :=
        Finset.mem_inter.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxS, hxU⟩),
            hS' hxS⟩
      rw [h] at hmem
      exact Finset.notMem_empty x hmem
    · intro hxU
      by_contra hxS
      have hmem : x ∈ ((S \ U) ∪ (U \ S)) ∩ E :=
        Finset.mem_inter.mpr
          ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxU, hxS⟩),
            hU' hxU⟩
      rw [h] at hmem
      exact Finset.notMem_empty x hmem
  · intro h
    subst h
    have : ((S \ S) ∪ (S \ S)) ∩ E = ∅ := by simp
    exact this

/-- Fourier inversion on the cube. -/
public theorem fourier_inversion (E : Finset ι) (f : Finset ι → ℝ)
    (T : Finset ι) (hT : T ∈ E.powerset) :
    f T = ∑ S ∈ E.powerset, fourierCoeff E f S * fourierChar S T := by
  have horth : ∀ U ∈ E.powerset,
      (∑ S ∈ E.powerset, fourierChar U S * fourierChar T S)
        = (if U = T then (2 ^ E.card : ℝ) else 0) := by
    intro U hU
    rw [sum_fourierChar_mul E U T]
    by_cases hUT : U = T
    · subst hUT
      have hempty : ((U \ U) ∪ (U \ U)) ∩ E = ∅ := by simp
      rw [if_pos hempty, if_pos rfl]
    · have hne : ((U \ T) ∪ (T \ U)) ∩ E ≠ ∅ := by
        intro hcon
        exact hUT ((symmDiff_inter_eq_empty_iff E U T hU hT).mp hcon)
      rw [if_neg hne, if_neg hUT]
  have hswap : (∑ S ∈ E.powerset, ∑ U ∈ E.powerset,
        f U * (fourierChar S U * fourierChar S T))
      = ∑ U ∈ E.powerset, f U * (∑ S ∈ E.powerset,
        fourierChar S U * fourierChar S T) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun U _ => ?_)
    rw [Finset.mul_sum]
  have hinner : ∀ U ∈ E.powerset,
      (∑ S ∈ E.powerset, fourierChar S U * fourierChar S T)
        = (if U = T then (2 ^ E.card : ℝ) else 0) := by
    intro U hU
    have hcomm : ∀ S ∈ E.powerset,
        fourierChar S U * fourierChar S T
          = fourierChar U S * fourierChar T S := by
      intro S _
      rw [fourierChar_comm S U, fourierChar_comm S T]
    rw [Finset.sum_congr rfl hcomm]
    exact horth U hU
  have hsum : (∑ S ∈ E.powerset, ∑ U ∈ E.powerset,
        f U * (fourierChar S U * fourierChar S T))
      = f T * 2 ^ E.card := by
    rw [hswap]
    have hred : ∀ U ∈ E.powerset,
        f U * (∑ S ∈ E.powerset, fourierChar S U * fourierChar S T)
          = (if U = T then f U * 2 ^ E.card else 0) := by
      intro U hU
      rw [hinner U hU]
      by_cases hUT : U = T <;> simp [hUT]
    rw [Finset.sum_congr rfl hred, Finset.sum_ite_eq' _ T _,
      if_pos hT]
  have hexpand : (∑ S ∈ E.powerset, fourierCoeff E f S * fourierChar S T)
        * 2 ^ E.card
      = f T * 2 ^ E.card := by
    have hterm : ∀ S ∈ E.powerset,
        (fourierCoeff E f S * fourierChar S T) * 2 ^ E.card
          = ∑ U ∈ E.powerset, f U * (fourierChar S U * fourierChar S T) := by
      intro S _
      have h1 : (fourierCoeff E f S * fourierChar S T) * 2 ^ E.card
          = (fourierCoeff E f S * 2 ^ E.card) * fourierChar S T := by
        ring
      rw [h1, fourierCoeff_mul_two_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun U _ => ?_)
      ring
    rw [Finset.sum_mul, Finset.sum_congr rfl hterm]
    exact hsum
  have hne := two_pow_card_ne_zero E
  have hcancel : (∑ S ∈ E.powerset, fourierCoeff E f S * fourierChar S T)
        * 2 ^ E.card = f T * 2 ^ E.card := hexpand
  have := mul_right_cancel₀ hne hcancel
  exact this.symm

/-- Plancherel on the cube: the mean square equals the sum of squared
Fourier coefficients. -/
public theorem fourier_plancherel (E : Finset ι) (f : Finset ι → ℝ) :
    (∑ T ∈ E.powerset, f T ^ 2) / 2 ^ E.card
      = ∑ S ∈ E.powerset, fourierCoeff E f S ^ 2 := by
  have hT : ∀ T ∈ E.powerset,
      f T ^ 2 = ∑ S ∈ E.powerset,
        fourierCoeff E f S * (f T * fourierChar S T) := by
    intro T hT
    have hinv := fourier_inversion E f T hT
    have hsq : f T ^ 2 = f T * f T := by ring
    rw [hsq, hinv, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    ring
  have hswap : (∑ T ∈ E.powerset, ∑ S ∈ E.powerset,
        fourierCoeff E f S * (f T * fourierChar S T))
      = (∑ S ∈ E.powerset, fourierCoeff E f S ^ 2) * 2 ^ E.card := by
    rw [Finset.sum_comm]
    have hS : ∀ S ∈ E.powerset,
        (∑ T ∈ E.powerset, fourierCoeff E f S * (f T * fourierChar S T))
          = fourierCoeff E f S ^ 2 * 2 ^ E.card := by
      intro S _
      have h1 : (∑ T ∈ E.powerset, fourierCoeff E f S * (f T * fourierChar S T))
          = fourierCoeff E f S * (fourierCoeff E f S * 2 ^ E.card) := by
        have hfac : (∑ T ∈ E.powerset,
              fourierCoeff E f S * (f T * fourierChar S T))
            = fourierCoeff E f S
              * (∑ T ∈ E.powerset, f T * fourierChar S T) := by
          rw [Finset.mul_sum]
        rw [hfac, ← fourierCoeff_mul_two_pow]
      rw [h1]
      ring
    rw [Finset.sum_congr rfl hS, Finset.sum_mul]
  have htot : (∑ T ∈ E.powerset, f T ^ 2)
      = (∑ S ∈ E.powerset, fourierCoeff E f S ^ 2) * 2 ^ E.card := by
    rw [Finset.sum_congr rfl hT]
    exact hswap
  rw [htot]
  exact mul_div_cancel_right₀ _ (two_pow_card_ne_zero E)

end FourierLaws

end FinsetFourier

end BooleanCube

end

/-! Original Atlas module `MathlibExt.Analysis.Fourier.BooleanCubeInfluence`. -/
section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-!
# Influences, variance and the noise operator on the Boolean cube

This file develops the basic analysis of real functions `f : BoolCube n → ℝ` on the Boolean
cube `{-1, 1}ⁿ` with the uniform distribution, on top of the Fourier characters `cubeChi` and
coefficients `boolFourierCoeff` of `MathlibExt.Analysis.Fourier.BooleanCube`. Expectations are
Mathlib's uniform averages `𝔼 x, f x` (`Finset.expect`).

## Main definitions

* `BooleanCube.flipCoord x i`: the point `x` with its `i`-th coordinate flipped (`x^{⊕i}`).
* `BooleanCube.boolInfluence f i`: the influence `Inf_i[f] = 𝔼ₓ[((f x - f x^{⊕i}) / 2)²]`.
* `BooleanCube.boolTotalInfluence f`: the total influence `I[f] = ∑ᵢ Inf_i[f]`.
* `BooleanCube.boolVariance f`: the variance `Var[f] = 𝔼ₓ[(f x - 𝔼 f)²]`.
* `BooleanCube.boolNoiseOp ρ f`: the noise operator `T_ρ f`.

## Main statements

* `BooleanCube.sum_boolFourierCoeff_mul_cubeChi`: Fourier inversion `f = ∑_S f̂(S) χ_S`.
* `BooleanCube.expect_mul_eq_sum_boolFourierCoeff_mul`: Plancherel, `𝔼[f g] = ∑_S f̂(S) ĝ(S)`.
  These two are the `boolFourierCoeff` forms of `BooleanCube.fourier_inversion` and
  `BooleanCube.fourier_plancherel`, which are stated for the `Finset`-indexed `fourierCoeff`.
* `BooleanCube.boolInfluence_eq_sum_sq`: `Inf_i[f] = ∑_{S ∋ i} f̂(S)²`.
* `BooleanCube.boolVariance_eq_sum_sq`: `Var[f] = ∑_{S ≠ ∅} f̂(S)²`.
* `BooleanCube.boolTotalInfluence_eq_sum_card_mul_sq`: `I[f] = ∑_S |S| f̂(S)²`.
* `BooleanCube.boolVariance_le_boolTotalInfluence`: the Poincaré inequality `Var[f] ≤ I[f]`.
* `BooleanCube.boolFourierCoeff_boolNoiseOp`: `(T_ρ f)^(S) = ρ^|S| f̂(S)`; in particular
  `T_1` is the identity (`boolNoiseOp_one`) and `T_0 f` is the constant `𝔼 f`
  (`boolNoiseOp_zero`).

## Implementation notes

The `bool` prefix follows `boolFourierCoeff`, the coefficient of a function on `BoolCube n`,
and keeps these names apart from the influences of the set-family developments (the KKL and
OSSS modules under `CSLibExt.Complexity.BooleanFunctions`).

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
  Chapters 1 and 2.
-/


namespace BooleanCube

open scoped BigOperators

variable {n : ℕ}

/-! ### Coordinate flips -/

/-- **Coordinate flip on the Boolean cube.** For a point $x$ of the Boolean cube of dimension $n$
and a coordinate $i \in \{0, \dots, n-1\}$, the point $x^{\oplus i}$ is obtained from $x$ by
negating its $i$-th coordinate (exchanging true and false) and leaving every other coordinate
unchanged. -/
def flipCoord (x : BoolCube n) (i : Fin n) : BoolCube n :=
  Function.update x i (!x i)

/-- **A coordinate flip negates the flipped coordinate.** For every point $x$ of the Boolean cube
of dimension $n$ and every coordinate $i \in \{0, \dots, n-1\}$, the $i$-th coordinate of
$x^{\oplus i}$, the point $x$ with its $i$-th coordinate flipped, is the negation $\lnot x_i$ of
$x_i$ (true and false exchanged). -/
@[simp] theorem flipCoord_apply_self (x : BoolCube n) (i : Fin n) : flipCoord x i i = !x i :=
  Function.update_self ..

/-- **A coordinate flip fixes the other coordinates.** For every point $x$ of the Boolean cube of
dimension $n$ and all coordinates $i, j \in \{0, \dots, n-1\}$ with $j \ne i$, the $j$-th
coordinate of $x^{\oplus i}$, the point $x$ with its $i$-th coordinate flipped, is $x_j$. -/
@[simp] theorem flipCoord_apply_of_ne (x : BoolCube n) {i j : Fin n} (h : j ≠ i) :
    flipCoord x i j = x j :=
  Function.update_of_ne h ..

/-- **Flipping a coordinate twice.** For every point $x$ of the Boolean cube of dimension $n$ and
every coordinate $i \in \{0, \dots, n-1\}$, writing $x^{\oplus i}$ for $x$ with its $i$-th
coordinate flipped, we have $(x^{\oplus i})^{\oplus i} = x$. -/
@[simp] theorem flipCoord_flipCoord (x : BoolCube n) (i : Fin n) :
    flipCoord (flipCoord x i) i = x := by
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- **Flipping a coordinate is an involution.** For every $n \in \mathbb{N}$ and every coordinate
$i \in \{0, \dots, n-1\}$, the map $x \mapsto x^{\oplus i}$ on the Boolean cube of dimension $n$,
which flips the $i$-th coordinate, is an involution: applying it twice gives the identity. -/
theorem flipCoord_involutive (i : Fin n) : Function.Involutive (flipCoord · i) :=
  fun x => flipCoord_flipCoord x i

/-- **A coordinate flip moves every point.** For every point $x$ of the Boolean cube of dimension
$n$ and every coordinate $i \in \{0, \dots, n-1\}$, the point $x^{\oplus i}$ obtained from $x$ by
flipping its $i$-th coordinate is different from $x$. -/
theorem flipCoord_ne_self (x : BoolCube n) (i : Fin n) : flipCoord x i ≠ x := fun h => by
  simpa using congrFun h i

/-- **Sign of a negated Boolean value.** For every Boolean value $b$, the sign of its negation
is the negative of its sign: $\sigma(\lnot b) = -\sigma(b)$, where $\sigma(\text{true}) = 1$
and $\sigma(\text{false}) = -1$. -/
@[simp] theorem cubeVal_not (b : Bool) : cubeVal (!b) = -cubeVal b := by
  cases b <;> simp

/-- **Coordinate signs are nonzero.** For every Boolean value $b$, its sign $\sigma(b)$ (equal
to $1$ for true and $-1$ for false) is nonzero. -/
@[simp] theorem cubeVal_ne_zero (b : Bool) : cubeVal b ≠ 0 := by
  cases b <;> simp

/-- **Coordinate signs have absolute value one.** For every Boolean value $b$, its sign $\sigma(b)$,
which is $1$ for true and $-1$ for false, satisfies $|\sigma(b)| = 1$. -/
@[simp] theorem abs_cubeVal (b : Bool) : |cubeVal b| = 1 := by
  cases b <;> simp

/-- **Flipping a coordinate in a Fourier character.** Let $S \subseteq \{0, \dots, n-1\}$, let
$x$ be a point of the Boolean cube in $n$ coordinates, let $i < n$, and write $x^{\oplus i}$ for
$x$ with coordinate $i$ flipped. Then the Fourier character $\chi_S$ satisfies
$\chi_S(x^{\oplus i}) = -\chi_S(x)$ if $i \in S$, and $\chi_S(x^{\oplus i}) = \chi_S(x)$ if
$i \notin S$. -/
theorem cubeChi_flipCoord (S : Finset (Fin n)) (x : BoolCube n) (i : Fin n) :
    cubeChi n S (flipCoord x i) = if i ∈ S then -cubeChi n S x else cubeChi n S x := by
  unfold cubeChi
  split_ifs with hi
  · rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi,
      Finset.prod_congr rfl fun j hj => by
        rw [flipCoord_apply_of_ne x (Finset.ne_of_mem_erase hj)]]
    simp
  · exact Finset.prod_congr rfl fun j hj => by
      rw [flipCoord_apply_of_ne x (ne_of_mem_of_not_mem hj hi)]

/-- **Flipping a coordinate preserves sums over the cube.** Let $M$ be an additive commutative
monoid, $n \in \mathbb{N}$, $f$ a function from the Boolean cube of dimension $n$ to $M$, and
$i \in \{0, \dots, n-1\}$. For a point $x$ of the cube write $x^{\oplus i}$ for the point $x$ with
its $i$-th coordinate flipped. Then $\sum_x f(x^{\oplus i}) = \sum_x f(x)$, both sums ranging over
all points $x$ of the cube. -/
theorem sum_comp_flipCoord {M : Type*} [AddCommMonoid M] (f : BoolCube n → M) (i : Fin n) :
    ∑ x, f (flipCoord x i) = ∑ x, f x :=
  Fintype.sum_bijective _ (flipCoord_involutive i).bijective _ _ fun _ => rfl

/-- **Averages are invariant under flipping a coordinate.** Let $M$ be an additive commutative
monoid that is a module over the nonnegative rationals, let $f$ be a function from the Boolean
cube in $n$ coordinates to $M$, and let $i < n$. Writing $x^{\oplus i}$ for $x$ with coordinate
$i$ flipped, the uniform average of $f(x^{\oplus i})$ over all points $x$ of the cube equals the
uniform average of $f(x)$. -/
theorem expect_comp_flipCoord {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (f : BoolCube n → M) (i : Fin n) : 𝔼 x, f (flipCoord x i) = 𝔼 x, f x :=
  Fintype.expect_bijective _ (flipCoord_involutive i).bijective _ _ fun _ => rfl

/-! ### Fourier expansion -/

/-- **Uniform average over the Boolean cube as a sum.** For every $n \in \mathbb{N}$ and every
function $f : \{-1, 1\}^n \to \mathbb{R}$, the uniform average of $f$ over the Boolean cube
$\{-1, 1\}^n$ is $\mathbb{E}_x f(x) = \frac{1}{2^n} \sum_{x \in \{-1, 1\}^n} f(x)$. -/
theorem expect_eq_sum_div_two_pow (f : BoolCube n → ℝ) : 𝔼 x, f x = (∑ x, f x) / 2 ^ n := by
  rw [Fintype.expect_eq_sum_div_card, card_boolCube]
  norm_num

/-- **Fourier coefficients as averages.** For every real-valued function $f$ on the Boolean cube
in $n$ coordinates and every set $S$ of the $n$ coordinates, the Fourier coefficient $\hat f(S)$
is the average of $f(x) \chi_S(x)$ over all points $x$ of the cube,
$\hat f(S) = \mathbb{E}_x [f(x) \chi_S(x)]$, where $\chi_S$ is the Fourier character of $S$. -/
theorem boolFourierCoeff_eq_expect (f : BoolCube n → ℝ) (S : Finset (Fin n)) :
    boolFourierCoeff n f S = 𝔼 x, f x * cubeChi n S x :=
  (Fintype.expect_eq_sum_div_card _).symm

/-- **Fourier coefficients as sums over the cube.** For every real-valued function $f$ on the
Boolean cube in $n$ coordinates and every set $S$ of the $n$ coordinates, the Fourier coefficient
of $f$ at $S$ is $\hat f(S) = \frac{1}{2^n} \sum_x f(x) \chi_S(x)$, where the sum runs over all
points $x$ of the cube and $\chi_S$ is the Fourier character of $S$. -/
theorem boolFourierCoeff_eq_sum_div_two_pow (f : BoolCube n → ℝ) (S : Finset (Fin n)) :
    boolFourierCoeff n f S = (∑ x, f x * cubeChi n S x) / 2 ^ n := by
  rw [boolFourierCoeff_eq_expect, expect_eq_sum_div_two_pow]

/-- **Average over the Boolean cube as the empty Fourier coefficient.** For every $n \in \mathbb{N}$
and every function $f : \{-1, 1\}^n \to \mathbb{R}$, the uniform average $\mathbb{E}_x f(x)$ of $f$
over the Boolean cube $\{-1, 1\}^n$ equals the Fourier coefficient $\hat f(\emptyset)$ of $f$ at
the empty set. -/
theorem expect_eq_boolFourierCoeff_empty (f : BoolCube n → ℝ) :
    𝔼 x, f x = boolFourierCoeff n f ∅ := by
  simp [boolFourierCoeff_eq_expect]

/-- A sum over the cube of a coordinatewise product factors coordinate by coordinate. -/
private theorem sum_prod_eq_prod_add (g : Fin n → Bool → ℝ) :
    ∑ x : BoolCube n, ∏ i, g i (x i) = ∏ i, (g i true + g i false) := by
  calc ∑ x : BoolCube n, ∏ i, g i (x i) = ∏ i, ∑ b, g i b := (Fintype.prod_sum g).symm
    _ = ∏ i, (g i true + g i false) := by simp

/-- A character as a product over all coordinates. -/
private theorem cubeChi_eq_prod_ite (S : Finset (Fin n)) (x : BoolCube n) :
    cubeChi n S x = ∏ i, if i ∈ S then cubeVal (x i) else 1 := by
  simp [cubeChi, Finset.prod_ite_mem]

/-- **Orthogonality of the Boolean cube characters.** Let $n \in \mathbb{N}$, let $S$ and $T$ be
subsets of $\{0, \dots, n-1\}$, and let $\chi_S$ and $\chi_T$ be their Fourier characters. Then
$\sum_x \chi_S(x) \chi_T(x)$, the sum ranging over all points $x$ of the Boolean cube of dimension
$n$, equals $2^n$ if $S = T$ and $0$ otherwise. -/
theorem sum_cubeChi_mul_cubeChi_eq_ite (S T : Finset (Fin n)) :
    ∑ x : BoolCube n, cubeChi n S x * cubeChi n T x = if S = T then 2 ^ n else 0 := by
  have hfac := sum_prod_eq_prod_add (n := n) fun i b =>
    (if i ∈ S then cubeVal b else 1) * (if i ∈ T then cubeVal b else 1)
  beta_reduce at hfac
  simp_rw [cubeChi_eq_prod_ite, ← Finset.prod_mul_distrib]
  rw [hfac]
  split_ifs with h
  · subst h
    calc ∏ i : Fin n, ((if i ∈ S then cubeVal true else 1) * (if i ∈ S then cubeVal true else 1) +
          (if i ∈ S then cubeVal false else 1) * (if i ∈ S then cubeVal false else 1))
        = ∏ _i : Fin n, (2 : ℝ) := Finset.prod_congr rfl fun i _ => by split_ifs <;> norm_num
      _ = 2 ^ n := by simp
  · obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ S ↔ i ∈ T) := by
      by_contra! h'
      exact h (Finset.ext h')
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all

/-- **Sum of a Boolean cube character.** For every $n \in \mathbb{N}$ and every subset $S$ of
$\{0, \dots, n-1\}$, the sum of the Fourier character $\chi_S$ over all points of the Boolean cube
of dimension $n$ equals $2^n$ if $S$ is empty and $0$ otherwise. -/
theorem sum_cubeChi_eq_ite (S : Finset (Fin n)) :
    ∑ x : BoolCube n, cubeChi n S x = if S = ∅ then 2 ^ n else 0 := by
  simpa using sum_cubeChi_mul_cubeChi_eq_ite S ∅

/-- **Dual orthogonality of the Boolean cube characters.** Let $n \in \mathbb{N}$ and let $x, y$ be
points of the Boolean cube of dimension $n$. For each subset $S$ of $\{0, \dots, n-1\}$ let
$\chi_S$ be the Fourier character of $S$. Then $\sum_S \chi_S(x) \chi_S(y)$, the sum ranging over
all subsets $S$ of $\{0, \dots, n-1\}$, equals $2^n$ if $x = y$ and $0$ otherwise. -/
theorem sum_cubeChi_apply_mul_cubeChi_apply_eq_ite (x y : BoolCube n) :
    ∑ S : Finset (Fin n), cubeChi n S x * cubeChi n S y = if x = y then 2 ^ n else 0 := by
  have h (S : Finset (Fin n)) :
      cubeChi n S x * cubeChi n S y = ∏ i ∈ S, cubeVal (x i) * cubeVal (y i) := by
    simp [cubeChi, Finset.prod_mul_distrib]
  simp_rw [h]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add]
  split_ifs with hxy
  · subst hxy
    calc ∏ i : Fin n, (1 + cubeVal (x i) * cubeVal (x i)) = ∏ _i : Fin n, (2 : ℝ) :=
          Finset.prod_congr rfl fun i _ => by norm_num
      _ = 2 ^ n := by simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hx : x i <;> cases hy : y i <;> simp_all

/-- **Fourier inversion on the Boolean cube.** Let $n \in \mathbb{N}$, let $f$ be a real-valued
function on the Boolean cube of dimension $n$, and let $x$ be a point of the cube. For each subset
$S$ of $\{0, \dots, n-1\}$ let $\hat f(S)$ be the Fourier coefficient of $f$ at $S$ and $\chi_S$
the Fourier character of $S$. Then $\sum_S \hat f(S) \chi_S(x) = f(x)$, the sum ranging over all
subsets $S$ of $\{0, \dots, n-1\}$. -/
theorem sum_boolFourierCoeff_mul_cubeChi (f : BoolCube n → ℝ) (x : BoolCube n) :
    ∑ S, boolFourierCoeff n f S * cubeChi n S x = f x := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  calc ∑ S, boolFourierCoeff n f S * cubeChi n S x
      = (∑ y, f y * ∑ S, cubeChi n S y * cubeChi n S x) / 2 ^ n := by
        simp_rw [boolFourierCoeff_eq_sum_div_two_pow, div_mul_eq_mul_div, ← Finset.sum_div,
          Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
    _ = f x := by
        simp_rw [sum_cubeChi_apply_mul_cubeChi_apply_eq_ite, mul_ite, mul_zero]
        simp [h2]

/-- **Plancherel's identity on the Boolean cube.** For every $n \in \mathbb{N}$ and all functions
$f, g : \{-1, 1\}^n \to \mathbb{R}$, the uniform average of $f g$ over the Boolean cube
$\{-1, 1\}^n$ is the sum, over all sets $S \subseteq \{0, \dots, n-1\}$, of the products of the
Fourier coefficients of $f$ and $g$ at $S$:
$\mathbb{E}_x f(x) g(x) = \sum_S \hat f(S) \hat g(S)$. -/
theorem expect_mul_eq_sum_boolFourierCoeff_mul (f g : BoolCube n → ℝ) :
    𝔼 x, f x * g x = ∑ S, boolFourierCoeff n f S * boolFourierCoeff n g S := by
  calc 𝔼 x, f x * g x = 𝔼 x, (∑ S, boolFourierCoeff n f S * cubeChi n S x) * g x := by
        simp_rw [sum_boolFourierCoeff_mul_cubeChi]
    _ = ∑ S, boolFourierCoeff n f S * 𝔼 x, g x * cubeChi n S x := by
        simp_rw [Finset.sum_mul, Finset.expect_sum_comm, Finset.mul_expect]
        refine Finset.sum_congr rfl fun S _ => Finset.expect_congr rfl fun x _ => ?_
        ring
    _ = ∑ S, boolFourierCoeff n f S * boolFourierCoeff n g S := by
        simp_rw [boolFourierCoeff_eq_expect]

/-- **Parseval's identity on the Boolean cube.** For every $n \in \mathbb{N}$ and every function
$f : \{-1, 1\}^n \to \mathbb{R}$, the uniform average of $f^2$ over the Boolean cube $\{-1, 1\}^n$
is the sum, over all sets $S \subseteq \{0, \dots, n-1\}$, of the squares of the Fourier
coefficients of $f$ at $S$: $\mathbb{E}_x f(x)^2 = \sum_S \hat f(S)^2$. -/
theorem expect_sq_eq_sum_boolFourierCoeff_sq (f : BoolCube n → ℝ) :
    𝔼 x, f x ^ 2 = ∑ S, boolFourierCoeff n f S ^ 2 := by
  simpa [sq] using expect_mul_eq_sum_boolFourierCoeff_mul f f

/-- **Fourier coefficients determine the function.** If two real-valued functions $f$ and $g$ on
the Boolean cube in $n$ coordinates have the same Fourier coefficient $\hat f(S) = \hat g(S)$ at
every set $S$ of the $n$ coordinates, then $f = g$. -/
theorem boolFourierCoeff_injective : Function.Injective (boolFourierCoeff n) := by
  intro f g h
  funext x
  rw [← sum_boolFourierCoeff_mul_cubeChi f x, ← sum_boolFourierCoeff_mul_cubeChi g x, h]

/-- **Additivity of Fourier coefficients.** For all real-valued functions $f$ and $g$ on the
Boolean cube in $n$ coordinates and every set $S$ of the $n$ coordinates, the Fourier coefficient
of $f + g$ at $S$ is the sum of the Fourier coefficients of $f$ and $g$ at $S$:
$\widehat{f + g}(S) = \hat f(S) + \hat g(S)$. -/
theorem boolFourierCoeff_add (f g : BoolCube n → ℝ) (S : Finset (Fin n)) :
    boolFourierCoeff n (fun x => f x + g x) S =
      boolFourierCoeff n f S + boolFourierCoeff n g S := by
  simp only [boolFourierCoeff_eq_expect, add_mul, Finset.expect_add_distrib]

/-- **Fourier coefficients of a difference.** For real-valued functions $f$ and $g$ on the
Boolean cube $\{-1, 1\}^n$ and every set $S \subseteq \{0, \dots, n-1\}$, the Fourier coefficient
of $f - g$ at $S$ is $\widehat{f - g}(S) = \hat f(S) - \hat g(S)$. -/
theorem boolFourierCoeff_sub (f g : BoolCube n → ℝ) (S : Finset (Fin n)) :
    boolFourierCoeff n (fun x => f x - g x) S =
      boolFourierCoeff n f S - boolFourierCoeff n g S := by
  simp only [boolFourierCoeff_eq_expect, sub_mul, Finset.expect_sub_distrib]

/-- **Homogeneity of Fourier coefficients.** For every real $c$, every real-valued function $f$
on the Boolean cube in $n$ coordinates and every set $S$ of the $n$ coordinates, the Fourier
coefficient of $c f$ at $S$ is $c$ times the Fourier coefficient of $f$ at $S$:
$\widehat{c f}(S) = c \hat f(S)$. -/
theorem boolFourierCoeff_const_mul (c : ℝ) (f : BoolCube n → ℝ) (S : Finset (Fin n)) :
    boolFourierCoeff n (fun x => c * f x) S = c * boolFourierCoeff n f S := by
  simp only [boolFourierCoeff_eq_expect, mul_assoc, Finset.mul_expect]

/-- **Fourier coefficients of a constant function.** For every real $c$ and every set $S$ of the
$n$ coordinates, the Fourier coefficient at $S$ of the constant function $x \mapsto c$ on the
Boolean cube in $n$ coordinates is $c$ if $S = \emptyset$ and $0$ otherwise. -/
theorem boolFourierCoeff_const (c : ℝ) (S : Finset (Fin n)) :
    boolFourierCoeff n (fun _ => c) S = if S = ∅ then c else 0 := by
  rw [boolFourierCoeff_eq_sum_div_two_pow, ← Finset.mul_sum, sum_cubeChi_eq_ite]
  split_ifs <;> simp

/-- **Fourier coefficients of a character.** For all sets $S$ and $T$ of the $n$ coordinates, the
Fourier coefficient at $S$ of the Fourier character $\chi_T$ on the Boolean cube in $n$
coordinates, $\chi_T(x) = \prod_{i \in T} \sigma(x_i)$ with $\sigma(\text{true}) = 1$ and
$\sigma(\text{false}) = -1$, is $1$ if $T = S$ and $0$ otherwise. -/
theorem boolFourierCoeff_cubeChi (T S : Finset (Fin n)) :
    boolFourierCoeff n (cubeChi n T) S = if T = S then 1 else 0 := by
  rw [boolFourierCoeff_eq_sum_div_two_pow, sum_cubeChi_mul_cubeChi_eq_ite]
  split_ifs <;> simp

/-- **Uniqueness of the Fourier expansion.** For real numbers $a_T$ indexed by the sets
$T \subseteq \{0, \dots, n-1\}$, let $g(x) = \sum_T a_T \chi_T(x)$ on the Boolean cube
$\{-1, 1\}^n$, where $\chi_T$ is the Fourier character of $T$. Then for every set
$S \subseteq \{0, \dots, n-1\}$ the Fourier coefficient of $g$ at $S$ is $\hat g(S) = a_S$. -/
theorem boolFourierCoeff_sum_mul_cubeChi (a : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    boolFourierCoeff n (fun x => ∑ T, a T * cubeChi n T x) S = a S := by
  rw [boolFourierCoeff_eq_sum_div_two_pow]
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_cubeChi_mul_cubeChi_eq_ite, mul_ite, mul_zero]
  simp

/-- **Flipping a coordinate negates the Fourier coefficients of the sets containing it.** Let $f$
be a real-valued function on the Boolean cube in $n$ coordinates, let $i$ be a coordinate, and
let $g(x) = f(x^{\oplus i})$, where $x^{\oplus i}$ is the point $x$ with its $i$-th coordinate
flipped. Write $\hat f(S)$ and $\hat g(S)$ for the Fourier coefficients of $f$ and $g$ at a set
$S$ of the $n$ coordinates. Then for every such $S$, $\hat g(S) = -\hat f(S)$ if $i \in S$ and
$\hat g(S) = \hat f(S)$ if $i \notin S$. -/
theorem boolFourierCoeff_comp_flipCoord (f : BoolCube n → ℝ) (i : Fin n) (S : Finset (Fin n)) :
    boolFourierCoeff n (fun x => f (flipCoord x i)) S =
      if i ∈ S then -boolFourierCoeff n f S else boolFourierCoeff n f S := by
  rw [boolFourierCoeff_eq_expect, boolFourierCoeff_eq_expect,
    ← expect_comp_flipCoord (fun x => f (flipCoord x i) * cubeChi n S x) i]
  simp only [flipCoord_flipCoord, cubeChi_flipCoord]
  split_ifs
  · simp [Finset.expect_neg_distrib]
  · rfl

/-! ### Influence, total influence and variance -/

/-- **Influence of a coordinate.** For a real-valued function $f$ on the Boolean cube
$\{-1, 1\}^n$ and a coordinate $i \in \{0, \dots, n-1\}$, the influence of $i$ on $f$ is
$\mathrm{Inf}_i[f] = \mathbb{E}_x\big[\big((f(x) - f(x^{\oplus i})) / 2\big)^2\big]$, where the
expectation is over $x$ uniform on the cube and $x^{\oplus i}$ is $x$ with its $i$-th coordinate
flipped. -/
noncomputable def boolInfluence (f : BoolCube n → ℝ) (i : Fin n) : ℝ :=
  𝔼 x, ((f x - f (flipCoord x i)) / 2) ^ 2

/-- **Total influence on the Boolean cube.** For a function $f$ from the Boolean cube
$\{-1, 1\}^n$ to $\mathbb{R}$, the total influence of $f$ is the sum of the influences of its $n$
coordinates, $\mathrm{I}[f] = \sum_{i=0}^{n-1} \mathrm{Inf}_i[f]$, where
$\mathrm{Inf}_i[f] = \mathbb{E}_x \left[\left(\frac{f(x) - f(x^{\oplus i})}{2}\right)^2\right]$,
$x^{\oplus i}$ is $x$ with its $i$-th coordinate flipped and $\mathbb{E}_x$ is the uniform average
over the points $x$ of the cube. -/
noncomputable def boolTotalInfluence (f : BoolCube n → ℝ) : ℝ :=
  ∑ i, boolInfluence f i

/-- **Variance on the Boolean cube.** For a function $f : \{-1, 1\}^n \to \mathbb{R}$ on the
Boolean cube, its variance under the uniform distribution is
$\mathrm{Var}[f] = \mathbb{E}_x\big[(f(x) - \mathbb{E}_y[f(y)])^2\big]$, where $\mathbb{E}_x$
denotes the uniform average over the $2^n$ points $x$ of the cube. -/
noncomputable def boolVariance (f : BoolCube n → ℝ) : ℝ :=
  𝔼 x, (f x - 𝔼 y, f y) ^ 2

/-- **Influences are nonnegative.** For every real-valued function $f$ on the Boolean cube
$\{-1, 1\}^n$ and every coordinate $i \in \{0, \dots, n-1\}$, the influence $\mathrm{Inf}_i[f]$ of
coordinate $i$ on $f$ satisfies $\mathrm{Inf}_i[f] \ge 0$. -/
theorem boolInfluence_nonneg (f : BoolCube n → ℝ) (i : Fin n) : 0 ≤ boolInfluence f i :=
  Finset.expect_nonneg fun _ _ => sq_nonneg _

/-- **Total influence is nonnegative.** For every function $f$ from the Boolean cube
$\{-1, 1\}^n$ to $\mathbb{R}$, the total influence of $f$ is nonnegative. -/
theorem boolTotalInfluence_nonneg (f : BoolCube n → ℝ) : 0 ≤ boolTotalInfluence f :=
  Finset.sum_nonneg fun i _ => boolInfluence_nonneg f i

/-- **Variance on the Boolean cube is nonnegative.** For every function
$f : \{-1, 1\}^n \to \mathbb{R}$ on the Boolean cube, the variance of $f$ under the uniform
distribution is at least $0$. -/
theorem boolVariance_nonneg (f : BoolCube n → ℝ) : 0 ≤ boolVariance f :=
  Finset.expect_nonneg fun _ _ => sq_nonneg _

/-- **Constant functions have zero influence.** For every real number $c$ and every coordinate
$i \in \{0, \dots, n-1\}$, the influence of coordinate $i$ on the constant function with value $c$
on the Boolean cube $\{-1, 1\}^n$ is $0$. -/
@[simp] theorem boolInfluence_const (c : ℝ) (i : Fin n) : boolInfluence (fun _ => c) i = 0 := by
  simp [boolInfluence]

/-- **Constant functions have zero total influence.** For every real number $c$, the constant
function with value $c$ on the Boolean cube $\{-1, 1\}^n$ has total influence $0$. -/
@[simp] theorem boolTotalInfluence_const (c : ℝ) :
    boolTotalInfluence (fun _ : BoolCube n => c) = 0 := by
  simp [boolTotalInfluence]

/-- **Constant functions have zero variance.** For every real number $c$, the constant function
with value $c$ on the Boolean cube $\{-1, 1\}^n$ has variance $0$ under the uniform
distribution. -/
@[simp] theorem boolVariance_const (c : ℝ) : boolVariance (fun _ : BoolCube n => c) = 0 := by
  simp [boolVariance]

/-- **Influence of a Boolean function as a flip probability.** Let $f$ be a real-valued function
on the Boolean cube $\{-1, 1\}^n$ that takes only the values $1$ and $-1$, and let
$i \in \{0, \dots, n-1\}$. Then the influence of coordinate $i$ on $f$ equals the probability,
for $x$ uniform on the cube, that $f(x^{\oplus i}) \ne f(x)$, where $x^{\oplus i}$ is $x$ with
its $i$-th coordinate flipped. -/
theorem boolInfluence_eq_expect_ite_ne {f : BoolCube n → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1)
    (i : Fin n) :
    boolInfluence f i = 𝔼 x, if f (flipCoord x i) ≠ f x then (1 : ℝ) else 0 := by
  refine Finset.expect_congr rfl fun x _ => ?_
  rcases hf x with h1 | h1 <;> rcases hf (flipCoord x i) with h2 | h2 <;> norm_num [h1, h2]

/-- **Fourier coefficients of the coordinate Laplacian.** For `f : BoolCube n → ℝ` and a
coordinate `i`, the function `L_i f(x) = (f x - f x^{⊕i}) / 2` has Fourier coefficient `f̂(S)` at
every `S ∋ i` and `0` at every other `S` (R. O'Donnell, *Analysis of Boolean Functions*, 2014,
Definition 2.25 and Proposition 2.26). -/
theorem boolFourierCoeff_derivative (f : BoolCube n → ℝ) (i : Fin n)
    (S : Finset (Fin n)) :
    boolFourierCoeff n (fun x => (f x - f (flipCoord x i)) / 2) S =
      if i ∈ S then boolFourierCoeff n f S else 0 := by
  have h : (fun x => (f x - f (flipCoord x i)) / 2) =
      fun x => (1 / 2 : ℝ) * (f x - f (flipCoord x i)) := by
    funext x
    ring
  rw [h, boolFourierCoeff_const_mul, boolFourierCoeff_sub f (fun x => f (flipCoord x i)),
    boolFourierCoeff_comp_flipCoord]
  split_ifs <;> ring

/-- **Fourier formula for influence.** For every real-valued function $f$ on the Boolean cube
$\{-1, 1\}^n$ and every coordinate $i \in \{0, \dots, n-1\}$, the influence of coordinate $i$ on
$f$ is $\mathrm{Inf}_i[f] = \sum_{S \ni i} \hat f(S)^2$, where $\hat f(S)$ is the Fourier
coefficient of $f$ at $S$ and the sum runs over the sets $S \subseteq \{0, \dots, n-1\}$ that
contain $i$. -/
theorem boolInfluence_eq_sum_sq (f : BoolCube n → ℝ) (i : Fin n) :
    boolInfluence f i = ∑ S with i ∈ S, boolFourierCoeff n f S ^ 2 := by
  rw [boolInfluence, expect_sq_eq_sum_boolFourierCoeff_sq (fun x => (f x - f (flipCoord x i)) / 2),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [boolFourierCoeff_derivative]
  split_ifs <;> simp

/-- **Variance in terms of Fourier coefficients.** For every function
$f : \{-1, 1\}^n \to \mathbb{R}$ on the Boolean cube, the variance of $f$ under the uniform
distribution equals $\sum_{S \neq \emptyset} \hat f(S)^2$, where the sum runs over the nonempty
sets $S \subseteq \{0, \dots, n-1\}$ and $\hat f(S)$ is the Fourier coefficient of $f$ at $S$. -/
theorem boolVariance_eq_sum_sq (f : BoolCube n → ℝ) :
    boolVariance f = ∑ S with S.Nonempty, boolFourierCoeff n f S ^ 2 := by
  rw [boolVariance, expect_sq_eq_sum_boolFourierCoeff_sq (fun x => f x - 𝔼 y, f y),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [boolFourierCoeff_sub f (fun _ => 𝔼 y, f y), boolFourierCoeff_const,
    expect_eq_boolFourierCoeff_empty]
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · simp [hS, hS.ne_empty]

/-- **Variance as mean square minus squared mean.** For every function
$f : \{-1, 1\}^n \to \mathbb{R}$ on the Boolean cube, the variance of $f$ under the uniform
distribution equals $\mathbb{E}_x[f(x)^2] - (\mathbb{E}_x[f(x)])^2$, where $\mathbb{E}_x$
denotes the uniform average over the $2^n$ points $x$ of the cube. -/
theorem boolVariance_eq_expect_sq_sub_sq (f : BoolCube n → ℝ) :
    boolVariance f = 𝔼 x, f x ^ 2 - (𝔼 x, f x) ^ 2 := by
  have h (x : BoolCube n) : (f x - 𝔼 y, f y) ^ 2 =
      f x ^ 2 - 2 * (𝔼 y, f y) * f x + (𝔼 y, f y) ^ 2 := by
    ring
  rw [boolVariance]
  simp_rw [h, Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
    Fintype.expect_const]
  ring

/-- **Total influence in Fourier form.** For every function $f$ from the Boolean cube
$\{-1, 1\}^n$ to $\mathbb{R}$, the total influence of $f$ is
$$\mathrm{I}[f] = \sum_{S \subseteq \{0, \dots, n-1\}} |S| \, \hat f(S)^2,$$
where $\hat f(S)$ is the Fourier coefficient of $f$ at $S$. -/
theorem boolTotalInfluence_eq_sum_card_mul_sq (f : BoolCube n → ℝ) :
    boolTotalInfluence f = ∑ S, (S.card : ℝ) * boolFourierCoeff n f S ^ 2 := by
  simp_rw [boolTotalInfluence, boolInfluence_eq_sum_sq, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-- **Poincaré inequality on the Boolean cube.** For every function
$f : \{-1, 1\}^n \to \mathbb{R}$ on the Boolean cube, the variance of $f$ under the uniform
distribution is at most the total influence of $f$: $\mathrm{Var}[f] \le I[f]$. -/
theorem boolVariance_le_boolTotalInfluence (f : BoolCube n → ℝ) :
    boolVariance f ≤ boolTotalInfluence f := by
  rw [boolVariance_eq_sum_sq, boolTotalInfluence_eq_sum_card_mul_sq, Finset.sum_filter]
  refine Finset.sum_le_sum fun S _ => ?_
  split_ifs with hS
  · have h1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
    nlinarith [sq_nonneg (boolFourierCoeff n f S)]
  · positivity

/-! ### The noise operator -/

/-- **Noise operator on the Boolean cube.** For a real number $\rho$ and a function $f$ from the
Boolean cube $\{-1, 1\}^n$ to $\mathbb{R}$, the noise operator $T_\rho$ sends $f$ to the function
$$T_\rho f(x) = \sum_y \Bigl(\prod_{i < n} \frac{1 + \rho \sigma(x_i) \sigma(y_i)}{2}\Bigr) f(y),$$
where $y$ runs over all points of the cube and $\sigma$ is the sign of a coordinate:
$\sigma(\mathrm{true}) = 1$ and $\sigma(\mathrm{false}) = -1$.

For $-1 \le \rho \le 1$, $T_\rho f(x)$ is the expectation of $f(y)$ when each coordinate of $y$
independently equals the corresponding coordinate of $x$ with probability $(1 + \rho) / 2$; the
formula is used for every real $\rho$. -/
noncomputable def boolNoiseOp (ρ : ℝ) (f : BoolCube n → ℝ) (x : BoolCube n) : ℝ :=
  ∑ y, (∏ i, (1 + ρ * cubeVal (x i) * cubeVal (y i)) / 2) * f y

/-- The noise kernel in Fourier form. -/
private theorem prod_noiseKernel (ρ : ℝ) (x y : BoolCube n) :
    ∏ i, (1 + ρ * cubeVal (x i) * cubeVal (y i)) / 2 =
      (∑ S : Finset (Fin n), ρ ^ S.card * (cubeChi n S x * cubeChi n S y)) / 2 ^ n := by
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Finset.prod_one_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp [cubeChi, mul_assoc, Finset.prod_mul_distrib, Finset.prod_const]

/-- **Fourier expansion of the noise operator.** For every real number $\rho$, every function $f$
from the Boolean cube $\{-1, 1\}^n$ to $\mathbb{R}$ and every point $x$ of the cube,
$$T_\rho f(x) = \sum_{S \subseteq \{0, \dots, n-1\}} \rho^{|S|} \, \hat f(S) \, \chi_S(x),$$
where $T_\rho$ is the noise operator, $\hat f(S)$ is the Fourier coefficient of $f$ at $S$,
$\chi_S$ is the Fourier character of $S$, and $\rho^0 = 1$ also when $\rho = 0$. -/
theorem boolNoiseOp_eq_sum (ρ : ℝ) (f : BoolCube n → ℝ) (x : BoolCube n) :
    boolNoiseOp ρ f x = ∑ S, ρ ^ S.card * boolFourierCoeff n f S * cubeChi n S x := by
  simp only [boolNoiseOp, prod_noiseKernel, boolFourierCoeff_eq_sum_div_two_pow,
    Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- **Fourier coefficients of the noise operator.** For every real $\rho$, every real-valued
function $f$ on the Boolean cube in $n$ coordinates and every set $S$ of the $n$ coordinates, the
Fourier coefficient at $S$ of $T_\rho f$, the noise operator with parameter $\rho$ applied to $f$,
is $\widehat{T_\rho f}(S) = \rho^{|S|} \hat f(S)$. -/
theorem boolFourierCoeff_boolNoiseOp (ρ : ℝ) (f : BoolCube n → ℝ) (S : Finset (Fin n)) :
    boolFourierCoeff n (boolNoiseOp ρ f) S = ρ ^ S.card * boolFourierCoeff n f S := by
  have h : boolNoiseOp ρ f =
      fun x => ∑ T, (ρ ^ T.card * boolFourierCoeff n f T) * cubeChi n T x :=
    funext (boolNoiseOp_eq_sum ρ f)
  rw [h, boolFourierCoeff_sum_mul_cubeChi]

/-- **The noise operator $T_1$ is the identity.** For every function $f$ from the Boolean cube
$\{-1, 1\}^n$ to $\mathbb{R}$, the noise operator with $\rho = 1$ fixes $f$: $T_1 f = f$. -/
@[simp] theorem boolNoiseOp_one (f : BoolCube n → ℝ) : boolNoiseOp 1 f = f := by
  funext x
  simp [boolNoiseOp_eq_sum, sum_boolFourierCoeff_mul_cubeChi]

/-- **The noise operator $T_0$ takes the mean.** For every function $f$ from the Boolean cube
$\{-1, 1\}^n$ to $\mathbb{R}$, the noise operator with $\rho = 0$ sends $f$ to the constant
function whose value is the mean $\mathbb{E}_x f(x) = 2^{-n} \sum_x f(x)$ of $f$ under the
uniform distribution. -/
@[simp] theorem boolNoiseOp_zero (f : BoolCube n → ℝ) : boolNoiseOp 0 f = fun _ => 𝔼 x, f x := by
  funext x
  rw [boolNoiseOp_eq_sum, Finset.sum_eq_single ∅, expect_eq_boolFourierCoeff_empty]
  · simp
  · intro S _ hS
    simp [Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS)]
  · simp

/-- **Semigroup property of the noise operator.** For all real numbers $\rho$ and $\sigma$ and every
real-valued function $f$ on the Boolean cube $\{-1, 1\}^n$, applying the noise operator $T_\sigma$
and then $T_\rho$ to $f$ gives $T_{\rho\sigma} f$: $T_\rho(T_\sigma f) = T_{\rho\sigma} f$. -/
theorem boolNoiseOp_boolNoiseOp (ρ σ : ℝ) (f : BoolCube n → ℝ) :
    boolNoiseOp ρ (boolNoiseOp σ f) = boolNoiseOp (ρ * σ) f :=
  boolFourierCoeff_injective <| funext fun S => by
    simp only [boolFourierCoeff_boolNoiseOp, mul_pow]
    ring

/-- **The noise operator preserves the mean.** For every real $\rho$ and every function
$f : \{-1, 1\}^n \to \mathbb{R}$ on the Boolean cube, the uniform average over the cube of
$T_\rho f$, the image of $f$ under the noise operator with parameter $\rho$, equals the uniform
average of $f$. -/
theorem expect_boolNoiseOp (ρ : ℝ) (f : BoolCube n → ℝ) :
    𝔼 x, boolNoiseOp ρ f x = 𝔼 x, f x := by
  rw [expect_eq_boolFourierCoeff_empty, expect_eq_boolFourierCoeff_empty,
    boolFourierCoeff_boolNoiseOp]
  simp

/-- **Characters are eigenfunctions of the noise operator.** For every real number $\rho$ and every
set $S \subseteq \{0, \dots, n-1\}$, the noise operator $T_\rho$ maps the Fourier character $\chi_S$
on the Boolean cube $\{-1, 1\}^n$ to the function $x \mapsto \rho^{|S|} \chi_S(x)$, so $\chi_S$ is
an eigenfunction of $T_\rho$ with eigenvalue $\rho^{|S|}$. -/
theorem boolNoiseOp_cubeChi (ρ : ℝ) (S : Finset (Fin n)) :
    boolNoiseOp ρ (cubeChi n S) = fun x => ρ ^ S.card * cubeChi n S x := by
  funext x
  simp [boolNoiseOp_eq_sum, boolFourierCoeff_cubeChi]

/-- **The noise operator fixes constants.** For every real number $\rho$ and every real number $c$,
the noise operator $T_\rho$ maps the constant function with value $c$ on the Boolean cube
$\{-1, 1\}^n$ to itself. -/
@[simp] theorem boolNoiseOp_const (ρ c : ℝ) :
    boolNoiseOp ρ (fun _ : BoolCube n => c) = fun _ => c := by
  funext x
  simp [boolNoiseOp_eq_sum, boolFourierCoeff_const]

/-- **Positivity of the noise operator.** For every real number $\rho$ with $|\rho| \le 1$, the
noise operator $T_\rho$ on the Boolean cube maps nonnegative functions to nonnegative functions:
if $f$ is a real function on the cube with $f(y) \ge 0$ for every point $y$, then
$T_\rho f(x) \ge 0$ for every point $x$ of the cube. -/
theorem boolNoiseOp_nonneg {ρ : ℝ} (hρ : |ρ| ≤ 1) {f : BoolCube n → ℝ} (hf : ∀ x, 0 ≤ f x)
    (x : BoolCube n) : 0 ≤ boolNoiseOp ρ f x := by
  refine Finset.sum_nonneg fun y _ => mul_nonneg (Finset.prod_nonneg fun i _ => ?_) (hf y)
  have h : |ρ * cubeVal (x i) * cubeVal (y i)| ≤ 1 := by
    simpa [abs_mul] using hρ
  have := neg_abs_le (ρ * cubeVal (x i) * cubeVal (y i))
  linarith

end BooleanCube

end

/-! Original Atlas module `MathlibExt.Probability.Hypercontractivity.BonamiTensorize`. -/
section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-!
# Tensorization of two-point hypercontractivity on the uniform cube

On `ι → Bool` with the uniform measure, define `L^q` norms and the noise operator `T_ρ` (each
coordinate kept with probability `(1 + ρ) / 2`, flipped otherwise). If a vector-valued two-point
inequality holds for `ρ`, then by induction on the dimension `‖T_ρ f‖₂ ≤ ‖f‖_(1 + ρ²)` on every
`Fin n → Bool`.

## Main definitions

* `StatMech.Probability.bnt_uexp`: the uniform expectation on `ι → Bool`.
* `StatMech.Probability.bnt_qnormPow`, `StatMech.Probability.bnt_qnorm`: `E|f|^q` and
  `(E|f|^q)^(1/q)`.
* `StatMech.Probability.bnt_noiseKernel`, `StatMech.Probability.bnt_noiseOp`: the noise kernel and
  operator `T_ρ`; `bnt_noiseOp` is `BooleanCube.boolNoiseOp` on `Fin n → Bool`
  (`StatMech.Probability.bnt_noiseOp_eq_boolNoiseOp`).
* `StatMech.Probability.bnt_VectorTwoPoint ρ`: the two-point inequality for functions on a cube,
  `(‖((1+ρ)/2) u + ((1-ρ)/2) v‖₂² + ‖((1-ρ)/2) u + ((1+ρ)/2) v‖₂²) / 2
  ≤ ((‖u‖_q^q + ‖v‖_q^q) / 2)^(2/q)` with `q = 1 + ρ²`.
* `StatMech.Probability.bnt_TensorStep ρ`: the induction step from dimension `n` to `n + 1`.

## Main results

* `StatMech.Probability.bnt_tensorStep_of_vec`: the vector two-point inequality gives the
  induction step.
* `StatMech.Probability.bnt_hypercontractivity`: `‖T_ρ f‖₂ ≤ ‖f‖_(1 + ρ²)` for every `n`,
  assuming `bnt_VectorTwoPoint ρ` (proved for `0 ≤ ρ ≤ 1` in
  `MathlibExt.Probability.Hypercontractivity.VectorTwoPoint`).

## References

* A. Bonami, *Étude des coefficients de Fourier des fonctions de `L^p(G)`*, Ann. Inst. Fourier 20
  (1970).
* W. Beckner, *Inequalities in Fourier analysis*, Ann. of Math. 102 (1975).
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014), Chapter 9.
-/

open scoped BigOperators
open Finset

namespace StatMech
namespace Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The expectation of `f` under the uniform measure on `ι → Bool`. This is `𝔼 ω, f ω`
(`Finset.expect`). -/
noncomputable def bnt_uexp (f : (ι → Bool) → ℝ) : ℝ :=
  (∑ ω : ι → Bool, f ω) / (2 ^ (Fintype.card ι))

/-- `E|f|^q` under the uniform measure. -/
noncomputable def bnt_qnormPow (q : ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  bnt_uexp (fun ω => |f ω| ^ q)

/-- The `L^q` norm `(E|f|^q)^(1/q)` under the uniform measure. -/
noncomputable def bnt_qnorm (q : ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  (bnt_qnormPow q f) ^ (1 / q)

theorem bnt_qnormPow_nonneg (q : ℝ) (f : (ι → Bool) → ℝ) : 0 ≤ bnt_qnormPow q f := by
  unfold bnt_qnormPow bnt_uexp
  apply div_nonneg
  · exact Finset.sum_nonneg (fun ω _ => Real.rpow_nonneg (abs_nonneg _) q)
  · positivity

theorem bnt_qnorm_nonneg (q : ℝ) (f : (ι → Bool) → ℝ) : 0 ≤ bnt_qnorm q f :=
  Real.rpow_nonneg (bnt_qnormPow_nonneg q f) _

/-- The noise kernel: `∏ i, (1 + ρ)/2` or `(1 - ρ)/2` according as `x i = y i` or not. -/
noncomputable def bnt_noiseKernel (ρ : ℝ) (x y : ι → Bool) : ℝ :=
  ∏ i : ι, (if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2)

/-- The noise operator `T_ρ f x = ∑ y, bnt_noiseKernel ρ x y * f y`: for `ρ ∈ [-1, 1]`, the
expectation of `f y` where each coordinate of `y` equals that of `x` with probability
`(1 + ρ)/2`. -/
noncomputable def bnt_noiseOp (ρ : ℝ) (f : (ι → Bool) → ℝ) : (ι → Bool) → ℝ :=
  fun x => ∑ y : ι → Bool, bnt_noiseKernel ρ x y * f y

/-- `bnt_uexp` is the uniform average `Finset.expect`. -/
theorem bnt_uexp_eq_expect (f : (ι → Bool) → ℝ) : bnt_uexp f = 𝔼 ω, f ω := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  simp [bnt_uexp]

/-- On `Fin n → Bool`, `bnt_noiseOp` is the noise operator `BooleanCube.boolNoiseOp`. -/
theorem bnt_noiseOp_eq_boolNoiseOp {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) :
    bnt_noiseOp ρ f = BooleanCube.boolNoiseOp ρ f := by
  funext x
  unfold bnt_noiseOp bnt_noiseKernel BooleanCube.boolNoiseOp
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  cases x i <;> cases y i <;> simp [BooleanCube.cubeVal] <;> ring

theorem bnt_noiseOp_one (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    bnt_noiseOp 1 f x = f x := by
  unfold bnt_noiseOp bnt_noiseKernel
  have hker : ∀ y : ι → Bool,
      (∏ i : ι, (if x i = y i then (1 + (1 : ℝ)) / 2 else (1 - 1) / 2))
        = (if x = y then 1 else 0) := by
    intro y
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [if_neg hxy, Finset.prod_eq_zero_iff]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
      exact ⟨i, mem_univ i, by simp [hi]⟩
  simp_rw [hker, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq univ x (fun y => f y)]
  simp

theorem bnt_sum_cons_split {n : ℕ} {M : Type*} [AddCommMonoid M]
    (F : (Fin (n + 1) → Bool) → M) :
    (∑ y : Fin (n + 1) → Bool, F y)
      = ∑ c : Bool, ∑ ω' : Fin n → Bool, F (Fin.cons c ω') := by
  rw [← Fintype.sum_prod_type (fun p : Bool × (Fin n → Bool) => F (Fin.cons p.1 p.2))]
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => Bool))
    (fun p => F (Fin.cons p.1 p.2)) F (fun _ => rfl)).symm

theorem bnt_uexp_cons_split {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    bnt_uexp f
      = (∑ c : Bool, bnt_uexp (fun ω' : Fin n → Bool => f (Fin.cons c ω'))) / 2 := by
  unfold bnt_uexp
  rw [bnt_sum_cons_split f, Fintype.card_fin, Fintype.card_fin, pow_succ,
    Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  rw [div_div]

theorem bnt_noiseOp_cons {n : ℕ} (ρ : ℝ) (f : (Fin (n + 1) → Bool) → ℝ)
    (a : Bool) (ω : Fin n → Bool) :
    bnt_noiseOp ρ f (Fin.cons a ω)
      = ∑ c : Bool, (if a = c then (1 + ρ) / 2 else (1 - ρ) / 2)
          * bnt_noiseOp ρ (fun ω' : Fin n → Bool => f (Fin.cons c ω')) ω := by
  unfold bnt_noiseOp bnt_noiseKernel
  set xa : Fin (n + 1) → Bool := Fin.cons a ω with hxa
  refine (bnt_sum_cons_split (fun y : Fin (n + 1) → Bool => (∏ i : Fin (n + 1),
    (if xa i = y i then (1 + ρ) / 2 else (1 - ρ) / 2)) * f y)).trans ?_
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω' _
  rw [Fin.prod_univ_succ, hxa]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

theorem bnt_qnormPow_cons_split {n : ℕ} (q : ℝ) (f : (Fin (n + 1) → Bool) → ℝ) :
    bnt_qnormPow q f
      = (∑ c : Bool, bnt_qnormPow q (fun ω' : Fin n → Bool => f (Fin.cons c ω'))) / 2 := by
  unfold bnt_qnormPow
  rw [bnt_uexp_cons_split (fun ω => |f ω| ^ q)]

theorem bnt_noiseOp_cons_false {n : ℕ} (ρ : ℝ) (f : (Fin (n + 1) → Bool) → ℝ)
    (ω : Fin n → Bool) :
    bnt_noiseOp ρ f (Fin.cons false ω)
      = (1 + ρ) / 2 * bnt_noiseOp ρ (fun ω' => f (Fin.cons false ω')) ω
        + (1 - ρ) / 2 * bnt_noiseOp ρ (fun ω' => f (Fin.cons true ω')) ω := by
  rw [bnt_noiseOp_cons ρ f false ω, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ite_true, ite_false]; ring

theorem bnt_noiseOp_cons_true {n : ℕ} (ρ : ℝ) (f : (Fin (n + 1) → Bool) → ℝ)
    (ω : Fin n → Bool) :
    bnt_noiseOp ρ f (Fin.cons true ω)
      = (1 - ρ) / 2 * bnt_noiseOp ρ (fun ω' => f (Fin.cons false ω')) ω
        + (1 + ρ) / 2 * bnt_noiseOp ρ (fun ω' => f (Fin.cons true ω')) ω := by
  rw [bnt_noiseOp_cons ρ f true ω, Fintype.sum_bool]
  simp only [Bool.true_eq_false, ite_true, ite_false]; ring

theorem bnt_qnorm_rpow_self {n : ℕ} {q : ℝ} (hq : q ≠ 0) (g : (Fin n → Bool) → ℝ) :
    bnt_qnorm q g ^ q = bnt_qnormPow q g := by
  unfold bnt_qnorm
  rw [← Real.rpow_mul (bnt_qnormPow_nonneg q g), one_div, inv_mul_cancel₀ hq, Real.rpow_one]

theorem bnt_qnorm_add_le {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (u v : (Fin n → Bool) → ℝ) :
    bnt_qnorm p (fun ω => u ω + v ω) ≤ bnt_qnorm p u + bnt_qnorm p v := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  unfold bnt_qnorm bnt_qnormPow bnt_uexp
  set N := Fintype.card (Fin n)
  have hc : (0 : ℝ) < 2 ^ N := by positivity
  rw [Real.div_rpow (Finset.sum_nonneg (fun ω _ => Real.rpow_nonneg (abs_nonneg _) p)) hc.le,
      Real.div_rpow (Finset.sum_nonneg (fun ω _ => Real.rpow_nonneg (abs_nonneg _) p)) hc.le,
      Real.div_rpow (Finset.sum_nonneg (fun ω _ => Real.rpow_nonneg (abs_nonneg _) p)) hc.le]
  rw [← add_div, div_le_div_iff_of_pos_right (by positivity)]
  calc (∑ ω : Fin n → Bool, |u ω + v ω| ^ p) ^ (1 / p)
      ≤ (∑ ω : Fin n → Bool, (|u ω| + |v ω|) ^ p) ^ (1 / p) := by
        apply Real.rpow_le_rpow (Finset.sum_nonneg (fun ω _ => Real.rpow_nonneg (abs_nonneg _) p))
        · apply Finset.sum_le_sum; intro ω _
          exact Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) (le_of_lt hp0)
        · positivity
    _ ≤ (∑ ω : Fin n → Bool, |u ω| ^ p) ^ (1 / p) + (∑ ω : Fin n → Bool, |v ω| ^ p) ^ (1 / p) :=
        Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := fun ω => |u ω|) (g := fun ω => |v ω|) hp
          (fun ω _ => abs_nonneg _) (fun ω _ => abs_nonneg _)

theorem bnt_qnorm_const_mul {n : ℕ} {p : ℝ} (hp : 0 < p) (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    bnt_qnorm p (fun ω => c * f ω) = |c| * bnt_qnorm p f := by
  unfold bnt_qnorm bnt_qnormPow bnt_uexp
  have hcabs : ∀ ω : Fin n → Bool, |c * f ω| ^ p = |c| ^ p * |f ω| ^ p := by
    intro ω; rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  simp_rw [hcabs]
  rw [← Finset.mul_sum, mul_div_assoc,
      Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p)
        (div_nonneg (Finset.sum_nonneg (fun ω _ => Real.rpow_nonneg (abs_nonneg _) p))
          (by positivity))]
  congr 1
  rw [← Real.rpow_mul (abs_nonneg c), mul_one_div, div_self (ne_of_gt hp), Real.rpow_one]

/-- The vector-valued two-point inequality at noise `ρ`, with `q = 1 + ρ²`: for all `n` and
`u v : (Fin n → Bool) → ℝ`, the average of `‖((1+ρ)/2) u + ((1-ρ)/2) v‖₂²` and
`‖((1-ρ)/2) u + ((1+ρ)/2) v‖₂²` is at most `((‖u‖_q^q + ‖v‖_q^q) / 2)^(2/q)`. -/
def bnt_VectorTwoPoint (ρ : ℝ) : Prop :=
  ∀ (n : ℕ) (u v : (Fin n → Bool) → ℝ),
    (bnt_qnormPow 2 (fun ω => (1 + ρ) / 2 * u ω + (1 - ρ) / 2 * v ω)
        + bnt_qnormPow 2 (fun ω => (1 - ρ) / 2 * u ω + (1 + ρ) / 2 * v ω)) / 2
      ≤ ((bnt_qnorm 2 u ^ (1 + ρ ^ 2) + bnt_qnorm 2 v ^ (1 + ρ ^ 2)) / 2) ^ (2 / (1 + ρ ^ 2))

theorem bnt_vectorTwoPoint_zero : bnt_VectorTwoPoint 0 := by
  intro n u v
  have hq : (1 : ℝ) + 0 ^ 2 = 1 := by norm_num
  rw [hq, show (2 : ℝ) / 1 = 2 by norm_num, Real.rpow_two]
  have e1 : (fun ω : Fin n → Bool => (1 + (0 : ℝ)) / 2 * u ω + (1 - 0) / 2 * v ω)
          = (fun ω => (1 / 2) * u ω + (1 / 2) * v ω) := by funext ω; norm_num
  have e2 : (fun ω : Fin n → Bool => (1 - (0 : ℝ)) / 2 * u ω + (1 + 0) / 2 * v ω)
          = (fun ω => (1 / 2) * u ω + (1 / 2) * v ω) := by funext ω; norm_num
  rw [e1, e2]
  set m := (fun ω : Fin n → Bool => (1 / 2 : ℝ) * u ω + (1 / 2) * v ω) with hm
  rw [show (bnt_qnormPow 2 m + bnt_qnormPow 2 m) / 2 = bnt_qnormPow 2 m by ring]
  rw [Real.rpow_one, Real.rpow_one]
  have htri : bnt_qnorm 2 m ≤ (bnt_qnorm 2 u + bnt_qnorm 2 v) / 2 := by
    have hmink := bnt_qnorm_add_le (n := n) (p := 2) (by norm_num)
      (fun ω => (1 / 2 : ℝ) * u ω) (fun ω => (1 / 2 : ℝ) * v ω)
    have hh1 := bnt_qnorm_const_mul (n := n) (p := 2) (by norm_num) (1 / 2 : ℝ) u
    have hh2 := bnt_qnorm_const_mul (n := n) (p := 2) (by norm_num) (1 / 2 : ℝ) v
    rw [hm]
    rw [hh1, hh2] at hmink
    simp only [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hmink
    calc bnt_qnorm 2 (fun ω => (1 / 2 : ℝ) * u ω + (1 / 2 : ℝ) * v ω)
        ≤ 1 / 2 * bnt_qnorm 2 u + 1 / 2 * bnt_qnorm 2 v := hmink
      _ = (bnt_qnorm 2 u + bnt_qnorm 2 v) / 2 := by ring
  have hmnn : 0 ≤ bnt_qnorm 2 m := bnt_qnorm_nonneg 2 m
  have hrhs_nn : 0 ≤ (bnt_qnorm 2 u + bnt_qnorm 2 v) / 2 := by
    have := bnt_qnorm_nonneg 2 u; have := bnt_qnorm_nonneg 2 v; linarith
  have hsq : bnt_qnorm 2 m ^ 2 ≤ ((bnt_qnorm 2 u + bnt_qnorm 2 v) / 2) ^ 2 := by
    nlinarith [htri, hmnn, hrhs_nn]
  have hmpow : bnt_qnorm 2 m ^ (2 : ℝ) = bnt_qnormPow 2 m :=
    bnt_qnorm_rpow_self (by norm_num) m
  rw [Real.rpow_two] at hmpow
  rw [← hmpow]; exact hsq

theorem bnt_vectorTwoPoint_one : bnt_VectorTwoPoint 1 := by
  intro n u v
  have hq : (1 : ℝ) + 1 ^ 2 = 2 := by norm_num
  rw [hq, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  have e1 : (fun ω : Fin n → Bool => (1 + (1 : ℝ)) / 2 * u ω + (1 - 1) / 2 * v ω) = u := by
    funext ω; norm_num
  have e2 : (fun ω : Fin n → Bool => (1 - (1 : ℝ)) / 2 * u ω + (1 + 1) / 2 * v ω) = v := by
    funext ω; norm_num
  rw [e1, e2]
  have hu : bnt_qnorm 2 u ^ (2 : ℝ) = bnt_qnormPow 2 u := bnt_qnorm_rpow_self (by norm_num) u
  have hv : bnt_qnorm 2 v ^ (2 : ℝ) = bnt_qnormPow 2 v := bnt_qnorm_rpow_self (by norm_num) v
  rw [hu, hv]

/-- The induction step of tensorization: `‖T_ρ g‖₂ ≤ ‖g‖_(1+ρ²)` in dimension `n` implies the
same in dimension `n + 1`. -/
def bnt_TensorStep (ρ : ℝ) : Prop :=
  ∀ n : ℕ,
    (∀ g : (Fin n → Bool) → ℝ, bnt_qnorm 2 (bnt_noiseOp ρ g) ≤ bnt_qnorm (1 + ρ ^ 2) g) →
    (∀ f : (Fin (n + 1) → Bool) → ℝ,
      bnt_qnorm 2 (bnt_noiseOp ρ f) ≤ bnt_qnorm (1 + ρ ^ 2) f)

/-- The vector two-point inequality gives the tensorization step. -/
theorem bnt_tensorStep_of_vec {ρ : ℝ} (Hvec : bnt_VectorTwoPoint ρ) (n : ℕ)
    (ih : ∀ g : (Fin n → Bool) → ℝ, bnt_qnorm 2 (bnt_noiseOp ρ g) ≤ bnt_qnorm (1 + ρ ^ 2) g)
    (f : (Fin (n + 1) → Bool) → ℝ) :
    bnt_qnorm 2 (bnt_noiseOp ρ f) ≤ bnt_qnorm (1 + ρ ^ 2) f := by
  set q : ℝ := 1 + ρ ^ 2 with hqdef
  have hq0 : (0 : ℝ) < q := by rw [hqdef]; positivity
  set g₀ : (Fin n → Bool) → ℝ := fun ω' => f (Fin.cons false ω') with hg0
  set g₁ : (Fin n → Bool) → ℝ := fun ω' => f (Fin.cons true ω') with hg1
  set F₀ := bnt_noiseOp ρ g₀ with hF0
  set F₁ := bnt_noiseOp ρ g₁ with hF1
  have hcentral : bnt_qnormPow 2 (bnt_noiseOp ρ f)
      = (bnt_qnormPow 2 (fun ω : Fin n → Bool => (1 + ρ) / 2 * F₀ ω + (1 - ρ) / 2 * F₁ ω)
          + bnt_qnormPow 2 (fun ω : Fin n → Bool => (1 - ρ) / 2 * F₀ ω + (1 + ρ) / 2 * F₁ ω))
          / 2 := by
    unfold bnt_qnormPow
    rw [bnt_uexp_cons_split (fun x => |bnt_noiseOp ρ f x| ^ (2 : ℝ)), Fintype.sum_bool]
    simp only [bnt_noiseOp_cons_false, bnt_noiseOp_cons_true, hF0, hF1, hg0, hg1]
    rw [add_comm]
  have hvec := Hvec n F₀ F₁
  rw [← hqdef] at hvec
  have hstep1 : bnt_qnormPow 2 (bnt_noiseOp ρ f)
      ≤ ((bnt_qnorm 2 F₀ ^ q + bnt_qnorm 2 F₁ ^ q) / 2) ^ (2 / q) := by
    rw [hcentral]; exact hvec
  have hb0 : bnt_qnorm 2 F₀ ≤ bnt_qnorm q g₀ := ih g₀
  have hb1 : bnt_qnorm 2 F₁ ≤ bnt_qnorm q g₁ := ih g₁
  have hpow0 : bnt_qnorm 2 F₀ ^ q ≤ bnt_qnormPow q g₀ := by
    rw [← bnt_qnorm_rpow_self (ne_of_gt hq0) g₀]
    exact Real.rpow_le_rpow (bnt_qnorm_nonneg 2 F₀) hb0 (le_of_lt hq0)
  have hpow1 : bnt_qnorm 2 F₁ ^ q ≤ bnt_qnormPow q g₁ := by
    rw [← bnt_qnorm_rpow_self (ne_of_gt hq0) g₁]
    exact Real.rpow_le_rpow (bnt_qnorm_nonneg 2 F₁) hb1 (le_of_lt hq0)
  have hbase : (bnt_qnorm 2 F₀ ^ q + bnt_qnorm 2 F₁ ^ q) / 2 ≤ bnt_qnormPow q f := by
    have hsplit : bnt_qnormPow q f = (bnt_qnormPow q g₀ + bnt_qnormPow q g₁) / 2 := by
      rw [bnt_qnormPow_cons_split q f, Fintype.sum_bool, ← hg0, ← hg1]; ring
    rw [hsplit]; linarith
  have hB : (0 : ℝ) ≤ (bnt_qnorm 2 F₀ ^ q + bnt_qnorm 2 F₁ ^ q) / 2 := by
    have h0 : (0 : ℝ) ≤ bnt_qnorm 2 F₀ ^ q := Real.rpow_nonneg (bnt_qnorm_nonneg 2 F₀) q
    have h1 : (0 : ℝ) ≤ bnt_qnorm 2 F₁ ^ q := Real.rpow_nonneg (bnt_qnorm_nonneg 2 F₁) q
    linarith
  unfold bnt_qnorm
  calc (bnt_qnormPow 2 (bnt_noiseOp ρ f)) ^ ((1 : ℝ) / 2)
      ≤ (((bnt_qnorm 2 F₀ ^ q + bnt_qnorm 2 F₁ ^ q) / 2) ^ (2 / q)) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (bnt_qnormPow_nonneg 2 _) hstep1 (by norm_num)
    _ = ((bnt_qnorm 2 F₀ ^ q + bnt_qnorm 2 F₁ ^ q) / 2) ^ (1 / q) := by
        rw [← Real.rpow_mul hB]; congr 1; field_simp
    _ ≤ (bnt_qnormPow q f) ^ (1 / q) := Real.rpow_le_rpow hB hbase (by positivity)

theorem bnt_tensorStep_one : bnt_TensorStep 1 := by
  intro n _ f
  have hid : bnt_noiseOp 1 f = f := by funext x; exact bnt_noiseOp_one f x
  rw [hid, show (1 : ℝ) + 1 ^ 2 = 2 by norm_num]

theorem bnt_qnorm_fin_zero {q : ℝ} (hq : 0 < q) (f : (Fin 0 → Bool) → ℝ) :
    bnt_qnorm q f = |f default| := by
  unfold bnt_qnorm bnt_qnormPow bnt_uexp
  rw [show Fintype.card (Fin 0) = 0 by simp, pow_zero, div_one]
  rw [Finset.sum_eq_single (default : Fin 0 → Bool)]
  · rw [← Real.rpow_mul (abs_nonneg _), mul_one_div, div_self (ne_of_gt hq), Real.rpow_one]
  · intro y _ hy; exact absurd (Subsingleton.elim y default) hy
  · intro h; exact absurd (Finset.mem_univ _) h

theorem bnt_noiseOp_fin_zero (ρ : ℝ) (f : (Fin 0 → Bool) → ℝ) :
    bnt_noiseOp ρ f = f := by
  funext x
  unfold bnt_noiseOp bnt_noiseKernel
  rw [Finset.sum_eq_single x]
  · rw [Finset.prod_eq_one (fun i _ => by exact absurd i.2 (by simp)), one_mul]
  · intro y _ hyx; exact absurd (Subsingleton.elim y x) hyx
  · intro h; exact absurd (Finset.mem_univ x) h

theorem bnt_hypercontractivity_fin_zero (ρ : ℝ) (f : (Fin 0 → Bool) → ℝ) :
    bnt_qnorm 2 (bnt_noiseOp ρ f) ≤ bnt_qnorm (1 + ρ ^ 2) f := by
  rw [bnt_noiseOp_fin_zero ρ f, bnt_qnorm_fin_zero (by norm_num),
    bnt_qnorm_fin_zero (by positivity)]

/-- Hypercontractivity `‖T_ρ f‖₂ ≤ ‖f‖_(1+ρ²)` on `Fin n → Bool`, from the vector two-point
inequality. -/
theorem bnt_hypercontractivity {ρ : ℝ} (Hvec : bnt_VectorTwoPoint ρ) (n : ℕ)
    (f : (Fin n → Bool) → ℝ) :
    bnt_qnorm 2 (bnt_noiseOp ρ f) ≤ bnt_qnorm (1 + ρ ^ 2) f := by
  induction n with
  | zero => exact bnt_hypercontractivity_fin_zero ρ f
  | succ m ih => exact bnt_tensorStep_of_vec Hvec m (fun g => ih g) f

/-- Hypercontractivity `‖T_ρ f‖₂ ≤ ‖f‖_(1+ρ²)` on `Fin n → Bool`, from the tensorization step. -/
theorem bnt_hypercontractivity_of_twoPoint {ρ : ℝ} (Hstep : bnt_TensorStep ρ)
    (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    bnt_qnorm 2 (bnt_noiseOp ρ f) ≤ bnt_qnorm (1 + ρ ^ 2) f := by
  induction n with
  | zero => exact bnt_hypercontractivity_fin_zero ρ f
  | succ m ih => exact Hstep m (fun g => ih g) f

end Probability
end StatMech

end

/-! Original Atlas module `MathlibExt.Probability.Hypercontractivity.BonamiTwoPoint`. -/
section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-!
# The two-point Bonami inequality

For `0 ≤ ρ ≤ 1` and real `a, b`, with `q = 1 + ρ²`,
`a² + ρ² b² ≤ ((|a + b|^q + |a - b|^q) / 2)^(2 / q)`.
This is the one-coordinate case of the `(q, 2)` hypercontractive inequality
`‖T_ρ f‖₂ ≤ ‖f‖_q` on the uniform discrete cube.

## Main results

* `StatMech.Probability.bts_taylor_lower`: `2 + q(q - 1) t² ≤ (1 + t)^q + (1 - t)^q` for
  `1 ≤ q ≤ 2`, `|t| ≤ 1`.
* `StatMech.Probability.bts_twoPointScalar`: the **two-point Bonami inequality** above.

## References

* A. Bonami, *Étude des coefficients de Fourier des fonctions de `L^p(G)`*, Ann. Inst. Fourier 20
  (1970).
* W. Beckner, *Inequalities in Fourier analysis*, Ann. of Math. 102 (1975).
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014), Chapter 9.
-/

open Real Set

namespace StatMech.Probability

theorem bts_convexOn_rpow_nonpos {c : ℝ} (hc : c ≤ 0) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x => x ^ c) := by
  have hD : Convex ℝ (Set.Ioi (0 : ℝ)) := convex_Ioi 0
  have hcont : ContinuousOn (fun x : ℝ => x ^ c) (Set.Ioi 0) := by
    apply ContinuousOn.rpow_const continuousOn_id
    intro x hx; left; exact (Set.mem_Ioi.mp hx).ne'
  have hint : interior (Set.Ioi (0 : ℝ)) = Set.Ioi 0 := interior_Ioi
  apply convexOn_of_hasDerivWithinAt2_nonneg hD hcont
      (f' := fun x => c * x ^ (c - 1)) (f'' := fun x => c * (c - 1) * x ^ (c - 2))
  · intro x hx
    rw [hint] at hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    exact (Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).hasDerivWithinAt
  · intro x hx
    rw [hint] at hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have h : HasDerivAt (fun y => c * y ^ (c - 1)) (c * ((c - 1) * x ^ (c - 1 - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).const_mul c
    have heq : c * ((c - 1) * x ^ (c - 1 - 1)) = c * (c - 1) * x ^ (c - 2) := by ring_nf
    rw [heq] at h
    exact h.hasDerivWithinAt
  · intro x hx
    rw [hint] at hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have hpow : 0 ≤ x ^ (c - 2) := (Real.rpow_pos_of_pos hx0 _).le
    have hcc : 0 ≤ c * (c - 1) := by nlinarith
    positivity

theorem bts_two_le_sum {c t : ℝ} (hc : c ≤ 0) (ht : |t| < 1) :
    (2 : ℝ) ≤ (1 + t) ^ c + (1 - t) ^ c := by
  have h1 : (0 : ℝ) < 1 + t := by rw [abs_lt] at ht; linarith
  have h2 : (0 : ℝ) < 1 - t := by rw [abs_lt] at ht; linarith
  have hconv := bts_convexOn_rpow_nonpos hc
  have hmid := hconv.2 (Set.mem_Ioi.mpr h1) (Set.mem_Ioi.mpr h2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have hpt : (1 : ℝ) / 2 * (1 + t) + 1 / 2 * (1 - t) = 1 := by ring
  rw [hpt, Real.one_rpow] at hmid
  linarith

theorem bts_convexOn_g {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    ConvexOn ℝ (Set.Icc (-1 : ℝ) 1)
      (fun t => (1 + t) ^ q + (1 - t) ^ q - 2 - q * (q - 1) * t ^ 2) := by
  have hD : Convex ℝ (Set.Icc (-1 : ℝ) 1) := convex_Icc _ _
  have hint : interior (Set.Icc (-1 : ℝ) 1) = Set.Ioo (-1) 1 := by rw [interior_Icc]
  have hcont : ContinuousOn
      (fun t : ℝ => (1 + t) ^ q + (1 - t) ^ q - 2 - q * (q - 1) * t ^ 2)
      (Set.Icc (-1 : ℝ) 1) := by
    refine ((ContinuousOn.add ?_ ?_).sub ?_).sub ?_
    · exact (continuousOn_const.add continuousOn_id).rpow_const
        (fun x _ => Or.inr (by linarith))
    · exact (continuousOn_const.sub continuousOn_id).rpow_const
        (fun x _ => Or.inr (by linarith))
    · exact continuousOn_const
    · exact continuousOn_const.mul (continuousOn_pow 2)
  apply convexOn_of_hasDerivWithinAt2_nonneg hD hcont
      (f' := fun t => q * (1 + t) ^ (q - 1) - q * (1 - t) ^ (q - 1) - 2 * (q * (q - 1)) * t)
      (f'' := fun t => q * (q - 1) * ((1 + t) ^ (q - 2) + (1 - t) ^ (q - 2))
        - 2 * (q * (q - 1)))
  · intro x hx
    rw [hint] at hx
    obtain ⟨hl, hr⟩ := Set.mem_Ioo.mp hx
    have h1 : 0 < 1 + x := by linarith
    have h2 : 0 < 1 - x := by linarith
    have d1 : HasDerivAt (fun s => (1 + s) ^ q) (1 * q * (1 + x) ^ (q - 1)) x :=
      ((hasDerivAt_id x).const_add (1 : ℝ)).rpow_const (Or.inl h1.ne')
    have d2 : HasDerivAt (fun s => (1 - s) ^ q) (-1 * q * (1 - x) ^ (q - 1)) x :=
      ((hasDerivAt_id x).const_sub (1 : ℝ)).rpow_const (Or.inl h2.ne')
    have d3 : HasDerivAt (fun t : ℝ => q * (q - 1) * t ^ 2) (q * (q - 1) * (2 * x)) x := by
      have h : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      simpa using h.const_mul (q * (q - 1))
    have D := ((d1.add d2).sub_const (2 : ℝ)).sub d3
    convert D.hasDerivWithinAt using 1 <;> first | rfl | ring
  · intro x hx
    rw [hint] at hx
    obtain ⟨hl, hr⟩ := Set.mem_Ioo.mp hx
    have h1 : 0 < 1 + x := by linarith
    have h2 : 0 < 1 - x := by linarith
    have e1 : HasDerivAt (fun s => q * (1 + s) ^ (q - 1))
        (q * (1 * (q - 1) * (1 + x) ^ (q - 1 - 1))) x :=
      (((hasDerivAt_id x).const_add (1 : ℝ)).rpow_const (Or.inl h1.ne')).const_mul q
    have e2 : HasDerivAt (fun s => q * (1 - s) ^ (q - 1))
        (q * (-1 * (q - 1) * (1 - x) ^ (q - 1 - 1))) x :=
      (((hasDerivAt_id x).const_sub (1 : ℝ)).rpow_const (Or.inl h2.ne')).const_mul q
    have e3 : HasDerivAt (fun t : ℝ => 2 * (q * (q - 1)) * t) (2 * (q * (q - 1))) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * (q * (q - 1)))
    have E := (e1.sub e2).sub e3
    convert E.hasDerivWithinAt using 1 <;> first | rfl | (rw [show q - 1 - 1 = q - 2 by ring]; ring)
  · intro x hx
    rw [hint] at hx
    obtain ⟨hl, hr⟩ := Set.mem_Ioo.mp hx
    have habs : |x| < 1 := abs_lt.mpr ⟨hl, hr⟩
    have hsum := bts_two_le_sum (c := q - 2) (by linarith) habs
    have hcc : 0 ≤ q * (q - 1) := by nlinarith
    nlinarith [hsum, hcc]

theorem bts_even_convex_ge {g : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) g)
    (heven : ∀ t, g (-t) = g t) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    g 0 ≤ g t := by
  have htneg : -t ∈ Set.Icc (-1 : ℝ) 1 := by
    obtain ⟨h1, h2⟩ := ht; constructor <;> [linarith; linarith]
  have hmid := hconv.2 ht htneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have hpt : (1 : ℝ) / 2 * t + 1 / 2 * (-t) = 0 := by ring
  rw [hpt, heven t] at hmid
  linarith

/-- For `1 ≤ q ≤ 2` and `|t| ≤ 1`, `2 + q(q-1) t² ≤ (1 + t)^q + (1 - t)^q`. -/
theorem bts_taylor_lower {q t : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (ht : |t| ≤ 1) :
    2 + q * (q - 1) * t ^ 2 ≤ (1 + t) ^ q + (1 - t) ^ q := by
  set g : ℝ → ℝ := fun s => (1 + s) ^ q + (1 - s) ^ q - 2 - q * (q - 1) * s ^ 2 with hg
  have hconv := bts_convexOn_g hq1 hq2
  have heven : ∀ s, g (-s) = g s := by
    intro s; simp only [hg]; rw [show (1 : ℝ) + -s = 1 - s by ring,
      show (1 : ℝ) - -s = 1 + s by ring, neg_pow]; ring
  have htmem : t ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [abs_le] at ht; exact ⟨ht.1, ht.2⟩
  have hge := bts_even_convex_ge hconv heven htmem
  simp only [add_zero, sub_zero, Real.one_rpow] at hge
  nlinarith [hge]

theorem bts_core {q t : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 + (q - 1) * t ^ 2 ≤ (((1 + t) ^ q + (1 - t) ^ q) / 2) ^ (2 / q) := by
  have hq0 : 0 < q := by linarith
  have htabs : |t| ≤ 1 := by rw [abs_le]; exact ⟨by linarith, ht1⟩
  have hfact2 := bts_taylor_lower hq1 hq2 htabs
  set M : ℝ := ((1 + t) ^ q + (1 - t) ^ q) / 2 with hM
  have hMlb : 1 + (q * (q - 1) / 2) * t ^ 2 ≤ M := by rw [hM]; nlinarith [hfact2]
  have hX : (0 : ℝ) ≤ 1 + (q - 1) * t ^ 2 := by nlinarith [sq_nonneg t]
  have hs : (-1 : ℝ) ≤ (q - 1) * t ^ 2 := by nlinarith [sq_nonneg t]
  have hbern := rpow_one_add_le_one_add_mul_self hs (by linarith : (0 : ℝ) ≤ q / 2)
      (by linarith : q / 2 ≤ 1)
  have hcoef : 1 + q / 2 * ((q - 1) * t ^ 2) = 1 + (q * (q - 1) / 2) * t ^ 2 := by ring
  rw [hcoef] at hbern
  have hstep : (1 + (q - 1) * t ^ 2) ^ (q / 2) ≤ M := le_trans hbern hMlb
  have hmono := Real.rpow_le_rpow (Real.rpow_nonneg hX _) hstep
      (by positivity : (0 : ℝ) ≤ 2 / q)
  rwa [← Real.rpow_mul hX, show q / 2 * (2 / q) = 1 by field_simp, Real.rpow_one] at hmono

theorem bts_core' {q t : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ^ 2 + (q - 1) ≤ (((1 + t) ^ q + (1 - t) ^ q) / 2) ^ (2 / q) := by
  have core := bts_core hq1 hq2 ht0 ht1
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have slack : t ^ 2 + (q - 1) ≤ 1 + (q - 1) * t ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t ^ 2) (by linarith : (0 : ℝ) ≤ 2 - q)]
  linarith

theorem bts_nonneg {q a b : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 + (q - 1) * b ^ 2 ≤ ((|a + b| ^ q + |a - b| ^ q) / 2) ^ (2 / q) := by
  have hq0 : 0 < q := by linarith
  rcases le_total b a with hab | hab
  · rcases eq_or_lt_of_le ha with rfl | ha0
    · have hb0 : b = 0 := le_antisymm (by simpa using hab) hb
      subst hb0
      norm_num
      positivity
    · set t := b / a with ht
      have ht0 : 0 ≤ t := by rw [ht]; positivity
      have ht1 : t ≤ 1 := by rw [ht, div_le_one ha0]; exact hab
      have core2 := bts_core hq1 hq2 ht0 ht1
      have e1 : a + b = a * (1 + t) := by rw [ht]; field_simp
      have e2 : a - b = a * (1 - t) := by rw [ht]; field_simp
      have hab1 : |a + b| = a * (1 + t) := by rw [e1, abs_of_nonneg]; positivity
      have hab2 : |a - b| = a * (1 - t) := by
        rw [e2, abs_of_nonneg]
        have : 0 ≤ 1 - t := by linarith
        positivity
      rw [hab1, hab2, Real.mul_rpow ha (by linarith : (0 : ℝ) ≤ 1 + t),
        Real.mul_rpow ha (by linarith : (0 : ℝ) ≤ 1 - t)]
      have hfac : (a ^ q * (1 + t) ^ q + a ^ q * (1 - t) ^ q) / 2
          = a ^ q * (((1 + t) ^ q + (1 - t) ^ q) / 2) := by ring
      rw [hfac, Real.mul_rpow (Real.rpow_nonneg ha q) (by positivity),
        ← Real.rpow_mul ha, show q * (2 / q) = 2 by field_simp, Real.rpow_two]
      have hLHS : a ^ 2 + (q - 1) * b ^ 2 = a ^ 2 * (1 + (q - 1) * t ^ 2) := by
        rw [ht]; field_simp
      rw [hLHS]
      exact mul_le_mul_of_nonneg_left core2 (sq_nonneg a)
  · rcases eq_or_lt_of_le hb with rfl | hb0
    · have ha0 : a = 0 := le_antisymm (by simpa using hab) ha
      subst ha0
      norm_num
      positivity
    · set t := a / b with ht
      have ht0 : 0 ≤ t := by rw [ht]; positivity
      have ht1 : t ≤ 1 := by rw [ht, div_le_one hb0]; exact hab
      have core := bts_core' hq1 hq2 ht0 ht1
      have e1 : a + b = b * (1 + t) := by rw [ht]; field_simp; ring
      have e2 : a - b = b * (1 - t) * (-1) := by rw [ht]; field_simp; ring
      have hab1 : |a + b| = b * (1 + t) := by rw [e1, abs_of_nonneg]; positivity
      have hab2 : |a - b| = b * (1 - t) := by
        rw [e2, abs_mul, abs_neg, abs_one, mul_one, abs_of_nonneg]
        have : 0 ≤ 1 - t := by linarith
        positivity
      rw [hab1, hab2, Real.mul_rpow hb (by linarith : (0 : ℝ) ≤ 1 + t),
        Real.mul_rpow hb (by linarith : (0 : ℝ) ≤ 1 - t)]
      have hfac : (b ^ q * (1 + t) ^ q + b ^ q * (1 - t) ^ q) / 2
          = b ^ q * (((1 + t) ^ q + (1 - t) ^ q) / 2) := by ring
      rw [hfac, Real.mul_rpow (Real.rpow_nonneg hb q) (by positivity),
        ← Real.rpow_mul hb, show q * (2 / q) = 2 by field_simp, Real.rpow_two]
      have hLHS : a ^ 2 + (q - 1) * b ^ 2 = b ^ 2 * (t ^ 2 + (q - 1)) := by
        rw [ht]; field_simp
      rw [hLHS]
      exact mul_le_mul_of_nonneg_left core (sq_nonneg b)

theorem bts_abs_sum_eq (a b q : ℝ) :
    abs (|a| + |b|) ^ q + abs (|a| - |b|) ^ q = |a + b| ^ q + |a - b| ^ q := by
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ |a| + |b|)]
  have h : (|a| + |b| = |a + b| ∧ abs (|a| - |b|) = |a - b|)
      ∨ (|a| + |b| = |a - b| ∧ abs (|a| - |b|) = |a + b|) := by
    rcases abs_cases (a + b) with ⟨e1, s1⟩ | ⟨e1, s1⟩ <;>
    rcases abs_cases (a - b) with ⟨e2, s2⟩ | ⟨e2, s2⟩ <;>
    rcases abs_cases a with ⟨ea, sa⟩ | ⟨ea, sa⟩ <;>
    rcases abs_cases b with ⟨eb, sb⟩ | ⟨eb, sb⟩ <;>
    rcases abs_cases (|a| - |b|) with ⟨ec, sc⟩ | ⟨ec, sc⟩ <;>
    rw [e1, e2, ec, ea, eb] at * <;>
    first
      | (left; exact ⟨by linarith, by linarith⟩)
      | (right; exact ⟨by linarith, by linarith⟩)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]; ring

/-- The **two-point Bonami inequality** (Bonami 1970; Beckner 1975): for `0 ≤ ρ ≤ 1` and real
`a, b`, with `q = 1 + ρ²`, `a² + ρ² b² ≤ ((|a + b|^q + |a - b|^q) / 2)^(2/q)`, i.e.
`‖a + ρ b x‖₂ ≤ ‖a + b x‖_q` for a uniform random sign `x`. -/
theorem bts_twoPointScalar {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (a b : ℝ) :
    a ^ 2 + ρ ^ 2 * b ^ 2
      ≤ ((|a + b| ^ (1 + ρ ^ 2) + |a - b| ^ (1 + ρ ^ 2)) / 2) ^ (2 / (1 + ρ ^ 2)) := by
  set q : ℝ := 1 + ρ ^ 2 with hq
  have hq1 : 1 ≤ q := by rw [hq]; nlinarith [sq_nonneg ρ]
  have hq2 : q ≤ 2 := by rw [hq]; nlinarith
  have hrho : ρ ^ 2 = q - 1 := by rw [hq]; ring
  rw [hrho]
  have key := bts_nonneg hq1 hq2 (abs_nonneg a) (abs_nonneg b)
  rw [sq_abs, sq_abs, bts_abs_sum_eq a b q] at key
  exact key

end StatMech.Probability

end

/-! Original Atlas module `MathlibExt.Probability.Hypercontractivity.VectorTwoPoint`. -/
section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-!
# Bonami–Beckner hypercontractivity on the uniform cube

The vector-valued two-point inequality follows from the scalar one
(`StatMech.Probability.bts_twoPointScalar`) and the Cauchy–Schwarz and Minkowski inequalities;
tensorization then gives the `(1 + ρ², 2)` hypercontractive inequality.

## Main results

* `StatMech.Probability.vtp_vectorTwoPoint`: `bnt_VectorTwoPoint ρ` for `0 ≤ ρ ≤ 1`.
* `StatMech.Probability.vtp_hypercontractivity`: the **Bonami–Beckner inequality**
  `‖T_ρ f‖₂ ≤ ‖f‖_(1 + ρ²)` for `0 ≤ ρ ≤ 1` and every `f : (Fin n → Bool) → ℝ`, under the uniform
  measure.

## References

* A. Bonami, *Étude des coefficients de Fourier des fonctions de `L^p(G)`*, Ann. Inst. Fourier 20
  (1970).
* W. Beckner, *Inequalities in Fourier analysis*, Ann. of Math. 102 (1975).
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014), Chapter 9.
-/

open scoped BigOperators
open Finset

namespace StatMech.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem vtp_uexp_add (g h : (ι → Bool) → ℝ) :
    bnt_uexp (fun ω => g ω + h ω) = bnt_uexp g + bnt_uexp h := by
  unfold bnt_uexp; rw [← add_div, Finset.sum_add_distrib]

theorem vtp_uexp_smul (c : ℝ) (g : (ι → Bool) → ℝ) :
    bnt_uexp (fun ω => c * g ω) = c * bnt_uexp g := by
  unfold bnt_uexp; rw [← Finset.mul_sum, mul_div_assoc]

theorem vtp_qnormPow2_eq_uexp_sq (f : (ι → Bool) → ℝ) :
    bnt_qnormPow 2 f = bnt_uexp (fun ω => (f ω) ^ 2) := by
  unfold bnt_qnormPow; congr 1; funext ω
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]

theorem vtp_qnorm2_eq_sqrt (u : (ι → Bool) → ℝ) :
    bnt_qnorm 2 u = Real.sqrt (bnt_qnormPow 2 u) := by
  unfold bnt_qnorm; rw [Real.sqrt_eq_rpow]

theorem vtp_qnorm2_sq (u : (ι → Bool) → ℝ) :
    (bnt_qnorm 2 u) ^ 2 = bnt_qnormPow 2 u := by
  rw [vtp_qnorm2_eq_sqrt, Real.sq_sqrt (bnt_qnormPow_nonneg 2 u)]

theorem vtp_qnormPow2_expand (a b : ℝ) (u v : (ι → Bool) → ℝ) :
    bnt_qnormPow 2 (fun ω => a * u ω + b * v ω)
      = a ^ 2 * bnt_uexp (fun ω => (u ω) ^ 2)
        + 2 * a * b * bnt_uexp (fun ω => u ω * v ω)
        + b ^ 2 * bnt_uexp (fun ω => (v ω) ^ 2) := by
  rw [vtp_qnormPow2_eq_uexp_sq]
  have heq : (fun ω => (a * u ω + b * v ω) ^ 2)
      = (fun ω => a ^ 2 * (u ω) ^ 2 + (2 * a * b) * (u ω * v ω) + b ^ 2 * (v ω) ^ 2) := by
    funext ω; ring
  rw [heq, vtp_uexp_add, vtp_uexp_add, vtp_uexp_smul, vtp_uexp_smul, vtp_uexp_smul]

theorem vtp_uexp_inner_le (u v : (ι → Bool) → ℝ) :
    bnt_uexp (fun ω => u ω * v ω) ≤ bnt_qnorm 2 u * bnt_qnorm 2 v := by
  rw [vtp_qnorm2_eq_sqrt, vtp_qnorm2_eq_sqrt, vtp_qnormPow2_eq_uexp_sq,
    vtp_qnormPow2_eq_uexp_sq]
  unfold bnt_uexp
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (ι → Bool)) u v
  have hN : (0 : ℝ) < 2 ^ (Fintype.card ι) := by positivity
  have hsq1 : (0 : ℝ) ≤ ∑ ω : ι → Bool, (u ω) ^ 2 :=
    Finset.sum_nonneg (fun ω _ => sq_nonneg _)
  have hsq2 : (0 : ℝ) ≤ ∑ ω : ι → Bool, (v ω) ^ 2 :=
    Finset.sum_nonneg (fun ω _ => sq_nonneg _)
  simp only []
  rw [Real.sqrt_div hsq1, Real.sqrt_div hsq2, div_mul_div_comm, Real.mul_self_sqrt hN.le]
  exact (div_le_div_iff_of_pos_right hN).mpr hcs

theorem vtp_vectorTwoPoint_aux {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (n : ℕ) (u v : (Fin n → Bool) → ℝ) :
    (bnt_qnormPow 2 (fun ω => (1 + ρ) / 2 * u ω + (1 - ρ) / 2 * v ω)
        + bnt_qnormPow 2 (fun ω => (1 - ρ) / 2 * u ω + (1 + ρ) / 2 * v ω)) / 2
      ≤ ((bnt_qnorm 2 u ^ (1 + ρ ^ 2) + bnt_qnorm 2 v ^ (1 + ρ ^ 2)) / 2) ^ (2 / (1 + ρ ^ 2)) := by
  set p := bnt_qnorm 2 u with hp
  set s := bnt_qnorm 2 v with hs
  have hpnn : 0 ≤ p := bnt_qnorm_nonneg 2 u
  have hsnn : 0 ≤ s := bnt_qnorm_nonneg 2 v
  set Eu := bnt_uexp (fun ω : Fin n → Bool => (u ω) ^ 2) with hEu
  set Ev := bnt_uexp (fun ω : Fin n → Bool => (v ω) ^ 2) with hEv
  set Euv := bnt_uexp (fun ω : Fin n → Bool => u ω * v ω) with hEuv
  have hp2 : p ^ 2 = Eu := by rw [hp, vtp_qnorm2_sq, vtp_qnormPow2_eq_uexp_sq]
  have hs2 : s ^ 2 = Ev := by rw [hs, vtp_qnorm2_sq, vtp_qnormPow2_eq_uexp_sq]
  have hexp1 := vtp_qnormPow2_expand ((1 + ρ) / 2) ((1 - ρ) / 2) u v
  have hexp2 := vtp_qnormPow2_expand ((1 - ρ) / 2) ((1 + ρ) / 2) u v
  rw [← hEu, ← hEv, ← hEuv] at hexp1 hexp2
  have hLHS : (bnt_qnormPow 2 (fun ω => (1 + ρ) / 2 * u ω + (1 - ρ) / 2 * v ω)
        + bnt_qnormPow 2 (fun ω => (1 - ρ) / 2 * u ω + (1 + ρ) / 2 * v ω)) / 2
      = (1 / 2) * (((1 + ρ) / 2) ^ 2 + ((1 - ρ) / 2) ^ 2) * (Eu + Ev)
        + 2 * ((1 + ρ) / 2) * ((1 - ρ) / 2) * Euv := by
    rw [hexp1, hexp2]; ring
  rw [hLHS]
  have hCS : Euv ≤ p * s := vtp_uexp_inner_le u v
  have hcoef : 0 ≤ 2 * ((1 + ρ) / 2) * ((1 - ρ) / 2) := by nlinarith
  have hbound : (1 / 2) * (((1 + ρ) / 2) ^ 2 + ((1 - ρ) / 2) ^ 2) * (Eu + Ev)
        + 2 * ((1 + ρ) / 2) * ((1 - ρ) / 2) * Euv
      ≤ (1 / 2) * (((1 + ρ) / 2) ^ 2 + ((1 - ρ) / 2) ^ 2) * (p ^ 2 + s ^ 2)
        + 2 * ((1 + ρ) / 2) * ((1 - ρ) / 2) * (p * s) := by
    rw [hp2, hs2]
    have := mul_le_mul_of_nonneg_left hCS hcoef
    linarith
  have halg : (1 / 2) * (((1 + ρ) / 2) ^ 2 + ((1 - ρ) / 2) ^ 2) * (p ^ 2 + s ^ 2)
        + 2 * ((1 + ρ) / 2) * ((1 - ρ) / 2) * (p * s)
      = ((p + s) / 2) ^ 2 + ρ ^ 2 * ((p - s) / 2) ^ 2 := by ring
  have key := bts_twoPointScalar h0 h1 ((p + s) / 2) ((p - s) / 2)
  have e1 : (p + s) / 2 + (p - s) / 2 = p := by ring
  have e2 : (p + s) / 2 - (p - s) / 2 = s := by ring
  rw [e1, e2, abs_of_nonneg hpnn, abs_of_nonneg hsnn] at key
  calc (1 / 2) * (((1 + ρ) / 2) ^ 2 + ((1 - ρ) / 2) ^ 2) * (Eu + Ev)
        + 2 * ((1 + ρ) / 2) * ((1 - ρ) / 2) * Euv
      ≤ ((p + s) / 2) ^ 2 + ρ ^ 2 * ((p - s) / 2) ^ 2 := by rw [← halg]; exact hbound
    _ ≤ ((p ^ (1 + ρ ^ 2) + s ^ (1 + ρ ^ 2)) / 2) ^ (2 / (1 + ρ ^ 2)) := key

/-- The vector two-point inequality holds for `0 ≤ ρ ≤ 1`. -/
theorem vtp_vectorTwoPoint {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    bnt_VectorTwoPoint ρ :=
  fun n u v => vtp_vectorTwoPoint_aux h0 h1 n u v

/-- The **Bonami–Beckner hypercontractive inequality** (Bonami 1970; Beckner 1975): for
`0 ≤ ρ ≤ 1` and `f : (Fin n → Bool) → ℝ`, `‖T_ρ f‖₂ ≤ ‖f‖_(1 + ρ²)` under the uniform measure. -/
theorem vtp_hypercontractivity {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    bnt_qnorm 2 (bnt_noiseOp ρ f) ≤ bnt_qnorm (1 + ρ ^ 2) f :=
  bnt_hypercontractivity (vtp_vectorTwoPoint h0 h1) n f

end StatMech.Probability

end

/-! Original Atlas module `MathlibExt.Probability.Configuration.ConfigSpace`. -/
section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Spin and bond configuration spaces

For an index type `E` (the sites or edges of a graph), `ConfigSpace E = E → Bool` is the space
of `{0, 1}`-valued configurations, with the product topology and the product σ-algebra. It is a
compact Hausdorff space (Tychonoff), and for countable `E` it is metrizable, second countable and
standard Borel; all of these are found by instance search from the Pi-type instances in Mathlib.

## Main definitions

* `StatMech.ConfigSpace E`: the configuration space `E → Bool`.
* `StatMech.ConfigSpace.eval e`: the coordinate projection `ω ↦ ω e`.

## Main results

* `StatMech.ConfigSpace.measurableSpace_eq_iSup_comap`: the σ-algebra is generated by the
  coordinate projections.
-/


open MeasureTheory TopologicalSpace

namespace StatMech

/-- The configuration space `E → Bool` of a statistical-mechanics model with sites (or bonds)
indexed by `E`, carrying the product topology and the product σ-algebra. -/
abbrev ConfigSpace (E : Type*) : Type _ := E → Bool

namespace ConfigSpace

variable {E : Type*}

/-- The coordinate projection `ω ↦ ω e` of a configuration at the site `e`. -/
def eval (e : E) (ω : ConfigSpace E) : Bool := ω e

@[simp] lemma eval_apply (e : E) (ω : ConfigSpace E) : eval e ω = ω e := rfl

/-- The product σ-algebra on `ConfigSpace E` is generated by the coordinate projections; this
holds by definition of `MeasurableSpace.pi`. -/
theorem measurableSpace_eq_iSup_comap :
    (inferInstance : MeasurableSpace (ConfigSpace E))
      = ⨆ e, MeasurableSpace.comap (eval e) inferInstance := rfl

end ConfigSpace

end StatMech

end

/-! Original Atlas module `MathlibExt.Probability.ProductBondPercolation`. -/
section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


universe u


open MeasureTheory

namespace MathlibExt.Probability.ProductBondPercolation

/-- **The integer line graph.** The integer line is the simple graph on $\mathbb{Z}$ in which
$m$ and $n$ are adjacent exactly when $|m - n| = 1$. -/
def intLine : SimpleGraph ℤ where
  Adj a b := b = a + 1 ∨ a = b + 1
  symm := ⟨by
    intro a b h
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h⟩
  loopless := ⟨by
    intro a h
    rcases h with h | h <;> omega⟩

/-- **The product graph $G \times \mathbb{Z}$.** For a simple graph $G$ on $V$, the graph
$G \times \mathbb{Z}$ is the box product of $G$ with the integer line: its vertex set is
$V \times \mathbb{Z}$, and $(v, m)$ and $(w, n)$ are adjacent exactly when either $v$ and $w$
are adjacent in $G$ and $m = n$, or $v = w$ and $|m - n| = 1$. -/
def prodGraph {V : Type u} (G : SimpleGraph V) : SimpleGraph (V × ℤ) :=
  G □ intLine

/-- **Open subgraph of the product graph.** Let $G$ be a simple graph on $V$, let
$G \times \mathbb{Z}$ denote the box product of $G$ with the integer line, and let $\omega$
assign true or false to every unordered pair of points of $V \times \mathbb{Z}$. The open
subgraph of $G \times \mathbb{Z}$ determined by $\omega$ is the simple graph on
$V \times \mathbb{Z}$ in which $a$ and $b$ are adjacent exactly when they are adjacent in
$G \times \mathbb{Z}$ and $\omega(\{a, b\})$ is true. -/
def configGraph {V : Type u} (G : SimpleGraph V) (ω : Sym2 (V × ℤ) → Bool) :
    SimpleGraph (V × ℤ) :=
  SimpleGraph.fromEdgeSet {e | ω e = true} ⊓ prodGraph G

theorem configGraph_adj {V : Type u} (G : SimpleGraph V) (ω : Sym2 (V × ℤ) → Bool)
    (a b : V × ℤ) :
    (configGraph G ω).Adj a b ↔ (prodGraph G).Adj a b ∧ ω s(a, b) = true := by
  simp only [configGraph, SimpleGraph.inf_adj, SimpleGraph.fromEdgeSet_adj,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hω, -⟩, hG⟩
    exact ⟨hG, hω⟩
  · rintro ⟨hG, hω⟩
    exact ⟨⟨hω, (prodGraph G).ne_of_adj hG⟩, hG⟩

theorem configGraph_le_prodGraph {V : Type u} (G : SimpleGraph V)
    (ω : Sym2 (V × ℤ) → Bool) :
    configGraph G ω ≤ prodGraph G := inf_le_right

/-- **Open cluster in the product graph.** Let $G$ be a simple graph on $V$, let
$G \times \mathbb{Z}$ denote the box product of $G$ with the integer line, let $\omega$ assign
true or false to every unordered pair of points of $V \times \mathbb{Z}$, and let
$x \in V \times \mathbb{Z}$. The open cluster of $x$ is the set of points
$y \in V \times \mathbb{Z}$ that are reachable from $x$ (including $x$ itself) in the open
subgraph of $G \times \mathbb{Z}$ determined by $\omega$, that is, joined to $x$ by a path whose
edges $e$ are edges of $G \times \mathbb{Z}$ with $\omega(e)$ true. -/
def cluster {V : Type u} (G : SimpleGraph V) (ω : Sym2 (V × ℤ) → Bool)
    (x : V × ℤ) : Set (V × ℤ) :=
  {y | (configGraph G ω).Reachable x y}

theorem self_mem_cluster {V : Type u} (G : SimpleGraph V) (ω : Sym2 (V × ℤ) → Bool)
    (x : V × ℤ) : x ∈ cluster G ω x := by
  change (configGraph G ω).Reachable x x
  exact SimpleGraph.Reachable.refl x

/-- **Bernoulli bond law on $V \times \mathbb{Z}$.** For a type $V$ and $0 \le p \le 1$, the
Bernoulli($p$) bond law on $V \times \mathbb{Z}$ is the product measure on configurations
$\omega$, which assign true (open) or false (closed) to every unordered pair $\{a, b\}$ of
points of $V \times \mathbb{Z}$ (with $a = b$ allowed), under which the values $\omega(e)$ are
independent and each is true with probability $p$ and false with probability $1 - p$. -/
noncomputable def bernoulliLaw {V : Type u} (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measure (Sym2 (V × ℤ) → Bool) :=
  Measure.infinitePi fun _ => ProbabilityTheory.bernoulliMeasure true false ⟨p, hp0, hp1⟩

/-- **Almost-sure properties under the Bernoulli bond law.** Let $V$ be a type, let $p$ be a real
number with $0 \le p \le 1$, and let $P$ be a property of configurations $\omega$, that is, of
functions assigning true or false to every unordered pair $\{a, b\}$ of points of
$V \times \mathbb{Z}$ (with $a = b$ allowed). We say that $P$ holds almost surely if $P(\omega)$
holds for almost every $\omega$ with respect to the Bernoulli($p$) bond law on
$V \times \mathbb{Z}$. -/
def AlmostSurely {V : Type u} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : (Sym2 (V × ℤ) → Bool) → Prop) : Prop :=
  ∀ᵐ ω ∂(bernoulliLaw p hp0 hp1), P ω

section GeneralGraph

variable {V : Type u} (G : SimpleGraph V)

/-- **Open subgraph of a graph.** Let $G$ be a simple graph on $V$ and let $\omega$ assign true or
false to every unordered pair of elements of $V$. The open subgraph of $G$ determined by
$\omega$ is the simple graph on $V$ in which $a$ and $b$ are adjacent exactly when they are
adjacent in $G$ and $\omega(\{a, b\})$ is true. -/
def openSubgraph (ω : Sym2 V → Bool) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | ω e = true} ⊓ G

theorem openSubgraph_le (ω : Sym2 V → Bool) : openSubgraph G ω ≤ G :=
  inf_le_right

/-- **Open cluster in a graph.** Let $G$ be a simple graph on $V$, let $\omega$ assign true or
false to every unordered pair of elements of $V$, and let $x \in V$. The open cluster of $x$ is
the set of vertices $y \in V$ that are reachable from $x$ (including $x$ itself) in the open
subgraph of $G$ determined by $\omega$, that is, joined to $x$ by a path whose edges $e$ are
edges of $G$ with $\omega(e)$ true. -/
def gcluster (ω : Sym2 V → Bool) (x : V) : Set V :=
  {y | (openSubgraph G ω).Reachable x y}

theorem self_mem_gcluster (ω : Sym2 V → Bool) (x : V) : x ∈ gcluster G ω x := by
  change (openSubgraph G ω).Reachable x x
  exact SimpleGraph.Reachable.refl x

/-- **Bernoulli bond law on $V$.** For a type $V$ and $0 \le p \le 1$, the Bernoulli($p$) bond
law on $V$ is the product measure on configurations $\omega$, which assign true (open) or false
(closed) to every unordered pair $\{a, b\}$ of elements of $V$ (with $a = b$ allowed), under
which the values $\omega(e)$ are independent and each is true with probability $p$ and false
with probability $1 - p$. -/
noncomputable def gbernoulliLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure (Sym2 V → Bool) :=
  Measure.infinitePi fun _ => ProbabilityTheory.bernoulliMeasure true false ⟨p, hp0, hp1⟩

end GeneralGraph

/-- **Critical probability for bond percolation.** For a simple graph $G$ on a countable vertex
set $V$, the critical probability $p_c(G)$ is the infimum of the set consisting of $1$ together
with every $p \in [0, 1]$ for which, under the Bernoulli($p$) bond law on $V$, the event that
the open cluster in $G$ of some vertex is infinite has positive probability. In particular
$p_c(G) = 1$ when no such $p$ exists.

Countability of $V$ makes the event that some open cluster is infinite measurable for the
product law. -/
noncomputable def criticalProb {V : Type u} [Countable V] (G : SimpleGraph V) : ℝ :=
  sInf (insert 1 {p : ℝ | ∃ hp0 : 0 ≤ p, ∃ hp1 : p ≤ 1,
    0 < gbernoulliLaw p hp0 hp1 {ω | ∃ x : V, (gcluster G ω x).Infinite}})

end MathlibExt.Probability.ProductBondPercolation

end

/-! Original Atlas module `MathlibExt.Probability.Configuration.ProductMeasure`. -/
section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Bernoulli product measures on configuration space

The Bernoulli product measure with parameter `p ∈ [0, 1]` on `ConfigSpace E = E → Bool` makes the
coordinates independent, each `true` with probability `p`. It is the law of Bernoulli site or bond
percolation, and the reference measure of the random-cluster and Ising models.

## Main definitions

* `StatMech.bernoulliMeasure p hp`: the Bernoulli distribution on `Bool`; it is Mathlib's
  `ProbabilityTheory.bernoulliMeasure true false p`.
* `StatMech.bernoulliProductMeasure p hp`: the product measure `Measure.infinitePi` of copies of
  `bernoulliMeasure p hp`.

## Main results

* `StatMech.bernoulliProductMeasure.real_singleton`: for finite `E`, the mass of a configuration
  is `∏ e, p^{ω e} (1 - p)^{1 - ω e}`.
* `StatMech.bernoulliProductMeasure.real_eq_sum`,
  `StatMech.bernoulliProductMeasure.sum_real_singleton`: finite sums of configuration masses.
* `StatMech.bernoulliProductMeasure.real_singleton_logModular`: the weights satisfy
  `w(a) w(b) = w(a ⊔ b) w(a ⊓ b)`, so the FKG lattice condition holds with equality.
* `StatMech.bernoulliProductMeasure_eq_gbernoulliLaw`: on bond configurations this is the law
  `MathlibExt.Probability.ProductBondPercolation.gbernoulliLaw`.

Mathlib's `ProbabilityTheory.setBernoulli` is the same product measure on `Set E` instead of
`E → Bool`.
-/


open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace StatMech

variable {E : Type*}

/-- The Bernoulli distribution on `Bool` with success probability `p`: mass `p` on `true` and
`1 - p` on `false`. This is Mathlib's `ProbabilityTheory.bernoulliMeasure true false p`, with the
parameter given as an `ℝ≥0` bounded by `1`. -/
noncomputable def bernoulliMeasure (p : ℝ≥0) (hp : p ≤ 1) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨p, p.2, hp⟩

/-- `bernoulliMeasure p hp` is Mathlib's `ProbabilityTheory.bernoulliMeasure true false p`. -/
lemma bernoulliMeasure_eq (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliMeasure p hp = ProbabilityTheory.bernoulliMeasure true false ⟨p, p.2, hp⟩ := rfl

/-- The Bernoulli distribution is a probability measure. -/
instance (p : ℝ≥0) (hp : p ≤ 1) : IsProbabilityMeasure (bernoulliMeasure p hp) := by
  unfold bernoulliMeasure; infer_instance

@[simp] lemma bernoulliMeasure_apply_true (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliMeasure p hp {true} = (p : ℝ≥0∞) := by
  classical
  rw [bernoulliMeasure, ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton _)]
  simp only [Set.mem_singleton_iff, ite_true, Bool.false_eq_true, ite_false]
  rfl

@[simp] lemma bernoulliMeasure_apply_false (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliMeasure p hp {false} = ((1 - p : ℝ≥0) : ℝ≥0∞) := by
  classical
  rw [bernoulliMeasure, ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton _)]
  simp only [Set.mem_singleton_iff, Bool.true_eq_false, ite_false, ite_true]
  congr 1
  ext
  rw [NNReal.coe_sub hp]
  rfl

/-- The Bernoulli product measure on `ConfigSpace E`: the coordinates are independent and each is
`true` with probability `p` (`Measure.infinitePi` of `bernoulliMeasure p hp`). See also Mathlib's
`ProbabilityTheory.setBernoulli`, the same product measure on `Set E`. -/
noncomputable def bernoulliProductMeasure (p : ℝ≥0) (hp : p ≤ 1) :
    Measure (ConfigSpace E) :=
  Measure.infinitePi (fun _ : E => bernoulliMeasure p hp)

/-- The Bernoulli product measure is a probability measure. -/
instance (p : ℝ≥0) (hp : p ≤ 1) :
    IsProbabilityMeasure (bernoulliProductMeasure (E := E) p hp) := by
  unfold bernoulliProductMeasure; infer_instance

/-- On bond configurations `Sym2 V → Bool`, `bernoulliProductMeasure` is the bond percolation law
`MathlibExt.Probability.ProductBondPercolation.gbernoulliLaw`. -/
lemma bernoulliProductMeasure_eq_gbernoulliLaw {V : Type*} (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliProductMeasure (E := Sym2 V) p hp
      = MathlibExt.Probability.ProductBondPercolation.gbernoulliLaw (p : ℝ) p.2 hp := rfl

namespace bernoulliProductMeasure

variable {p : ℝ≥0} {hp : p ≤ 1}

/-- For finite `E`, the mass of a configuration is the product of its coordinate masses. -/
theorem apply_singleton [Fintype E] (ω : ConfigSpace E) :
    bernoulliProductMeasure (E := E) p hp {ω} = ∏ e, bernoulliMeasure p hp {ω e} := by
  unfold bernoulliProductMeasure
  rw [Measure.infinitePi_singleton_of_fintype]

/-- For finite `E`, the mass of a configuration is the product of its coordinate masses. -/
theorem real_singleton [Fintype E] (ω : ConfigSpace E) :
    (bernoulliProductMeasure (E := E) p hp).real {ω}
      = ∏ e, (bernoulliMeasure p hp).real {ω e} := by
  rw [Measure.real, apply_singleton, ENNReal.toReal_prod]
  rfl

/-- For finite `E`, the probability of an event is the sum of the masses of its configurations. -/
theorem real_eq_sum [Fintype E] [DecidableEq E] (S : Set (ConfigSpace E)) :
    (bernoulliProductMeasure (E := E) p hp).real S
      = ∑ ω : ConfigSpace E,
          S.indicator (fun _ => (1 : ℝ)) ω * (bernoulliProductMeasure (E := E) p hp).real {ω} := by
  classical
  set μ := bernoulliProductMeasure (E := E) p hp with hμ
  have key : μ.real S = ∑ ω ∈ Finset.univ.filter (· ∈ S), μ.real {ω} := by
    have h1 : μ S = ∑ ω ∈ Finset.univ.filter (· ∈ S), μ {ω} := by
      rw [sum_measure_singleton]; congr 1; ext x; simp
    rw [Measure.real, h1, ENNReal.toReal_sum (fun a _ => measure_ne_top _ _)]
    rfl
  rw [key, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases h : ω ∈ S
  · rw [if_pos h, Set.indicator_of_mem h]; ring
  · rw [if_neg h, Set.indicator_of_notMem h]; ring

/-- Configuration masses are nonnegative. -/
theorem real_singleton_nonneg (ω : ConfigSpace E) :
    0 ≤ (bernoulliProductMeasure (E := E) p hp).real {ω} :=
  ENNReal.toReal_nonneg

/-- For finite `E`, the configuration masses sum to `1`. -/
theorem sum_real_singleton [Fintype E] [DecidableEq E] :
    ∑ ω : ConfigSpace E, (bernoulliProductMeasure (E := E) p hp).real {ω} = 1 := by
  classical
  set μ := bernoulliProductMeasure (E := E) p hp with hμ
  have h : ∑ ω : ConfigSpace E, μ {ω} = μ Set.univ := by
    rw [← Finset.coe_univ, ← sum_measure_singleton]
  have h2 : ∑ ω : ConfigSpace E, μ.real {ω} = (μ Set.univ).toReal := by
    simp only [Measure.real]
    rw [← ENNReal.toReal_sum (fun a _ => measure_ne_top _ _), h]
  rw [h2, measure_univ, ENNReal.toReal_one]

/-- The configuration weights of a Bernoulli product measure are log-modular:
`w(a) w(b) = w(a ⊔ b) w(a ⊓ b)`. In particular they satisfy the FKG lattice condition. -/
theorem real_singleton_logModular [Fintype E] (a b : ConfigSpace E) :
    (bernoulliProductMeasure (E := E) p hp).real {a}
        * (bernoulliProductMeasure (E := E) p hp).real {b}
      = (bernoulliProductMeasure (E := E) p hp).real {a ⊔ b}
        * (bernoulliProductMeasure (E := E) p hp).real {a ⊓ b} := by
  have coord : ∀ (φ : Bool → ℝ) (x y : Bool), φ x * φ y = φ (x ⊔ y) * φ (x ⊓ y) := by
    intro φ x y
    rcases le_total x y with h | h
    · rw [sup_eq_right.mpr h, inf_eq_left.mpr h]; ring
    · rw [sup_eq_left.mpr h, inf_eq_right.mpr h]
  simp_rw [real_singleton]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun e _ => ?_)
  simp only [Pi.sup_apply, Pi.inf_apply]
  exact coord (fun b => (bernoulliMeasure p hp).real {b}) (a e) (b e)

end bernoulliProductMeasure

end StatMech

end

/-! Original Atlas module `MathlibExt.Probability.CorrelationInequalities.IncreasingEvent`. -/
section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-!
# Increasing events and the FKG lattice condition

This file sets up the order-theoretic vocabulary for correlation inequalities on the
configuration space `ConfigSpace E = E → Bool`, ordered coordinatewise (`false < true`).

An event is *increasing* if it is an upper set: whenever a configuration lies in the event, so
does every configuration obtained by opening further coordinates. A weight function
`π : ConfigSpace E → ℝ` satisfies the *FKG lattice condition* if
`π ω * π ω' ≤ π (ω ⊔ ω') * π (ω ⊓ ω')` for all `ω ω'`.

## Main definitions

* `StatMech.IsIncreasing`, `StatMech.IsDecreasing`: increasing (upper) and decreasing (lower)
  events; these are `IsUpperSet` and `IsLowerSet` on `ConfigSpace E`.
* `StatMech.FKGLatticeCondition`: the FKG lattice condition (log-supermodularity) of a weight.

## Main results

* `StatMech.isIncreasing_iff_indicator_monotone`: an event is increasing iff its real-valued
  indicator function is monotone.
* `StatMech.FKGLatticeCondition.of_logModular`: a log-modular weight (for example a product
  Bernoulli weight) satisfies the FKG lattice condition.

## References

* C. M. Fortuin, P. W. Kasteleyn, J. Ginibre, *Correlation inequalities on some partially ordered
  sets*, Comm. Math. Phys. 22 (1971).
-/

namespace StatMech

open ConfigSpace

variable {E : Type*}

/-- An event `A ⊆ ConfigSpace E` is *increasing* if it is an upper set for the coordinatewise
order: `ω ∈ A` and `ω ≤ ω'` imply `ω' ∈ A`. This is `IsUpperSet A`. -/
def IsIncreasing (A : Set (ConfigSpace E)) : Prop := IsUpperSet A

/-- An event `A ⊆ ConfigSpace E` is *decreasing* if it is a lower set for the coordinatewise
order. This is `IsLowerSet A`. -/
def IsDecreasing (A : Set (ConfigSpace E)) : Prop := IsLowerSet A

/-- The complement of an increasing event is decreasing (`IsUpperSet.compl`). -/
lemma IsIncreasing.compl {A : Set (ConfigSpace E)} (hA : IsIncreasing A) :
    IsDecreasing Aᶜ := IsUpperSet.compl hA

/-- The complement of a decreasing event is increasing (`IsLowerSet.compl`). -/
lemma IsDecreasing.compl {A : Set (ConfigSpace E)} (hA : IsDecreasing A) :
    IsIncreasing Aᶜ := IsLowerSet.compl hA

/-- The intersection of two increasing events is increasing (`IsUpperSet.inter`). -/
lemma IsIncreasing.inter {A B : Set (ConfigSpace E)}
    (hA : IsIncreasing A) (hB : IsIncreasing B) : IsIncreasing (A ∩ B) :=
  IsUpperSet.inter hA hB

/-- The union of two increasing events is increasing (`IsUpperSet.union`). -/
lemma IsIncreasing.union {A B : Set (ConfigSpace E)}
    (hA : IsIncreasing A) (hB : IsIncreasing B) : IsIncreasing (A ∪ B) :=
  IsUpperSet.union hA hB

/-- An intersection of increasing events is increasing (`isUpperSet_iInter`). -/
lemma isIncreasing_iInter {ι : Sort*} {A : ι → Set (ConfigSpace E)}
    (hA : ∀ i, IsIncreasing (A i)) : IsIncreasing (⋂ i, A i) :=
  isUpperSet_iInter hA

/-- The real indicator function of an increasing event is monotone. -/
lemma IsIncreasing.indicator_monotone {A : Set (ConfigSpace E)} (hA : IsIncreasing A) :
    Monotone (A.indicator (fun _ => (1 : ℝ))) := by
  intro x y hxy
  simp only [Set.indicator]
  split_ifs with hxA hyA
  · exact le_refl _
  · exact absurd (hA hxy hxA) hyA
  · exact zero_le_one
  · exact le_refl _

/-- An event is increasing iff its real indicator function is monotone. See also
`Set.monotone_mem`, the analogous statement for the `Prop`-valued membership predicate. -/
theorem isIncreasing_iff_indicator_monotone {A : Set (ConfigSpace E)} :
    IsIncreasing A ↔ Monotone (A.indicator (fun _ => (1 : ℝ))) := by
  refine ⟨IsIncreasing.indicator_monotone, fun h x y hxy hx => ?_⟩
  have h1 : A.indicator (fun _ => (1 : ℝ)) x = 1 := by rw [Set.indicator_of_mem hx]
  have hle := h hxy
  rw [h1] at hle
  by_contra hy
  rw [Set.indicator_of_notMem hy] at hle
  linarith

/-- The *FKG lattice condition* on a weight `π : ConfigSpace E → ℝ`:
`π ω * π ω' ≤ π (ω ⊔ ω') * π (ω ⊓ ω')` for all configurations `ω ω'`. For a positive weight this
is log-supermodularity. Mathlib's `fkg` and `holley` state it in the form
`π a * π b ≤ π (a ⊓ b) * π (a ⊔ b)`. -/
def FKGLatticeCondition (π : ConfigSpace E → ℝ) : Prop :=
  ∀ ω ω', π ω * π ω' ≤ π (ω ⊔ ω') * π (ω ⊓ ω')

/-- A log-modular weight, `π ω * π ω' = π (ω ⊔ ω') * π (ω ⊓ ω')`, satisfies the FKG lattice
condition. -/
lemma FKGLatticeCondition.of_logModular {π : ConfigSpace E → ℝ}
    (h : ∀ ω ω', π ω * π ω' = π (ω ⊔ ω') * π (ω ⊓ ω')) : FKGLatticeCondition π :=
  fun ω ω' => le_of_eq (h ω ω')

end StatMech

end

/-! Original Atlas module `MathlibExt.Probability.CorrelationInequalities.Pivotal`. -/
section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-!
# Opening and closing a coordinate; pivotal coordinates

For a configuration `ω : E → Bool` and a coordinate `e`, `setOpen e ω` and `setClosed e ω` are
`ω` with the value at `e` set to `true` and to `false`. A coordinate `e` is *pivotal* for an event
`A` at `ω` if changing the value at `e` changes whether the configuration is in `A`. Pivotality
is the quantity in Russo's formula and in the definition of influences.

## Main definitions

* `StatMech.setOpen`, `StatMech.setClosed`: `Function.update ω e true` and
  `Function.update ω e false`.
* `StatMech.IsPivotal e A ω`: `setOpen e ω ∈ A` and `setClosed e ω ∈ A` differ.

## Main results

* `StatMech.isPivotal_congr`: pivotality of `e` depends only on the values off `e`.
* `StatMech.isPivotal_iff_of_isIncreasing`: for an increasing event, `e` is pivotal iff the
  closed configuration is outside `A` and the opened configuration is inside `A`.
-/

namespace StatMech

open ConfigSpace Function

variable {E : Type*} [DecidableEq E]

/-- `setOpen e ω` is `ω` with coordinate `e` set to `true` (open). -/
def setOpen (e : E) (ω : ConfigSpace E) : ConfigSpace E := Function.update ω e true

/-- `setClosed e ω` is `ω` with coordinate `e` set to `false` (closed). -/
def setClosed (e : E) (ω : ConfigSpace E) : ConfigSpace E := Function.update ω e false

@[simp] lemma setOpen_self (e : E) (ω : ConfigSpace E) : setOpen e ω e = true :=
  Function.update_self _ _ _

@[simp] lemma setClosed_self (e : E) (ω : ConfigSpace E) : setClosed e ω e = false :=
  Function.update_self _ _ _

lemma setOpen_of_ne {e e' : E} (h : e' ≠ e) (ω : ConfigSpace E) :
    setOpen e ω e' = ω e' := Function.update_of_ne h _ _

lemma setClosed_of_ne {e e' : E} (h : e' ≠ e) (ω : ConfigSpace E) :
    setClosed e ω e' = ω e' := Function.update_of_ne h _ _

/-- Closing a coordinate gives a smaller configuration than opening it. -/
lemma setClosed_le_setOpen (e : E) (ω : ConfigSpace E) :
    setClosed e ω ≤ setOpen e ω := by
  unfold setClosed setOpen
  rw [update_le_update_iff']
  decide

/-- `setOpen e ω` depends only on the values of `ω` off `e`. -/
lemma setOpen_congr {e : E} {ω ω' : ConfigSpace E}
    (h : ∀ e', e' ≠ e → ω e' = ω' e') : setOpen e ω = setOpen e ω' := by
  funext e'
  by_cases he : e' = e
  · subst he; simp
  · rw [setOpen_of_ne he, setOpen_of_ne he, h e' he]

/-- `setClosed e ω` depends only on the values of `ω` off `e`. -/
lemma setClosed_congr {e : E} {ω ω' : ConfigSpace E}
    (h : ∀ e', e' ≠ e → ω e' = ω' e') : setClosed e ω = setClosed e ω' := by
  funext e'
  by_cases he : e' = e
  · subst he; simp
  · rw [setClosed_of_ne he, setClosed_of_ne he, h e' he]

@[simp] lemma setOpen_setClosed (e : E) (ω : ConfigSpace E) :
    setOpen e (setClosed e ω) = setOpen e ω := by
  unfold setOpen setClosed; rw [Function.update_idem]

@[simp] lemma setClosed_setOpen (e : E) (ω : ConfigSpace E) :
    setClosed e (setOpen e ω) = setClosed e ω := by
  unfold setOpen setClosed; rw [Function.update_idem]

@[simp] lemma setOpen_setOpen (e : E) (ω : ConfigSpace E) :
    setOpen e (setOpen e ω) = setOpen e ω := by
  unfold setOpen; rw [Function.update_idem]

@[simp] lemma setClosed_setClosed (e : E) (ω : ConfigSpace E) :
    setClosed e (setClosed e ω) = setClosed e ω := by
  unfold setClosed; rw [Function.update_idem]

/-- The coordinate `e` is *pivotal* for the event `A` at `ω` if exactly one of `setOpen e ω` and
`setClosed e ω` lies in `A`. The condition does not depend on `ω e`. -/
def IsPivotal (e : E) (A : Set (ConfigSpace E)) (ω : ConfigSpace E) : Prop :=
  (setOpen e ω ∈ A) ≠ (setClosed e ω ∈ A)

/-- Pivotality with the two sides swapped. -/
lemma isPivotal_comm (e : E) (A : Set (ConfigSpace E)) (ω : ConfigSpace E) :
    IsPivotal e A ω ↔ (setClosed e ω ∈ A) ≠ (setOpen e ω ∈ A) :=
  ⟨fun h => h.symm, fun h => h.symm⟩

/-- Pivotality of `e` depends only on the values of `ω` off `e`. -/
lemma isPivotal_congr {e : E} {A : Set (ConfigSpace E)} {ω ω' : ConfigSpace E}
    (h : ∀ e', e' ≠ e → ω e' = ω' e') : IsPivotal e A ω ↔ IsPivotal e A ω' := by
  unfold IsPivotal
  rw [setOpen_congr h, setClosed_congr h]

/-- Opening `e` does not change whether `e` is pivotal. -/
@[simp] lemma isPivotal_setOpen (e : E) (A : Set (ConfigSpace E)) (ω : ConfigSpace E) :
    IsPivotal e A (setOpen e ω) ↔ IsPivotal e A ω := by
  unfold IsPivotal; rw [setOpen_setOpen, setClosed_setOpen]

/-- Closing `e` does not change whether `e` is pivotal. -/
@[simp] lemma isPivotal_setClosed (e : E) (A : Set (ConfigSpace E)) (ω : ConfigSpace E) :
    IsPivotal e A (setClosed e ω) ↔ IsPivotal e A ω := by
  unfold IsPivotal; rw [setOpen_setClosed, setClosed_setClosed]

/-- For an increasing event `A`, the coordinate `e` is pivotal at `ω` iff `setClosed e ω ∉ A`
and `setOpen e ω ∈ A`. -/
theorem isPivotal_iff_of_isIncreasing {e : E} {A : Set (ConfigSpace E)}
    (hA : IsIncreasing A) (ω : ConfigSpace E) :
    IsPivotal e A ω ↔ (setClosed e ω ∉ A ∧ setOpen e ω ∈ A) := by
  have hle : setClosed e ω ≤ setOpen e ω := setClosed_le_setOpen e ω
  unfold IsPivotal
  constructor
  · intro h
    by_cases hc : setClosed e ω ∈ A
    · exact absurd (h.symm) (by simp [hc, hA hle hc])
    · refine ⟨hc, ?_⟩
      by_contra ho
      exact h (by simp [hc, ho])
  · rintro ⟨hc, ho⟩
    simp [hc, ho]

end StatMech

end

/-! Original Atlas module `CSLibExt.Complexity.BooleanFunctions.OSSS`. -/
section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# The OSSS inequality for decision trees

For a product probability measure on `{0, 1}^E` and a decision tree `T` computing a
Boolean function `f`, the O'Donnell–Saks–Schramm–Servedio inequality bounds the covariance
of `f` with any real function `g` by the influences of `g` weighted by the revealment of
`T`:
`Cov(f, g) ≤ ∑ᵢ δᵢ(T) Infᵢ(g)`, where `δᵢ(T)` is the probability that `T` queries
coordinate `i` and `Infᵢ(g) = 𝔼 |g(ω^{i ↦ 1}) - g(ω^{i ↦ 0})|`.

The product measure is given by a per-coordinate weight `ν : E → Bool → ℝ` (an
inhomogeneous product of Bernoulli measures), and expectations are finite sums.
The proof is by induction on the tree: conditioning on the root variable splits the
covariance into a martingale increment (`claimA`) and the covariances of the two subtrees
(`claimB`).

## Main definitions

* `StatMech.OSSS.expect`, `StatMech.OSSS.cov`, `StatMech.OSSS.var`: expectation,
  covariance and variance under the product weight `ν`.
* `StatMech.OSSS.IsProbWeight`: `ν e` is a probability vector on `Bool` for every `e`.
* `StatMech.OSSS.infl`: the influence `𝔼 |g(ω^{e ↦ 1}) - g(ω^{e ↦ 0})|` of coordinate `e`.
* `StatMech.OSSS.DecisionTree`: binary decision trees querying coordinates of `E`.
* `StatMech.OSSS.reveal`: the revealment `δₑ(T)`, the probability that `T` queries `e`.
* `StatMech.OSSS.bernoulliWeight`: the homogeneous Bernoulli(`p`) product weight.

## Main results

* `StatMech.OSSS.osss`: the OSSS covariance inequality for arbitrary product weights.
* `StatMech.OSSS.osss_var`: the variance form `Var(f) ≤ ∑ᵢ δᵢ(T) Infᵢ(f)`.
* `StatMech.OSSS.osss_bernoulli`: the special case of the Bernoulli(`p`) product measure.
* `StatMech.OSSS.infl_indicator_eq_pivotal`: for an event `A`, `Infₑ(1_A)` is the
  probability that `e` is pivotal for `A`.
* `StatMech.OSSS.expect_bernoulliWeight_eq_integral`: `expect (bernoulliWeight p)` is
  integration against `StatMech.bernoulliProductMeasure`.

## References

* R. O'Donnell, M. Saks, O. Schramm, R. A. Servedio, *Every decision tree has an
  influential variable*, FOCS 2005.
* H. Duminil-Copin, A. Raoufi, V. Tassion, *Sharp phase transition for the random-cluster
  and Potts models via decision trees*, Ann. of Math. 189 (2019).
-/


open scoped BigOperators
open Finset

namespace StatMech
namespace OSSS

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The probability `∏ₑ ν e (ω e)` of the configuration `ω` under the product weight `ν`. -/
noncomputable def weight (ν : E → Bool → ℝ) (ω : ConfigSpace E) : ℝ := ∏ e, ν e (ω e)

/-- The expectation `∑_ω weight ν ω * g ω` of `g` under the product weight `ν`. -/
noncomputable def expect (ν : E → Bool → ℝ) (g : ConfigSpace E → ℝ) : ℝ :=
  ∑ ω, weight ν ω * g ω

/-- `ν` is a product probability weight: each `ν e` is a probability vector on `Bool`. -/
structure IsProbWeight (ν : E → Bool → ℝ) : Prop where
  nonneg : ∀ e b, 0 ≤ ν e b
  normalized : ∀ e, ν e false + ν e true = 1

/-- The point mass at `b`, as a weight on `Bool`. Replacing `ν e` by `pt b` conditions on `ω e = b`.
-/
def pt (b : Bool) : Bool → ℝ := fun c => if c = b then 1 else 0

@[simp] lemma pt_self (b : Bool) : pt b b = 1 := by simp [pt]

lemma pt_apply (b c : Bool) : pt b c = if c = b then 1 else 0 := rfl

lemma weight_factor (ν : E → Bool → ℝ) (e : E) (ω : ConfigSpace E) :
    weight ν ω = ν e (ω e) * ∏ e' ∈ univ.erase e, ν e' (ω e') := by
  unfold weight
  rw [← Finset.prod_erase_mul univ _ (Finset.mem_univ e), mul_comm]

lemma restrict_update (ν : E → Bool → ℝ) (e : E) (ω : ConfigSpace E) (b : Bool) :
    (∏ e' ∈ univ.erase e, ν e' (Function.update ω e b e'))
      = ∏ e' ∈ univ.erase e, ν e' (ω e') := by
  apply Finset.prod_congr rfl
  intro e' he'
  rw [Function.update_of_ne (Finset.ne_of_mem_erase he')]

lemma weight_cond (ν : E → Bool → ℝ) (e : E) (b : Bool) (ω : ConfigSpace E) :
    weight (Function.update ν e (pt b)) ω
      = pt b (ω e) * ∏ e' ∈ univ.erase e, ν e' (ω e') := by
  rw [weight_factor (Function.update ν e (pt b)) e ω, Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro e' he'
  rw [Function.update_of_ne (Finset.ne_of_mem_erase he')]

lemma expect_cond (ν : E → Bool → ℝ) (e : E) (g : ConfigSpace E → ℝ) :
    expect ν g = ν e true * expect (Function.update ν e (pt true)) g
               + ν e false * expect (Function.update ν e (pt false)) g := by
  unfold expect
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  rw [weight_factor ν e ω, weight_cond ν e true ω, weight_cond ν e false ω]
  cases ω e <;>
    simp only [pt, Bool.false_eq_true, ite_false, ite_true, reduceCtorEq] <;> ring

lemma expect_add (ν : E → Bool → ℝ) (g h : ConfigSpace E → ℝ) :
    expect ν (fun ω => g ω + h ω) = expect ν g + expect ν h := by
  unfold expect
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun ω _ => by ring)

lemma expect_sub (ν : E → Bool → ℝ) (g h : ConfigSpace E → ℝ) :
    expect ν (fun ω => g ω - h ω) = expect ν g - expect ν h := by
  unfold expect
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun ω _ => by ring)

lemma expect_const_mul (ν : E → Bool → ℝ) (c : ℝ) (g : ConfigSpace E → ℝ) :
    expect ν (fun ω => c * g ω) = c * expect ν g := by
  unfold expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun ω _ => by ring)

lemma expect_mono {ν : E → Bool → ℝ} (hν : IsProbWeight ν) {g h : ConfigSpace E → ℝ}
    (hgh : ∀ ω, g ω ≤ h ω) : expect ν g ≤ expect ν h := by
  unfold expect
  apply Finset.sum_le_sum
  intro ω _
  have hw : 0 ≤ weight ν ω := Finset.prod_nonneg (fun e _ => hν.nonneg e (ω e))
  exact mul_le_mul_of_nonneg_left (hgh ω) hw

lemma expect_one {ν : E → Bool → ℝ} (hν : IsProbWeight ν) :
    expect ν (fun _ => 1) = 1 := by
  unfold expect
  simp only [mul_one]
  unfold weight
  rw [← Fintype.prod_sum]
  rw [Finset.prod_eq_one]
  intro e _
  rw [Fintype.sum_bool, add_comm]
  exact hν.normalized e

/-- The covariance `𝔼[f g] - 𝔼[f] 𝔼[g]` under the product weight `ν`. -/
noncomputable def cov (ν : E → Bool → ℝ) (f g : ConfigSpace E → ℝ) : ℝ :=
  expect ν (fun ω => f ω * g ω) - expect ν f * expect ν g

/-- The variance of `g` under the product weight `ν`. -/
noncomputable def var (ν : E → Bool → ℝ) (g : ConfigSpace E → ℝ) : ℝ := cov ν g g

/-- The influence of coordinate `e` on `g`: `𝔼 |g(ω^{e ↦ 1}) - g(ω^{e ↦ 0})|`. For the indicator of
  an event this is the probability that `e` is pivotal (`infl_indicator_eq_pivotal`).

  See also `BooleanCube.boolInfluence`, the uniform-measure influence `𝔼 ((f x - f x^{⊕i}) / 2)²`;
  for `0/1`-valued functions on the uniform cube the two differ by the factor `4`. -/
noncomputable def infl (ν : E → Bool → ℝ) (g : ConfigSpace E → ℝ) (e : E) : ℝ :=
  expect ν (fun ω => |g (setOpen e ω) - g (setClosed e ω)|)

/-- The conditional expectation of `g` given all coordinates except `e`. -/
noncomputable def condMean (ν : E → Bool → ℝ) (e : E) (g : ConfigSpace E → ℝ) :
    ConfigSpace E → ℝ :=
  fun ω => ν e true * g (setOpen e ω) + ν e false * g (setClosed e ω)

omit [Fintype E] in
lemma condMean_setOpen (ν : E → Bool → ℝ) (e : E) (g : ConfigSpace E → ℝ)
    (ω : ConfigSpace E) :
    condMean ν e g (setOpen e ω) = condMean ν e g ω := by
  unfold condMean
  rw [setOpen_setOpen, setClosed_setOpen]

omit [Fintype E] in
lemma condMean_setClosed (ν : E → Bool → ℝ) (e : E) (g : ConfigSpace E → ℝ)
    (ω : ConfigSpace E) :
    condMean ν e g (setClosed e ω) = condMean ν e g ω := by
  unfold condMean
  rw [setOpen_setClosed, setClosed_setClosed]

omit [Fintype E] in
lemma condMean_eq (ν : E → Bool → ℝ) (e : E) (g : ConfigSpace E → ℝ)
    (ω : ConfigSpace E) :
    condMean ν e g ω = ν e true * g (setOpen e ω) + ν e false * g (setClosed e ω) := rfl

/-- A binary decision tree on the variables `E`: a leaf outputs a Boolean value, and a node queries
  a variable and continues in the first subtree if it is `true` and in the second otherwise. -/
inductive DecisionTree (E : Type*) where
  | leaf : Bool → DecisionTree E
  | node : E → DecisionTree E → DecisionTree E → DecisionTree E

namespace DecisionTree

/-- The Boolean function computed by the decision tree. -/
def eval : DecisionTree E → ConfigSpace E → Bool
  | leaf b, _ => b
  | node e t f, ω => if ω e then eval t ω else eval f ω

/-- The set of variables the decision tree queries on input `ω`. -/
def queried : DecisionTree E → ConfigSpace E → Finset E
  | leaf _, _ => ∅
  | node e t f, ω => insert e (if ω e then queried t ω else queried f ω)

/-- The function computed by the decision tree, as a `0/1`-valued real function. -/
noncomputable def evalR (T : DecisionTree E) (ω : ConfigSpace E) : ℝ :=
  if T.eval ω then 1 else 0

omit [Fintype E] [DecidableEq E] in
lemma evalR_le_one (T : DecisionTree E) (ω : ConfigSpace E) : T.evalR ω ≤ 1 := by
  unfold evalR; split <;> norm_num

omit [Fintype E] [DecidableEq E] in
lemma evalR_nonneg (T : DecisionTree E) (ω : ConfigSpace E) : 0 ≤ T.evalR ω := by
  unfold evalR; split <;> norm_num

omit [Fintype E] in
lemma abs_evalR_diff_le_one (T : DecisionTree E) (e : E) (ω : ConfigSpace E) :
    |T.evalR (setOpen e ω) - T.evalR (setClosed e ω)| ≤ 1 := by
  have h1 := evalR_le_one T (setOpen e ω)
  have h2 := evalR_nonneg T (setOpen e ω)
  have h3 := evalR_le_one T (setClosed e ω)
  have h4 := evalR_nonneg T (setClosed e ω)
  rw [abs_le]; constructor <;> linarith

end DecisionTree

/-- The revealment `δₑ(T)`: the probability that the decision tree `T` queries the variable `e`. -/
noncomputable def reveal (ν : E → Bool → ℝ) (T : DecisionTree E) (e : E) : ℝ :=
  expect ν (fun ω => if e ∈ T.queried ω then (1 : ℝ) else 0)

open DecisionTree

lemma expect_cond_forces (ν : E → Bool → ℝ) (e : E) (b : Bool) (h : ConfigSpace E → ℝ) :
    expect (Function.update ν e (pt b)) h
      = expect (Function.update ν e (pt b)) (fun ω => h (Function.update ω e b)) := by
  unfold expect
  apply Finset.sum_congr rfl
  intro ω _
  rw [weight_cond ν e b ω]
  simp only []
  by_cases hb : ω e = b
  · have : Function.update ω e b = ω := by
      funext e'
      by_cases he : e' = e
      · subst he; simp [hb]
      · rw [Function.update_of_ne he]
    rw [this]
  · have h0 : pt b (ω e) = 0 := by simp [pt, hb]
    rw [h0]; ring

lemma reveal_root {ν : E → Bool → ℝ} (hν : IsProbWeight ν) (e : E) (t f : DecisionTree E) :
    reveal ν (.node e t f) e = 1 := by
  unfold reveal
  have : (fun ω => if e ∈ (DecisionTree.node e t f).queried ω then (1 : ℝ) else 0)
       = (fun _ => (1 : ℝ)) := by
    funext ω
    rw [if_pos]; unfold DecisionTree.queried; exact Finset.mem_insert_self e _
  rw [this, expect_one hν]

omit [Fintype E] in
lemma mem_queried_node_iff (e i : E) (hi : i ≠ e) (t f : DecisionTree E)
    (ω : ConfigSpace E) (b : Bool) (h : ω e = b) :
    (i ∈ (DecisionTree.node e t f).queried ω) ↔ (i ∈ (if b then t else f).queried ω) := by
  conv_lhs => unfold DecisionTree.queried
  rw [h, Finset.mem_insert]
  cases b <;> simp [hi]

lemma expect_indQ_node_cond (ν : E → Bool → ℝ) (e i : E) (hi : i ≠ e) (b : Bool)
    (t f : DecisionTree E) :
    expect (Function.update ν e (pt b))
        (fun ω => if i ∈ (DecisionTree.node e t f).queried ω then (1 : ℝ) else 0)
      = expect (Function.update ν e (pt b))
        (fun ω => if i ∈ (if b then t else f).queried ω then (1 : ℝ) else 0) := by
  rw [expect_cond_forces ν e b, expect_cond_forces ν e b
        (fun ω => if i ∈ (if b then t else f).queried ω then (1 : ℝ) else 0)]
  apply Finset.sum_congr rfl
  intro ω _
  simp only []
  congr 1
  have hωe : (Function.update ω e b) e = b := Function.update_self e b ω
  exact if_congr (mem_queried_node_iff e i hi t f _ b hωe) rfl rfl

lemma reveal_node_ne (ν : E → Bool → ℝ) (e i : E) (hi : i ≠ e) (t f : DecisionTree E) :
    reveal ν (.node e t f) i
      = ν e true * reveal (Function.update ν e (pt true)) t i
      + ν e false * reveal (Function.update ν e (pt false)) f i := by
  unfold reveal
  rw [expect_cond ν e]
  rw [expect_indQ_node_cond ν e i hi true t f, expect_indQ_node_cond ν e i hi false t f]
  simp only [ite_true, Bool.false_eq_true, ite_false]

lemma infl_cond (ν : E → Bool → ℝ) (e : E) (h : ConfigSpace E → ℝ) (i : E) :
    infl ν h i = ν e true * infl (Function.update ν e (pt true)) h i
               + ν e false * infl (Function.update ν e (pt false)) h i := by
  unfold infl
  exact expect_cond ν e _

lemma infl_condMean_self (ν : E → Bool → ℝ) (e : E) (g : ConfigSpace E → ℝ) :
    infl ν (condMean ν e g) e = 0 := by
  unfold infl
  have : (fun ω => |condMean ν e g (setOpen e ω) - condMean ν e g (setClosed e ω)|)
       = (fun _ => (0 : ℝ)) := by
    funext ω
    rw [condMean_setOpen, condMean_setClosed, sub_self, abs_zero]
  rw [this]
  unfold expect; simp

/-- The configuration `ω` with coordinate `e` flipped.

  See also `BooleanCube.flipCoord`, the same operation on `Fin n → Bool`. -/
def flipAt (e : E) (ω : ConfigSpace E) : ConfigSpace E := Function.update ω e (!(ω e))

omit [Fintype E] in
lemma flipAt_involutive (e : E) : Function.Involutive (flipAt e) := by
  intro ω; funext e'; unfold flipAt
  by_cases h : e' = e
  · subst h; simp
  · simp [Function.update_of_ne h]

omit [Fintype E] in
lemma flipAt_eval (e : E) (ω : ConfigSpace E) : flipAt e ω e = !(ω e) := by
  unfold flipAt; simp

omit [Fintype E] in
lemma flipAt_eval_ne (e e' : E) (he : e' ≠ e) (ω : ConfigSpace E) : flipAt e ω e' = ω e' := by
  unfold flipAt; rw [Function.update_of_ne he]

omit [Fintype E] in
lemma pt_not (b c : Bool) : pt b (!c) = pt (!b) c := by
  unfold pt; cases b <;> cases c <;> simp

lemma expect_cond_indep_flip (ν : E → Bool → ℝ) (e : E) (b : Bool) (k : ConfigSpace E → ℝ)
    (hk : ∀ ω, k (flipAt e ω) = k ω) :
    expect (Function.update ν e (pt b)) k = expect (Function.update ν e (pt (!b))) k := by
  unfold expect
  have hbij := Fintype.sum_bijective (flipAt e) (flipAt_involutive e).bijective
        (fun ω => weight (Function.update ν e (pt (!b))) (flipAt e ω) * k (flipAt e ω))
        (fun ω => weight (Function.update ν e (pt (!b))) ω * k ω)
        (fun ω => rfl)
  rw [← hbij]
  apply Finset.sum_congr rfl
  intro ω _
  rw [weight_cond ν e b ω, weight_cond ν e (!b) (flipAt e ω), hk]
  congr 1
  congr 1
  · rw [flipAt_eval, pt_not, Bool.not_not]
  · apply Finset.prod_congr rfl
    intro e' he'
    rw [flipAt_eval_ne e e' (Finset.ne_of_mem_erase he')]

omit [Fintype E] in
lemma setOpen_flipAt (e : E) (ω : ConfigSpace E) : setOpen e (flipAt e ω) = setOpen e ω := by
  unfold setOpen flipAt; rw [Function.update_idem]

omit [Fintype E] in
lemma setClosed_flipAt (e : E) (ω : ConfigSpace E) : setClosed e (flipAt e ω) = setClosed e ω := by
  unfold setClosed flipAt; rw [Function.update_idem]

lemma expect_condT_setOpen (ν : E → Bool → ℝ) (e : E) (h : ConfigSpace E → ℝ) :
    expect (Function.update ν e (pt true)) (fun ω => h (setOpen e ω))
      = expect (Function.update ν e (pt true)) h := by
  rw [expect_cond_forces ν e true (fun ω => h (setOpen e ω)),
      expect_cond_forces ν e true h]
  apply Finset.sum_congr rfl
  intro ω _
  simp only [setOpen, Function.update_idem]

lemma expect_setOpen {ν : E → Bool → ℝ} (hν : IsProbWeight ν) (e : E) (h : ConfigSpace E → ℝ) :
    expect ν (fun ω => h (setOpen e ω)) = expect (Function.update ν e (pt true)) h := by
  rw [expect_cond ν e (fun ω => h (setOpen e ω))]
  have hflip : expect (Function.update ν e (pt false)) (fun ω => h (setOpen e ω))
        = expect (Function.update ν e (pt true)) (fun ω => h (setOpen e ω)) := by
    have h2 := expect_cond_indep_flip ν e false (fun ω => h (setOpen e ω))
      (fun ω => by simp only [setOpen_flipAt])
    rw [h2]; norm_num
  rw [hflip, expect_condT_setOpen]
  have hsum : ν e false + ν e true = 1 := hν.normalized e
  have : ν e true * expect (Function.update ν e (pt true)) h
       + ν e false * expect (Function.update ν e (pt true)) h
       = (ν e true + ν e false) * expect (Function.update ν e (pt true)) h := by ring
  rw [this, add_comm (ν e true) (ν e false), hsum, one_mul]

lemma expect_condF_setClosed (ν : E → Bool → ℝ) (e : E) (h : ConfigSpace E → ℝ) :
    expect (Function.update ν e (pt false)) (fun ω => h (setClosed e ω))
      = expect (Function.update ν e (pt false)) h := by
  rw [expect_cond_forces ν e false (fun ω => h (setClosed e ω)),
      expect_cond_forces ν e false h]
  apply Finset.sum_congr rfl
  intro ω _
  simp only [setClosed, Function.update_idem]

lemma expect_setClosed {ν : E → Bool → ℝ} (hν : IsProbWeight ν) (e : E) (h : ConfigSpace E → ℝ) :
    expect ν (fun ω => h (setClosed e ω)) = expect (Function.update ν e (pt false)) h := by
  rw [expect_cond ν e (fun ω => h (setClosed e ω))]
  have hflip : expect (Function.update ν e (pt true)) (fun ω => h (setClosed e ω))
        = expect (Function.update ν e (pt false)) (fun ω => h (setClosed e ω)) := by
    have h2 := expect_cond_indep_flip ν e true (fun ω => h (setClosed e ω))
      (fun ω => by simp only [setClosed_flipAt])
    rw [h2]; norm_num
  rw [hflip, expect_condF_setClosed]
  have hsum : ν e false + ν e true = 1 := hν.normalized e
  have : ν e true * expect (Function.update ν e (pt false)) h
       + ν e false * expect (Function.update ν e (pt false)) h
       = (ν e true + ν e false) * expect (Function.update ν e (pt false)) h := by ring
  rw [this, add_comm (ν e true) (ν e false), hsum, one_mul]

omit [Fintype E] in
lemma setOpen_comm {e i : E} (h : i ≠ e) (ω : ConfigSpace E) :
    setOpen e (setOpen i ω) = setOpen i (setOpen e ω) := by
  unfold setOpen; rw [Function.update_comm h]

omit [Fintype E] in
lemma setClosed_setOpen_comm {e i : E} (h : i ≠ e) (ω : ConfigSpace E) :
    setClosed e (setOpen i ω) = setOpen i (setClosed e ω) := by
  unfold setClosed setOpen; rw [Function.update_comm h]

omit [Fintype E] in
lemma setOpen_setClosed_comm {e i : E} (h : i ≠ e) (ω : ConfigSpace E) :
    setOpen e (setClosed i ω) = setClosed i (setOpen e ω) := by
  unfold setOpen setClosed; rw [Function.update_comm h]

omit [Fintype E] in
lemma setClosed_comm {e i : E} (h : i ≠ e) (ω : ConfigSpace E) :
    setClosed e (setClosed i ω) = setClosed i (setClosed e ω) := by
  unfold setClosed; rw [Function.update_comm h]

lemma infl_eq_expect_H (ν : E → Bool → ℝ) (g : ConfigSpace E → ℝ) (i : E) :
    infl ν g i = expect ν (fun ω => |g (setOpen i ω) - g (setClosed i ω)|) := rfl

lemma infl_condMean_le {ν : E → Bool → ℝ} (hν : IsProbWeight ν) (e i : E) (hi : i ≠ e)
    (g : ConfigSpace E → ℝ) :
    infl ν (condMean ν e g) i ≤ infl ν g i := by
  set H : ConfigSpace E → ℝ := fun ω => |g (setOpen i ω) - g (setClosed i ω)| with hH
  have step : infl ν (condMean ν e g) i
      ≤ ν e true * expect ν (fun ω => H (setOpen e ω))
      + ν e false * expect ν (fun ω => H (setClosed e ω)) := by
    rw [infl_eq_expect_H]
    rw [← expect_const_mul ν (ν e true), ← expect_const_mul ν (ν e false), ← expect_add]
    apply expect_mono hν
    intro ω
    unfold condMean
    have e1 : setOpen e (setOpen i ω) = setOpen i (setOpen e ω) := setOpen_comm hi ω
    have e2 : setClosed e (setOpen i ω) = setOpen i (setClosed e ω) := setClosed_setOpen_comm hi ω
    have e3 : setOpen e (setClosed i ω) = setClosed i (setOpen e ω) := setOpen_setClosed_comm hi ω
    have e4 : setClosed e (setClosed i ω) = setClosed i (setClosed e ω) := setClosed_comm hi ω
    rw [e1, e2, e3, e4]
    have hreorg : ν e true * g (setOpen i (setOpen e ω)) + ν e false * g (setOpen i (setClosed e ω))
        - (ν e true * g (setClosed i (setOpen e ω)) + ν e false * g (setClosed i (setClosed e ω)))
        = ν e true * (g (setOpen i (setOpen e ω)) - g (setClosed i (setOpen e ω)))
        + ν e false * (g (setOpen i (setClosed e ω)) - g (setClosed i (setClosed e ω))) := by ring
    rw [hreorg]
    have habs := abs_add_le
        (ν e true * (g (setOpen i (setOpen e ω)) - g (setClosed i (setOpen e ω))))
                         (ν e false
                             * (g (setOpen i (setClosed e ω)) - g (setClosed i (setClosed e ω))))
    refine le_trans habs ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hν.nonneg e true), abs_of_nonneg (hν.nonneg e false)]
  rw [expect_setOpen hν e H, expect_setClosed hν e H] at step
  rw [infl_cond ν e g i] at *
  have hT : infl (Function.update ν e (pt true)) g i = expect
      (Function.update ν e (pt true)) H := rfl
  have hF : infl (Function.update ν e (pt false)) g i = expect
      (Function.update ν e (pt false)) H := rfl
  rw [hT, hF]
  exact step

lemma expect_cond_eq_of_indep {ν : E → Bool → ℝ} (hν : IsProbWeight ν) (e : E) (b : Bool)
    (k : ConfigSpace E → ℝ)
    (hk : ∀ ω, k (flipAt e ω) = k ω) :
    expect (Function.update ν e (pt b)) k = expect ν k := by
  rw [expect_cond ν e k]
  have hflip : expect (Function.update ν e (pt false)) k = expect
      (Function.update ν e (pt true)) k := by
    have := expect_cond_indep_flip ν e false k hk
    rw [this]; norm_num
  have hflip2 : expect (Function.update ν e (pt true)) k = expect
      (Function.update ν e (pt b)) k := by
    cases b with
    | true => rfl
    | false => exact hflip.symm
  rw [hflip, ← hflip2]
  have hsum : ν e false + ν e true = 1 := hν.normalized e
  have : ν e true * expect (Function.update ν e (pt true)) k
       + ν e false * expect (Function.update ν e (pt true)) k
       = (ν e true + ν e false) * expect (Function.update ν e (pt true)) k := by ring
  rw [this, add_comm (ν e true) (ν e false), hsum, one_mul]

lemma expect_condMean {ν : E → Bool → ℝ} (hν : IsProbWeight ν) (e : E) (g : ConfigSpace E → ℝ) :
    expect ν (condMean ν e g) = expect ν g := by
  have h1 : expect ν (condMean ν e g)
      = expect ν (fun ω => ν e true * g (setOpen e ω))
      + expect ν (fun ω => ν e false * g (setClosed e ω)) := by
    rw [← expect_add ν (fun ω => ν e true * g (setOpen e ω))
          (fun ω => ν e false * g (setClosed e ω))]
    rfl
  rw [h1, expect_const_mul ν (ν e true) (fun ω => g (setOpen e ω)),
      expect_const_mul ν (ν e false) (fun ω => g (setClosed e ω)),
      expect_setOpen hν, expect_setClosed hν, ← expect_cond ν e g]

omit [Fintype E] in
lemma diff_flip (e : E) (g : ConfigSpace E → ℝ) (ω : ConfigSpace E) :
    (g (setOpen e (flipAt e ω)) - g (setClosed e (flipAt e ω)))
      = g (setOpen e ω) - g (setClosed e ω) := by
  rw [setOpen_flipAt, setClosed_flipAt]

lemma expect_fluct_condT {ν : E → Bool → ℝ} (hν : IsProbWeight ν) (e : E)
    (F g : ConfigSpace E → ℝ) :
    expect (Function.update ν e (pt true)) (fun ω => F ω * (g ω - condMean ν e g ω))
      = ν e false * expect ν (fun ω =>
          F (setOpen e ω) * (g (setOpen e ω) - g (setClosed e ω))) := by
  rw [expect_cond_forces ν e true (fun ω => F ω * (g ω - condMean ν e g ω))]
  have hint : ∀ ω : ConfigSpace E,
      F (Function.update ω e true) * (g (Function.update ω e true)
        - condMean ν e g (Function.update ω e true))
      = ν e false * (F (setOpen e ω) * (g (setOpen e ω) - g (setClosed e ω))) := by
    intro ω
    have hO : Function.update ω e true = setOpen e ω := rfl
    rw [hO]
    have hcm : condMean ν e g (setOpen e ω) = condMean ν e g ω := condMean_setOpen ν e g ω
    rw [hcm]
    unfold condMean
    have hsum : ν e false + ν e true = 1 := hν.normalized e
    have hnt : ν e true = 1 - ν e false := by linarith
    rw [hnt]; ring
  have heq : (fun ω => F (Function.update ω e true) * (g (Function.update ω e true)
        - condMean ν e g (Function.update ω e true)))
      = (fun ω => ν e false * (F (setOpen e ω) * (g (setOpen e ω) - g (setClosed e ω)))) := by
    funext ω; exact hint ω
  rw [heq]
  rw [expect_const_mul (Function.update ν e (pt true)) (ν e false)
        (fun ω => F (setOpen e ω) * (g (setOpen e ω) - g (setClosed e ω)))]
  congr 1
  exact expect_cond_eq_of_indep hν e true _
    (fun ω => by simp only [setOpen_flipAt, setClosed_flipAt])

lemma expect_fluct_condF {ν : E → Bool → ℝ} (hν : IsProbWeight ν) (e : E)
    (F g : ConfigSpace E → ℝ) :
    expect (Function.update ν e (pt false)) (fun ω => F ω * (g ω - condMean ν e g ω))
      = (- ν e true) * expect ν (fun ω =>
          F (setClosed e ω) * (g (setOpen e ω) - g (setClosed e ω))) := by
  rw [expect_cond_forces ν e false (fun ω => F ω * (g ω - condMean ν e g ω))]
  have hint : ∀ ω : ConfigSpace E,
      F (Function.update ω e false) * (g (Function.update ω e false)
        - condMean ν e g (Function.update ω e false))
      = (- ν e true) * (F (setClosed e ω) * (g (setOpen e ω) - g (setClosed e ω))) := by
    intro ω
    have hC : Function.update ω e false = setClosed e ω := rfl
    rw [hC]
    have hcm : condMean ν e g (setClosed e ω) = condMean ν e g ω := condMean_setClosed ν e g ω
    rw [hcm]
    unfold condMean
    have hsum : ν e false + ν e true = 1 := hν.normalized e
    have hnf : ν e false = 1 - ν e true := by linarith
    rw [hnf]; ring
  have heq : (fun ω => F (Function.update ω e false) * (g (Function.update ω e false)
        - condMean ν e g (Function.update ω e false)))
      = (fun ω => (- ν e true) * (F (setClosed e ω) * (g (setOpen e ω) - g (setClosed e ω)))) := by
    funext ω; exact hint ω
  rw [heq]
  rw [expect_const_mul (Function.update ν e (pt false)) (- ν e true)
        (fun ω => F (setClosed e ω) * (g (setOpen e ω) - g (setClosed e ω)))]
  congr 1
  exact expect_cond_eq_of_indep hν e false _
    (fun ω => by simp only [setOpen_flipAt, setClosed_flipAt])

lemma expect_fluctuation {ν : E → Bool → ℝ} (hν : IsProbWeight ν) (e : E)
    (F g : ConfigSpace E → ℝ) :
    expect ν (fun ω => F ω * (g ω - condMean ν e g ω))
      = ν e true * ν e false
        * expect ν (fun ω =>
            (F (setOpen e ω) - F (setClosed e ω))
            * (g (setOpen e ω) - g (setClosed e ω))) := by
  rw [expect_cond ν e (fun ω => F ω * (g ω - condMean ν e g ω))]
  rw [expect_fluct_condT hν e F g, expect_fluct_condF hν e F g]
  have hsplit : expect ν (fun ω =>
        (F (setOpen e ω) - F (setClosed e ω)) * (g (setOpen e ω) - g (setClosed e ω)))
      = expect ν (fun ω => F (setOpen e ω) * (g (setOpen e ω) - g (setClosed e ω)))
      - expect ν (fun ω => F (setClosed e ω) * (g (setOpen e ω) - g (setClosed e ω))) := by
    rw [← expect_sub]
    apply Finset.sum_congr rfl
    intro ω _; ring
  rw [hsplit]; ring

lemma expect_zero (ν : E → Bool → ℝ) : expect ν (fun _ => 0) = 0 := by
  unfold expect; simp

lemma infl_nonneg {ν : E → Bool → ℝ} (hν : IsProbWeight ν) (g : ConfigSpace E → ℝ)
    (i : E) : 0 ≤ infl ν g i := by
  unfold infl
  rw [← expect_zero ν]
  apply expect_mono hν
  intro ω; exact abs_nonneg _

/-- Root step of the OSSS induction: the covariance of a function whose discrete derivative in `e`
  is bounded by `1` with the martingale increment `g - 𝔼[g | ω_{≠e}]` is at most `Infₑ(g)`. -/
lemma claimA {ν : E → Bool → ℝ} (hν : IsProbWeight ν) (e : E) (F g : ConfigSpace E → ℝ)
    (hF : ∀ ω, |F (setOpen e ω) - F (setClosed e ω)| ≤ 1) :
    cov ν F (fun ω => g ω - condMean ν e g ω) ≤ infl ν g e := by
  unfold cov
  have hzero : expect ν (fun ω => g ω - condMean ν e g ω) = 0 := by
    rw [expect_sub, expect_condMean hν, sub_self]
  rw [hzero, mul_zero, sub_zero]
  rw [expect_fluctuation hν e F g]
  have hTF : 0 ≤ ν e true := hν.nonneg e true
  have hFF : 0 ≤ ν e false := hν.nonneg e false
  have hprod : 0 ≤ ν e true * ν e false := mul_nonneg hTF hFF
  have hle1 : ν e true * ν e false ≤ 1 := by
    have h1 : ν e true ≤ 1 := by have := hν.normalized e; linarith
    have h2 : ν e false ≤ 1 := by have := hν.normalized e; linarith
    nlinarith [mul_nonneg hTF hFF]
  calc ν e true * ν e false
          * expect ν
              (fun ω => (F (setOpen e ω) - F (setClosed e ω))
                  * (g (setOpen e ω) - g (setClosed e ω)))
      ≤ ν e true * ν e false
          * expect ν (fun ω => |g (setOpen e ω) - g (setClosed e ω)|) := by
        apply mul_le_mul_of_nonneg_left _ hprod
        apply expect_mono hν
        intro ω
        calc (F (setOpen e ω) - F (setClosed e ω)) * (g (setOpen e ω) - g (setClosed e ω))
            ≤ |(F (setOpen e ω) - F (setClosed e ω)) *
                (g (setOpen e ω) - g (setClosed e ω))| := le_abs_self _
          _ = |F (setOpen e ω) - F (setClosed e ω)| * |g (setOpen e ω) - g
              (setClosed e ω)| := abs_mul _ _
          _ ≤ 1 * |g (setOpen e ω) - g (setClosed e ω)| := by
                apply mul_le_mul_of_nonneg_right (hF ω) (abs_nonneg _)
          _ = |g (setOpen e ω) - g (setClosed e ω)| := one_mul _
    _ = ν e true * ν e false * infl ν g e := rfl
    _ ≤ 1 * infl ν g e := by
        apply mul_le_mul_of_nonneg_right hle1 (infl_nonneg hν g e)
    _ = infl ν g e := one_mul _

lemma cov_add_right (ν : E → Bool → ℝ) (F g h : ConfigSpace E → ℝ) :
    cov ν F (fun ω => g ω + h ω) = cov ν F g + cov ν F h := by
  unfold cov
  have h1 : expect ν (fun ω => F ω * (g ω + h ω))
      = expect ν (fun ω => F ω * g ω) + expect ν (fun ω => F ω * h ω) := by
    rw [← expect_add]; apply Finset.sum_congr rfl; intro ω _; ring
  rw [h1, expect_add]; ring

lemma cov_decomp (ν : E → Bool → ℝ) (e : E) (F g : ConfigSpace E → ℝ) :
    cov ν F g = cov ν F (fun ω => g ω - condMean ν e g ω) + cov ν F (condMean ν e g) := by
  rw [← cov_add_right]
  congr 1
  funext ω; ring

omit [Fintype E] [DecidableEq E] in
lemma evalR_node_of_eq (e : E) (t f : DecisionTree E) (ω : ConfigSpace E) (b : Bool)
    (h : ω e = b) :
    (DecisionTree.node e t f).evalR ω = (if b then t else f).evalR ω := by
  unfold DecisionTree.evalR
  cases b with
  | true => simp only [DecisionTree.eval, h, ite_true]
  | false => simp only [DecisionTree.eval, h, Bool.false_eq_true, ite_false]

lemma expect_evalR_node_cond (ν : E → Bool → ℝ) (e : E) (b : Bool) (t f : DecisionTree E)
    (h : ConfigSpace E → ℝ) :
    expect (Function.update ν e (pt b)) (fun ω => (DecisionTree.node e t f).evalR ω * h ω)
      = expect (Function.update ν e (pt b)) (fun ω => (if b then t else f).evalR ω * h ω) := by
  rw [expect_cond_forces ν e b (fun ω => (DecisionTree.node e t f).evalR ω * h ω),
      expect_cond_forces ν e b (fun ω => (if b then t else f).evalR ω * h ω)]
  apply Finset.sum_congr rfl
  intro ω _
  simp only []
  have hωe : (Function.update ω e b) e = b := Function.update_self e b ω
  rw [evalR_node_of_eq e t f _ b hωe]

/-- Subtree step of the OSSS induction: for `G` independent of the root variable `e`, the covariance
  with a tree rooted at `e` splits into the covariances with the two subtrees under the
  conditioned weights. -/
lemma claimB {ν : E → Bool → ℝ} (hν : IsProbWeight ν) (e : E) (t f : DecisionTree E)
    (G : ConfigSpace E → ℝ)
    (hG : ∀ ω, G (flipAt e ω) = G ω) :
    cov ν (DecisionTree.node e t f).evalR G
      = ν e true * cov (Function.update ν e (pt true)) t.evalR G
      + ν e false * cov (Function.update ν e (pt false)) f.evalR G := by
  unfold cov
  have hprodexp : expect ν (fun ω => (DecisionTree.node e t f).evalR ω * G ω)
      = ν e true * expect (Function.update ν e (pt true)) (fun ω => t.evalR ω * G ω)
      + ν e false * expect (Function.update ν e (pt false)) (fun ω => f.evalR ω * G ω) := by
    rw [expect_cond ν e (fun ω => (DecisionTree.node e t f).evalR ω * G ω)]
    rw [expect_evalR_node_cond ν e true t f G, expect_evalR_node_cond ν e false t f G]
    simp only [ite_true, Bool.false_eq_true, ite_false]
  have hFexp : expect ν (DecisionTree.node e t f).evalR
      = ν e true * expect (Function.update ν e (pt true)) t.evalR
      + ν e false * expect (Function.update ν e (pt false)) f.evalR := by
    have h0 : expect ν (DecisionTree.node e t f).evalR
        = expect ν (fun ω => (DecisionTree.node e t f).evalR ω * (fun _ => (1 : ℝ)) ω) := by
      apply Finset.sum_congr rfl; intro ω _; simp
    rw [h0, expect_cond ν e]
    rw [expect_evalR_node_cond ν e true t f (fun _ => 1),
        expect_evalR_node_cond ν e false t f (fun _ => 1)]
    simp only [ite_true, Bool.false_eq_true, ite_false, mul_one]
  have hGT : expect (Function.update ν e (pt true)) G = expect ν G :=
    expect_cond_eq_of_indep hν e true G hG
  have hGF : expect (Function.update ν e (pt false)) G = expect ν G :=
    expect_cond_eq_of_indep hν e false G hG
  rw [hprodexp, hFexp, hGT, hGF]
  ring

omit [Fintype E] in
lemma condMean_flipAt (ν : E → Bool → ℝ) (e : E) (g : ConfigSpace E → ℝ) (ω : ConfigSpace E) :
    condMean ν e g (flipAt e ω) = condMean ν e g ω := by
  unfold condMean
  rw [setOpen_flipAt, setClosed_flipAt]

lemma infl_condMean_cond_eq {ν : E → Bool → ℝ} (hν : IsProbWeight ν) (e i : E) (hi : i ≠ e)
    (b : Bool)
    (g : ConfigSpace E → ℝ) :
    infl (Function.update ν e (pt b)) (condMean ν e g) i = infl ν (condMean ν e g) i := by
  unfold infl
  apply expect_cond_eq_of_indep hν e b
  intro ω
  have hei : e ≠ i := Ne.symm hi
  have h1 : setOpen i (flipAt e ω) = flipAt e (setOpen i ω) := by
    unfold setOpen flipAt
    rw [Function.update_comm hi, Function.update_of_ne hei]
  have h2 : setClosed i (flipAt e ω) = flipAt e (setClosed i ω) := by
    unfold setClosed flipAt
    rw [Function.update_comm hi, Function.update_of_ne hei]
  rw [h1, h2, condMean_flipAt, condMean_flipAt]

lemma expect_nonneg {ν : E → Bool → ℝ} (hν : IsProbWeight ν) {g : ConfigSpace E → ℝ}
    (hg : ∀ ω, 0 ≤ g ω) :
    0 ≤ expect ν g := by
  rw [← expect_zero ν]; exact expect_mono hν hg

lemma reveal_nonneg {ν : E → Bool → ℝ} (hν : IsProbWeight ν) (T : DecisionTree E)
    (i : E) : 0 ≤ reveal ν T i := by
  unfold reveal
  apply expect_nonneg hν
  intro ω; split <;> norm_num

omit [Fintype E] in
lemma isProbWeight_cond {ν : E → Bool → ℝ} (hν : IsProbWeight ν) (e : E) (b : Bool) :
    IsProbWeight (Function.update ν e (pt b)) := by
  constructor
  · intro e' b'
    by_cases h : e' = e
    · subst h; rw [Function.update_self]; unfold pt; split <;> norm_num
    · rw [Function.update_of_ne h]; exact hν.nonneg e' b'
  · intro e'
    by_cases h : e' = e
    · subst h; rw [Function.update_self]; unfold pt; cases b <;> norm_num
    · rw [Function.update_of_ne h]; exact hν.normalized e'

lemma infl_condMean_self' (μ ν : E → Bool → ℝ) (e : E) (g : ConfigSpace E → ℝ) :
    infl μ (condMean ν e g) e = 0 := by
  unfold infl
  have : (fun ω => |condMean ν e g (setOpen e ω) - condMean ν e g (setClosed e ω)|)
       = (fun _ => (0 : ℝ)) := by
    funext ω
    rw [condMean_setOpen, condMean_setClosed, sub_self, abs_zero]
  rw [this]
  unfold expect; simp

lemma recombine_term {ν : E → Bool → ℝ} (hν : IsProbWeight ν) (e i : E) (t f : DecisionTree E)
    (g : ConfigSpace E → ℝ) :
    ν e true * (reveal (Function.update ν e (pt true)) t i
                  * infl (Function.update ν e (pt true)) (condMean ν e g) i)
    + ν e false * (reveal (Function.update ν e (pt false)) f i
                  * infl (Function.update ν e (pt false)) (condMean ν e g) i)
      = reveal ν (.node e t f) i * infl ν (condMean ν e g) i := by
  by_cases hi : i = e
  · subst hi
    rw [infl_condMean_self' (Function.update ν i (pt true)) ν i g,
        infl_condMean_self' (Function.update ν i (pt false)) ν i g,
        infl_condMean_self' ν ν i g]
    ring
  · rw [infl_condMean_cond_eq hν e i hi true g, infl_condMean_cond_eq hν e i hi false g,
        reveal_node_ne ν e i hi t f]
    ring

lemma recombine {ν : E → Bool → ℝ} (hν : IsProbWeight ν) (e : E) (t f : DecisionTree E)
    (g : ConfigSpace E → ℝ) :
    ν e true * (∑ i, reveal (Function.update ν e (pt true)) t i
                      * infl (Function.update ν e (pt true)) (condMean ν e g) i)
    + ν e false * (∑ i, reveal (Function.update ν e (pt false)) f i
                      * infl (Function.update ν e (pt false)) (condMean ν e g) i)
      = ∑ i, reveal ν (.node e t f) i * infl ν (condMean ν e g) i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact recombine_term hν e i t f g

lemma cov_condMean_bound {ν : E → Bool → ℝ} (hν : IsProbWeight ν) (e : E) (t f : DecisionTree E)
    (g : ConfigSpace E → ℝ)
    (IHt : ∀ μ, IsProbWeight μ → ∀ h : ConfigSpace E → ℝ,
        cov μ t.evalR h ≤ ∑ i, reveal μ t i * infl μ h i)
    (IHf : ∀ μ, IsProbWeight μ → ∀ h : ConfigSpace E → ℝ,
        cov μ f.evalR h ≤ ∑ i, reveal μ f i * infl μ h i) :
    cov ν (DecisionTree.node e t f).evalR (condMean ν e g)
      ≤ ∑ i, reveal ν (.node e t f) i * infl ν (condMean ν e g) i := by
  set G := condMean ν e g with hG
  have hGflip : ∀ ω, G (flipAt e ω) = G ω := condMean_flipAt ν e g
  rw [claimB hν e t f G hGflip]
  have hT := IHt (Function.update ν e (pt true)) (isProbWeight_cond hν e true) G
  have hF := IHf (Function.update ν e (pt false)) (isProbWeight_cond hν e false) G
  have hcomb : ν e true * cov (Function.update ν e (pt true)) t.evalR G
             + ν e false * cov (Function.update ν e (pt false)) f.evalR G
      ≤ ν e true * (∑ i, reveal (Function.update ν e (pt true)) t i
                        * infl (Function.update ν e (pt true)) G i)
      + ν e false * (∑ i, reveal (Function.update ν e (pt false)) f i
                        * infl (Function.update ν e (pt false)) G i) := by
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left hT (hν.nonneg e true)
    · exact mul_le_mul_of_nonneg_left hF (hν.nonneg e false)
  refine hcomb.trans ?_
  rw [recombine hν e t f g]

lemma reveal_infl_condMean_le {ν : E → Bool → ℝ} (hν : IsProbWeight ν) (e i : E)
    (t f : DecisionTree E)
    (g : ConfigSpace E → ℝ) :
    reveal ν (.node e t f) i * infl ν (condMean ν e g) i
      ≤ reveal ν (.node e t f) i * infl ν g i := by
  apply mul_le_mul_of_nonneg_left _ (reveal_nonneg hν _ i)
  by_cases hi : i = e
  · subst hi
    rw [infl_condMean_self' ν ν i g]
    exact infl_nonneg hν g i
  · exact infl_condMean_le hν e i hi g

/-- The OSSS covariance inequality, stated for all product weights at once so that it can be proved
  by induction on the decision tree. Use `osss` for the usual argument order. -/
theorem osss_cov (T : DecisionTree E) :
    ∀ ν, IsProbWeight ν → ∀ g : ConfigSpace E → ℝ,
      cov ν T.evalR g ≤ ∑ i, reveal ν T i * infl ν g i := by
  induction T with
  | leaf b =>
    intro ν hν g
    have hconst : ∀ ω : ConfigSpace E, (DecisionTree.leaf b).evalR ω =
        (if b then (1 : ℝ) else 0) := fun ω => rfl
    have hcov : cov ν (DecisionTree.leaf b).evalR g = 0 := by
      unfold cov
      have h1 : expect ν (fun ω => (DecisionTree.leaf b).evalR ω * g ω)
          = (if b then (1 : ℝ) else 0) * expect ν g := by
        rw [← expect_const_mul ν (if b then (1 : ℝ) else 0) g]
        apply Finset.sum_congr rfl; intro ω _; simp only []; rw [hconst ω]
      have h2 : expect ν (DecisionTree.leaf b).evalR = (if b then (1 : ℝ) else 0) := by
        have : (DecisionTree.leaf b).evalR =
            (fun _ : ConfigSpace E => (if b then (1 : ℝ) else 0)) := by
          funext ω; rw [hconst ω]
        rw [this]
        rw [show (fun _ : ConfigSpace E => (if b then (1 : ℝ) else 0))
              = (fun ω => (if b then (1 : ℝ) else 0) * (fun _ => (1 : ℝ)) ω) from by funext; simp]
        rw [expect_const_mul, expect_one hν, mul_one]
      rw [h1, h2]; ring
    have hrev : ∀ i, reveal ν (DecisionTree.leaf b) i = 0 := by
      intro i
      unfold reveal
      have : (fun ω => if i ∈ (DecisionTree.leaf b).queried ω then (1 : ℝ) else 0)
           = (fun _ => (0 : ℝ)) := by
        funext ω
        rw [if_neg]
        unfold DecisionTree.queried
        exact Finset.notMem_empty i
      rw [this, expect_zero]
    rw [hcov]
    apply Finset.sum_nonneg
    intro i _
    rw [hrev i, zero_mul]
  | node e t f IHt IHf =>
    intro ν hν g
    rw [cov_decomp ν e (DecisionTree.node e t f).evalR g]
    have hA : cov ν (DecisionTree.node e t f).evalR (fun ω => g ω - condMean ν e g ω)
        ≤ infl ν g e := by
      apply claimA hν e (DecisionTree.node e t f).evalR g
      intro ω
      exact (DecisionTree.node e t f).abs_evalR_diff_le_one e ω
    have hB := cov_condMean_bound hν e t f g IHt IHf
    have hB2 : cov ν (DecisionTree.node e t f).evalR (condMean ν e g)
        ≤ ∑ i ∈ Finset.univ.erase e, reveal ν (.node e t f) i * infl ν g i := by
      refine hB.trans ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e)]
      have he0 : reveal ν (.node e t f) e * infl ν (condMean ν e g) e = 0 := by
        rw [infl_condMean_self' ν ν e g, mul_zero]
      rw [he0, zero_add]
      apply Finset.sum_le_sum
      intro i _
      exact reveal_infl_condMean_le hν e i t f g
    rw [← Finset.add_sum_erase Finset.univ
          (fun i => reveal ν (.node e t f) i * infl ν g i) (Finset.mem_univ e)]
    have hrev_e : reveal ν (.node e t f) e = 1 := reveal_root hν e t f
    rw [hrev_e, one_mul]
    exact add_le_add hA hB2

/-- **OSSS inequality** (O'Donnell, Saks, Schramm, Servedio, *Every decision tree has an influential
  variable*, FOCS 2005): if the decision tree `T` computes `f`, then `Var(f) ≤ ∑ᵢ δᵢ(T) Infᵢ(f)`
  under every product probability measure. -/
theorem osss_var {ν : E → Bool → ℝ} (hν : IsProbWeight ν) (T : DecisionTree E) :
    var ν T.evalR ≤ ∑ i, reveal ν T i * infl ν T.evalR i :=
  osss_cov T ν hν T.evalR

/-- **OSSS inequality**, covariance form (O'Donnell, Saks, Schramm, Servedio, *Every decision tree
  has an influential variable*, FOCS 2005; in this form Duminil-Copin, Raoufi, Tassion, Ann. of
  Math. 2019): if the decision tree `T` computes the Boolean function `f`, then for every real
  function `g` and every product probability measure, `Cov(f, g) ≤ ∑ᵢ δᵢ(T) Infᵢ(g)`, where
  `Infᵢ(g) = 𝔼 |g(ω^{i ↦ 1}) - g(ω^{i ↦ 0})|`.

  This is `osss_cov` with the weight and its hypothesis as leading arguments. -/
theorem osss {ν : E → Bool → ℝ} (hν : IsProbWeight ν) (T : DecisionTree E) (g : ConfigSpace E → ℝ) :
    cov ν T.evalR g ≤ ∑ i, reveal ν T i * infl ν g i :=
  osss_cov T ν hν g

/-- The Bernoulli(`p`) product weight: every coordinate is `true` with probability `p`. -/
noncomputable def bernoulliWeight (p : ℝ) : E → Bool → ℝ :=
  fun _ b => if b then p else 1 - p

omit [Fintype E] [DecidableEq E] in
lemma bernoulliWeight_isProbWeight {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbWeight (E := E) (bernoulliWeight p) := by
  constructor
  · intro e b; unfold bernoulliWeight; cases b <;> simp <;> linarith
  · intro e; unfold bernoulliWeight; simp

/-- The OSSS inequality for the Bernoulli(`p`) product measure. -/
theorem osss_bernoulli {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (T : DecisionTree E) (g : ConfigSpace E → ℝ) :
    cov (bernoulliWeight p) T.evalR g
      ≤ ∑ i, reveal (bernoulliWeight p) T i * infl (bernoulliWeight p) g i :=
  osss_cov T (bernoulliWeight p) (bernoulliWeight_isProbWeight hp0 hp1) g

omit [Fintype E] in
lemma abs_indicator_diff_eq_pivotal (A : Set (ConfigSpace E)) (e : E) (ω : ConfigSpace E) :
    |A.indicator (fun _ => (1 : ℝ)) (setOpen e ω) - A.indicator (fun _ => (1 : ℝ)) (setClosed e ω)|
      = {ω | IsPivotal e A ω}.indicator (fun _ => (1 : ℝ)) ω := by
  by_cases hp : IsPivotal e A ω
  · rw [Set.indicator_of_mem (show ω ∈ {ω | IsPivotal e A ω} from hp)]
    unfold IsPivotal at hp
    by_cases hO : setOpen e ω ∈ A <;> by_cases hC : setClosed e ω ∈ A <;>
      simp_all [Set.indicator_of_mem, Set.indicator_of_notMem]
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | IsPivotal e A ω} from hp)]
    unfold IsPivotal at hp
    by_cases hO : setOpen e ω ∈ A <;> by_cases hC : setClosed e ω ∈ A <;>
      simp_all [Set.indicator_of_mem, Set.indicator_of_notMem]

/-- The influence of `e` on the indicator of `A` is the probability that `e` is pivotal for `A`. -/
theorem infl_indicator_eq_pivotal (ν : E → Bool → ℝ) (A : Set (ConfigSpace E)) (e : E) :
    infl ν (A.indicator (fun _ => (1 : ℝ))) e
      = expect ν ({ω | IsPivotal e A ω}.indicator (fun _ => (1 : ℝ))) := by
  unfold infl
  apply Finset.sum_congr rfl
  intro ω _
  simp only []
  rw [abs_indicator_diff_eq_pivotal]

open MeasureTheory in
/-- The Bernoulli(`p`) product weight computes integrals against
`StatMech.bernoulliProductMeasure`, the corresponding product probability measure. -/
theorem expect_bernoulliWeight_eq_integral (p : NNReal) (hp : p ≤ 1) (g : ConfigSpace E → ℝ) :
    expect (bernoulliWeight (p : ℝ)) g = ∫ ω, g ω ∂(bernoulliProductMeasure p hp) := by
  rw [integral_fintype (f := g) (.of_finite)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [smul_eq_mul, bernoulliProductMeasure.real_singleton]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  cases ω e
  · simp only [bernoulliWeight, Bool.false_eq_true, ↓reduceIte, Measure.real,
      bernoulliMeasure_apply_false]
    rw [ENNReal.coe_toReal, NNReal.coe_sub hp, NNReal.coe_one]
  · simp [bernoulliWeight, Measure.real]

end OSSS
end StatMech

end

/-! Original Atlas module `CSLibExt.Complexity.BooleanFunctions.Poincare`. -/
section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# A Poincaré inequality from the OSSS inequality

Applying the OSSS inequality to the full decision tree, which queries every variable, gives a
Poincaré-type inequality for Boolean functions under any product probability measure on
`{0, 1}^E`: the variance of `1_A` is at most the sum over `e` of the probability that `e` is
pivotal for `A`. This form omits the factor `pₑ(1 - pₑ) ≤ 1/4` of the sharp Efron–Stein
bound.

## Main definitions

* `StatMech.OSSS.Poincare.fullTree`: the decision tree that queries the variables of a list in
  order and then outputs the value of a Boolean function.
* `StatMech.OSSS.Poincare.fullTreeUniv`: the full tree over all variables of a finite type.

## Main results

* `StatMech.OSSS.Poincare.poincare`: `Var(1_A) ≤ ∑ₑ Infₑ(1_A)` for every product measure.
* `StatMech.OSSS.Poincare.poincare_cov`: `Cov(1_A, g) ≤ ∑ₑ Infₑ(g)` for every real `g`.
* `StatMech.OSSS.Poincare.poincare_bernoulli`: the Bernoulli(`p`) product case.

See also `BooleanCube.boolVariance_le_boolTotalInfluence` (uniform measure, sharp constant) and
`efron_stein_finite_iid` (the Efron–Stein inequality for finite i.i.d. products), which are
stronger in their settings.
-/


open scoped BigOperators
open Finset

namespace StatMech
namespace OSSS
namespace Poincare

open DecisionTree

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The decision tree that queries the variables of `l` in order and then outputs the value of `φ`
  at the configuration that agrees with the answers on `l` and is `false` elsewhere. It computes
  `φ` when `φ` depends only on the variables in `l` (`eval_fullTree`). -/
def fullTree (φ : ConfigSpace E → Bool) : List E → DecisionTree E
  | [] => .leaf (φ (fun _ => false))
  | (e :: l) =>
      .node e (fullTree (fun ω => φ (setOpen e ω)) l)
              (fullTree (fun ω => φ (setClosed e ω)) l)

/-- `φ` depends only on the coordinates in the list `l`. -/
def InsensOutside (φ : ConfigSpace E → Bool) (l : List E) : Prop :=
  ∀ ω ω', (∀ e ∈ l, ω e = ω' e) → φ ω = φ ω'

omit [Fintype E] in
lemma eval_fullTree (φ : ConfigSpace E → Bool) (l : List E)
    (h : InsensOutside φ l) (ω : ConfigSpace E) :
    (fullTree φ l).eval ω = φ ω := by
  induction l generalizing φ with
  | nil =>
      simp only [fullTree, DecisionTree.eval]
      exact h (fun _ => false) ω (by intro e he; simp at he)
  | cons e l ih =>
      simp only [fullTree, DecisionTree.eval]
      by_cases he : ω e = true
      · rw [if_pos he]
        have hins : InsensOutside (fun ω => φ (setOpen e ω)) l := by
          intro a b hab
          apply h
          intro x hx
          rcases List.mem_cons.1 hx with h1 | h1
          · subst h1; simp [setOpen]
          · by_cases hxe : x = e
            · subst hxe; simp [setOpen]
            · rw [setOpen_of_ne hxe, setOpen_of_ne hxe]; exact hab x h1
        rw [ih _ hins]
        congr 1
        funext x
        by_cases hxe : x = e
        · subst hxe; simp [setOpen, he]
        · rw [setOpen_of_ne hxe]
      · rw [if_neg he]
        have he' : ω e = false := by simpa using he
        have hins : InsensOutside (fun ω => φ (setClosed e ω)) l := by
          intro a b hab
          apply h
          intro x hx
          rcases List.mem_cons.1 hx with h1 | h1
          · subst h1; simp [setClosed]
          · by_cases hxe : x = e
            · subst hxe; simp [setClosed]
            · rw [setClosed_of_ne hxe, setClosed_of_ne hxe]; exact hab x h1
        rw [ih _ hins]
        congr 1
        funext x
        by_cases hxe : x = e
        · subst hxe; simp [setClosed, he']
        · rw [setClosed_of_ne hxe]

omit [Fintype E] in
lemma mem_queried_fullTree (e : E) (φ : ConfigSpace E → Bool) (l : List E)
    (he : e ∈ l) (ω : ConfigSpace E) :
    e ∈ (fullTree φ l).queried ω := by
  induction l generalizing φ ω with
  | nil => exact absurd he (by simp)
  | cons a l ih =>
      simp only [fullTree, DecisionTree.queried]
      rcases List.mem_cons.1 he with h1 | h1
      · subst h1; exact Finset.mem_insert_self e _
      · apply Finset.mem_insert_of_mem
        by_cases hae : ω a = true
        · rw [if_pos hae]; exact ih (fun ω => φ (setOpen a ω)) h1 ω
        · rw [if_neg hae]; exact ih (fun ω => φ (setClosed a ω)) h1 ω

/-- The decision tree that queries every variable and then outputs the value of `φ`; it computes `φ`
  and has revealment `1` at every variable. -/
noncomputable def fullTreeUniv (φ : ConfigSpace E → Bool) : DecisionTree E :=
  fullTree φ (Finset.univ.toList)

lemma eval_fullTreeUniv (φ : ConfigSpace E → Bool) (ω : ConfigSpace E) :
    (fullTreeUniv φ).eval ω = φ ω := by
  apply eval_fullTree
  intro a b hab
  congr 1
  funext e
  exact hab e (by simp)

lemma evalR_fullTreeUniv (φ : ConfigSpace E → Bool) (ω : ConfigSpace E) :
    (fullTreeUniv φ).evalR ω = if φ ω then (1 : ℝ) else 0 := by
  unfold DecisionTree.evalR
  rw [eval_fullTreeUniv]

lemma mem_queried_fullTreeUniv (e : E) (φ : ConfigSpace E → Bool) (ω : ConfigSpace E) :
    e ∈ (fullTreeUniv φ).queried ω :=
  mem_queried_fullTree e φ _ (by simp) ω

lemma reveal_fullTreeUniv {ν : E → Bool → ℝ} (hν : IsProbWeight ν)
    (φ : ConfigSpace E → Bool) (e : E) :
    reveal ν (fullTreeUniv φ) e = 1 := by
  unfold reveal
  have hone : (fun ω => if e ∈ (fullTreeUniv φ).queried ω then (1 : ℝ) else 0)
      = (fun _ => (1 : ℝ)) := by
    funext ω
    rw [if_pos (mem_queried_fullTreeUniv e φ ω)]
  rw [hone, expect_one hν]

/-- Poincaré inequality for Boolean functions under a product measure: `Var(1_A) ≤ ∑ₑ Infₑ(1_A)`,
  where `Infₑ(1_A)` is the probability that `e` is pivotal. This is the OSSS inequality for the
  full decision tree; it is weaker than the Efron–Stein inequality `Var(f) ≤ ∑ₑ pₑ(1 - pₑ) 𝔼[(∂ₑ
  f)²]` by the factor `pₑ(1 - pₑ) ≤ 1/4`. -/
theorem poincare {ν : E → Bool → ℝ} (hν : IsProbWeight ν) (φ : ConfigSpace E → Bool) :
    var ν (fun ω => if φ ω then (1 : ℝ) else 0)
      ≤ ∑ e, infl ν (fun ω => if φ ω then (1 : ℝ) else 0) e := by
  have hfun : (fun ω => if φ ω then (1 : ℝ) else 0) = (fullTreeUniv φ).evalR := by
    funext ω; rw [evalR_fullTreeUniv]
  rw [hfun]
  refine (osss_var hν (fullTreeUniv φ)).trans ?_
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro e _
  rw [reveal_fullTreeUniv hν φ e, one_mul]

/-- Covariance form of `poincare`: `Cov(1_A, g) ≤ ∑ₑ Infₑ(g)` for every real function `g`. -/
theorem poincare_cov {ν : E → Bool → ℝ} (hν : IsProbWeight ν) (φ : ConfigSpace E → Bool)
    (g : ConfigSpace E → ℝ) :
    cov ν (fun ω => if φ ω then (1 : ℝ) else 0) g ≤ ∑ e, infl ν g e := by
  have hfun : (fun ω => if φ ω then (1 : ℝ) else 0) = (fullTreeUniv φ).evalR := by
    funext ω; rw [evalR_fullTreeUniv]
  rw [hfun]
  refine (osss hν (fullTreeUniv φ) g).trans ?_
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro e _
  rw [reveal_fullTreeUniv hν φ e, one_mul]

/-- `poincare` for the Bernoulli(`p`) product measure. -/
theorem poincare_bernoulli {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (φ : ConfigSpace E → Bool) :
    var (bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0)
      ≤ ∑ e, infl (bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0) e :=
  poincare (bernoulliWeight_isProbWeight hp0 hp1) φ

end Poincare
end OSSS
end StatMech

end

/-! Original Atlas module `CSLibExt.Complexity.BooleanFunctions.KKL.KKLInequality`. -/
section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# The KKL inequality: statement and elementary bounds

This file defines total and maximal influence for product measures on `{0, 1}^E` and states
the Kahn–Kalai–Linial inequality in the logarithmic form
`c · Var(1_A) · log (1 / maxₑ Infₑ(1_A)) ≤ ∑ₑ Infₑ(1_A)`
as the predicate `StatMech.Probability.KKLHypercontractive p c` on the Bernoulli(`p`)
product measure, quantified over all finite nonempty index types and all Boolean functions.
Since `∑ₑ Infₑ ≤ |E| · maxₑ Infₑ`, the predicate gives the classical conclusion that some
variable has influence of order `Var(1_A) · log |E| / |E|`.

The predicate is proved for `p = 1/2` with `c = 2` in
`StatMech.Probability.fsr_pbiased_endpoint`; the constant `c = 0` is trivial
(`kkl_hypercontractive_zero`).

## Main definitions

* `StatMech.Probability.totalInfl`: the total influence `∑ₑ Infₑ(g)`.
* `StatMech.Probability.maxInfl`: the maximal influence `maxₑ Infₑ(g)`.
* `StatMech.Probability.KKLHypercontractive`: the KKL inequality with constant `c` for the
  Bernoulli(`p`) product measure.

## Main results

* `StatMech.Probability.kkl_inequality_total`, `StatMech.Probability.kkl_inequality_max`: the
  KKL inequality in total- and maximal-influence form, given `KKLHypercontractive p c`.
* `StatMech.Probability.kkl_var_le_quarter`: `Var(1_A) ≤ 1/4`.

## References

* J. Kahn, G. Kalai, N. Linial, *The influence of variables on Boolean functions*, FOCS 1988.
* D. Falik, A. Samorodnitsky, *Edge-isoperimetric inequalities and influences*, Combin. Probab.
  Comput. 16 (2007).
-/


open scoped BigOperators
open Finset

namespace StatMech
namespace Probability

open StatMech.OSSS

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The total influence `∑ₑ Infₑ(g)` of `g` under the product weight `ν`. -/
noncomputable def totalInfl (ν : E → Bool → ℝ) (g : ConfigSpace E → ℝ) : ℝ :=
  ∑ e, OSSS.infl ν g e

theorem kkl_totalInfl_nonneg {ν : E → Bool → ℝ} (hν : IsProbWeight ν)
    (g : ConfigSpace E → ℝ) : 0 ≤ totalInfl ν g :=
  Finset.sum_nonneg (fun e _ => OSSS.infl_nonneg hν g e)

/-- The maximal influence `maxₑ Infₑ(g)` of `g` under the product weight `ν`. -/
noncomputable def maxInfl [Nonempty E] (ν : E → Bool → ℝ) (g : ConfigSpace E → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (OSSS.infl ν g)

theorem kkl_infl_le_maxInfl [Nonempty E] (ν : E → Bool → ℝ) (g : ConfigSpace E → ℝ)
    (e : E) : OSSS.infl ν g e ≤ maxInfl ν g :=
  Finset.le_sup' _ (Finset.mem_univ e)

theorem kkl_exists_maxInfl [Nonempty E] (ν : E → Bool → ℝ) (g : ConfigSpace E → ℝ) :
    ∃ e, OSSS.infl ν g e = maxInfl ν g := by
  unfold maxInfl
  obtain ⟨e, _, he⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := E)) (OSSS.infl ν g)
  exact ⟨e, he.symm⟩

theorem kkl_maxInfl_nonneg [Nonempty E] {ν : E → Bool → ℝ} (hν : IsProbWeight ν)
    (g : ConfigSpace E → ℝ) : 0 ≤ maxInfl ν g := by
  obtain ⟨e, he⟩ := kkl_exists_maxInfl ν g
  rw [← he]; exact OSSS.infl_nonneg hν g e

theorem kkl_maxInfl_ge_avg [Nonempty E] (ν : E → Bool → ℝ) (g : ConfigSpace E → ℝ) :
    totalInfl ν g ≤ (Fintype.card E : ℝ) * maxInfl ν g := by
  unfold totalInfl
  calc ∑ e, OSSS.infl ν g e
      ≤ ∑ _e : E, maxInfl ν g := by
        apply Finset.sum_le_sum; intro e _; exact kkl_infl_le_maxInfl ν g e
    _ = (Fintype.card E : ℝ) * maxInfl ν g := by
        rw [Finset.sum_const, Finset.card_univ]; ring

theorem kkl_var_nonneg {ν : E → Bool → ℝ} (hν : IsProbWeight ν) (g : ConfigSpace E → ℝ) :
    0 ≤ OSSS.var ν g := by
  have hkey : OSSS.var ν g = OSSS.expect ν (fun ω => (g ω - OSSS.expect ν g) ^ 2) := by
    unfold OSSS.var OSSS.cov OSSS.expect
    have hsum1 : (∑ ω, OSSS.weight ν ω) = 1 := by
      have := OSSS.expect_one hν
      unfold OSSS.expect at this; simpa using this
    rw [Finset.sum_mul]
    have : ∀ ω, OSSS.weight ν ω * (g ω - (∑ ω', OSSS.weight ν ω' * g ω')) ^ 2
        = OSSS.weight ν ω * (g ω * g ω)
          - OSSS.weight ν ω * (2 * (∑ ω', OSSS.weight ν ω' * g ω')) * g ω
          + OSSS.weight ν ω * (∑ ω', OSSS.weight ν ω' * g ω') ^ 2 := by
      intro ω; ring
    simp only [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have e2 : (∑ ω, OSSS.weight ν ω * (2 * (∑ ω', OSSS.weight ν ω' * g ω')) * g ω)
        = 2 * (∑ ω', OSSS.weight ν ω' * g ω') * (∑ ω, OSSS.weight ν ω * g ω) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ω _; ring
    have e3 : (∑ ω, OSSS.weight ν ω * (∑ ω', OSSS.weight ν ω' * g ω') ^ 2)
        = (∑ ω', OSSS.weight ν ω' * g ω') ^ 2 := by
      rw [← Finset.sum_mul, hsum1, one_mul]
    rw [e2, e3]
    have hgg : ∀ ω, OSSS.weight ν ω * (g ω * g ω) = OSSS.weight ν ω * g ω ^ 2 := by
      intro ω; ring
    simp only [hgg]
    rw [← Finset.sum_mul]
    set S := ∑ ω, OSSS.weight ν ω * g ω with hS
    set Q := ∑ ω, OSSS.weight ν ω * g ω ^ 2 with hQ
    ring
  rw [hkey]
  unfold OSSS.expect
  apply Finset.sum_nonneg
  intro ω _
  have hw : 0 ≤ OSSS.weight ν ω :=
    Finset.prod_nonneg (fun e _ => hν.nonneg e (ω e))
  positivity

theorem kkl_var_indicator_eq (ν : E → Bool → ℝ) (φ : ConfigSpace E → Bool) :
    OSSS.var ν (fun ω => if φ ω then (1 : ℝ) else 0)
      = OSSS.expect ν (fun ω => if φ ω then (1 : ℝ) else 0)
        * (1 - OSSS.expect ν (fun ω => if φ ω then (1 : ℝ) else 0)) := by
  set f := fun ω => if φ ω then (1 : ℝ) else 0 with hf
  unfold OSSS.var OSSS.cov
  have hsq : (fun ω => f ω * f ω) = f := by
    funext ω; simp only [hf]; by_cases h : φ ω <;> simp [h]
  rw [hsq]; ring

theorem kkl_var_le_quarter (ν : E → Bool → ℝ) (φ : ConfigSpace E → Bool) :
    OSSS.var ν (fun ω => if φ ω then (1 : ℝ) else 0) ≤ 1 / 4 := by
  rw [kkl_var_indicator_eq]
  set m := OSSS.expect ν (fun ω => if φ ω then (1 : ℝ) else 0)
  nlinarith [sq_nonneg (m - 1 / 2)]

/-- The KKL inequality with constant `c` for the Bernoulli(`p`) product measure: for every finite
  nonempty index type `E` and every Boolean function `φ` on `{0, 1}^E`, `c · Var(φ) · log (1 /
  maxₑ Infₑ(φ)) ≤ ∑ₑ Infₑ(φ)`, with `Infₑ(φ)` the probability that `e` is pivotal.

  Despite its name, this is the conclusion of the KKL theorem, not a hypercontractivity estimate.
  It holds trivially for `c = 0` (`kkl_hypercontractive_zero`) and is proved for `p = 1/2`, `c =
  2` in `fsr_pbiased_endpoint`. When `maxₑ Infₑ(φ) = 0`, `log (1 / 0) = 0` in Lean and the
  inequality is trivial. -/
def KKLHypercontractive (p c : ℝ) : Prop :=
  ∀ {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (φ : ConfigSpace E → Bool),
    c * OSSS.var (bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0)
        * Real.log (1 / maxInfl (bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0))
      ≤ totalInfl (bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0)

/-- **Kahn–Kalai–Linial inequality**, total-influence form (J. Kahn, G. Kalai, N. Linial, *The
  influence of variables on Boolean functions*, FOCS 1988): under `KKLHypercontractive p c`, `c ·
  Var(φ) · log (1 / maxₑ Infₑ(φ)) ≤ ∑ₑ Infₑ(φ)`. -/
theorem kkl_inequality_total {p c : ℝ} (H : KKLHypercontractive p c)
    {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (φ : ConfigSpace E → Bool) :
    c * OSSS.var (bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0)
        * Real.log (1 / maxInfl (bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0))
      ≤ totalInfl (bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0) :=
  H φ

/-- **Kahn–Kalai–Linial inequality**, maximal-influence form (J. Kahn, G. Kalai, N. Linial, *The
  influence of variables on Boolean functions*, FOCS 1988): under `KKLHypercontractive p c`, `c ·
  Var(φ) · log (1 / δ) ≤ |E| · δ` with `δ = maxₑ Infₑ(φ)`, so `δ` is at least of order `Var(φ) ·
  log |E| / |E|`. -/
theorem kkl_inequality_max {p c : ℝ} (H : KKLHypercontractive p c)
    {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (φ : ConfigSpace E → Bool) :
    c * OSSS.var (bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0)
        * Real.log (1 / maxInfl (bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0))
      ≤ (Fintype.card E : ℝ)
          * maxInfl (bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0) :=
  le_trans (kkl_inequality_total H φ)
    (kkl_maxInfl_ge_avg (bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0))

/-- `KKLHypercontractive p 0` holds trivially, since total influence is nonnegative. -/
theorem kkl_hypercontractive_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    KKLHypercontractive p 0 := by
  intro E _ _ _ φ
  simp only [zero_mul]
  exact kkl_totalInfl_nonneg (bernoulliWeight_isProbWeight hp0 hp1) _

end Probability
end StatMech

end

/-! Original Atlas module `CSLibExt.Complexity.BooleanFunctions.KKL.KKLfromHC`. -/
section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Walsh–Fourier analysis on the uniform cube and the KKL reduction

Walsh–Fourier compatibility API on `{0, 1}^ι`, for an arbitrary finite index type `ι`.
The legacy convention `false ↦ 1`, `true ↦ -1` is retained for KKL consumers. Fourier
inversion, Parseval, variance, influence and noise identities reuse the canonical proofs in
`BooleanCube`: reindex coordinates with `Fintype.equivFin`, then use the parity bridge
`(-1)^{|S|}`. No finiteness or nonemptiness hypotheses are added to the basic characters.
The Bonami–Beckner inequality is transported from `Fin n` in the same way.

For Boolean functions, the canonical influence uses quarter squared flip differences.
`khc_infl_eq_four_boolInfluence` accounts for the factor `4` in event influence before
transporting the canonical Fourier weights. These weights reduce KKL at `p = 1/2` to
`khc_LogSobolevStep`.

## Main definitions

* `StatMech.Probability.khc_walshChar`: the Walsh character `χ_S`.
* `StatMech.Probability.khc_fourierCoeff`: the Fourier coefficient `f̂(S) = 𝔼[f χ_S]`.
* `StatMech.Probability.khc_reindex`: transport of a function along a bijection of index types.
* `StatMech.Probability.khc_LogSobolevStep`: the Fourier form of the KKL inequality at
  `p = 1/2`.

## Main results

* `StatMech.Probability.khc_fourier_expansion`, `StatMech.Probability.khc_parseval`: Fourier
  inversion and Parseval's identity.
* `StatMech.Probability.khc_hypercontractivity_general`: the Bonami–Beckner inequality on
  `{0, 1}^ι`.
* `StatMech.Probability.khc_var_eq_fourierWeight`,
  `StatMech.Probability.khc_totalInfl_eq_fourierWeight`: `Var(f) = ∑_{S ≠ ∅} f̂(S)²` and
  `∑ₑ Infₑ(1_A) = ∑_S 4 |S| f̂(S)²`.
* `StatMech.Probability.khc_KKL`: the Fourier form implies `KKLHypercontractive (1/2) c`.
* `StatMech.Probability.khc_walshChar_eq_cubeChi`,
  `StatMech.Probability.khc_fourierCoeff_eq_boolFourierCoeff`,
  `StatMech.Probability.khc_var_half_eq_boolVariance`: on `Fin n` these notions agree with
  `BooleanCube.cubeChi`, `BooleanCube.boolFourierCoeff` and `BooleanCube.boolVariance` (up to
  the sign `(-1)^{|S|}`, since `BooleanCube.cubeVal` sends `true` to `1`).

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014, Chapters 1,
  2 and 9.
* J. Kahn, G. Kalai, N. Linial, *The influence of variables on Boolean functions*, FOCS 1988.
-/


open scoped BigOperators
open Finset

namespace StatMech
namespace Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `±1` value of a bit: `false ↦ 1`, `true ↦ -1`. -/
def khc_sign (b : Bool) : ℝ := if b then -1 else 1

@[simp] theorem khc_sign_false : khc_sign false = 1 := rfl
@[simp] theorem khc_sign_true : khc_sign true = -1 := rfl

theorem khc_sign_sq (b : Bool) : khc_sign b * khc_sign b = 1 := by
  cases b <;> simp [khc_sign]

/-- The Walsh character `χ_S(x) = ∏_{i ∈ S} (-1)^{x i}` on `{0, 1}^ι`.

  This legacy sign convention is retained for KKL consumers; its proofs use
  `BooleanCube.cubeChi` through `khc_walshChar_eq_cubeChi`. -/
noncomputable def khc_walshChar (S : Finset ι) (x : ι → Bool) : ℝ :=
  ∏ i ∈ S, khc_sign (x i)

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem khc_walshChar_empty (x : ι → Bool) :
    khc_walshChar (∅ : Finset ι) x = 1 := by
  simp [khc_walshChar]

omit [Fintype ι] [DecidableEq ι] in
theorem khc_walshChar_sq (S : Finset ι) (x : ι → Bool) :
    (khc_walshChar S x) ^ 2 = 1 := by
  unfold khc_walshChar
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one (fun i _ => by rw [sq]; exact khc_sign_sq (x i))

omit [Fintype ι] in
theorem khc_walshChar_mul (S T : Finset ι) (x : ι → Bool) :
    khc_walshChar S x * khc_walshChar T x = khc_walshChar (symmDiff S T) x := by
  have key : ∀ V : Finset ι, V ⊆ S ∪ T →
      khc_walshChar V x = ∏ i ∈ S ∪ T, (if i ∈ V then khc_sign (x i) else 1) := fun V hV => by
    unfold khc_walshChar; rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hV]
  rw [key S Finset.subset_union_left, key T Finset.subset_union_right,
    key _ Finset.symmDiff_subset_union, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
    simp [hS, hT, Finset.mem_symmDiff, khc_sign_sq]

/-- The Fourier–Walsh coefficient `f̂(S) = 𝔼[f χ_S]` under the uniform measure.

  This retains the legacy signs; `khc_fourierCoeff_eq_boolFourierCoeff` transports
  the canonical Fourier identities used below. -/
noncomputable def khc_fourierCoeff (f : (ι → Bool) → ℝ) (S : Finset ι) : ℝ :=
  bnt_uexp (fun x => f x * khc_walshChar S x)

/-- The function `f` on `{0, 1}^ι` transported to `{0, 1}^κ` along the bijection `e : κ ≃ ι`. -/
noncomputable def khc_reindex {κ : Type*} (e : κ ≃ ι) (f : (ι → Bool) → ℝ) :
    (κ → Bool) → ℝ :=
  fun y => f (fun i => y (e.symm i))

/-- The bijection `{0, 1}^ι ≃ {0, 1}^κ` induced by `e : κ ≃ ι`. -/
def khc_cubeEquiv {κ : Type*} (e : κ ≃ ι) : (ι → Bool) ≃ (κ → Bool) :=
  Equiv.arrowCongr e.symm (Equiv.refl Bool)

theorem khc_uexp_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)
    (f : (ι → Bool) → ℝ) :
    bnt_uexp (khc_reindex e f) = bnt_uexp f := by
  unfold bnt_uexp khc_reindex
  rw [Fintype.card_congr e]
  congr 1
  symm
  apply Fintype.sum_equiv (khc_cubeEquiv e)
  intro x
  unfold khc_cubeEquiv
  congr 1
  funext i
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp,
    Equiv.symm_symm, id_eq, Equiv.apply_symm_apply]

theorem khc_qnorm_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (q : ℝ)
    (f : (ι → Bool) → ℝ) :
    bnt_qnorm q (khc_reindex e f) = bnt_qnorm q f := by
  unfold bnt_qnorm bnt_qnormPow
  congr 2
  rw [show (fun y => |khc_reindex e f y| ^ q) = khc_reindex e (fun x => |f x| ^ q) from rfl]
  rw [khc_uexp_reindex]

theorem khc_noiseOp_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (ρ : ℝ)
    (f : (ι → Bool) → ℝ) :
    bnt_noiseOp ρ (khc_reindex e f) = khc_reindex e (bnt_noiseOp ρ f) := by
  funext y
  unfold bnt_noiseOp khc_reindex bnt_noiseKernel
  symm
  apply Fintype.sum_equiv (khc_cubeEquiv e)
  intro w
  unfold khc_cubeEquiv
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp, Equiv.symm_symm, id_eq]
  congr 1
  · rw [← Equiv.prod_comp e (fun j => if (fun i => y (e.symm i)) j = w j then (1 + ρ) / 2 else
      (1 - ρ) / 2)]
    apply Finset.prod_congr rfl
    intro i _; simp [Equiv.symm_apply_apply]
  · congr 1; funext j; simp [Equiv.apply_symm_apply]

/-- On `Fin n`, the Walsh character is `BooleanCube.cubeChi` up to the sign `(-1)^{|S|}`:
`BooleanCube.cubeVal` sends `true` to `1`, while `khc_sign` sends it to `-1`. -/
theorem khc_walshChar_eq_cubeChi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    khc_walshChar S x = (-1) ^ S.card * BooleanCube.cubeChi n S x := by
  unfold khc_walshChar BooleanCube.cubeChi
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases x i <;> simp [khc_sign, BooleanCube.cubeVal]

/-- On `Fin n`, the Fourier coefficient is `BooleanCube.boolFourierCoeff` up to the sign
`(-1)^{|S|}`. -/
theorem khc_fourierCoeff_eq_boolFourierCoeff {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) :
    khc_fourierCoeff f S = (-1) ^ S.card * BooleanCube.boolFourierCoeff n f S := by
  unfold khc_fourierCoeff bnt_uexp BooleanCube.boolFourierCoeff
  rw [BooleanCube.card_boolCube, Fintype.card_fin, mul_div_assoc', Finset.mul_sum]
  simp only [khc_walshChar_eq_cubeChi, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- Reindexing a Walsh character reindexes its finite set of coordinates. -/
theorem khc_walshChar_reindex {κ : Type*} (e : ι ≃ κ) (S : Finset ι) :
    khc_reindex e.symm (khc_walshChar S) = khc_walshChar (e.finsetCongr S) := by
  funext x
  simp [khc_reindex, khc_walshChar, Equiv.finsetCongr_apply]

omit [Fintype ι] [DecidableEq ι] in
/-- Reindexing back at the corresponding cube point recovers the original value. -/
theorem khc_reindex_cubeEquiv {κ : Type*} (e : κ ≃ ι) (f : (ι → Bool) → ℝ)
    (x : ι → Bool) : khc_reindex e f (khc_cubeEquiv e x) = f x := by
  simp [khc_reindex, khc_cubeEquiv, Equiv.arrowCongr_apply, Function.comp_def]

/-- Fourier coefficients are unchanged when both the function and its index are reindexed. -/
theorem khc_fourierCoeff_reindex {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (f : (ι → Bool) → ℝ) (S : Finset ι) :
    khc_fourierCoeff (khc_reindex e.symm f) (e.finsetCongr S) = khc_fourierCoeff f S := by
  unfold khc_fourierCoeff
  rw [← khc_walshChar_reindex]
  exact khc_uexp_reindex e.symm (fun x => f x * khc_walshChar S x)

private theorem khc_phase_mul (k : ℕ) (a b : ℝ) :
    ((-1 : ℝ) ^ k * a) * ((-1) ^ k * b) = a * b := by
  rw [mul_mul_mul_comm, ← sq, ← pow_mul, mul_comm k 2, pow_mul]
  norm_num

private theorem khc_coeff_char_product {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) (x : Fin n → Bool) :
    khc_fourierCoeff f S * khc_walshChar S x =
      BooleanCube.boolFourierCoeff n f S * BooleanCube.cubeChi n S x := by
  rw [khc_fourierCoeff_eq_boolFourierCoeff, khc_walshChar_eq_cubeChi, khc_phase_mul]

private theorem khc_coeff_product {n : ℕ} (f g : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) :
    khc_fourierCoeff f S * khc_fourierCoeff g S =
      BooleanCube.boolFourierCoeff n f S * BooleanCube.boolFourierCoeff n g S := by
  rw [khc_fourierCoeff_eq_boolFourierCoeff, khc_fourierCoeff_eq_boolFourierCoeff,
    khc_phase_mul]

theorem khc_uexp_walshChar (S : Finset ι) :
    bnt_uexp (khc_walshChar S) = if S = ∅ then 1 else 0 := by
  let e := Fintype.equivFin ι
  rw [← khc_uexp_reindex e.symm, khc_walshChar_reindex]
  unfold bnt_uexp
  simp_rw [khc_walshChar_eq_cubeChi]
  rw [← Finset.mul_sum, BooleanCube.sum_cubeChi_eq_ite]
  by_cases hS : S = ∅ <;>
    simp [Equiv.finsetCongr_apply, hS]

theorem khc_orthonormal (S T : Finset ι) :
    bnt_uexp (fun x => khc_walshChar S x * khc_walshChar T x) = if S = T then 1 else 0 := by
  simp_rw [khc_walshChar_mul]
  rw [khc_uexp_walshChar]
  by_cases h : S = T
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro hsd
    exact h (symmDiff_eq_bot.mp (by simpa using hsd))

omit [DecidableEq ι] in
theorem khc_sum_walshChar_mul (x y : ι → Bool) :
    (∑ S : Finset ι, khc_walshChar S x * khc_walshChar S y)
      = if x = y then (2 ^ Fintype.card ι : ℝ) else 0 := by
  classical
  let e := Fintype.equivFin ι
  calc
    _ = ∑ S : Finset (Fin (Fintype.card ι)),
        khc_walshChar S (khc_cubeEquiv e.symm x) *
          khc_walshChar S (khc_cubeEquiv e.symm y) := by
      apply Fintype.sum_equiv e.finsetCongr
      intro S
      rw [← khc_walshChar_reindex, khc_reindex_cubeEquiv, khc_reindex_cubeEquiv]
    _ = _ := by
      simp_rw [khc_walshChar_eq_cubeChi, khc_phase_mul]
      rw [BooleanCube.sum_cubeChi_apply_mul_cubeChi_apply_eq_ite]
      simp only [Equiv.apply_eq_iff_eq]

/-- Fourier inversion: `f = ∑_S f̂(S) χ_S`. -/
theorem khc_fourier_expansion (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    (∑ S : Finset ι, khc_fourierCoeff f S * khc_walshChar S x) = f x := by
  let e := Fintype.equivFin ι
  calc
    _ = ∑ S : Finset (Fin (Fintype.card ι)),
        khc_fourierCoeff (khc_reindex e.symm f) S *
          khc_walshChar S (khc_cubeEquiv e.symm x) := by
      apply Fintype.sum_equiv e.finsetCongr
      intro S
      rw [khc_fourierCoeff_reindex e, ← khc_walshChar_reindex e,
        khc_reindex_cubeEquiv]
    _ = f x := by
      simp_rw [khc_coeff_char_product]
      rw [BooleanCube.sum_boolFourierCoeff_mul_cubeChi, khc_reindex_cubeEquiv]

theorem khc_uexp_finset_sum {κ : Type*} (s : Finset κ) (g : κ → (ι → Bool) → ℝ) :
    bnt_uexp (fun x => ∑ k ∈ s, g k x) = ∑ k ∈ s, bnt_uexp (g k) := by
  unfold bnt_uexp; simp_rw [Finset.sum_div]; rw [Finset.sum_comm]

theorem khc_uexp_const_mul (c : ℝ) (g : (ι → Bool) → ℝ) :
    bnt_uexp (fun x => c * g x) = c * bnt_uexp g := by
  unfold bnt_uexp; rw [← Finset.mul_sum, mul_div_assoc]

/-- Parseval's identity: `𝔼[f g] = ∑_S f̂(S) ĝ(S)`.

  Transported from `BooleanCube.expect_mul_eq_sum_boolFourierCoeff_mul`. -/
theorem khc_parseval (f g : (ι → Bool) → ℝ) :
    bnt_uexp (fun x => f x * g x)
      = ∑ S : Finset ι, khc_fourierCoeff f S * khc_fourierCoeff g S := by
  let e := Fintype.equivFin ι
  rw [← khc_uexp_reindex e.symm, bnt_uexp_eq_expect]
  change (𝔼 x, khc_reindex e.symm f x * khc_reindex e.symm g x) = _
  rw [BooleanCube.expect_mul_eq_sum_boolFourierCoeff_mul]
  symm
  apply Fintype.sum_equiv e.finsetCongr
  intro S
  rw [← khc_coeff_product, khc_fourierCoeff_reindex e,
    khc_fourierCoeff_reindex e]

theorem khc_parseval_sq (f : (ι → Bool) → ℝ) :
    bnt_uexp (fun x => (f x) ^ 2) = ∑ S : Finset ι, (khc_fourierCoeff f S) ^ 2 := by
  have h := khc_parseval f f
  simp_rw [← sq] at h
  exact h

theorem khc_noiseOp_const_mul (ρ c : ℝ) (g : (ι → Bool) → ℝ) :
    bnt_noiseOp ρ (fun x => c * g x) = fun x => c * bnt_noiseOp ρ g x := by
  funext x; unfold bnt_noiseOp; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y _; ring

theorem khc_noiseOp_walshChar_apply (ρ : ℝ) (S : Finset ι) (x : ι → Bool) :
    bnt_noiseOp ρ (khc_walshChar S) x = ρ ^ S.card * khc_walshChar S x := by
  let e := Fintype.equivFin ι
  let T := e.finsetCongr S
  have hchar : khc_walshChar T =
      fun y => (-1) ^ T.card * BooleanCube.cubeChi (Fintype.card ι) T y :=
    funext (khc_walshChar_eq_cubeChi T)
  rw [← khc_reindex_cubeEquiv e.symm (bnt_noiseOp ρ (khc_walshChar S)) x,
    ← khc_noiseOp_reindex, khc_walshChar_reindex]
  change bnt_noiseOp ρ (khc_walshChar T) (khc_cubeEquiv e.symm x) = _
  rw [hchar, khc_noiseOp_const_mul, bnt_noiseOp_eq_boolNoiseOp,
    BooleanCube.boolNoiseOp_cubeChi]
  calc
    _ = ρ ^ T.card *
        ((-1) ^ T.card * BooleanCube.cubeChi (Fintype.card ι) T
          (khc_cubeEquiv e.symm x)) := by ring
    _ = _ := by
      rw [← khc_walshChar_eq_cubeChi]
      change ρ ^ (e.finsetCongr S).card *
        khc_walshChar (e.finsetCongr S) (khc_cubeEquiv e.symm x) = _
      rw [← khc_walshChar_reindex, khc_reindex_cubeEquiv]
      simp only [Equiv.finsetCongr_apply, Finset.card_map]

theorem khc_noiseOp_finset_sum {κ : Type*} (ρ : ℝ) (s : Finset κ) (g : κ → (ι → Bool) → ℝ) :
    bnt_noiseOp ρ (fun x => ∑ k ∈ s, g k x) = fun x => ∑ k ∈ s, bnt_noiseOp ρ (g k) x := by
  funext x; unfold bnt_noiseOp; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]

/-- The noise operator acts diagonally on the Walsh basis: `T_ρ f = ∑_S ρ^{|S|} f̂(S) χ_S`.

  Transported from `BooleanCube.boolNoiseOp_eq_sum`, for every real `ρ`. -/
theorem khc_noiseOp_fourier (ρ : ℝ) (f : (ι → Bool) → ℝ) :
    bnt_noiseOp ρ f
      = fun x => ∑ S : Finset ι, (ρ ^ S.card * khc_fourierCoeff f S) * khc_walshChar S x := by
  let e := Fintype.equivFin ι
  funext x
  rw [← khc_reindex_cubeEquiv e.symm (bnt_noiseOp ρ f) x,
    ← khc_noiseOp_reindex, bnt_noiseOp_eq_boolNoiseOp, BooleanCube.boolNoiseOp_eq_sum]
  symm
  apply Fintype.sum_equiv e.finsetCongr
  intro S
  simp only [mul_assoc]
  rw [← khc_coeff_char_product, khc_fourierCoeff_reindex,
    ← khc_walshChar_reindex, khc_reindex_cubeEquiv]
  simp only [Equiv.finsetCongr_apply, Finset.card_map]

theorem khc_noiseOp_l2sq (ρ : ℝ) (f : (ι → Bool) → ℝ) :
    bnt_uexp (fun x => (bnt_noiseOp ρ f x) ^ 2)
      = ∑ S : Finset ι, (ρ ^ S.card) ^ 2 * (khc_fourierCoeff f S) ^ 2 := by
  let e := Fintype.equivFin ι
  rw [← khc_uexp_reindex e.symm, bnt_uexp_eq_expect]
  change (𝔼 x, (khc_reindex e.symm (bnt_noiseOp ρ f) x) ^ 2) = _
  rw [← khc_noiseOp_reindex, bnt_noiseOp_eq_boolNoiseOp,
    BooleanCube.expect_sq_eq_sum_boolFourierCoeff_sq]
  simp_rw [BooleanCube.boolFourierCoeff_boolNoiseOp, mul_pow]
  symm
  apply Fintype.sum_equiv e.finsetCongr
  intro S
  have hc := khc_coeff_product (khc_reindex e.symm f) (khc_reindex e.symm f)
    (e.finsetCongr S)
  rw [khc_fourierCoeff_reindex] at hc
  simp only [← sq] at hc
  rw [← hc]
  simp only [Equiv.finsetCongr_apply, Finset.card_map]

/-- **Bonami–Beckner hypercontractive inequality** (A. Bonami, *Étude des coefficients de Fourier
  des fonctions de Lᵖ(G)*, Ann. Inst. Fourier 1970; W. Beckner, *Inequalities in Fourier
  analysis*, Ann. of Math. 1975): `‖T_ρ g‖₂ ≤ ‖g‖_{1+ρ²}` on `{0, 1}^ι` for `0 ≤ ρ ≤ 1`. -/
theorem khc_hypercontractivity_general {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (g : (ι → Bool) → ℝ) :
    bnt_qnorm 2 (bnt_noiseOp ρ g) ≤ bnt_qnorm (1 + ρ ^ 2) g := by
  set e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι with he
  have hHC := bnt_hypercontractivity (vtp_vectorTwoPoint h0 h1) (Fintype.card ι)
    (khc_reindex e.symm g)
  rw [khc_noiseOp_reindex e.symm ρ g, khc_qnorm_reindex e.symm 2 (bnt_noiseOp ρ g),
      khc_qnorm_reindex e.symm (1 + ρ ^ 2) g] at hHC
  exact hHC

/-- Hypercontractivity in Fourier form: `∑_S ρ^{2|S|} f̂(S)² ≤ ‖f‖²_{1+ρ²}`. -/
theorem khc_lowDegreeWeight_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (f : (ι → Bool) → ℝ) :
    (∑ S : Finset ι, (ρ ^ S.card) ^ 2 * (khc_fourierCoeff f S) ^ 2)
      ≤ (bnt_qnorm (1 + ρ ^ 2) f) ^ 2 := by
  have hhc : bnt_qnorm 2 (bnt_noiseOp ρ f) ≤ bnt_qnorm (1 + ρ ^ 2) f :=
    khc_hypercontractivity_general h0 h1 f
  have hlhs : 0 ≤ bnt_qnorm 2 (bnt_noiseOp ρ f) := bnt_qnorm_nonneg 2 _
  have hsq : (bnt_qnorm 2 (bnt_noiseOp ρ f)) ^ 2 ≤ (bnt_qnorm (1 + ρ ^ 2) f) ^ 2 := by
    have hrhs : 0 ≤ bnt_qnorm (1 + ρ ^ 2) f := bnt_qnorm_nonneg _ _
    nlinarith [hhc, hlhs, hrhs]
  rw [vtp_qnorm2_sq, vtp_qnormPow2_eq_uexp_sq, khc_noiseOp_l2sq] at hsq
  exact hsq

theorem khc_lowDegreeWeight_fluct_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (f : (ι → Bool) → ℝ) :
    (∑ S ∈ (univ.erase (∅ : Finset ι)), (ρ ^ S.card) ^ 2 * (khc_fourierCoeff f S) ^ 2)
      ≤ (bnt_qnorm (1 + ρ ^ 2) f) ^ 2 - (khc_fourierCoeff f ∅) ^ 2 := by
  have hfull := khc_lowDegreeWeight_le h0 h1 f
  have hsplit : (∑ S : Finset ι, (ρ ^ S.card) ^ 2 * (khc_fourierCoeff f S) ^ 2)
      = (ρ ^ (∅ : Finset ι).card) ^ 2 * (khc_fourierCoeff f ∅) ^ 2
        + ∑ S ∈ (univ.erase (∅ : Finset ι)), (ρ ^ S.card) ^ 2 * (khc_fourierCoeff f S) ^ 2 := by
    rw [← Finset.add_sum_erase univ _ (Finset.mem_univ (∅ : Finset ι))]
  rw [hsplit] at hfull
  simp only [Finset.card_empty, pow_zero, one_pow, one_mul] at hfull
  linarith

open StatMech.OSSS in
omit [DecidableEq ι] in
theorem khc_bernoulliWeight_half (ω : ConfigSpace ι) :
    OSSS.weight (OSSS.bernoulliWeight (1 / 2 : ℝ)) ω = 1 / (2 ^ Fintype.card ι) := by
  unfold OSSS.weight OSSS.bernoulliWeight
  have hfac : ∀ e : ι, (if ω e then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2 := by
    intro e; cases ω e <;> norm_num
  simp_rw [hfac]
  rw [Finset.prod_const, Finset.card_univ, div_pow, one_pow]

open StatMech.OSSS in
theorem khc_expect_half (g : ConfigSpace ι → ℝ) :
    OSSS.expect (OSSS.bernoulliWeight (1 / 2 : ℝ)) g = bnt_uexp g := by
  unfold OSSS.expect bnt_uexp
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ω _
  rw [khc_bernoulliWeight_half, one_div, div_eq_mul_inv, ← div_eq_mul_inv]
  ring

theorem khc_uexp_eq_coeff_empty (g : ConfigSpace ι → ℝ) :
    bnt_uexp g = khc_fourierCoeff g ∅ := by
  unfold khc_fourierCoeff
  congr 1; funext x; rw [khc_walshChar_empty, mul_one]

open StatMech.OSSS in
/-- Variance under the uniform measure is the Fourier weight off the empty set. -/
theorem khc_var_eq_fourierWeight (g : ConfigSpace ι → ℝ) :
    OSSS.var (OSSS.bernoulliWeight (1 / 2 : ℝ)) g
      = ∑ S ∈ (univ.erase (∅ : Finset ι)), (khc_fourierCoeff g S) ^ 2 := by
  let e := Fintype.equivFin ι
  have hv : OSSS.var (OSSS.bernoulliWeight (1 / 2 : ℝ)) g =
      BooleanCube.boolVariance (khc_reindex e.symm g) := by
    rw [BooleanCube.boolVariance_eq_expect_sq_sub_sq,
      ← bnt_uexp_eq_expect, ← bnt_uexp_eq_expect]
    unfold OSSS.var OSSS.cov
    rw [khc_expect_half, khc_expect_half]
    change _ = bnt_uexp (khc_reindex e.symm (fun x => (g x) ^ 2)) -
      (bnt_uexp (khc_reindex e.symm g)) ^ 2
    rw [khc_uexp_reindex, khc_uexp_reindex]
    simp only [sq]
  rw [hv, BooleanCube.boolVariance_eq_sum_sq]
  symm
  apply Finset.sum_equiv e.finsetCongr
  · intro S
    simp [Equiv.finsetCongr_apply, Finset.nonempty_iff_ne_empty]
  · intro S _
    rw [sq, sq, ← khc_coeff_product, khc_fourierCoeff_reindex]

omit [Fintype ι] in
theorem khc_walshChar_setOpen_sub_setClosed (S : Finset ι) (e : ι) (ω : ConfigSpace ι) :
    khc_walshChar S (StatMech.setOpen e ω) - khc_walshChar S (StatMech.setClosed e ω)
      = if e ∈ S then (-2 : ℝ) * khc_walshChar (S.erase e) ω else 0 := by
  by_cases he : e ∈ S
  · rw [if_pos he]
    unfold khc_walshChar
    rw [← Finset.prod_erase_mul S _ he, ← Finset.prod_erase_mul S _ he]
    have hprodO : (∏ i ∈ S.erase e, khc_sign (StatMech.setOpen e ω i))
        = ∏ i ∈ S.erase e, khc_sign (ω i) := by
      apply Finset.prod_congr rfl
      intro i hi; rw [StatMech.setOpen_of_ne (Finset.ne_of_mem_erase hi)]
    have hprodC : (∏ i ∈ S.erase e, khc_sign (StatMech.setClosed e ω i))
        = ∏ i ∈ S.erase e, khc_sign (ω i) := by
      apply Finset.prod_congr rfl
      intro i hi; rw [StatMech.setClosed_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hprodO, hprodC, StatMech.setOpen_self, StatMech.setClosed_self]
    simp only [khc_sign_true, khc_sign_false]; ring
  · rw [if_neg he]
    unfold khc_walshChar
    have : (∏ i ∈ S, khc_sign (StatMech.setOpen e ω i))
        = ∏ i ∈ S, khc_sign (StatMech.setClosed e ω i) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hie : i ≠ e := fun h => he (h ▸ hi)
      rw [StatMech.setOpen_of_ne hie, StatMech.setClosed_of_ne hie]
    rw [this, sub_self]

theorem khc_deriv_fourier (g : ConfigSpace ι → ℝ) (e : ι) (ω : ConfigSpace ι) :
    g (StatMech.setOpen e ω) - g (StatMech.setClosed e ω)
      = ∑ S ∈ univ.filter (fun S => e ∈ S),
          ((-2 : ℝ) * khc_fourierCoeff g S) * khc_walshChar (S.erase e) ω := by
  have hO : g (StatMech.setOpen e ω)
      = ∑ S : Finset ι, khc_fourierCoeff g S * khc_walshChar S (StatMech.setOpen e ω) := by
    rw [khc_fourier_expansion]
  have hC : g (StatMech.setClosed e ω)
      = ∑ S : Finset ι, khc_fourierCoeff g S * khc_walshChar S (StatMech.setClosed e ω) := by
    rw [khc_fourier_expansion]
  rw [hO, hC, ← Finset.sum_sub_distrib]
  have hterm : ∀ S : Finset ι,
      khc_fourierCoeff g S * khc_walshChar S (StatMech.setOpen e ω)
        - khc_fourierCoeff g S * khc_walshChar S (StatMech.setClosed e ω)
        = if e ∈ S then ((-2 : ℝ) * khc_fourierCoeff g S) * khc_walshChar (S.erase e) ω else 0 := by
    intro S; rw [← mul_sub, khc_walshChar_setOpen_sub_setClosed]
    by_cases he : e ∈ S
    · rw [if_pos he, if_pos he]; ring
    · rw [if_neg he, if_neg he, mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_filter]

theorem khc_uexp_sum_walsh_sq (s : Finset (Finset ι)) (a : Finset ι → ℝ)
    (T : Finset ι → Finset ι) (hTinj : Set.InjOn T s) :
    bnt_uexp (fun x => (∑ S ∈ s, a S * khc_walshChar (T S) x) ^ 2)
      = ∑ S ∈ s, (a S) ^ 2 := by
  rw [show (fun x => (∑ S ∈ s, a S * khc_walshChar (T S) x) ^ 2)
      = (fun x => ∑ S ∈ s, ∑ U ∈ s,
          (a S * a U) * (khc_walshChar (T S) x * khc_walshChar (T U) x)) from ?_]
  · rw [khc_uexp_finset_sum]
    apply Finset.sum_congr rfl
    intro S hS
    rw [khc_uexp_finset_sum]
    have hterm : ∀ U ∈ s,
        bnt_uexp (fun x => a S * a U * (khc_walshChar (T S) x * khc_walshChar (T U) x))
          = a S * a U * (if T S = T U then 1 else 0) := by
      intro U _; rw [khc_uexp_const_mul, khc_orthonormal]
    rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single_of_mem S hS]
    · rw [if_pos rfl, mul_one, sq]
    · intro U hU hUS
      have hne : T S ≠ T U := fun h => hUS (hTinj hU hS h.symm)
      rw [if_neg hne, mul_zero]
  · funext x; rw [sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro S _
    apply Finset.sum_congr rfl; intro U _; ring

theorem khc_erase_injOn (e : ι) :
    Set.InjOn (fun S => Finset.erase S e) ↑(univ.filter (fun S : Finset ι => e ∈ S)) := by
  intro S hS U hU h
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hS hU
  simp only at h
  rw [← Finset.insert_erase hS, ← Finset.insert_erase hU, h]

omit [Fintype ι] in
theorem khc_abs_diff_indicator (φ : ConfigSpace ι → Bool) (e : ι) (ω : ConfigSpace ι) :
    |(fun ω => if φ ω then (1 : ℝ) else 0) (StatMech.setOpen e ω)
        - (fun ω => if φ ω then (1 : ℝ) else 0) (StatMech.setClosed e ω)|
      = ((fun ω => if φ ω then (1 : ℝ) else 0) (StatMech.setOpen e ω)
        - (fun ω => if φ ω then (1 : ℝ) else 0) (StatMech.setClosed e ω)) ^ 2 := by
  simp only
  by_cases hO : φ (StatMech.setOpen e ω) <;> by_cases hC : φ (StatMech.setClosed e ω) <;>
    simp [hO, hC]

/-- Event influence is four times canonical quarter-square influence after reindexing. -/
theorem khc_infl_eq_four_boolInfluence {n : ℕ} (e : ι ≃ Fin n)
    (φ : ConfigSpace ι → Bool) (i : ι) :
    OSSS.infl (OSSS.bernoulliWeight (1 / 2 : ℝ))
        (fun x => if φ x then (1 : ℝ) else 0) i =
      4 * BooleanCube.boolInfluence
        (khc_reindex e.symm (fun x => if φ x then (1 : ℝ) else 0)) (e i) := by
  rw [OSSS.infl, khc_expect_half, ← khc_uexp_reindex e.symm, bnt_uexp_eq_expect,
    BooleanCube.boolInfluence, Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro y _
  let x : ι → Bool := fun j => y (e j)
  have hflip : (fun j => BooleanCube.flipCoord y (e i) (e j)) =
      Function.update x i (!x i) := by
    simpa [BooleanCube.flipCoord, Function.comp_def, x] using
      Function.update_comp_equiv y e (e i) (!y (e i))
  simp only [khc_reindex, Equiv.symm_symm, hflip]
  change |(if φ (setOpen i x) then (1 : ℝ) else 0) -
      (if φ (setClosed i x) then (1 : ℝ) else 0)| = _
  rw [khc_abs_diff_indicator]
  cases hx : x i
  · have hC : setClosed i x = x := by
      unfold setClosed
      rw [← hx, Function.update_eq_self]
    simp only [Bool.not_false]
    change ((if φ (setOpen i x) then (1 : ℝ) else 0) -
      (if φ (setClosed i x) then (1 : ℝ) else 0)) ^ 2 =
      4 * (((if φ x then (1 : ℝ) else 0) -
        (if φ (setOpen i x) then (1 : ℝ) else 0)) / 2) ^ 2
    rw [hC]
    ring
  · have hO : setOpen i x = x := by
      unfold setOpen
      rw [← hx, Function.update_eq_self]
    simp only [Bool.not_true]
    change ((if φ (setOpen i x) then (1 : ℝ) else 0) -
      (if φ (setClosed i x) then (1 : ℝ) else 0)) ^ 2 =
      4 * (((if φ x then (1 : ℝ) else 0) -
        (if φ (setClosed i x) then (1 : ℝ) else 0)) / 2) ^ 2
    rw [hO]
    ring

open StatMech.OSSS in
/-- The influence of `e` on a Boolean function is `∑_{S ∋ e} 4 f̂(S)²`. -/
theorem khc_infl_eq_fourierWeight (φ : ConfigSpace ι → Bool) (e : ι) :
    OSSS.infl (OSSS.bernoulliWeight (1 / 2 : ℝ)) (fun ω => if φ ω then (1 : ℝ) else 0) e
      = ∑ S ∈ univ.filter (fun S : Finset ι => e ∈ S),
          4 * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2 := by
  let e' := Fintype.equivFin ι
  rw [khc_infl_eq_four_boolInfluence e', BooleanCube.boolInfluence_eq_sum_sq,
    Finset.mul_sum]
  symm
  apply Finset.sum_equiv e'.finsetCongr
  · intro S
    simp [Equiv.finsetCongr_apply]
  · intro S _
    rw [sq, sq, ← khc_coeff_product, khc_fourierCoeff_reindex]

open StatMech.OSSS in
/-- The total influence of a Boolean function is `∑_S 4 |S| f̂(S)²`. -/
theorem khc_totalInfl_eq_fourierWeight (φ : ConfigSpace ι → Bool) :
    totalInfl (OSSS.bernoulliWeight (1 / 2 : ℝ)) (fun ω => if φ ω then (1 : ℝ) else 0)
      = ∑ S : Finset ι, 4 * (S.card : ℝ)
          * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2 := by
  let e := Fintype.equivFin ι
  rw [totalInfl]
  simp_rw [khc_infl_eq_four_boolInfluence e]
  rw [← Finset.mul_sum, e.sum_comp, ← BooleanCube.boolTotalInfluence,
    BooleanCube.boolTotalInfluence_eq_sum_card_mul_sq, Finset.mul_sum]
  symm
  apply Fintype.sum_equiv e.finsetCongr
  intro S
  rw [sq, sq, ← khc_coeff_product, khc_fourierCoeff_reindex]
  simp only [Equiv.finsetCongr_apply, Finset.card_map]
  ring

/-- The KKL inequality at `p = 1/2` in Fourier form, with the hypercontractive bound as a
  hypothesis: for every Boolean `φ`, if `∑_S ρ^{2|S|} f̂(S)² ≤ ‖f‖²_{1+ρ²}` for all `ρ ∈ [0, 1]`,
  then `c · ∑_{S ≠ ∅} f̂(S)² · log (1 / maxₑ Infₑ(f)) ≤ ∑_S 4 |S| f̂(S)²`, where `f = 1_φ`. The
  hypothesis always holds (`khc_lowDegreeWeight_le`). -/
def khc_LogSobolevStep (c : ℝ) : Prop :=
  ∀ {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (φ : ConfigSpace E → Bool),
    (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
        (∑ S : Finset E, (ρ ^ S.card) ^ 2
            * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2)
          ≤ (bnt_qnorm (1 + ρ ^ 2) (fun ω => if φ ω then (1 : ℝ) else 0)) ^ 2) →
      c * (∑ S ∈ (univ.erase (∅ : Finset E)),
            (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2)
          * Real.log (1 / maxInfl (OSSS.bernoulliWeight (1 / 2 : ℝ))
              (fun ω => if φ ω then (1 : ℝ) else 0))
        ≤ ∑ S : Finset E, 4 * (S.card : ℝ)
            * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2

/-- `khc_LogSobolevStep 0` holds trivially. -/
theorem khc_logSobolevStep_zero : khc_LogSobolevStep 0 := by
  intro E _ _ _ φ _
  rw [zero_mul, zero_mul]
  rw [← khc_totalInfl_eq_fourierWeight φ]
  exact kkl_totalInfl_nonneg
    (OSSS.bernoulliWeight_isProbWeight (by norm_num) (by norm_num)) _

/-- The Fourier form `khc_LogSobolevStep c` implies the KKL inequality `KKLHypercontractive (1/2)
  c`. -/
theorem khc_KKL {c : ℝ} (H : khc_LogSobolevStep c) :
    KKLHypercontractive (1 / 2 : ℝ) c := by
  intro E _ _ _ φ
  rw [show OSSS.var (OSSS.bernoulliWeight (1 / 2 : ℝ)) (fun ω => if φ ω then (1 : ℝ) else 0)
        = ∑ S ∈ (univ.erase (∅ : Finset E)),
            (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2
      from khc_var_eq_fourierWeight _]
  rw [show totalInfl (OSSS.bernoulliWeight (1 / 2 : ℝ)) (fun ω => if φ ω then (1 : ℝ) else 0)
        = ∑ S : Finset E, 4 * (S.card : ℝ)
            * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2
      from khc_totalInfl_eq_fourierWeight _]
  exact H φ (fun ρ h0 h1 => khc_lowDegreeWeight_le h0 h1 _)

/-! ### Comparison with `BooleanCube` on `Fin n` -/

/-- On `Fin n`, the variance under the uniform product weight is `BooleanCube.boolVariance`. -/
theorem khc_var_half_eq_boolVariance {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    OSSS.var (OSSS.bernoulliWeight (1 / 2 : ℝ)) f = BooleanCube.boolVariance f := by
  rw [BooleanCube.boolVariance_eq_expect_sq_sub_sq, BooleanCube.expect_eq_sum_div_two_pow,
    BooleanCube.expect_eq_sum_div_two_pow]
  unfold OSSS.var OSSS.cov
  rw [khc_expect_half, khc_expect_half]
  unfold bnt_uexp
  simp only [Fintype.card_fin, sq]

end Probability
end StatMech

end

/-! Original Atlas module `CSLibExt.Complexity.BooleanFunctions.KKL.KKLLogSobolev`. -/
section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Hypercontractivity bounds for indicator functions

For the indicator `f = 1_A` of an event of uniform measure `m` on `{0, 1}^ι`, every
`L^q` norm is a power of `m`, so the Bonami–Beckner inequality reads
`∑_{S ≠ ∅} ρ^{2|S|} f̂(S)² ≤ m^{2/(1+ρ²)} - m²`. This file proves that bound and the
elementary Fourier comparisons used in the KKL argument (variance at most total influence,
per-coordinate Fourier weight at most the maximal influence), and reduces the Fourier form of
the KKL inequality to the predicate `kls_LogOptimisation`.

## Main definitions

* `StatMech.Probability.kls_LogOptimisation`: the KKL inequality at `p = 1/2` in Fourier form,
  with the indicator hypercontractive bound as a hypothesis.

## Main results

* `StatMech.Probability.kls_fluctWeight_le_pow`: the hypercontractive bound for indicators.
* `StatMech.Probability.kls_var_le_W`: `Var(1_A) ≤ ∑_S 4 |S| f̂(S)²` (Poincaré inequality in
  Fourier form).
* `StatMech.Probability.kls_logSobolevStep`: `kls_LogOptimisation c` implies
  `KKLHypercontractive (1/2) c`.
-/


open scoped BigOperators
open Finset

namespace StatMech.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem kls_indicator_rpow {q : ℝ} (hq : 0 < q) (φ : ConfigSpace ι → Bool) (ω : ConfigSpace ι) :
    |(fun ω => if φ ω then (1 : ℝ) else 0) ω| ^ q
      = (fun ω => if φ ω then (1 : ℝ) else 0) ω := by
  simp only
  by_cases h : φ ω
  · simp [h, Real.one_rpow]
  · simp [h, Real.zero_rpow (ne_of_gt hq)]

theorem kls_qnormPow_indicator {q : ℝ} (hq : 0 < q) (φ : ConfigSpace ι → Bool) :
    bnt_qnormPow q (fun ω => if φ ω then (1 : ℝ) else 0)
      = bnt_uexp (fun ω => if φ ω then (1 : ℝ) else 0) := by
  unfold bnt_qnormPow
  congr 1
  funext ω
  exact kls_indicator_rpow hq φ ω

theorem kls_mean_eq_coeff_empty (φ : ConfigSpace ι → Bool) :
    bnt_uexp (fun ω => if φ ω then (1 : ℝ) else 0)
      = khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) ∅ :=
  khc_uexp_eq_coeff_empty _

theorem kls_qnorm_indicator_sq {ρ : ℝ} (φ : ConfigSpace ι → Bool) :
    (bnt_qnorm (1 + ρ ^ 2) (fun ω => if φ ω then (1 : ℝ) else 0)) ^ 2
      = (bnt_uexp (fun ω => if φ ω then (1 : ℝ) else 0)) ^ (2 / (1 + ρ ^ 2)) := by
  have hq : (0 : ℝ) < 1 + ρ ^ 2 := by positivity
  unfold bnt_qnorm
  rw [kls_qnormPow_indicator hq φ]
  set m := bnt_uexp (fun ω => if φ ω then (1 : ℝ) else 0) with hm
  have hmnn : 0 ≤ m := by
    rw [hm]; unfold bnt_uexp
    apply div_nonneg
    · apply Finset.sum_nonneg; intro ω _; by_cases h : φ ω <;> simp [h]
    · positivity
  rw [← Real.rpow_natCast (m ^ (1 / (1 + ρ ^ 2))) 2, ← Real.rpow_mul hmnn]
  congr 1
  push_cast
  field_simp

/-- Bonami–Beckner for an indicator of uniform measure `m`: `∑_{S ≠ ∅} ρ^{2|S|} f̂(S)² ≤
  m^{2/(1+ρ²)} - m²` for `0 ≤ ρ ≤ 1`. -/
theorem kls_fluctWeight_le_pow {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (φ : ConfigSpace ι → Bool) :
    (∑ S ∈ (univ.erase (∅ : Finset ι)),
        (ρ ^ S.card) ^ 2 * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2)
      ≤ (bnt_uexp (fun ω => if φ ω then (1 : ℝ) else 0)) ^ (2 / (1 + ρ ^ 2))
        - (bnt_uexp (fun ω => if φ ω then (1 : ℝ) else 0)) ^ 2 := by
  set f := fun ω => if φ ω then (1 : ℝ) else 0 with hf
  have hbase := khc_lowDegreeWeight_fluct_le h0 h1 f
  rw [kls_qnorm_indicator_sq φ] at hbase
  rw [← kls_mean_eq_coeff_empty φ] at hbase
  exact hbase

theorem kls_var_nonneg_fourier (φ : ConfigSpace ι → Bool) :
    0 ≤ ∑ S ∈ (univ.erase (∅ : Finset ι)),
        (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2 :=
  Finset.sum_nonneg (fun _S _ => sq_nonneg _)

theorem kls_W_nonneg (φ : ConfigSpace ι → Bool) :
    0 ≤ ∑ S : Finset ι, 4 * (S.card : ℝ)
        * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2 :=
  Finset.sum_nonneg (fun S _ => by positivity)

/-- Poincaré inequality in Fourier form: `∑_{S ≠ ∅} f̂(S)² ≤ ∑_S 4 |S| f̂(S)²`. -/
theorem kls_var_le_W (φ : ConfigSpace ι → Bool) :
    (∑ S ∈ (univ.erase (∅ : Finset ι)),
        (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2)
      ≤ ∑ S : Finset ι, 4 * (S.card : ℝ)
          * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2 := by
  set c := fun S : Finset ι =>
      (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2 with hc
  calc (∑ S ∈ (univ.erase (∅ : Finset ι)), c S)
      ≤ ∑ S ∈ (univ.erase (∅ : Finset ι)), 4 * (S.card : ℝ) * c S := by
        apply Finset.sum_le_sum
        intro S hS
        have hSne : S ≠ ∅ := Finset.ne_of_mem_erase hS
        have hcard : 1 ≤ (S.card : ℝ) := by
          have : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
          exact_mod_cast this
        have hcnn : 0 ≤ c S := by rw [hc]; exact sq_nonneg _
        nlinarith [hcnn, hcard]
    _ ≤ ∑ S : Finset ι, 4 * (S.card : ℝ) * c S := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        intro S _ _; positivity

open StatMech.OSSS in
theorem kls_fourierInflWeight_le_maxInfl [Nonempty ι] (φ : ConfigSpace ι → Bool) (e : ι) :
    (∑ S ∈ univ.filter (fun S : Finset ι => e ∈ S),
        4 * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2)
      ≤ maxInfl (OSSS.bernoulliWeight (1 / 2 : ℝ)) (fun ω => if φ ω then (1 : ℝ) else 0) := by
  rw [← khc_infl_eq_fourierWeight φ e]
  exact kkl_infl_le_maxInfl _ _ e

/-- The KKL inequality at `p = 1/2` in Fourier form, with the indicator hypercontractive bound `∑_{S
  ≠ ∅} ρ^{2|S|} f̂(S)² ≤ m^{2/(1+ρ²)} - m²` (for all `ρ ∈ [0, 1]`) as a hypothesis, where `f =
  1_φ` and `m = 𝔼 f`. The hypothesis always holds (`kls_fluctWeight_le_pow`). -/
def kls_LogOptimisation (c : ℝ) : Prop :=
  ∀ {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (φ : ConfigSpace E → Bool),
    (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
        (∑ S ∈ (univ.erase (∅ : Finset E)), (ρ ^ S.card) ^ 2
            * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2)
          ≤ (bnt_uexp (fun ω => if φ ω then (1 : ℝ) else 0)) ^ (2 / (1 + ρ ^ 2))
            - (bnt_uexp (fun ω => if φ ω then (1 : ℝ) else 0)) ^ 2) →
      c * (∑ S ∈ (univ.erase (∅ : Finset E)),
            (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2)
          * Real.log (1 / maxInfl (OSSS.bernoulliWeight (1 / 2 : ℝ))
              (fun ω => if φ ω then (1 : ℝ) else 0))
        ≤ ∑ S : Finset E, 4 * (S.card : ℝ)
            * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2

/-- `kls_LogOptimisation 0` holds trivially. -/
theorem kls_logOptimisation_zero : kls_LogOptimisation 0 := by
  intro E _ _ _ φ _
  rw [zero_mul, zero_mul]
  exact kls_W_nonneg φ

/-- `kls_LogOptimisation c` implies `khc_LogSobolevStep c`. -/
theorem kls_logOptimisation_implies_step {c : ℝ} (H : kls_LogOptimisation c) :
    khc_LogSobolevStep c := by
  intro E _ _ _ φ _hstar
  exact H φ (fun ρ h0 h1 => kls_fluctWeight_le_pow h0 h1 φ)

/-- `kls_LogOptimisation c` implies the KKL inequality `KKLHypercontractive (1/2) c`. -/
theorem kls_logSobolevStep {c : ℝ} (H : kls_LogOptimisation c) :
    KKLHypercontractive (1 / 2 : ℝ) c :=
  khc_KKL (kls_logOptimisation_implies_step H)

end StatMech.Probability

end

/-! Original Atlas module `CSLibExt.Complexity.BooleanFunctions.KKL.KKLLogOptimisation`. -/
section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# The edge-isoperimetric inequality and the logarithmic KKL reduction

For an event of uniform measure `m` on `{0, 1}^ι`, combining the indicator hypercontractive
bound with `1 - x^k ≤ k (1 - x)` gives `m - m^{2/(1+ρ²)} ≤ (1 - ρ²) · I / 4`, where `I` is the
total influence. Letting `ρ → 1` yields the edge-isoperimetric inequality
`2 m log (1 / m) ≤ I`. The same bound reduces the predicate `kls_LogOptimisation` to
`klo_DeltaUpgrade`.

## Main definitions

* `StatMech.Probability.klo_DeltaUpgrade`: the KKL inequality at `p = 1/2` in Fourier form,
  with the bound `m - m^{2/(1+ρ²)} ≤ (1 - ρ²) I / 4` as a hypothesis.

## Main results

* `StatMech.Probability.klo_master_le`: `m - m^{2/(1+ρ²)} ≤ (1 - ρ²) I / 4`.
* `StatMech.Probability.klo_edge_isoperimetric`: `2 m log (1 / m) ≤ I`.
* `StatMech.Probability.klo_logOptimisation`: `klo_DeltaUpgrade c` implies
  `KKLHypercontractive (1/2) c`.

## References

* S. Hart, *A note on the edges of the n-cube*, Discrete Math. 14 (1976).
-/


open scoped BigOperators
open Finset
open Real Filter Topology

namespace StatMech.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem klo_indicator_sq (φ : ConfigSpace ι → Bool) (ω : ConfigSpace ι) :
    ((fun ω => if φ ω then (1 : ℝ) else 0) ω) ^ 2
      = (fun ω => if φ ω then (1 : ℝ) else 0) ω := by
  by_cases h : φ ω <;> simp [h]

theorem klo_uexp_sq_eq_mean (φ : ConfigSpace ι → Bool) :
    bnt_uexp (fun x => ((fun ω => if φ ω then (1 : ℝ) else 0) x) ^ 2)
      = bnt_uexp (fun ω => if φ ω then (1 : ℝ) else 0) := by
  congr 1; funext ω; exact klo_indicator_sq φ ω

theorem klo_var_eq (φ : ConfigSpace ι → Bool) :
    (∑ S ∈ (univ.erase (∅ : Finset ι)),
        (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2)
      = bnt_uexp (fun ω => if φ ω then (1 : ℝ) else 0)
        - (bnt_uexp (fun ω => if φ ω then (1 : ℝ) else 0)) ^ 2 := by
  set f := fun ω => if φ ω then (1 : ℝ) else 0 with hf
  set m := bnt_uexp f with hm
  have hpars : bnt_uexp (fun x => (f x) ^ 2) = ∑ S : Finset ι, (khc_fourierCoeff f S) ^ 2 :=
    khc_parseval_sq f
  rw [klo_uexp_sq_eq_mean φ] at hpars
  have hempty : khc_fourierCoeff f ∅ = m := (khc_uexp_eq_coeff_empty f).symm
  have hsplit : (∑ S : Finset ι, (khc_fourierCoeff f S) ^ 2)
      = (khc_fourierCoeff f ∅) ^ 2
        + ∑ S ∈ (univ.erase (∅ : Finset ι)), (khc_fourierCoeff f S) ^ 2 :=
    (Finset.add_sum_erase univ (fun S => (khc_fourierCoeff f S) ^ 2) (Finset.mem_univ ∅)).symm
  rw [hsplit, hempty] at hpars
  linarith

omit [Fintype ι] [DecidableEq ι] in
/-- Bernoulli's inequality in the form `1 - x^k ≤ k (1 - x)` for `0 ≤ x` (the hypothesis
`x ≤ 1` is not needed). See also `one_add_mul_le_pow`. -/
theorem klo_one_sub_pow_le (x : ℝ) (h0 : 0 ≤ x) (_h1 : x ≤ 1) (k : ℕ) :
    1 - x ^ k ≤ (1 - x) * k := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ x - 1 by linarith) k
  rw [add_sub_cancel] at h
  linarith

omit [Fintype ι] [DecidableEq ι] in
theorem klo_one_sub_rhopow (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (k : ℕ) :
    1 - (ρ ^ k) ^ 2 ≤ (1 - ρ ^ 2) * k := by
  rw [← pow_mul, mul_comm, pow_mul]
  exact klo_one_sub_pow_le (ρ ^ 2) (sq_nonneg _) (by nlinarith) k

theorem klo_var_sub_damped_le (φ : ConfigSpace ι → Bool) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    (∑ S ∈ (univ.erase (∅ : Finset ι)),
        (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2)
      - (∑ S ∈ (univ.erase (∅ : Finset ι)), (ρ ^ S.card) ^ 2
          * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2)
      ≤ (1 - ρ ^ 2) * (∑ S : Finset ι, 4 * (S.card : ℝ)
          * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2) / 4 := by
  set c := fun S : Finset ι =>
      (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2 with hc
  have hcnn : ∀ S, 0 ≤ c S := fun S => sq_nonneg _
  rw [← Finset.sum_sub_distrib]
  have step1 : (∑ S ∈ (univ.erase (∅ : Finset ι)), (c S - (ρ ^ S.card) ^ 2 * c S))
      ≤ ∑ S ∈ (univ.erase (∅ : Finset ι)), (1 - ρ ^ 2) * (S.card : ℝ) * c S := by
    apply Finset.sum_le_sum
    intro S _
    have hpow := klo_one_sub_rhopow ρ h0 h1 S.card
    nlinarith [hcnn S, hpow]
  refine step1.trans ?_
  have hsub : (∑ S ∈ (univ.erase (∅ : Finset ι)), (1 - ρ ^ 2) * (S.card : ℝ) * c S)
      ≤ ∑ S : Finset ι, (1 - ρ ^ 2) * (S.card : ℝ) * c S := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
    intro S _ _
    have : 0 ≤ 1 - ρ ^ 2 := by nlinarith
    positivity
  refine hsub.trans ?_
  rw [Finset.mul_sum, Finset.sum_div]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro S _; ring

/-- For an event of uniform measure `m` and total influence `I = ∑_S 4 |S| f̂(S)²`, `m -
  m^{2/(1+ρ²)} ≤ (1 - ρ²) I / 4` for `0 ≤ ρ ≤ 1`. -/
theorem klo_master_le (φ : ConfigSpace ι → Bool) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    bnt_uexp (fun ω => if φ ω then (1 : ℝ) else 0)
        - (bnt_uexp (fun ω => if φ ω then (1 : ℝ) else 0)) ^ (2 / (1 + ρ ^ 2))
      ≤ (1 - ρ ^ 2) * (∑ S : Finset ι, 4 * (S.card : ℝ)
          * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2) / 4 := by
  have Hfluct := kls_fluctWeight_le_pow h0 h1 φ
  have Hvar := klo_var_eq (ι := ι) φ
  have Hsub := klo_var_sub_damped_le φ ρ h0 h1
  rw [Hvar] at Hsub
  linarith [Hfluct, Hsub]

theorem klo_master_sub (φ : ConfigSpace ι → Bool) (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    bnt_uexp (fun ω => if φ ω then (1 : ℝ) else 0)
        - (bnt_uexp (fun ω => if φ ω then (1 : ℝ) else 0)) ^ (1 / (1 - u / 2))
      ≤ u * ((∑ S : Finset ι, 4 * (S.card : ℝ)
          * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2) / 4) := by
  have hu1' : (1 : ℝ) - u ≥ 0 := by linarith
  set ρ := Real.sqrt (1 - u) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ1 : ρ ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hρsq : ρ ^ 2 = 1 - u := Real.sq_sqrt hu1'
  have H := klo_master_le φ ρ hρ0 hρ1
  rw [hρsq] at H
  have he1 : (2 : ℝ) / (1 + (1 - u)) = 1 / (1 - u / 2) := by
    rw [div_eq_div_iff (by linarith) (by intro h; linarith [h])]; ring
  have he2 : (1 : ℝ) - (1 - u) = u := by ring
  rw [he1, he2] at H
  linarith

/-- **Edge-isoperimetric inequality** on the discrete cube (S. Hart, *A note on the edges of the
  n-cube*, Discrete Math. 1976): an event of uniform measure `m > 0` has total influence at least
  `2 m log (1 / m)`. Here `log` is the natural logarithm, so this is weaker by the factor `log 2`
  than the sharp bound `2 m log₂ (1 / m)`. -/
theorem klo_edge_isoperimetric (φ : ConfigSpace ι → Bool)
    (hm0 : 0 < bnt_uexp (fun ω => if φ ω then (1 : ℝ) else 0)) :
    2 * bnt_uexp (fun ω => if φ ω then (1 : ℝ) else 0)
        * Real.log (1 / bnt_uexp (fun ω => if φ ω then (1 : ℝ) else 0))
      ≤ ∑ S : Finset ι, 4 * (S.card : ℝ)
          * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2 := by
  set m := bnt_uexp (fun ω => if φ ω then (1 : ℝ) else 0) with hm
  set W := ∑ S : Finset ι, 4 * (S.card : ℝ)
      * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2 with hW
  have Hg : ∀ u : ℝ, 0 < u → u ≤ 1 → m - m ^ (1 / (1 - u / 2)) ≤ u * (W / 4) :=
    fun u hu0 hu1 => klo_master_sub φ u hu0 hu1
  have hd : HasDerivAt (fun u : ℝ => m ^ (1 / (1 - u / 2))) (m * Real.log m / 2) 0 := by
    have hrw : (fun u : ℝ => m ^ (1 / (1 - u / 2)))
        = (fun u => Real.exp (Real.log m * (1 / (1 - u / 2)))) := by
      funext u; rw [Real.rpow_def_of_pos hm0, mul_comm]
    rw [hrw]
    have hden : HasDerivAt (fun u : ℝ => 1 - u / 2) (-(1 / 2)) (0 : ℝ) := by
      have : HasDerivAt (fun u : ℝ => 1 - u / 2) (0 - 1 / 2) (0 : ℝ) :=
        HasDerivAt.sub (hasDerivAt_const _ _)
          (by simpa using (hasDerivAt_id (0 : ℝ)).div_const 2)
      simpa using this
    have hinv : HasDerivAt (fun u : ℝ => 1 / (1 - u / 2)) (1 / 2) (0 : ℝ) := by
      have := hden.inv (by norm_num)
      simp only [one_div]; convert this using 1 <;> first | rfl | norm_num
    have hphi : HasDerivAt (fun u : ℝ => Real.log m * (1 / (1 - u / 2)))
        (Real.log m * (1 / 2)) (0 : ℝ) := hinv.const_mul (Real.log m)
    have hexp := (Real.hasDerivAt_exp (Real.log m * (1 / ((1 : ℝ) - 0 / 2)))).comp 0 hphi
    simp only [sub_zero, zero_div, mul_one, div_one] at hexp ⊢
    rw [Real.exp_log hm0] at hexp
    convert hexp using 1
    all_goals first | rfl | ring
  have hlim : Filter.Tendsto (fun u : ℝ => (m - m ^ (1 / (1 - u / 2))) / u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(m * Real.log m / 2))) := by
    have hslope := hd.tendsto_slope
    have hh0 : (fun u : ℝ => m ^ (1 / (1 - u / 2))) 0 = m := by norm_num
    have hsub : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin (0 : ℝ) {0}ᶜ := by
      apply nhdsWithin_mono; intro x hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢; exact ne_of_gt hx
    have hslope2 := hslope.mono_left hsub
    have hrw : (fun u => (m - m ^ (1 / (1 - u / 2))) / u)
        = (fun u => -(slope (fun u : ℝ => m ^ (1 / (1 - u / 2))) 0 u)) := by
      funext u; rw [slope_def_field]; simp only [hh0, sub_zero]; rw [← neg_div, neg_sub]
    rw [hrw]; exact hslope2.neg
  have hL : -(m * Real.log m / 2) ≤ W / 4 := by
    have hev : ∀ᶠ u in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (m - m ^ (1 / (1 - u / 2))) / u ≤ W / 4 := by
      filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with u hu
      obtain ⟨hu0, huU⟩ := hu
      rw [div_le_iff₀ hu0, mul_comm]; exact Hg u hu0 huU
    exact le_of_tendsto hlim hev
  rw [Real.log_div (by norm_num) (ne_of_gt hm0), Real.log_one, zero_sub]
  nlinarith [hL]

/-- The KKL inequality at `p = 1/2` in Fourier form, with the bound `m - m^{2/(1+ρ²)} ≤ (1 - ρ²) I /
  4` (for all `ρ ∈ [0, 1]`) as a hypothesis, where `m` is the measure and `I` the total influence
  of `φ`. The hypothesis always holds (`klo_master_le`). -/
def klo_DeltaUpgrade (c : ℝ) : Prop :=
  ∀ {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (φ : ConfigSpace E → Bool),
    (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
        bnt_uexp (fun ω => if φ ω then (1 : ℝ) else 0)
            - (bnt_uexp (fun ω => if φ ω then (1 : ℝ) else 0)) ^ (2 / (1 + ρ ^ 2))
          ≤ (1 - ρ ^ 2) * (∑ S : Finset E, 4 * (S.card : ℝ)
              * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2) / 4) →
      c * (∑ S ∈ (univ.erase (∅ : Finset E)),
            (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2)
          * Real.log (1 / maxInfl (OSSS.bernoulliWeight (1 / 2 : ℝ))
              (fun ω => if φ ω then (1 : ℝ) else 0))
        ≤ ∑ S : Finset E, 4 * (S.card : ℝ)
            * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2

/-- `klo_DeltaUpgrade 0` holds trivially. -/
theorem klo_deltaUpgrade_zero : klo_DeltaUpgrade 0 := by
  intro E _ _ _ φ _
  rw [zero_mul, zero_mul]
  exact kls_W_nonneg φ

/-- `klo_DeltaUpgrade c` implies `kls_LogOptimisation c`. -/
theorem klo_logOptimisation_of_deltaUpgrade {c : ℝ} (H : klo_DeltaUpgrade c) :
    kls_LogOptimisation c := by
  intro E _ _ _ φ _hfluct
  exact H φ (fun ρ h0 h1 => klo_master_le φ ρ h0 h1)

/-- `klo_DeltaUpgrade c` implies the KKL inequality `KKLHypercontractive (1/2) c`. -/
theorem klo_logOptimisation {c : ℝ} (H : klo_DeltaUpgrade c) :
    KKLHypercontractive (1 / 2 : ℝ) c :=
  kls_logSobolevStep (klo_logOptimisation_of_deltaUpgrade H)

end StatMech.Probability

end

/-! Original Atlas module `CSLibExt.Complexity.BooleanFunctions.KKL.BourgainPerCoord`. -/
section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Hypercontractivity applied to discrete derivatives

For a Boolean function `f = 1_A` on the uniform cube `{0, 1}^ι`, the discrete derivative
`∂ₑ f = f(ω^{e ↦ 1}) - f(ω^{e ↦ 0})` takes values in `{-1, 0, 1}`, so its `L^q` norms are powers
of the influence `Infₑ(f)`. Applying the Bonami–Beckner inequality to each `∂ₑ f` and summing
over `e` gives
`∑_S 4 |S| ρ^{2(|S|-1)} f̂(S)² ≤ (maxₑ Infₑ(f))^{2/(1+ρ²) - 1} · ∑_S 4 |S| f̂(S)²`,
the per-coordinate estimate behind the KKL theorem. The predicate `bph_RhoOptimise c` packages
the remaining one-variable optimization over `ρ`; it is proved with `c = 2` in
`StatMech.Probability.cro2_rhoOptimise`.

## Main definitions

* `StatMech.Probability.bph_deriv`: the discrete derivative `∂ₑ f`.
* `StatMech.Probability.bph_RhoOptimise`: the KKL inequality at `p = 1/2` in Fourier form, with
  the capped per-coordinate estimate as a hypothesis.

## Main results

* `StatMech.Probability.bph_perCoord_hc`: Bonami–Beckner for `∂ₑ 1_A`.
* `StatMech.Probability.bph_capped_hc`: the summed estimate above.
* `StatMech.Probability.bph_KKL`: `bph_RhoOptimise c` implies `KKLHypercontractive (1/2) c`.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014, Section 9.6.
* D. Falik, A. Samorodnitsky, *Edge-isoperimetric inequalities and influences*, Combin. Probab.
  Comput. 16 (2007).
-/


open scoped BigOperators
open Finset
open Real

namespace StatMech.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The discrete derivative `∂ₑ f (ω) = f(ω^{e ↦ 1}) - f(ω^{e ↦ 0})`. -/
noncomputable def bph_deriv (f : ConfigSpace ι → ℝ) (e : ι) : ConfigSpace ι → ℝ :=
  fun ω => f (StatMech.setOpen e ω) - f (StatMech.setClosed e ω)

theorem bph_noiseOp_sum_walsh (ρ : ℝ) (s : Finset (Finset ι)) (a : Finset ι → ℝ)
    (T : Finset ι → Finset ι) :
    bnt_noiseOp ρ (fun x => ∑ S ∈ s, a S * khc_walshChar (T S) x)
      = fun x => ∑ S ∈ s, (a S * ρ ^ (T S).card) * khc_walshChar (T S) x := by
  rw [khc_noiseOp_finset_sum]
  funext x
  apply Finset.sum_congr rfl
  intro S _
  rw [khc_noiseOp_const_mul ρ (a S) (khc_walshChar (T S))]
  change a S * bnt_noiseOp ρ (khc_walshChar (T S)) x = _
  rw [khc_noiseOp_walshChar_apply]
  ring

theorem bph_noiseOp_l2sq_relabel (ρ : ℝ) (s : Finset (Finset ι)) (a : Finset ι → ℝ)
    (T : Finset ι → Finset ι) (hTinj : Set.InjOn T s) :
    bnt_uexp (fun x => (bnt_noiseOp ρ (fun x => ∑ S ∈ s, a S * khc_walshChar (T S) x) x) ^ 2)
      = ∑ S ∈ s, (ρ ^ (T S).card) ^ 2 * (a S) ^ 2 := by
  rw [bph_noiseOp_sum_walsh, khc_uexp_sum_walsh_sq s (fun S => a S * ρ ^ (T S).card) T hTinj]
  apply Finset.sum_congr rfl
  intro S _; ring

theorem bph_noiseOp_deriv_l2sq (ρ : ℝ) (f : ConfigSpace ι → ℝ) (e : ι) :
    bnt_uexp (fun x => (bnt_noiseOp ρ (bph_deriv f e) x) ^ 2)
      = ∑ S ∈ univ.filter (fun S : Finset ι => e ∈ S),
          (ρ ^ (S.erase e).card) ^ 2 * (4 * (khc_fourierCoeff f S) ^ 2) := by
  have heq : bph_deriv f e
      = fun x => ∑ S ∈ univ.filter (fun S => e ∈ S),
          ((-2 : ℝ) * khc_fourierCoeff f S) * khc_walshChar (S.erase e) x := by
    funext ω; exact khc_deriv_fourier f e ω
  rw [heq, bph_noiseOp_l2sq_relabel ρ _ (fun S => (-2 : ℝ) * khc_fourierCoeff f S)
      (fun S => S.erase e) (khc_erase_injOn e)]
  apply Finset.sum_congr rfl
  intro S _; ring

omit [Fintype ι] in
theorem bph_abs_deriv_rpow {q : ℝ} (hq : 0 < q) (φ : ConfigSpace ι → Bool)
    (e : ι) (ω : ConfigSpace ι) :
    |bph_deriv (fun ω => if φ ω then (1 : ℝ) else 0) e ω| ^ q
      = (bph_deriv (fun ω => if φ ω then (1 : ℝ) else 0) e ω) ^ 2 := by
  unfold bph_deriv
  simp only
  by_cases hO : φ (StatMech.setOpen e ω) <;> by_cases hC : φ (StatMech.setClosed e ω) <;>
    simp [hO, hC, Real.one_rpow, Real.zero_rpow (ne_of_gt hq)]

theorem bph_uexp_deriv_sq (φ : ConfigSpace ι → Bool) (e : ι) :
    bnt_uexp (fun ω => (bph_deriv (fun ω => if φ ω then (1 : ℝ) else 0) e ω) ^ 2)
      = OSSS.infl (OSSS.bernoulliWeight (1 / 2 : ℝ)) (fun ω => if φ ω then (1 : ℝ) else 0) e := by
  unfold OSSS.infl bph_deriv
  rw [khc_expect_half]
  congr 1
  funext ω
  exact (khc_abs_diff_indicator φ e ω).symm

theorem bph_qnormPow_deriv {q : ℝ} (hq : 0 < q) (φ : ConfigSpace ι → Bool) (e : ι) :
    bnt_qnormPow q (bph_deriv (fun ω => if φ ω then (1 : ℝ) else 0) e)
      = OSSS.infl (OSSS.bernoulliWeight (1 / 2 : ℝ)) (fun ω => if φ ω then (1 : ℝ) else 0) e := by
  unfold bnt_qnormPow
  rw [show (fun ω => |bph_deriv (fun ω => if φ ω then (1 : ℝ) else 0) e ω| ^ q)
      = (fun ω => (bph_deriv (fun ω => if φ ω then (1 : ℝ) else 0) e ω) ^ 2)
    from by funext ω; exact bph_abs_deriv_rpow hq φ e ω]
  exact bph_uexp_deriv_sq φ e

theorem bph_qnorm_deriv_sq {ρ : ℝ} (φ : ConfigSpace ι → Bool) (e : ι) :
    (bnt_qnorm (1 + ρ ^ 2) (bph_deriv (fun ω => if φ ω then (1 : ℝ) else 0) e)) ^ 2
      = (OSSS.infl (OSSS.bernoulliWeight (1 / 2 : ℝ))
          (fun ω => if φ ω then (1 : ℝ) else 0) e) ^ (2 / (1 + ρ ^ 2)) := by
  have hq : (0 : ℝ) < 1 + ρ ^ 2 := by positivity
  unfold bnt_qnorm
  rw [bph_qnormPow_deriv hq φ e]
  set Ie := OSSS.infl (OSSS.bernoulliWeight (1 / 2 : ℝ)) (fun ω => if φ ω then (1 : ℝ) else 0) e
    with hIe
  have hIenn : 0 ≤ Ie := by
    rw [hIe]
    exact OSSS.infl_nonneg (OSSS.bernoulliWeight_isProbWeight (by norm_num) (by norm_num)) _ e
  rw [← Real.rpow_natCast (Ie ^ (1 / (1 + ρ ^ 2))) 2, ← Real.rpow_mul hIenn]
  congr 1
  push_cast
  field_simp

/-- Bonami–Beckner applied to `∂ₑ 1_A`: `∑_{S ∋ e} ρ^{2|S \ {e}|} · 4 f̂(S)² ≤
  Infₑ(1_A)^{2/(1+ρ²)}`. -/
theorem bph_perCoord_hc {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (φ : ConfigSpace ι → Bool) (e : ι) :
    (∑ S ∈ univ.filter (fun S : Finset ι => e ∈ S),
        (ρ ^ (S.erase e).card) ^ 2
          * (4 * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2))
      ≤ (OSSS.infl (OSSS.bernoulliWeight (1 / 2 : ℝ))
          (fun ω => if φ ω then (1 : ℝ) else 0) e) ^ (2 / (1 + ρ ^ 2)) := by
  set f := fun ω => if φ ω then (1 : ℝ) else 0 with hf
  have hhc : bnt_qnorm 2 (bnt_noiseOp ρ (bph_deriv f e)) ≤ bnt_qnorm (1 + ρ ^ 2) (bph_deriv f e) :=
    khc_hypercontractivity_general h0 h1 (bph_deriv f e)
  have hlhs : 0 ≤ bnt_qnorm 2 (bnt_noiseOp ρ (bph_deriv f e)) := bnt_qnorm_nonneg 2 _
  have hrhs : 0 ≤ bnt_qnorm (1 + ρ ^ 2) (bph_deriv f e) := bnt_qnorm_nonneg _ _
  have hsq : (bnt_qnorm 2 (bnt_noiseOp ρ (bph_deriv f e))) ^ 2
      ≤ (bnt_qnorm (1 + ρ ^ 2) (bph_deriv f e)) ^ 2 := by nlinarith [hhc, hlhs, hrhs]
  rw [vtp_qnorm2_sq, vtp_qnormPow2_eq_uexp_sq, bph_noiseOp_deriv_l2sq,
      bph_qnorm_deriv_sq φ e] at hsq
  exact hsq

/-- `bph_perCoord_hc` summed over all coordinates. -/
theorem bph_summed_hc {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (φ : ConfigSpace ι → Bool) :
    (∑ S : Finset ι, (S.card : ℝ) * ((ρ ^ (S.card - 1)) ^ 2
        * (4 * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2)))
      ≤ ∑ e : ι, (OSSS.infl (OSSS.bernoulliWeight (1 / 2 : ℝ))
          (fun ω => if φ ω then (1 : ℝ) else 0) e) ^ (2 / (1 + ρ ^ 2)) := by
  set c := fun S : Finset ι => (4 * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2)
    with hc
  have hsum : (∑ e : ι, ∑ S ∈ univ.filter (fun S : Finset ι => e ∈ S),
        (ρ ^ (S.erase e).card) ^ 2 * c S)
      ≤ ∑ e : ι, (OSSS.infl (OSSS.bernoulliWeight (1 / 2 : ℝ))
          (fun ω => if φ ω then (1 : ℝ) else 0) e) ^ (2 / (1 + ρ ^ 2)) :=
    Finset.sum_le_sum (fun e _ => bph_perCoord_hc h0 h1 φ e)
  refine le_trans ?_ hsum
  have hlhs : (∑ e : ι, ∑ S ∈ univ.filter (fun S : Finset ι => e ∈ S),
        (ρ ^ (S.erase e).card) ^ 2 * c S)
      = ∑ S : Finset ι, (S.card : ℝ) * ((ρ ^ (S.card - 1)) ^ 2 * c S) := by
    have hinner : ∀ e : ι, (∑ S ∈ univ.filter (fun S : Finset ι => e ∈ S),
          (ρ ^ (S.erase e).card) ^ 2 * c S)
        = ∑ S ∈ univ.filter (fun S : Finset ι => e ∈ S),
            (ρ ^ (S.card - 1)) ^ 2 * c S := by
      intro e
      apply Finset.sum_congr rfl
      intro S hS
      rw [Finset.card_erase_of_mem (by simpa using hS)]
    simp_rw [hinner]
    have hsf : ∀ e : ι, (∑ S ∈ univ.filter (fun S : Finset ι => e ∈ S),
          (ρ ^ (S.card - 1)) ^ 2 * c S)
        = ∑ S : Finset ι, (if e ∈ S then (ρ ^ (S.card - 1)) ^ 2 * c S else 0) := by
      intro e; rw [Finset.sum_filter]
    simp_rw [hsf]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [hlhs]

omit [Fintype ι] [DecidableEq ι] in
/-- `x^θ ≤ δ^{θ-1} x` for `0 ≤ x ≤ δ` and `θ ≥ 1`. -/
theorem bph_cap_term (x δ θ : ℝ) (hx : 0 ≤ x) (hcap : x ≤ δ) (hθ : 1 ≤ θ) :
    x ^ θ ≤ δ ^ (θ - 1) * x := by
  rcases eq_or_lt_of_le hx with h0 | hpos
  · rw [← h0, Real.zero_rpow (by linarith), mul_zero]
  · have h1 : x ^ θ = x ^ (θ - 1) * x ^ (1 : ℝ) := by
      rw [← Real.rpow_add hpos]; ring_nf
    rw [h1, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx hcap (by linarith)) hx

/-- `∑ₑ Infₑ^{θ} ≤ (maxₑ Infₑ)^{θ-1} ∑ₑ Infₑ` with `θ = 2/(1+ρ²)`. -/
theorem bph_cap_sum [Nonempty ι] {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (φ : ConfigSpace ι → Bool) :
    (∑ e : ι, (OSSS.infl (OSSS.bernoulliWeight (1 / 2 : ℝ))
        (fun ω => if φ ω then (1 : ℝ) else 0) e) ^ (2 / (1 + ρ ^ 2)))
      ≤ (maxInfl (OSSS.bernoulliWeight (1 / 2 : ℝ)) (fun ω => if φ ω then (1 : ℝ) else 0))
          ^ (2 / (1 + ρ ^ 2) - 1)
        * (∑ S : Finset ι, 4 * (S.card : ℝ)
            * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2) := by
  set f := fun ω => if φ ω then (1 : ℝ) else 0 with hf
  set δ := maxInfl (OSSS.bernoulliWeight (1 / 2 : ℝ)) f with hδ
  set θ := 2 / (1 + ρ ^ 2) with hθdef
  have hθ1 : 1 ≤ θ := by
    rw [hθdef, le_div_iff₀ (by positivity)]; nlinarith [h1, h0]
  have hprob := OSSS.bernoulliWeight_isProbWeight (E := ι) (show (0 : ℝ) ≤ 1/2 by norm_num)
      (by norm_num)
  have hterm : ∀ e : ι, (OSSS.infl (OSSS.bernoulliWeight (1 / 2 : ℝ)) f e) ^ θ
      ≤ δ ^ (θ - 1) * (OSSS.infl (OSSS.bernoulliWeight (1 / 2 : ℝ)) f e) :=
    fun e => bph_cap_term _ _ _ (OSSS.infl_nonneg hprob f e) (kkl_infl_le_maxInfl _ f e) hθ1
  calc (∑ e : ι, (OSSS.infl (OSSS.bernoulliWeight (1 / 2 : ℝ)) f e) ^ θ)
      ≤ ∑ e : ι, δ ^ (θ - 1) * (OSSS.infl (OSSS.bernoulliWeight (1 / 2 : ℝ)) f e) :=
        Finset.sum_le_sum (fun e _ => hterm e)
    _ = δ ^ (θ - 1) * (∑ e : ι, OSSS.infl (OSSS.bernoulliWeight (1 / 2 : ℝ)) f e) := by
        rw [Finset.mul_sum]
    _ = δ ^ (θ - 1) * (∑ S : Finset ι, 4 * (S.card : ℝ) * (khc_fourierCoeff f S) ^ 2) := by
        rw [show (∑ e : ι, OSSS.infl (OSSS.bernoulliWeight (1 / 2 : ℝ)) f e)
            = totalInfl (OSSS.bernoulliWeight (1 / 2 : ℝ)) f from rfl,
            khc_totalInfl_eq_fourierWeight φ]

/-- The capped per-coordinate hypercontractive estimate: `∑_S 4 |S| ρ^{2(|S|-1)} f̂(S)² ≤
  δ^{2/(1+ρ²) - 1} ∑_S 4 |S| f̂(S)²`, with `δ = maxₑ Infₑ(1_A)`. -/
theorem bph_capped_hc [Nonempty ι] {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (φ : ConfigSpace ι → Bool) :
    (∑ S : Finset ι, 4 * (S.card : ℝ) * (ρ ^ (S.card - 1)) ^ 2
        * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2)
      ≤ (maxInfl (OSSS.bernoulliWeight (1 / 2 : ℝ)) (fun ω => if φ ω then (1 : ℝ) else 0))
          ^ (2 / (1 + ρ ^ 2) - 1)
        * (∑ S : Finset ι, 4 * (S.card : ℝ)
            * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2) := by
  refine le_trans ?_ (le_trans (bph_summed_hc h0 h1 φ) (bph_cap_sum h0 h1 φ))
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro S _; ring

/-- The KKL inequality at `p = 1/2` in Fourier form, with the capped estimate `bph_capped_hc` (for
  all `ρ ∈ [0, 1]`) as a hypothesis. It holds with `c = 2` (`cro2_rhoOptimise`). -/
def bph_RhoOptimise (c : ℝ) : Prop :=
  ∀ {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (φ : ConfigSpace E → Bool),
    (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
        (∑ S : Finset E, 4 * (S.card : ℝ) * (ρ ^ (S.card - 1)) ^ 2
            * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2)
          ≤ (maxInfl (OSSS.bernoulliWeight (1 / 2 : ℝ)) (fun ω => if φ ω then (1 : ℝ) else 0))
              ^ (2 / (1 + ρ ^ 2) - 1)
            * (∑ S : Finset E, 4 * (S.card : ℝ)
                * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2)) →
      c * (∑ S ∈ (univ.erase (∅ : Finset E)),
            (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2)
          * Real.log (1 / maxInfl (OSSS.bernoulliWeight (1 / 2 : ℝ))
              (fun ω => if φ ω then (1 : ℝ) else 0))
        ≤ ∑ S : Finset E, 4 * (S.card : ℝ)
            * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2

/-- `bph_RhoOptimise 0` holds trivially. -/
theorem bph_rhoOptimise_zero : bph_RhoOptimise 0 := by
  intro E _ _ _ φ _
  rw [zero_mul, zero_mul]
  exact kls_W_nonneg φ

/-- `bph_RhoOptimise c` implies `kls_LogOptimisation c`. -/
theorem bph_logOptimisation_of_rho {c : ℝ} (H : bph_RhoOptimise c) :
    kls_LogOptimisation c := by
  intro E _ _ _ φ _hfluct
  exact H φ (fun ρ h0 h1 => bph_capped_hc h0 h1 φ)

/-- `bph_RhoOptimise c` implies the KKL inequality `KKLHypercontractive (1/2) c`. -/
theorem bph_KKL {c : ℝ} (H : bph_RhoOptimise c) :
    KKLHypercontractive (1 / 2 : ℝ) c :=
  kls_logSobolevStep (bph_logOptimisation_of_rho H)

end StatMech.Probability

end

/-! Original Atlas module `MathlibExt.Probability.Hypercontractivity.RhoOptimiseEngine`. -/
section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Integrating a noise-stability bound over the noise parameter

For coefficients `c i ≥ 0` and degrees `d i`, let `W = ∑ d_i c_i`, `V = ∑_{d_i ≠ 0} c_i` and
`lhs(u) = ∑ d_i (1-u)^(d_i - 1) c_i`. If the "master" bound `lhs(u) ≤ δ^(u/(2-u)) W` holds for all
`u ∈ [0, 1]` (`Hmaster`), integrating over `u` gives `V log(1/δ) ≤ 2W` (`roe_logGain`). This is the
integration step of KKL/Talagrand-type arguments.

`Hmaster` is a hypothesis: in applications it comes from hypercontractivity of the noise operator.
No unproved predicate is defined in this file.

## Main definitions

* `StatMech.Probability.roe_lhs`, `StatMech.Probability.roe_W`, `StatMech.Probability.roe_V`.

## Main results

* `StatMech.Probability.roe_integral_lhs`: `∫₀¹ lhs = V`.
* `StatMech.Probability.roe_integral_rhs_le`: `∫₀¹ δ^(u/(2-u)) du ≤ 2 / log(1/δ)`.
* `StatMech.Probability.roe_logGain`, `StatMech.Probability.roe_logGain_four`.
-/


open scoped BigOperators
open Finset
open Real Filter Topology
open intervalIntegral MeasureTheory

namespace StatMech.Probability

/-- `∫_a^b exp(c x) dx = (exp(c b) - exp(c a)) / c` for `c ≠ 0`. -/
theorem roe_integral_exp_mul (c : ℝ) (hc : c ≠ 0) (a b : ℝ) :
    ∫ x in a..b, Real.exp (c * x) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) hc, integral_exp]
  rw [smul_eq_mul]; field_simp

/-- `∫₀¹ exp(-(t/2) u) du ≤ 2/t` for `t > 0`. -/
theorem roe_integral_exp_le (t : ℝ) (ht : 0 < t) :
    (∫ u in (0:ℝ)..1, Real.exp (-(t / 2) * u)) ≤ 2 / t := by
  have hc : -(t / 2) ≠ 0 := by intro h; nlinarith
  rw [roe_integral_exp_mul (-(t / 2)) hc 0 1]
  rw [mul_one, mul_zero, Real.exp_zero]
  have hexp : (0:ℝ) < Real.exp (-(t / 2)) := Real.exp_pos _
  have key : (Real.exp (-(t / 2)) - 1) / -(t / 2) = (1 - Real.exp (-(t / 2))) / (t / 2) := by
    field_simp; ring
  rw [key, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [hexp]

/-- `∫₀¹ (1 - u)ⁿ du = 1/(n + 1)`. -/
theorem roe_integral_one_sub_pow (n : ℕ) :
    ∫ u in (0:ℝ)..1, (1 - u) ^ n = 1 / (n + 1) := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1) (fun x => x ^ n) 1
  rw [h]
  norm_num [integral_pow]

/-- `u ↦ δ^(u/(2-u))` is interval integrable on `[0, 1]` for `δ > 0`. -/
theorem roe_rpow_integrable (δ : ℝ) (hδ0 : 0 < δ) :
    IntervalIntegrable (fun u => δ ^ (u / (2 - u))) MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by norm_num)]
  apply ContinuousOn.congr (f := fun u => Real.exp (Real.log δ * (u / (2 - u))))
  · apply ContinuousOn.comp (g := Real.exp) Real.continuous_exp.continuousOn
    · apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.div continuousOn_id (by fun_prop)
      intro x hx
      simp only [Set.mem_Icc] at hx
      intro h; linarith [hx.2]
    · exact Set.mapsTo_univ _ _
  · intro u _; simp only; rw [Real.rpow_def_of_pos hδ0]

/-- `∫₀¹ δ^(u/(2-u)) du ≤ 2 / (-log δ)` for `0 < δ < 1`. -/
theorem roe_integral_rhs_le (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∫ u in (0:ℝ)..1, δ ^ (u / (2 - u))) ≤ 2 / (-(Real.log δ)) := by
  have ht : 0 < -(Real.log δ) := by have := Real.log_neg hδ0 hδ1; linarith
  refine le_trans ?_ (roe_integral_exp_le _ ht)
  apply intervalIntegral.integral_mono_on (by norm_num)
  · exact roe_rpow_integrable δ hδ0
  · apply Continuous.intervalIntegrable; fun_prop
  · intro u hu
    simp only [Set.mem_Icc] at hu
    rw [Real.rpow_def_of_pos hδ0]
    apply Real.exp_le_exp.mpr
    have hlogneg : Real.log δ < 0 := Real.log_neg hδ0 hδ1
    have h2u : (0:ℝ) < 2 - u := by linarith [hu.2]
    rw [show -(-(Real.log δ) / 2) * u = Real.log δ * (u / 2) from by ring]
    apply mul_le_mul_of_nonpos_left _ (le_of_lt hlogneg)
    rw [div_le_div_iff₀ (by norm_num) h2u]
    nlinarith [hu.1]

variable {ι : Type*} [Fintype ι]

/-- The function `u ↦ ∑ d_i (1-u)^(d_i - 1) c_i`. -/
noncomputable def roe_lhs (d : ι → ℕ) (c : ι → ℝ) (u : ℝ) : ℝ :=
  ∑ i : ι, (d i : ℝ) * (1 - u) ^ (d i - 1) * c i

/-- The weighted total `W = ∑ d_i c_i`. -/
noncomputable def roe_W (d : ι → ℕ) (c : ι → ℝ) : ℝ :=
  ∑ i : ι, (d i : ℝ) * c i

/-- The total `V = ∑_{d_i ≠ 0} c_i`. -/
noncomputable def roe_V (d : ι → ℕ) (c : ι → ℝ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => d i ≠ 0), c i

theorem roe_W_nonneg {d : ι → ℕ} {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    0 ≤ roe_W d c :=
  Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hc i)

theorem roe_V_nonneg {d : ι → ℕ} {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    0 ≤ roe_V d c :=
  Finset.sum_nonneg fun i _ => hc i

omit [Fintype ι] in
/-- Each summand of `roe_lhs` is interval integrable on `[0, 1]`. -/
theorem roe_summand_intervalIntegrable (d : ι → ℕ) (c : ι → ℝ) (i : ι) :
    IntervalIntegrable (fun u => (d i : ℝ) * (1 - u) ^ (d i - 1) * c i)
      MeasureTheory.volume 0 1 := by
  apply Continuous.intervalIntegrable; fun_prop

omit [Fintype ι] in
/-- `∫₀¹ d (1-u)^(d-1) c du` is `c` if `d ≠ 0` and `0` otherwise. -/
theorem roe_integral_summand (d : ι → ℕ) (c : ι → ℝ) (i : ι) :
    (∫ u in (0:ℝ)..1, (d i : ℝ) * (1 - u) ^ (d i - 1) * c i)
      = (if d i = 0 then 0 else c i) := by
  rw [show (fun u => (d i : ℝ) * (1 - u) ^ (d i - 1) * c i)
      = (fun u => ((d i : ℝ) * c i) * (1 - u) ^ (d i - 1)) from by funext u; ring]
  rw [intervalIntegral.integral_const_mul, roe_integral_one_sub_pow]
  by_cases hi : d i = 0
  · rw [if_pos hi, hi]; simp
  · rw [if_neg hi]
    have hpos : 0 < d i := Nat.pos_of_ne_zero hi
    have hh : (d i - 1 : ℕ) + 1 = d i := Nat.succ_pred_eq_of_pos hpos
    have hc1 : (↑(d i - 1) + 1 : ℝ) = (d i : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) hh
      push_cast at this; linarith
    rw [hc1]
    have hcardpos : (0:ℝ) < (d i : ℝ) := by exact_mod_cast hpos
    field_simp

/-- `∫₀¹ roe_lhs d c = roe_V d c`. -/
theorem roe_integral_lhs (d : ι → ℕ) (c : ι → ℝ) :
    (∫ u in (0:ℝ)..1, roe_lhs d c u) = roe_V d c := by
  unfold roe_lhs roe_V
  rw [intervalIntegral.integral_finsetSum
      (fun i _ => roe_summand_intervalIntegrable d c i)]
  rw [show (∑ i : ι, ∫ u in (0:ℝ)..1, (d i : ℝ) * (1 - u) ^ (d i - 1) * c i)
      = ∑ i : ι, (if d i = 0 then (0:ℝ) else c i) from by
    apply Finset.sum_congr rfl; intro i _; rw [roe_integral_summand]]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]

/-- Integration step: if `roe_lhs d c u ≤ δ^(u/(2-u)) W` for all `u ∈ [0, 1]` (`Hmaster`), then
`V log(1/δ) ≤ 2W`. -/
theorem roe_logGain {d : ι → ℕ} {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) {δ : ℝ} (hδ : 0 ≤ δ)
    (Hmaster : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → roe_lhs d c u ≤ δ ^ (u / (2 - u)) * roe_W d c) :
    roe_V d c * Real.log (1 / δ) ≤ 2 * roe_W d c := by
  set W := roe_W d c with hW
  set V := roe_V d c with hV
  have hWnn : 0 ≤ W := roe_W_nonneg hc
  have hVnn : 0 ≤ V := roe_V_nonneg hc
  rcases lt_trichotomy δ 1 with hδ1 | hδ1 | hδ1
  · rcases eq_or_lt_of_le hδ with hδ0 | hδ0
    · rw [← hδ0, div_zero, Real.log_zero, mul_zero]; linarith
    · have ht : 0 < -(Real.log δ) := by have := Real.log_neg hδ0 hδ1; linarith
      have hlogeq : Real.log (1 / δ) = -(Real.log δ) := by
        rw [Real.log_div one_ne_zero (ne_of_gt hδ0), Real.log_one, zero_sub]
      have hIntLhs : (∫ u in (0:ℝ)..1, roe_lhs d c u) = V := roe_integral_lhs d c
      have hIntRhs : (∫ u in (0:ℝ)..1, δ ^ (u / (2 - u)) * W) ≤ W * (2 / (-(Real.log δ))) := by
        rw [intervalIntegral.integral_mul_const, mul_comm W _]
        exact mul_le_mul_of_nonneg_right (roe_integral_rhs_le δ hδ0 hδ1) hWnn
      have hmono : (∫ u in (0:ℝ)..1, roe_lhs d c u)
          ≤ (∫ u in (0:ℝ)..1, δ ^ (u / (2 - u)) * W) := by
        apply intervalIntegral.integral_mono_on (by norm_num)
        · unfold roe_lhs
          apply Continuous.intervalIntegrable; fun_prop
        · exact (roe_rpow_integrable δ hδ0).mul_const W
        · intro u hu
          simp only [Set.mem_Icc] at hu
          exact Hmaster u hu.1 hu.2
      rw [hIntLhs] at hmono
      have hfin : V ≤ W * (2 / (-(Real.log δ))) := le_trans hmono hIntRhs
      rw [hlogeq]
      rw [mul_div_assoc'] at hfin
      rw [le_div_iff₀ ht] at hfin
      nlinarith [hfin, ht]
  · rw [hδ1, div_one, Real.log_one, mul_zero]; linarith
  · have hlog : Real.log (1 / δ) ≤ 0 := by
      rw [Real.log_div one_ne_zero (by linarith), Real.log_one, zero_sub, neg_nonpos]
      exact Real.log_nonneg (by linarith)
    nlinarith [hVnn, hWnn, hlog]

/-- `roe_logGain` with coefficients `4 c_i`, in the form used by the KKL applications. -/
theorem roe_logGain_four {d : ι → ℕ} {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) {δ : ℝ} (hδ : 0 ≤ δ)
    (Hmaster : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      (∑ i : ι, 4 * (d i : ℝ) * (1 - u) ^ (d i - 1) * c i)
        ≤ δ ^ (u / (2 - u)) * (∑ i : ι, 4 * (d i : ℝ) * c i)) :
    2 * (∑ i ∈ univ.filter (fun i => d i ≠ 0), c i) * Real.log (1 / δ)
      ≤ ∑ i : ι, 4 * (d i : ℝ) * c i := by
  set c' : ι → ℝ := fun i => 4 * c i with hc'
  have hc'nn : ∀ i, 0 ≤ c' i := fun i => by rw [hc']; exact mul_nonneg (by norm_num) (hc i)
  have hWeq : roe_W d c' = ∑ i : ι, 4 * (d i : ℝ) * c i := by
    unfold roe_W; apply Finset.sum_congr rfl; intro i _; rw [hc']; ring
  have hVeq : roe_V d c' = 4 * ∑ i ∈ univ.filter (fun i => d i ≠ 0), c i := by
    unfold roe_V; rw [Finset.mul_sum]
  have hmaster' : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → roe_lhs d c' u ≤ δ ^ (u / (2 - u)) * roe_W d c' := by
    intro u hu0 hu1
    have h := Hmaster u hu0 hu1
    rw [hWeq]
    calc roe_lhs d c' u
        = ∑ i : ι, 4 * (d i : ℝ) * (1 - u) ^ (d i - 1) * c i := by
          unfold roe_lhs; apply Finset.sum_congr rfl; intro i _; rw [hc']; ring
      _ ≤ δ ^ (u / (2 - u)) * (∑ i : ι, 4 * (d i : ℝ) * c i) := h
  have hgain := roe_logGain hc'nn hδ hmaster'
  rw [hVeq, hWeq] at hgain
  linarith [hgain]

end StatMech.Probability

end

/-! Original Atlas module `CSLibExt.Complexity.BooleanFunctions.KKL.KKLUniform`. -/
section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-!
# The KKL inequality on the uniform cube with constant 2

Integrating the capped per-coordinate hypercontractive estimate (`bph_capped_hc`) over the noise
parameter, with `ρ² = 1 - u` and `u ∈ [0, 1]`, gives
`4 · ∑_{S ≠ ∅} f̂(S)² ≤ (∫₀¹ δ^{u/(2-u)} du) · ∑_S 4 |S| f̂(S)²` with `δ = maxₑ Infₑ(1_A)`.
Since `∫₀¹ δ^{u/(2-u)} du ≤ 2 / log (1/δ)`, this is
`2 · Var(1_A) · log (1 / δ) ≤ ∑ₑ Infₑ(1_A)`: the KKL inequality for the uniform measure with
constant `2` (`cro2_rhoOptimise`).

## Main results

* `StatMech.Probability.cro2_integral_lhs`: `∫₀¹ ∑_S 4 |S| (1-u)^{|S|-1} c_S du =
  4 ∑_{S ≠ ∅} c_S`.
* `StatMech.Probability.cro2_integral_rhs_le`: `∫₀¹ δ^{u/(2-u)} du ≤ 2 / log (1/δ)` for
  `0 < δ < 1`.
* `StatMech.Probability.cro2_rhoOptimise`: `bph_RhoOptimise 2`.

## References

* D. Falik, A. Samorodnitsky, *Edge-isoperimetric inequalities and influences*, Combin. Probab.
  Comput. 16 (2007).
* R. Rossignol, *Threshold for monotone symmetric properties through a logarithmic Sobolev
  inequality*, Ann. Probab. 34 (2006).
-/


open scoped BigOperators
open Finset
open Real Filter Topology
open intervalIntegral MeasureTheory

namespace StatMech.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `∫_a^b exp (c x) dx = (exp (c b) - exp (c a)) / c` for `c ≠ 0`. -/
theorem cro2_integral_exp_mul (c : ℝ) (hc : c ≠ 0) (a b : ℝ) :
    ∫ x in a..b, Real.exp (c * x) = (Real.exp (c * b) - Real.exp (c * a)) / c :=
  roe_integral_exp_mul c hc a b

/-- `∫₀¹ exp (-(t/2) u) du ≤ 2 / t` for `t > 0`. -/
theorem cro2_integral_exp_le (t : ℝ) (ht : 0 < t) :
    (∫ u in (0 : ℝ)..1, Real.exp (-(t / 2) * u)) ≤ 2 / t := by
  have hc : -(t / 2) ≠ 0 := by intro h; nlinarith
  rw [cro2_integral_exp_mul (-(t / 2)) hc 0 1]
  rw [mul_one, mul_zero, Real.exp_zero]
  have hexp : (0 : ℝ) < Real.exp (-(t / 2)) := Real.exp_pos _
  have key : (Real.exp (-(t / 2)) - 1) / -(t / 2) = (1 - Real.exp (-(t / 2))) / (t / 2) := by
    field_simp; ring
  rw [key, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [hexp]

/-- `∫₀¹ (1 - u)^n du = 1 / (n + 1)`. -/
theorem cro2_integral_one_sub_pow (n : ℕ) :
    ∫ u in (0 : ℝ)..1, (1 - u) ^ n = 1 / (n + 1) := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) (fun x => x ^ n) 1
  rw [h]
  norm_num [integral_pow]

omit [Fintype ι] [DecidableEq ι] in
theorem cro2_summand_intervalIntegrable (cf : Finset ι → ℝ) (S : Finset ι) :
    IntervalIntegrable (fun u => 4 * (S.card : ℝ) * (1 - u) ^ (S.card - 1) * cf S)
      MeasureTheory.volume 0 1 := by
  apply Continuous.intervalIntegrable
  fun_prop

omit [Fintype ι] in
theorem cro2_integral_summand (cf : Finset ι → ℝ) (S : Finset ι) :
    (∫ u in (0 : ℝ)..1, 4 * (S.card : ℝ) * (1 - u) ^ (S.card - 1) * cf S)
      = (if S = ∅ then 0 else 4 * cf S) := by
  rw [show (fun u => 4 * (S.card : ℝ) * (1 - u) ^ (S.card - 1) * cf S)
      = (fun u => (4 * (S.card : ℝ) * cf S) * (1 - u) ^ (S.card - 1)) from by funext u; ring]
  rw [intervalIntegral.integral_const_mul, cro2_integral_one_sub_pow]
  by_cases hS : S = ∅
  · subst hS; simp
  · rw [if_neg hS]
    have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    have hh : (S.card - 1 : ℕ) + 1 = S.card := Nat.succ_pred_eq_of_pos hpos
    have hc1 : (↑(S.card - 1) + 1 : ℝ) = (S.card : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) hh
      push_cast at this; linarith
    rw [hc1]
    have hcardpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hpos
    field_simp

/-- Integrating the damped total-influence weights over the noise parameter: `∫₀¹ ∑_S 4 |S|
  (1-u)^{|S|-1} c_S du = 4 ∑_{S ≠ ∅} c_S`. -/
theorem cro2_integral_lhs (cf : Finset ι → ℝ) :
    (∫ u in (0 : ℝ)..1, ∑ S : Finset ι, 4 * (S.card : ℝ) * (1 - u) ^ (S.card - 1) * cf S)
      = 4 * ∑ S ∈ (univ.erase (∅ : Finset ι)), cf S := by
  rw [intervalIntegral.integral_finsetSum
      (fun S _ => cro2_summand_intervalIntegrable cf S)]
  simp_rw [cro2_integral_summand cf]
  rw [← Finset.add_sum_erase univ (fun S => if S = ∅ then (0 : ℝ) else 4 * cf S)
      (Finset.mem_univ ∅)]
  rw [if_pos rfl, zero_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [if_neg (Finset.ne_of_mem_erase hS)]

theorem cro2_rpow_integrable (δ : ℝ) (hδ0 : 0 < δ) :
    IntervalIntegrable (fun u => δ ^ (u / (2 - u))) MeasureTheory.volume 0 1 :=
  roe_rpow_integrable δ hδ0

/-- `∫₀¹ δ^{u/(2-u)} du ≤ 2 / log (1/δ)` for `0 < δ < 1`. -/
theorem cro2_integral_rhs_le (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∫ u in (0 : ℝ)..1, δ ^ (u / (2 - u))) ≤ 2 / (-(Real.log δ)) := by
  have ht : 0 < -(Real.log δ) := by have := Real.log_neg hδ0 hδ1; linarith
  refine le_trans ?_ (cro2_integral_exp_le _ ht)
  apply intervalIntegral.integral_mono_on (by norm_num)
  · exact cro2_rpow_integrable δ hδ0
  · apply Continuous.intervalIntegrable; fun_prop
  · intro u hu
    simp only [Set.mem_Icc] at hu
    rw [Real.rpow_def_of_pos hδ0]
    apply Real.exp_le_exp.mpr
    have hlogneg : Real.log δ < 0 := Real.log_neg hδ0 hδ1
    have h2u : (0 : ℝ) < 2 - u := by linarith [hu.2]
    rw [show -(-(Real.log δ) / 2) * u = Real.log δ * (u / 2) from by ring]
    apply mul_le_mul_of_nonpos_left _ (le_of_lt hlogneg)
    rw [div_le_div_iff₀ (by norm_num) h2u]
    nlinarith [hu.1]

/-- The capped estimate in the variable `u = 1 - ρ²`: `∑_S 4 |S| (1-u)^{|S|-1} f̂(S)² ≤ δ^{u/(2-u)}
  ∑_S 4 |S| f̂(S)²`. -/
theorem cro2_master_sub {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    (φ : ConfigSpace E → Bool)
    (Hcap : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
        (∑ S : Finset E, 4 * (S.card : ℝ) * (ρ ^ (S.card - 1)) ^ 2
            * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2)
          ≤ (maxInfl (OSSS.bernoulliWeight (1 / 2 : ℝ)) (fun ω => if φ ω then (1 : ℝ) else 0))
              ^ (2 / (1 + ρ ^ 2) - 1)
            * (∑ S : Finset E, 4 * (S.card : ℝ)
                * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2))
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (∑ S : Finset E, 4 * (S.card : ℝ) * (1 - u) ^ (S.card - 1)
        * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2)
      ≤ (maxInfl (OSSS.bernoulliWeight (1 / 2 : ℝ)) (fun ω => if φ ω then (1 : ℝ) else 0))
          ^ (u / (2 - u))
        * (∑ S : Finset E, 4 * (S.card : ℝ)
            * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2) := by
  have hu1' : (0 : ℝ) ≤ 1 - u := by linarith
  set ρ := Real.sqrt (1 - u) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ1 : ρ ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hρsq : ρ ^ 2 = 1 - u := Real.sq_sqrt hu1'
  have H := Hcap ρ hρ0 hρ1
  have hpow : ∀ S : Finset E, (ρ ^ (S.card - 1)) ^ 2 = (1 - u) ^ (S.card - 1) := by
    intro S; rw [← pow_mul, mul_comm, pow_mul, hρsq]
  have hexp : (2 : ℝ) / (1 + ρ ^ 2) - 1 = u / (2 - u) := by
    rw [hρsq]
    have h1 : (1 : ℝ) + (1 - u) = 2 - u := by ring
    rw [h1, div_sub_one (by linarith : (2 : ℝ) - u ≠ 0)]
    ring_nf
  rw [hexp] at H
  simp_rw [hpow] at H
  exact H

/-- **KKL inequality** for the uniform measure, Fourier form with constant `2` (after J. Kahn, G.
  Kalai, N. Linial, *The influence of variables on Boolean functions*, FOCS 1988; this proof
  follows D. Falik, A. Samorodnitsky, *Edge-isoperimetric inequalities and influences*, 2007): `2
  · ∑_{S ≠ ∅} f̂(S)² · log (1 / maxₑ Infₑ) ≤ ∑_S 4 |S| f̂(S)²` for every Boolean function. -/
theorem cro2_rhoOptimise : bph_RhoOptimise 2 := by
  intro E _ _ _ φ Hcap
  set f := fun ω => if φ ω then (1 : ℝ) else 0 with hf
  set cf := fun S : Finset E => (khc_fourierCoeff f S) ^ 2 with hcf
  set δ := maxInfl (OSSS.bernoulliWeight (1 / 2 : ℝ)) f with hδ
  set V := ∑ S ∈ (univ.erase (∅ : Finset E)), cf S with hV
  set W := ∑ S : Finset E, 4 * (S.card : ℝ) * cf S with hW
  have hWnn : 0 ≤ W := by
    rw [hW]; exact Finset.sum_nonneg (fun S _ => by positivity)
  have hVnn : 0 ≤ V := by rw [hV]; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hδnn : 0 ≤ δ := by
    rw [hδ]
    exact kkl_maxInfl_nonneg
      (OSSS.bernoulliWeight_isProbWeight (E := E) (by norm_num) (by norm_num)) f
  change 2 * V * Real.log (1 / δ) ≤ W
  rcases lt_trichotomy δ 1 with hδ1 | hδ1 | hδ1
  · rcases eq_or_lt_of_le hδnn with hδ0 | hδ0
    · rw [← hδ0, div_zero, Real.log_zero, mul_zero]; exact hWnn
    · have ht : 0 < -(Real.log δ) := by have := Real.log_neg hδ0 hδ1; linarith
      have hlogeq : Real.log (1 / δ) = -(Real.log δ) := by
        rw [Real.log_div one_ne_zero (ne_of_gt hδ0), Real.log_one, zero_sub]
      have hIntLhs : (∫ u in (0 : ℝ)..1, ∑ S : Finset E, 4 * (S.card : ℝ)
          * (1 - u) ^ (S.card - 1) * cf S) = 4 * V := by
        rw [cro2_integral_lhs cf]
      have hIntRhs : (∫ u in (0 : ℝ)..1, δ ^ (u / (2 - u)) * W) ≤ W * (2 / (-(Real.log δ))) := by
        rw [intervalIntegral.integral_mul_const]
        rw [mul_comm W _]
        apply mul_le_mul_of_nonneg_right (cro2_integral_rhs_le δ hδ0 hδ1) hWnn
      have hmono : (∫ u in (0 : ℝ)..1, ∑ S : Finset E, 4 * (S.card : ℝ)
            * (1 - u) ^ (S.card - 1) * cf S)
          ≤ (∫ u in (0 : ℝ)..1, δ ^ (u / (2 - u)) * W) := by
        apply intervalIntegral.integral_mono_on (by norm_num)
        · apply Continuous.intervalIntegrable; fun_prop
        · exact (cro2_rpow_integrable δ hδ0).mul_const W
        · intro u hu
          simp only [Set.mem_Icc] at hu
          have := cro2_master_sub φ Hcap u hu.1 hu.2
          calc (∑ S : Finset E, 4 * (S.card : ℝ) * (1 - u) ^ (S.card - 1) * cf S)
              = (∑ S : Finset E, 4 * (S.card : ℝ) * (1 - u) ^ (S.card - 1)
                  * (khc_fourierCoeff f S) ^ 2) := by
                apply Finset.sum_congr rfl; intro S _; rw [hcf]
            _ ≤ δ ^ (u / (2 - u)) * W := this
      rw [hIntLhs] at hmono
      have hfin : 4 * V ≤ W * (2 / (-(Real.log δ))) := le_trans hmono hIntRhs
      rw [hlogeq]
      rw [mul_div_assoc'] at hfin
      rw [le_div_iff₀ ht] at hfin
      nlinarith [hfin, ht]
  · rw [hδ1, div_one, Real.log_one, mul_zero]; exact hWnn
  · have hlog : Real.log (1 / δ) ≤ 0 := by
      rw [Real.log_div one_ne_zero (by linarith), Real.log_one, zero_sub, neg_nonpos]
      exact Real.log_nonneg (by linarith)
    nlinarith [hVnn, hWnn, hlog]

end StatMech.Probability

end

section

namespace OMA.CubeTransfer
open Finset OMA.S_mo_350802

/-- The subsets associated with the Boolean configurations. -/
def asSet (N : ℕ) : (Fin N → Bool) ≃ Finset (Fin N) where
  toFun x := univ.filter (fun i => x i = true)
  invFun S := fun i => decide (i ∈ S)
  left_inv x := by funext i; cases hx : x i <;> simp [hx]
  right_inv S := by ext i; simp

@[simp] theorem mem_asSet {N : ℕ} (x : Fin N → Bool) (i : Fin N) :
    i ∈ asSet N x ↔ x i = true := by simp [asSet]

theorem expect_fraction {N : ℕ} (P : Finset (Fin N) → Prop) [DecidablePred P] :
    (∑ x : Fin N → Bool, if P (asSet N x) then (1:ℝ) else 0) / 2^N =
       fraction univ P := by
  classical
  rw [Fintype.sum_equiv (asSet N) _ (fun S => if P S then (1:ℝ) else 0) (by intro x; rfl)]
  simp [fraction, Finset.sum_boole, Fintype.card_finset]
  congr 1
  ext S
  simp

def toggle {N : ℕ} (i : Fin N) (S : Finset (Fin N)) :=
  if i ∈ S then S.erase i else insert i S

theorem set_bit {N : ℕ} (x : Fin N → Bool) (i : Fin N) (v : Bool) :
    asSet N (Function.update x i v) =
      if v then insert i (asSet N x) else (asSet N x).erase i := by
  ext j
  by_cases h : j = i
  · subst j; cases v <;> simp
  · cases v <;> simp [h]

theorem change_integrand {N : ℕ} (P : Finset (Fin N) → Prop) [DecidablePred P]
    (x : Fin N → Bool) (i : Fin N) :
    |(if P (asSet N (Function.update x i true)) then (1:ℝ) else 0) -
      (if P (asSet N (Function.update x i false)) then (1:ℝ) else 0)| =
    (if ¬(P (asSet N x) ↔ P (toggle i (asSet N x))) then 1 else 0) := by
  classical
  simp only [set_bit,Bool.false_eq_true,if_false,if_true]
  by_cases h : i ∈ asSet N x
  · simp only [toggle,if_pos h,insert_eq_of_mem h]
    by_cases h1 : P (asSet N x) <;> by_cases h2 : P ((asSet N x).erase i) <;> simp [h1,h2]
  · simp only [toggle,if_neg h,erase_eq_of_notMem h]
    by_cases h1 : P (asSet N x) <;> by_cases h2 : P (insert i (asSet N x)) <;> simp [h1,h2]

/-- Change from the logarithm of the reciprocal of maximal influence to the dimension. -/
theorem dimension_bound {N V d : ℝ} (hN : 1 ≤ N) (hV : 0 ≤ V) (hV' : V ≤ 1/4)
    (hpos : 0 ≤ d) (hp : V ≤ N*d) (hlog : 2*V*Real.log (1/d) ≤ N*d) :
    V * Real.log N / N ≤ d := by
  have hn : 0 < N := by linarith
  apply (div_le_iff₀ hn).mpr
  by_cases hd : d = 0
  · subst d
    have hz : V = 0 := le_antisymm (by simpa using hp) hV
    simp [hz]
  have hdpos : 0 < d := lt_of_le_of_ne hpos (Ne.symm hd)
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hn
  have hs2 := Real.sq_sqrt hn.le
  have hl := Real.log_sqrt hn.le
  by_cases h : 1/d ≤ Real.sqrt N
  · have hprod := (div_le_iff₀ hdpos).mp h
    have hb : Real.sqrt N ≤ N * d := by
      calc Real.sqrt N = Real.sqrt N * 1 := by ring
           _ ≤ Real.sqrt N * (Real.sqrt N * d) := mul_le_mul_of_nonneg_left hprod hs.le
           _ = N * d := by nlinarith only [congrArg (fun z : ℝ => z*d) hs2]
    have he := Real.log_le_sub_one_of_pos hs
    have hl0 := Real.log_nonneg hN
    nlinarith only [hl,he,hb,hV',hl0, mul_nonneg (sub_nonneg.mpr hV') hl0,hs.le]
  · have hi : Real.log (Real.sqrt N) ≤ Real.log (1/d) := Real.log_le_log hs (le_of_not_ge h)
    rw [hl] at hi
    nlinarith only [hlog,mul_nonneg hV (sub_nonneg.mpr hi)]

end OMA.CubeTransfer

end

section

namespace OMA.CubeTransfer
open Finset OMA.S_mo_350802 StatMech StatMech.OSSS StatMech.Probability

/-- The uniform coordinate flip form of Kahn–Kalai–Linial. -/
theorem cube_flip_KKL : ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, 0 < N →
    ∀ B : Set (Finset (Fin N)), ∃ i : Fin N,
      let μ := fraction univ (· ∈ B)
      K * (μ*(1-μ)) * Real.log N/N ≤ fraction univ (fun S => ¬(S ∈ B ↔ toggle i S ∈ B)) := by
  classical
  refine ⟨1,by norm_num,1,?_⟩
  intro N _ hN B
  let _ : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let ν : Fin N → Bool → ℝ := bernoulliWeight (1/2)
  let φ : ConfigSpace (Fin N) → Bool := fun x => decide (asSet N x ∈ B)
  let f : ConfigSpace (Fin N) → ℝ := fun x => if φ x then 1 else 0
  let μ : ℝ := fraction univ (· ∈ B)
  have he : OSSS.expect ν f = μ := by
    change OSSS.expect (bernoulliWeight (1 / 2)) _ = _
    rw [khc_expect_half]
    simpa [bnt_uexp,f,φ,μ] using (expect_fraction (fun S => S ∈ B))
  have hv : var ν f = μ*(1-μ) := (kkl_var_indicator_eq ν φ).trans (by rw [show (fun x => if φ x then (1:ℝ) else 0) = f by rfl,he])
  have hν : IsProbWeight ν := bernoulliWeight_isProbWeight (by norm_num) (by norm_num)
  let d := maxInfl ν f
  obtain ⟨i,hi⟩ := kkl_exists_maxInfl ν f
  have hw : infl ν f i = fraction univ (fun S => ¬(S ∈ B ↔ toggle i S ∈ B)) := by
    unfold infl
    change OSSS.expect (bernoulliWeight (1/2)) _ = _
    rw [khc_expect_half]
    unfold bnt_uexp
    simp only [Fintype.card_fin]
    refine Eq.trans ?_ (expect_fraction (fun S => ¬(S ∈ B ↔ toggle i S ∈ B)))
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    simpa [f,φ,setOpen,setClosed] using change_integrand (fun S => S ∈ B) x i
  have hlog : 2*var ν f*Real.log (1/d) ≤ N*d := by
    simpa only [Fintype.card_fin] using kkl_inequality_max (bph_KKL cro2_rhoOptimise) φ
  have hp : var ν f ≤ N*d := by
    apply (OSSS.Poincare.poincare hν φ).trans
    simpa [d,totalInfl,f] using kkl_maxInfl_ge_avg ν f
  refine ⟨i,?_⟩
  change 1 * (μ*(1-μ)) * Real.log N/N ≤ _
  rw [← hw,hi,one_mul,← hv]
  exact dimension_bound (by exact_mod_cast hN) (kkl_var_nonneg hν f)
    (kkl_var_le_quarter ν φ) (kkl_maxInfl_nonneg hν f) hp hlog

end OMA.CubeTransfer


end

theorem OMA.solution : OMA.R_mo_350802_R1.H1 := by
  exact OMA.CubeTransfer.cube_flip_KKL
