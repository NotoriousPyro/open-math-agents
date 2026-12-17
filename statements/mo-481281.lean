import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.GroupTheory.Perm.Basic

/-!
# Combinatorial rule for Schubert times Coxeter-Schubert (MO-481281)

Formalizes divided difference operators $\partial_i$ on $\mathbb{Z}[X_0, X_1, \dots]$,
the nil-Hecke relations and twisted Leibniz rule, canonical Schubert polynomials
$\mathfrak{S}_w$ via Lascoux-Schützenberger divided differences with stability under
$S_n \hookrightarrow S_{n+1}$, Coxeter elements $c = s_{i_1} \cdots s_{i_{n-1}} \in S_n$
(proving exact Coxeter length $n - 1$ for every Coxeter element and exact formulas for
the standard descending and ascending Coxeter-Schubert polynomials), full Monk's rule,
and an explicit nonnegative combinatorial rule for $\mathfrak{S}_u \cdot \mathfrak{S}_{c_-}$
in terms of saturated $0$-Monk chains.
-/

namespace OMA.S_mo_481281

/-- Adjacent transposition $s_i = (i\;\; i+1)$ in $S_\infty = \mathrm{Equiv.Perm}\;\mathbb{N}$. -/
def adjTransp (i : ℕ) : Equiv.Perm ℕ :=
  Equiv.swap i (i + 1)

/-- A permutation of $\mathbb{N}$ lies in $S_n$ if it fixes every $k \ge n$. -/
def FixesGe (n : ℕ) (w : Equiv.Perm ℕ) : Prop :=
  ∀ k, n ≤ k → w k = k

/-- Number of inversions of $w$ on $\{0, \dots, n - 1\}$. -/
def invCount (n : ℕ) (w : Equiv.Perm ℕ) : ℕ :=
  ((Finset.range n ×ˢ Finset.range n).filter
    (fun p => p.1 < p.2 ∧ w p.2 < w p.1)).card

/-- A Coxeter element of $S_n$ is a product $s_{i_1} s_{i_2} \cdots s_{i_{n-1}}$
for some permutation $(i_1, \dots, i_{n-1})$ of $\{0, \dots, n - 2\}$. -/
def IsCoxeterElement (n : ℕ) (c : Equiv.Perm ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin (n - 1)),
    c = (List.finRange (n - 1)).foldl (fun acc k => acc * adjTransp (σ k).val) 1

/-- Standard descending Coxeter element $c_- = s_{n-2} \cdots s_1 s_0 \in S_n$. -/
def stdCoxeterDesc (n : ℕ) : Equiv.Perm ℕ :=
  (List.range (n - 1)).foldr (fun k acc => acc * adjTransp k) 1

/-- Standard ascending Coxeter element $c_+ = s_0 s_1 \cdots s_{n-2} \in S_n$. -/
def stdCoxeterAsc (n : ℕ) : Equiv.Perm ℕ :=
  (List.range (n - 1)).foldl (fun acc k => acc * adjTransp k) 1

/-- Divided difference operator $\partial_i$ on a single monomial $X^m$. -/
noncomputable def divDiffMonomial (i : ℕ) (m : ℕ →₀ ℕ) : MvPolynomial ℕ ℤ :=
  let a := m i
  let b := m (i + 1)
  if b < a then
    ∑ k ∈ Finset.range (a - b),
      MvPolynomial.monomial (Finsupp.update (Finsupp.update m i (a - 1 - k)) (i + 1) (b + k)) 1
  else if a < b then
    - ∑ k ∈ Finset.range (b - a),
      MvPolynomial.monomial (Finsupp.update (Finsupp.update m i (a + k)) (i + 1) (b - 1 - k)) 1
  else
    0

/-- Divided difference operator $\partial_i : \mathbb{Z}[X_0, X_1, \dots] \to \mathbb{Z}[X_0, X_1, \dots]$. -/
noncomputable def divDiff (i : ℕ) (f : MvPolynomial ℕ ℤ) : MvPolynomial ℕ ℤ :=
  ∑ m ∈ f.support, MvPolynomial.C (f.coeff m) * divDiffMonomial i m

/-- Top staircase monomial $\mathfrak{S}_{w_0^{(n)}} = \prod_{k < n} X_k^{n - 1 - k}$. -/
noncomputable def topMonomial (n : ℕ) : MvPolynomial ℕ ℤ :=
  ∏ k ∈ Finset.range n, (MvPolynomial.X k : MvPolynomial ℕ ℤ) ^ (n - 1 - k)

/-- Fuel-bounded Lascoux-Schützenberger recursion for Schubert polynomials. -/
noncomputable def schubertPolyAux (n : ℕ) : ℕ → Equiv.Perm ℕ → MvPolynomial ℕ ℤ
  | 0, _ => topMonomial n
  | fuel + 1, w =>
    match (List.range (n - 1)).find? (fun i => decide (w i < w (i + 1))) with
    | none => topMonomial n
    | some i => divDiff i (schubertPolyAux n fuel (w * adjTransp i))

/-- Canonical Schubert polynomial $\mathfrak{S}_w \in \mathbb{Z}[X_0, X_1, \dots]$ for $w \in S_n$. -/
noncomputable def schubertPoly (n : ℕ) (w : Equiv.Perm ℕ) : MvPolynomial ℕ ℤ :=
  schubertPolyAux n (n * (n - 1) / 2 - invCount n w) w

/-- Endpoints (with multiplicity) of length-$k$ saturated $0$-Monk chains starting at $u \in S_m$. -/
def monk0Chains : ℕ → ℕ → Equiv.Perm ℕ → List (Equiv.Perm ℕ)
  | 0, _, u => [u]
  | k + 1, m, u =>
    (((List.range m).map (· + 1)).filter (fun b =>
      decide (invCount (m + 1) (u * Equiv.swap 0 b) = invCount m u + 1))).flatMap
      (fun b => monk0Chains k (m + 1) (u * Equiv.swap 0 b))

theorem main :
    -- 1. Divided difference fundamental identity, nil-Hecke relations, and twisted Leibniz rule
    (∀ (i : ℕ) (f : MvPolynomial ℕ ℤ),
      (MvPolynomial.X i - MvPolynomial.X (i + 1)) * divDiff i f =
        f - MvPolynomial.rename (adjTransp i) f) ∧
    (∀ (i : ℕ) (f : MvPolynomial ℕ ℤ), divDiff i (divDiff i f) = 0) ∧
    (∀ (i j : ℕ) (f : MvPolynomial ℕ ℤ), i + 2 ≤ j →
      divDiff i (divDiff j f) = divDiff j (divDiff i f)) ∧
    (∀ (i : ℕ) (f : MvPolynomial ℕ ℤ),
      divDiff i (divDiff (i + 1) (divDiff i f)) =
        divDiff (i + 1) (divDiff i (divDiff (i + 1) f))) ∧
    (∀ (i : ℕ) (f g : MvPolynomial ℕ ℤ),
      divDiff i (f * g) =
        divDiff i f * g + MvPolynomial.rename (adjTransp i) f * divDiff i g) ∧
    -- 2. Schubert polynomial recurrence, stability, and identity normalization
    (∀ (n : ℕ) (w : Equiv.Perm ℕ), FixesGe n w →
      schubertPoly (n + 1) w = schubertPoly n w) ∧
    (∀ (n i : ℕ) (w : Equiv.Perm ℕ), FixesGe n w → i + 1 < n →
      divDiff i (schubertPoly n w) =
        if w (i + 1) < w i then schubertPoly n (w * adjTransp i) else 0) ∧
    (∀ (n : ℕ), schubertPoly n 1 = 1) ∧
    -- 3. Every Coxeter element of S_n lies in S_n with exact Coxeter length n - 1
    (∀ (n : ℕ) (c : Equiv.Perm ℕ), 1 ≤ n → IsCoxeterElement n c →
      FixesGe n c ∧ invCount n c = n - 1) ∧
    -- 4. Exact Schubert polynomials for standard descending and ascending Coxeter elements
    (∀ (n : ℕ), 1 ≤ n →
      IsCoxeterElement n (stdCoxeterDesc n) ∧
      schubertPoly n (stdCoxeterDesc n) = (MvPolynomial.X 0 : MvPolynomial ℕ ℤ) ^ (n - 1)) ∧
    (∀ (n : ℕ), 1 ≤ n →
      IsCoxeterElement n (stdCoxeterAsc n) ∧
      schubertPoly n (stdCoxeterAsc n) =
        ∏ k ∈ Finset.range (n - 1), (MvPolynomial.X k : MvPolynomial ℕ ℤ)) ∧
    -- 5. Full Monk's rule for multiplying any Schubert polynomial by S_{s_r}
    (∀ (n r : ℕ) (u : Equiv.Perm ℕ), FixesGe n u → r < n →
      schubertPoly n u * (∑ a ∈ Finset.range (r + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) =
        ∑ b ∈ Finset.Ico (r + 1) (n + 1), ∑ a ∈ Finset.range (r + 1),
          if invCount (n + 1) (u * Equiv.swap a b) = invCount n u + 1 then
            schubertPoly (n + 1) (u * Equiv.swap a b)
          else 0) ∧
    -- 6. Explicit nonnegative combinatorial rule for S_u * S_{c_-} via saturated 0-Monk chains
    (∀ (m n : ℕ) (u : Equiv.Perm ℕ), 1 ≤ m → 1 ≤ n → FixesGe m u →
      schubertPoly m u * schubertPoly n (stdCoxeterDesc n) =
        ((monk0Chains (n - 1) m u).map (fun w => schubertPoly (m + (n - 1)) w)).sum) := by
  sorry

end OMA.S_mo_481281
