import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Statement of `mo-438200`: Explicit Constructions of Ramanujan Graphs

Reference: https://mathoverflow.net/questions/438200

A `k`-regular finite simple graph `G` is called a Ramanujan graph if every non-trivial
real eigenvalue `μ` of its adjacency matrix `A(G)` (i.e. `μ ≠ k` and `μ ≠ -k`) satisfies
`|μ| ≤ 2 * √(k - 1)`.

Our main theorem formalizes the spectral theory, optimality, lifting mechanism, and
classical explicit infinite families of Ramanujan graphs:
1. Spectral fundamentals of `k`-regular graphs (`k` is an eigenvalue, `|μ| ≤ k`, and
   `tr(A(G)^2) = n * k`).
2. Alon–Boppana spectral optimality (Nilli's quantitative lower bound): any `k`-regular
   graph (`k ≥ 2`) with two edges at distance at least `2r + 2` has an eigenvector
   orthogonal to the all-ones vector with eigenvalue at least
   `2√(k - 1) - (2√(k - 1) - 1) / (r + 1)`.
3. Explicit elementary infinite families: complete graphs `K_n` (`n ≥ 2`), complete
   bipartite graphs `K_{k,k}` (`k ≥ 1`), and constant-degree cycles `C_n` (`n ≥ 3`).
4. Explicit infinite family of Paley graphs `P_p` for primes `p ≡ 1 (mod 4)` (together
   with infinitude of such primes).
5. Explicit infinite family of bipartite incidence (Levi) graphs of Desarguesian projective
   planes `PG(2, p)` of degree `p + 1` and order `2(p^2 + p + 1)` for all primes `p`.
6. Bilu–Linial 2-lift spectral decomposition and Ramanujan lifting criterion.
7. The 3-regular non-bipartite Petersen graph on 10 vertices and the exact hypercube
   Ramanujan dichotomy: `Q_d` (`d ≥ 1`) is Ramanujan if and only if `d ≤ 6`.
-/

namespace OMA.S_mo_438200

/-- `IsKRegular G k` states that `G` is a `k`-regular simple graph on `Fin n`. -/
noncomputable def IsKRegular {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  letI := Classical.decRel G.Adj
  G.IsRegularOfDegree k

/-- `IsAdjEigenvalue G μ` states that `μ : ℝ` is a real eigenvalue of the adjacency
matrix of `G`. -/
noncomputable def IsAdjEigenvalue {n : ℕ} (G : SimpleGraph (Fin n)) (μ : ℝ) : Prop :=
  letI := Classical.decRel G.Adj
  ∃ v : Fin n → ℝ, v ≠ 0 ∧ (G.adjMatrix ℝ).mulVec v = μ • v

/-- `IsRamanujan k G` states that `G` is `k`-regular and every non-trivial eigenvalue
`μ ≠ ±k` of its adjacency matrix satisfies `|μ| ≤ 2 * √(k - 1)`. -/
noncomputable def IsRamanujan (k : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  IsKRegular G k ∧
    ∀ μ : ℝ, IsAdjEigenvalue G μ → μ ≠ (k : ℝ) → μ ≠ -(k : ℝ) →
      |μ| ≤ 2 * Real.sqrt ((k : ℝ) - 1)

/-- The signed adjacency matrix of `G` with respect to an edge signing `s`. -/
noncomputable def signedAdjMatrix {n : ℕ} (G : SimpleGraph (Fin n))
    (s : Fin n → Fin n → ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  letI := Classical.decRel G.Adj
  Matrix.of fun i j => if G.Adj i j then (s i j : ℝ) else 0

/-- The Bilu–Linial 2-lift of `G` associated with a symmetric `±1` edge signing `s`,
realized on `Fin (2 * n)` via quotient-remainder coordinates `(x / n, x % n)`. -/
def twoLift {n : ℕ} (G : SimpleGraph (Fin n)) (s : Fin n → Fin n → ℤ)
    (hsym : ∀ u v, s u v = s v u) : SimpleGraph (Fin (2 * n)) where
  Adj x y :=
    let u : Fin n := ⟨x.val % n, Nat.mod_lt x.val (by have := x.isLt; omega)⟩
    let v : Fin n := ⟨y.val % n, Nat.mod_lt y.val (by have := y.isLt; omega)⟩
    G.Adj u v ∧
      ((x.val / n = y.val / n ∧ s u v = 1) ∨ (x.val / n ≠ y.val / n ∧ s u v = -1))
  symm := ⟨fun x y h => by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨heq, hs⟩ | ⟨hne, hs⟩
    · exact Or.inl ⟨heq.symm, by rw [hsym]; exact hs⟩
    · exact Or.inr ⟨hne.symm, by rw [hsym]; exact hs⟩⟩
  loopless := ⟨fun x h =>
    G.loopless.irrefl ⟨x.val % n, Nat.mod_lt x.val (by have := x.isLt; omega)⟩ h.1⟩

/-- The `d`-dimensional hypercube graph `Q_d` on `Fin (2 ^ d)`, where two vertices are
adjacent if and only if their binary representations differ in a single bit. -/
def hypercubeGraph (d : ℕ) : SimpleGraph (Fin (2 ^ d)) where
  Adj x y := ∃ i : Fin d, x.val = y.val ^^^ (1 <<< i.val)
  symm := ⟨fun x y h => by
    rcases h with ⟨i, h⟩
    refine ⟨i, ?_⟩
    rw [h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨i, h⟩
    have hne : (1 <<< i.val) ≠ 0 := by
      rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.ne_of_gt (Nat.two_pow_pos i.val)
    have h0 : x.val ^^^ x.val = (x.val ^^^ (1 <<< i.val)) ^^^ x.val :=
      congrArg (· ^^^ x.val) h
    rw [Nat.xor_self, Nat.xor_comm (x.val ^^^ (1 <<< i.val)), ← Nat.xor_assoc,
        Nat.xor_self, Nat.zero_xor] at h0
    exact hne h0.symm⟩

theorem main :
    (∀ (n k : ℕ) (G : SimpleGraph (Fin n)), IsKRegular G k →
      (1 ≤ n → IsAdjEigenvalue G (k : ℝ)) ∧
      (∀ μ : ℝ, IsAdjEigenvalue G μ → |μ| ≤ (k : ℝ)) ∧
      (letI := Classical.decRel G.Adj;
        Matrix.trace (G.adjMatrix ℝ * G.adjMatrix ℝ) = (n : ℝ) * (k : ℝ))) ∧
    (∀ (n k r : ℕ) (G : SimpleGraph (Fin n)),
      IsKRegular G k → 2 ≤ k → 1 ≤ r →
      (∃ u₀ u₁ v₀ v₁ : Fin n, G.Adj u₀ u₁ ∧ G.Adj v₀ v₁ ∧
        (2 * r + 2 : ℕ∞) ≤ G.edist u₀ v₀ ∧ (2 * r + 2 : ℕ∞) ≤ G.edist u₀ v₁ ∧
        (2 * r + 2 : ℕ∞) ≤ G.edist u₁ v₀ ∧ (2 * r + 2 : ℕ∞) ≤ G.edist u₁ v₁) →
      ∃ (μ : ℝ) (v : Fin n → ℝ),
        v ≠ 0 ∧ (∑ i : Fin n, v i = 0) ∧
        (letI := Classical.decRel G.Adj; (G.adjMatrix ℝ).mulVec v = μ • v) ∧
        2 * Real.sqrt ((k : ℝ) - 1) - (2 * Real.sqrt ((k : ℝ) - 1) - 1) / ((r : ℝ) + 1) ≤ μ) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ G : SimpleGraph (Fin n), IsRamanujan (n - 1) G) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ G : SimpleGraph (Fin (2 * k)),
      IsRamanujan k G ∧ IsAdjEigenvalue G (-(k : ℝ))) ∧
    (∀ n : ℕ, 3 ≤ n → ∃ G : SimpleGraph (Fin n), IsRamanujan 2 G) ∧
    ((∀ p : ℕ, Nat.Prime p → p % 4 = 1 →
      ∃ G : SimpleGraph (Fin p), IsRamanujan ((p - 1) / 2) G) ∧
     (∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧ p % 4 = 1)) ∧
    (∀ p : ℕ, Nat.Prime p →
      ∃ G : SimpleGraph (Fin (2 * (p ^ 2 + p + 1))),
        IsRamanujan (p + 1) G ∧ IsAdjEigenvalue G (-((p + 1 : ℕ) : ℝ))) ∧
    (∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (s : Fin n → Fin n → ℤ)
      (hsym : ∀ u v, s u v = s v u),
      (∀ u v, s u v = 1 ∨ s u v = -1) →
      IsRamanujan k G →
      (∀ (μ : ℝ) (v : Fin n → ℝ), v ≠ 0 →
        (signedAdjMatrix G s).mulVec v = μ • v →
        μ ≠ (k : ℝ) → μ ≠ -(k : ℝ) → |μ| ≤ 2 * Real.sqrt ((k : ℝ) - 1)) →
      IsRamanujan k (twoLift G s hsym)) ∧
    ((∃ G : SimpleGraph (Fin 10), IsRamanujan 3 G ∧ ¬ IsAdjEigenvalue G (-3 : ℝ)) ∧
     (∀ d : ℕ, 1 ≤ d → (IsRamanujan d (hypercubeGraph d) ↔ d ≤ 6))) := by
  sorry

end OMA.S_mo_438200
