import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Real.Sqrt

namespace OMA.S_mo_86444

/-!
# Isogenies between supersingular elliptic curves (MO 86444)

Let $p$ be a prime and $\ell \ne p$ a prime. The supersingular $\ell$-isogeny graph over
$\overline{\mathbb{F}}_p$ has finitely many vertices $E_1, \dots, E_h$ with positive Eichler
automorphism weights $w_i = |\mathrm{Aut}(E_i)| / 2$ and $(\ell + 1)$-regular Brandt adjacency
matrix $A$ satisfying Eichler detailed balance $w_i^{-1} A_{ij} = w_j^{-1} A_{ji}$ and the
Deligne–Pizer Ramanujan spectral bound $|\lambda| \le 2\sqrt{\ell}$ on the orthogonal complement
of the Eisenstein stationary vector.

The matrix `cyclicIsogenyMat l A k` counts cyclic $\ell^k$-isogenies $E_i \to E_j$ via the
non-backtracking Hecke recurrence. We formalize that for every $k \ge 1$ the total number of
cyclic $\ell^k$-isogenies out of each curve is $\ell^{k-1}(\ell + 1)$, the codomain distribution
equidistributes exponentially fast to the Eichler stationary distribution
$\pi_j = w_j^{-1} / \sum_m w_m^{-1}$ (answering both self-isogeny counts and uniformity), and
for all sufficiently large $k$ there exists a cyclic $\ell^k$-isogeny between every pair of
supersingular elliptic curves $E_i, E_j$.
-/

/-- The Eichler mass $\sum_{m} w_m^{-1}$ associated with the automorphism weights $w_m > 0$. -/
noncomputable def eichlerMass {h : ℕ} (w : Fin h → ℝ) : ℝ :=
  ∑ m : Fin h, (w m)⁻¹

/-- The Eichler stationary probability $\pi_j = w_j^{-1} / \sum_m w_m^{-1}$ of a vertex $j$. -/
noncomputable def eichlerStationary {h : ℕ} (w : Fin h → ℝ) (j : Fin h) : ℝ :=
  (w j)⁻¹ / eichlerMass w

/-- The symmetrically conjugated Brandt matrix $S_{ij} = w_i^{-1/2} A_{ij} w_j^{1/2}$. -/
noncomputable def symmBrandt {h : ℕ} (w : Fin h → ℝ) (A : Matrix (Fin h) (Fin h) ℝ) :
    Matrix (Fin h) (Fin h) ℝ :=
  Matrix.of fun i j => (Real.sqrt (w i))⁻¹ * A i j * Real.sqrt (w j)

/-- The non-backtracking Hecke matrix counting cyclic $\ell^k$-isogenies between vertices:
$N_0 = I$, $N_1 = A$, $N_2 = A^2 - (\ell + 1) I$, and
$N_{k+1} = A N_k - \ell N_{k-1}$ for $k \ge 2$. -/
noncomputable def cyclicIsogenyMat {h : ℕ} (l : ℕ) (A : Matrix (Fin h) (Fin h) ℝ) :
    ℕ → Matrix (Fin h) (Fin h) ℝ
  | 0 => 1
  | 1 => A
  | 2 => A * A - ((l : ℝ) + 1) • 1
  | k + 3 => A * cyclicIsogenyMat l A (k + 2) - (l : ℝ) • cyclicIsogenyMat l A (k + 1)

theorem main :
    ∀ (h l : ℕ), 2 ≤ l →
    ∀ (w : Fin h → ℝ), (∀ i : Fin h, 0 < w i) →
    ∀ (A : Matrix (Fin h) (Fin h) ℝ),
      (∀ i : Fin h, ∑ j : Fin h, A i j = (l : ℝ) + 1) →
      (∀ i j : Fin h, (w i)⁻¹ * A i j = (w j)⁻¹ * A j i) →
      (∀ v : Fin h → ℝ, (∑ i : Fin h, (Real.sqrt (w i))⁻¹ * v i = 0) →
        |∑ i : Fin h, ∑ j : Fin h, v i * symmBrandt w A i j * v j| ≤
          2 * Real.sqrt (l : ℝ) * ∑ i : Fin h, (v i) ^ 2) →
      (∀ k : ℕ, 1 ≤ k → ∀ i : Fin h,
        ∑ j : Fin h, cyclicIsogenyMat l A k i j = (l : ℝ) ^ (k - 1) * ((l : ℝ) + 1)) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ i j : Fin h,
        |cyclicIsogenyMat l A k i j / ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1)) -
            eichlerStationary w j| ≤
          Real.sqrt (w i / w j) *
            (2 * (k : ℝ) * (Real.sqrt (l : ℝ)) ^ k / ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1)))) ∧
      (∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ i j : Fin h, 0 < cyclicIsogenyMat l A k i j) := by
  sorry

end OMA.S_mo_86444
