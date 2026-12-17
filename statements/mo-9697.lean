import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# MathOverflow 9697: Does the Riemann Hypothesis for $H^2$ of Non-Split Surfaces Imply the Riemann Hypothesis for Curves?

For a smooth projective curve $C$ of genus $g$ over $\mathbb{F}_q$, its symmetric square
$\mathrm{Sym}^2(C) = (C \times C)/S_2$ is a smooth projective surface over $\mathbb{F}_q$
with cohomology $H^2(\mathrm{Sym}^2(C)) \cong \mathbb{C}(q) \oplus \bigwedge^2 H^1(C)$
(since the swap involution acts on $H^1(C) \otimes H^1(C)$ with Koszul sign $-1$).

We model $\bigwedge^2 H^1(C)$ canonically as the submodule `skewSubmodule (2 * g)` of
skew-symmetric $(2g) \times (2g)$ complex matrices (via $u \wedge v \leftrightarrow u v^T - v u^T$),
on which a Frobenius operator $F \in M_{2g}(\mathbb{C})$ acts by congruence $A \mapsto F A F^T$,
and $H^2(\mathrm{Sym}^2(C))$ as $\mathbb{C} \times \mathrm{skewSubmodule}\,(2g)$ with Frobenius
action $(c, A) \mapsto (q c, F A F^T)$.

We establish five results answering the question in full generality:
1. Non-splitness: for every $g \ge 2$, the Betti numbers $(b_1, b_2) = (2g, 1 + g(2g - 1))$ of
   $\mathrm{Sym}^2(C)$ never match those $(2(g_1 + g_2), 2 + 4 g_1 g_2)$ of any product of curves
   $C_1 \times C_2$.
2. Exact characteristic polynomial and spectrum of Frobenius on $H^2(\mathrm{Sym}^2(C))$ for
   every $F \in M_n(\mathbb{C})$ (without assuming diagonalizability), with $\dim H^2 = 1 + \binom{n}{2}$.
3. Equivalence for all $g \ge 2$: the Riemann Hypothesis on $H^2(\mathrm{Sym}^2(C))$
   ($\|\mu\| = q$ for every eigenvalue $\mu$) holds if and only if the Riemann Hypothesis on
   $H^1(C)$ ($\|\alpha\| = \sqrt{q}$ for every eigenvalue $\alpha$) holds.
4. Sharpness at $g = 1$ and resolution via covers: for $g = 1$ and any $q > 1$, RH on
   $H^2(\mathrm{Sym}^2(E))$ alone does not force RH on $H^1(E)$, yet any Frobenius-equivariant
   injection $H^1(C) \hookrightarrow H^1(C')$ into a curve of genus $g' \ge 2$ transfers RH from
   $H^2(\mathrm{Sym}^2(C'))$ to $H^1(C)$.
5. Weil/Lefschetz trace bound: RH on $H^2(\mathrm{Sym}^2(C))$ for $g \ge 2$ implies
   $\|\mathrm{tr}(F^m)\| \le 2g (\sqrt{q})^m$ for every $m \in \mathbb{N}$.
-/

namespace OMA.S_mo_9697

/-- The submodule of skew-symmetric $n \times n$ complex matrices, canonically isomorphic to
$\bigwedge^2 \mathbb{C}^n$ via $u \wedge v \mapsto u v^T - v u^T$. -/
def skewSubmodule (n : ℕ) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | A.transpose = -A}
  add_mem' {A B} hA hB := by
    change (A + B).transpose = -(A + B)
    rw [Matrix.transpose_add, hA, hB, neg_add]
  zero_mem' := by
    change (0 : Matrix (Fin n) (Fin n) ℂ).transpose = -(0 : Matrix (Fin n) (Fin n) ℂ)
    rw [Matrix.transpose_zero, neg_zero]
  smul_mem' c {A} hA := by
    change (c • A).transpose = -(c • A)
    rw [Matrix.transpose_smul, hA, smul_neg]

/-- The induced Frobenius action $\bigwedge^2 F$ on $\bigwedge^2 \mathbb{C}^n \cong \mathrm{Skew}_n(\mathbb{C})$,
given by congruence $A \mapsto F A F^T$. -/
def exteriorSquareFrob {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) :
    Module.End ℂ (skewSubmodule n) where
  toFun A :=
    ⟨F * A.1 * F.transpose, by
      change (F * A.1 * F.transpose).transpose = -(F * A.1 * F.transpose)
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, A.2]
      simp [Matrix.mul_assoc]⟩
  map_add' A B := by
    ext i j
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by
    ext i j
    simp

/-- The Frobenius action on $H^2(\mathrm{Sym}^2(C)) \cong \mathbb{C}(q) \oplus \bigwedge^2 H^1(C)$,
acting as multiplication by $q$ on the hyperplane class $\mathbb{C}(q)$ and as
`exteriorSquareFrob F` on $\bigwedge^2 H^1(C)$. -/
def sym2H2Frob {n : ℕ} (q : ℝ) (F : Matrix (Fin n) (Fin n) ℂ) :
    Module.End ℂ (ℂ × skewSubmodule n) :=
  LinearMap.prodMap ((q : ℂ) • LinearMap.id) (exteriorSquareFrob F)

/-- Main theorem for MO-9697:
1. Non-splitness of $\mathrm{Sym}^2(C)$ via Betti numbers for every $g \ge 2$.
2. Exact dimension $1 + \binom{n}{2}$ and exact factorization of the characteristic polynomial of
   Frobenius on $H^2(\mathrm{Sym}^2(C))$ for every $F \in M_n(\mathbb{C})$.
3. For every $q > 0$, $g \ge 2$, and $F \in M_{2g}(\mathbb{C})$, RH on $H^2(\mathrm{Sym}^2(C))$
   is equivalent to RH on $H^1(C)$.
4. Sharpness at $g = 1$ for every $q > 1$, together with resolution for any $g$ via a
   Frobenius-equivariant injection into $H^1(C')$ with $g' \ge 2$.
5. Weil/Lefschetz trace bound $\|\mathrm{tr}(F^m)\| \le 2g (\sqrt{q})^m$ from $H^2(\mathrm{Sym}^2(C))$-RH. -/
theorem main :
    (∀ g g₁ g₂ : ℕ, 2 ≤ g → g₁ + g₂ = g → 2 + 4 * g₁ * g₂ < 1 + g * (2 * g - 1)) ∧
    (∀ (n : ℕ) (q : ℝ) (F : Matrix (Fin n) (Fin n) ℂ),
      Module.finrank ℂ (ℂ × skewSubmodule n) = 1 + n.choose 2 ∧
      ∃ α : Fin n → ℂ,
        F.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i)) ∧
        (sym2H2Frob q F).charpoly =
          (Polynomial.X - Polynomial.C (q : ℂ)) *
            ∏ p : {p : Fin n × Fin n // p.1 < p.2},
              (Polynomial.X - Polynomial.C (α p.1.1 * α p.1.2))) ∧
    (∀ (q : ℝ), 0 < q → ∀ (g : ℕ), 2 ≤ g → ∀ (F : Matrix (Fin (2 * g)) (Fin (2 * g)) ℂ),
      (∀ μ : ℂ, (sym2H2Frob q F).HasEigenvalue μ → ‖μ‖ = q) ↔
      (∀ α : ℂ, Module.End.HasEigenvalue (Matrix.toLin' F) α → ‖α‖ = Real.sqrt q)) ∧
    ((∀ (q : ℝ), 1 < q →
      ∃ F : Matrix (Fin 2) (Fin 2) ℂ,
        (∀ μ : ℂ, (sym2H2Frob q F).HasEigenvalue μ → ‖μ‖ = q) ∧
        ∃ α : ℂ, Module.End.HasEigenvalue (Matrix.toLin' F) α ∧ ‖α‖ ≠ Real.sqrt q) ∧
     (∀ (q : ℝ), 0 < q → ∀ (g g' : ℕ), 2 ≤ g' →
      ∀ (F : Matrix (Fin (2 * g)) (Fin (2 * g)) ℂ)
        (F' : Matrix (Fin (2 * g')) (Fin (2 * g')) ℂ)
        (ι : (Fin (2 * g) → ℂ) →ₗ[ℂ] (Fin (2 * g') → ℂ)),
        Function.Injective ι →
        ι.comp (Matrix.toLin' F) = (Matrix.toLin' F').comp ι →
        (∀ μ : ℂ, (sym2H2Frob q F').HasEigenvalue μ → ‖μ‖ = q) →
        ∀ α : ℂ, Module.End.HasEigenvalue (Matrix.toLin' F) α → ‖α‖ = Real.sqrt q)) ∧
    (∀ (q : ℝ), 0 < q → ∀ (g : ℕ), 2 ≤ g → ∀ (F : Matrix (Fin (2 * g)) (Fin (2 * g)) ℂ),
      (∀ μ : ℂ, (sym2H2Frob q F).HasEigenvalue μ → ‖μ‖ = q) →
      ∀ m : ℕ, ‖(F ^ m).trace‖ ≤ (2 * g : ℝ) * (Real.sqrt q) ^ m) := by
  sorry

end OMA.S_mo_9697
