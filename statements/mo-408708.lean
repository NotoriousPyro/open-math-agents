import Mathlib.Combinatorics.Configuration
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic

namespace OMA.S_mo_408708

/-- The collection of projective lines in `ℙ K (Fin 3 → K)`, each given as the zero locus
of a nonzero linear functional on `K^3`. -/
def projLines (K : Type*) [Field K] : Set (Set (Projectivization K (Fin 3 → K))) :=
  { s | ∃ v : Fin 3 → K, v ≠ 0 ∧ s = { p | ∑ i : Fin 3, v i * p.rep i = 0 } }

/-- Which synthetic projective planes can be given a connected smooth manifold structure
whose lines are smooth submanifolds:

1. **Obstruction for discrete, finite, and positive-dimensional topologies**:
   No synthetic projective plane (`Configuration.ProjectivePlane`) admits a connected discrete
   topology, no finite projective plane admits a connected `T1` topology, and any projective
   plane carrying a positive-dimensional real manifold structure (`ChartedSpace (Fin (d+1) → ℝ)`)
   must be infinite.
2. **Smooth connected manifold projective planes `ℙ K (Fin 3 → K)`**:
   For every connected nontrivially normed field `K` (in particular `K = ℝ` and `K = ℂ`),
   `P = Projectivization K (Fin 3 → K)` with the collection `projLines K` of projective lines
   forms a synthetic projective plane (`Configuration.ProjectivePlane`) in which every line is
   infinite, and `P` admits a Hausdorff (`T2Space`), connected (`ConnectedSpace`), smooth
   (`IsManifold (modelWithCornersSelf K (Fin 2 → K)) ⊤`) 2-manifold structure over `K` in which
   every projective line is a closed, connected smooth 1-manifold over `K`. -/
theorem main :
    (∀ (P L : Type*) [Membership P L] [Configuration.ProjectivePlane P L]
        [TopologicalSpace P] [DiscreteTopology P], ¬ ConnectedSpace P) ∧
    (∀ (P L : Type*) [Membership P L] [Configuration.ProjectivePlane P L]
        [TopologicalSpace P] [Finite P] [T1Space P], ¬ ConnectedSpace P) ∧
    (∀ (P L : Type*) [Membership P L] [Configuration.ProjectivePlane P L]
        [TopologicalSpace P] (d : ℕ) [ChartedSpace (Fin (d + 1) → ℝ) P], Infinite P) ∧
    (∀ (K : Type*) [NontriviallyNormedField K] [ConnectedSpace K],
      letI : Membership (Projectivization K (Fin 3 → K)) (projLines K) := ⟨fun l p => p ∈ l.1⟩
      Nonempty (Configuration.ProjectivePlane (Projectivization K (Fin 3 → K)) (projLines K)) ∧
      (∀ l : projLines K, Infinite { p : Projectivization K (Fin 3 → K) // p ∈ l.1 }) ∧
      ∃ (_t : TopologicalSpace (Projectivization K (Fin 3 → K)))
        (_c : ChartedSpace (Fin 2 → K) (Projectivization K (Fin 3 → K))),
        T2Space (Projectivization K (Fin 3 → K)) ∧
        ConnectedSpace (Projectivization K (Fin 3 → K)) ∧
        IsManifold (modelWithCornersSelf K (Fin 2 → K)) ⊤ (Projectivization K (Fin 3 → K)) ∧
        ∀ l : projLines K,
          IsClosed l.1 ∧ IsConnected l.1 ∧
          ∃ (_cl : ChartedSpace K { p : Projectivization K (Fin 3 → K) // p ∈ l.1 }),
            IsManifold (modelWithCornersSelf K K) ⊤
              { p : Projectivization K (Fin 3 → K) // p ∈ l.1 }) := by
  sorry

end OMA.S_mo_408708
