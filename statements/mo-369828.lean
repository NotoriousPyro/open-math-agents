import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Topology.Homotopy.Equiv

/-!
# Recognizing Vector Bundles (MathOverflow 369828)

Given a topological space `E`, under which conditions can `E` be realized as the
total space of a real vector bundle over a subspace `B`, and in particular when is
a connected surface the total space of a real line bundle over a 1-dimensional base?

This formalization establishes four core topological characterizations and
obstructions using Mathlib's native `VectorBundle`, `Bundle.TotalSpace`,
`ContinuousMap.HomotopyEquiv`, `CompactSpace`, `ConnectedSpace`, and `Homeomorph`:

1. **Homotopy equivalence and Grabowski-Rotkiewicz monoid action (necessity)**:
   For any real vector bundle `VectorBundle ℝ F E` over any topological space `B`,
   the total space `Bundle.TotalSpace F E` strong-deformation-retracts onto the
   zero section (yielding a homotopy equivalence with `B` and
   `ConnectedSpace (Bundle.TotalSpace F E) ↔ ConnectedSpace B`), and fiberwise
   scalar multiplication defines a continuous multiplicative `(ℝ, *)`-action whose
   zero-slice is a continuous idempotent projecting onto the zero section.
2. **Non-compactness obstruction**:
   For any positive-rank real vector bundle (`Nontrivial F`) over a nonempty
   `T1Space` base `B`, the total space is never compact.
3. **Grabowski-Rotkiewicz idempotent splitting (converse recognition)**:
   Conversely, for any topological space `X` carrying a continuous multiplicative
   `(ℝ, *)`-action `μ`, the zero-slice `p x = μ (0, x)` is a continuous idempotent
   whose range `Set.range p` is a strong deformation retract of `X`, giving a
   homotopy equivalence `X ≃ₕ Set.range p` and `ConnectedSpace X ↔ ConnectedSpace (Set.range p)`.
4. **Dim 2 / rank 1 line bundles over `S¹` (cylinder vs. Mobius strip)**:
   Realizing `S¹` as `ℝ / ℤ`, both the trivial line bundle `CircleBase × ℝ` and
   the twisted Mobius line bundle `MobiusTotal` are connected spaces carrying
   continuous Grabowski-Rotkiewicz `(ℝ, *)`-actions retracting onto `S¹`, yet
   the cylinder admits a nowhere-vanishing continuous section while every
   continuous section of the Mobius bundle must vanish at some point.
-/

namespace OMA.S_mo_369828

/-- Equivalence relation on `ℝ` identifying `t` with `t + k` for `k : ℤ`,
modeling the circle `S¹ = ℝ / ℤ`. -/
def circleSetoid : Setoid ℝ where
  r t₁ t₂ := ∃ k : ℤ, t₂ = t₁ + (k : ℝ)
  iseqv :=
    ⟨fun t => ⟨0, by simp⟩,
     fun ⟨k, hk⟩ => ⟨-k, by rw [hk]; push_cast; ring⟩,
     fun ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ => ⟨k₁ + k₂, by rw [h₂, h₁]; push_cast; ring⟩⟩

/-- The circle base `S¹ = ℝ / ℤ` equipped with the quotient topology. -/
abbrev CircleBase : Type := Quotient circleSetoid

/-- Equivalence relation on `ℝ × ℝ` identifying `(t, v)` with
`(t + k, (-1)^k * v)` for `k : ℤ`, modeling the open Mobius line bundle over `S¹`. -/
def mobiusSetoid : Setoid (ℝ × ℝ) where
  r p₁ p₂ := ∃ k : ℤ, p₂.1 = p₁.1 + (k : ℝ) ∧ p₂.2 = (-1 : ℝ) ^ k * p₁.2
  iseqv :=
    ⟨fun p => ⟨0, by simp⟩,
     fun ⟨k, h1, h2⟩ =>
      ⟨-k, by rw [h1]; push_cast; ring, by
        rw [h2, ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
        simp⟩,
     fun ⟨k₁, h1, h2⟩ ⟨k₂, h3, h4⟩ =>
      ⟨k₁ + k₂, by rw [h3, h1]; push_cast; ring, by
        rw [h4, h2, ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), add_comm]⟩⟩

/-- Total space of the nontrivial real line bundle (open Mobius strip) over `S¹`. -/
abbrev MobiusTotal : Type := Quotient mobiusSetoid

/-- Bundle projection `MobiusTotal → CircleBase` sending `⟦(t, v)⟧` to `⟦t⟧`. -/
def mobiusProj : MobiusTotal → CircleBase :=
  Quotient.lift (fun p : ℝ × ℝ => Quotient.mk circleSetoid p.1) (by
    intro p₁ p₂ ⟨k, h1, _⟩
    exact Quotient.sound ⟨k, h1⟩)

/-- Zero section `CircleBase → MobiusTotal` sending `⟦t⟧` to `⟦(t, 0)⟧`. -/
def mobiusZero : CircleBase → MobiusTotal :=
  Quotient.lift (fun t : ℝ => Quotient.mk mobiusSetoid (t, 0)) (by
    intro t₁ t₂ ⟨k, hk⟩
    exact Quotient.sound ⟨k, hk, by simp⟩)

/-- Fiberwise scalar multiplication `ℝ × MobiusTotal → MobiusTotal` giving the
Grabowski-Rotkiewicz multiplicative `(ℝ, *)`-action on the Mobius line bundle. -/
def mobiusScale : ℝ × MobiusTotal → MobiusTotal :=
  fun q =>
    Quotient.liftOn q.2 (fun p : ℝ × ℝ => Quotient.mk mobiusSetoid (p.1, q.1 * p.2)) (by
      intro p₁ p₂ ⟨k, h1, h2⟩
      exact Quotient.sound ⟨k, h1, by rw [h2]; ring⟩)

/-- Main theorem for MathOverflow 369828: topological recognition of vector bundles
via homotopy equivalence, Grabowski-Rotkiewicz multiplicative monoid actions and
idempotent splitting, non-compactness obstruction for positive-rank bundles, and
the cylinder vs. Mobius strip line bundle dichotomy over `S¹`. -/
theorem main :
    (∀ {B : Type} {F : Type} {E : B → Type}
        [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
        [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
        [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
        [FiberBundle F E] [VectorBundle ℝ F E],
      Continuous (Bundle.zeroSection F E) ∧
      Nonempty (ContinuousMap.HomotopyEquiv (Bundle.TotalSpace F E) B) ∧
      (ConnectedSpace (Bundle.TotalSpace F E) ↔ ConnectedSpace B) ∧
      (let μ : ℝ × Bundle.TotalSpace F E → Bundle.TotalSpace F E :=
        fun q => Bundle.TotalSpace.mk q.2.proj (q.1 • q.2.snd)
       Continuous μ ∧
       (∀ x, μ (1, x) = x) ∧
       (∀ s t x, μ (s, μ (t, x)) = μ (s * t, x)) ∧
       Set.range (fun x => μ (0, x)) = Set.range (Bundle.zeroSection F E))) ∧
    (∀ {B : Type} {F : Type} {E : B → Type}
        [TopologicalSpace B] [T1Space B] [Nonempty B]
        [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F]
        [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
        [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
        [FiberBundle F E] [VectorBundle ℝ F E],
      ¬ CompactSpace (Bundle.TotalSpace F E)) ∧
    (∀ {X : Type} [TopologicalSpace X] (μ : ℝ × X → X),
      Continuous μ →
      (∀ x, μ (1, x) = x) →
      (∀ s t x, μ (s, μ (t, x)) = μ (s * t, x)) →
      let p : X → X := fun x => μ (0, x)
      Continuous p ∧
      (∀ x, p (p x) = p x) ∧
      Nonempty (ContinuousMap.HomotopyEquiv X (Set.range p)) ∧
      (ConnectedSpace X ↔ ConnectedSpace (Set.range p))) ∧
    (ConnectedSpace (CircleBase × ℝ) ∧
     ConnectedSpace MobiusTotal ∧
     Continuous mobiusProj ∧
     Continuous mobiusZero ∧
     (∀ b, mobiusProj (mobiusZero b) = b) ∧
     Continuous mobiusScale ∧
     (∀ x, mobiusScale (1, x) = x) ∧
     (∀ s t x, mobiusScale (s, mobiusScale (t, x)) = mobiusScale (s * t, x)) ∧
     Nonempty (Set.range (fun x => mobiusScale (0, x)) ≃ₜ CircleBase) ∧
     (∃ σ : CircleBase → CircleBase × ℝ,
       Continuous σ ∧ (∀ b, (σ b).1 = b) ∧ (∀ b, (σ b).2 ≠ 0)) ∧
     (∀ σ : CircleBase → MobiusTotal,
       Continuous σ → (∀ b, mobiusProj (σ b) = b) → ∃ b, σ b = mobiusZero b)) := by
  sorry

end OMA.S_mo_369828
