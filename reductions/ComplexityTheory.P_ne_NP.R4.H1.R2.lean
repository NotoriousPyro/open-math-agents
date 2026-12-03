import OMAReductions.R_ComplexityTheory_P_ne_NP_R4
import Mathlib

-- Credit: @NotoriousPyro

/-!
The first hypothesis asks for inverse-polynomial failure against every uniform
probabilistic inverter. The second is the weak-to-strong amplification theorem
with the same machine input and the same any-preimage success test.
-/
namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2

open ComplexityTheory Turing

def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∃ (f : List Bool → List Bool) (c : ℕ),
    Nonempty (TM2ComputableInPolyTime id id f) ∧
    ∀ (invert : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime enc id invert) →
      ∃ N : ℕ, ∀ n ≥ N,
        1 / (n : ℚ)^c ≤
          ((Finset.univ.filter fun z : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
            let y := f (List.ofFn z.1)
            f (invert (n,y,List.ofFn z.2)) ≠ y).card : ℚ) / (2 : ℚ)^(n + coins.eval n)

def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (f : List Bool → List Bool) (c : ℕ),
    Nonempty (TM2ComputableInPolyTime id id f) →
    (∀ (invert : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime enc id invert) →
      ∃ N : ℕ, ∀ n ≥ N,
        1 / (n : ℚ)^c ≤
          ((Finset.univ.filter fun z : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
            let y := f (List.ofFn z.1)
            f (invert (n,y,List.ofFn z.2)) ≠ y).card : ℚ) / (2 : ℚ)^(n + coins.eval n)) →
    ∃ g : List Bool → List Bool,
      Nonempty (TM2ComputableInPolyTime id id g) ∧
      ∀ (invert : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
        Nonempty (TM2ComputableInPolyTime enc id invert) →
        ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
          ((Finset.univ.filter fun z : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
            let y := g (List.ofFn z.1)
            g (invert (n,y,List.ofFn z.2)) = y).card : ℚ) / (2 : ℚ)^(n + coins.eval n) < 1 / (n : ℚ)^k

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4.H1 := by
  rintro ⟨f,c,timed,weak⟩ amplify
  exact amplify f c timed weak

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2
