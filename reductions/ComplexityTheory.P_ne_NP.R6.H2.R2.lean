import OMAReductions.R_ComplexityTheory_P_ne_NP_R6
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R6.H2.R2 of step ComplexityTheory.P_ne_NP.R6.H2
-- Credit: @NotoriousPyro

/-!
# MCSP circuit-hardness reduction

Split the merged R6 circuit-hardness step into membership of the exact R5 MCSP
predicate in NP and super-polynomial gate-list circuit complexity for that
predicate. The implication is proved here; the two hypotheses remain separate
proof obligations.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R6_H2_R2

open ComplexityTheory

/-- A Boolean representation of the exact R5 MCSP predicate belongs to NP. -/
def H1 : Prop :=
  let isMCSP : List Bool → Prop := fun tt =>
    ∃ n : ℕ, tt.length = 2 ^ n ∧ ∃ (g : List (ℕ × ℕ)) (o : ℕ),
      g.length ≤ 2 ^ Nat.sqrt n ∧ ∀ j < 2 ^ n,
        tt.getD j false = (g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)])
          (false :: true :: List.ofFn fun k : Fin n => Nat.testBit j k.val)).getD o false
  ∃ L : DecisionProblem, L ∈ NP ∧ ∀ tt, L tt = true ↔ isMCSP tt

/-- Every Boolean representation of the exact R5 MCSP predicate has
super-polynomial gate-list circuit complexity. -/
def H2 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n + i ∧ g.2.2 < n + i
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  let isMCSP : List Bool → Prop := fun tt =>
    ∃ n : ℕ, tt.length = 2 ^ n ∧ ∃ (g : List (ℕ × ℕ)) (o : ℕ),
      g.length ≤ 2 ^ Nat.sqrt n ∧ ∀ j < 2 ^ n,
        tt.getD j false = (g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)])
          (false :: true :: List.ofFn fun k : Fin n => Nat.testBit j k.val)).getD o false
  ∀ L : DecisionProblem, (∀ tt, L tt = true ↔ isMCSP tt) →
    ∀ A d : ℕ, ∃ n : ℕ, 0 < n ∧ ∀ c : Circuit,
      valid n c → c.1.length ≤ A * (n + 1) ^ d →
        ∃ x : List Bool, x.length = n ∧ run c x ≠ L x

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R6.H2 := by
  rintro ⟨L, hL, hLeq⟩ hhard
  exact ⟨L, hL, hhard L hLeq⟩

end OMA.R_ComplexityTheory_P_ne_NP_R6_H2_R2
