import OMAReductions.R_ComplexityTheory_P_ne_NP_R1

-- Credit: @NotoriousPyro

/-! Fixed-length verification and deterministic hardness for explicit 3-SAT.
The input consists of clauses of exactly three signed literals.
A literal is its polarity followed by its unary variable index and a terminator.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2

open ComplexityTheory

def H1 : Prop :=
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b rest more =>
      bif b then more.map (fun p => (p.1+1,p.2)) else some (0,rest))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: rest => (unary rest).map (fun a => ((p,a.1),a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun bits => do
    let (a,rest) ← lit bits
    let (b,rest) ← lit rest
    let (c,rest) ← lit rest
    some ((a,b,c),rest)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun bits => if bits.isEmpty then some [] else none)
      (fun _ previous bits => if bits.isEmpty then some [] else do
        let (c,rest) ← clause bits
        let cs ← previous rest
        some (c::cs))
  let R := fun (p : List Bool × List Bool) =>
    decide (p.2.length = p.1.length+1) &&
      match formula p.1.length p.1 with
      | none => false
      | some cs =>
        let value := fun (l : Lit) => p.2[l.2]?.getD false == l.1
        cs.all (fun c => decide (c.1.2 < p.1.length+1) &&
          decide (c.2.1.2 < p.1.length+1) && decide (c.2.2.2 < p.1.length+1)) &&
          cs.all (fun c => value c.1 || value c.2.1 || value c.2.2)
  IsPolyTime R

def H2 : Prop :=
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b rest more =>
      bif b then more.map (fun p => (p.1+1,p.2)) else some (0,rest))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: rest => (unary rest).map (fun a => ((p,a.1),a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun bits => do
    let (a,rest) ← lit bits
    let (b,rest) ← lit rest
    let (c,rest) ← lit rest
    some ((a,b,c),rest)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun bits => if bits.isEmpty then some [] else none)
      (fun _ previous bits => if bits.isEmpty then some [] else do
        let (c,rest) ← clause bits
        let cs ← previous rest
        some (c::cs))
  let R := fun (p : List Bool × List Bool) =>
    decide (p.2.length = p.1.length+1) &&
      match formula p.1.length p.1 with
      | none => false
      | some cs =>
        let value := fun (l : Lit) => p.2[l.2]?.getD false == l.1
        cs.all (fun c => decide (c.1.2 < p.1.length+1) &&
          decide (c.2.1.2 < p.1.length+1) && decide (c.2.2.2 < p.1.length+1)) &&
          cs.all (fun c => value c.1 || value c.2.1 || value c.2.2)
  let L := fun (x : List Bool) =>
    @decide (∃ w : List Bool, w.length = x.length+1 ∧ R (x,w) = true) (Classical.propDecidable _)
  ¬ IsPolyTime L

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1.H2 := by
  intro hverify hhard
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b rest more =>
      bif b then more.map (fun p => (p.1+1,p.2)) else some (0,rest))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: rest => (unary rest).map (fun a => ((p,a.1),a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun bits => do
    let (a,rest) ← lit bits
    let (b,rest) ← lit rest
    let (c,rest) ← lit rest
    some ((a,b,c),rest)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun bits => if bits.isEmpty then some [] else none)
      (fun _ previous bits => if bits.isEmpty then some [] else do
        let (c,rest) ← clause bits
        let cs ← previous rest
        some (c::cs))
  let R := fun (p : List Bool × List Bool) =>
    decide (p.2.length = p.1.length+1) &&
      match formula p.1.length p.1 with
      | none => false
      | some cs =>
        let value := fun (l : Lit) => p.2[l.2]?.getD false == l.1
        cs.all (fun c => decide (c.1.2 < p.1.length+1) &&
          decide (c.2.1.2 < p.1.length+1) && decide (c.2.2.2 < p.1.length+1)) &&
          cs.all (fun c => value c.1 || value c.2.1 || value c.2.2)
  let L := fun (x : List Bool) =>
    @decide (∃ w : List Bool, w.length = x.length+1 ∧ R (x,w) = true) (Classical.propDecidable _)
  refine ⟨1, R, L, hverify, ?_, ?_, hhard⟩
  · intro x w h
    have hle : w.length = x.length+1 := by
      change (decide (w.length = x.length+1) && _) = true at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    simpa only [pow_one] using hle
  · intro x
    simp only [L, decide_eq_true_eq, pow_one]

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2

