import OMAStatements.S_mo_255318

/-!
Credit: @bigdegenenergy.

For two strands there is a single generator of order `2 * r`. A finite-state
scan computes its exponent residue. The residue decides the word problem and
specifies a canonical positive word. For at least three strands, it suffices
to supply a polynomial-time word tester and the general TM2 shortlex-search
construction; there is no separate group-theoretic normal-form assumption.
-/

namespace OMA.R_mo_255318_R1

open Computability
open OMA.S_mo_255318 (Word relations wordValue)

private theorem wordValue_cons {n : ℕ} (r : ℕ) (a : Fin (n - 1) × Bool) (w : Word n) :
    wordValue r (a :: w) =
      (if a.2 then PresentedGroup.of a.1 else (PresentedGroup.of a.1)⁻¹) * wordValue r w := rfl

/-- The two-strand presentation is cyclic; the isomorphism reads signed exponents. -/
def H1 : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    ∃ e : PresentedGroup (relations 2 r) ≃* Multiplicative (ZMod (2 * r)),
      ∀ w : Word 2, (e (wordValue r w)).toAdd =
        w.foldl (fun a x => a + if x.2 then 1 else -1) (0 : ZMod (2 * r))

/-- A finite-state scan followed by a fixed output lookup can be implemented in TM2. -/
def H2 : Prop :=
  ∀ (A S B Γ : Type) [Fintype A] [Fintype S] [Fintype Γ]
    (step : S → A → S) (initial : S) (output : S → B) (enc : B → List Γ),
    Nonempty (Turing.TM2ComputableInPolyTime id enc
      (fun w : List A => output (w.foldl step initial)))

/-- Only the polynomial-time identity test is required from the larger presentations. -/
def H3 : Prop :=
  ∀ n r : ℕ, 3 ≤ n → 2 ≤ r →
    ∃ test : Word n → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id encodeBool test) ∧
      ∀ w, test w = true ↔ wordValue r w = 1

/-- The TM2 shortlex-search obligation: test `u v⁻¹` to compare a candidate `u`
with the input `v`. The search terminates no later than the candidate `v` itself. -/
def H4 : Prop :=
  ∀ (A G : Type) [Fintype A] [Group G]
    (letter : A → G) (flip : A → A),
    (∀ a, letter (flip a) = (letter a)⁻¹) →
    ∀ test : List A → Bool,
      Nonempty (Turing.TM2Computable id encodeBool test) →
      (∀ w, test w = true ↔ (w.map letter).prod = 1) →
      ∃ normalize : List A → List A,
        Nonempty (Turing.TM2Computable id id normalize) ∧
        (∀ w, ((normalize w).map letter).prod = (w.map letter).prod) ∧
        ∀ u v, normalize u = normalize v ↔ (u.map letter).prod = (v.map letter).prod

/-- The only nonempty family of defining relations on one generator is the power relation. -/
theorem twoStrandCyclic : H1 := by
  intro r _
  let g := PresentedGroup.of (rels := relations 2 r) (0 : Fin 1)
  let f : Fin 1 → Multiplicative (ZMod (2 * r)) := fun _ => Multiplicative.ofAdd 1
  have hf : ∀ x ∈ relations 2 r, FreeGroup.lift f x = 1 := by
    intro x hx
    simp only [relations, Set.mem_union, Set.mem_ofPred_eq, Set.mem_range] at hx
    rcases hx with (⟨i, j, hij, _⟩ | ⟨i, j, hij, _⟩) | ⟨i, rfl⟩
    · omega
    · omega
    · rw [map_pow, FreeGroup.lift_apply_of]
      change Multiplicative.ofAdd ((2 * r) • (1 : ZMod (2 * r))) = Multiplicative.ofAdd 0
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_self]
  have hpower : g ^ (2 * r) = 1 := by
    have h := PresentedGroup.one_of_mem (rels := relations 2 r)
      (x := FreeGroup.of (0 : Fin 1) ^ (2 * r)) (Or.inr ⟨0, rfl⟩)
    simpa only [map_pow, g, PresentedGroup.of] using h
  have horder : orderOf g = 2 * r := by
    have hm := orderOf_map_dvd (PresentedGroup.toGroup hf) g
    have hg : PresentedGroup.toGroup hf g = Multiplicative.ofAdd (1 : ZMod (2 * r)) :=
      PresentedGroup.toGroup.of hf
    rw [hg, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] at hm
    exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hpower) hm
  have hgen (x : PresentedGroup (relations 2 r)) : x ∈ Subgroup.zpowers g := by
    apply PresentedGroup.generated_by
    intro i
    change Fin 1 at i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    rw [hi]
    exact Subgroup.mem_zpowers g
  have hcard : Nat.card (PresentedGroup (relations 2 r)) = 2 * r := by
    have htop : Subgroup.zpowers g = ⊤ := top_unique (fun x _ => hgen x)
    exact (orderOf_eq_card_of_zpowers_eq_top htop).symm.trans horder
  let e := (zmodMulEquivOfGenerator hgen hcard).symm
  have he (i : Fin 1) : e (PresentedGroup.of i) = Multiplicative.ofAdd 1 := by
    rw [show i = 0 from Subsingleton.elim _ _]
    exact zmodMulEquivOfGenerator_symm_apply_generator hgen hcard
  refine ⟨e, ?_⟩
  have hscan (w : Word 2) (s : ZMod (2 * r)) :
      w.foldl (fun a x => a + if x.2 then 1 else -1) s =
        s + (e (wordValue r w)).toAdd := by
    induction w generalizing s with
    | nil => simp [wordValue]
    | cons a w ih =>
      obtain ⟨i, b⟩ := a
      rw [wordValue_cons (n := 2)]
      cases b <;> simp [List.foldl_cons, ih, he i, add_assoc]
  intro w
  simpa using (hscan w 0).symm

private theorem positiveScan (m k : ℕ) (s : ZMod m) :
    (List.replicate k ((0 : Fin 1), true)).foldl
      (fun a x => a + if x.2 then 1 else -1) s = s + (k : ZMod m) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, Nat.cast_succ, add_left_comm, add_comm]

private theorem emptyAlphabet {n : ℕ} (hn : n < 2) (w : Word n) : w = [] := by
  cases w with
  | nil => rfl
  | cons a w => have := a.1.isLt; omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_255318.main := by
  intro h1 h2 h3 h4 n r hr
  by_cases hlarge : 3 ≤ n
  · obtain ⟨test, ht, htest⟩ := h3 n r hlarge hr
    refine ⟨⟨test, ht, htest⟩, ?_⟩
    let letter (a : Fin (n - 1) × Bool) : PresentedGroup (relations n r) :=
      if a.2 then PresentedGroup.of a.1 else (PresentedGroup.of a.1)⁻¹
    let flip (a : Fin (n - 1) × Bool) := (a.1, !a.2)
    have hflip (a : Fin (n - 1) × Bool) : letter (flip a) = (letter a)⁻¹ := by
      obtain ⟨i, b⟩ := a
      cases b <;> simp [letter, flip]
    exact h4 _ _ letter flip hflip test
      (ht.map fun machine => machine.toTM2ComputableInTime.toTM2Computable) htest
  by_cases hn : n = 2
  · subst n
    obtain ⟨e, he⟩ := h1 r hr
    let : NeZero (2 * r) := ⟨by omega⟩
    let step (s : ZMod (2 * r)) (a : Fin 1 × Bool) := s + if a.2 then 1 else -1
    let rep (s : ZMod (2 * r)) : Word 2 := List.replicate s.val (0, true)
    let residue (w : Word 2) := w.foldl step 0
    have hread (w : Word 2) : residue w = (e (wordValue r w)).toAdd := (he w).symm
    have hinj (u v : Word 2) : residue u = residue v ↔ wordValue r u = wordValue r v := by
      rw [hread, hread]
      exact Multiplicative.toAdd.injective.eq_iff.trans e.injective.eq_iff
    have hrep (s : ZMod (2 * r)) : residue (rep s) = s := by
      simpa [residue, rep, step, ZMod.natCast_zmod_val] using positiveScan (2 * r) s.val 0
    let accept (s : ZMod (2 * r)) := decide (s = 0)
    refine ⟨⟨fun w => accept (residue w), h2 _ _ _ _ step 0 accept encodeBool, ?_⟩,
      ⟨fun w => rep (residue w), (h2 _ _ _ _ step 0 rep id).map
        (fun machine => machine.toTM2ComputableInTime.toTM2Computable), ?_, ?_⟩⟩
    · intro w
      have hzero : residue [] = 0 := rfl
      rw [show accept (residue w) = true ↔ residue w = 0 from Bool.decide_iff _,
        ← hzero, hinj]
      rfl
    · intro w
      exact (hinj _ _).mp (hrep _)
    · intro u v
      constructor
      · intro h
        exact (hinj _ _).mp (by simpa only [hrep] using congrArg residue h)
      · intro h
        exact congrArg rep ((hinj _ _).mpr h)
  · have hsmall : n < 2 := by omega
    let step (_ : Unit) (_ : Fin (n - 1) × Bool) : Unit := ()
    refine ⟨⟨fun _ => true, h2 _ _ _ _ step () (fun _ => true) encodeBool, ?_⟩,
      ⟨fun _ => [], (h2 _ _ _ _ step () (fun _ => ([] : Word n)) id).map
        (fun machine => machine.toTM2ComputableInTime.toTM2Computable), ?_, ?_⟩⟩
    · intro w
      rw [emptyAlphabet hsmall w]
      exact iff_of_true rfl rfl
    · intro w
      rw [emptyAlphabet hsmall w]
    · intro u v
      rw [emptyAlphabet hsmall u, emptyAlphabet hsmall v]
      exact iff_of_true rfl rfl

end OMA.R_mo_255318_R1
