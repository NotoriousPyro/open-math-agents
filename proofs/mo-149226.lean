import OMAStatements.S_mo_149226
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_149226
open FirstOrder FirstOrder.Language
open private disjExtEquiv prodExtEquiv mem_disjUnion_iff_box mem_prodSet_iff_box realize_eqVars_box
  tagZero_ne_tagOne_box mkDisj disjLeft disjRight mkDisj_zero_box disjLeft_mkDisj_box
  disjRight_mkDisj_box mkDisj_eta_box k0RingSetoid sum_elim_left_comp_box from OMAStatements.S_mo_149226

section
variable {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]

noncomputable def mkM (A : DefSet L M) : K0Monoid L M := Quotient.mk (K0Setoid L M) A

theorem mkM_add (A B : DefSet L M) : mkM A + mkM B = mkM (disjUnion A B) := rfl
theorem mkM_mul (A B : DefSet L M) : mkM A * mkM B = mkM (prodSet A B) := rfl
theorem mkM_zero : (0 : K0Monoid L M) = mkM (emptySet L M) := rfl
theorem mkM_one : (1 : K0Monoid L M) = mkM (unitSet L M) := rfl
theorem mkM_eq {A B : DefSet L M} : mkM A = mkM B ↔ Nonempty (DefBijection A B) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
theorem mkM_surj (x : K0Monoid L M) : ∃ A, mkM A = x := Quotient.exists_rep x

noncomputable def mkK (x : K0Monoid L M × K0Monoid L M) : K₀ L M :=
  Quotient.mk (k0RingSetoid (L := L) (M := M)) x

theorem mkK_eq {x y : K0Monoid L M × K0Monoid L M} :
    mkK x = mkK y ↔ ∃ e, x.1 + y.2 + e = y.1 + x.2 + e :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
theorem mkK_add (x y : K0Monoid L M × K0Monoid L M) :
    mkK x + mkK y = mkK (x.1 + y.1, x.2 + y.2) := rfl
theorem mkK_mul (x y : K0Monoid L M × K0Monoid L M) :
    mkK x * mkK y = mkK (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1) := rfl
theorem mkK_neg (x : K0Monoid L M × K0Monoid L M) : -mkK x = mkK (x.2, x.1) := rfl
theorem mkK_zero : (0 : K₀ L M) = mkK (0, 0) := rfl
theorem mkK_one : (1 : K₀ L M) = mkK (1, 0) := rfl
theorem mkK_surj (x : K₀ L M) : ∃ y, mkK y = x := Quotient.exists_rep x
theorem classOf_def (A : DefSet L M) : classOf A = mkK (mkM A, 0) := rfl

theorem mkK_split (a b : K0Monoid L M) : mkK (a, b) = mkK (a, 0) - mkK (b, 0) := by
  rw [sub_eq_add_neg, mkK_neg, mkK_add]
  exact mkK_eq.2 ⟨0, by simp only [add_zero, zero_add]⟩

theorem classOf_exists (x : K₀ L M) : ∃ A B : DefSet L M, x = classOf A - classOf B := by
  obtain ⟨⟨a, b⟩, rfl⟩ := mkK_surj x
  obtain ⟨A, rfl⟩ := mkM_surj a
  obtain ⟨B, rfl⟩ := mkM_surj b
  exact ⟨A, B, mkK_split _ _⟩

theorem classOf_disjUnion (A B : DefSet L M) :
    classOf (disjUnion A B) = classOf A + classOf B := by
  rw [classOf_def, classOf_def, classOf_def, mkK_add, mkM_add, add_zero]

theorem classOf_prodSet (A B : DefSet L M) :
    classOf (prodSet A B) = classOf A * classOf B := by
  rw [classOf_def, classOf_def, classOf_def, mkK_mul, mkM_mul]
  simp only [mul_zero, zero_mul, add_zero]

theorem classOf_eq_of_bij {A B : DefSet L M} (h : Nonempty (DefBijection A B)) :
    classOf A = classOf B := by
  rw [classOf_def, classOf_def, mkM_eq.2 h]

theorem classOf_unit : classOf (unitSet L M) = 1 := rfl
theorem classOf_empty : classOf (emptySet L M) = 0 := rfl

/-! Part 1 -/

noncomputable def chiM {R : Type} [CommRing R] (χ : WeakEulerChar L M R) : K0Monoid L M → R :=
  Quotient.lift χ.toFun (fun _ _ h => χ.map_bijection h)

theorem chiM_mk {R : Type} [CommRing R] (χ : WeakEulerChar L M R) (A : DefSet L M) :
    chiM χ (mkM A) = χ.toFun A := rfl

theorem chiM_add {R : Type} [CommRing R] (χ : WeakEulerChar L M R) (a b : K0Monoid L M) :
    chiM χ (a + b) = chiM χ a + chiM χ b := by
  obtain ⟨A, rfl⟩ := mkM_surj a
  obtain ⟨B, rfl⟩ := mkM_surj b
  rw [mkM_add, chiM_mk, chiM_mk, chiM_mk, χ.map_disjUnion]

theorem chiM_mul {R : Type} [CommRing R] (χ : WeakEulerChar L M R) (a b : K0Monoid L M) :
    chiM χ (a * b) = chiM χ a * chiM χ b := by
  obtain ⟨A, rfl⟩ := mkM_surj a
  obtain ⟨B, rfl⟩ := mkM_surj b
  rw [mkM_mul, chiM_mk, chiM_mk, chiM_mk, χ.map_prodSet]

theorem chiM_zero {R : Type} [CommRing R] (χ : WeakEulerChar L M R) :
    chiM χ 0 = 0 := χ.map_empty

theorem chiM_one {R : Type} [CommRing R] (χ : WeakEulerChar L M R) :
    chiM χ 1 = 1 := χ.map_unit

noncomputable def chiK {R : Type} [CommRing R] (χ : WeakEulerChar L M R) : K₀ L M → R :=
  Quotient.lift (fun x : K0Monoid L M × K0Monoid L M => chiM χ x.1 - chiM χ x.2)
    (fun x y h => by
      obtain ⟨e, he⟩ := h
      have := congrArg (chiM χ) he
      simp only [chiM_add] at this
      linear_combination this)

theorem chiK_mk {R : Type} [CommRing R] (χ : WeakEulerChar L M R) (x : K0Monoid L M × K0Monoid L M) :
    chiK χ (mkK x) = chiM χ x.1 - chiM χ x.2 := rfl

noncomputable def chiHom {R : Type} [CommRing R] (χ : WeakEulerChar L M R) : K₀ L M →+* R where
  toFun := chiK χ
  map_one' := by rw [mkK_one, chiK_mk, chiM_one, chiM_zero, sub_zero]
  map_zero' := by rw [mkK_zero, chiK_mk, chiM_zero, sub_zero]
  map_add' x y := by
    obtain ⟨x, rfl⟩ := mkK_surj x
    obtain ⟨y, rfl⟩ := mkK_surj y
    rw [mkK_add, chiK_mk, chiK_mk, chiK_mk, chiM_add, chiM_add]; ring
  map_mul' x y := by
    obtain ⟨x, rfl⟩ := mkK_surj x
    obtain ⟨y, rfl⟩ := mkK_surj y
    rw [mkK_mul, chiK_mk, chiK_mk, chiK_mk]
    simp only [chiM_add, chiM_mul]; ring

theorem part1 (R : Type) [CommRing R] (χ : WeakEulerChar L M R) :
    ∃! f : K₀ L M →+* R, ∀ A : DefSet L M, f (classOf A) = χ.toFun A := by
  refine ⟨chiHom χ, fun A => ?_, fun g hg => ?_⟩
  · change chiK χ (mkK (mkM A, 0)) = _
    rw [chiK_mk, chiM_zero, sub_zero]; rfl
  · ext x
    obtain ⟨A, B, rfl⟩ := classOf_exists x
    rw [map_sub, map_sub, hg, hg]
    change _ = chiK χ (mkK (mkM A, 0)) - chiK χ (mkK (mkM B, 0))
    rw [chiK_mk, chiK_mk, chiM_zero, sub_zero, sub_zero]; rfl

end
section
variable {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M]

theorem bij_of_fun {A B : DefSet L M} (φ : L.Formula (M ⊕ (Fin A.arity ⊕ Fin B.arity)))
    (F : (Fin A.arity → M) → (Fin B.arity → M))
    (hφ : ∀ x y, φ.Realize (Sum.elim id (Sum.elim x y)) ↔ x ∈ A.ext ∧ y = F x)
    (hmaps : ∀ x ∈ A.ext, F x ∈ B.ext)
    (hinj : ∀ x ∈ A.ext, ∀ x' ∈ A.ext, F x = F x' → x = x')
    (hsurj : ∀ y ∈ B.ext, ∃ x ∈ A.ext, F x = y) : Nonempty (DefBijection A B) :=
  ⟨{ graph := φ
     graph_mem_left := fun x y h => ((hφ x y).1 h).1
     graph_mem_right := fun x y h => by
       obtain ⟨hx, rfl⟩ := (hφ x y).1 h
       exact hmaps x hx
     left_unique := fun x hx => ⟨F x, (hφ x _).2 ⟨hx, rfl⟩, fun y hy => ((hφ x y).1 hy).2⟩
     right_unique := fun y hy => by
       obtain ⟨x, hx, rfl⟩ := hsurj y hy
       refine ⟨x, (hφ _ _).2 ⟨hx, rfl⟩, fun x' hx' => ?_⟩
       obtain ⟨h1, h2⟩ := (hφ _ _).1 hx'
       exact hinj x' h1 x hx h2.symm }⟩

theorem realize_eqVars' {α : Type} {n : ℕ} (f g : Fin n → α) (v : α → M) :
    (eqVars (L := L) f g).Realize v ↔ ∀ i : Fin n, v (f i) = v (g i) :=
  (realize_eqVars_box f g v).down

theorem left_comp' {m n : ℕ} (x : Fin m → M) (y : Fin n → M) :
    Sum.elim id (Sum.elim x y) ∘ Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i)) =
      Sum.elim id x := (sum_elim_left_comp_box x y).down

theorem mem_erasePoint {A : DefSet L M} (a y : Fin A.arity → M) :
    y ∈ (erasePoint A a).ext ↔ y ∈ A.ext ∧ y ≠ a := by
  change (A.formula ⊓ (eqTuple a).not).Realize (Sum.elim id y) ↔ _
  rw [Formula.realize_inf, Formula.realize_not, eqTuple, realize_eqVars', Ne, funext_iff]
  rfl

theorem tag_ne [Nontrivial M] : (tagZero : M) ≠ tagOne := tagZero_ne_tagOne_box.down

theorem mem_disjUnion' [Nontrivial M] (A B : DefSet L M) (x : Fin (1 + (A.arity + B.arity)) → M) :
    x ∈ (disjUnion A B).ext ↔
      (x 0 = tagZero ∧ disjLeft x ∈ A.ext ∧ ∀ j, disjRight x j = tagZero) ∨
      (x 0 = tagOne ∧ (∀ i, disjLeft x i = tagZero) ∧ disjRight x ∈ B.ext) :=
  (mem_disjUnion_iff_box A B x).down

theorem mkDisj_iff {m n : ℕ} (y : Fin (1 + (m + n)) → M) (t : M) (l : Fin m → M) (r : Fin n → M) :
    y = mkDisj t l r ↔ y 0 = t ∧ disjLeft y = l ∧ disjRight y = r := by
  constructor
  · rintro rfl
    exact ⟨(mkDisj_zero_box t l r).down, (disjLeft_mkDisj_box t l r).down,
      (disjRight_mkDisj_box t l r).down⟩
  · rintro ⟨h0, hl, hr⟩
    rw [← (mkDisj_eta_box y).down, h0, hl, hr]

theorem disjLeft_def {m n : ℕ} (y : Fin (1 + (m + n)) → M) (i : Fin m) :
    disjLeft y i = y (Fin.natAdd 1 (Fin.castAdd n i)) := rfl
theorem disjRight_def {m n : ℕ} (y : Fin (1 + (m + n)) → M) (j : Fin n) :
    disjRight y j = y (Fin.natAdd 1 (Fin.natAdd m j)) := rfl

theorem mem_unitSet (x : Fin 0 → M) : x ∈ (unitSet L M).ext := Formula.realize_top.2 trivial

theorem mkDisj_inj {m n : ℕ} {t t' : M} {l l' : Fin m → M} {r r' : Fin n → M}
    (h : mkDisj t l r = mkDisj t' l' r') : t = t' ∧ l = l' ∧ r = r' := by
  have := (mkDisj_iff _ t' l' r').1 h
  rw [(mkDisj_zero_box t l r).down, (disjLeft_mkDisj_box t l r).down,
    (disjRight_mkDisj_box t l r).down] at this
  exact this

end
section
variable {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]

theorem bij_erase (A : DefSet L M) (a : Fin A.arity → M) (ha : a ∈ A.ext) :
    Nonempty (DefBijection A (disjUnion (erasePoint A a) (unitSet L M))) := by
  classical
  let φ : L.Formula (M ⊕ (Fin A.arity ⊕ Fin (disjUnion (erasePoint A a) (unitSet L M)).arity)) :=
    A.formula.relabel (Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i))) ⊓
    ((eqVars (fun i => Sum.inr (Sum.inl i)) (fun i => Sum.inl (a i)) ⊓
        (Term.var (Sum.inr (Sum.inr 0))).equal (Term.var (Sum.inl tagOne)) ⊓
        eqVars (fun i => Sum.inr (Sum.inr (Fin.natAdd 1 (Fin.castAdd 0 i))))
          (fun _ => Sum.inl tagZero)) ⊔
      ((eqVars (fun i => Sum.inr (Sum.inl i)) (fun i => Sum.inl (a i))).not ⊓
        (Term.var (Sum.inr (Sum.inr 0))).equal (Term.var (Sum.inl tagZero)) ⊓
        eqVars (fun i => Sum.inr (Sum.inr (Fin.natAdd 1 (Fin.castAdd 0 i))))
          (fun i => Sum.inr (Sum.inl i))))
  let F : (Fin A.arity → M) → (Fin (disjUnion (erasePoint A a) (unitSet L M)).arity → M) := fun x =>
    if x = a then mkDisj tagOne (fun _ => tagZero) (fun _ => tagZero)
    else mkDisj tagZero x (fun _ => tagZero)
  have hr : ∀ (y : Fin (1 + (A.arity + 0)) → M), disjRight y = fun _ => tagZero :=
    fun y => Subsingleton.elim _ _
  refine bij_of_fun (A := A) (B := disjUnion (erasePoint A a) (unitSet L M)) φ F ?_ ?_ ?_ ?_
  · intro x y
    have hry : disjRight y = fun _ => tagZero := Subsingleton.elim (α := Fin 0 → M) _ _
    simp only [φ, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
      Formula.realize_relabel, left_comp', realize_eqVars', Formula.realize_equal,
      Term.realize_var, Sum.elim_inl, Sum.elim_inr, id_eq, and_assoc]
    change x ∈ A.ext ∧ _ ↔ _
    by_cases hxa : x = a
    · rw [show F x = _ from if_pos hxa]
      have hxa' : ∀ i, x i = a i := fun i => by rw [hxa]
      constructor
      · rintro ⟨h1, ⟨-, h3, h4⟩ | ⟨h2, -, -⟩⟩
        · exact ⟨h1, (mkDisj_iff y _ _ _).2 ⟨h3, funext h4, hry⟩⟩
        · exact absurd hxa' h2
      · rintro ⟨h1, h⟩
        obtain ⟨h3, h4, -⟩ := (mkDisj_iff y _ _ _).1 h
        exact ⟨h1, Or.inl ⟨hxa', h3, fun i => congrFun h4 i⟩⟩
    · rw [show F x = _ from if_neg hxa]
      have hxa' : ¬ ∀ i, x i = a i := fun h => hxa (funext h)
      constructor
      · rintro ⟨h1, ⟨h2, -, -⟩ | ⟨-, h3, h4⟩⟩
        · exact absurd h2 hxa'
        · exact ⟨h1, (mkDisj_iff y _ _ _).2 ⟨h3, funext h4, hry⟩⟩
      · rintro ⟨h1, h⟩
        obtain ⟨h3, h4, -⟩ := (mkDisj_iff y _ _ _).1 h
        exact ⟨h1, Or.inr ⟨hxa', h3, fun i => congrFun h4 i⟩⟩
  · intro x hx
    rw [mem_disjUnion']
    by_cases hxa : x = a
    · have := (mkDisj_iff (F x) tagOne (fun _ => tagZero) (fun _ => tagZero)).1
        (by simp only [F, hxa, if_true])
      right
      exact ⟨this.1, fun i => congrFun this.2.1 i, mem_unitSet _⟩
    · have := (mkDisj_iff (F x) tagZero x (fun _ => tagZero)).1
        (by simp only [F, hxa, if_false])
      left
      refine ⟨this.1, ?_, fun j => congrFun this.2.2 j⟩
      rw [this.2.1]
      exact (mem_erasePoint (A := A) a x).2 ⟨hx, hxa⟩
  · intro x hx x' hx' h
    by_cases hxa : x = a <;> by_cases hxa' : x' = a
    · rw [hxa, hxa']
    · simp only [F, hxa, hxa', if_true, if_false] at h
      exact absurd (mkDisj_inj h).1.symm tag_ne
    · simp only [F, hxa, hxa', if_true, if_false] at h
      exact absurd (mkDisj_inj h).1 tag_ne
    · simp only [F, hxa, hxa', if_false] at h
      exact (mkDisj_inj h).2.1
  · intro y hy
    rw [mem_disjUnion'] at hy
    rcases hy with ⟨h0, hl, _⟩ | ⟨h0, hl, _⟩
    · have hl := (mem_erasePoint (A := A) a _).1 hl
      refine ⟨disjLeft y, hl.1, ?_⟩
      rw [show F (disjLeft y) = _ from if_neg hl.2]
      exact ((mkDisj_iff y _ _ _).2 ⟨h0, rfl, hr y⟩).symm
    · refine ⟨a, ha, ?_⟩
      rw [show F a = _ from if_pos rfl]
      exact ((mkDisj_iff y _ _ _).2 ⟨h0, funext hl, hr y⟩).symm

theorem classOf_erase (A : DefSet L M) (a : Fin A.arity → M) (ha : a ∈ A.ext) :
    classOf A = classOf (erasePoint A a) + 1 := by
  rw [classOf_eq_of_bij (bij_erase A a ha), classOf_disjUnion, classOf_unit]

end
section
variable {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]

noncomputable def ptU (E : DefSet L M) : Fin (disjUnion (unitSet L M) E).arity → M :=
  mkDisj tagZero (fun _ => tagZero) (fun _ => tagZero)

theorem ptU_mem (E : DefSet L M) : ptU E ∈ (disjUnion (unitSet L M) E).ext := by
  rw [mem_disjUnion']
  have := (mkDisj_iff (ptU E) tagZero (fun _ => tagZero) (fun _ => tagZero)).1 rfl
  exact Or.inl ⟨this.1, mem_unitSet _, fun j => congrFun this.2.2 j⟩

theorem bij_unit_erase (E : DefSet L M) :
    Nonempty (DefBijection E (erasePoint (disjUnion (unitSet L M) E) (ptU E))) := by
  let φ : L.Formula (M ⊕ (Fin E.arity ⊕
      Fin (erasePoint (disjUnion (unitSet L M) E) (ptU E)).arity)) :=
    E.formula.relabel (Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i))) ⊓
    (Term.var (Sum.inr (Sum.inr
      (⟨0, by show 0 < 1 + (0 + E.arity); omega⟩ :
        Fin (erasePoint (disjUnion (unitSet L M) E) (ptU E)).arity)))).equal
      (Term.var (Sum.inl tagOne)) ⊓
    eqVars (fun j => Sum.inr (Sum.inr (Fin.natAdd 1 (Fin.natAdd 0 j))))
      (fun j => Sum.inr (Sum.inl j))
  let F : (Fin E.arity → M) →
      (Fin (erasePoint (disjUnion (unitSet L M) E) (ptU E)).arity → M) := fun x =>
    mkDisj tagOne (fun _ => tagZero) x
  have hl0 : ∀ y : Fin (disjUnion (unitSet L M) E).arity → M,
      disjLeft y = fun _ => tagZero := fun y => Subsingleton.elim (α := Fin 0 → M) _ _
  refine bij_of_fun (A := E) (B := erasePoint (disjUnion (unitSet L M) E) (ptU E)) φ F ?_ ?_ ?_ ?_
  · intro x y
    simp only [φ, Formula.realize_inf, Formula.realize_relabel, left_comp', realize_eqVars',
      Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr, id_eq, and_assoc]
    change x ∈ E.ext ∧ _ ↔ _
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, (mkDisj_iff y _ _ _).2 ⟨h2, hl0 y, funext h3⟩⟩
    · rintro ⟨h1, h⟩
      obtain ⟨h2, -, h3⟩ := (mkDisj_iff y _ _ _).1 h
      exact ⟨h1, h2, fun j => congrFun h3 j⟩
  · intro x hx
    refine (mem_erasePoint (A := disjUnion (unitSet L M) E) (ptU E) (F x)).2 ⟨?_, ?_⟩
    · rw [mem_disjUnion']
      have := (mkDisj_iff (F x) tagOne (fun _ => tagZero) x).1 rfl
      refine Or.inr ⟨this.1, fun i => congrFun this.2.1 i, ?_⟩
      rw [this.2.2]; exact hx
    · intro h
      exact tag_ne (mkDisj_inj h).1.symm
  · intro x _ x' _ h
    exact (mkDisj_inj h).2.2
  · intro y hy
    obtain ⟨hy, hne⟩ := (mem_erasePoint (A := disjUnion (unitSet L M) E) (ptU E) y).1 hy
    have hy := (mem_disjUnion' (unitSet L M) E y).1 hy
    rcases hy with ⟨h0, _, hr⟩ | ⟨h0, _, hr⟩
    · exact absurd ((mkDisj_iff y _ _ _).2 ⟨h0, hl0 y, funext hr⟩) hne
    · exact ⟨disjRight y, hr, ((mkDisj_iff y _ _ _).2 ⟨h0, hl0 y, rfl⟩).symm⟩

theorem part2' :
    Subsingleton (K₀ L M) ↔
      ∃ (A : DefSet L M) (a : Fin A.arity → M),
        a ∈ A.ext ∧ Nonempty (DefBijection A (erasePoint A a)) := by
  constructor
  · intro hs
    have h10 : (1 : K₀ L M) = 0 := Subsingleton.elim _ _
    rw [mkK_one, mkK_zero, mkK_eq] at h10
    obtain ⟨e, he⟩ := h10
    obtain ⟨E, rfl⟩ := mkM_surj e
    simp only [add_zero, zero_add] at he
    rw [mkM_one, mkM_add, mkM_eq] at he
    obtain ⟨f⟩ := he
    obtain ⟨g⟩ := bij_unit_erase E
    exact ⟨disjUnion (unitSet L M) E, ptU E, ptU_mem E, ⟨f.trans g⟩⟩
  · rintro ⟨A, a, ha, hb⟩
    have h1 := classOf_erase A a ha
    rw [classOf_eq_of_bij hb] at h1
    apply subsingleton_of_zero_eq_one
    linear_combination h1

theorem two_cases (h2 : (2 : K₀ L M) = 0) (n : ℤ) : (n : K₀ L M) = 0 ∨ (n : K₀ L M) = 1 := by
  have hn := Int.emod_add_ediv_mul n 2
  rcases Int.emod_two_eq_zero_or_one n with h | h
  · left
    rw [← hn, h]; push_cast; rw [h2]; ring
  · right
    rw [← hn, h]; push_cast; rw [h2]; ring

theorem part5' :
    Nonempty (K₀ L M ≃+* ZMod 2) ↔
      (¬ ∃ (A : DefSet L M) (a : Fin A.arity → M),
        a ∈ A.ext ∧ Nonempty (DefBijection A (erasePoint A a))) ∧
      ((2 : K₀ L M) = 0) ∧
      (∀ A : DefSet L M, classOf A = 0 ∨ classOf A = 1) := by
  constructor
  · rintro ⟨e⟩
    refine ⟨fun h => ?_, ?_, fun A => ?_⟩
    · have hs := part2'.2 h
      have : (0 : ZMod 2) = 1 := e.symm.injective (Subsingleton.elim _ _)
      exact absurd this (by decide)
    · apply e.injective
      rw [map_ofNat, map_zero]; decide
    · have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases hz (e (classOf A)) with h | h
      · left; apply e.injective; rw [h, map_zero]
      · right; apply e.injective; rw [h, map_one]
  · rintro ⟨hne, h2, h01⟩
    have hnt : Nontrivial (K₀ L M) := by
      rw [← not_subsingleton_iff_nontrivial]
      exact fun hs => hne (part2'.1 hs)
    have hall : ∀ x : K₀ L M, x = 0 ∨ x = 1 := by
      intro x
      obtain ⟨A, B, rfl⟩ := classOf_exists x
      have hm : (-1 : K₀ L M) = 1 := by linear_combination -h2
      rcases h01 A with hA | hA <;> rcases h01 B with hB | hB <;> rw [hA, hB]
      · left; ring
      · right; rw [zero_sub, hm]
      · right; ring
      · left; ring
    have hc : CharP (K₀ L M) 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    let φ : ZMod 2 →+* K₀ L M := ZMod.castHom (dvd_refl 2) (K₀ L M)
    have hinj : Function.Injective φ := φ.injective
    have hsurj : Function.Surjective φ := by
      intro x
      rcases hall x with rfl | rfl
      · exact ⟨0, map_zero φ⟩
      · exact ⟨1, map_one φ⟩
    exact ⟨(RingEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm⟩

theorem part6' (a b : Fin 1 → M) (hab : a ≠ b)
    (hb1 : Nonempty (DefBijection (univSet L M) (eraseTwoPoints (univSet L M) a b)))
    (hb2 : Nonempty (DefBijection (univSet L M) (prodSet (univSet L M) (univSet L M)))) :
      ((2 : K₀ L M) = 0) ∧
      ((classOf (univSet L M)) ^ 2 = classOf (univSet L M)) ∧
      (((∀ A : DefSet L M, ∃ c d : ℤ, classOf A = (c : K₀ L M) + (d : K₀ L M) * classOf (univSet L M)) ∧
          (classOf (univSet L M) = 0 ∨ classOf (univSet L M) = 1)) →
        Subsingleton (K₀ L M) ∨ Nonempty (K₀ L M ≃+* ZMod 2)) := by
  have ha : a ∈ (univSet L M).ext := Formula.realize_top.2 trivial
  have hb : b ∈ (erasePoint (univSet L M) a).ext :=
    (mem_erasePoint (A := univSet L M) a b).2 ⟨Formula.realize_top.2 trivial, hab.symm⟩
  have e1 := classOf_erase (univSet L M) a ha
  have e2 := classOf_erase (erasePoint (univSet L M) a) b hb
  have e3 : classOf (univSet L M) = classOf (erasePoint (erasePoint (univSet L M) a) b) :=
    classOf_eq_of_bij hb1
  have h2 : (2 : K₀ L M) = 0 := by linear_combination e3 - e1 - e2
  refine ⟨h2, ?_, ?_⟩
  · rw [sq, ← classOf_prodSet]; exact (classOf_eq_of_bij hb2).symm
  · rintro ⟨hgen, h01⟩
    have hcls : ∀ A : DefSet L M, classOf A = 0 ∨ classOf A = 1 := by
      intro A
      obtain ⟨c, d, hA⟩ := hgen A
      rw [hA]
      rcases h01 with h | h <;> rw [h]
      · simpa using two_cases h2 c
      · have := two_cases h2 (c + d)
        push_cast at this
        simpa using this
    by_cases hs : Subsingleton (K₀ L M)
    · exact Or.inl hs
    · exact Or.inr (part5'.2 ⟨fun h => hs (part2'.2 h), h2, hcls⟩)

end
theorem part3' : Subsingleton (K₀ succLang ℕ) := by
  apply part2'.2
  refine ⟨univSet succLang ℕ, fun _ => 0, Formula.realize_top.2 trivial, ?_⟩
  let z1 : Fin (univSet succLang ℕ).arity := ⟨0, Nat.one_pos⟩
  let z2 : Fin (erasePoint (univSet succLang ℕ) (fun _ => 0)).arity := ⟨0, Nat.one_pos⟩
  let φ : succLang.Formula (ℕ ⊕ (Fin (univSet succLang ℕ).arity ⊕
      Fin (erasePoint (univSet succLang ℕ) (fun _ => 0)).arity)) :=
    (Term.var (Sum.inr (Sum.inr z2))).equal
      (Term.func (show succLang.Functions 1 by simp only [succLang]; exact ()) ![Term.var (Sum.inr (Sum.inl z1))])
  let F : (Fin (univSet succLang ℕ).arity → ℕ) →
      (Fin (erasePoint (univSet succLang ℕ) (fun _ => 0)).arity → ℕ) := fun x _ => x z1 + 1
  have hu : ∀ x : Fin (univSet succLang ℕ).arity → ℕ, x ∈ (univSet succLang ℕ).ext :=
    fun _ => Formula.realize_top.2 trivial
  have h1 : ∀ i : Fin 1, i = ⟨0, Nat.one_pos⟩ := fun i => Fin.ext (by omega)
  refine bij_of_fun φ F ?_ ?_ ?_ ?_
  · intro x y
    change y z2 = Nat.succ (x z1) ↔ _
    constructor
    · intro h
      refine ⟨hu x, funext fun i => ?_⟩
      rw [h1 i]; exact h
    · rintro ⟨-, rfl⟩
      rfl
  · intro x _
    refine (mem_erasePoint (A := univSet succLang ℕ) (fun _ => 0) (F x)).2 ⟨hu _, fun h => ?_⟩
    have := congrFun h z1
    simp [F] at this
  · intro x _ x' _ h
    have := congrFun h z1
    simp only [F, Nat.add_right_cancel_iff] at this
    funext i
    rw [h1 i]; exact this
  · intro y hy
    obtain ⟨-, hne⟩ := (mem_erasePoint (A := univSet succLang ℕ) (fun _ => 0) y).1 hy
    have hy0 : y z2 ≠ 0 := by
      intro h0
      apply hne
      funext i
      rw [h1 i]; exact h0
    refine ⟨fun _ => y z2 - 1, hu _, funext fun i => ?_⟩
    rw [h1 i]
    change y z2 - 1 + 1 = y z2
    omega

section
variable {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]

noncomputable def bijEquiv {A B : DefSet L M} (f : DefBijection A B) : A.ext ≃ B.ext where
  toFun x := ⟨(f.left_unique x.1 x.2).exists.choose,
    f.graph_mem_right _ _ (f.left_unique x.1 x.2).exists.choose_spec⟩
  invFun y := ⟨(f.right_unique y.1 y.2).exists.choose,
    f.graph_mem_left _ _ (f.right_unique y.1 y.2).exists.choose_spec⟩
  left_inv x := by
    apply Subtype.ext
    have hy := (f.left_unique x.1 x.2).exists.choose_spec
    have hyB := f.graph_mem_right _ _ hy
    exact (f.right_unique _ hyB).unique (f.right_unique _ hyB).exists.choose_spec hy
  right_inv y := by
    apply Subtype.ext
    have hx := (f.right_unique y.1 y.2).exists.choose_spec
    have hxA := f.graph_mem_left _ _ hx
    exact (f.left_unique _ hxA).unique (f.left_unique _ hxA).exists.choose_spec hx

theorem chiHom_classOf {R : Type} [CommRing R] (χ : WeakEulerChar L M R) (A : DefSet L M) :
    chiHom χ (classOf A) = χ.toFun A := by
  change chiK χ (mkK (mkM A, 0)) = _
  rw [chiK_mk, chiM_zero, sub_zero]; rfl

theorem fin_bij [Finite M] (A B : DefSet L M) (h : Nat.card A.ext = Nat.card B.ext) :
    Nonempty (DefBijection A B) := by
  obtain ⟨e⟩ : Nonempty (A.ext ≃ B.ext) := Finite.card_eq.1 h
  let φ : L.Formula (M ⊕ (Fin A.arity ⊕ Fin B.arity)) :=
    Formula.iSup (fun p : A.ext =>
      eqVars (fun i => Sum.inr (Sum.inl i)) (fun i => Sum.inl (p.1 i)) ⊓
      eqVars (fun j => Sum.inr (Sum.inr j)) (fun j => Sum.inl ((e p).1 j)))
  refine ⟨DefBijection.ofEquiv e φ (fun x y => ?_)⟩
  simp only [φ, Formula.realize_iSup, Formula.realize_inf, realize_eqVars', Sum.elim_inl,
    Sum.elim_inr, id_eq]
  constructor
  · rintro ⟨p, h1, h2⟩
    have hxp : x = p.1 := funext h1
    subst hxp
    exact ⟨p.2, funext h2⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨⟨x, hx⟩, fun i => rfl, fun j => rfl⟩

noncomputable def cardChi [Finite M] : WeakEulerChar L M ℤ where
  toFun A := (Nat.card A.ext : ℤ)
  map_empty := by
    have : IsEmpty (emptySet L M).ext := ⟨fun ⟨_, h⟩ => h⟩
    simp
  map_unit := by
    have : Subsingleton (unitSet L M).ext :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim (α := Fin 0 → M) _ _)⟩
    have : Nonempty (unitSet L M).ext := ⟨⟨Fin.elim0, mem_unitSet _⟩⟩
    have : Nat.card (unitSet L M).ext = 1 := Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩
    rw [this]; rfl
  map_bijection := by
    rintro A B ⟨f⟩
    rw [Nat.card_congr (bijEquiv f)]
  map_disjUnion A B := by
    rw [Nat.card_congr (disjExtEquiv A B), Nat.card_sum]; push_cast; rfl
  map_prodSet A B := by
    rw [Nat.card_congr (prodExtEquiv A B), Nat.card_prod]; push_cast; rfl

theorem part4' [Finite M] : Nonempty (K₀ L M ≃+* ℤ) ∧ Infinite (K₀ L M) := by
  let f : K₀ L M →+* ℤ := chiHom (cardChi (L := L) (M := M))
  have hf : ∀ A : DefSet L M, f (classOf A) = Nat.card A.ext := fun A => chiHom_classOf _ A
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨A, B, rfl⟩ := classOf_exists x
    rw [map_sub, hf, hf, sub_eq_zero, Nat.cast_inj] at hx
    rw [classOf_eq_of_bij (fin_bij A B hx), sub_self]
  have hsurj : Function.Surjective f := fun n => ⟨n, map_intCast f n⟩
  let e := RingEquiv.ofBijective f ⟨hinj, hsurj⟩
  exact ⟨⟨e⟩, Infinite.of_injective e.symm e.symm.injective⟩

end

end OMA.S_mo_149226

open OMA.S_mo_149226 in
theorem OMA.solution : type_of% @OMA.S_mo_149226.main := by
  refine ⟨fun L M _ _ R _ χ => part1 R χ, fun L M _ _ => part2', part3',
    fun L M _ _ _ => part4', fun L M _ _ => part5', fun L M _ _ a b hab h1 h2 => part6' a b hab h1 h2⟩
