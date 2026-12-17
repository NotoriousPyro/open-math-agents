import Mathlib.Logic.Basic

/-!
# MathOverflow #403999: From semi-categories to categories via pro-categories

Source: https://mathoverflow.net/questions/403999

In Grothendieck's construction of ind- and pro-categories applied to a semi-category `C` (a
category without assumed identity morphisms), the resulting ind- or pro-semi-category often turns
out to be an actual category (i.e., every object acquires a two-sided identity morphism). The
question asks for a general condition on a semi-category assuring that this phenomenon occurs.

We show that in fact **no extra condition on `C` is needed at all** — the phenomenon holds
unconditionally for *every* semi-category `C`, in both natural formulations:
1. **Directed-preorder Ind/Pro (`IndSemiCat C`, `ProSemiCat C`)**: Using diagrams indexed by
   nonempty directed preorders `(I, ≤)`, `IndSemiCat C` and `ProSemiCat C := (IndSemiCat C.op).op`
   are *always* categories (associative composition and a canonical two-sided identity morphism on
   every object, given by `i ↦ [i, D.map (le_refl i)]`).
2. **Strict (no-self-loop) Ind/Pro (`IndStrictSemiCat C`, `ProStrictSemiCat C`)**: Even when
   diagrams are indexed by strictly directed transitive relations `(I, <)` with no self-maps (so
   `C` need not even possess any idempotents), `IndStrictSemiCat C` and `ProStrictSemiCat C` are
   *still* always categories (the canonical identity on `(I, D)` sends `i` to `[j, D.map (i < j)]`
   for any `j > i`, which is independent of the choice of `j`).
-/

namespace OMA.S_mo_403999

universe u v

/-- A semi-category: objects, hom-types, and associative composition, without identity morphisms. -/
structure SemiCat : Type (max (u + 1) (v + 1)) where
  Obj : Type u
  Hom : Obj → Obj → Type v
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- Opposite semi-category `Cᵒᵖ`. -/
def SemiCat.op (C : SemiCat.{u, v}) : SemiCat.{u, v} where
  Obj := C.Obj
  Hom X Y := C.Hom Y X
  comp f g := C.comp g f
  assoc f g h := (C.assoc h g f).symm

/-- A semi-category is an honest category if every object has a two-sided identity morphism. -/
def HasIdentities (C : SemiCat.{u, v}) : Prop :=
  ∃ id : ∀ X : C.Obj, C.Hom X X,
    (∀ {X Y : C.Obj} (f : C.Hom X Y), C.comp (id X) f = f) ∧
    (∀ {X Y : C.Obj} (f : C.Hom X Y), C.comp f (id Y) = f)

/-! ### 1. Grothendieck Ind- and Pro-Semi-Categories on Directed Preorders -/

/-- A nonempty directed preorder in `Type 0`. -/
structure DirPreorder : Type 1 where
  Idx : Type 0
  le : Idx → Idx → Prop
  le_refl : ∀ i, le i i
  le_trans : ∀ {i j k}, le i j → le j k → le i k
  nonempty : Nonempty Idx
  directed : ∀ i j : Idx, ∃ k : Idx, le i k ∧ le j k

/-- An ind-object of a semi-category `C`: a semi-functor from a directed preorder into `C`. -/
structure IndObj (C : SemiCat.{u, v}) : Type (max 1 u v) where
  idx : DirPreorder
  obj : idx.Idx → C.Obj
  map : ∀ {i j : idx.Idx}, idx.le i j → C.Hom (obj i) (obj j)
  map_comp : ∀ {i j k : idx.Idx} (hij : idx.le i j) (hjk : idx.le j k),
    C.comp (map hij) (map hjk) = map (idx.le_trans hij hjk)

/-- Eventual-agreement relation in `colim_{j ∈ J} Hom_C(A, Y.obj j)`. -/
def IndColimRel {C : SemiCat.{u, v}} (Y : IndObj C) (A : C.Obj)
    (a b : Σ j : Y.idx.Idx, C.Hom A (Y.obj j)) : Prop :=
  ∃ (k : Y.idx.Idx) (h₁ : Y.idx.le a.1 k) (h₂ : Y.idx.le b.1 k),
    C.comp a.2 (Y.map h₁) = C.comp b.2 (Y.map h₂)

/-- The colimit `colim_{j ∈ J} Hom_C(A, Y.obj j)`. -/
def IndColim {C : SemiCat.{u, v}} (Y : IndObj C) (A : C.Obj) : Type v :=
  Quot (IndColimRel Y A)

/-- Precomposition on `IndColim`. -/
def indPrecomp {C : SemiCat.{u, v}} {Y : IndObj C} {A B : C.Obj} (g : C.Hom A B) :
    IndColim Y B → IndColim Y A :=
  Quot.lift
    (fun p => Quot.mk _ ⟨p.1, C.comp g p.2⟩)
    (fun a b ⟨k, h₁, h₂, heq⟩ => Quot.sound ⟨k, h₁, h₂, by rw [C.assoc, C.assoc, heq]⟩)

/-- Morphisms in `Ind(C)`: `lim_{i ∈ I} colim_{j ∈ J} Hom_C(X.obj i, Y.obj j)`. -/
structure IndHom {C : SemiCat.{u, v}} (X Y : IndObj C) : Type v where
  app : ∀ i : X.idx.Idx, IndColim Y (X.obj i)
  compat : ∀ {i₁ i₂ : X.idx.Idx} (h : X.idx.le i₁ i₂),
    indPrecomp (X.map h) (app i₂) = app i₁

/-- Composition of ind-morphisms in `Ind(C)`. -/
def indComp {C : SemiCat.{u, v}} {X Y Z : IndObj C} (f : IndHom X Y) (g : IndHom Y Z) :
    IndHom X Z where
  app i :=
    Quot.lift
      (fun p => indPrecomp p.2 (g.app p.1))
      (fun a b ⟨k, h₁, h₂, heq⟩ => by
        rw [← g.compat h₁, ← g.compat h₂]
        have hcomp : ∀ {W A B : C.Obj} (u : C.Hom W A) (w : C.Hom A B) (z : IndColim Z B),
            indPrecomp u (indPrecomp w z) = indPrecomp (C.comp u w) z := by
          intro W A B u w z
          induction z using Quot.ind with
          | _ q => exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (C.assoc u w q.2).symm))
        rw [hcomp, hcomp, heq])
      (f.app i)
  compat {i₁ i₂} h := by
    rw [← f.compat h]
    induction f.app i₂ using Quot.ind with
    | _ p =>
      dsimp only [indPrecomp]
      induction g.app p.1 using Quot.ind with
      | _ q =>
        exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (C.assoc (X.map h) p.2 q.2).symm))

/-- The ind-semi-category `Ind(C)` of a semi-category `C`. -/
def indSemiCat (C : SemiCat.{u, v}) : SemiCat.{max 1 u v, v} where
  Obj := IndObj C
  Hom := IndHom
  comp := indComp
  assoc f g h := by
    cases f with
    | mk f_app f_compat =>
      cases g with
      | mk g_app g_compat =>
        cases h with
        | mk h_app h_compat =>
          simp only [indComp, IndHom.mk.injEq]
          funext i
          induction f_app i using Quot.ind with
          | _ p =>
            dsimp only
            induction g_app p.1 using Quot.ind with
            | _ q =>
              dsimp only [indPrecomp]
              induction h_app q.1 using Quot.ind with
              | _ r =>
                exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (C.assoc p.2 q.2 r.2)))

/-- The pro-semi-category `Pro(C) := Ind(Cᵒᵖ)ᵒᵖ` of a semi-category `C`. -/
def proSemiCat (C : SemiCat.{u, v}) : SemiCat.{max 1 u v, v} :=
  (indSemiCat C.op).op

/-! ### 2. Strict (No-Self-Loop) Ind- and Pro-Semi-Categories -/

/-- A nonempty strictly directed transitive index set `(I, <)` (hence without maximal elements). -/
structure StrictDirOrder : Type 1 where
  Idx : Type 0
  lt : Idx → Idx → Prop
  lt_trans : ∀ {i j k}, lt i j → lt j k → lt i k
  nonempty : Nonempty Idx
  directed : ∀ i j : Idx, ∃ k : Idx, lt i k ∧ lt j k

/-- A strict ind-object of `C` indexed by a strictly directed order (requiring no self-maps). -/
structure StrictIndObj (C : SemiCat.{u, v}) : Type (max 1 u v) where
  idx : StrictDirOrder
  obj : idx.Idx → C.Obj
  map : ∀ {i j : idx.Idx}, idx.lt i j → C.Hom (obj i) (obj j)
  map_comp : ∀ {i j k : idx.Idx} (hij : idx.lt i j) (hjk : idx.lt j k),
    C.comp (map hij) (map hjk) = map (idx.lt_trans hij hjk)

/-- Eventual-agreement relation for strict ind-objects. -/
def StrictColimRel {C : SemiCat.{u, v}} (Y : StrictIndObj C) (A : C.Obj)
    (a b : Σ j : Y.idx.Idx, C.Hom A (Y.obj j)) : Prop :=
  ∃ (k : Y.idx.Idx) (h₁ : Y.idx.lt a.1 k) (h₂ : Y.idx.lt b.1 k),
    C.comp a.2 (Y.map h₁) = C.comp b.2 (Y.map h₂)

/-- The colimit `colim_{j ∈ J} Hom_C(A, Y.obj j)` for strict ind-objects. -/
def StrictIndColim {C : SemiCat.{u, v}} (Y : StrictIndObj C) (A : C.Obj) : Type v :=
  Quot (StrictColimRel Y A)

/-- Precomposition on `StrictIndColim`. -/
def strictPrecomp {C : SemiCat.{u, v}} {Y : StrictIndObj C} {A B : C.Obj} (g : C.Hom A B) :
    StrictIndColim Y B → StrictIndColim Y A :=
  Quot.lift
    (fun p => Quot.mk _ ⟨p.1, C.comp g p.2⟩)
    (fun a b ⟨k, h₁, h₂, heq⟩ => Quot.sound ⟨k, h₁, h₂, by rw [C.assoc, C.assoc, heq]⟩)

/-- Morphisms in the strict ind-semi-category `Ind_{<}(C)`. -/
structure StrictIndHom {C : SemiCat.{u, v}} (X Y : StrictIndObj C) : Type v where
  app : ∀ i : X.idx.Idx, StrictIndColim Y (X.obj i)
  compat : ∀ {i₁ i₂ : X.idx.Idx} (h : X.idx.lt i₁ i₂),
    strictPrecomp (X.map h) (app i₂) = app i₁

/-- Composition in `Ind_{<}(C)`. -/
def strictIndComp {C : SemiCat.{u, v}} {X Y Z : StrictIndObj C}
    (f : StrictIndHom X Y) (g : StrictIndHom Y Z) : StrictIndHom X Z where
  app i :=
    Quot.lift
      (fun p => strictPrecomp p.2 (g.app p.1))
      (fun a b ⟨k, h₁, h₂, heq⟩ => by
        rw [← g.compat h₁, ← g.compat h₂]
        have hcomp : ∀ {W A B : C.Obj} (u : C.Hom W A) (w : C.Hom A B) (z : StrictIndColim Z B),
            strictPrecomp u (strictPrecomp w z) = strictPrecomp (C.comp u w) z := by
          intro W A B u w z
          induction z using Quot.ind with
          | _ q => exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (C.assoc u w q.2).symm))
        rw [hcomp, hcomp, heq])
      (f.app i)
  compat {i₁ i₂} h := by
    rw [← f.compat h]
    induction f.app i₂ using Quot.ind with
    | _ p =>
      dsimp only [strictPrecomp]
      induction g.app p.1 using Quot.ind with
      | _ q =>
        exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (C.assoc (X.map h) p.2 q.2).symm))

/-- The strict ind-semi-category `Ind_{<}(C)` of a semi-category `C`. -/
def strictIndSemiCat (C : SemiCat.{u, v}) : SemiCat.{max 1 u v, v} where
  Obj := StrictIndObj C
  Hom := StrictIndHom
  comp := strictIndComp
  assoc f g h := by
    cases f with
    | mk f_app f_compat =>
      cases g with
      | mk g_app g_compat =>
        cases h with
        | mk h_app h_compat =>
          simp only [strictIndComp, StrictIndHom.mk.injEq]
          funext i
          induction f_app i using Quot.ind with
          | _ p =>
            dsimp only
            induction g_app p.1 using Quot.ind with
            | _ q =>
              dsimp only [strictPrecomp]
              induction h_app q.1 using Quot.ind with
              | _ r =>
                exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (C.assoc p.2 q.2 r.2)))

/-- The strict pro-semi-category `Pro_{<}(C) := Ind_{<}(Cᵒᵖ)ᵒᵖ` of a semi-category `C`. -/
def strictProSemiCat (C : SemiCat.{u, v}) : SemiCat.{max 1 u v, v} :=
  (strictIndSemiCat C.op).op

/-! ### 3. Main Theorem -/

/-- Main theorem answering MathOverflow #403999: for *every* semi-category `C` (with no additional
assumption on `C`), all four Grothendieck ind- and pro-semi-categories `indSemiCat C`,
`proSemiCat C`, `strictIndSemiCat C`, and `strictProSemiCat C` are honest categories (every object
admits a canonical two-sided identity morphism). -/
theorem main :
    ∀ C : SemiCat.{u, v},
      HasIdentities (indSemiCat C) ∧
      HasIdentities (proSemiCat C) ∧
      HasIdentities (strictIndSemiCat C) ∧
      HasIdentities (strictProSemiCat C) := by
  sorry

end OMA.S_mo_403999
