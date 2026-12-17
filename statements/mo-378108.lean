import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.SingleObj
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.SetTheory.ZFC.Class

/-!
# Absolute Galois Groupoid in von Neumann-Bernays-Gödel Set Theory

This file formalizes the core mathematical resolution of MathOverflow 378108:
in NBG set theory (modeled via ZFC sets `ZFSet.{u}` and proper classes `Class.{u}`),
the absolute Galois groupoid of an arbitrary field `K : Type u` is canonically definable
without any truncating cardinal.

Specifically, for any field `K : Type u`:
1. The collection of all ZFC sets carrying a separable closure (resp. algebraic closure)
   of `K` is a genuine proper class in `Class.{u}` (not equal to any set in `ZFSet.{u}`),
   and the object class `SepClosureObj K` (resp. `AlgClosureObj K`) of all ZFC-set-realized
   separable (resp. algebraic) closures of `K` is not `Small.{u}`.
2. Despite having a proper class of objects, `SepClosureObj K` and `AlgClosureObj K`
   carry canonical `CategoryTheory.Groupoid` structures whose morphisms are
   `K`-algebra isomorphisms (`AlgEquiv`), requiring no truncating cardinal.
3. Both groupoids are nonempty, connected (any two objects are isomorphic),
   locally `u`-small, essentially `u`-small (`CategoryTheory.EssentiallySmall.{u}`),
   and categorically equivalent to the one-object groupoid
   `CategoryTheory.SingleObj (L ≃ₐ[K] L)` of the absolute Galois group at any basepoint `L`.
4. Any two morphisms `φ ψ : A ⟶ B` induce conjugation group isomorphisms
   `Aut_K(A) ≃* Aut_K(B)` that differ by an inner automorphism of `Aut_K(B)`.
-/

namespace OMA.S_mo_378108

universe u

/-- The NBG class of all ZFC sets `s : ZFSet.{u}` that admit a field structure and
`K`-algebra structure making `s` a separable closure of `K`. -/
def sepClosureCarriers (K : Type u) [Field K] : Class.{u} :=
  {s : ZFSet.{u} | ∃ (_ : Field s) (_ : Algebra K s), IsSepClosure K s}

/-- The NBG class of all ZFC sets `s : ZFSet.{u}` that admit a field structure and
`K`-algebra structure making `s` an algebraic closure of `K`. -/
def algClosureCarriers (K : Type u) [Field K] : Class.{u} :=
  {s : ZFSet.{u} | ∃ (_ : Field s) (_ : Algebra K s), IsAlgClosure K s}

/-- The large object class of all ZFC-set-realized separable closures of `K`,
defined without any truncating cardinal. -/
abbrev SepClosureObj (K : Type u) [Field K] : Type (u + 1) :=
  {p : Σ (s : ZFSet.{u}) (_ : Field s), Algebra K s //
    letI : Field p.1 := p.2.1
    letI : Algebra K p.1 := p.2.2
    IsSepClosure K p.1}

/-- The large object class of all ZFC-set-realized algebraic closures of `K`,
defined without any truncating cardinal. -/
abbrev AlgClosureObj (K : Type u) [Field K] : Type (u + 1) :=
  {p : Σ (s : ZFSet.{u}) (_ : Field s), Algebra K s //
    letI : Field p.1 := p.2.1
    letI : Algebra K p.1 := p.2.2
    IsAlgClosure K p.1}

/-- The absolute Galois groupoid of `K` on all ZFC-set-realized separable closures of `K`,
as a `CategoryTheory.Groupoid` with `K`-algebra isomorphisms as morphisms. -/
instance instGroupoidSepClosureObj (K : Type u) [Field K] :
    CategoryTheory.Groupoid.{u + 1, u + 1} (SepClosureObj K) where
  Hom A B :=
    letI : Field A.1.1 := A.1.2.1
    letI : Field B.1.1 := B.1.2.1
    letI : Algebra K A.1.1 := A.1.2.2
    letI : Algebra K B.1.1 := B.1.2.2
    A.1.1 ≃ₐ[K] B.1.1
  id A :=
    letI : Field A.1.1 := A.1.2.1
    letI : Algebra K A.1.1 := A.1.2.2
    AlgEquiv.refl
  comp {A B C} f g :=
    letI : Field A.1.1 := A.1.2.1
    letI : Field B.1.1 := B.1.2.1
    letI : Field C.1.1 := C.1.2.1
    letI : Algebra K A.1.1 := A.1.2.2
    letI : Algebra K B.1.1 := B.1.2.2
    letI : Algebra K C.1.1 := C.1.2.2
    AlgEquiv.trans f g
  id_comp {A B} f := by
    let : Field A.1.1 := A.1.2.1
    let : Field B.1.1 := B.1.2.1
    let : Algebra K A.1.1 := A.1.2.2
    let : Algebra K B.1.1 := B.1.2.2
    exact AlgEquiv.ext fun _ => rfl
  comp_id {A B} f := by
    let : Field A.1.1 := A.1.2.1
    let : Field B.1.1 := B.1.2.1
    let : Algebra K A.1.1 := A.1.2.2
    let : Algebra K B.1.1 := B.1.2.2
    exact AlgEquiv.ext fun _ => rfl
  assoc {A B C D} f g h := by
    let : Field A.1.1 := A.1.2.1
    let : Field B.1.1 := B.1.2.1
    let : Field C.1.1 := C.1.2.1
    let : Field D.1.1 := D.1.2.1
    let : Algebra K A.1.1 := A.1.2.2
    let : Algebra K B.1.1 := B.1.2.2
    let : Algebra K C.1.1 := C.1.2.2
    let : Algebra K D.1.1 := D.1.2.2
    exact AlgEquiv.ext fun _ => rfl
  inv {A B} f :=
    letI : Field A.1.1 := A.1.2.1
    letI : Field B.1.1 := B.1.2.1
    letI : Algebra K A.1.1 := A.1.2.2
    letI : Algebra K B.1.1 := B.1.2.2
    AlgEquiv.symm f
  inv_comp {A B} f := by
    let : Field A.1.1 := A.1.2.1
    let : Field B.1.1 := B.1.2.1
    let : Algebra K A.1.1 := A.1.2.2
    let : Algebra K B.1.1 := B.1.2.2
    exact AlgEquiv.symm_trans_self f
  comp_inv {A B} f := by
    let : Field A.1.1 := A.1.2.1
    let : Field B.1.1 := B.1.2.1
    let : Algebra K A.1.1 := A.1.2.2
    let : Algebra K B.1.1 := B.1.2.2
    exact AlgEquiv.self_trans_symm f

/-- The algebraic-closure Galois groupoid of `K` on all ZFC-set-realized algebraic closures
of `K`, as a `CategoryTheory.Groupoid` with `K`-algebra isomorphisms as morphisms. -/
instance instGroupoidAlgClosureObj (K : Type u) [Field K] :
    CategoryTheory.Groupoid.{u + 1, u + 1} (AlgClosureObj K) where
  Hom A B :=
    letI : Field A.1.1 := A.1.2.1
    letI : Field B.1.1 := B.1.2.1
    letI : Algebra K A.1.1 := A.1.2.2
    letI : Algebra K B.1.1 := B.1.2.2
    A.1.1 ≃ₐ[K] B.1.1
  id A :=
    letI : Field A.1.1 := A.1.2.1
    letI : Algebra K A.1.1 := A.1.2.2
    AlgEquiv.refl
  comp {A B C} f g :=
    letI : Field A.1.1 := A.1.2.1
    letI : Field B.1.1 := B.1.2.1
    letI : Field C.1.1 := C.1.2.1
    letI : Algebra K A.1.1 := A.1.2.2
    letI : Algebra K B.1.1 := B.1.2.2
    letI : Algebra K C.1.1 := C.1.2.2
    AlgEquiv.trans f g
  id_comp {A B} f := by
    let : Field A.1.1 := A.1.2.1
    let : Field B.1.1 := B.1.2.1
    let : Algebra K A.1.1 := A.1.2.2
    let : Algebra K B.1.1 := B.1.2.2
    exact AlgEquiv.ext fun _ => rfl
  comp_id {A B} f := by
    let : Field A.1.1 := A.1.2.1
    let : Field B.1.1 := B.1.2.1
    let : Algebra K A.1.1 := A.1.2.2
    let : Algebra K B.1.1 := B.1.2.2
    exact AlgEquiv.ext fun _ => rfl
  assoc {A B C D} f g h := by
    let : Field A.1.1 := A.1.2.1
    let : Field B.1.1 := B.1.2.1
    let : Field C.1.1 := C.1.2.1
    let : Field D.1.1 := D.1.2.1
    let : Algebra K A.1.1 := A.1.2.2
    let : Algebra K B.1.1 := B.1.2.2
    let : Algebra K C.1.1 := C.1.2.2
    let : Algebra K D.1.1 := D.1.2.2
    exact AlgEquiv.ext fun _ => rfl
  inv {A B} f :=
    letI : Field A.1.1 := A.1.2.1
    letI : Field B.1.1 := B.1.2.1
    letI : Algebra K A.1.1 := A.1.2.2
    letI : Algebra K B.1.1 := B.1.2.2
    AlgEquiv.symm f
  inv_comp {A B} f := by
    let : Field A.1.1 := A.1.2.1
    let : Field B.1.1 := B.1.2.1
    let : Algebra K A.1.1 := A.1.2.2
    let : Algebra K B.1.1 := B.1.2.2
    exact AlgEquiv.symm_trans_self f
  comp_inv {A B} f := by
    let : Field A.1.1 := A.1.2.1
    let : Field B.1.1 := B.1.2.1
    let : Algebra K A.1.1 := A.1.2.2
    let : Algebra K B.1.1 := B.1.2.2
    exact AlgEquiv.self_trans_symm f

/-- Conjugation group isomorphism `Aut_K(A) ≃* Aut_K(B)` induced by a morphism
`φ : A ⟶ B` in the absolute Galois groupoid of `K`. -/
def conjAut {K : Type u} [Field K] {A B : SepClosureObj K} (φ : A ⟶ B) :
    letI : Field A.1.1 := A.1.2.1
    letI : Field B.1.1 := B.1.2.1
    letI : Algebra K A.1.1 := A.1.2.2
    letI : Algebra K B.1.1 := B.1.2.2
    (A.1.1 ≃ₐ[K] A.1.1) ≃* (B.1.1 ≃ₐ[K] B.1.1) :=
  letI : Field A.1.1 := A.1.2.1
  letI : Field B.1.1 := B.1.2.1
  letI : Algebra K A.1.1 := A.1.2.2
  letI : Algebra K B.1.1 := B.1.2.2
  let e : A.1.1 ≃ₐ[K] B.1.1 := φ
  { toFun := fun σ => (e.symm.trans σ).trans e
    invFun := fun τ => (e.trans τ).trans e.symm
    left_inv := fun σ => AlgEquiv.ext fun x => by
      change e.symm (e (σ (e.symm (e x)))) = σ x
      simp
    right_inv := fun τ => AlgEquiv.ext fun y => by
      change e (e.symm (τ (e (e.symm y)))) = τ y
      simp
    map_mul' := fun σ₁ σ₂ => AlgEquiv.ext fun y => by
      change e (σ₁ (σ₂ (e.symm y))) = e (σ₁ (e.symm (e (σ₂ (e.symm y)))))
      simp }

/-- Main theorem for MO-378108: for every field `K : Type u`, the absolute Galois groupoid
(both for separable closures and for algebraic closures) is canonically defined in NBG set
theory without any truncating cardinal:
1. Its underlying carrier class is a proper class (not a set in `ZFSet.{u}`) and its object
   type is not `Small.{u}`.
2. It is nonempty and connected (any two closures are isomorphic over `K`).
3. It is `CategoryTheory.EssentiallySmall.{u}` and categorically equivalent to the one-object
   groupoid `SingleObj (Aut_K(L))` for any basepoint `L`.
4. Any two isomorphisms `φ ψ : A ⟶ B` induce conjugation isomorphisms `Aut_K(A) ≃* Aut_K(B)`
   differing by an inner automorphism of `Aut_K(B)`. -/
theorem main :
    (∀ (K : Type u) [Field K],
      (¬ ∃ S : ZFSet.{u}, ∀ s : ZFSet.{u}, sepClosureCarriers K s ↔ s ∈ S) ∧
      (¬ Small.{u} (SepClosureObj K)) ∧
      Nonempty (SepClosureObj K) ∧
      (∀ A B : SepClosureObj K, Nonempty (A ⟶ B)) ∧
      CategoryTheory.EssentiallySmall.{u} (SepClosureObj K) ∧
      (∀ L : SepClosureObj K,
        letI : Field L.1.1 := L.1.2.1
        letI : Algebra K L.1.1 := L.1.2.2
        Nonempty (CategoryTheory.Equivalence (SepClosureObj K)
          (CategoryTheory.SingleObj (L.1.1 ≃ₐ[K] L.1.1)))) ∧
      (∀ (A B : SepClosureObj K) (φ ψ : A ⟶ B),
        letI : Field A.1.1 := A.1.2.1
        letI : Field B.1.1 := B.1.2.1
        letI : Algebra K A.1.1 := A.1.2.2
        letI : Algebra K B.1.1 := B.1.2.2
        ∃ g : B.1.1 ≃ₐ[K] B.1.1, ∀ σ : A.1.1 ≃ₐ[K] A.1.1,
          conjAut ψ σ = g * conjAut φ σ * g⁻¹)) ∧
    (∀ (K : Type u) [Field K],
      (¬ ∃ S : ZFSet.{u}, ∀ s : ZFSet.{u}, algClosureCarriers K s ↔ s ∈ S) ∧
      (¬ Small.{u} (AlgClosureObj K)) ∧
      Nonempty (AlgClosureObj K) ∧
      (∀ A B : AlgClosureObj K, Nonempty (A ⟶ B)) ∧
      CategoryTheory.EssentiallySmall.{u} (AlgClosureObj K) ∧
      (∀ L : AlgClosureObj K,
        letI : Field L.1.1 := L.1.2.1
        letI : Algebra K L.1.1 := L.1.2.2
        Nonempty (CategoryTheory.Equivalence (AlgClosureObj K)
          (CategoryTheory.SingleObj (L.1.1 ≃ₐ[K] L.1.1))))) := by
  sorry

end OMA.S_mo_378108
