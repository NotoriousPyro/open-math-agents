import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# MO 105261: Cohomology theory associated to the spectrum BG

MathOverflow 105261 asks: given a group `G` viewed as a one-object groupoid
`SingleObj G` (whose nerve `nerve (SingleObj G)` models the classifying space `BG`),
if one defines `* ⊕ * = *` on objects and morphisms via `G × G`, does this make
`SingleObj G` a permutative (strict symmetric monoidal) category, and what
cohomology theory `h^n(X) = [X ∧ S^n ∧ S, E]` does the resulting connective
spectrum `E` represent?

We formalize the complete answer:
1. (Eckmann-Hilton classification & uniqueness) `SingleObj G` admits a
   `MonoidalCategory` structure iff `G` is abelian. When `G` is abelian, it
   admits a unique permutative (strict symmetric monoidal) structure: tensor
   on morphisms is group multiplication and the symmetry braiding is `𝟙 _`.
2. (Non-abelian obstruction) For `G = Equiv.Perm (Fin 3)` (i.e. `S_3`), no
   monoidal (hence no permutative) structure exists on `SingleObj G`.
3. (Simplicial abelian group `BG` and Moore complex `N_•(BG)`) When `G` is
   abelian, `nerve (SingleObj G)` carries a levelwise `CommGroup` structure
   compatible with all simplicial maps, and its Moore normalized subgroups
   `N_m(BG) = ⋂_{i=1}^m ker(d_i)` satisfy `N_0(BG) ≃ 1`, `N_1(BG) ≃* G`, and
   `N_m(BG) ≃ 1` for all `m ≥ 2` (identifying `BG = K(G, 1)` and `E ≃ Σ HG`).
4. (Shifted ordinary cohomology) For any chain complex `C_•` of abelian groups
   (modeling `C_•(X; Z)`), the `n`-th cohomology of the Hom cochain complex
   `Hom^•(C_•, N_•(BG))` is isomorphic to ordinary cohomology `H^{n+1}(C_•; G)`,
   and under the OP's left-suspended convention `h^n(X) = [X ∧ S^n ∧ S, E]`,
   the `(-n)`-th cohomology is isomorphic to `H^{1-n}(C_•; G)`.
-/

open CategoryTheory Opposite SimplexCategory
open scoped MonoidalCategory

namespace OMA.S_mo_105261

universe u

/-- A permutative (strict symmetric monoidal) category structure on `SingleObj G`
has identity associator and identity left/right unitors. -/
def IsPermutativeSingleObj {G : Type u} [Group G]
    [MonoidalCategory (SingleObj G)] [SymmetricCategory (SingleObj G)] : Prop :=
  (∀ X Y Z : SingleObj G, (α_ X Y Z).hom = 𝟙 _) ∧
  (∀ X : SingleObj G, (λ_ X).hom = 𝟙 _) ∧
  (∀ X : SingleObj G, (ρ_ X).hom = 𝟙 _)

/-- Pointwise identity `n`-simplex in `nerve (SingleObj G)`. -/
def nerveOne (G : Type u) [CommGroup G] (n : ℕ) :
    (nerve (SingleObj G)).obj (op (SimplexCategory.mk n)) where
  obj _ := SingleObj.star G
  map _ := (1 : G)
  map_id _ := rfl
  map_comp _ _ := (mul_one (1 : G)).symm

/-- Pointwise product of `n`-simplices in `nerve (SingleObj G)` for abelian `G`. -/
def nerveMul {G : Type u} [CommGroup G] {n : ℕ}
    (x y : (nerve (SingleObj G)).obj (op (SimplexCategory.mk n))) :
    (nerve (SingleObj G)).obj (op (SimplexCategory.mk n)) where
  obj _ := SingleObj.star G
  map f := x.map f * y.map f
  map_id i := by
    change x.map (𝟙 i) * y.map (𝟙 i) = 1
    rw [x.map_id, y.map_id]
    exact mul_one (1 : G)
  map_comp f g := by
    change x.map (f ≫ g) * y.map (f ≫ g) = (x.map g * y.map g) * (x.map f * y.map f)
    rw [x.map_comp, y.map_comp, SingleObj.comp_as_mul, SingleObj.comp_as_mul]
    exact mul_mul_mul_comm _ _ _ _

/-- Pointwise inverse of an `n`-simplex in `nerve (SingleObj G)` for abelian `G`. -/
def nerveInv {G : Type u} [CommGroup G] {n : ℕ}
    (x : (nerve (SingleObj G)).obj (op (SimplexCategory.mk n))) :
    (nerve (SingleObj G)).obj (op (SimplexCategory.mk n)) where
  obj _ := SingleObj.star G
  map f := (x.map f)⁻¹
  map_id i := by
    change (x.map (𝟙 i))⁻¹ = 1
    rw [x.map_id]
    exact inv_one
  map_comp f g := by
    change (x.map (f ≫ g))⁻¹ = (x.map g)⁻¹ * (x.map f)⁻¹
    rw [x.map_comp, SingleObj.comp_as_mul, mul_inv_rev, mul_comm]

/-- Levelwise `CommGroup` structure on `nerve (SingleObj G)` induced by the
permutative product on `SingleObj G` when `G` is abelian. -/
instance nerveCommGroup (G : Type u) [CommGroup G] (n : ℕ) :
    CommGroup ((nerve (SingleObj G)).obj (op (SimplexCategory.mk n))) where
  one := nerveOne G n
  mul := nerveMul
  inv := nerveInv
  mul_assoc x y z := by
    apply CategoryTheory.Functor.ext
    · intro i j f
      exact (mul_assoc (x.map f) (y.map f) (z.map f)).trans (by simp; rfl)
    · intro _; rfl
  one_mul x := by
    apply CategoryTheory.Functor.ext
    · intro i j f
      exact (one_mul (x.map f)).trans (by simp)
    · intro _; rfl
  mul_one x := by
    apply CategoryTheory.Functor.ext
    · intro i j f
      exact (mul_one (x.map f)).trans (by simp)
    · intro _; rfl
  inv_mul_cancel x := by
    apply CategoryTheory.Functor.ext
    · intro i j f
      exact (inv_mul_cancel (x.map f)).trans (by simp; rfl)
    · intro _; rfl
  mul_comm x y := by
    apply CategoryTheory.Functor.ext
    · intro i j f
      exact (mul_comm (x.map f) (y.map f)).trans (by simp; rfl)
    · intro _; rfl

/-- The `i`-th simplicial face map on `nerve (SingleObj G)` as a group homomorphism. -/
def nerveFace (G : Type u) [CommGroup G] {n : ℕ} (i : Fin (n + 2)) :
    (nerve (SingleObj G)).obj (op (SimplexCategory.mk (n + 1))) →*
      (nerve (SingleObj G)).obj (op (SimplexCategory.mk n)) where
  toFun := (nerve (SingleObj G)).map (SimplexCategory.δ i).op
  map_one' := by
    apply CategoryTheory.Functor.ext
    · intro _ _ _
      simp
      rfl
    · intro _; rfl
  map_mul' _ _ := by
    apply CategoryTheory.Functor.ext
    · intro _ _ _
      simp
      rfl
    · intro _; rfl

/-- The Moore normalized subgroup `N_n(BG) = ⋂_{i=1}^n ker(d_i)` of the
simplicial abelian group `BG = nerve (SingleObj G)`. -/
def mooreSubgroup (G : Type u) [CommGroup G] :
    (n : ℕ) → Subgroup ((nerve (SingleObj G)).obj (op (SimplexCategory.mk n)))
  | 0 => ⊤
  | n + 1 =>
    { carrier := { x | ∀ i : Fin (n + 1), nerveFace G i.succ x = 1 }
      one_mem' := fun i => (nerveFace G i.succ).map_one
      mul_mem' := fun hx hy i => by
        rw [(nerveFace G i.succ).map_mul, hx i, hy i, mul_one]
      inv_mem' := fun hx i => by
        rw [(nerveFace G i.succ).map_inv, hx i, inv_one] }

/-- The Moore boundary map `∂_N = d_0|_{N_{n+1}(BG)} : N_{n+1}(BG) →* N_n(BG)`. -/
def mooreBoundary (G : Type u) [CommGroup G] :
    (n : ℕ) → mooreSubgroup G (n + 1) →* mooreSubgroup G n
  | 0 =>
    { toFun := fun x => ⟨nerveFace G 0 x.1, trivial⟩
      map_one' := Subtype.ext (nerveFace G 0).map_one
      map_mul' := fun x y => Subtype.ext ((nerveFace G 0).map_mul x.1 y.1) }
  | n + 1 =>
    { toFun := fun x =>
        ⟨nerveFace G 0 x.1, fun i => by
          have h0 : (0 : Fin (n + 2)).castSucc = (0 : Fin (n + 3)) := Fin.ext rfl
          have hδ : SimplexCategory.δ (0 : Fin (n + 2)) ≫
              SimplexCategory.δ i.succ.succ =
              SimplexCategory.δ i.succ ≫ SimplexCategory.δ (0 : Fin (n + 3)) := by
            rw [← h0]
            exact SimplexCategory.δ_comp_δ (Fin.zero_le i.succ)
          have hδ_op : (SimplexCategory.δ (0 : Fin (n + 3))).op ≫ (SimplexCategory.δ i.succ).op =
              (SimplexCategory.δ i.succ.succ).op ≫ (SimplexCategory.δ (0 : Fin (n + 2))).op := by
            rw [← op_comp, ← op_comp, hδ]
          have hmap := congrArg (fun f => (nerve (SingleObj G)).map f x.1) hδ_op
          rw [Functor.map_comp, Functor.map_comp] at hmap
          exact hmap.trans (by
            change (nerveFace G 0) (nerveFace G i.succ.succ x.1) = 1
            rw [x.2 i.succ, (nerveFace G 0).map_one])⟩
      map_one' := Subtype.ext (nerveFace G 0).map_one
      map_mul' := fun x y => Subtype.ext ((nerveFace G 0).map_mul x.1 y.1) }

/-- A nonnegatively graded chain complex of abelian groups (modeling `C_•(X; Z)`). -/
structure NonnegChainComplex where
  obj : ℕ → Type u
  addCommGroup : ∀ n, AddCommGroup (obj n)
  d : ∀ n, @AddMonoidHom (obj (n + 1)) (obj n)
    (addCommGroup (n + 1)).toAddZero (addCommGroup n).toAddZero
  d_comp_d : ∀ n (x : obj (n + 2)), d n (d (n + 1) x) = 0

instance nonnegChainComplexAddCommGroup (C : NonnegChainComplex.{u}) (n : ℕ) :
    AddCommGroup (C.obj n) :=
  C.addCommGroup n

/-- Ordinary `k`-th coboundary map `δ^k : Hom(C_k, G) →+ Hom(C_{k+1}, G)`. -/
def ordinaryCoboundary (C : NonnegChainComplex.{u}) (G : Type u) [CommGroup G] (k : ℕ) :
    (C.obj k →+ Additive G) →+ (C.obj (k + 1) →+ Additive G) where
  toFun φ := φ.comp (C.d k)
  map_zero' := by ext _; rfl
  map_add' _ _ := by ext _; rfl

/-- Ordinary `k`-cocycles `Z^k(C; G) = ker(δ^k)`. -/
def ordinaryCocycles (C : NonnegChainComplex.{u}) (G : Type u) [CommGroup G] (k : ℕ) :
    AddSubgroup (C.obj k →+ Additive G) :=
  (ordinaryCoboundary C G k).ker

/-- Ordinary `k`-coboundaries `B^k(C; G)` inside `Z^k(C; G)`. -/
def ordinaryCoboundaries (C : NonnegChainComplex.{u}) (G : Type u) [CommGroup G] :
    (k : ℕ) → AddSubgroup (ordinaryCocycles C G k)
  | 0 => ⊥
  | k + 1 =>
    ((ordinaryCoboundary C G k).range).comap (ordinaryCocycles C G (k + 1)).subtype

/-- Ordinary cohomology `H^n(C; G)` for `n : ℤ` (trivial for `n < 0`). -/
def ordinaryCohomology (C : NonnegChainComplex.{u}) (G : Type u) [CommGroup G] :
    ℤ → Type u
  | Int.ofNat k => (ordinaryCocycles C G k) ⧸ (ordinaryCoboundaries C G k)
  | Int.negSucc _ => PUnit.{u + 1}

instance ordinaryCohomologyAddCommGroup (C : NonnegChainComplex.{u}) (G : Type u) [CommGroup G] :
    (n : ℤ) → AddCommGroup (ordinaryCohomology C G n)
  | Int.ofNat k => inferInstanceAs (AddCommGroup ((ordinaryCocycles C G k) ⧸ (ordinaryCoboundaries C G k)))
  | Int.negSucc _ => inferInstanceAs (AddCommGroup PUnit.{u + 1})

/-- Integer-indexed Moore chain group `N_m(BG)` (trivial for `m < 0`). -/
def mooreZ (G : Type u) [CommGroup G] : ℤ → Type u
  | Int.ofNat m => Additive (mooreSubgroup G m)
  | Int.negSucc _ => PUnit.{u + 1}

instance mooreZAddCommGroup (G : Type u) [CommGroup G] :
    (m : ℤ) → AddCommGroup (mooreZ G m)
  | Int.ofNat m => inferInstanceAs (AddCommGroup (Additive (mooreSubgroup G m)))
  | Int.negSucc _ => inferInstanceAs (AddCommGroup PUnit.{u + 1})

/-- Cast along an equality of integer degrees in `mooreZ G`. -/
def mooreZCast {G : Type u} [CommGroup G] {a b : ℤ} (h : a = b) :
    mooreZ G a →+ mooreZ G b :=
  h ▸ AddMonoidHom.id (mooreZ G a)

/-- Integer-indexed Moore boundary `∂_N : N_m(BG) →+ N_{m-1}(BG)`. -/
def mooreZBoundary (G : Type u) [CommGroup G] :
    (m : ℤ) → mooreZ G m →+ mooreZ G (m - 1)
  | Int.ofNat 0 => 0
  | Int.ofNat (m + 1) =>
    (mooreZCast (by omega : (m : ℤ) = ((m + 1 : ℕ) : ℤ) - 1)).comp
      { toFun := fun x => Additive.ofMul (mooreBoundary G m (Additive.toMul x))
        map_zero' := congrArg Additive.ofMul (mooreBoundary G m).map_one
        map_add' := fun x y =>
          congrArg Additive.ofMul ((mooreBoundary G m).map_mul (Additive.toMul x) (Additive.toMul y)) }
  | Int.negSucc _ => 0

/-- Degree-`n` cochains of the Hom cochain complex `Hom^n(C_•, N_•(BG))`:
families `φ_k : C_k →+ N_{k-n}(BG)` for `k : ℕ`. -/
abbrev homCochains (C : NonnegChainComplex.{u}) (G : Type u) [CommGroup G] (n : ℤ) : Type u :=
  ∀ k : ℕ, C.obj k →+ mooreZ G ((k : ℤ) - n)

/-- Sign `(-1)^n ∈ {1, -1}` for the Hom cochain complex coboundary. -/
def cochainSign (n : ℤ) : ℤ :=
  if n % 2 = 0 then 1 else -1

/-- Cast along an equality of integer degrees in `homCochains C G`. -/
def homCochainsCast {C : NonnegChainComplex.{u}} {G : Type u} [CommGroup G] {a b : ℤ}
    (h : a = b) : homCochains C G a →+ homCochains C G b :=
  h ▸ AddMonoidHom.id (homCochains C G a)

/-- Coboundary `Δ^n : Hom^n(C_•, N_•(BG)) →+ Hom^{n+1}(C_•, N_•(BG))`:
`(Δ^n φ)_k = ∂_N ∘ φ_k - (-1)^n φ_{k-1} ∘ ∂_C`. -/
def homCoboundary (C : NonnegChainComplex.{u}) (G : Type u) [CommGroup G] (n : ℤ) :
    homCochains C G n →+ homCochains C G (n + 1) where
  toFun φ k :=
    match k with
    | 0 =>
      (mooreZCast (by omega)).comp ((mooreZBoundary G ((0 : ℕ) - n)).comp (φ 0))
    | k + 1 =>
      (mooreZCast (by omega)).comp ((mooreZBoundary G (((k + 1 : ℕ) : ℤ) - n)).comp (φ (k + 1))) -
        cochainSign n • ((mooreZCast (by omega)).comp ((φ k).comp (C.d k)))
  map_zero' := by
    funext k
    ext x
    cases k with
    | zero => simp
    | succ k => simp [zsmul_zero]
  map_add' φ ψ := by
    funext k
    ext x
    cases k with
    | zero => simp
    | succ k =>
      simp only [Pi.add_apply, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply,
        AddMonoidHom.zsmul_apply, AddMonoidHom.add_apply, map_add, zsmul_add]
      rw [sub_add_sub_comm]

/-- Cocycles `Z^n(Hom^•(C_•, N_•(BG))) = ker(Δ^n)`. -/
def homCocycles (C : NonnegChainComplex.{u}) (G : Type u) [CommGroup G] (n : ℤ) :
    AddSubgroup (homCochains C G n) :=
  (homCoboundary C G n).ker

/-- Coboundaries `B^n(Hom^•(C_•, N_•(BG))) = im(Δ^{n-1})` inside `Z^n`. -/
def homCoboundaries (C : NonnegChainComplex.{u}) (G : Type u) [CommGroup G] (n : ℤ) :
    AddSubgroup (homCocycles C G n) :=
  (((homCochainsCast (by omega)).comp (homCoboundary C G (n - 1))).range).comap
    (homCocycles C G n).subtype

/-- The `n`-th cohomology group `E^n(C_•) = H^n(Hom^•(C_•, N_•(BG)))` associated
to the connective spectrum `E = K(SingleObj G)`. -/
def spectrumCohomology (C : NonnegChainComplex.{u}) (G : Type u) [CommGroup G] (n : ℤ) : Type u :=
  (homCocycles C G n) ⧸ (homCoboundaries C G n)

instance spectrumCohomologyAddCommGroup (C : NonnegChainComplex.{u}) (G : Type u) [CommGroup G]
    (n : ℤ) : AddCommGroup (spectrumCohomology C G n) :=
  inferInstanceAs (AddCommGroup ((homCocycles C G n) ⧸ (homCoboundaries C G n)))

/-- Complete resolution of MathOverflow 105261:
1. `SingleObj G` admits a `MonoidalCategory` structure iff `G` is abelian; when
   `G` is abelian, it admits a unique permutative (strict symmetric monoidal)
   structure (tensor on morphisms is multiplication and braiding is `𝟙 _`).
2. For `S_3 = Equiv.Perm (Fin 3)`, no monoidal structure exists on `SingleObj S_3`.
3. For abelian `G`, every simplicial map on `nerve (SingleObj G)` is a group
   homomorphism, and its Moore normalized complex `N_•(BG)` is concentrated in
   degree `1` with `N_1(BG) ≃* G` (`BG = K(G, 1)`, `E ≃ Σ HG`).
4. For any abelian `G`, chain complex `C_•`, and `n : ℤ`, the spectrum cohomology
   `E^n(C_•) = H^n(Hom^•(C_•, N_•(BG)))` is isomorphic to ordinary cohomology
   `H^{n+1}(C_•; G)`, and the left-suspended `h^n(C_•) = E^{-n}(C_•)` is
   isomorphic to `H^{1-n}(C_•; G)`. -/
theorem main :
    (∀ (G : Type u) [Group G],
      Nonempty (MonoidalCategory (SingleObj G)) ↔ ∀ g h : G, g * h = h * g) ∧
    (∀ (G : Type u) [CommGroup G],
      (∃ (M : MonoidalCategory (SingleObj G)) (S : @SymmetricCategory (SingleObj G) _ M),
        @IsPermutativeSingleObj G _ M S) ∧
      (∀ (M : MonoidalCategory (SingleObj G)) (S : @SymmetricCategory (SingleObj G) _ M),
        @IsPermutativeSingleObj G _ M S →
        (∀ (f g : SingleObj.star G ⟶ SingleObj.star G),
          @MonoidalCategoryStruct.tensorHom _ _ M.toMonoidalCategoryStruct _ _ _ _ f g = f * g) ∧
        (∀ X Y : SingleObj G, (@BraidedCategory.braiding _ _ M S.toBraidedCategory X Y).hom = 𝟙 _))) ∧
    IsEmpty (MonoidalCategory (SingleObj (Equiv.Perm (Fin 3)))) ∧
    (∀ (G : Type u) [CommGroup G],
      (∀ {m n : ℕ} (φ : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
          (x y : (nerve (SingleObj G)).obj (op (SimplexCategory.mk n))),
        (nerve (SingleObj G)).map φ.op (x * y) =
          (nerve (SingleObj G)).map φ.op x * (nerve (SingleObj G)).map φ.op y) ∧
      Subsingleton (mooreSubgroup G 0) ∧
      Nonempty (mooreSubgroup G 1 ≃* G) ∧
      (∀ n : ℕ, 2 ≤ n → Subsingleton (mooreSubgroup G n))) ∧
    (∀ (G : Type u) [CommGroup G] (C : NonnegChainComplex.{u}) (n : ℤ),
      Nonempty (spectrumCohomology C G n ≃+ ordinaryCohomology C G (n + 1)) ∧
      Nonempty (spectrumCohomology C G (-n) ≃+ ordinaryCohomology C G (1 - n))) := by
  sorry

end OMA.S_mo_105261
