import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Coordinate-Free Koszul–Tate Resolution & Splitting of Indecomposables (mo-130337)

Given any commutative ring `R`, any `R`-module `M`, and any `R`-linear map `φ : M →ₗ[R] R`
(representing an ideal `I = range φ ≤ R` without choosing a generating set or coordinates),
and any `R`-module `V` with a cycle map `δ : V →ₗ[R] M` satisfying `φ.comp δ = 0` (killing
1-cycles without choosing a basis of cocycles—in particular the canonical basis-free choice
`V = LinearMap.ker φ` with `δ = (LinearMap.ker φ).subtype`):

1. **Coordinate-free Koszul CDGA `(⋀_R M, d_φ)`**:
   Using `ExteriorAlgebra.lift` into `Module.End R (⋀_R M × ⋀_R M)`, we construct the unique
   degree-(-1) graded derivation `koszulDiff φ : ⋀_R M →ₗ[R] ⋀_R M` extending `φ : M →ₗ[R] R`.
   It satisfies the graded Leibniz rule with respect to the parity involution `parityAut R M`,
   nilpotency `d_φ ∘ d_φ = 0`, exact degree-0 image `range φ`, and coordinate-free functoriality
   for arbitrary `R`-linear maps `f : M →ₗ[R] N` with `ψ.comp f = φ`.
2. **Coordinate-free Step-2 Koszul–Tate CDGA `KT₂ = Sym_R(V) ⊗[R] ⋀_R M`**:
   Using `SymmetricAlgebra.lift` into the commutative trivial square-zero extension
   `TrivSqZeroExt (Sym_R(V)) (Sym_R(V) ⊗[R] ⋀_R M)`, we construct the coordinate-free Tate
   adjunction derivation `tateDer δ` and the total differential `ktDiff φ δ` on
   `Sym_R(V) ⊗[R] ⋀_R M` (with `V` in even degree 2 and `M` in odd degree 1).
   We prove the exact graded Leibniz rule on `KT₂`, nilpotency `ktDiff φ δ ∘ ktDiff φ δ = 0`
   whenever `φ.comp δ = 0`, and coordinate-free functoriality for arbitrary morphisms
   `(f, g) : (M, V) → (N, W)`.
3. **Canonical basis-free cycle-killing (Tate's adjunction without choosing cocycles)**:
   For every `v : V`, the 1-cycle `1 ⊗ₜ ι(δ v)` is an exact boundary `ktDiff φ δ (ι(v) ⊗ₜ 1)`.
   In particular, taking `V = LinearMap.ker φ` with `δ = (LinearMap.ker φ).subtype` kills *every*
   Koszul 1-cycle `m ∈ ker φ` canonically without choosing any basis or cocycle representatives.
4. **Canonical splitting of the module of indecomposables `Q(KT₂) = I_aug / I_aug² ≅ M ⊕ V`**:
   The augmentation `ktAug : KT₂ →ₗ[R] R` (sending both `M` and `V` to `0`) has augmentation ideal
   `I_aug = ker ktAug`, and the canonical `R`-linear projections `ktIndecM : KT₂ →ₗ[R] M` and
   `ktIndecV : KT₂ →ₗ[R] V` vanish on `R · 1` and on all products `a * b` with `a, b ∈ I_aug`,
   while restricting to the exact splitting projections onto `M` and `V` on generators.
-/

open scoped TensorProduct

namespace OMA.S_mo_130337

/-- Parity involution `α : ⋀_R M →ₐ[R] ⋀_R M` sending `ι(m) ↦ -ι(m)` (degree-`k` elements by `(-1)^k`). -/
def parityAut (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    ExteriorAlgebra R M →ₐ[R] ExteriorAlgebra R M :=
  ExteriorAlgebra.lift R
    ⟨-ExteriorAlgebra.ι R, fun m => by simp⟩

/-- Coordinate-free representation of `⋀_R M` on `⋀_R M × ⋀_R M` encoding the Koszul differential
    `d_φ` via `F(m)(x, y) = (-ι(m) * x + φ(m) • y, ι(m) * y)`. -/
def koszulAction {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (φ : M →ₗ[R] R) :
    ExteriorAlgebra R M →ₐ[R] Module.End R (ExteriorAlgebra R M × ExteriorAlgebra R M) :=
  ExteriorAlgebra.lift R
    ⟨{ toFun := fun m =>
        { toFun := fun p =>
            (-(ExteriorAlgebra.ι R m * p.1) + φ m • p.2, ExteriorAlgebra.ι R m * p.2)
          map_add' := fun p q => by
            apply Prod.ext
            · simp only [Prod.fst_add, Prod.snd_add]
              rw [mul_add, neg_add, smul_add, add_add_add_comm]
            · simp only [Prod.snd_add]
              exact mul_add _ _ _
          map_smul' := fun r p => by
            apply Prod.ext
            · simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd]
              rw [mul_smul_comm, smul_add, smul_neg, smul_comm]
            · simp only [RingHom.id_apply, Prod.smul_snd]
              exact mul_smul_comm _ _ _ }
       map_add' := fun m₁ m₂ => by
        apply LinearMap.ext; intro p; apply Prod.ext
        · change -(ExteriorAlgebra.ι R (m₁ + m₂) * p.1) + φ (m₁ + m₂) • p.2 =
            (-(ExteriorAlgebra.ι R m₁ * p.1) + φ m₁ • p.2) +
            (-(ExteriorAlgebra.ι R m₂ * p.1) + φ m₂ • p.2)
          rw [map_add, map_add, add_mul, neg_add, add_smul, add_add_add_comm]
        · change ExteriorAlgebra.ι R (m₁ + m₂) * p.2 =
            ExteriorAlgebra.ι R m₁ * p.2 + ExteriorAlgebra.ι R m₂ * p.2
          rw [map_add, add_mul]
       map_smul' := fun r m => by
        apply LinearMap.ext; intro p; apply Prod.ext
        · change -(ExteriorAlgebra.ι R (r • m) * p.1) + φ (r • m) • p.2 =
            r • (-(ExteriorAlgebra.ι R m * p.1) + φ m • p.2)
          rw [map_smul, map_smul, smul_mul_assoc, smul_add, smul_neg, smul_assoc]
        · change ExteriorAlgebra.ι R (r • m) * p.2 = r • (ExteriorAlgebra.ι R m * p.2)
          rw [map_smul, smul_mul_assoc] },
     fun m => by
      apply LinearMap.ext; intro p; apply Prod.ext
      · change -(ExteriorAlgebra.ι R m * (-(ExteriorAlgebra.ι R m * p.1) + φ m • p.2)) +
          φ m • (ExteriorAlgebra.ι R m * p.2) = 0
        rw [mul_add, mul_neg, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, neg_zero, zero_add,
          mul_smul_comm, neg_add_cancel]
      · change ExteriorAlgebra.ι R m * (ExteriorAlgebra.ι R m * p.2) = 0
        rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]⟩

/-- The coordinate-free Koszul differential `d_φ : ⋀_R M →ₗ[R] ⋀_R M` extending `φ : M →ₗ[R] R`. -/
def koszulDiff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (φ : M →ₗ[R] R) : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M where
  toFun a := (koszulAction φ a (0, 1)).1
  map_add' a b := by simp
  map_smul' r a := by simp

/-- Functorial exterior algebra map `⋀ f : ⋀_R M →ₐ[R] ⋀_R N` induced by `f : M →ₗ[R] N`. -/
def extMap {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    ExteriorAlgebra R M →ₐ[R] ExteriorAlgebra R N :=
  ExteriorAlgebra.lift R
    ⟨(ExteriorAlgebra.ι R).comp f, fun m => ExteriorAlgebra.ι_sq_zero (f m)⟩

/-- Functorial symmetric algebra map `Sym g : Sym_R(V) →ₐ[R] Sym_R(W)` induced by `g : V →ₗ[R] W`. -/
def symMap {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (g : V →ₗ[R] W) :
    SymmetricAlgebra R V →ₐ[R] SymmetricAlgebra R W :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι R W).comp g)

/-- The coordinate-free Step-2 Koszul–Tate algebra `KT₂(R, M, V) := Sym_R(V) ⊗[R] ⋀_R M`. -/
abbrev KTAlg (R M V : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] : Type _ :=
  SymmetricAlgebra R V ⊗[R] ExteriorAlgebra R M

/-- Parity involution on `KT₂(R, M, V)`: even on `Sym_R(V)` (degree 2), odd on `⋀_R M` (degree 1). -/
noncomputable def ktParity (R M V : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] : KTAlg R M V →ₗ[R] KTAlg R M V :=
  TensorProduct.map LinearMap.id (parityAut R M).toLinearMap

/-- Coordinate-free Tate adjunction derivation `Sym_R(V) →ₗ[R] Sym_R(V) ⊗[R] ⋀_R M` sending
    `ι_Sym(v) ↦ 1 ⊗ₜ ι_⋀(δ v)`, built via the commutative trivial square-zero extension. -/
noncomputable def tateDer {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (δ : V →ₗ[R] M) :
    SymmetricAlgebra R V →ₗ[R] KTAlg R M V :=
  let toTSZ : V →ₗ[R] TrivSqZeroExt (SymmetricAlgebra R V) (KTAlg R M V) :=
    { toFun := fun v =>
        TrivSqZeroExt.inl (SymmetricAlgebra.ι R V v) +
        TrivSqZeroExt.inr ((1 : SymmetricAlgebra R V) ⊗ₜ[R] ExteriorAlgebra.ι R (δ v))
      map_add' := fun v₁ v₂ => by
        rw [map_add, map_add, map_add, TensorProduct.tmul_add,
          TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add, add_add_add_comm]
      map_smul' := fun r v => by
        simp [map_smul, TensorProduct.tmul_smul, smul_add] }
  let liftHom : SymmetricAlgebra R V →ₐ[R]
      TrivSqZeroExt (SymmetricAlgebra R V) (KTAlg R M V) :=
    SymmetricAlgebra.lift toTSZ
  { toFun := fun s => TrivSqZeroExt.snd (liftHom s)
    map_add' := fun s₁ s₂ => by rw [map_add, TrivSqZeroExt.snd_add]
    map_smul' := fun r s => by
      rw [map_smul]
      rfl }

/-- Total coordinate-free Koszul–Tate differential `D_{φ, δ}` on `KT₂ = Sym_R(V) ⊗[R] ⋀_R M`. -/
noncomputable def ktDiff {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (φ : M →ₗ[R] R) (δ : V →ₗ[R] M) :
    KTAlg R M V →ₗ[R] KTAlg R M V :=
  TensorProduct.lift
    { toFun := fun s =>
        { toFun := fun x =>
            s ⊗ₜ[R] koszulDiff φ x + tateDer δ s * ((1 : SymmetricAlgebra R V) ⊗ₜ[R] x)
          map_add' := fun x₁ x₂ => by
            rw [map_add, TensorProduct.tmul_add, TensorProduct.tmul_add, mul_add, add_add_add_comm]
          map_smul' := fun r x => by
            dsimp only [RingHom.id_apply]
            rw [map_smul, TensorProduct.tmul_smul, TensorProduct.tmul_smul, mul_smul_comm, smul_add] }
      map_add' := fun s₁ s₂ => by
        ext x
        change (s₁ + s₂) ⊗ₜ[R] koszulDiff φ x + tateDer δ (s₁ + s₂) * (1 ⊗ₜ[R] x) =
          (s₁ ⊗ₜ[R] koszulDiff φ x + tateDer δ s₁ * (1 ⊗ₜ[R] x)) +
          (s₂ ⊗ₜ[R] koszulDiff φ x + tateDer δ s₂ * (1 ⊗ₜ[R] x))
        rw [map_add, TensorProduct.add_tmul, add_mul, add_add_add_comm]
      map_smul' := fun r s => by
        ext x
        change (r • s) ⊗ₜ[R] koszulDiff φ x + tateDer δ (r • s) * (1 ⊗ₜ[R] x) =
          r • (s ⊗ₜ[R] koszulDiff φ x + tateDer δ s * (1 ⊗ₜ[R] x))
        rw [map_smul, smul_add, smul_mul_assoc, TensorProduct.smul_tmul'] }

/-- Augmentation `ε : KT₂(R, M, V) →ₗ[R] R` sending `M` and `V` to `0`. -/
noncomputable def ktAug (R M V : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] : KTAlg R M V →ₗ[R] R :=
  let augS : SymmetricAlgebra R V →ₐ[R] R := SymmetricAlgebra.lift (0 : V →ₗ[R] R)
  let augE : ExteriorAlgebra R M →ₐ[R] R := ExteriorAlgebra.lift R ⟨0, fun _ => by simp⟩
  TensorProduct.lift
    { toFun := fun s => augS s • augE.toLinearMap
      map_add' := fun s₁ s₂ => by
        ext x
        dsimp only [LinearMap.add_apply, LinearMap.smul_apply]
        rw [map_add, add_smul]
      map_smul' := fun r s => by
        ext x
        dsimp only [LinearMap.smul_apply, RingHom.id_apply]
        rw [map_smul, smul_assoc] }

/-- Canonical projection `KT₂(R, M, V) →ₗ[R] M` onto degree-1 indecomposables. -/
noncomputable def ktIndecM (R M V : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] : KTAlg R M V →ₗ[R] M :=
  letI : Module Rᵐᵒᵖ M :=
    { smul := fun r m => r.unop • m
      one_smul := fun m => one_smul R m
      mul_smul := fun r s m => by
        change (s.unop * r.unop) • m = r.unop • (s.unop • m)
        rw [mul_comm, mul_smul]
      smul_zero := fun r => smul_zero r.unop
      smul_add := fun r x y => smul_add r.unop x y
      add_smul := fun r s m => add_smul r.unop s.unop m
      zero_smul := fun m => zero_smul R m }
  haveI : IsCentralScalar R M := ⟨fun _ _ => rfl⟩
  let augS : SymmetricAlgebra R V →ₐ[R] R := SymmetricAlgebra.lift (0 : V →ₗ[R] R)
  let projE : ExteriorAlgebra R M →ₐ[R] TrivSqZeroExt R M :=
    ExteriorAlgebra.lift R
      ⟨{ toFun := TrivSqZeroExt.inr
         map_add' := fun m₁ m₂ => TrivSqZeroExt.inr_add R m₁ m₂
         map_smul' := fun r m => TrivSqZeroExt.inr_smul R r m },
       fun m => TrivSqZeroExt.inr_mul_inr R m m⟩
  let toM : ExteriorAlgebra R M →ₗ[R] M :=
    (TrivSqZeroExt.sndHom R M).comp projE.toLinearMap
  TensorProduct.lift
    { toFun := fun s => augS s • toM
      map_add' := fun s₁ s₂ => by
        ext x
        dsimp only [LinearMap.add_apply, LinearMap.smul_apply]
        rw [map_add, add_smul]
      map_smul' := fun r s => by
        ext x
        dsimp only [LinearMap.smul_apply, RingHom.id_apply]
        rw [map_smul, smul_assoc] }

/-- Canonical projection `KT₂(R, M, V) →ₗ[R] V` onto degree-2 indecomposables. -/
noncomputable def ktIndecV (R M V : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] : KTAlg R M V →ₗ[R] V :=
  letI : Module Rᵐᵒᵖ V :=
    { smul := fun r v => r.unop • v
      one_smul := fun v => one_smul R v
      mul_smul := fun r s v => by
        change (s.unop * r.unop) • v = r.unop • (s.unop • v)
        rw [mul_comm, mul_smul]
      smul_zero := fun r => smul_zero r.unop
      smul_add := fun r x y => smul_add r.unop x y
      add_smul := fun r s v => add_smul r.unop s.unop v
      zero_smul := fun v => zero_smul R v }
  haveI : IsCentralScalar R V := ⟨fun _ _ => rfl⟩
  let augE : ExteriorAlgebra R M →ₐ[R] R := ExteriorAlgebra.lift R ⟨0, fun _ => by simp⟩
  let projS : SymmetricAlgebra R V →ₐ[R] TrivSqZeroExt R V :=
    SymmetricAlgebra.lift
      { toFun := TrivSqZeroExt.inr
        map_add' := fun v₁ v₂ => TrivSqZeroExt.inr_add R v₁ v₂
        map_smul' := fun r v => TrivSqZeroExt.inr_smul R r v }
  let toV : SymmetricAlgebra R V →ₗ[R] V :=
    (TrivSqZeroExt.sndHom R V).comp projS.toLinearMap
  TensorProduct.lift
    { toFun := fun s =>
        { toFun := fun x => augE x • toV s
          map_add' := fun x₁ x₂ => by rw [map_add, add_smul]
          map_smul' := fun r x => by
            dsimp only [RingHom.id_apply]
            rw [map_smul, smul_assoc] }
      map_add' := fun s₁ s₂ => by
        ext x
        change augE x • toV (s₁ + s₂) = augE x • toV s₁ + augE x • toV s₂
        rw [map_add, smul_add]
      map_smul' := fun r s => by
        ext x
        change augE x • toV (r • s) = r • (augE x • toV s)
        rw [map_smul, smul_comm] }

theorem main :
    -- Part 1: Coordinate-free Koszul CDGA `(⋀_R M, d_φ)`: graded Leibniz rule, `d_φ² = 0`,
    -- degree-1 evaluation, and functoriality (coordinate independence).
    ((∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (φ : M →ₗ[R] R)
        (a b : ExteriorAlgebra R M) (m : M),
        koszulDiff φ (ExteriorAlgebra.ι R m) = algebraMap R (ExteriorAlgebra R M) (φ m) ∧
        koszulDiff φ (a * b) =
          koszulDiff φ a * b + parityAut R M a * koszulDiff φ b ∧
        koszulDiff φ (koszulDiff φ a) = 0) ∧
     (∀ (R M N : Type) [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
        (φ : M →ₗ[R] R) (ψ : N →ₗ[R] R) (f : M →ₗ[R] N),
        ψ.comp f = φ →
        ∀ a : ExteriorAlgebra R M,
          koszulDiff ψ (extMap f a) = extMap f (koszulDiff φ a))) ∧
    -- Part 2: Coordinate-free Step-2 Koszul–Tate CDGA `KT₂ = Sym_R(V) ⊗[R] ⋀_R M`:
    -- generator formulas, graded Leibniz rule, nilpotency `D² = 0` when `φ ∘ δ = 0`,
    -- and coordinate-free functoriality for arbitrary `(f, g)`.
    ((∀ (R M V : Type) [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
        (φ : M →ₗ[R] R) (δ : V →ₗ[R] M),
        φ.comp δ = 0 →
        (∀ m : M, ktDiff φ δ ((1 : SymmetricAlgebra R V) ⊗ₜ[R] ExteriorAlgebra.ι R m) =
          algebraMap R (KTAlg R M V) (φ m)) ∧
        (∀ v : V, ktDiff φ δ (SymmetricAlgebra.ι R V v ⊗ₜ[R] (1 : ExteriorAlgebra R M)) =
          (1 : SymmetricAlgebra R V) ⊗ₜ[R] ExteriorAlgebra.ι R (δ v)) ∧
        (∀ a b : KTAlg R M V,
          ktDiff φ δ (a * b) = ktDiff φ δ a * b + ktParity R M V a * ktDiff φ δ b) ∧
        (∀ a : KTAlg R M V, ktDiff φ δ (ktDiff φ δ a) = 0)) ∧
     (∀ (R M N V W : Type) [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
        [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
        (φ : M →ₗ[R] R) (ψ : N →ₗ[R] R) (δ : V →ₗ[R] M) (δ' : W →ₗ[R] N)
        (f : M →ₗ[R] N) (g : V →ₗ[R] W),
        ψ.comp f = φ → f.comp δ = δ'.comp g →
        ∀ a : KTAlg R M V,
          ktDiff ψ δ' (TensorProduct.map (symMap g).toLinearMap (extMap f).toLinearMap a) =
            TensorProduct.map (symMap g).toLinearMap (extMap f).toLinearMap (ktDiff φ δ a))) ∧
    -- Part 3: Canonical basis-free cycle-killing without choosing cocycles:
    -- setting `V = ker φ` kills every 1-cycle `m ∈ ker φ` in `KT₂(M, φ, ker φ, subtype)`.
    (∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (φ : M →ₗ[R] R)
        (m : M), φ m = 0 →
        ∃ y : KTAlg R M (LinearMap.ker φ),
          ktDiff φ (LinearMap.ker φ).subtype y =
            (1 : SymmetricAlgebra R (LinearMap.ker φ)) ⊗ₜ[R] ExteriorAlgebra.ι R m) ∧
    -- Part 4: Canonical splitting of the module of indecomposables `I_aug / I_aug² ≅ M ⊕ V`:
    -- `ktIndecM` and `ktIndecV` vanish on `R · 1` and on `I_aug²`, and split `M ⊕ V` on generators.
    (∀ (R M V : Type) [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
        (m : M) (v : V) (a b : KTAlg R M V),
        ktAug R M V (1 : KTAlg R M V) = 1 ∧
        ktAug R M V ((1 : SymmetricAlgebra R V) ⊗ₜ[R] ExteriorAlgebra.ι R m) = 0 ∧
        ktAug R M V (SymmetricAlgebra.ι R V v ⊗ₜ[R] (1 : ExteriorAlgebra R M)) = 0 ∧
        ktIndecM R M V ((1 : SymmetricAlgebra R V) ⊗ₜ[R] ExteriorAlgebra.ι R m) = m ∧
        ktIndecM R M V (SymmetricAlgebra.ι R V v ⊗ₜ[R] (1 : ExteriorAlgebra R M)) = 0 ∧
        ktIndecV R M V ((1 : SymmetricAlgebra R V) ⊗ₜ[R] ExteriorAlgebra.ι R m) = 0 ∧
        ktIndecV R M V (SymmetricAlgebra.ι R V v ⊗ₜ[R] (1 : ExteriorAlgebra R M)) = v ∧
        (ktAug R M V a = 0 → ktAug R M V b = 0 →
          ktIndecM R M V (a * b) = 0 ∧ ktIndecV R M V (a * b) = 0)) := by
  sorry

end OMA.S_mo_130337
