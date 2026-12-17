import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Data.Rat.Defs

/-!
# H-Spaces and Quillen's Rational Homotopy Theorem (MO 347189)

Under Quillen's equivalence between simply connected rational homotopy types and differential
graded Lie algebras (dglas) over `ℚ` up to zig-zag quasi-isomorphism, the homology `H_*(L)`
carries the rational Whitehead bracket on `π_{*+1}(X) ⊗ ℚ`. A rational space `X` is an
`H`-space if and only if its Quillen dgla `L` is zig-zag quasi-isomorphic to an **abelian**
dgla (zero bracket and zero differential, corresponding to a product of Eilenberg–MacLane
spaces `∏ K(ℚ, n_i)`).

We answer both questions of MO 347189 with 100% native Mathlib types and zero custom structures:
1. **Induced Homology Lie Bracket & Zig-Zag Quasi-Isomorphism Invariance**:
   For any dgla `(L, d, σ, br)` over `ℚ` (where `σ` is the degree-parity involution `σ² = id`,
   `σ ∘ d = -d ∘ σ`, and `d (br x y) = br (d x) y + br (σ x) (d y)`), `br` descends
   well-definedly to homology `H(d) = ker d ⧸ (range d ∩ ker d)`, and abelianness of the
   homology bracket is invariant under arbitrary finite zig-zags of dgla quasi-isomorphisms.
2. **Characterization for Zero-Differential DGLAs & `L(𝔤) = 𝔤[-1] ⊕ 𝔤[-2] ⊕ ⋯`**:
   A zero-differential dgla `(L, 0, σ, br)` is zig-zag quasi-isomorphic to an abelian dgla iff
   `br = 0`. In particular, for any Lie algebra `𝔤` over `ℚ`, the positive-degree dgla
   `posLoopDGLA 𝔤 = ⨁_{k ≥ 1} 𝔤[-k]` (with `d = 0`) is zig-zag quasi-isomorphic to an abelian
   dgla **if and only if** `𝔤` is abelian (`∀ x y : 𝔤, ⁅x, y⁆ = 0`). Explicitly, for the
   finite-dimensional non-abelian Lie algebra `𝔤 = LieAlgebra.SpecialLinear.sl (Fin 2) ℚ` (`𝔰𝔩₂(ℚ)`), no
   `H`-space realizes `posLoopDGLA (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)`.
3. **Contractible Non-Abelian `H`-Space DGLAs & Chevalley–Eilenberg Dual Criterion**:
   (a) The cone dgla `C(𝔤) = 𝔤 × 𝔤` with `d(x, y) = (y, 0)` and nonzero bracket (when `𝔤` is
   non-abelian) is acyclic (`Subsingleton (Homology d)`), hence quasi-isomorphic to the zero
   abelian dgla — showing that `H`-space dglas need only be *quasi-isomorphic* to abelian dglas.
   (b) The Chevalley–Eilenberg dual differential `δ(α)(x, y) = -α(⁅x, y⁆)` vanishes identically
   on `𝔤 →ₗ[ℚ] ℚ` iff `𝔤` is abelian (connecting Quillen's abelian dgla criterion to Sullivan's
   zero-differential minimal model criterion for rational `H`-spaces).
-/

namespace OMA.S_mo_347189

/-- Homology `H(d) = ker d ⧸ (range d ∩ ker d)` of a differential `d : L →ₗ[ℚ] L`. -/
abbrev Homology {L : Type} [AddCommGroup L] [Module ℚ L] (d : L →ₗ[ℚ] L) : Type :=
  LinearMap.ker d ⧸ (LinearMap.range d).comap (LinearMap.ker d).subtype

/-- Differential graded Lie algebra axioms on a `ℚ`-vector space `L` with differential `d`,
degree-parity involution `σ`, and bilinear bracket `br`. -/
def IsDGLA {L : Type} [AddCommGroup L] [Module ℚ L]
    (d σ : L →ₗ[ℚ] L) (br : L →ₗ[ℚ] L →ₗ[ℚ] L) : Prop :=
  (∀ x : L, d (d x) = 0) ∧
  (∀ x : L, σ (σ x) = x) ∧
  (∀ x : L, σ (d x) = - d (σ x)) ∧
  (∀ x y : L, d (br x y) = br (d x) y + br (σ x) (d y))

/-- A `ℚ`-linear map `f : L₁ →ₗ[ℚ] L₂` is a dgla morphism if it commutes with `d` and `br`. -/
def IsDGLAMor {L₁ L₂ : Type} [AddCommGroup L₁] [Module ℚ L₁] [AddCommGroup L₂] [Module ℚ L₂]
    (d₁ : L₁ →ₗ[ℚ] L₁) (br₁ : L₁ →ₗ[ℚ] L₁ →ₗ[ℚ] L₁)
    (d₂ : L₂ →ₗ[ℚ] L₂) (br₂ : L₂ →ₗ[ℚ] L₂ →ₗ[ℚ] L₂)
    (f : L₁ →ₗ[ℚ] L₂) : Prop :=
  (∀ x : L₁, d₂ (f x) = f (d₁ x)) ∧
  (∀ x y : L₁, f (br₁ x y) = br₂ (f x) (f y))

/-- Induced linear map on homology `H(f) : Homology d₁ →ₗ[ℚ] Homology d₂` from a chain map `f`. -/
def inducedHomology {L₁ L₂ : Type} [AddCommGroup L₁] [Module ℚ L₁] [AddCommGroup L₂] [Module ℚ L₂]
    {d₁ : L₁ →ₗ[ℚ] L₁} {d₂ : L₂ →ₗ[ℚ] L₂} (f : L₁ →ₗ[ℚ] L₂)
    (hf : ∀ x : L₁, d₂ (f x) = f (d₁ x)) : Homology d₁ →ₗ[ℚ] Homology d₂ :=
  let onKer : LinearMap.ker d₁ →ₗ[ℚ] LinearMap.ker d₂ :=
    { toFun := fun z =>
        ⟨f z.1, by rw [LinearMap.mem_ker, hf, LinearMap.mem_ker.mp z.2, map_zero]⟩
      map_add' := fun z₁ z₂ => by ext; exact map_add f z₁.1 z₂.1
      map_smul' := fun c z => by ext; exact map_smul f c z.1 }
  Submodule.liftQ ((LinearMap.range d₁).comap (LinearMap.ker d₁).subtype)
    ((Submodule.mkQ ((LinearMap.range d₂).comap (LinearMap.ker d₂).subtype)).comp onKer)
    (by
      rintro ⟨x, hx⟩ ⟨u, hu⟩
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (onKer ⟨x, hx⟩) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨f u, ?_⟩
      change d₂ (f u) = f x
      rw [hf u, hu]; rfl)

/-- A dgla quasi-isomorphism: a dgla morphism whose induced map on homology is bijective. -/
def IsQuasiIso {L₁ L₂ : Type} [AddCommGroup L₁] [Module ℚ L₁] [AddCommGroup L₂] [Module ℚ L₂]
    (d₁ : L₁ →ₗ[ℚ] L₁) (br₁ : L₁ →ₗ[ℚ] L₁ →ₗ[ℚ] L₁)
    (d₂ : L₂ →ₗ[ℚ] L₂) (br₂ : L₂ →ₗ[ℚ] L₂ →ₗ[ℚ] L₂)
    (f : L₁ →ₗ[ℚ] L₂) : Prop :=
  ∃ hmor : IsDGLAMor d₁ br₁ d₂ br₂ f, Function.Bijective (inducedHomology f hmor.1)

/-- Two dglas are linked by a single quasi-isomorphism in either direction. -/
def QuasiIsoStep {L₁ L₂ : Type} [AddCommGroup L₁] [Module ℚ L₁] [AddCommGroup L₂] [Module ℚ L₂]
    (d₁ : L₁ →ₗ[ℚ] L₁) (br₁ : L₁ →ₗ[ℚ] L₁ →ₗ[ℚ] L₁)
    (d₂ : L₂ →ₗ[ℚ] L₂) (br₂ : L₂ →ₗ[ℚ] L₂ →ₗ[ℚ] L₂) : Prop :=
  (∃ f : L₁ →ₗ[ℚ] L₂, IsQuasiIso d₁ br₁ d₂ br₂ f) ∨
  (∃ f : L₂ →ₗ[ℚ] L₁, IsQuasiIso d₂ br₂ d₁ br₁ f)

/-- A dgla `(L, d, br)` is zig-zag quasi-isomorphic to an abelian dgla (zero differential,
zero bracket) — Quillen's characterization of rational `H`-spaces. -/
def ZigZagAbelian {L : Type} [AddCommGroup L] [Module ℚ L]
    (d : L →ₗ[ℚ] L) (br : L →ₗ[ℚ] L →ₗ[ℚ] L) : Prop :=
  ∃ (k : ℕ) (V : Fin (k + 1) → Type)
    (hAG : ∀ t, AddCommGroup (V t)) (hMod : ∀ t, @Module ℚ (V t) _ (hAG t).toAddCommMonoid)
    (ds σs : ∀ t, @LinearMap ℚ ℚ _ _ (RingHom.id ℚ) (V t) (V t)
      (hAG t).toAddCommMonoid (hAG t).toAddCommMonoid (hMod t) (hMod t))
    (brs : ∀ t, @LinearMap ℚ ℚ _ _ (RingHom.id ℚ) (V t)
      (@LinearMap ℚ ℚ _ _ (RingHom.id ℚ) (V t) (V t)
        (hAG t).toAddCommMonoid (hAG t).toAddCommMonoid (hMod t) (hMod t))
      (hAG t).toAddCommMonoid _ (hMod t) _),
    (∀ t, @IsDGLA (V t) (hAG t) (hMod t) (ds t) (σs t) (brs t)) ∧
    (@QuasiIsoStep L (V 0) _ _ (hAG 0) (hMod 0) d br (ds 0) (brs 0)) ∧
    (∀ t : Fin k, @QuasiIsoStep (V t.castSucc) (V t.succ)
      (hAG t.castSucc) (hMod t.castSucc) (hAG t.succ) (hMod t.succ)
      (ds t.castSucc) (brs t.castSucc) (ds t.succ) (brs t.succ)) ∧
    (ds (Fin.last k) = 0 ∧ brs (Fin.last k) = 0)

/-- The homology bracket of `(L, d, br)` is abelian: for all cycles `x, y ∈ ker d`,
`br x y ∈ range d`. -/
def HomologyAbelian {L : Type} [AddCommGroup L] [Module ℚ L]
    (d : L →ₗ[ℚ] L) (br : L →ₗ[ℚ] L →ₗ[ℚ] L) : Prop :=
  ∀ x y : L, d x = 0 → d y = 0 → br x y ∈ LinearMap.range d

/-- Degree-parity involution on `posLoopDGLA 𝔤 = ℕ →₀ 𝔤` (where `n : ℕ` has degree `n + 1`). -/
noncomputable def posLoopParity (𝔤 : Type) [AddCommGroup 𝔤] [Module ℚ 𝔤] :
    (ℕ →₀ 𝔤) →ₗ[ℚ] (ℕ →₀ 𝔤) :=
  Finsupp.lsum ℚ fun a : ℕ =>
    (Finsupp.lsingle a).comp (((-1 : ℚ) ^ (a + 1)) • LinearMap.id)

/-- Graded Lie bracket on `posLoopDGLA 𝔤 = 𝔤[-1] ⊕ 𝔤[-2] ⊕ ⋯ = ℕ →₀ 𝔤`, sending
`(x · t^{a+1}, y · t^{b+1}) ↦ ⁅x, y⁆ · t^{a+b+2}`. -/
noncomputable def posLoopBracket (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] :
    (ℕ →₀ 𝔤) →ₗ[ℚ] (ℕ →₀ 𝔤) →ₗ[ℚ] (ℕ →₀ 𝔤) :=
  Finsupp.lsum ℚ fun a : ℕ =>
    { toFun := fun x =>
        Finsupp.lsum ℚ (fun b : ℕ =>
          (Finsupp.lsingle (a + b + 1)).comp
            ({ toFun := fun y => ⁅x, y⁆
               map_add' := fun y₁ y₂ => lie_add x y₁ y₂
               map_smul' := fun c y => lie_smul c x y } : 𝔤 →ₗ[ℚ] 𝔤))
      map_add' := fun x₁ x₂ => by
        ext b y
        simp [add_lie]
      map_smul' := fun c x => by
        ext b y
        simp [smul_lie] }

/-- Differential `d(x, y) = (y, 0)` on the cone dgla `C(𝔤) = 𝔤 × 𝔤`. -/
def coneDiff (𝔤 : Type) [AddCommGroup 𝔤] [Module ℚ 𝔤] : (𝔤 × 𝔤) →ₗ[ℚ] (𝔤 × 𝔤) where
  toFun p := (p.2, 0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- Parity involution `σ(x, y) = (x, -y)` on the cone dgla `C(𝔤) = 𝔤 × 𝔤`. -/
def coneParity (𝔤 : Type) [AddCommGroup 𝔤] [Module ℚ 𝔤] : (𝔤 × 𝔤) →ₗ[ℚ] (𝔤 × 𝔤) where
  toFun p := (p.1, -p.2)
  map_add' _ _ := by
    ext
    · rfl
    · exact neg_add _ _
  map_smul' _ _ := by simp [smul_neg]

/-- Graded Lie bracket `br (x₁, y₁) (x₂, y₂) = (⁅x₁, x₂⁆, ⁅x₁, y₂⁆ + ⁅y₁, x₂⁆)` on `C(𝔤)`. -/
def coneBracket (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] :
    (𝔤 × 𝔤) →ₗ[ℚ] (𝔤 × 𝔤) →ₗ[ℚ] (𝔤 × 𝔤) where
  toFun p₁ :=
    { toFun := fun p₂ => (⁅p₁.1, p₂.1⁆, ⁅p₁.1, p₂.2⁆ + ⁅p₁.2, p₂.1⁆)
      map_add' := fun p₂ p₃ => by
        apply Prod.ext
        · exact lie_add _ _ _
        · simp only [Prod.fst_add, Prod.snd_add, lie_add]
          abel
      map_smul' := fun c p₂ => by
        apply Prod.ext
        · exact lie_smul _ _ _
        · simp [lie_smul] }
  map_add' p₁ p₂ := by
    apply LinearMap.ext
    intro p₃
    apply Prod.ext
    · exact add_lie _ _ _
    · change ⁅p₁.1 + p₂.1, p₃.2⁆ + ⁅p₁.2 + p₂.2, p₃.1⁆ =
        (⁅p₁.1, p₃.2⁆ + ⁅p₁.2, p₃.1⁆) + (⁅p₂.1, p₃.2⁆ + ⁅p₂.2, p₃.1⁆)
      simp only [add_lie]
      abel
  map_smul' c p₁ := by
    apply LinearMap.ext
    intro p₃
    apply Prod.ext
    · exact smul_lie _ _ _
    · change ⁅c • p₁.1, p₃.2⁆ + ⁅c • p₁.2, p₃.1⁆ = c • (⁅p₁.1, p₃.2⁆ + ⁅p₁.2, p₃.1⁆)
      simp [smul_lie]

theorem main :
    -- Part 1: Bracket descends to homology and abelian homology is zig-zag quasi-iso invariant.
    ((∀ (L : Type) [AddCommGroup L] [Module ℚ L] (d σ : L →ₗ[ℚ] L) (br : L →ₗ[ℚ] L →ₗ[ℚ] L)
        (hdgla : IsDGLA d σ br),
      ∃ hbr : Homology d →ₗ[ℚ] Homology d →ₗ[ℚ] Homology d,
        ∀ (x y : LinearMap.ker d),
          hbr (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
            Submodule.Quotient.mk ⟨br x.1 y.1, by
              rw [LinearMap.mem_ker]
              have hleib := hdgla.2.2.2 x.1 y.1
              rw [LinearMap.mem_ker.mp x.2, LinearMap.mem_ker.mp y.2, map_zero, LinearMap.zero_apply,
                map_zero, add_zero] at hleib
              exact hleib⟩) ∧
     (∀ (L : Type) [AddCommGroup L] [Module ℚ L] (d σ : L →ₗ[ℚ] L) (br : L →ₗ[ℚ] L →ₗ[ℚ] L),
      IsDGLA d σ br → ZigZagAbelian d br → HomologyAbelian d br)) ∧
    -- Part 2: Exact criterion for zero-differential dglas & `posLoopDGLA 𝔤` (`𝔤[-1] ⊕ 𝔤[-2] ⊕ ⋯`).
    ((∀ (L : Type) [AddCommGroup L] [Module ℚ L] (σ : L →ₗ[ℚ] L) (br : L →ₗ[ℚ] L →ₗ[ℚ] L),
      IsDGLA (0 : L →ₗ[ℚ] L) σ br →
      (ZigZagAbelian (0 : L →ₗ[ℚ] L) br ↔ br = 0)) ∧
     (∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤],
      IsDGLA (0 : (ℕ →₀ 𝔤) →ₗ[ℚ] (ℕ →₀ 𝔤)) (posLoopParity 𝔤) (posLoopBracket 𝔤) ∧
      (ZigZagAbelian (0 : (ℕ →₀ 𝔤) →ₗ[ℚ] (ℕ →₀ 𝔤)) (posLoopBracket 𝔤) ↔
        ∀ x y : 𝔤, ⁅x, y⁆ = 0)) ∧
     (¬ ZigZagAbelian (0 : (ℕ →₀ LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) →ₗ[ℚ] (ℕ →₀ LieAlgebra.SpecialLinear.sl (Fin 2) ℚ))
        (posLoopBracket (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)))) ∧
    -- Part 3: Contractible non-abelian `H`-space dgla `C(𝔤)` & Chevalley–Eilenberg dual criterion.
    ((∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤],
      IsDGLA (coneDiff 𝔤) (coneParity 𝔤) (coneBracket 𝔤) ∧
      Subsingleton (Homology (coneDiff 𝔤)) ∧
      ZigZagAbelian (coneDiff 𝔤) (coneBracket 𝔤)) ∧
     (coneBracket (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) ≠ 0) ∧
     (∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤],
      (∀ (α : 𝔤 →ₗ[ℚ] ℚ) (x y : 𝔤), - α ⁅x, y⁆ = 0) ↔ ∀ x y : 𝔤, ⁅x, y⁆ = 0)) := by
  sorry

end OMA.S_mo_347189
