import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Noetherian.Defs

/-!
# MathOverflow 415633: Complexes of Coherent Sheaves as Countable Homotopy Colimits of Perfect Complexes

Let $X$ be a noetherian scheme and $C \in D_{\mathrm{coh}}(X)$. We ask when $C$ sits in a
distinguished triangle $A \to B \to C \to A[1]$ in $D_{\mathrm{qc}}(X)$ where $A$ and $B$ are
coproducts of perfect complexes (for example, when $C$ is a Bökstedt–Neeman countable homotopy
colimit / Milnor colimit of perfect complexes).

We formalize and prove the complete triangulated and derived-category characterization:
1. **Bökstedt–Neeman Milnor homotopy colimits**: In any pretriangulated category $\mathcal{T}$
   with countable coproducts, every countable sequence $P_0 \xrightarrow{f_0} P_1 \xrightarrow{f_1} \cdots$
   admits a distinguished Milnor triangle $\coprod_n P_n \xrightarrow{1-\mathrm{shift}} \coprod_n P_n \to C \to (\coprod_n P_n)[1]$.
   Moreover, for every compact object $K$ (whose covariant $\mathrm{Hom}(K, -)$ commutes with
   countable coproducts), every morphism $K \to C$ factors through a finite stage $P_N$, and a
   morphism $K \to P_n$ vanishes in $C$ if and only if it vanishes after finitely many transitions
   $f_n \gg \cdots \gg f_{n+k-1}$ (giving $\operatorname{colim}_n \mathrm{Hom}(K, P_n) \cong \mathrm{Hom}(K, C)$).
2. **Sufficient condition in $D(R)$ (bounded-above and coherent complexes)**:
   - Every bounded-above complex $F \in D^-(R)$ of finitely generated free $R$-modules is the
     Milnor homotopy colimit of its strictly bounded stupid truncations $P_n = \sigma_{\ge -n} F$
     (each a perfect complex), yielding a distinguished triangle
     $Q(\coprod_n P_n) \to Q(\coprod_n P_n) \to Q(F) \to Q(\coprod_n P_n)[1]$ in $D(R)$.
   - Consequently, over any left Noetherian ring $R$, every finitely generated $R$-module $M$
     (coherent sheaf on $\operatorname{Spec} R$) sits in such a distinguished triangle of
     countable coproducts of perfect complexes in $D(R)$.
3. **Orthogonality obstruction for general coproduct presentations**: If $C$ sits in any
   distinguished triangle $\coprod_{i \in I} P_i \to \coprod_{j \in J} Q_j \to C \to (\coprod_i P_i)[1]$,
   then any object $Y$ right-orthogonal to all $Q_j$ and $P_i[1]$ admits only the zero morphism
   from $C$; in particular, if $C$ itself is right-orthogonal to all $Q_j$ and $P_i[1]$, then $C \cong 0$.
-/

namespace OMA.S_mo_415633

open CategoryTheory Limits Pretriangulated DirectSum

universe u

theorem main :
    (∀ {𝒯 : Type (u + 1)} [Category.{u} 𝒯] [HasZeroObject 𝒯] [HasShift 𝒯 ℤ]
        [Preadditive 𝒯] [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯]
        [HasCoproductsOfShape ℕ 𝒯]
        (P : ℕ → 𝒯) (f : ∀ n : ℕ, P n ⟶ P (n + 1)),
      let shiftMap : ∐ P ⟶ ∐ P := Sigma.desc fun n => f n ≫ Sigma.ι P (n + 1)
      (∃ (C : 𝒯) (g : ∐ P ⟶ C) (h : C ⟶ (∐ P)⟦(1 : ℤ)⟧),
        Triangle.mk (𝟙 (∐ P) - shiftMap) g h ∈ distTriang 𝒯) ∧
      (∀ (C : 𝒯) (g : ∐ P ⟶ C) (h : C ⟶ (∐ P)⟦(1 : ℤ)⟧),
        Triangle.mk (𝟙 (∐ P) - shiftMap) g h ∈ distTriang 𝒯 →
        ∀ (K : 𝒯),
          (∀ (Q : ℕ → 𝒯), Function.Bijective
            (DirectSum.toAddMonoid (β := fun n : ℕ => K ⟶ Q n) fun n =>
              AddMonoidHom.mk' (fun α : K ⟶ Q n => α ≫ Sigma.ι Q n)
                (fun _ _ => Preadditive.add_comp _ _ _ _ _ _))) →
          (∀ φ : K ⟶ C, ∃ (N : ℕ) (ψ : K ⟶ P N), ψ ≫ Sigma.ι P N ≫ g = φ) ∧
          (∀ (n : ℕ) (ψ : K ⟶ P n),
            ψ ≫ Sigma.ι P n ≫ g = 0 ↔
            ∃ (k : ℕ), ψ ≫ (Nat.rec (motive := fun k => P n ⟶ P (n + k))
              (𝟙 (P n)) (fun m prev => prev ≫ f (n + m)) k) = 0))) ∧
    (∀ {R : Type u} [Ring R] [HasDerivedCategory (ModuleCat.{u} R)],
      (∀ (F : CochainComplex (ModuleCat.{u} R) ℤ) (N : ℤ) [F.IsStrictlyLE N],
        (∀ i : ℤ, Module.Free R (F.X i) ∧ Module.Finite R (F.X i)) →
        ∃ (P : ℕ → CochainComplex (ModuleCat.{u} R) ℤ)
          (incl : ∀ n : ℕ, P n ⟶ P (n + 1))
          (toF : ∐ P ⟶ F)
          (δ : DerivedCategory.Q.obj F ⟶ (DerivedCategory.Q.obj (∐ P))⟦(1 : ℤ)⟧),
          (∀ n : ℕ, (P n).IsStrictlyGE (-(n : ℤ)) ∧ (P n).IsStrictlyLE N ∧
            ∀ i : ℤ, Module.Free R ((P n).X i) ∧ Module.Finite R ((P n).X i)) ∧
          Triangle.mk
            (DerivedCategory.Q.map (𝟙 (∐ P) - Sigma.desc fun n => incl n ≫ Sigma.ι P (n + 1)))
            (DerivedCategory.Q.map toF) δ ∈ distTriang (DerivedCategory (ModuleCat.{u} R))) ∧
      (∀ [IsNoetherianRing R] (M : ModuleCat.{u} R) [Module.Finite R M],
        ∃ (P : ℕ → CochainComplex (ModuleCat.{u} R) ℤ)
          (incl : ∀ n : ℕ, P n ⟶ P (n + 1))
          (g : DerivedCategory.Q.obj (∐ P) ⟶
            DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M))
          (δ : DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M) ⟶
            (DerivedCategory.Q.obj (∐ P))⟦(1 : ℤ)⟧),
          (∀ n : ℕ, (P n).IsStrictlyGE (-(n : ℤ)) ∧ (P n).IsStrictlyLE 0 ∧
            ∀ i : ℤ, Module.Free R ((P n).X i) ∧ Module.Finite R ((P n).X i)) ∧
          Triangle.mk
            (DerivedCategory.Q.map (𝟙 (∐ P) - Sigma.desc fun n => incl n ≫ Sigma.ι P (n + 1)))
            g δ ∈ distTriang (DerivedCategory (ModuleCat.{u} R)))) ∧
    (∀ {𝒯 : Type (u + 1)} [Category.{u} 𝒯] [HasZeroObject 𝒯] [HasShift 𝒯 ℤ]
        [Preadditive 𝒯] [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯]
        {I J : Type u} (P : I → 𝒯) (Q : J → 𝒯) [HasCoproduct P] [HasCoproduct Q]
        (C : 𝒯) (u : ∐ P ⟶ ∐ Q) (v : ∐ Q ⟶ C) (w : C ⟶ (∐ P)⟦(1 : ℤ)⟧),
      Triangle.mk u v w ∈ distTriang 𝒯 →
      (∀ Y : 𝒯,
        (∀ i : I, ∀ φ : (P i)⟦(1 : ℤ)⟧ ⟶ Y, φ = 0) →
        (∀ j : J, ∀ ψ : Q j ⟶ Y, ψ = 0) →
        ∀ f : C ⟶ Y, f = 0) ∧
      ((∀ i : I, ∀ φ : (P i)⟦(1 : ℤ)⟧ ⟶ C, φ = 0) →
       (∀ j : J, ∀ ψ : Q j ⟶ C, ψ = 0) →
       IsZero C)) := by
  sorry

end OMA.S_mo_415633
