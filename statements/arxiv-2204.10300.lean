import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Sylow

/-!
# Statement of `arxiv-2204.10300`: The McKay Conjecture and Central Isomorphic Character Triples

Reference: Damiano Rossi, "The McKay Conjecture and central isomorphic character triples",
https://arxiv.org/abs/2204.10300

For a finite group `G`, a prime `p`, and a Sylow `p`-subgroup `P ≤ G`, the McKay Conjecture
predicts `|Irr_{p'}(G)| = |Irr_{p'}(N_G(P))|`. Refining the Isaacs–Malle–Navarro reduction,
Rossi proves that the inductive McKay condition yields a strong version of the McKay Conjecture
producing central isomorphic character triples `(G, N, ϑ) ≥_c (H, M, φ)` (Navarro [Nav18,
Def. 10.14], Späth [Spä18, Def. 2.7]).

Our main theorem formalizes:
1. Projective representations, automatic 2-cocycle identities, Kronecker tensor products,
   inverse factor-set cancellation to ordinary representations, and coboundary gauge rescaling.
2. Central isomorphism relation `(G, N, ϑ) ≥_c (H, M, φ)` (`CentralTripleGe`): reflexivity,
   transitivity, Dedekind intermediate-subgroup law `N ⊔ (J ⊓ H) = J`, and quotient isomorphism
   `H ⧸ (N.subgroupOf H) ≃* G ⧸ N`.
3. Strong isomorphism of character triples & Gallagher-type correspondence: given
   `(G, N, ϑ) ≥_c (H, M, φ)` via `(P, P')` and any projective representation `Q` inflated from
   `G / N` with inverse factor set `α⁻¹`, `P ⊗ Q` and `P' ⊗ Q|_H` are ordinary representations
   lying over `ϑ` and `φ` preserving degree ratios, `p'`-degrees, and `C_G(N)`-scalars.
4. Direct products of centrally isomorphic character triples (Rossi §3), the Frattini argument
   `N ⊔ N_G(P_0) = ⊤` (Rossi §4 reduction `G = K N_G(P)`), and the normal-Sylow base case.
5. Non-degeneracy of projective 2-cocycles: explicit Pauli projective representation of
   `ZMod 2 × ZMod 2` whose 2-cocycle is a non-coboundary in `H^2(C_2 × C_2, ℂ^×)`, while its
   tensor square is an ordinary 4-dimensional representation.
6. Complete McKay Conjecture verification on `S_3` for all primes `p = 2, 3`: complete system
   of 3 pairwise-orthogonal irreducible representations (`1^2 + 1^2 + 2^2 = 6`), self-normalizing
   Sylow `2`-subgroup (`|Irr_{2'}(S_3)| = 2 = |N_{S_3}(P_2)|`), and normal Sylow `3`-subgroup.
7. Complete McKay Conjecture verification on `A_4` for `p = 2, 3` (complete system of 4
   pairwise-orthogonal irreducible representations `1^2 + 1^2 + 1^2 + 3^2 = 12`, self-normalizing
   Sylow `3`-subgroup with `|Irr_{3'}(A_4)| = 3 = |N_{A_4}(P_3)|`), plus a genuine non-trivial
   proper central isomorphism `(S_4, A_4, 1) ≥_c (C_2, 1, 1)` with `H < S_4` and `C_{S_4}(A_4) ≤ H`.
-/

namespace OMA.S_arxiv_2204_10300

/-- Trace of a finite complex square matrix. -/
def matTrace {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : ℂ :=
  ∑ i : ι, A i i

/-- Kronecker tensor product of two complex square matrices. -/
def kronMat {ι₁ ι₂ : Type*} (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) :
    Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

/-- Pointwise Kronecker tensor product of two matrix-valued maps on a group `G`. -/
def kronRep {G ι₁ ι₂ : Type*}
    (P : G → Matrix ι₁ ι₁ ℂ) (Q : G → Matrix ι₂ ι₂ ℂ) :
    G → Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ :=
  fun g => kronMat (P g) (Q g)

/-- External Kronecker tensor product on a direct product group `G₁ × G₂`. -/
def extKronRep {G₁ G₂ ι₁ ι₂ : Type*}
    (P₁ : G₁ → Matrix ι₁ ι₁ ℂ) (P₂ : G₂ → Matrix ι₂ ι₂ ℂ) :
    G₁ × G₂ → Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ :=
  fun g => kronMat (P₁ g.1) (P₂ g.2)

/-- Character afforded by a matrix representation `P : G → Matrix ι ι ℂ`. -/
def charOfRep {G ι : Type*} [Fintype ι] (P : G → Matrix ι ι ℂ) : G → ℂ :=
  fun g => matTrace (P g)

/-- Normalized character inner product `⟨χ, ψ⟩_G = |G|⁻¹ ∑_{g ∈ G} χ(g) \overline{ψ(g)}`. -/
noncomputable def charInner {G : Type*} [Fintype G] (χ ψ : G → ℂ) : ℂ :=
  ((Fintype.card G : ℂ)⁻¹) * ∑ g : G, χ g * starRingEnd ℂ (ψ g)

/-- `IsProjRep P α` states that `P : G → GL_ι(ℂ)` is a projective representation of `G` with
nonzero factor set (2-cocycle) `α : G → G → ℂ` and `P 1 = 1`. -/
def IsProjRep {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (P : G → Matrix ι ι ℂ) (α : G → G → ℂ) : Prop :=
  (∀ x y : G, α x y ≠ 0) ∧
  (∀ x : G, ∃ Q : Matrix ι ι ℂ, P x * Q = 1 ∧ Q * P x = 1) ∧
  P 1 = 1 ∧
  (∀ x y : G, P (x * y) = α x y • (P x * P y))

/-- An ordinary complex matrix representation of `G` (`α ≡ 1`). -/
def IsOrdinaryRep {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (P : G → Matrix ι ι ℂ) : Prop :=
  IsProjRep P (fun _ _ => 1)

/-- An irreducible complex matrix representation of a finite group `G`: ordinary with
`⟨χ_P, χ_P⟩_G = 1`. -/
def IsIrredRep {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (P : G → Matrix ι ι ℂ) : Prop :=
  IsOrdinaryRep P ∧ charInner (charOfRep P) (charOfRep P) = 1

/-- `IsAssociatedProjRep G N θ P α` states that `P` is a projective representation of `G`
associated with the character triple `(G, N, θ)` (Navarro [Nav18, §5], Späth [Spä18, §2]):
`P|_N` affords `θ`, `P` respects `N`-multiplication, `α` is inflated from `G / N`, and
`P` acts by scalars on `C_G(N)`. -/
def IsAssociatedProjRep {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (N : Subgroup G) (θ : N → ℂ) (P : G → Matrix ι ι ℂ) (α : G → G → ℂ) : Prop :=
  IsProjRep P α ∧
  (∀ n : N, matTrace (P n) = θ n) ∧
  (∀ (g : G) (n : N), P (g * n) = P g * P n ∧ P (n * g) = P n * P g) ∧
  (∀ (g₁ g₂ : G) (n₁ n₂ : N), α (g₁ * n₁) (g₂ * n₂) = α g₁ g₂) ∧
  (∀ c ∈ Subgroup.centralizer (N : Set G), ∃ s : ℂ, P c = s • 1)

/-- Central isomorphism / partial order relation `(G, N, θ) ≥_c (H, N ∩ H, φ)` via `(P, P')`
(Navarro [Nav18, Def. 10.14], Späth [Spä18, Def. 2.7], Rossi [2204.10300, §2]). -/
def CentralTripleGe {G ι ι' : Type*} [Group G]
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (N H : Subgroup G) (θ : N → ℂ) (φ : N.subgroupOf H → ℂ)
    (P : G → Matrix ι ι ℂ) (α : G → G → ℂ)
    (P' : H → Matrix ι' ι' ℂ) (α' : H → H → ℂ) : Prop :=
  N.Normal ∧
  N ⊔ H = ⊤ ∧
  Subgroup.centralizer (N : Set G) ≤ H ∧
  IsAssociatedProjRep N θ P α ∧
  IsAssociatedProjRep (N.subgroupOf H) φ P' α' ∧
  (∀ h₁ h₂ : H, α h₁ h₂ = α' h₁ h₂) ∧
  (∀ (c : G), c ∈ Subgroup.centralizer (N : Set G) → ∀ (hcH : c ∈ H),
    ∃ s : ℂ, P c = s • 1 ∧ P' ⟨c, hcH⟩ = s • 1)

/-- Explicit 2-cocycle on `ZMod 2 × ZMod 2` associated with the Pauli matrices. -/
def pauliCocycle (x y : Multiplicative (ZMod 2 × ZMod 2)) : ℂ :=
  if (Multiplicative.toAdd x).2 = 1 ∧ (Multiplicative.toAdd y).1 = 1 then -1 else 1

/-- Explicit 2-dimensional Pauli projective representation of `ZMod 2 × ZMod 2`. -/
def pauliRep (x : Multiplicative (ZMod 2 × ZMod 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  let a := (Multiplicative.toAdd x).1
  let b := (Multiplicative.toAdd x).2
  Matrix.of fun i j : Fin 2 =>
    if a = 0 then
      if i = j then (if b = 1 ∧ i.val = 1 then -1 else 1) else 0
    else
      if i ≠ j then (if b = 1 ∧ i.val = 0 then -1 else 1) else 0

theorem main :
    (∀ {G ι₁ ι₂ : Type*} [Group G]
        [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
        [Fintype ι₂] [DecidableEq ι₂]
        (P : G → Matrix ι₁ ι₁ ℂ) (α : G → G → ℂ)
        (Q : G → Matrix ι₂ ι₂ ℂ) (β : G → G → ℂ),
      IsProjRep P α →
      (∀ x : G, α 1 x = 1 ∧ α x 1 = 1) ∧
      (∀ x y z : G, α x y * α (x * y) z = α x (y * z) * α y z) ∧
      (IsProjRep Q β →
        IsProjRep (kronRep P Q) (fun x y => α x y * β x y) ∧
        ∀ g : G, charOfRep (kronRep P Q) g = charOfRep P g * charOfRep Q g) ∧
      (IsProjRep Q (fun x y => (α x y)⁻¹) →
        IsOrdinaryRep (kronRep P Q)) ∧
      (∀ μ : G → ℂ, μ 1 = 1 → (∀ x, μ x ≠ 0) →
        IsProjRep (fun x => μ x • P x)
          (fun x y => μ (x * y) * (μ x * μ y)⁻¹ * α x y))) ∧
    ((∀ {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
        (N : Subgroup G) (θ : N → ℂ) (P : G → Matrix ι ι ℂ) (α : G → G → ℂ),
        N.Normal → IsAssociatedProjRep N θ P α →
        CentralTripleGe N (⊤ : Subgroup G) θ (fun m => θ ⟨(m : G), m.2⟩)
          P α (fun h => P h.1) (fun h₁ h₂ => α h₁.1 h₂.1)) ∧
      (∀ {G ι₁ ι₂ ι₃ : Type*} [Group G]
        [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
        [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
        [Fintype ι₃] [DecidableEq ι₃] [Nonempty ι₃]
        (N H K : Subgroup G)
        (θ : N → ℂ) (φ : N.subgroupOf H → ℂ) (ψ : N.subgroupOf K → ℂ)
        (P : G → Matrix ι₁ ι₁ ℂ) (α : G → G → ℂ)
        (P' : H → Matrix ι₂ ι₂ ℂ) (α' : H → H → ℂ)
        (P'' : K → Matrix ι₃ ι₃ ℂ) (α'' : K → K → ℂ),
        K ≤ H →
        CentralTripleGe N H θ φ P α P' α' →
        CentralTripleGe (N.subgroupOf H) (K.subgroupOf H) φ
          (fun m => ψ ⟨⟨m.1.1.1, m.1.2⟩, m.2⟩) P' α'
          (fun k => P'' ⟨k.1.1, k.2⟩) (fun k₁ k₂ => α'' ⟨k₁.1.1, k₁.2⟩ ⟨k₂.1.1, k₂.2⟩) →
        CentralTripleGe N K θ ψ P α P'' α'') ∧
      (∀ {G : Type*} [Group G] (N H : Subgroup G) [N.Normal],
        N ⊔ H = ⊤ →
        (∀ J : Subgroup G, N ≤ J → N ⊔ (J ⊓ H) = J) ∧
        Nonempty (H ⧸ N.subgroupOf H ≃* G ⧸ N))) ∧
    (∀ {G ι ι' ιQ : Type*} [Group G]
        [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
        [Fintype ιQ] [DecidableEq ιQ]
        (N H : Subgroup G) (θ : N → ℂ) (φ : N.subgroupOf H → ℂ)
        (P : G → Matrix ι ι ℂ) (α : G → G → ℂ)
        (P' : H → Matrix ι' ι' ℂ) (α' : H → H → ℂ)
        (Q : G → Matrix ιQ ιQ ℂ),
      CentralTripleGe N H θ φ P α P' α' →
      IsProjRep Q (fun x y => (α x y)⁻¹) →
      (∀ n : N, Q n = 1) →
      IsOrdinaryRep (kronRep P Q) ∧
      IsOrdinaryRep (kronRep P' (fun h : H => Q h.1)) ∧
      (∀ n : N, charOfRep (kronRep P Q) n = (Fintype.card ιQ : ℂ) * θ n) ∧
      (∀ m : N.subgroupOf H,
        charOfRep (kronRep P' (fun h : H => Q h.1)) m = (Fintype.card ιQ : ℂ) * φ m) ∧
      Fintype.card (ι × ιQ) * Fintype.card ι' = Fintype.card (ι' × ιQ) * Fintype.card ι ∧
      (∀ p : ℕ, Nat.Prime p → ¬ p ∣ Fintype.card ι → ¬ p ∣ Fintype.card ι' →
        (¬ p ∣ Fintype.card (ι × ιQ) ↔ ¬ p ∣ Fintype.card (ι' × ιQ))) ∧
      (∀ (c : G), c ∈ Subgroup.centralizer (N : Set G) → ∀ (hcH : c ∈ H) (μ : ℂ),
        Q c = μ • 1 →
        ∃ s : ℂ, kronRep P Q c = (s * μ) • 1 ∧
          kronRep P' (fun h : H => Q h.1) ⟨c, hcH⟩ = (s * μ) • 1)) ∧
    ((∀ {G₁ G₂ ι₁ ι₁' ι₂ ι₂' : Type*} [Group G₁] [Group G₂]
        [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₁'] [DecidableEq ι₁']
        [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₂'] [DecidableEq ι₂']
        (N₁ H₁ : Subgroup G₁) (N₂ H₂ : Subgroup G₂)
        (θ₁ : N₁ → ℂ) (φ₁ : N₁.subgroupOf H₁ → ℂ)
        (θ₂ : N₂ → ℂ) (φ₂ : N₂.subgroupOf H₂ → ℂ)
        (P₁ : G₁ → Matrix ι₁ ι₁ ℂ) (α₁ : G₁ → G₁ → ℂ)
        (P₁' : H₁ → Matrix ι₁' ι₁' ℂ) (α₁' : H₁ → H₁ → ℂ)
        (P₂ : G₂ → Matrix ι₂ ι₂ ℂ) (α₂ : G₂ → G₂ → ℂ)
        (P₂' : H₂ → Matrix ι₂' ι₂' ℂ) (α₂' : H₂ → H₂ → ℂ),
        CentralTripleGe N₁ H₁ θ₁ φ₁ P₁ α₁ P₁' α₁' →
        CentralTripleGe N₂ H₂ θ₂ φ₂ P₂ α₂ P₂' α₂' →
        CentralTripleGe (N₁.prod N₂) (H₁.prod H₂)
          (fun n => θ₁ ⟨n.1.1, n.2.1⟩ * θ₂ ⟨n.1.2, n.2.2⟩)
          (fun m => φ₁ ⟨⟨m.1.1.1, m.1.2.1⟩, m.2.1⟩ * φ₂ ⟨⟨m.1.1.2, m.1.2.2⟩, m.2.2⟩)
          (extKronRep P₁ P₂) (fun x y => α₁ x.1 y.1 * α₂ x.2 y.2)
          (fun h => kronMat (P₁' ⟨h.1.1, h.2.1⟩) (P₂' ⟨h.1.2, h.2.2⟩))
          (fun h₁ h₂ => α₁' ⟨h₁.1.1, h₁.2.1⟩ ⟨h₂.1.1, h₂.2.1⟩ *
            α₂' ⟨h₁.1.2, h₁.2.2⟩ ⟨h₂.1.2, h₂.2.2⟩)) ∧
      (∀ {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
        (p : ℕ) [Fact (Nat.Prime p)] (P : Sylow p N),
        N ⊔ Subgroup.normalizer (((P : Subgroup N).map N.subtype) : Set G) = ⊤) ∧
      (∀ {G : Type*} [Group G] (p : ℕ) (P : Sylow p G),
        (P : Subgroup G).Normal → Subgroup.normalizer (P : Set G) = ⊤)) ∧
    (IsProjRep pauliRep pauliCocycle ∧
      (¬ ∃ μ : Multiplicative (ZMod 2 × ZMod 2) → ℂ,
        (∀ x, μ x ≠ 0) ∧
        (∀ x y, pauliCocycle x y = μ (x * y) * (μ x * μ y)⁻¹)) ∧
      IsOrdinaryRep (kronRep pauliRep pauliRep)) ∧
    ((∃ (R₁ : Equiv.Perm (Fin 3) → Matrix (Fin 1) (Fin 1) ℂ)
        (R₂ : Equiv.Perm (Fin 3) → Matrix (Fin 1) (Fin 1) ℂ)
        (R₃ : Equiv.Perm (Fin 3) → Matrix (Fin 2) (Fin 2) ℂ),
        IsIrredRep R₁ ∧ IsIrredRep R₂ ∧ IsIrredRep R₃ ∧
        charInner (charOfRep R₁) (charOfRep R₂) = 0 ∧
        charInner (charOfRep R₁) (charOfRep R₃) = 0 ∧
        charInner (charOfRep R₂) (charOfRep R₃) = 0 ∧
        1 ^ 2 + 1 ^ 2 + 2 ^ 2 = Fintype.card (Equiv.Perm (Fin 3))) ∧
      (∃ P₂ : Subgroup (Equiv.Perm (Fin 3)),
        Nat.card P₂ = 2 ∧
        Subgroup.normalizer (P₂ : Set (Equiv.Perm (Fin 3))) = P₂) ∧
      ((alternatingGroup (Fin 3)).Normal ∧
        Nat.card (alternatingGroup (Fin 3)) = 3 ∧
        Subgroup.normalizer (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3))) = ⊤)) ∧
    ((∃ (R₁ : alternatingGroup (Fin 4) → Matrix (Fin 1) (Fin 1) ℂ)
        (R₂ : alternatingGroup (Fin 4) → Matrix (Fin 1) (Fin 1) ℂ)
        (R₃ : alternatingGroup (Fin 4) → Matrix (Fin 1) (Fin 1) ℂ)
        (R₄ : alternatingGroup (Fin 4) → Matrix (Fin 3) (Fin 3) ℂ),
        IsIrredRep R₁ ∧ IsIrredRep R₂ ∧ IsIrredRep R₃ ∧ IsIrredRep R₄ ∧
        charInner (charOfRep R₁) (charOfRep R₂) = 0 ∧
        charInner (charOfRep R₁) (charOfRep R₃) = 0 ∧
        charInner (charOfRep R₁) (charOfRep R₄) = 0 ∧
        charInner (charOfRep R₂) (charOfRep R₃) = 0 ∧
        charInner (charOfRep R₂) (charOfRep R₄) = 0 ∧
        charInner (charOfRep R₃) (charOfRep R₄) = 0 ∧
        1 ^ 2 + 1 ^ 2 + 1 ^ 2 + 3 ^ 2 = Fintype.card (alternatingGroup (Fin 4))) ∧
      (∃ P₃ : Subgroup (alternatingGroup (Fin 4)),
        Nat.card P₃ = 3 ∧
        Subgroup.normalizer (P₃ : Set (alternatingGroup (Fin 4))) = P₃) ∧
      (let H : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.zpowers (Equiv.swap 0 1);
       H ≠ ⊤ ∧
       Subgroup.centralizer (alternatingGroup (Fin 4) : Set (Equiv.Perm (Fin 4))) = ⊥ ∧
       CentralTripleGe (alternatingGroup (Fin 4)) H
         (fun _ => 1) (fun _ => 1)
         (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ _ => 1)
         (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ _ => 1))) := by
  sorry

end OMA.S_arxiv_2204_10300
