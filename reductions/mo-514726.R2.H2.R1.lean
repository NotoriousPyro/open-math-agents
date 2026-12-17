import OMAReductions.R_mo_514726_R2
import Mathlib

/-!
# Two sufficient conditions for lifting a Barrington witness
Credit: @qixingyiguan

Use the single commutator equation of the parent reduction. In H1 the
kernel conjugates the lift onto its entire fibre. In H2 vary the lift
instead and hit the identity under an injective defect map. Both are
proved for arbitrary finite kernels. H3 retains simultaneous failure
of both tests at every lifted solution.
-/

namespace OMA.R_mo_514726_R2_H2_R1
open scoped commutatorElement
open Subgroup OMA.S_mo_514726
open OMA.R_mo_514726_R2 (hasWitness_iff_equation)

/-- A lift with trivial kernel centralizer suffices. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal] (x a b : G),
    x ∉ N → x⁻¹ * ⁅MulAut.conj a x, MulAut.conj b x⁆ ∈ N →
    (∀ u : N, (u : G) * x = x * u → u = 1) → HasWitness G

/-- The nonlinear defect on the fibre can also be used directly. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal] (x a b : G),
    x ∉ N → x⁻¹ * ⁅MulAut.conj a x, MulAut.conj b x⁆ ∈ N →
    Function.Injective (fun u : N => (x * u)⁻¹ *
      ⁅MulAut.conj a (x * u), MulAut.conj b (x * u)⁆) → HasWitness G

/-- Singular case: every lift has a nontrivial kernel centralizer and a
collision of defects, for every choice of conjugators over a solution. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    (¬ Group.IsSolvable G ∧ ∀ K : Subgroup G, K ≠ ⊤ → Group.IsSolvable K) →
    Group.IsPerfect G → ∀ (N : Subgroup G) [N.Normal],
    (N ≠ ⊥ ∧ N ≤ frattini G ∧
      ∀ K : Subgroup G, K ≤ N → K.Normal → K ≠ ⊥ → K = N) →
    ¬ N ≤ center G → HasWitness (G ⧸ N) →
    (∀ x a b : G, x ∉ N → x⁻¹ * ⁅MulAut.conj a x, MulAut.conj b x⁆ ∈ N →
      (∃ u : N, (u : G) * x = x * u ∧ u ≠ 1) ∧
      ∃ u v : N, u ≠ v ∧
        (x * u)⁻¹ * ⁅MulAut.conj a (x * u), MulAut.conj b (x * u)⁆ =
        (x * v)⁻¹ * ⁅MulAut.conj a (x * v), MulAut.conj b (x * v)⁆) →
    HasWitness G

theorem regular_conjugation : H1 := by
  intro G _ _ N _ x a b hx h hz
  let y := ⁅MulAut.conj a x, MulAut.conj b x⁆
  let q := QuotientGroup.mk' N
  have ker (z : G) : q z = 1 ↔ z ∈ N := QuotientGroup.eq_one_iff z
  have into (u : N) : x⁻¹ * (u * x * (u : G)⁻¹) ∈ N := by
    apply (ker _).mp
    simp only [map_mul, map_inv, (ker _).mpr u.property]
    group
  let f : N → N := fun u => ⟨_, into u⟩
  have inj : Function.Injective f := by
    intro u v e
    have he : (u : G) * x * (u : G)⁻¹ = (v : G) * x * (v : G)⁻¹ :=
      mul_left_cancel (show x⁻¹ * (u * x * (u : G)⁻¹) = x⁻¹ * (v * x * (v : G)⁻¹)
        from congrArg Subtype.val e)
    apply eq_of_inv_mul_eq_one
    apply hz
    change (u : G)⁻¹ * v * x = x * ((u : G)⁻¹ * v)
    calc
      _ = (u : G)⁻¹ * ((v : G) * x * (v : G)⁻¹) * v := by group
      _ = _ := by rw [← he]; group
  obtain ⟨u, hu⟩ := Finite.surjective_of_injective inj (⟨x⁻¹ * y, h⟩ : N)
  have ey : (u : G) * x * (u : G)⁻¹ = y :=
    mul_left_cancel (show x⁻¹ * (u * x * (u : G)⁻¹) = x⁻¹ * y from congrArg Subtype.val hu)
  apply hasWitness_iff_equation.mpr
  refine ⟨y, a * (u : G)⁻¹, b * (u : G)⁻¹, ?_, ?_⟩
  · intro h1
    have ex : x = 1 := by
      calc
        x = (u : G)⁻¹ * ((u : G) * x * (u : G)⁻¹) * u := by group
        _ = 1 := by rw [ey, h1]; group
    exact hx (ex.symm ▸ N.one_mem)
  · have e (t : G) : MulAut.conj (t * (u : G)⁻¹) y = MulAut.conj t x := by
      rw [← ey]
      simp only [MulAut.conj_apply]
      group
    rw [e, e] <;> rfl

theorem regular_defect : H2 := by
  intro G _ _ N _ x a b hx h inj
  let q := QuotientGroup.mk' N
  have ker (z : G) : q z = 1 ↔ z ∈ N := QuotientGroup.eq_one_iff z
  let D (z : G) := z⁻¹ * ⁅MulAut.conj a z, MulAut.conj b z⁆
  have into (u : N) : D (x * u) ∈ N := by
    apply (ker _).mp
    have h' : q (D x) = 1 := (ker _).mpr h
    simpa only [D, commutatorElement_def, MulAut.conj_apply, map_mul, map_inv,
      (ker _).mpr u.property, mul_one] using h'
  let f : N → N := fun u => ⟨_, into u⟩
  have fi : Function.Injective f := fun _ _ he => inj (congrArg Subtype.val he)
  obtain ⟨u, hu⟩ := Finite.surjective_of_injective fi 1
  apply hasWitness_iff_equation.mpr
  refine ⟨x * u, a, b, ?_, ?_⟩
  · intro he
    apply hx
    rw [show x = (u : G)⁻¹ by calc
          x = x * u * (u : G)⁻¹ := by group
          _ = _ := by rw [he, one_mul]]
    exact N.inv_mem u.property
  · exact (eq_of_inv_mul_eq_one (show D (x * u) = 1 from congrArg Subtype.val hu)).symm

theorem main : H1 → H2 → H3 → OMA.R_mo_514726_R2.H2 := by
  intro h1 h2 h3 G _ _ minimal perfect N _ hn nc w
  by_contra no
  apply no
  apply h3 G minimal perfect N hn nc w
  intro x a b hx h
  constructor
  · by_contra! central
    exact no (h1 G N x a b hx h central)
  · by_contra! same
    apply no
    apply h2 G N x a b hx h
    intro u v he
    by_contra ne
    exact same u v ne he

end OMA.R_mo_514726_R2_H2_R1
