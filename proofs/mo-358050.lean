import OMAStatements.S_mo_358050
import Mathlib.Algebra.Central.Matrix
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.TensorProduct.Finite

namespace OMA.P_mo_358050

open scoped TensorProduct MonoidAlgebra
open Subalgebra Module

def C (k R : Type*) [CommRing k] [Ring R] [Algebra k R] : Submodule k R :=
  Submodule.span k {x : R | ∃ a b : R, x = a * b - b * a}

lemma mC {k R : Type*} [CommRing k] [Ring R] [Algebra k R] (a b : R) :
    a * b - b * a ∈ C k R := Submodule.subset_span ⟨a, b, rfl⟩

lemma leSS {k B : Type*} [Field k] [Ring B] [Algebra k B]
    [Module.Finite k B] [IsSemisimpleRing B] :
    finrank k (center k B) ≤ finrank k (B ⧸ C k B) := by
  obtain ⟨n, D, d, _, _, _, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite k B
  let S (i : Fin n) := Matrix (Fin (d i)) (Fin (d i)) (D i)
  let fC : center k B →ₗ[k] Π i, center k (S i) :=
    ⟨⟨fun x i => ⟨e x.1 i, mem_center_iff.mpr fun m => by
        simpa using congrArg (fun z => e z i) (mem_center_iff.mp x.2 (e.symm (Function.update 0 i m)))⟩,
      fun _ _ => funext fun _ => Subtype.ext (by simp)⟩,
      fun _ _ => funext fun _ => Subtype.ext (by simp)⟩
  let gQ : B →ₗ[k] Π i, (S i ⧸ C k (S i)) :=
    LinearMap.pi fun i => (C k (S i)).mkQ.comp ((LinearMap.proj i).comp e.toLinearMap)
  have hgQ : C k B ≤ LinearMap.ker gQ := Submodule.span_le.mpr fun _ ⟨a, b, h⟩ => by
    subst h; funext i; change Submodule.Quotient.mk (e (a * b - b * a) i) = 0
    rw [Submodule.Quotient.mk_eq_zero, map_sub, map_mul, map_mul]; exact mC _ _
  calc finrank k (center k B)
      ≤ finrank k (Π i, center k (S i)) :=
        LinearMap.finrank_le_finrank_of_injective (f := fC) fun x y h =>
          Subtype.ext <| e.injective <| funext fun i => congrArg Subtype.val (congrFun h i)
    _ = ∑ i, finrank k (center k (S i)) := finrank_pi_fintype k
    _ ≤ ∑ i, finrank k (S i ⧸ C k (S i)) := Finset.sum_le_sum fun i _ => by
        have := hd i
        have hne : C k (S i) ≠ ⊤ := by
          let K := AlgebraicClosure k
          let R := K ⊗[k] S i
          have : Nontrivial R := by
            let b := Basis.ofVectorSpace k (S i)
            obtain ⟨j⟩ := b.index_nonempty
            exact ⟨⟨(b.baseChange K) j, 0, (b.baseChange K).ne_zero j⟩⟩
          have : IsArtinianRing R := IsArtinianRing.of_finite K R
          obtain ⟨m, hm⟩ := Ideal.exists_maximal R
          have hJ : Ring.jacobson R ≠ ⊤ := fun h => hm.ne_top (top_le_iff.mp (by
            rw [← h, Ring.jacobson_eq_sInf_isMaximal]; exact sInf_le hm))
          have : Nontrivial (R ⧸ Ring.jacobson R) := Submodule.Quotient.nontrivial_iff.mpr hJ
          have : IsSemisimpleRing (R ⧸ Ring.jacobson R) := IsSemiprimaryRing.isSemisimpleRing
          obtain ⟨p, E, r, _, _, _, hr, ⟨eT⟩⟩ :=
            IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite K (R ⧸ Ring.jacobson R)
          have hp : 0 < p := Nat.pos_of_ne_zero fun h => by
            subst h; exact not_subsingleton (R ⧸ Ring.jacobson R) eT.toEquiv.subsingleton
          let i₀ : Fin p := ⟨0, hp⟩
          have := hr i₀
          obtain ⟨q, hq, ⟨iso⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed K
            (Matrix (Fin (r i₀)) (Fin (r i₀)) (E i₀))
          let ψ : R →ₐ[K] Matrix (Fin q) (Fin q) K := iso.toAlgHom.comp
            ((Pi.evalAlgHom K _ i₀).comp (eT.toAlgHom.comp (Ideal.Quotient.mkₐ K _)))
          have hψ : Function.Surjective ψ := iso.surjective.comp ((Function.surjective_eval i₀).comp
            (eT.surjective.comp Ideal.Quotient.mk_surjective))
          let f : S i →ₗ[k] K := ((Matrix.traceLinearMap (Fin q) K K).restrictScalars k).comp
            ((ψ.toLinearMap.restrictScalars k).comp (TensorProduct.mk k K (S i) 1))
          have hf : C k (S i) ≤ LinearMap.ker f := Submodule.span_le.mpr fun _ ⟨a, b, h⟩ => by
            subst h; change (ψ (1 ⊗ₜ[k] (a * b - b * a))).trace = 0
            have : (1 : K) ⊗ₜ[k] (a * b - b * a) =
                ((1 : K) ⊗ₜ[k] a) * ((1 : K) ⊗ₜ[k] b) - ((1 : K) ⊗ₜ[k] b) * ((1 : K) ⊗ₜ[k] a) := by
              simp [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_sub]
            rw [this, map_sub, map_mul, map_mul, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
          intro htop
          have h2 : ∀ z : R, (ψ z).trace = 0 := fun z => by
            induction z using TensorProduct.induction_on with
            | zero => simp
            | tmul c s =>
              have h1 : (ψ (1 ⊗ₜ[k] s)).trace = 0 := hf (htop.symm ▸ Submodule.mem_top)
              have : c ⊗ₜ[k] s = c • ((1 : K) ⊗ₜ[k] s) := by
                rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
              rw [this, map_smul, Matrix.trace_smul, h1, smul_zero]
            | add _ _ hx hy => rw [map_add, Matrix.trace_add, hx, hy, add_zero]
          let j₀ : Fin q := ⟨0, Nat.pos_of_ne_zero hq.out⟩
          obtain ⟨z, hz⟩ := hψ (Matrix.single j₀ j₀ 1)
          have h0 := h2 z; rw [hz] at h0; simp [Matrix.trace] at h0
        obtain ⟨z₀, hz₀⟩ : ∃ x : S i, x ∉ C k (S i) := by
          by_contra h; push Not at h; exact hne (eq_top_iff.mpr fun x _ => h x)
        let μ : center k (S i) →ₗ[k] (S i ⧸ C k (S i)) :=
          ((C k (S i)).mkQ.comp (LinearMap.mulRight k z₀)).comp (center k (S i)).toSubmodule.subtype
        refine LinearMap.finrank_le_finrank_of_injective (f := μ)
          ((injective_iff_map_eq_zero _).mpr fun c hc => ?_)
        by_contra hc0
        change Submodule.Quotient.mk (c.1 * z₀) = 0 at hc
        rw [Submodule.Quotient.mk_eq_zero] at hc
        have hc2 : c.1 ∈ Subalgebra.map (Matrix.scalarAlgHom (Fin (d i)) k) (center k (D i)) :=
          Matrix.subalgebraCenter_eq_scalarAlgHom_map (n := Fin (d i)) (R := k) (A := D i) ▸ c.2
        obtain ⟨a, ha, hca⟩ := Subalgebra.mem_map.mp hc2
        have ha0 : a ≠ 0 := fun h => hc0 (Subtype.ext (by rw [← hca, h, map_zero]; rfl))
        let r : S i := Matrix.scalarAlgHom (Fin (d i)) k a⁻¹
        have hr : r ∈ center k (S i) := by
          rw [Matrix.subalgebraCenter_eq_scalarAlgHom_map]
          refine Subalgebra.mem_map.mpr ⟨a⁻¹, mem_center_iff.mpr fun y => ?_, rfl⟩
          rw [mul_inv_eq_iff_eq_mul₀ ha0, mul_assoc, mem_center_iff.mp ha y, ← mul_assoc,
            inv_mul_cancel₀ ha0, one_mul]
        have hrc : r * c.1 = 1 := by rw [← hca, ← map_mul, inv_mul_cancel₀ ha0, map_one]
        have hmul : Submodule.map (LinearMap.mulLeft k r) (C k (S i)) ≤ C k (S i) :=
          Submodule.map_le_iff_le_comap.mpr <| Submodule.span_le.mpr fun _ ⟨u, v, h⟩ => by
            subst h; change r * (u * v - v * u) ∈ C k (S i)
            have : r * (u * v - v * u) = (r * u) * v - v * (r * u) := by
              rw [mul_sub, ← mul_assoc r u v, ← mul_assoc r v u, ← mem_center_iff.mp hr v,
                mul_assoc v r u]
            exact this ▸ mC (r * u) v
        exact hz₀ (by simpa [← mul_assoc, hrc] using hmul ⟨_, hc, rfl⟩)
    _ = finrank k (Π i, S i ⧸ C k (S i)) := (finrank_pi_fintype k).symm
    _ ≤ finrank k (B ⧸ C k B) :=
        LinearMap.finrank_le_finrank_of_surjective (f := (C k B).liftQ gQ hgQ) fun y => by
          choose r hr using fun i => (C k (S i)).mkQ_surjective (y i)
          exact ⟨(C k B).mkQ (e.symm r), funext fun i => by
            change (C k (S i)).mkQ (e (e.symm r) i) = y i; rw [e.apply_symm_apply]; exact hr i⟩

section GroupAlg
open MonoidAlgebra (single coeff_sum coeff_single coeff_sub coeff_smul_apply
  single_mul_single coeff_single_mul_apply ofCoeff coeff)

lemma finA {k G : Type} [Field k] [Fintype G] : Module.Finite k k[G] :=
  Module.Finite.equiv ⟨⟨⟨ofCoeff, fun _ _ => rfl⟩, fun _ _ => rfl⟩, coeff, fun _ => rfl, fun _ => rfl⟩

variable {k G : Type} [Field k] [Group G] [Fintype G]

lemma sumS (x : k[G]) : x = ∑ g : G, x.coeff g • single g (1 : k) := by
  classical ext z; simp [coeff_sum]

lemma c1Comm (a b : k[G]) : (a * b).coeff 1 = (b * a).coeff 1 := by
  classical
  conv_lhs => rw [sumS a, sumS b]
  conv_rhs => rw [sumS a, sumS b]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, single_mul_single,
    one_mul, coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply, coeff_smul_apply, smul_eq_mul,
    coeff_single, Finsupp.single_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  have hiff : g * h = 1 ↔ h * g = 1 :=
    ⟨fun h1 => by rw [mul_eq_one_iff_eq_inv.mp h1, mul_inv_cancel],
     fun h1 => by rw [mul_eq_one_iff_eq_inv.mp h1, mul_inv_cancel]⟩
  simp only [hiff]; ring

lemma leCtr : finrank k (k[G] ⧸ C k k[G]) ≤ finrank k (center k k[G]) := by
  classical
  let q := (C k k[G]).mkQ
  let z (φ : (k[G] ⧸ C k k[G]) →ₗ[k] k) : k[G] := ∑ g : G, φ (q (single g⁻¹ 1)) • single g 1
  have hp : ∀ (φ : (k[G] ⧸ C k k[G]) →ₗ[k] k) (a : k[G]), (a * z φ).coeff 1 = φ (q a) := fun φ a => by
    have h1 : ∀ h : G, (single h (1 : k) * z φ).coeff 1 = φ (q (single h 1)) := fun h => by
      rw [coeff_single_mul_apply, mul_one, one_mul]
      simp [z, coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    conv_lhs => rw [sumS a, Finset.sum_mul]
    conv_rhs => rw [sumS a]
    rw [coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [smul_mul_assoc, coeff_smul_apply, smul_eq_mul, map_smul, map_smul, smul_eq_mul, h1]
  let Θ : Dual k (k[G] ⧸ C k k[G]) →ₗ[k] center k k[G] :=
    ⟨⟨fun φ => ⟨z φ, mem_center_iff.mpr fun b => by
        rw [← sub_eq_zero]; ext g
        have h0 : (single g⁻¹ (1 : k) * (b * z φ - z φ * b)).coeff 1 = 0 := by
          rw [mul_sub, coeff_sub, Finsupp.coe_sub, Pi.sub_apply, ← mul_assoc, hp,
            c1Comm (single g⁻¹ 1), mul_assoc (z φ), c1Comm (z φ), hp, ← map_sub, ← map_sub]
          have : q (single g⁻¹ (1 : k) * b - b * single g⁻¹ 1) = 0 :=
            (Submodule.Quotient.mk_eq_zero (C k k[G])).mpr (mC _ _)
          rw [this, map_zero]
        rwa [coeff_single_mul_apply, one_mul, mul_one, inv_inv] at h0⟩,
      fun _ _ => Subtype.ext <| by
        simp only [z, Subalgebra.coe_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]⟩,
      fun _ _ => Subtype.ext <| by
        simp only [z, Subalgebra.coe_smul, LinearMap.smul_apply, Finset.smul_sum, smul_smul,
          smul_eq_mul, RingHom.id_apply]⟩
  have : Module.Finite k k[G] := finA
  calc finrank k (k[G] ⧸ C k k[G])
      = finrank k (Dual k (k[G] ⧸ C k k[G])) := (Subspace.dual_finrank_eq).symm
    _ ≤ finrank k (center k k[G]) :=
        LinearMap.finrank_le_finrank_of_injective (f := Θ) ((injective_iff_map_eq_zero _).mpr fun φ hφ =>
          LinearMap.ext fun x => by
            obtain ⟨a, rfl⟩ := (C k k[G]).mkQ_surjective x
            have hz : z φ = 0 := congrArg Subtype.val hφ
            change φ (q a) = 0; rw [← hp φ a, hz, mul_zero]; rfl)

lemma ltCC (hdiv : ringChar k ∣ Fintype.card G) :
    finrank k ((k[G] ⧸ Ring.jacobson k[G]) ⧸ C k (k[G] ⧸ Ring.jacobson k[G])) <
      finrank k (k[G] ⧸ C k k[G]) := by
  classical
  let B := k[G] ⧸ Ring.jacobson k[G]
  let s : k[G] := ∑ g : G, single g 1
  have hls : ∀ h : G, single h (1 : k) * s = s := fun h => by
    dsimp [s]; rw [Finset.mul_sum]; simp only [single_mul_single, one_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun _ => rfl
  have hrs : ∀ h : G, s * single h (1 : k) = s := fun h => by
    dsimp [s]; rw [Finset.sum_mul]; simp only [single_mul_single, one_mul]
    exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun _ => rfl
  have hsc : ∀ a : k[G], a * s = s * a := fun a => by
    conv_lhs => rw [sumS a]
    conv_rhs => rw [sumS a]
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by rw [smul_mul_assoc, mul_smul_comm, hls, hrs]
  have hs2 : s * s = 0 := by
    have hcard : (Fintype.card G : k) = 0 :=
      (CharP.cast_eq_zero_iff k (ringChar k) (Fintype.card G)).mpr hdiv
    calc s * s = ∑ h : G, single h (1 : k) * s := by dsimp [s]; rw [Finset.sum_mul]
      _ = ∑ _ : G, s := Finset.sum_congr rfl fun h _ => hls h
      _ = (Fintype.card G : k) • s := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Algebra.smul_def]; simp
      _ = 0 := by rw [hcard, zero_smul]
  have hsJ : s ∈ Ring.jacobson k[G] := by
    rw [Ring.jacobson_eq_sInf_isMaximal]
    refine Ideal.mem_sInf.mpr fun m hm => ?_
    by_contra hnot
    have hsup : m ⊔ Ideal.span {s} = ⊤ :=
      (Ideal.isMaximal_def.mp hm).2 _ (lt_of_le_of_ne le_sup_left
        fun h => hnot (h ▸ Submodule.mem_sup_right (Ideal.subset_span rfl)))
    obtain ⟨x, hx, _, hy, hxy⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : (1 : k[G]) ∈ _)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have h1 : s = s * x := by
      calc s = s * 1 := (mul_one s).symm
        _ = s * (x + r * s) := by rw [← hxy, smul_eq_mul]
        _ = s * x + (r * s) * s := by rw [mul_add, ← hsc (r * s)]
        _ = s * x := by rw [mul_assoc, hs2, mul_zero, add_zero]
    exact hnot (h1 ▸ m.mul_mem_left s hx)
  let τ : k[G] →ₗ[k] k := ⟨⟨fun x => x.coeff 1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hτ : C k k[G] ≤ LinearMap.ker τ := Submodule.span_le.mpr fun _ ⟨a, b, h⟩ => by
    subst h; exact sub_eq_zero.mpr (c1Comm a b)
  have hsC : s ∉ C k k[G] := fun h => one_ne_zero <|
    (show s.coeff 1 = 1 by simp [s, coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.single_apply]).symm.trans (hτ h)
  let π := Ideal.Quotient.mkₐ k (Ring.jacobson k[G])
  let g := (C k B).mkQ.comp π.toLinearMap
  have hg : C k k[G] ≤ LinearMap.ker g := Submodule.span_le.mpr fun _ ⟨a, b, h⟩ => by
    subst h; change Submodule.Quotient.mk (π (a * b - b * a)) = 0
    rw [Submodule.Quotient.mk_eq_zero, map_sub, map_mul, map_mul]; exact mC _ _
  let f := (C k k[G]).liftQ g hg
  have hf : Function.Surjective f := fun y => by
    obtain ⟨b, rfl⟩ := (C k B).mkQ_surjective y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨(C k k[G]).mkQ a, rfl⟩
  have : Module.Finite k k[G] := finA
  have hk : 0 < finrank k (LinearMap.ker f) := by
    have hm : (C k k[G]).mkQ s ∈ LinearMap.ker f := by
      change (C k B).mkQ (π s) = 0
      rw [show π s = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hsJ, map_zero]
    have hn : (C k k[G]).mkQ s ≠ 0 := by
      change Submodule.Quotient.mk s ≠ 0; rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
    have : Nontrivial (LinearMap.ker f) := ⟨⟨⟨_, hm⟩, 0, fun h => hn (congrArg Subtype.val h)⟩⟩
    exact finrank_pos
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hf, finrank_top] at hrn
  dsimp only [B] at hrn; omega

end GroupAlg
end OMA.P_mo_358050

theorem OMA.solution : type_of% @OMA.S_mo_358050.main := by
  intro k G _ _ _ hdiv
  have : Module.Finite k (MonoidAlgebra k G) := OMA.P_mo_358050.finA
  have : IsArtinianRing (MonoidAlgebra k G) := IsArtinianRing.of_finite k (MonoidAlgebra k G)
  have : IsSemisimpleRing (MonoidAlgebra k G ⧸ Ring.jacobson (MonoidAlgebra k G)) :=
    IsSemiprimaryRing.isSemisimpleRing
  exact lt_of_le_of_lt OMA.P_mo_358050.leSS
    (lt_of_lt_of_le (OMA.P_mo_358050.ltCC hdiv) OMA.P_mo_358050.leCtr)
