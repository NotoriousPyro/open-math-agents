import OMAStatements.S_mo_86883
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.AdicCompletion.Completeness

namespace OMA.S_mo_86883

open PowerSeries TrivSqZeroExt IsLocalRing
open scoped BigOperators TensorProduct PowerSeries.WithPiTopology

private lemma coeff_subst_range {R : Type*} [CommRing R] (f u : PowerSeries R)
    (hu : constantCoeff u = 0) (n : ℕ) :
    coeff n (f.subst u) = ∑ j ∈ Finset.range (n + 1), coeff j f * coeff n (u ^ j) := by
  rw [coeff_subst' (.of_constantCoeff_zero' hu),
    finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · simp [smul_eq_mul]
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_range]; by_contra! h
    simp [Function.mem_support, coeff_of_lt_order n <|
      lt_of_lt_of_le (by exact_mod_cast (show n < j by omega))
        (le_order_pow_of_constantCoeff_eq_zero j hu)] at hj

private noncomputable def splitS {R : Type*} [CommRing R] (f g : PowerSeries R) :
    PowerSeries (TrivSqZeroExt R R) :=
  f.map (inlHom R R) + C (inr 1) * g.map (inlHom R R)

private lemma coeff_splitS {R : Type*} [CommRing R] (f g : PowerSeries R) (n : ℕ) :
    coeff n (splitS f g) = inl (coeff n f) + inr (coeff n g) := by
  apply TrivSqZeroExt.ext <;> simp [splitS, coeff_C_mul, snd_mul]

private lemma snd_subst_splitS_X {R : Type*} [CommRing R] (u v : PowerSeries R)
    (hv : constantCoeff v = 0) (n : ℕ) :
    (coeff n ((u.map (inlHom R R)).subst (splitS X v))).snd = coeff n (derivative R u * v) := by
  have h0 : constantCoeff (splitS X v) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_splitS]; simp [coeff_zero_eq_constantCoeff, hv]
  have hpow (j : ℕ) : splitS X v ^ (j + 1) = splitS (X ^ (j + 1)) ((j + 1 : R) • (X ^ j * v)) := by
    have he : (C (inr (1 : R)) : PowerSeries (TrivSqZeroExt R R)) * C (inr 1) = 0 := by
      simp [← map_mul]
    have hmul (a b c d : PowerSeries (TrivSqZeroExt R R)) :
        (a + C (inr 1) * b) * (c + C (inr 1) * d) = a * c + C (inr 1) * (a * d + b * c) := by
      calc _ = a * c + C (inr 1) * (a * d + b * c) + (C (inr 1) * C (inr 1)) * (b * d) := by ring
        _ = _ := by rw [he, zero_mul, add_zero]
    induction j with
    | zero => simp [splitS]
    | succ j ih =>
      rw [pow_succ, ih]
      simp only [splitS, map_X, map_pow, map_mul, map_add, Algebra.smul_def, map_natCast,
        map_one, Nat.cast_succ, hmul, pow_succ]
      ring
  have pz : (coeff n (splitS X v ^ 0)).snd = 0 := by simp only [pow_zero, coeff_one]; split_ifs <;> rfl
  rw [coeff_subst_range _ _ h0, snd_sum, Finset.sum_range_succ']
  simp only [coeff_map, inlHom_apply, snd_mul, fst_inl, snd_inl, add_zero, pz, smul_zero,
    zero_add, hpow, coeff_splitS, snd_add, snd_inr]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
  simp only [Nat.sub_self, coeff_zero_eq_constantCoeff, hv, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp [coeff_X_pow_mul', Nat.le_of_lt (Finset.mem_range.mp hj), coeff_derivative, mul_assoc]

section Nullstellensatz
variable {K B : Type} [Field K] [IsAlgClosed K] [CommRing B] [Algebra K B] [Algebra.FiniteType K B]

private lemma exists_pointAt (m : Ideal B) [m.IsMaximal] :
    ∃ φ : B →ₐ[K] K, ∀ x, φ x = 0 ↔ x ∈ m := by
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (B ⧸ m)
  let e : (B ⧸ m) →ₐ[K] K := IsAlgClosed.lift
  exact ⟨e.comp (Ideal.Quotient.mkₐ K m), fun x => by
    change e (Ideal.Quotient.mk m x) = 0 ↔ x ∈ m
    rw [map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_mem]⟩

private lemma constant_of_finite_values [IsDomain B] (a : B) (s : Finset K)
    (h : ∀ φ : B →ₐ[K] K, φ a ∈ s) : ∃ c : K, a = algebraMap K B c := by
  have := isJacobsonRing_of_finiteType (A := K) (B := B)
  have hz : ∏ c ∈ s, (a - algebraMap K B c) ∈ (⊥ : Ideal B).jacobson :=
    Ideal.mem_sInf.mpr fun m ⟨_, hm⟩ => by
      obtain ⟨φ, hφ⟩ := exists_pointAt (K := K) m
      exact (hφ _).mp <| by rw [map_prod]; exact Finset.prod_eq_zero (h φ) (by simp)
  rw [← Ideal.radical_eq_jacobson] at hz
  obtain ⟨c, _, hc⟩ := Finset.prod_eq_zero_iff.mp (by
    simpa [nilradical_eq_zero] using (hz : _ ∈ nilradical B))
  exact ⟨c, sub_eq_zero.mp hc⟩
end Nullstellensatz

private lemma invariant_ratio_contradiction {K : Type} [Field K]
    (H : Set (PowerSeries K)) (hH : H.Infinite) (hz : ∀ u ∈ H, constantCoeff u = 0)
    (hlin : ∀ u ∈ H, coeff 1 u = 1) (f g : PowerSeries K)
    (hind : ∀ c : K, f ≠ c • g) (hind' : ∀ c : K, g ≠ c • f)
    (hfH : ∀ u ∈ H, f.subst u = derivative K u * f)
    (hgH : ∀ u ∈ H, g.subst u = derivative K u * g) : False := by
  classical
  wlog hle : g.order ≤ f.order generalizing f g
  · exact this g f hind' hind hgH hfH (le_of_not_ge hle)
  have hb : g ≠ 0 := by simpa using hind' 0
  let j := g.order.toNat; let c := coeff j f / coeff j g; let a := f - c • g
  have ha : a ≠ 0 := sub_ne_zero.mpr (hind c)
  have hj := coe_toNat_order hb
  have hab : g.order < a.order := by
    rw [← hj]
    refine lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self j) (nat_le_order _ _ fun i hi => ?_)
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hlt
    · simp only [a, map_sub, map_smul, smul_eq_mul]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ (coeff_order hb)).symm
    · have hlt' : (i : ℕ∞) < g.order := hj ▸ (by exact_mod_cast hlt)
      simp [a, coeff_of_lt_order i (lt_of_lt_of_le hlt' hle), coeff_of_lt_order i hlt']
  have haH (u : PowerSeries K) (hu : u ∈ H) : a.subst u = derivative K u * a := by
    have hs : HasSubst u := .of_constantCoeff_zero' (hz u hu)
    rw [subst_sub hs, subst_smul hs, hfH u hu, hgH u hu, mul_sub, Algebra.smul_def, Algebra.smul_def]
    ring
  have hlt : j < a.order.toNat := by
    exact_mod_cast (by rwa [hj, coe_toNat_order ha] : (j : ℕ∞) < a.order.toNat)
  obtain ⟨ub, hub⟩ : IsUnit g.divXPowOrder :=
    isUnit_iff_constantCoeff.mpr <| isUnit_iff_ne_zero.mpr <|
      mt constantCoeff_divXPowOrder_eq_zero_iff.mp hb
  let r : PowerSeries K := X ^ (a.order.toNat - j) * a.divXPowOrder * (↑(ub⁻¹) : PowerSeries K)
  have hrb : r * g = a := by
    rw [← X_pow_order_mul_divXPowOrder (f := g), ← hub, ← X_pow_order_mul_divXPowOrder (f := a),
      show r * (X ^ j * ↑ub) = (X ^ (a.order.toNat - j) * X ^ j) * a.divXPowOrder *
        ((↑(ub⁻¹) : PowerSeries K) * ↑ub) by dsimp [r]; ring,
      ← pow_add, Nat.sub_add_cancel hlt.le, Units.inv_mul, mul_one]
  have hr : r ≠ 0 := fun h => ha (by simpa [h] using hrb.symm)
  have hr₀ : constantCoeff r = 0 := by simp [r, zero_pow (show a.order.toNat - j ≠ 0 by omega)]
  let D := PowerSeries K
  let F : PowerSeries D := r.map C - C r
  have : IsAdicComplete (maximalIdeal D) D := by rw [maximalIdeal_eq_span_X]; infer_instance
  have hF : F.map (residue D) ≠ 0 := fun h => coeff_order hr <| by
    have hpos : r.order.toNat ≠ 0 := fun e =>
      coeff_order hr (by rw [e, coeff_zero_eq_constantCoeff, hr₀])
    simpa [← RingHom.mem_ker, ker_residue, ← ker_coeff_eq_max_ideal] using
      (by simpa [F, coeff_map, coeff_C, hpos] using congrArg (coeff r.order.toNat) h :
        residue D (C (coeff r.order.toNat r)) = 0)
  obtain ⟨P, q, hP⟩ := F.exists_isWeierstrassFactorization hF
  refine hH ((Polynomial.finite_setOfPred_isRoot (show P ≠ 0 from fun e =>
    hF (by simp [hP.eq_mul, e]))).subset fun u hu => ?_)
  have hru : r.subst u = r := mul_right_cancel₀ (b := g.subst u) (by
    rw [hgH u hu]
    exact mul_ne_zero (fun h0 => by simpa [coeff_derivative, hlin u hu] using congrArg (coeff 0) h0) hb) <| by
      rw [← subst_mul (.of_constantCoeff_zero' (hz u hu)), hrb, haH u hu, hgH u hu, ← hrb]; ring
  let : UniformSpace K := ⊥
  have : DiscreteUniformity K := ⟨rfl⟩
  have : ContinuousSMul K D := DiscreteTopology.instContinuousSMul K D
  have hs : HasSubst u := .of_constantCoeff_zero' (hz u hu)
  have he : HasEval u := hs.hasEval
  have hm : aeval (R := D) he (r.map C) = r.subst u := by
    rw [← coe_substAlgHom hs, substAlgHom_eq_aeval]
    exact (hasSum_aeval (R := D) he (r.map C)).unique <| by
      convert hasSum_aeval (R := K) he r using 1; ext n; simp [D, Algebra.smul_def]
  have h0 : aeval (R := D) he F = 0 := by
    rw [show F = r.map C - C r from rfl, map_sub, hm, hru, coe_aeval, eval₂_C]; simp
  rw [hP.eq_mul, map_mul, aeval_coe] at h0
  simpa [Polynomial.IsRoot, Polynomial.aeval_def] using
    (mul_eq_zero.mp h0).resolve_right (hP.isUnit.map (aeval (R := D) he)).ne_zero

section Nottingham
variable {k A R S : Type} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

private abbrev Pts (k A R : Type) [Field k] [CommRing A] [HopfAlgebra k A]
    [CommRing R] [Algebra k R] := WithConv (A →ₐ[k] R)

private lemma pts_ext {f g : Pts k A R} (h : ∀ x, f.ofConv x = g.ofConv x) : f = g :=
  WithConv.ofConv_injective (AlgHom.ext h)

private noncomputable def chg (h : R →ₐ[k] S) : Pts k A R →* Pts k A S where
  toFun f := WithConv.toConv (h.comp f.ofConv)
  map_one' := pts_ext fun _ => by simp [AlgHom.convOne_def]
  map_mul' f g := WithConv.ofConv_injective (AlgHom.comp_convMul_distrib h f g)

noncomputable local instance pointsGroup : Group (Pts k A R) where
  inv f := WithConv.toConv (f.ofConv.comp (HopfAlgebra.antipodeAlgHom k A))
  inv_mul_cancel f := by
    have h := congrArg (chg f.ofConv) (AlgHom.antipode_id_cancel (R := k) (A := A))
    rw [map_mul, map_one] at h; exact h

variable (N : NottinghamEmbedding k A)

private noncomputable def powS (g : Pts k A R) : PowerSeries R := N.series.map g.ofConv.toRingHom

private lemma powS_one : powS N (1 : Pts k A R) = X := N.map_one R

private lemma powS_mul (f g : Pts k A R) : powS N (f * g) = (powS N f).subst (powS N g) :=
  N.map_mul R f g

private lemma constant_powS (g : Pts k A R) : constantCoeff (powS N g) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, powS, coeff_map, coeff_zero_eq_constantCoeff,
    N.constant_zero, map_zero]

private lemma hsP (g : Pts k A R) : HasSubst (powS N g) := .of_constantCoeff_zero' (constant_powS N g)

private lemma powS_jet_inj (f g : Pts k A R)
    (h : ∀ n : Fin N.cutoff, coeff n (powS N f) = coeff n (powS N g)) : f = g := by
  apply WithConv.ofConv_injective; apply AlgHom.ext_of_adjoin_eq_top N.generates
  rintro _ ⟨n, rfl⟩; simpa [powS] using h n

private lemma powS_inj : Function.Injective (powS N : Pts k A R → PowerSeries R) := fun f g h =>
  powS_jet_inj N f g fun n => congrArg (coeff n) h

private lemma powS_chg (h : R →ₐ[k] S) (f : Pts k A R) :
    powS N (chg h f) = (powS N f).map h.toRingHom := by ext n; simp [powS, chg]

private lemma subst_raises (u f : PowerSeries R) (hu : constantCoeff u = 0) (n m : ℕ) (hm : 0 < m)
    (h : X ^ n ∣ u - X) (hf : X ^ m ∣ f) : X ^ (n + (m - 1)) ∣ f.subst u - f := by
  have hpow (j : ℕ) : X ^ (n + j) ∣ u ^ (j + 1) - X ^ (j + 1) := by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      rw [show u ^ (j + 2) - X ^ (j + 2) = (u ^ (j + 1) - X ^ (j + 1)) * u +
        X ^ (j + 1) * (u - X) by simp only [pow_succ _ (j + 1)]; ring]
      exact dvd_add (by rw [← Nat.add_assoc, pow_succ]; exact mul_dvd_mul ih (X_dvd_iff.mpr hu))
        (by rw [show n + (j + 1) = j + 1 + n by omega, pow_add]; exact mul_dvd_mul dvd_rfl h)
  rw [X_pow_dvd_iff] at hf ⊢; intro i hi
  nth_rw 2 [← X_subst f]
  rw [map_sub, coeff_subst_range _ _ hu, coeff_subst_range _ _ constantCoeff_X,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← mul_sub, ← map_sub]
  by_cases hj : j < m
  · rw [hf j hj, zero_mul]
  · obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 := ⟨j - 1, by omega⟩
    rw [(X_pow_dvd_iff.mp (hpow d)) i (by omega), mul_zero]

private lemma powS_depth_two (g : Pts k A R) : X ^ 2 ∣ powS N g - X := by
  rw [X_pow_dvd_iff]; rintro (_ | _ | j) hj
  · simp [coeff_zero_eq_constantCoeff, constant_powS]
  · simp [powS, N.linear_one]
  · omega

private lemma powS_comm_depth (f g : Pts k A R) (n : ℕ) (hn : 2 ≤ n) (hg : X ^ n ∣ powS N g - X) :
    X ^ (n + 1) ∣ powS N (f * g * f⁻¹ * g⁻¹) - X := by
  have hf := powS_depth_two N f
  have ha := subst_raises (powS N g) (powS N f - X) (constant_powS N g) n 2 (by omega) hg hf
  have hb := subst_raises (powS N f) (powS N g - X) (constant_powS N f) 2 n (by omega) hf hg
  rw [show 2 + (n - 1) = n + 1 by omega] at hb
  have hdiff : X ^ (n + 1) ∣ powS N (f * g) - powS N (g * f) := by
    convert dvd_sub ha hb using 1
    simp only [powS_mul, subst_sub (hsP N _), subst_X (hsP N _)]; ring
  have hs := hsP N (g * f)⁻¹
  have ht : X ^ (n + 1) ∣ (powS N (f * g) - powS N (g * f)).subst (powS N (g * f)⁻¹) :=
    (pow_dvd_pow_of_dvd (X_dvd_iff.mpr (constant_powS N _)) _).trans <| by
      have := map_dvd (substAlgHom hs) hdiff; rwa [map_pow, coe_substAlgHom, subst_X hs] at this
  rw [subst_sub hs, ← powS_mul, ← powS_mul, mul_inv_cancel, powS_one, mul_inv_rev] at ht
  simpa only [mul_assoc] using ht

private lemma domain_aux {K B : Type} [Field K] [IsAlgClosed K] [Algebra k K]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra K B] [IsScalarTower k K B]
    [Algebra.FiniteType K B] (N : NottinghamEmbedding k A) (j : A →ₐ[k] B) (m : Ideal B)
    [m.IsMaximal] (hheight : ¬ m.height ≤ 1)
    (horigin : ∀ {D : Type} [CommRing D] [Algebra K D] [Algebra k D] [IsScalarTower k K D]
      (u v : B →ₐ[K] D), (u.restrictScalars k).comp j = (v.restrictScalars k).comp j → u = v) :
    False := by
  classical
  let b : Pts k A B := WithConv.toConv j
  have : Infinite (B →ₐ[K] K) := by
    by_contra! h
    let : Fintype (B →ₐ[K] K) := Fintype.ofFinite _
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show m ≠ ⊥ from fun e =>
      hheight (by simp [e, Ideal.height_eq_zero_iff_eq_bot.mpr rfl]))
    obtain ⟨r, rfl⟩ := constant_of_finite_values x (Finset.univ.image fun φ : B →ₐ[K] K => φ x)
      fun φ => Finset.mem_image_of_mem _ (Finset.mem_univ φ)
    exact Ideal.IsMaximal.ne_top ‹_› (m.eq_top_of_isUnit_mem hx <|
      (IsUnit.mk0 r fun hr => hx0 (by simp [hr])).map (algebraMap K B))
  have : Infinite (Pts k A K) := Infinite.of_injective
    (fun u : B →ₐ[K] K => chg (u.restrictScalars k) b)
    (fun u v e => horigin u v (congrArg WithConv.ofConv e))
  let DSet (n : ℕ) : Set (Pts k A K) := {g | X ^ n ∣ powS N g - X}
  have hex : ∃ d, (DSet d).Finite := ⟨N.cutoff, Set.Subsingleton.finite fun f hf g hg =>
    powS_jet_inj N f g fun n => sub_eq_zero.mp <| by
      simpa using X_pow_dvd_iff.mp (show X ^ N.cutoff ∣ powS N f - powS N g by
        convert dvd_sub hf hg using 1; ring) n n.isLt⟩
  have hgt : 2 < Nat.find hex := by
    by_contra! h
    exact Set.infinite_univ <| ((Nat.find_spec hex).subset fun g hg =>
      (pow_dvd_pow X h).trans hg).subset fun g _ => powS_depth_two N g
  let n := Nat.find hex - 1
  have hn : 2 ≤ n := by omega
  have hi : (DSet n).Infinite := Nat.find_min hex (by omega)
  have hf : (DSet (n + 1)).Finite := by
    rw [show n + 1 = Nat.find hex by omega]; exact Nat.find_spec hex
  let L := Localization.AtPrime m
  let F := ResidueField L
  let loc := IsScalarTower.toAlgHom K B L
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  obtain ⟨φ, hφ⟩ := exists_pointAt (K := K) m
  let χ : L →ₐ[K] K := IsLocalization.liftAlgHom (M := m.primeCompl) (f := φ) fun y =>
    isUnit_iff_ne_zero.mpr (mt (hφ y).mp y.2)
  let ml := maximalIdeal L
  let V := CotangentSpace L
  have hnorm : ¬ Module.finrank F V ≤ 1 := fun h => by
    have : ml.IsPrincipal := finrank_cotangentSpace_le_one_iff.mp h
    have hh := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes_of_isLocalRing ml
      (by rw [Ideal.minimalPrimes_eq_subsingleton_self]; exact Set.mem_singleton _)
    have he := IsLocalization.AtPrime.ringKrullDim_eq_height m L
    rw [← maximalIdeal_height_eq_ringKrullDim] at he
    exact hheight (WithBot.coe_inj.mp he ▸ hh)
  have hker : RingHom.ker χ.toRingHom = ml :=
    eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective χ.toRingHom
      fun r => ⟨algebraMap K L r, χ.commutes r⟩)
  let e : F →ₐ[K] K := Ideal.Quotient.liftₐ ml χ fun x hx => by rw [← hker] at hx; exact hx
  let Δ (x : L) : ml := ⟨x - algebraMap K L (χ x), by rw [← hker, RingHom.mem_ker]; simp⟩
  let basis := Module.finBasis F V
  let f (i : Fin (Module.finrank F V)) (w : ml) : K := e (basis.coord i (ml.toCotangent w))
  have hΔK (r : K) : Δ (algebraMap K L r) = 0 := by ext; simp [Δ]
  let lift (i : Fin (Module.finrank F V)) : L →ₐ[K] TrivSqZeroExt K K :=
    { toFun := fun x => inl (χ x) + inr (f i (Δ x))
      map_one' := by simp [f, show Δ 1 = 0 from by simpa using hΔK 1]
      map_zero' := by simp [f, show Δ 0 = 0 from by simpa using hΔK 0]
      map_add' := fun x y => by
        have h : Δ (x + y) = Δ x + Δ y := by ext; simp [Δ]; ring
        apply TrivSqZeroExt.ext <;> simp [f, h]
      commutes' := fun r => by simp [f, hΔK r]; rfl
      map_mul' := fun x y => by
        apply TrivSqZeroExt.ext
        · simp
        have heq : Δ (x * y) = Δ x * Δ y + algebraMap K L (χ x) • Δ y +
            algebraMap K L (χ y) • Δ x := by ext; simp [Δ, Algebra.smul_def]; ring
        have hz : f i (Δ x * Δ y) = 0 := by
          simp [f, (ml.toCotangent_eq_zero (Δ x * Δ y)).mpr (by rw [pow_two]; exact Ideal.mul_mem_mul (Δ x).2 (Δ y).2)]
        have hadd (a b : ml) : f i (a + b) = f i a + f i b := by simp [f]
        have hsm (r : K) (w : ml) : f i (algebraMap K L r • w) = r * f i w := by
          dsimp only [f]
          rw [map_smul, ← IsScalarTower.algebraMap_smul F, map_smul, smul_eq_mul, map_mul,
            ← IsScalarTower.algebraMap_apply K L F, e.commutes]; simp
        simp only [snd_mul, snd_add, fst_add, fst_inl, fst_inr, snd_inl, snd_inr, add_zero,
          zero_add, op_smul_eq_smul, smul_eq_mul, heq, hadd, hz, hsm] }
  let i₀ : Fin (Module.finrank F V) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank F V) := ⟨1, by omega⟩
  have ine : i₀ ≠ i₁ := fun e => by simpa [i₀, i₁] using congrArg Fin.val e
  let ζ : B →ₐ[K] TrivSqZeroExt K K := (inlAlgHom K K K).comp φ
  let p := chg (φ.restrictScalars k) b
  let z := chg (ζ.restrictScalars k) b
  let g (i) := chg (((lift i).comp loc).restrictScalars k) b
  let v (i) := z⁻¹ * g i
  let tan (w : Pts k A (TrivSqZeroExt K K)) : PowerSeries K := mk fun i => (coeff i (powS N w)).snd
  let proj := (fstHom K K K).restrictScalars k
  have hv (i) : chg proj (v i) = 1 := by
    have h1 : chg proj z = p := pts_ext fun _ => rfl
    have h2 : chg proj (g i) = p := pts_ext fun a => by
      change (lift i (loc (j a))).fst = φ (j a); simp [lift, χ, loc]
    simp [v, map_mul, map_inv, h1, h2]
  have splitv (i) : powS N (v i) = splitS X (tan (v i)) := by
    apply PowerSeries.ext; intro r; rw [coeff_splitS]
    apply TrivSqZeroExt.ext
    · have h := congrArg (fun w => coeff r (powS N w)) (hv i)
      rw [powS_chg, coeff_map, powS_one] at h; simpa [proj] using h
    · simp [tan]
  have hcontra (i j' : Fin (Module.finrank F V)) (hne : i ≠ j') (r : K)
      (ht : tan (v i) = r • tan (v j')) : False := by
    let sc := TrivSqZeroExt.map (r • (LinearMap.id : K →ₗ[K] K))
    have ev : v i = chg (sc.restrictScalars k) (v j') := by
      apply powS_inj N; rw [powS_chg, splitv, splitv]
      apply PowerSeries.ext; intro q
      rw [coeff_map, coeff_splitS, coeff_splitS, ht, map_smul]
      exact TrivSqZeroExt.ext (by simp [sc]) (by simp [sc, smul_eq_mul])
    have hz : chg (sc.restrictScalars k) z = z := pts_ext fun _ => map_inl _ _
    have eg : g i = chg (sc.restrictScalars k) (g j') := by
      simp only [v, map_mul, map_inv, hz] at ev; exact mul_left_cancel ev
    have ee : lift i = sc.comp (lift j') :=
      IsLocalization.algHom_ext m.primeCompl (horigin _ _ (congrArg WithConv.ofConv eg))
    obtain ⟨x, hx⟩ := ml.toCotangent_surjective (basis i)
    have hxs (q) : (lift q x).snd = f q x := by
      have hx0 : χ x = 0 := show (x : L) ∈ RingHom.ker χ.toRingHom by rw [hker]; exact x.2
      have hΔ : Δ x = x := by ext; simp [Δ, hx0]
      simp [lift, hΔ]
    have he := congrArg (fun q : L →ₐ[K] TrivSqZeroExt K K => (q x).snd) ee
    rw [AlgHom.comp_apply, snd_map, hxs, hxs] at he
    simp [f, hx, Module.Basis.coord_apply, hne.symm] at he
  have fixed (i) : ∀ u ∈ powS N '' DSet n, (tan (v i)).subst u = derivative K u * tan (v i) := by
    rintro _ ⟨a, ha, rfl⟩
    let aB := chg (IsScalarTower.toAlgHom k K B) a
    let cB := b * aB * b⁻¹ * aB⁻¹
    have hc (x : A) : ∃ r : K, cB.ofConv x = algebraMap K B r :=
      constant_of_finite_values _ (hf.toFinset.image fun w : Pts k A K => w.ofConv x) fun ψ =>
        Finset.mem_image.mpr ⟨_, hf.mem_toFinset.mpr
          (powS_comm_depth N (chg (ψ.restrictScalars k) b) a n hn ha), by
            have eh : chg (ψ.restrictScalars k) aB = a := pts_ext fun _ => ψ.commutes _
            change _ = (chg (ψ.restrictScalars k) cB).ofConv x; simp only [cB, map_mul, map_inv, eh]⟩
    let η : B →ₐ[K] TrivSqZeroExt K K := (lift i).comp loc
    let a' := chg ((inlAlgHom K K K).restrictScalars k) a
    have eh (ψ : B →ₐ[K] TrivSqZeroExt K K) : chg (ψ.restrictScalars k) aB = a' :=
      pts_ext fun _ => ψ.commutes _
    have hsame : chg (η.restrictScalars k) cB = chg (ζ.restrictScalars k) cB := pts_ext fun x => by
      obtain ⟨r, hr⟩ := hc x
      change η (cB.ofConv x) = ζ (cB.ofConv x); rw [hr, η.commutes, ζ.commutes]
    simp only [cB, map_mul, map_inv, eh] at hsame
    have hcomm : v i * a' = a' * v i := by
      simpa [v, g, z, η, mul_assoc] using congrArg (z⁻¹ * · * a' * g i) hsame
    let u := powS N a; let w := tan (v i)
    have hv0 : constantCoeff w = 0 := by
      rw [← coeff_zero_eq_constantCoeff, coeff_mk, coeff_zero_eq_constantCoeff, constant_powS]; rfl
    have hu : HasSubst (u.map (inlHom K K)) := .of_constantCoeff_zero' <| by
      rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, constant_powS, map_zero]
    have hh := congrArg (powS N) hcomm
    rw [powS_mul N (v i) a', powS_mul N a' (v i), splitv, powS_chg] at hh
    change (splitS X w).subst (u.map (inlHom K K)) = (u.map (inlHom K K)).subst (splitS X w) at hh
    rw [show (splitS X w).subst (u.map (inlHom K K)) = splitS u (w.subst u) by
      rw [splitS, splitS, subst_add hu, subst_mul hu, map_X, subst_X hu, subst_C]
      congr 2; exact (map_subst (hsP N a) w).symm] at hh
    apply PowerSeries.ext; intro r
    simpa [coeff_splitS, snd_subst_splitS_X _ _ hv0] using
      congrArg (fun q : PowerSeries (TrivSqZeroExt K K) => (coeff r q).snd) hh
  exact invariant_ratio_contradiction (powS N '' DSet n)
    (hi.image (powS_inj N).injOn)
    (by rintro _ ⟨a, _, rfl⟩; exact constant_powS N a)
    (by rintro _ ⟨a, _, rfl⟩; simp [powS, N.linear_one])
    (tan (v i₀)) (tan (v i₁)) (hcontra i₀ i₁ ine) (hcontra i₁ i₀ ine.symm) (fixed i₀) (fixed i₁)

end Nottingham
end OMA.S_mo_86883

open scoped TensorProduct in
open OMA.S_mo_86883 in
theorem OMA.solution : type_of% @OMA.S_mo_86883.main := by
  classical
  intro p _ A _ _ _ N
  let K := AlgebraicClosure (ZMod p)
  let T := K ⊗[ZMod p] A
  by_contra! hdim
  have ht : (2 : WithBot ℕ∞) ≤ ringKrullDim T := by
    cases h : ringKrullDim T <;> simp_all [T, K, ← WithBot.coe_one]
    exact WithBot.coe_le_coe.mpr (Order.add_one_le_of_lt hdim)
  obtain ⟨c, hlen⟩ := (Order.le_krullDim_iff (α := PrimeSpectrum T) (n := 2)).mp ht
  let p₀ := c ⟨0, by omega⟩; let p₁ := c ⟨1, by omega⟩; let p₂ := c ⟨2, by omega⟩
  have : p₀.asIdeal.IsPrime := p₀.isPrime
  have : p₁.asIdeal.IsPrime := p₁.isPrime
  have : p₂.asIdeal.IsPrime := p₂.isPrime
  have h01 : p₀.asIdeal < p₁.asIdeal :=
    c.strictMono (show (⟨0, by omega⟩ : Fin _) < ⟨1, by omega⟩ from Nat.zero_lt_one)
  have h12 : p₁.asIdeal < p₂.asIdeal :=
    c.strictMono (show (⟨1, by omega⟩ : Fin _) < ⟨2, by omega⟩ from Nat.lt_succ_self 1)
  let B := T ⧸ p₀.asIdeal
  let π := Ideal.Quotient.mk p₀.asIdeal
  let j : A →ₐ[ZMod p] B :=
    ((Ideal.Quotient.mkₐ K p₀.asIdeal).restrictScalars (ZMod p)).comp Algebra.TensorProduct.includeRight
  let s := p₁.asIdeal.map π; let t := p₂.asIdeal.map π
  have : s.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by simpa [π] using h01.le)
  have : t.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by simpa [π] using h01.le.trans h12.le)
  have hlt {I J : Ideal T} (h0 : p₀.asIdeal ≤ I) (h : I < J) : I.map π < J.map π :=
    lt_of_le_of_ne (Ideal.map_mono h.le) fun e => h.ne <| by
      simpa [π, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        Ideal.mk_ker, sup_eq_left.mpr h0, sup_eq_left.mpr (h0.trans h.le)] using congrArg (Ideal.comap π) e
  have hs : (⊥ : Ideal B) < s := by simpa [π, Ideal.map_quotient_self] using hlt le_rfl h01
  obtain ⟨m, hm, htm⟩ := t.exists_le_maximal Ideal.IsPrime.ne_top'
  have : m.IsMaximal := hm
  have hheight : ¬ m.height ≤ 1 := fun h => hs.ne' <| Ideal.height_eq_zero_iff_eq_bot.mp
    (by simpa using (Ideal.height_le_iff.mp h) s inferInstance ((hlt h01.le h12).trans_le htm))
  exact domain_aux N j m hheight fun {D} _ _ _ _ u v h => Ideal.Quotient.algHom_ext K <|
    Algebra.TensorProduct.ext (AlgHom.ext fun r => (u.commutes r).trans (v.commutes r).symm) h
