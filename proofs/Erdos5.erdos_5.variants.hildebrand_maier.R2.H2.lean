import OMAReductions.R_Erdos5_erdos_5_variants_hildebrand_maier_R2
import Mathlib

/-! Step H2 of reduction Erdos5.erdos_5.variants.hildebrand_maier.R2: an admissible family with small marked ratio.
The development below is from the Lean formalization OAI.NumberTheory.PrimeGaps by OpenAI
(github.com/openai/math, Apache License 2.0), ported to this Mathlib with small edits (lemma renames),
restricted to the declarations this step needs, with identifiers shortened and whitespace compressed
to fit the size cap. No statement was changed. -/

section
end
section
end
section
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable def c9 (R:ℝ) (hR:2 ≤ R) :
    ContDiffBump ((R + 1) / 2) where
  rIn:=(R - 1) / 2
  rOut:=R / 2
  rIn_pos:=by linarith
  rIn_lt_rOut:=by linarith
noncomputable def aF (R:ℝ) (hR:2 ≤ R) (u:ℝ):ℝ :=
  c9 R hR u / u
theorem jB {R:ℝ} (hR:2 ≤ R) {u:ℝ}
    (hu:u ≤ 1 / 2):c9 R hR u = 0:=by
  apply ContDiffBump.zero_of_le_dist
  change R / 2 ≤ dist u ((R + 1) / 2)
  rw [Real.dist_eq,abs_of_nonpos (by linarith:u - (R + 1) / 2 ≤ 0)]
  linarith
theorem jg {R:ℝ} (hR:2 ≤ R) {u:ℝ}
    (hu:2 * R ≤ u):c9 R hR u = 0:=by
  apply ContDiffBump.zero_of_le_dist
  change R / 2 ≤ dist u ((R + 1) / 2)
  rw [Real.dist_eq,abs_of_nonneg (by linarith:0 ≤ u - (R + 1) / 2)]
  linarith
theorem cW {R:ℝ} (hR:2 ≤ R) {u:ℝ}
    (hu:u ≤ 1 / 2):aF R hR u = 0:=by
  simp [aF,jB hR hu]
theorem jh {R:ℝ} (hR:2 ≤ R) {u:ℝ}
    (hu:2 * R ≤ u):aF R hR u = 0:=by
  simp [aF,jg hR hu]
theorem f9 {R:ℝ} (hR:2 ≤ R) {u:ℝ}
    (hu:u ∈ Icc 1 R):aF R hR u = u⁻¹:=by
  have hb:c9 R hR u = 1:=by
    apply ContDiffBump.one_of_mem_closedBall
    change dist u ((R + 1) / 2) ≤ (R - 1) / 2
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [hu.1,hu.2]
  simp [aF,hb]
theorem gd {R:ℝ} (hR:2 ≤ R) (u:ℝ) :
    0 ≤ aF R hR u:=by
  by_cases hu:u ≤ 1 / 2
  · rw [cW hR hu]
  · exact div_nonneg (ContDiffBump.nonneg _) (by linarith)
theorem cQ {R:ℝ} (hR:2 ≤ R) :
    ContDiff ℝ ∞ (aF R hR):=by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu:u = 0
  · subst u
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds (show (0:ℝ) < 1 / 2 by norm_num)] with x hx
    exact cW hR hx.le
  · exact (ContDiffBump.contDiffAt _).div contDiffAt_id hu
theorem dD {R:ℝ} (hR:2 ≤ R) :
    HasCompactSupport (aF R hR):=by
  unfold aF
  simp only [div_eq_mul_inv]
  exact ((c9 R hR).hasCompactSupport.mul_right (f':=fun u:ℝ=>u⁻¹))
theorem jo {R:ℝ} (hR:2 ≤ R) :
    Integrable (aF R hR) :=
  (cQ hR).continuous.integrable_of_hasCompactSupport
    (dD hR)
theorem g7 {R:ℝ} (hR:2 ≤ R) :
    Integrable (fun u=>aF R hR u ^ 2):=by
  apply ((cQ hR).continuous.pow 2).integrable_of_hasCompactSupport
  simpa only [pow_two] using (dD hR).mul_right
theorem gJ {R:ℝ} (hR:2 ≤ R) :
    Integrable (fun u=>u * aF R hR u ^ 2):=by
  apply (continuous_id.mul ((cQ hR).continuous.pow 2)).integrable_of_hasCompactSupport
  apply HasCompactSupport.mul_left
  simpa only [pow_two] using (dD hR).mul_right
theorem d9 {R:ℝ} (hR:2 ≤ R) :
    Real.log R ≤ ∫ u,aF R hR u:=by
  have h1:(1:ℝ) ≤ R:=by linarith
  have heq:(∫ u in (1:ℝ)..R,aF R hR u) = Real.log R:=by
    rw [intervalIntegral.integral_congr (g:=fun u:ℝ=>u⁻¹) (by
      intro u hu
      rw [uIcc_of_le h1] at hu
      exact f9 hR hu)]
    simpa using integral_inv_of_pos (by norm_num:(0:ℝ) < 1) (by linarith:0 < R)
  rw [← heq,intervalIntegral.integral_of_le h1]
  exact setIntegral_le_integral (jo hR)
    (Filter.Eventually.of_forall (gd hR))
theorem i6 {R:ℝ} (hR:2 ≤ R) :
    0 < ∫ u,aF R hR u ^ 2:=by
  apply integral_pos_of_integrable_nonneg_nonzero
    ((cQ hR).continuous.pow 2) (g7 hR)
      (fun u=>sq_nonneg _) (x:=1)
  have h:=f9 hR (show (1:ℝ) ∈ Icc 1 R by constructor <;> linarith)
  simp [h]
theorem iw {R:ℝ} (hR:2 ≤ R) :
    (∫ u,u * aF R hR u ^ 2) ≤ Real.log (4 * R):=by
  have heq:(∫ u in (1/2:ℝ)..(2*R),u * aF R hR u ^ 2) =
      ∫ u,u * aF R hR u ^ 2:=by
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro u hu
    constructor
    · by_contra hx
      have hz:=cW hR (le_of_not_gt hx)
      exact hu (by simp [hz])
    · by_contra hx
      have hz:=jh hR (le_of_not_ge hx)
      exact hu (by simp [hz])
  rw [← heq]
  calc
    _ ≤ ∫ u in (1/2:ℝ)..(2*R),u⁻¹:=by
      apply intervalIntegral.integral_mono_on (by linarith)
        (gJ hR).intervalIntegrable
      · apply intervalIntegral.intervalIntegrable_inv (f:=fun u:ℝ=>u)
        · intro u hu
          rw [uIcc_of_le (by linarith:(1/2:ℝ) ≤ 2*R)] at hu
          linarith [hu.1]
        · exact continuous_id.continuousOn
      · intro u hu
        have hup:0 < u:=by linarith [hu.1]
        have hb0:0 ≤ c9 R hR u:=ContDiffBump.nonneg _
        have hb1:c9 R hR u ≤ 1:=ContDiffBump.le_one _
        calc
          u * aF R hR u ^ 2 = c9 R hR u ^ 2 / u:=by
            dsimp [aF]
            field_simp
          _ ≤ 1 / u:=div_le_div_of_nonneg_right (by nlinarith) hup.le
          _ = _:=one_div u
    _ = _:=by
      rw [integral_inv_of_pos (by norm_num:(0:ℝ) < 1/2) (by linarith:0 < 2*R)]
      congr 1
      ring
theorem gC {lambda R:ℝ}
    (aR:0 < lambda) (hR:2 ≤ R) :
    ∃ g:ℝ → ℝ,ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      tsupport g ⊆ Ioi 0 ∧ (∀ u,0 ≤ g u) ∧
      (∫ u,g u ^ 2) = 1 ∧ (∫ u,g u) = Real.sqrt lambda ∧
      (∫ u,u * g u ^ 2) = lambda * (∫ u,u * aF R hR u ^ 2) /
        (∫ u,aF R hR u) ^ 2:=by
  let A:ℝ:=∫ u,aF R hR u
  let Q:ℝ:=∫ u,aF R hR u ^ 2
  let B:ℝ:=∫ u,u * aF R hR u ^ 2
  have hA:0 < A:=lt_of_lt_of_le (Real.log_pos (by linarith:1 < R))
    (d9 hR)
  have hQ:0 < Q:=i6 hR
  have hroot:0 < Real.sqrt lambda:=Real.sqrt_pos.2 aR
  have nS:=Real.sq_sqrt aR.le
  let a:ℝ:=A / (Real.sqrt lambda * Q)
  let b:ℝ:=A ^ 2 / (lambda * Q)
  have ha:0 < a:=by dsimp [a]; positivity
  have hb:0 < b:=by dsimp [b]; positivity
  let g:ℝ → ℝ:=fun u=>a * aF R hR (b * u)
  have hsmooth:ContDiff ℝ ∞ g :=
    contDiff_const.mul ((cQ hR).comp (contDiff_const.mul contDiff_id))
  have hcompact:HasCompactSupport g:=by
    exact ((dD hR).comp_smul hb.ne').mul_left
  have hsupp:tsupport g ⊆ Ioi 0:=by
    have hs:tsupport g ⊆ Ici ((1/2) / b):=by
      apply closure_minimal _ isClosed_Ici
      intro u hu
      by_contra hn
      have hub:b * u ≤ 1/2:=by
        have:=(lt_div_iff₀ hb).mp (lt_of_not_ge hn)
        nlinarith
      exact hu (by dsimp [g]; rw [cW hR hub,mul_zero])
    intro u hu
    exact lt_of_lt_of_le (by positivity:(0:ℝ) < (1/2)/b) (hs hu)
  have pH:(∫ u,g u) = a * b⁻¹ * A:=by
    dsimp only [g]
    rw [integral_const_mul,Measure.integral_comp_mul_left]
    rw [abs_of_pos (inv_pos.mpr hb)]
    simp only [smul_eq_mul,A]
    ring
  have pI:(∫ u,g u ^ 2) = a ^ 2 * b⁻¹ * Q:=by
    simp only [g,mul_pow]
    rw [integral_const_mul]
    change a ^ 2 * (∫ u,(fun x=>aF R hR x ^ 2) (b * u)) = _
    rw [Measure.integral_comp_mul_left (fun x=>aF R hR x ^ 2) b,
      abs_of_pos (inv_pos.mpr hb)]
    simp only [smul_eq_mul,Q]
    ring
  have qo:(∫ u,u * g u ^ 2) = (a ^ 2 / b) * b⁻¹ * B:=by
    calc
      _ = ∫ u,(a ^ 2 / b) * ((b * u) * aF R hR (b * u) ^ 2):=by
        apply integral_congr_ae
        filter_upwards [] with u
        dsimp only [g]
        field_simp
      _ = _:=by
        rw [integral_const_mul]
        change (a ^ 2 / b) * (∫ u,(fun x=>x * aF R hR x ^ 2) (b * u)) = _
        rw [Measure.integral_comp_mul_left (fun x=>x * aF R hR x ^ 2) b,
          abs_of_pos (inv_pos.mpr hb)]
        simp only [smul_eq_mul,B]
        ring
  refine ⟨g,hsmooth,hcompact,hsupp,(fun u=>mul_nonneg ha.le (gd hR _)),?_,?_,?_⟩
  · rw [pI]
    dsimp only [a,b]
    field_simp
    nlinarith [nS]
  · rw [pH]
    dsimp only [a,b]
    field_simp
    nlinarith [nS]
  · rw [qo]
    change (a ^ 2 / b) * b⁻¹ * B = lambda * B / A ^ 2
    dsimp only [a,b]
    field_simp
    rw [nS]
theorem gQ {lambda beta:ℝ}
    (aR:0 < lambda) (pQ:0 < beta) :
    ∃ g:ℝ → ℝ,ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      tsupport g ⊆ Ioi 0 ∧ (∀ u,0 ≤ g u) ∧
      (∫ u,g u ^ 2) = 1 ∧ (∫ u,g u) = Real.sqrt lambda ∧
      (∫ u,u * g u ^ 2) < beta:=by
  let t:ℝ:=max (Real.log 4) (2 * lambda / beta) + 1
  have oW:Real.log 4 < t:=by dsimp [t]; linarith [le_max_left (Real.log 4) (2*lambda/beta)]
  have o8:2 * lambda / beta < t:=by dsimp [t]; linarith [le_max_right (Real.log 4) (2*lambda/beta)]
  have htpos:0 < t:=lt_trans (Real.log_pos (by norm_num:(1:ℝ) < 4)) oW
  let R:ℝ:=Real.exp t
  have hR:2 ≤ R:=by
    have:4 < R:=by
      dsimp [R]
      rw [← Real.exp_log (by norm_num:(0:ℝ) < 4)]
      exact Real.exp_lt_exp.mpr oW
    linarith
  obtain ⟨g,hgs,hgc,hgp,hgn,hg2,hg1,hgB⟩ :=
    gC aR hR
  refine ⟨g,hgs,hgc,hgp,hgn,hg2,hg1,?_⟩
  rw [hgB]
  have hA:t ≤ ∫ u,aF R hR u:=by
    simpa only [R,Real.log_exp] using d9 hR
  have hB:(∫ u,u * aF R hR u ^ 2) ≤ Real.log 4 + t:=by
    convert iw hR using 1
    rw [Real.log_mul (by norm_num:(4:ℝ) ≠ 0) (by exact (Real.exp_pos t).ne':R ≠ 0)]
    simp only [R,Real.log_exp]
  apply (div_lt_iff₀ (sq_pos_of_pos (htpos.trans_le hA))).mpr
  have hva:2 * lambda < t * beta:=(div_lt_iff₀ pQ).mp o8
  have hsq:t ^ 2 ≤ (∫ u,aF R hR u) ^ 2:=by nlinarith
  have hBt:(∫ u,u * aF R hR u ^ 2) < 2 * t:=by linarith
  nlinarith
noncomputable def aO (g:ℝ → ℝ) (k:ℝ) (u:ℝ):ℝ :=
  k * g (k * u) ^ 2
noncomputable def bC (g:ℝ → ℝ) (k:ℝ) (j:ℕ) (t:Fin j → ℝ):ℝ :=
  ∏ i,Real.sqrt k * g (k * t i)
noncomputable def aE (p:ℝ → ℝ) (j:ℕ) (t:Fin j → ℝ):ℝ :=
  ∏ i,p (t i)
def aD {j:ℕ} (t:Fin j → ℝ):ℝ:=∑ i,t i
theorem gO (g:ℝ → ℝ) {k:ℝ} (hk:0 ≤ k)
    (j:ℕ) (t:Fin j → ℝ) :
    bC g k j t ^ 2 = aE (aO g k) j t:=by
  simp only [bC,aE,← Finset.prod_pow,mul_pow,
    Real.sq_sqrt hk,aO]
theorem dK {g:ℝ → ℝ} {k:ℝ} (hk:0 < k)
    (hg:(∫ u,g u ^ 2) = 1):(∫ u,aO g k u) = 1:=by
  unfold aO
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun u=>g u ^ 2) k,
    abs_of_pos (inv_pos.mpr hk),smul_eq_mul,hg]
  field_simp
theorem eO (g:ℝ → ℝ) {k:ℝ} (hk:0 < k) :
    (∫ u,u * aO g k u) = (∫ u,u * g u ^ 2) / k:=by
  calc
    _ = ∫ u,(k * u) * g (k * u) ^ 2:=by
      apply integral_congr_ae
      filter_upwards [] with u
      dsimp [aO]
      ring
    _ = _:=by
      rw [Measure.integral_comp_mul_left (fun u=>u * g u ^ 2) k,
        abs_of_pos (inv_pos.mpr hk),smul_eq_mul]
      ring
theorem dL {p:ℝ → ℝ} (hp:(∫ u,p u) = 1) (j:ℕ) :
    (∫ t:Fin j → ℝ,aE p j t) = 1:=by
  simp only [aE,integral_fintype_prod_volume_eq_pow,hp,one_pow]
theorem dN {p:ℝ → ℝ} (hp:∀ u,0 ≤ p u)
    (j:ℕ) (t:Fin j → ℝ):0 ≤ aE p j t :=
  Finset.prod_nonneg fun i _=>hp (t i)
theorem dY {p:ℝ → ℝ} (hp:HasCompactSupport p) (j:ℕ) :
    HasCompactSupport (aE p j):=by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi fun _=>hp)
  intro t ht i _
  exact subset_closure (show t i ∈ Function.support p from
    (Finset.prod_ne_zero_iff.mp ht) i (Finset.mem_univ i))
theorem f6 {p:ℝ → ℝ} (hp:Continuous p) (j:ℕ) :
    Continuous (aE p j):=by
  unfold aE
  fun_prop
theorem dG {p:ℝ → ℝ} (hp:Continuous p)
    (hpc:HasCompactSupport p) (j:ℕ):Integrable (aE p j) :=
  (f6 hp j).integrable_of_hasCompactSupport (dY hpc j)
theorem bF {p:ℝ → ℝ} {j:ℕ} (hp:Continuous p)
    (hpc:HasCompactSupport p) {P:(Fin j → ℝ) → ℝ} (hP:Continuous P) :
    Integrable (fun t=>P t * aE p j t) :=
  (hP.mul (f6 hp j)).integrable_of_hasCompactSupport
    ((dY hpc j).mul_left)
theorem i7 {p f:ℝ → ℝ} {j:ℕ}
    (i:Fin j) (t:Fin j → ℝ) :
    f (t i) * aE p j t =
      ∏ l,(if l = i then f (t l) else 1) * p (t l):=by
  rw [Finset.prod_mul_distrib]
  simp [aE]
theorem i9 {p f:ℝ → ℝ} {j:ℕ}
    (i l:Fin j) (hil:i ≠ l) (t:Fin j → ℝ) :
    (f (t i) * f (t l)) * aE p j t =
      ∏ a,(if a = i then f (t a) else if a = l then f (t a) else 1) * p (t a):=by
  have hf:(fun a:Fin j=>if a = i then f (t a) else if a = l then f (t a) else 1) =
      fun a=>(if a = i then f (t a) else 1) * (if a = l then f (t a) else 1):=by
    funext a
    by_cases hai:a = i
    · subst a
      simp [hil]
    · simp [hai]
  rw [Finset.prod_mul_distrib,hf,Finset.prod_mul_distrib]
  simp [aE]
theorem fO {p f:ℝ → ℝ} {j:ℕ}
    (hp:(∫ u,p u) = 1) (i:Fin j) :
    (∫ t:Fin j → ℝ,f (t i) * aE p j t) = ∫ u,f u * p u:=by
  simp only [i7]
  rw [integral_fintype_prod_volume_eq_prod
    (fun l u=>(if l = i then f u else 1) * p u)]
  have hf:(fun l:Fin j=>∫ u:ℝ,(if l = i then f u else 1) * p u) =
      fun l=>if l = i then ∫ u,f u * p u else 1:=by
    funext l
    split_ifs with hl
    · rfl
    · simpa only [one_mul] using hp
  rw [hf]
  simp
theorem f5 {p f:ℝ → ℝ} {j:ℕ}
    (hp:(∫ u,p u) = 1) (i l:Fin j) (hil:i ≠ l) :
    (∫ t:Fin j → ℝ,(f (t i) * f (t l)) * aE p j t) =
      (∫ u,f u * p u)^2:=by
  simp only [i9 i l hil]
  rw [integral_fintype_prod_volume_eq_prod
    (fun a u=>(if a = i then f u else if a = l then f u else 1) * p u)]
  have hf:(fun a:Fin j=>∫ u:ℝ,
      (if a = i then f u else if a = l then f u else 1) * p u) =
      fun a=>(if a = i then ∫ u,f u * p u else 1) *
        (if a = l then ∫ u,f u * p u else 1):=by
    funext a
    by_cases hai:a = i
    · subst a
      simp [hil]
    · by_cases hal:a = l
      · subst a
        simp [hil.symm]
      · simp [hai,hal,hp]
  rw [hf,Finset.prod_mul_distrib]
  simp [pow_two]
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
theorem jL {p:ℝ → ℝ} (hp:Continuous p)
    (hpc:HasCompactSupport p) (hpi:(∫ u,p u) = 1) :
    (∫ u,(u - ∫ v,v * p v) * p u) = 0:=by
  simp only [sub_mul]
  have hp0:Integrable p:=hp.integrable_of_hasCompactSupport hpc
  have hp1:Integrable (fun u=>u * p u) :=
    (continuous_id.mul hp).integrable_of_hasCompactSupport hpc.mul_left
  rw [integral_sub hp1 (hp0.const_mul _),integral_const_mul,hpi]
  ring
theorem gR {p:ℝ → ℝ} (hp:Continuous p)
    (hpc:HasCompactSupport p) (hpi:(∫ u,p u) = 1) (j:ℕ) :
    (∫ t:Fin j → ℝ,(aD t - (j:ℝ) * ∫ u,u * p u)^2 *
      aE p j t) = (j:ℝ) * ∫ u,(u - ∫ v,v * p v)^2 * p u:=by
  let m:ℝ:=∫ u,u * p u
  have hexpand (t:Fin j → ℝ) :
      (aD t - (j:ℝ) * m)^2 * aE p j t =
      ∑ i,∑ l,((t i - m) * (t l - m)) * aE p j t:=by
    have hs:aD t - (j:ℝ) * m = ∑ i:Fin j,(t i - m):=by
      simp [aD,Finset.sum_sub_distrib]
    rw [hs,pow_two,Finset.sum_mul]
    simp only [Finset.mul_sum,Finset.sum_mul]
  change (∫ t:Fin j → ℝ,(aD t - (j:ℝ) * m)^2 *
    aE p j t) = (j:ℝ) * ∫ u,(u - m)^2 * p u
  simp only [hexpand]
  have hint (i l:Fin j):Integrable (fun t:Fin j → ℝ =>
      ((t i - m) * (t l - m)) * aE p j t) :=
    bF hp hpc (by fun_prop)
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun l _=>hint i l))]
  simp only [integral_finsetSum _ (fun l _=>hint _ l)]
  have hterm (i l:Fin j) :
      (∫ t:Fin j → ℝ,((t i - m) * (t l - m)) * aE p j t) =
      if l = i then ∫ u,(u - m)^2 * p u else 0:=by
    split_ifs with hli
    · subst l
      simpa only [← pow_two] using
        (fO (f:=fun u=>(u-m)^2) hpi i)
    · rw [f5 (f:=fun u=>u-m) hpi i l (Ne.symm hli),
        jL hp hpc hpi]
      norm_num
  simp only [hterm]
  simp [m]
theorem dH {g:ℝ → ℝ} (hg:Continuous g) (k:ℝ) :
    Continuous (aO g k):=by
  unfold aO
  fun_prop
theorem dM {g:ℝ → ℝ} (hg:HasCompactSupport g)
    {k:ℝ} (hk:k ≠ 0):HasCompactSupport (aO g k):=by
  have hh:HasCompactSupport (fun u=>g (k*u)^2):=by
    have hh:=(hg.comp_smul hk).mul_right (f':=fun u=>g (k*u))
    change HasCompactSupport (fun u=>g (k*u) * g (k*u)) at hh
    simpa only [pow_two] using hh
  exact hh.mul_left
theorem jc (g:ℝ → ℝ) {k:ℝ} (hk:0 < k) :
    (∫ u,(u - (∫ v,v * g v^2)/k)^2 * aO g k u) =
      (∫ u,(u - ∫ v,v * g v^2)^2 * g u^2) / k^2:=by
  let m:ℝ:=∫ u,u * g u^2
  calc
    _ = k⁻¹ * ∫ u,(k*u - m)^2 * g (k*u)^2:=by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with u
      dsimp only [aO]
      change (u - m / k)^2 * (k * g (k*u)^2) = _
      field_simp
    _ = _:=by
      rw [Measure.integral_comp_mul_left (fun u=>(u-m)^2 * g u^2) k,
        abs_of_pos (inv_pos.mpr hk),smul_eq_mul]
      dsimp only [m]
      ring
theorem jS {p chi:ℝ → ℝ} (hp:Continuous p)
    (hpc:HasCompactSupport p) (hpn:∀ u,0 ≤ p u) (hpi:(∫ u,p u) = 1)
    (bU:Continuous chi) (cV:∀ s,0 ≤ chi s) (cO:∀ s,chi s ≤ 1)
    {beta d:ℝ} (hd:0 < d) (hflat:∀ s ≤ beta,chi s = 1)
    (j:ℕ) (pU:(j:ℝ) * (∫ u,u*p u) + d ≤ beta) :
    1 - ((j:ℝ) * ∫ u,(u - ∫ v,v*p v)^2 * p u) / d^2 ≤
      ∫ t:Fin j → ℝ,aE p j t * chi (aD t)^2:=by
  let m:ℝ:=(j:ℝ) * (∫ u,u*p u)
  have hD:=dG hp hpc j
  have hC:Integrable (fun t:Fin j → ℝ =>
      aE p j t * chi (aD t)^2):=by
    simpa only [mul_comm] using
      (bF hp hpc
        (P:=fun t:Fin j → ℝ=>chi (aD t)^2) (by
          unfold aD
          fun_prop))
  have hV:Integrable (fun t:Fin j → ℝ =>
      (aD t - m)^2 * aE p j t) :=
    bF hp hpc (by unfold aD; fun_prop)
  have hle (t:Fin j → ℝ) :
      aE p j t - aE p j t * chi (aD t)^2 ≤
        ((aD t - m)^2 * aE p j t) / d^2:=by
    have m8:=dN hpn j t
    have hc0:=cV (aD t)
    have hc1:=cO (aD t)
    by_cases ht:aD t ≤ beta
    · rw [hflat _ ht]
      simpa only [one_pow,mul_one,sub_self] using
        (div_nonneg (mul_nonneg (sq_nonneg _) m8) (sq_nonneg d))
    · have hdm:d ≤ aD t - m:=by dsimp only [m]; linarith
      have hd2:0 < d^2:=sq_pos_of_pos hd
      apply (le_div_iff₀ hd2).mpr
      have hc2:0 ≤ chi (aD t)^2:=sq_nonneg _
      have hv2:d^2 ≤ (aD t - m)^2:=by nlinarith
      calc
        _ ≤ aE p j t * d^2 :=
          mul_le_mul_of_nonneg_right (sub_le_self _ (mul_nonneg m8 hc2)) hd2.le
        _ ≤ _:=by nlinarith [mul_le_mul_of_nonneg_left hv2 m8]
  have hint:=integral_mono (hD.sub hC) (hV.div_const (d^2)) hle
  dsimp only [Pi.sub_apply] at hint
  rw [integral_sub hD hC,dL hpi,integral_div] at hint
  change 1 - _ ≤ (∫ t:Fin j → ℝ,
    (aD t - (j:ℝ)*(∫ u,u*p u))^2 * aE p j t) / d^2 at hint
  rw [gR hp hpc hpi] at hint
  linarith
theorem lO {p chi:ℝ → ℝ} (hp:Continuous p)
    (hpc:HasCompactSupport p) (hpn:∀ u,0 ≤ p u) (hpi:(∫ u,p u) = 1)
    (bU:Continuous chi) (cV:∀ s,0 ≤ chi s) (cO:∀ s,chi s ≤ 1) (j:ℕ) :
    (∫ t:Fin j → ℝ,aE p j t * chi (aD t)^2) ≤ 1:=by
  rw [← dL hpi j]
  apply integral_mono
  · simpa only [mul_comm] using
      (bF hp hpc
        (P:=fun t:Fin j → ℝ=>chi (aD t)^2) (by
          unfold aD
          fun_prop))
  · exact dG hp hpc j
  · intro t
    have hc0:=cV (aD t)
    have hc1:=cO (aD t)
    have hc2:chi (aD t)^2 ≤ 1:=by nlinarith
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hc2 (dN hpn j t)
noncomputable def cZ (beta gamma:ℝ) (s:ℝ):ℝ :=
  1 - Real.smoothTransition ((s-beta)/(gamma-beta))
theorem k3 (beta gamma:ℝ):ContDiff ℝ ∞ (cZ beta gamma):=by
  unfold cZ
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))
theorem k4 (beta gamma s:ℝ):0 ≤ cZ beta gamma s :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)
theorem k5 (beta gamma s:ℝ):cZ beta gamma s ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)
theorem k6 {beta gamma s:ℝ} (hbg:beta < gamma) (hs:s ≤ beta) :
    cZ beta gamma s = 1:=by
  unfold cZ
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hs) (sub_pos.mpr hbg).le),sub_zero]
theorem kH {beta gamma s:ℝ} (hbg:beta < gamma) (hs:gamma ≤ s) :
    cZ beta gamma s = 0:=by
  unfold cZ
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hbg)).mpr (by linarith))]
  ring
noncomputable def bY (g chi:ℝ → ℝ) (k s:ℝ):ℝ :=
  ∫ u,g u * chi (s+u/k)
theorem f7 {g chi:ℝ → ℝ} (hg:Continuous g)
    (hgc:HasCompactSupport g) (bU:Continuous chi) (k:ℝ) :
    Continuous (bY g chi k):=by
  rw [← continuousOn_univ]
  apply continuousOn_integral_of_compact_support hgc
  · exact (show Continuous (Function.uncurry fun s u:ℝ=>g u * chi (s+u/k)) by
      unfold Function.uncurry
      fun_prop).continuousOn
  · intro s u _ hu
    rw [image_eq_zero_of_notMem_tsupport hu,zero_mul]
theorem jM {g chi:ℝ → ℝ} (hg:Continuous g)
    (hgc:HasCompactSupport g) (bU:Continuous chi) (k s:ℝ) :
    Integrable (fun u=>g u * chi (s+u/k)) :=
  (hg.mul (bU.comp (by fun_prop))).integrable_of_hasCompactSupport hgc.mul_right
theorem g5 {g chi:ℝ → ℝ} (hg:∀ u,0 ≤ g u)
    (bU:∀ s,0 ≤ chi s) (k s:ℝ):0 ≤ bY g chi k s :=
  integral_nonneg fun u=>mul_nonneg (hg u) (bU _)
theorem gT {g chi:ℝ → ℝ} (hg:Continuous g)
    (hgc:HasCompactSupport g) (bU:Continuous chi)
    (hgn:∀ u,0 ≤ g u) (cO:∀ s,chi s ≤ 1) (k s:ℝ) :
    bY g chi k s ≤ ∫ u,g u:=by
  apply integral_mono (jM hg hgc bU k s)
    (hg.integrable_of_hasCompactSupport hgc)
  intro u
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (cO _) (hgn u)
theorem kC {g chi:ℝ → ℝ} {k beta B s:ℝ} (hk:0 < k)
    (hB:∀ u ∈ Function.support g,u ≤ B)
    (hflat:∀ x ≤ beta,chi x = 1) (hs:s ≤ beta-B/k) :
    bY g chi k s = ∫ u,g u:=by
  apply integral_congr_ae
  filter_upwards [] with u
  by_cases hu:g u = 0
  · simp only [hu,zero_mul]
  · rw [hflat (s+u/k) ?_,mul_one]
    have hub:=hB u hu
    have hud:=(div_le_div_iff_of_pos_right hk).mpr hub
    linarith
noncomputable def bR (g chi:ℝ → ℝ) (lambda k:ℝ) (j:ℕ) (s:ℝ):ℝ :=
  chi s - (Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda) * bY g chi k s
theorem iz {g chi:ℝ → ℝ} (hg:Continuous g)
    (hgc:HasCompactSupport g) (bU:Continuous chi) (lambda k:ℝ) (j:ℕ) :
    Continuous (bR g chi lambda k j) :=
  bU.sub ((f7 hg hgc bU k).const_mul _)
theorem iE {g chi:ℝ → ℝ} {lambda k:ℝ}
    (aR:0 < lambda) (hk:0 < k) (hg:Continuous g) (hgc:HasCompactSupport g)
    (hgn:∀ u,0 ≤ g u) (hgi:(∫ u,g u) = Real.sqrt lambda)
    (bU:Continuous chi) (cV:∀ s,0 ≤ chi s) (cO:∀ s,chi s ≤ 1)
    (j:ℕ) (hjk:(j:ℝ)+1 ≤ k) (s:ℝ) :
    |bR g chi lambda k j s| ≤ 1:=by
  have hlr:0 < Real.sqrt lambda:=Real.sqrt_pos.mpr aR
  have h0:=g5 hgn cV k s
  have h1:=gT hg hgc bU hgn cO k s
  rw [hgi] at h1
  have ha0:0 ≤ Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda:=by positivity
  have ha1:Real.sqrt (((j:ℝ)+1)/k) ≤ 1:=by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num,by rw [one_pow]; exact (div_le_one hk).mpr hjk⟩
  have hprod:(Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda) * bY g chi k s ≤ 1:=calc
    _ ≤ (Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda) * Real.sqrt lambda :=
      mul_le_mul_of_nonneg_left h1 ha0
    _ = Real.sqrt (((j:ℝ)+1)/k):=div_mul_cancel₀ _ hlr.ne'
    _ ≤ 1:=ha1
  have qw:=mul_nonneg ha0 h0
  unfold bR
  rw [abs_le]
  constructor <;> linarith [cV s,cO s]
theorem jT {g chi:ℝ → ℝ} {lambda k beta B s:ℝ}
    (aR:0 < lambda) (hk:0 < k)
    (hgi:(∫ u,g u) = Real.sqrt lambda)
    (hB:∀ u ∈ Function.support g,u ≤ B) (hB0:0 ≤ B)
    (hflat:∀ x ≤ beta,chi x = 1) (hs:s ≤ beta-B/k) (j:ℕ) :
    bR g chi lambda k j s = 1 - Real.sqrt (((j:ℝ)+1)/k):=by
  unfold bR
  rw [kC hk hB hflat hs,hgi,
    hflat s (by linarith [div_nonneg hB0 hk.le]),
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr aR).ne']
theorem jU {p b:ℝ → ℝ} (hp:Continuous p)
    (hpc:HasCompactSupport p) (hpn:∀ u,0 ≤ p u) (hpi:(∫ u,p u) = 1)
    (hb:Continuous b) (hb1:∀ s,|b s| ≤ 1)
    {beta d eta:ℝ} (hd:0 < d) (qu:0 ≤ eta)
    (hflat:∀ s ≤ beta,b s^2 ≤ eta) (j:ℕ)
    (pU:(j:ℝ) * (∫ u,u*p u) + d ≤ beta) :
    (∫ t:Fin j → ℝ,aE p j t * b (aD t)^2) ≤
      eta + ((j:ℝ) * ∫ u,(u - ∫ v,v*p v)^2 * p u) / d^2:=by
  let m:ℝ:=(j:ℝ) * (∫ u,u*p u)
  have hD:=dG hp hpc j
  have hC:Integrable (fun t:Fin j → ℝ =>
      aE p j t * b (aD t)^2):=by
    simpa only [mul_comm] using
      (bF hp hpc
        (P:=fun t:Fin j → ℝ=>b (aD t)^2) (by
          unfold aD
          fun_prop))
  have hV:Integrable (fun t:Fin j → ℝ =>
      (aD t - m)^2 * aE p j t) :=
    bF hp hpc (by unfold aD; fun_prop)
  have hle (t:Fin j → ℝ) :
      aE p j t * b (aD t)^2 ≤
        eta * aE p j t +
        ((aD t - m)^2 * aE p j t) / d^2:=by
    have m8:=dN hpn j t
    have hvn:0 ≤ ((aD t-m)^2 * aE p j t) / d^2:=by positivity
    by_cases ht:aD t ≤ beta
    · have hb2:=hflat _ ht
      nlinarith [mul_le_mul_of_nonneg_left hb2 m8]
    · have hdm:d ≤ aD t - m:=by dsimp only [m]; linarith
      have hd2:0 < d^2:=sq_pos_of_pos hd
      have hv2:d^2 ≤ (aD t - m)^2:=by nlinarith
      have qC:aE p j t ≤
          ((aD t - m)^2 * aE p j t) / d^2:=by
        apply (le_div_iff₀ hd2).mpr
        nlinarith [mul_le_mul_of_nonneg_left hv2 m8]
      have hb2:b (aD t)^2 ≤ 1:=by
        have:=abs_le.mp (hb1 (aD t))
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hb2 m8,mul_nonneg qu m8]
  have hint:=integral_mono hC ((hD.const_mul eta).add (hV.div_const (d^2))) hle
  dsimp only [Pi.add_apply] at hint
  rw [integral_add (hD.const_mul eta) (hV.div_const (d^2)),integral_const_mul,
    dL hpi,mul_one,integral_div] at hint
  change _ ≤ eta + (∫ t:Fin j → ℝ,
    (aD t - (j:ℝ)*(∫ u,u*p u))^2 * aE p j t) / d^2 at hint
  rwa [gR hp hpc hpi] at hint
theorem eW {g:ℝ → ℝ}
    (hs:Function.support g ⊆ Ioi 0):0 ≤ ∫ u,u * g u^2:=by
  apply integral_nonneg
  intro u
  by_cases hu:g u = 0
  · simp only [hu,zero_pow (by decide:2 ≠ 0),mul_zero,Pi.zero_apply,le_refl]
  · exact mul_nonneg (hs hu).le (sq_nonneg _)
theorem f8 {g:ℝ → ℝ} {k:ℝ} (hk:0 < k)
    (hm:0 ≤ ∫ u,u*g u^2) (j:ℕ) (hjk:(j:ℝ) ≤ k) :
    (j:ℝ) * (∫ u,u * aO g k u) ≤ ∫ u,u*g u^2:=by
  rw [eO g hk]
  have:(j:ℝ) / k ≤ 1:=(div_le_one hk).mpr hjk
  have h:=mul_le_mul_of_nonneg_right this hm
  simpa only [div_mul_eq_mul_div,mul_div_assoc,one_mul] using h
theorem e4 {g:ℝ → ℝ} {k:ℝ} (hk:0 < k)
    (j:ℕ) (hjk:(j:ℝ) ≤ k) :
    (j:ℝ) * (∫ u,(u-∫ v,v * aO g k v)^2 *
      aO g k u) ≤ (∫ u,(u-∫ v,v*g v^2)^2 * g u^2)/k:=by
  rw [eO g hk,jc g hk]
  have hv:0 ≤ ∫ u,(u-∫ v,v*g v^2)^2 * g u^2 :=
    integral_nonneg fun u=>mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hdiv:(j:ℝ) / k^2 ≤ 1/k:=by
    apply (div_le_div_iff₀ (sq_pos_of_pos hk) hk).mpr
    nlinarith
  have h:=mul_le_mul_of_nonneg_right hdiv hv
  simpa only [div_mul_eq_mul_div,mul_div_assoc,one_mul] using h
theorem dS {g chi:ℝ → ℝ} {k beta:ℝ}
    (hk:0 < k) (hg:Continuous g) (hgc:HasCompactSupport g)
    (hgs:Function.support g ⊆ Ioi 0) (hg2:(∫ u,g u^2) = 1)
    (bU:Continuous chi) (cV:∀ s,0 ≤ chi s) (cO:∀ s,chi s ≤ 1)
    (hflat:∀ s ≤ beta,chi s = 1) (hmu:(∫ u,u*g u^2) < beta)
    (j:ℕ) (hjk:(j:ℝ) ≤ k) :
    let d:=beta - ∫ u,u*g u^2
    let v:=∫ u,(u-∫ v,v*g v^2)^2 * g u^2
    1-v/(k*d^2) ≤ (∫ t:Fin j → ℝ,
      aE (aO g k) j t * chi (aD t)^2) ∧
    (∫ t:Fin j → ℝ,
      aE (aO g k) j t * chi (aD t)^2) ≤ 1:=by
  dsimp only
  have hp:=dH hg k
  have hpc:=dM hgc hk.ne'
  have hpn:∀ u,0 ≤ aO g k u:=fun u=>mul_nonneg hk.le (sq_nonneg _)
  have hpi:=dK hk hg2
  constructor
  · have hb:=jS hp hpc hpn hpi bU cV cO
      (sub_pos.mpr hmu) hflat j (by
        have:=f8 hk (eW hgs) j hjk
        linarith)
    have hv:=e4 (g:=g) hk j hjk
    have hd2:0 < (beta - ∫ u,u*g u^2)^2:=sq_pos_of_pos (sub_pos.mpr hmu)
    have hdiv:=div_le_div_of_nonneg_right hv hd2.le
    have heq:(∫ u,(u-∫ v,v*g v^2)^2 * g u^2)/k/(beta-∫ u,u*g u^2)^2 =
      (∫ u,(u-∫ v,v*g v^2)^2 * g u^2)/(k*(beta-∫ u,u*g u^2)^2):=by rw [div_div]
    rw [heq] at hdiv
    linarith
  · exact lO hp hpc hpn hpi bU cV cO j
theorem kJ {k r:ℝ} (hk:0 < k) (hr:0 ≤ r)
    (j:ℕ) (mO:(j:ℝ)+1 ≤ k) (nT:k-r ≤ (j:ℝ)+1) :
    (1-Real.sqrt (((j:ℝ)+1)/k))^2 ≤ (r/k)^2:=by
  have hx:0 ≤ ((j:ℝ)+1)/k:=by positivity
  have hx1:((j:ℝ)+1)/k ≤ 1:=(div_le_one hk).mpr mO
  have hs:Real.sqrt (((j:ℝ)+1)/k)^2 = ((j:ℝ)+1)/k:=Real.sq_sqrt hx
  have hs0:=Real.sqrt_nonneg (((j:ℝ)+1)/k)
  have hs1:Real.sqrt (((j:ℝ)+1)/k) ≤ 1:=(Real.sqrt_le_iff).mpr ⟨by norm_num,by simpa using hx1⟩
  have hxs:((j:ℝ)+1)/k ≤ Real.sqrt (((j:ℝ)+1)/k):=by nlinarith
  have hl:1-r/k ≤ ((j:ℝ)+1)/k:=by
    have:=(div_le_div_iff_of_pos_right hk).mpr nT
    rw [sub_div,div_self hk.ne'] at this
    exact this
  have hrk:0 ≤ r/k:=div_nonneg hr hk.le
  nlinarith
theorem gP {g chi:ℝ → ℝ}
    {lambda k r beta B:ℝ} (aR:0 < lambda) (hk:0 < k) (hr:0 ≤ r)
    (hg:Continuous g) (hgc:HasCompactSupport g)
    (hgs:Function.support g ⊆ Ioi 0) (hgn:∀ u,0 ≤ g u)
    (hg2:(∫ u,g u^2) = 1) (hg1:(∫ u,g u) = Real.sqrt lambda)
    (hB:∀ u ∈ Function.support g,u ≤ B) (hB0:0 ≤ B)
    (bU:Continuous chi) (cV:∀ s,0 ≤ chi s) (cO:∀ s,chi s ≤ 1)
    (hflat:∀ s ≤ beta,chi s = 1) (hmu:(∫ u,u*g u^2) < beta)
    (hBk:B/k ≤ (beta - ∫ u,u*g u^2)/2)
    (j:ℕ) (mO:(j:ℝ)+1 ≤ k) (nT:k-r ≤ (j:ℝ)+1) :
    let d:=beta - ∫ u,u*g u^2
    let v:=∫ u,(u-∫ v,v*g v^2)^2 * g u^2
    (∫ t:Fin j → ℝ,aE (aO g k) j t *
      bR g chi lambda k j (aD t)^2) ≤
      (r/k)^2 + 4*v/(k*d^2):=by
  dsimp only
  let d:ℝ:=beta - ∫ u,u*g u^2
  have hd:0 < d:=sub_pos.mpr hmu
  have hp:=dH hg k
  have hpc:=dM hgc hk.ne'
  have hpn:∀ u,0 ≤ aO g k u:=fun u=>mul_nonneg hk.le (sq_nonneg _)
  have hpi:=dK hk hg2
  have hb:=jU hp hpc hpn hpi
    (iz hg hgc bU lambda k j)
    (iE aR hk hg hgc hgn hg1 bU cV cO j mO)
    (beta:=beta-B/k) (d:=d/2) (div_pos hd (by norm_num)) (sq_nonneg (r/k))
    (fun s hs=>by
      rw [jT aR hk hg1 hB hB0 hflat hs j]
      exact kJ hk hr j mO nT) j (by
      have:=f8 hk (eW hgs) j (by linarith)
      dsimp only [d]
      linarith)
  have hv:=e4 (g:=g) hk j (by linarith)
  have hdiv:=div_le_div_of_nonneg_right hv (sq_nonneg (d/2))
  have heq (v:ℝ):v/k/(d/2)^2 = 4*v/(k*d^2):=by
    field_simp
    norm_num
  rw [heq] at hdiv
  exact hb.trans (add_le_add (le_refl _) hdiv)
noncomputable def alpha (lambda:ℝ) (j:ℕ):ℝ:=lambda^j / j.factorial
theorem e5 {lambda:ℝ} (aR:0 < lambda) (j:ℕ):0 < alpha lambda j :=
  div_pos (pow_pos aR j) (by exact_mod_cast Nat.factorial_pos j)
theorem n8 (lambda:ℝ) (j:ℕ) :
    alpha lambda (j+1) = alpha lambda j * lambda / ((j:ℝ)+1):=by
  unfold alpha
  rw [pow_succ,Nat.factorial_succ]
  push_cast
  rw [div_mul_eq_mul_div,div_div,mul_comm (j.factorial:ℝ)]
theorem kL {lambda k:ℝ} (aR:0 < lambda) (hk:0 < k) (j:ℕ) :
    Real.sqrt (alpha lambda j) * (Real.sqrt k / k) /
      Real.sqrt (alpha lambda (j+1)) = Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda:=by
  have ha:=e5 aR j
  have ha1:=e5 aR (j+1)
  have hlr:=Real.sqrt_pos.mpr aR
  have hkr:=Real.sqrt_pos.mpr hk
  have har:=Real.sqrt_pos.mpr ha
  have qE:=Real.sqrt_pos.mpr ha1
  have hj:0 < (j:ℝ)+1:=by positivity
  have hs:(Real.sqrt (((j:ℝ)+1)/k))^2 = ((j:ℝ)+1)/k :=
    Real.sq_sqrt (div_nonneg hj.le hk.le)
  have heq:(Real.sqrt (alpha lambda j) * (Real.sqrt k / k) /
      Real.sqrt (alpha lambda (j+1)))^2 =
      (Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda)^2:=by
    rw [div_pow,mul_pow,div_pow,Real.sq_sqrt ha.le,Real.sq_sqrt hk.le,
      Real.sq_sqrt ha1.le,div_pow,hs,Real.sq_sqrt aR.le,n8]
    field_simp [ha.ne',hk.ne',aR.ne',hj.ne']
  have hleft:0 ≤ Real.sqrt (alpha lambda j) * (Real.sqrt k / k) /
      Real.sqrt (alpha lambda (j+1)):=by positivity
  have hright:0 ≤ Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda:=by positivity
  nlinarith
theorem lK (g:ℝ → ℝ) (k:ℝ) (j:ℕ) (t:Fin j → ℝ) (u:ℝ) :
    bC g k (j+1) (Fin.snoc t u) = bC g k j t * Real.sqrt k * g (k*u):=by
  unfold bC
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]
  ring
theorem lP (j:ℕ) (t:Fin j → ℝ) (u:ℝ) :
    aD (Fin.snoc t u) = aD t + u:=by
  unfold aD
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]
noncomputable def aP (g chi:ℝ → ℝ) (lambda k r:ℝ)
    (j:ℕ) (t:Fin j → ℝ):ℝ :=
  ((-1:ℝ)^j / (Real.sqrt r * Real.sqrt (alpha lambda j))) *
    bC g k j t * chi (aD t)
noncomputable def aZ {j:ℕ} (f:(Fin (j+1) → ℝ) → ℝ)
    (t:Fin j → ℝ):ℝ:=∫ u:ℝ,f (Fin.snoc t u)
theorem k7 {g chi:ℝ → ℝ} {lambda k r:ℝ}
    (hk:0 < k) (j:ℕ) (t:Fin j → ℝ) :
    aZ (aP g chi lambda k r (j+1)) t =
      ((-1:ℝ)^(j+1) / (Real.sqrt r * Real.sqrt (alpha lambda (j+1)))) *
      bC g k j t * (Real.sqrt k / k) * bY g chi k (aD t):=by
  unfold aZ aP
  simp only [lK,lP]
  let A:=((-1:ℝ)^(j+1) / (Real.sqrt r * Real.sqrt (alpha lambda (j+1)))) *
    bC g k j t * Real.sqrt k
  have heq:(fun u=>((-1:ℝ)^(j+1) / (Real.sqrt r * Real.sqrt (alpha lambda (j+1)))) *
      (bC g k j t * Real.sqrt k * g (k*u)) * chi (aD t+u)) =
      fun u=>A * (g (k*u) * chi (aD t+(k*u)/k)):=by
    funext u
    dsimp only [A]
    rw [mul_div_cancel_left₀ _ hk.ne']
    ring
  rw [heq,integral_const_mul]
  rw [Measure.integral_comp_mul_left (fun u=>g u * chi (aD t+u/k)) k,
    abs_of_pos (inv_pos.mpr hk),smul_eq_mul]
  unfold bY
  dsimp only [A]
  ring
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
theorem d5 (g chi:ℝ → ℝ) {lambda r:ℝ}
    (aR:0 < lambda) (hr:0 < r) (k:ℝ) (j:ℕ) (t:Fin j → ℝ) :
    Real.sqrt (alpha lambda j) * aP g chi lambda k r j t =
      ((-1:ℝ)^j / Real.sqrt r) * bC g k j t * chi (aD t):=by
  have ha:Real.sqrt (alpha lambda j) ≠ 0:=(Real.sqrt_pos.mpr (e5 aR j)).ne'
  have hr0:Real.sqrt r ≠ 0:=(Real.sqrt_pos.mpr hr).ne'
  unfold aP
  field_simp
theorem e6 (g chi:ℝ → ℝ) {lambda k r:ℝ}
    (aR:0 < lambda) (hk:0 < k) (hr:0 < r) (j:ℕ) (t:Fin j → ℝ) :
    Real.sqrt (alpha lambda j) *
      (aP g chi lambda k r j t +
        aZ (aP g chi lambda k r (j+1)) t) =
      ((-1:ℝ)^j / Real.sqrt r) * bC g k j t *
        bR g chi lambda k j (aD t):=by
  rw [mul_add,d5 g chi aR hr,k7 hk]
  have hr0:Real.sqrt r ≠ 0:=(Real.sqrt_pos.mpr hr).ne'
  have ha1:Real.sqrt (alpha lambda (j+1)) ≠ 0 :=
    (Real.sqrt_pos.mpr (e5 aR (j+1))).ne'
  have hratio:=kL aR hk j
  unfold bR
  rw [← hratio,pow_succ]
  field_simp
  ring
theorem kD (j:ℕ):((-1:ℝ)^j)^2 = 1:=by
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  simp
theorem l9 (g chi:ℝ → ℝ) {lambda r k:ℝ}
    (aR:0 < lambda) (hr:0 < r) (hk:0 ≤ k) (j:ℕ) (t:Fin j → ℝ) :
    alpha lambda j * aP g chi lambda k r j t^2 =
      (1/r) * (aE (aO g k) j t * chi (aD t)^2):=by
  have h:=congrArg (fun x:ℝ=>x^2) (d5 g chi aR hr k j t)
  simp only [mul_pow,div_pow,Real.sq_sqrt (e5 aR j).le,
    Real.sq_sqrt hr.le,gO g hk,kD] at h
  simpa only [mul_assoc] using h
theorem kM (g chi:ℝ → ℝ) {lambda r k:ℝ}
    (aR:0 < lambda) (hr:0 < r) (hk:0 < k) (j:ℕ) (t:Fin j → ℝ) :
    alpha lambda j * (aP g chi lambda k r j t +
      aZ (aP g chi lambda k r (j+1)) t)^2 =
      (1/r) * (aE (aO g k) j t *
        bR g chi lambda k j (aD t)^2):=by
  have h:=congrArg (fun x:ℝ=>x^2) (e6 g chi aR hk hr j t)
  simp only [mul_pow,div_pow,Real.sq_sqrt (e5 aR j).le,
    Real.sq_sqrt hr.le,gO g hk.le,kD] at h
  simpa only [mul_assoc] using h
noncomputable def cw {j:ℕ} (f:(Fin j → ℝ) → ℝ):ℝ:=∫ t,f t^2
theorem nC {j:ℕ} (f:(Fin j → ℝ) → ℝ):0 ≤ cw f :=
  integral_nonneg fun t=>sq_nonneg (f t)
theorem iF (g chi:ℝ → ℝ) {lambda r k:ℝ}
    (aR:0 < lambda) (hr:0 < r) (hk:0 ≤ k) (j:ℕ) :
    alpha lambda j * cw (aP g chi lambda k r j) =
      (1/r) * (∫ t:Fin j → ℝ,
        aE (aO g k) j t * chi (aD t)^2):=by
  unfold cw
  rw [← integral_const_mul,← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (l9 g chi aR hr hk j))
theorem jN (g chi:ℝ → ℝ) {lambda r k:ℝ}
    (aR:0 < lambda) (hr:0 < r) (hk:0 < k) (j:ℕ) :
    alpha lambda j * cw (fun t=>aP g chi lambda k r j t +
      aZ (aP g chi lambda k r (j+1)) t) =
      (1/r) * (∫ t:Fin j → ℝ,aE (aO g k) j t *
        bR g chi lambda k j (aD t)^2):=by
  unfold cw
  rw [← integral_const_mul,← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (kM g chi aR hr hk j))
theorem j9 (g chi:ℝ → ℝ) {lambda r k:ℝ}
    (aR:0 < lambda) (hr:0 < r) (hk:0 < k) (j:ℕ) (t:Fin j → ℝ) :
    alpha lambda j * (aZ (aP g chi lambda k r (j+1)) t)^2 =
      (1/r) * (aE (aO g k) j t *
        ((Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda) *
          bY g chi k (aD t))^2):=by
  have heq:Real.sqrt (alpha lambda j) *
      aZ (aP g chi lambda k r (j+1)) t =
      - (((-1:ℝ)^j / Real.sqrt r) * bC g k j t *
        ((Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda) *
          bY g chi k (aD t))):=by
    calc
      _ = Real.sqrt (alpha lambda j) * (aP g chi lambda k r j t +
        aZ (aP g chi lambda k r (j+1)) t) -
        Real.sqrt (alpha lambda j) * aP g chi lambda k r j t:=by ring
      _ = _:=by
        rw [e6 g chi aR hk hr,
          d5 g chi aR hr]
        unfold bR
        ring
  have h:=congrArg (fun x:ℝ=>x^2) heq
  rw [mul_pow,Real.sq_sqrt (e5 aR j).le,neg_sq] at h
  have hright:(((-1:ℝ)^j / Real.sqrt r) * bC g k j t)^2 =
      (1/r) * aE (aO g k) j t:=by
    rw [mul_pow,div_pow,Real.sq_sqrt hr.le,gO g hk.le,kD]
  rw [mul_pow,hright] at h
  simpa only [mul_assoc] using h
theorem jt {g chi:ℝ → ℝ} {lambda k:ℝ}
    (aR:0 < lambda) (hk:0 < k) (hg:Continuous g) (hgc:HasCompactSupport g)
    (hgn:∀ u,0 ≤ g u) (hgi:(∫ u,g u) = Real.sqrt lambda)
    (bU:Continuous chi) (cV:∀ s,0 ≤ chi s) (cO:∀ s,chi s ≤ 1)
    (j:ℕ) (hjk:(j:ℝ)+1 ≤ k) (s:ℝ) :
    0 ≤ (Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda) * bY g chi k s ∧
    (Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda) * bY g chi k s ≤ 1:=by
  have hlr:0 < Real.sqrt lambda:=Real.sqrt_pos.mpr aR
  have h0:=g5 hgn cV k s
  have h1:=gT hg hgc bU hgn cO k s
  rw [hgi] at h1
  have ha0:0 ≤ Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda:=by positivity
  refine ⟨mul_nonneg ha0 h0,?_⟩
  calc
    _ ≤ (Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda) * Real.sqrt lambda :=
      mul_le_mul_of_nonneg_left h1 ha0
    _ = Real.sqrt (((j:ℝ)+1)/k):=div_mul_cancel₀ _ hlr.ne'
    _ ≤ 1:=(Real.sqrt_le_iff).mpr ⟨by norm_num,by simpa using (div_le_one hk).mpr hjk⟩
theorem gW {g chi:ℝ → ℝ} {lambda r k:ℝ}
    (aR:0 < lambda) (hr:0 < r) (hk:0 < k)
    (hg:Continuous g) (hgc:HasCompactSupport g)
    (hgn:∀ u,0 ≤ g u) (hg2:(∫ u,g u^2) = 1) (hg1:(∫ u,g u) = Real.sqrt lambda)
    (bU:Continuous chi) (cV:∀ s,0 ≤ chi s) (cO:∀ s,chi s ≤ 1)
    (j:ℕ) (hjk:(j:ℝ)+1 ≤ k) :
    alpha lambda j * cw (aZ (aP g chi lambda k r (j+1))) ≤ 1/r:=by
  have hp:=dH hg k
  have hpc:=dM hgc hk.ne'
  have hpi:=dK hk hg2
  have hD:=dG hp hpc j
  let P:(Fin j → ℝ) → ℝ:=fun t =>
    ((Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda) * bY g chi k (aD t))^2
  have hP:Continuous P:=by
    apply Continuous.pow
    apply Continuous.const_mul
    exact (f7 hg hgc bU k).comp (by unfold aD; fun_prop)
  have qz:Integrable (fun t:Fin j → ℝ=>aE (aO g k) j t * P t):=by
    simpa only [mul_comm] using bF hp hpc hP
  have hv:(∫ t:Fin j → ℝ,aE (aO g k) j t * P t) ≤ 1:=by
    rw [← dL hpi j]
    apply integral_mono qz hD
    intro t
    have hb:=jt aR hk hg hgc hgn hg1 bU cV cO j hjk (aD t)
    have hP1:P t ≤ 1:=by dsimp only [P]; nlinarith
    have hpn:∀ u,0 ≤ aO g k u:=fun u=>mul_nonneg hk.le (sq_nonneg _)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hP1 (dN hpn j t)
  have heq:alpha lambda j * cw (aZ (aP g chi lambda k r (j+1))) =
      (1/r) * ∫ t:Fin j → ℝ,aE (aO g k) j t * P t:=by
    unfold cw
    rw [← integral_const_mul,← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall (j9 g chi aR hr hk j))
  rw [heq]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hv (one_div_pos.mpr hr).le
def aW (k r:ℕ):Finset ℕ:=Finset.Icc (k-r+1) k
noncomputable def aY (g chi:ℝ → ℝ) (lambda:ℝ) (k r j:ℕ) :
    (Fin j → ℝ) → ℝ :=
  if j ∈ aW k r then aP g chi lambda k r j else 0
noncomputable def fF (lambda:ℝ) (k:ℕ)
    (f:(j:ℕ) → (Fin j → ℝ) → ℝ):ℝ :=
  ∑ j ∈ Finset.range (k+1),alpha lambda j * cw (f j)
noncomputable def ju (lambda:ℝ) (k:ℕ)
    (f:(j:ℕ) → (Fin j → ℝ) → ℝ):ℝ :=
  lambda * ∑ j ∈ Finset.range (k+1),alpha lambda j *
    cw (fun t=>f j t + aZ (f (j+1)) t)
@[simp] theorem l5 (j:ℕ):cw (0:(Fin j → ℝ) → ℝ) = 0:=by
  simp [cw]
@[simp] theorem g6 (j:ℕ) :
    aZ (0:(Fin (j+1) → ℝ) → ℝ) = 0:=by
  funext t
  simp [aZ]
theorem b9 {g chi:ℝ → ℝ} {lambda:ℝ} {k r j:ℕ}
    (hj:j ∈ aW k r) :
    aY g chi lambda k r j = aP g chi lambda k r j:=if_pos hj
theorem bD {g chi:ℝ → ℝ} {lambda:ℝ} {k r j:ℕ}
    (hj:j ∉ aW k r):aY g chi lambda k r j = 0:=if_neg hj
theorem lT {k r:ℕ} (hrk:r ≤ k):(aW k r).card = r:=by
  simp only [aW,Nat.card_Icc]
  omega
theorem jO (k r:ℕ):aW k r ⊆ Finset.range (k+1):=by
  intro j hj
  simp only [aW,Finset.mem_Icc,Finset.mem_range] at *
  omega
theorem kd (g chi:ℝ → ℝ) (lambda:ℝ) (k r:ℕ) :
    aY g chi lambda k r 0 = 0:=by
  apply bD
  simp [aW]
theorem jV (g chi:ℝ → ℝ) (lambda:ℝ) (k r:ℕ)
    {j:ℕ} (hj:k < j):aY g chi lambda k r j = 0:=by
  apply bD
  simp only [aW,Finset.mem_Icc,not_and]
  exact fun _=>hj.not_ge
theorem k8 (g chi:ℝ → ℝ) (lambda:ℝ) (k r:ℕ) :
    fF lambda k (aY g chi lambda k r) =
      ∑ j ∈ aW k r,alpha lambda j * cw (aP g chi lambda k r j):=by
  unfold fF
  calc
    _ = ∑ j ∈ aW k r,alpha lambda j *
      cw (aY g chi lambda k r j):=by
      symm
      apply Finset.sum_subset (jO k r)
      intro j _ hj
      rw [bD hj,l5,mul_zero]
    _ = _:=Finset.sum_congr rfl fun j hj=>by rw [b9 hj]
theorem e8 {g chi:ℝ → ℝ} {lambda beta:ℝ}
    {k r:ℕ} (aR:0 < lambda) (hr:0 < r) (hrk:r ≤ k)
    (hg:Continuous g) (hgc:HasCompactSupport g)
    (hgs:Function.support g ⊆ Ioi 0) (hg2:(∫ u,g u^2) = 1)
    (bU:Continuous chi) (cV:∀ s,0 ≤ chi s) (cO:∀ s,chi s ≤ 1)
    (hflat:∀ s ≤ beta,chi s = 1) (hmu:(∫ u,u*g u^2) < beta) :
    let d:=beta - ∫ u,u*g u^2
    let v:=∫ u,(u-∫ v,v*g v^2)^2 * g u^2
    1-v/((k:ℝ)*d^2) ≤ fF lambda k (aY g chi lambda k r) ∧
    fF lambda k (aY g chi lambda k r) ≤ 1:=by
  dsimp only
  have hr0:0 < (r:ℝ):=by exact_mod_cast hr
  have hk0:0 < (k:ℝ):=by exact_mod_cast (lt_of_lt_of_le hr hrk)
  rw [k8]
  have heq (j:ℕ):=iF g chi aR hr0 hk0.le j
  simp_rw [heq,← Finset.mul_sum]
  have hcard:((aW k r).card:ℝ) = (r:ℝ):=by rw [lT hrk]
  constructor
  · have hb:=Finset.sum_le_sum (s:=aW k r) (fun j hj =>
      (dS hk0 hg hgc hgs hg2 bU cV cO hflat hmu j
        (by exact_mod_cast (Finset.mem_Icc.mp hj).2)).1)
    simp only [Finset.sum_const,nsmul_eq_mul,hcard] at hb
    have h:=mul_le_mul_of_nonneg_left hb (one_div_pos.mpr hr0).le
    simpa only [← mul_assoc,one_div_mul_cancel hr0.ne',one_mul] using h
  · have hb:=Finset.sum_le_sum (s:=aW k r) (fun j hj =>
      (dS hk0 hg hgc hgs hg2 bU cV cO hflat hmu j
        (by exact_mod_cast (Finset.mem_Icc.mp hj).2)).2)
    simp only [Finset.sum_const,nsmul_eq_mul,hcard,mul_one] at hb
    have h:=mul_le_mul_of_nonneg_left hb (one_div_pos.mpr hr0).le
    simpa only [one_div_mul_cancel hr0.ne'] using h
theorem jD (g chi:ℝ → ℝ) (lambda:ℝ) {k r:ℕ}
    (hr:0 < r) (hrk:r ≤ k) :
    ju lambda k (aY g chi lambda k r) = lambda *
      (alpha lambda (k-r) * cw (aZ (aP g chi lambda k r (k-r+1))) +
       alpha lambda k * cw (aP g chi lambda k r k) +
       ∑ j ∈ Finset.Ioo (k-r) k,alpha lambda j * cw (fun t =>
         aP g chi lambda k r j t +
           aZ (aP g chi lambda k r (j+1)) t)):=by
  have hb:k-r < k:=by omega
  have hsub:Finset.Icc (k-r) k ⊆ Finset.range (k+1):=by
    intro j hj
    have:=(Finset.mem_Icc.mp hj).2
    simpa only [Finset.mem_range] using Nat.lt_succ_of_le this
  let A:ℕ → ℝ:=fun j=>alpha lambda j * cw (fun t =>
    aY g chi lambda k r j t +
      aZ (aY g chi lambda k r (j+1)) t)
  have hres:∑ j ∈ Finset.range (k+1),A j = ∑ j ∈ Finset.Icc (k-r) k,A j:=by
    symm
    apply Finset.sum_subset hsub
    intro j hj hn
    have h0:j ∉ aW k r:=by
      simp only [aW,Finset.mem_Icc,Finset.mem_range] at *
      omega
    have h1:j+1 ∉ aW k r:=by
      simp only [aW,Finset.mem_Icc,Finset.mem_range] at *
      omega
    simp only [A,bD h0,bD h1,
      g6,Pi.zero_apply,zero_add]
    change alpha lambda j * cw (0:(Fin j → ℝ) → ℝ) = 0
    rw [l5,mul_zero]
  have hset:Finset.Icc (k-r) k = insert (k-r) (insert k (Finset.Ioo (k-r) k)):=by
    ext j
    simp only [Finset.mem_Icc,Finset.mem_insert,Finset.mem_Ioo]
    omega
  have hn0:k-r ∉ insert k (Finset.Ioo (k-r) k):=by simp; omega
  have hn1:k ∉ Finset.Ioo (k-r) k:=by simp
  have ha0:k-r ∉ aW k r:=by simp [aW]
  have ha1:k-r+1 ∈ aW k r:=by simp only [aW,Finset.mem_Icc]; omega
  have hak:k ∈ aW k r:=by simp only [aW,Finset.mem_Icc]; omega
  have ha2:k+1 ∉ aW k r:=by simp [aW]
  have pJ:A (k-r) = alpha lambda (k-r) *
      cw (aZ (aP g chi lambda k r (k-r+1))):=by
    simp only [A,bD ha0,b9 ha1,
      Pi.zero_apply,zero_add]
  have pL:A k = alpha lambda k * cw (aP g chi lambda k r k):=by
    simp only [A,b9 hak,bD ha2,
      g6,Pi.zero_apply,add_zero]
  have hmid:∑ j ∈ Finset.Ioo (k-r) k,A j =
      ∑ j ∈ Finset.Ioo (k-r) k,alpha lambda j * cw (fun t =>
        aP g chi lambda k r j t +
          aZ (aP g chi lambda k r (j+1)) t):=by
    apply Finset.sum_congr rfl
    intro j hj
    have hj0:j ∈ aW k r:=by
      simp only [aW,Finset.mem_Icc,Finset.mem_Ioo] at *
      omega
    have hj1:j+1 ∈ aW k r:=by
      simp only [aW,Finset.mem_Icc,Finset.mem_Ioo] at *
      omega
    simp only [A,b9 hj0,b9 hj1]
  change lambda * (∑ j ∈ Finset.range (k+1),A j) = _
  rw [hres,hset,Finset.sum_insert hn0,Finset.sum_insert hn1,pJ,pL,hmid]
  ring
theorem m6 {lambda:ℝ} (aR:0 < lambda) (k:ℕ)
    (f:(j:ℕ) → (Fin j → ℝ) → ℝ):0 ≤ ju lambda k f:=by
  exact mul_nonneg aR.le (Finset.sum_nonneg fun j _ =>
    mul_nonneg (e5 aR j).le (nC _))
theorem jE {g chi:ℝ → ℝ} {lambda beta B:ℝ}
    {k r:ℕ} (aR:0 < lambda) (hr:0 < r) (hrk:r ≤ k)
    (hg:Continuous g) (hgc:HasCompactSupport g)
    (hgs:Function.support g ⊆ Ioi 0) (hgn:∀ u,0 ≤ g u)
    (hg2:(∫ u,g u^2) = 1) (hg1:(∫ u,g u) = Real.sqrt lambda)
    (hB:∀ u ∈ Function.support g,u ≤ B) (hB0:0 ≤ B)
    (bU:Continuous chi) (cV:∀ s,0 ≤ chi s) (cO:∀ s,chi s ≤ 1)
    (hflat:∀ s ≤ beta,chi s = 1) (hmu:(∫ u,u*g u^2) < beta)
    (hBk:B/(k:ℝ) ≤ (beta - ∫ u,u*g u^2)/2) :
    let d:=beta - ∫ u,u*g u^2
    let v:=∫ u,(u-∫ v,v*g v^2)^2 * g u^2
    ju lambda k (aY g chi lambda k r) ≤
      lambda * (2/(r:ℝ) + ((r:ℝ)/k)^2 + 4*v/((k:ℝ)*d^2)):=by
  dsimp only
  have hr0:0 < (r:ℝ):=by exact_mod_cast hr
  have hk0:0 < (k:ℝ):=by exact_mod_cast (lt_of_lt_of_le hr hrk)
  let E:=((r:ℝ)/k)^2 + 4*(∫ u,(u-∫ v,v*g v^2)^2 * g u^2)/
    ((k:ℝ)*(beta-∫ u,u*g u^2)^2)
  have hE:0 ≤ E:=by
    have hv:0 ≤ ∫ u,(u-∫ v,v*g v^2)^2 * g u^2 :=
      integral_nonneg (fun u:ℝ=>mul_nonneg (sq_nonneg _) (sq_nonneg _))
    dsimp only [E]
    positivity
  rw [jD g chi lambda hr hrk]
  have hbot:=gW aR hr0 hk0 hg hgc hgn hg2 hg1
    bU cV cO (k-r) (by exact_mod_cast (show k-r+1 ≤ k by omega))
  have htop:alpha lambda k * cw (aP g chi lambda k r k) ≤ 1/(r:ℝ):=by
    rw [iF g chi aR hr0 hk0.le]
    have hb:=(dS hk0 hg hgc hgs hg2 bU cV cO hflat hmu k le_rfl).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (one_div_pos.mpr hr0).le
  have oF (j:ℕ) (hj:j ∈ Finset.Ioo (k-r) k) :
      alpha lambda j * cw (fun t=>aP g chi lambda k r j t +
        aZ (aP g chi lambda k r (j+1)) t) ≤ (1/(r:ℝ))*E:=by
    rw [jN g chi aR hr0 hk0]
    apply mul_le_mul_of_nonneg_left _ (one_div_pos.mpr hr0).le
    apply gP aR hk0 hr0.le hg hgc hgs hgn hg2 hg1
      hB hB0 bU cV cO hflat hmu hBk j
    · exact_mod_cast (show j+1 ≤ k from (Finset.mem_Ioo.mp hj).2)
    · have h1:k ≤ (j+1)+r:=by have:=(Finset.mem_Ioo.mp hj).1; omega
      have h2:(k:ℝ) ≤ ((j+1)+r:ℕ):=by exact_mod_cast h1
      push_cast at h2
      linarith
  have hmid:=Finset.sum_le_sum oF
  have hcard:((Finset.Ioo (k-r) k).card:ℝ) ≤ (r:ℝ):=by
    exact_mod_cast (show (Finset.Ioo (k-r) k).card ≤ r by rw [Nat.card_Ioo]; omega)
  simp only [Finset.sum_const,nsmul_eq_mul] at hmid
  have pW:(∑ j ∈ Finset.Ioo (k-r) k,alpha lambda j * cw (fun t =>
      aP g chi lambda k r j t +
        aZ (aP g chi lambda k r (j+1)) t)) ≤ E:=by
    calc
      _ ≤ ((Finset.Ioo (k-r) k).card:ℝ) * ((1/(r:ℝ))*E):=hmid
      _ ≤ (r:ℝ)*((1/(r:ℝ))*E):=mul_le_mul_of_nonneg_right hcard (mul_nonneg (one_div_pos.mpr hr0).le hE)
      _ = E:=by field_simp
  apply mul_le_mul_of_nonneg_left _ aR.le
  calc
    _ ≤ 1/(r:ℝ) + 1/(r:ℝ) + E:=add_le_add (add_le_add hbot htop) pW
    _ = _:=by dsimp only [E]; ring
def d7 {j:ℕ} (f:(Fin j → ℝ) → ℝ):Prop :=
  ∀ (e:Equiv.Perm (Fin j)) (t:Fin j → ℝ),f (t ∘ e) = f t
def dO (j:ℕ) (tau:ℝ):Set (Fin j → ℝ) :=
  {t | (∀ i,0 < t i) ∧ aD t < tau}
theorem kN {g:ℝ → ℝ} (hg:ContDiff ℝ ∞ g) (k:ℝ) (j:ℕ) :
    ContDiff ℝ ∞ (bC g k j):=by
  unfold bC
  fun_prop
theorem k9 {g chi:ℝ → ℝ}
    (hg:ContDiff ℝ ∞ g) (bU:ContDiff ℝ ∞ chi)
    (lambda k r:ℝ) (j:ℕ):ContDiff ℝ ∞ (aP g chi lambda k r j):=by
  unfold aP
  exact (contDiff_const.mul (kN hg k j)).mul
    (bU.comp (by unfold aD; fun_prop))
theorem kF {g:ℝ → ℝ} (hg:HasCompactSupport g)
    {k:ℝ} (hk:k ≠ 0) (j:ℕ):HasCompactSupport (bC g k j):=by
  apply dY (p:=fun u:ℝ=>Real.sqrt k * g (k*u))
  exact (hg.comp_smul hk).mul_left
theorem kO {g:ℝ → ℝ} (hg:HasCompactSupport g)
    (chi:ℝ → ℝ) (lambda r:ℝ) {k:ℝ} (hk:k ≠ 0) (j:ℕ) :
    HasCompactSupport (aP g chi lambda k r j):=by
  exact ((kF hg hk j).mul_left).mul_right
theorem jW (g:ℝ → ℝ) (k:ℝ) (j:ℕ) :
    d7 (bC g k j):=by
  intro e t
  exact Equiv.prod_comp e (fun i=>Real.sqrt k * g (k*t i))
theorem ko {j:ℕ} (e:Equiv.Perm (Fin j)) (t:Fin j → ℝ) :
    aD (t ∘ e) = aD t:=Equiv.sum_comp e t
theorem kq (g chi:ℝ → ℝ) (lambda k r:ℝ) (j:ℕ) :
    d7 (aP g chi lambda k r j):=by
  intro e t
  simp only [aP,jW g k j e t,ko]
theorem jd {g chi:ℝ → ℝ} {lambda k r gamma:ℝ}
    (bU:∀ s,gamma ≤ s → chi s = 0) (j:ℕ) :
    tsupport (aP g chi lambda k r j) ⊆
      {t | (∀ i,k*t i ∈ tsupport g) ∧ aD t ≤ gamma}:=by
  apply closure_minimal
  · intro t ht
    have hQ:bC g k j t ≠ 0:=by
      intro h
      exact ht (by simp only [aP,h,mul_zero,zero_mul])
    have hc:chi (aD t) ≠ 0:=by
      intro h
      exact ht (by simp only [aP,h,mul_zero])
    refine ⟨fun i=>subset_closure ?_,?_⟩
    · have h:=(Finset.prod_ne_zero_iff.mp hQ) i (Finset.mem_univ i)
      exact fun he=>h (by simp [he])
    · exact (lt_of_not_ge fun h=>hc (bU _ h)).le
  · have hc:IsClosed {t:Fin j → ℝ | ∀ i,k*t i ∈ tsupport g}:=by
      rw [Set.ofPred_forall]
      exact isClosed_iInter (fun i:Fin j =>
        (isClosed_tsupport g).preimage (show Continuous (fun t:Fin j → ℝ=>k*t i) by fun_prop))
    have hs:IsClosed {t:Fin j → ℝ | aD t ≤ gamma} :=
      isClosed_le (show Continuous (fun t:Fin j → ℝ=>aD t) by
        unfold aD; fun_prop) continuous_const
    exact hc.inter hs
theorem iG {g chi:ℝ → ℝ} {lambda k r gamma tau:ℝ}
    (hk:0 < k) (hgs:tsupport g ⊆ Ioi 0) (hgt:gamma < tau)
    (bU:∀ s,gamma ≤ s → chi s = 0) (j:ℕ) :
    tsupport (aP g chi lambda k r j) ⊆ dO j tau:=by
  intro t ht
  obtain ⟨hc,hs⟩:=jd bU j ht
  refine ⟨fun i=>?_,hs.trans_lt hgt⟩
  exact (mul_pos_iff_of_pos_left hk).mp (hgs (hc i))
theorem je {g chi:ℝ → ℝ} {lambda gamma tau:ℝ}
    {k r:ℕ} (hk:0 < k) (hg:ContDiff ℝ ∞ g) (hgc:HasCompactSupport g)
    (hgs:tsupport g ⊆ Ioi 0) (bU:ContDiff ℝ ∞ chi)
    (hgt:gamma < tau) (p7:∀ s,gamma ≤ s → chi s = 0) (j:ℕ) :
    ContDiff ℝ ∞ (aY g chi lambda k r j) ∧
    HasCompactSupport (aY g chi lambda k r j) ∧
    tsupport (aY g chi lambda k r j) ⊆ dO j tau ∧
    d7 (aY g chi lambda k r j):=by
  have hk0:0 < (k:ℝ):=by exact_mod_cast hk
  by_cases hj:j ∈ aW k r
  · rw [b9 hj]
    exact ⟨k9 hg bU _ _ _ _,kO hgc _ _ _ hk0.ne' _,
      iG hk0 hgs hgt p7 _,kq _ _ _ _ _ _⟩
  · rw [bD hj]
    refine ⟨contDiff_const,?_,?_,?_⟩
    · exact HasCompactSupport.zero
    · simp
    · intro e t
      rfl
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def aV (m:ℕ):ℕ:=(m+1)^2
theorem jf (m:ℕ):0 < aV m:=by
  unfold aV
  positivity
theorem c7 (m:ℕ):m+1 ≤ aV m:=by
  unfold aV
  nlinarith [Nat.zero_le m]
theorem jF:StrictMono aV:=by
  intro m n hmn
  unfold aV
  nlinarith
theorem kA:Tendsto aV atTop atTop :=
  jF.tendsto_atTop
theorem dW :
    Tendsto (fun m:ℕ=>((aV m:ℕ):ℝ)⁻¹) atTop (nhds 0) :=
  (tendsto_natCast_atTop_atTop.comp kA).inv_tendsto_atTop
theorem d6 :
    Tendsto (fun m:ℕ=>(((m+1):ℕ):ℝ)⁻¹) atTop (nhds 0) :=
  (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).inv_tendsto_atTop
theorem eo (v d:ℝ) :
    Tendsto (fun m:ℕ=>v/((aV m:ℝ)*d^2)) atTop (nhds 0):=by
  have h:=dW.const_mul (v/(d^2))
  simpa only [mul_zero,div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_comm (d^2)⁻¹] using h
theorem kB (m:ℕ) :
    ((m+1:ℕ):ℝ)/(aV m:ℝ) = ((m+1:ℕ):ℝ)⁻¹:=by
  have hm:((m+1:ℕ):ℝ) ≠ 0:=by positivity
  unfold aV
  rw [Nat.cast_pow]
  field_simp
theorem g8 (lambda v d:ℝ) :
    Tendsto (fun m:ℕ=>lambda * (2/((m+1:ℕ):ℝ) +
      (((m+1:ℕ):ℝ)/(aV m:ℝ))^2 +
      4*v/((aV m:ℝ)*d^2))) atTop (nhds 0):=by
  have h1:=d6.const_mul 2
  have h2:=d6.pow 2
  have h3:=eo (4*v) d
  have h:=((h1.add h2).add h3).const_mul lambda
  simp only [kB]
  simpa only [mul_zero,zero_pow (by decide:2 ≠ 0),zero_add,div_eq_mul_inv] using h
theorem jv {g chi:ℝ → ℝ} {lambda beta:ℝ}
    (aR:0 < lambda) (hg:Continuous g) (hgc:HasCompactSupport g)
    (hgs:Function.support g ⊆ Ioi 0) (hg2:(∫ u,g u^2) = 1)
    (bU:Continuous chi) (cV:∀ s,0 ≤ chi s) (cO:∀ s,chi s ≤ 1)
    (hflat:∀ s ≤ beta,chi s = 1) (hmu:(∫ u,u*g u^2) < beta) :
    Tendsto (fun m=>fF lambda (aV m)
      (aY g chi lambda (aV m) (m+1))) atTop (nhds 1):=by
  let d:=beta - ∫ u,u*g u^2
  let v:=∫ u,(u-∫ v,v*g v^2)^2 * g u^2
  have hlo:=(eo v d).const_sub 1
  simp only [sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
  · intro m
    exact (e8 aR (Nat.succ_pos m)
      (c7 m) hg hgc hgs hg2 bU cV cO hflat hmu).1
  · intro m
    exact (e8 aR (Nat.succ_pos m)
      (c7 m) hg hgc hgs hg2 bU cV cO hflat hmu).2
theorem jw {g chi:ℝ → ℝ} {lambda beta B:ℝ}
    (aR:0 < lambda) (hg:Continuous g) (hgc:HasCompactSupport g)
    (hgs:Function.support g ⊆ Ioi 0) (hgn:∀ u,0 ≤ g u)
    (hg2:(∫ u,g u^2) = 1) (hg1:(∫ u,g u) = Real.sqrt lambda)
    (hB:∀ u ∈ Function.support g,u ≤ B) (hB0:0 ≤ B)
    (bU:Continuous chi) (cV:∀ s,0 ≤ chi s) (cO:∀ s,chi s ≤ 1)
    (hflat:∀ s ≤ beta,chi s = 1) (hmu:(∫ u,u*g u^2) < beta) :
    Tendsto (fun m=>ju lambda (aV m)
      (aY g chi lambda (aV m) (m+1))) atTop (nhds 0):=by
  let d:=beta - ∫ u,u*g u^2
  let v:=∫ u,(u-∫ v,v*g v^2)^2 * g u^2
  have p8:Tendsto (fun m=>B/(aV m:ℝ)) atTop (nhds 0):=by
    simpa only [div_eq_mul_inv,mul_zero] using dW.const_mul B
  have hBk:∀ᶠ m in atTop,B/(aV m:ℝ) ≤ d/2:=by
    exact ((tendsto_order.mp p8).2 (d/2) (by dsimp only [d]; linarith)).mono (fun _ h=>h.le)
  apply squeeze_zero' (Eventually.of_forall fun m=>m6 aR _ _)
    _ (g8 lambda v d)
  filter_upwards [hBk] with m hm
  exact jE aR (Nat.succ_pos m)
    (c7 m) hg hgc hgs hgn hg2 hg1 hB hB0 bU cV cO hflat hmu hm
def jX (tau:ℝ) (k:ℕ) (f:(j:ℕ) → (Fin j → ℝ) → ℝ):Prop :=
  0 < k ∧
  (∀ j,j ≤ k → ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
    tsupport (f j) ⊆ dO j tau ∧ d7 (f j)) ∧
  (∀ j,k < j → f j = 0)
theorem jP {lambda tau:ℝ} (aR:0 < lambda) (pN:0 < tau) :
    ∃ f:(m j:ℕ) → (Fin j → ℝ) → ℝ,
      (∀ m,jX tau (aV m) (f m) ∧ f m 0 = 0) ∧
      Tendsto (fun m=>fF lambda (aV m) (f m)) atTop (nhds 1) ∧
      Tendsto (fun m=>ju lambda (aV m) (f m)) atTop (nhds 0):=by
  let beta:=tau/3
  let gamma:=2*tau/3
  have hb:0 < beta:=by dsimp only [beta]; positivity
  have hbg:beta < gamma:=by dsimp only [beta,gamma]; linarith
  have hgt:gamma < tau:=by dsimp only [gamma]; linarith
  obtain ⟨g,mo,hgc,hgs,hgn,hg2,hg1,hmu⟩:=gQ aR hb
  let chi:=cZ beta gamma
  have bU:ContDiff ℝ ∞ chi:=k3 beta gamma
  have hc0:∀ s,0 ≤ chi s:=k4 beta gamma
  have hc1:∀ s,chi s ≤ 1:=k5 beta gamma
  have oG:∀ s ≤ beta,chi s = 1:=fun _ hs=>k6 hbg hs
  have hcz:∀ s,gamma ≤ s → chi s = 0:=fun _ hs=>kH hbg hs
  obtain ⟨b,qv⟩:=hgc.bddAbove
  let B:=max b 0
  have hB:∀ u ∈ Function.support g,u ≤ B:=fun u hu =>
    (qv (subset_closure hu)).trans (le_max_left b 0)
  have hB0:0 ≤ B:=le_max_right b 0
  have hsupport:Function.support g ⊆ Ioi 0:=fun _ hu=>hgs (subset_closure hu)
  refine ⟨fun m=>aY g chi lambda (aV m) (m+1),?_,?_,?_⟩
  · intro m
    refine ⟨⟨jf m,?_,?_⟩,kd _ _ _ _ _⟩
    · intro j _
      exact je (jf m) mo hgc hgs bU hgt hcz j
    · intro j hj
      exact jV _ _ _ _ _ hj
  · exact jv aR mo.continuous hgc hsupport hg2
      bU.continuous hc0 hc1 oG hmu
  · exact jw aR mo.continuous hgc hsupport hgn hg2 hg1
      hB hB0 bU.continuous hc0 hc1 oG hmu
theorem exists_family_small_marked_ratio {lambda tau epsilon:ℝ}
    (aR:0 < lambda) (pN:0 < tau) (hepsilon:0 < epsilon) :
    ∃ k:ℕ,∃ f:(j:ℕ) → (Fin j → ℝ) → ℝ,
      jX tau k f ∧ f 0 = 0 ∧
      0 < fF lambda k f ∧ ju lambda k f / fF lambda k f ≤ epsilon:=by
  obtain ⟨f,hf,hW,hV⟩:=jP aR pN
  have hWpos:∀ᶠ m in atTop,0 < fF lambda (aV m) (f m) :=
    (tendsto_order.mp hW).1 0 (by norm_num)
  have hratio:Tendsto (fun m=>ju lambda (aV m) (f m) /
      fF lambda (aV m) (f m)) atTop (nhds 0):=by
    have hdiv:=hV.div hW (by norm_num:(1:ℝ) ≠ 0)
    rw [zero_div] at hdiv
    exact hdiv
  have pO:=(tendsto_order.mp hratio).2 epsilon hepsilon
  obtain ⟨m,qA,qB⟩:=(hWpos.and pO).exists
  exact ⟨aV m,f m,(hf m).1,(hf m).2,qA,qB.le⟩
end LargePrimeGaps
end OAI
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
section lA
open scoped FourierTransform SchwartzMap
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
end lA
end LargePrimeGaps
end OAI
end
section
end
section
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
section lV
open scoped FourierTransform SchwartzMap ContDiff
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
open LineDeriv
end lV
end LargePrimeGaps
end OAI
end
section
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
section m7
open scoped FourierTransform SchwartzMap ContDiff
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
end m7
section kQ
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
end kQ
open Topology
open scoped Convolution ContDiff Pointwise
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
section lX
variable {V W:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
end lX
end LargePrimeGaps
end OAI
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
end
section
open Complex Finset ArithmeticFunction
end
section
open Complex Filter Topology Set MeasureTheory Finset
end
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset
end
open Complex Filter Topology Finset
end LargePrimeGaps
end OAI
end
section
end
section
end
section
end
section
end
section
end

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_R2.H2 :=
  fun _ _ _ h1 h2 h3 => OAI.LargePrimeGaps.exists_family_small_marked_ratio h1 h2 h3
