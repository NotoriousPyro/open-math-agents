import OMAStatements.S_mo_176987
import Mathlib

-- MO176987. Entropy of a partial circulant matrix times a binary vector.
-- Credit: @yxchen-leo with Codex (GPT-6), building on @para1lel's proof
-- for log n <= 99 (PR 195433) and the finite Fourier approach discussed
-- by @wtho704 in desk note 2418358. See also desk note 2602702.
-- The proof below works for every n >= 2. The last lines assemble
-- the three ranges. All estimates at infinity are proved in this file
-- from Mathlib, including the Gaussian lattice estimate.

-- A Gaussian mass bound with a finite symmetry.
-- Credit: @yxchen-leo with Codex (GPT-6).
-- The covariance optimization and the parity comparison build on
-- Letwin, Reis and Rothvoss, arXiv:2610.29238v2, Section 3,
-- and the Regev and Stephens-Davidowitz inequality used there.
-- Maximizing the penalized sum only over operators commuting with an
-- isometry yields an invariant subspace if the desired bound fails.

noncomputable section
namespace SmallMass
open Finset Real Filter Topology
open scoped BigOperators RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type} [Fintype ι]
abbrev Op (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E →L[ℝ] E

abbrev Rigid (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E ≃ₗᵢ[ℝ] E
variable {B : Op E} {R : Rigid E}

def massTr (B : Op E) := LinearMap.trace ℝ E B.toLinearMap
theorem trace_basis (B : Op E) : massTr B =
    ∑ i, ⟪stdOrthonormalBasis ℝ E i, B (stdOrthonormalBasis ℝ E i)⟫ :=
  LinearMap.trace_eq_sum_inner _ _
theorem trace_cont : Continuous (massTr (E:=E)) := by
  simp_rw [show massTr (E:=E) = fun B =>
    ∑ i, ⟪stdOrthonormalBasis ℝ E i, B (stdOrthonormalBasis ℝ E i)⟫ by funext;rw [trace_basis]]
  fun_prop

structure Nice (R : Rigid E) (B : Op E) : Prop where
  pos : ∀ v, 0 ≤ ⟪v,B v⟫
  symm : ∀ v w, ⟪v,B w⟫=⟪B v,w⟫
  comm : ∀ v, B (R v)=R (B v)

theorem Nice.tr (h : Nice R B) : 0 ≤ massTr B := by
  rw [trace_basis];exact sum_nonneg fun i _ => h.pos _
theorem nice_closed (R : Rigid E) : IsClosed {B : Op E | Nice R B} := by
  have he : {B : Op E | Nice R B} =
      (⋂ v, {B | 0 ≤ ⟪v,B v⟫}) ∩ (⋂ v, ⋂ w, {B | ⟪v,B w⟫=⟪B v,w⟫}) ∩
      (⋂ v, {B | B (R v)=R (B v)}) := by
    ext B
    simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter]
    exact ⟨fun h => ⟨⟨h.pos,h.symm⟩,h.comm⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [he]
  exact ((isClosed_iInter fun v => isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_iInter fun v => isClosed_iInter fun w => isClosed_eq (by fun_prop) (by fun_prop))).inter
    (isClosed_iInter fun v => isClosed_eq (by fun_prop) (by fun_prop))

theorem Nice.cs (h : Nice R B) (v w : E) : ⟪v,B w⟫^2 ≤ ⟪v,B v⟫*⟪w,B w⟫ := by
  have p (t : ℝ) : 0 ≤ ⟪v,B v⟫+2*t*⟪v,B w⟫+t^2*⟪w,B w⟫ := by
    have ht := h.pos (v+t • w)
    rw [map_add,map_smul,inner_add_left,inner_add_right,inner_add_right,
      real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
      real_inner_comm (B v) w,←h.symm v w] at ht
    linarith
  by_cases hw : ⟪w,B w⟫=0
  · by_cases ha : ⟪v,B w⟫=0
    · simp [hw,ha]
    have hl := p ((-⟪v,B v⟫-1)/(2*⟪v,B w⟫))
    rw [hw,mul_zero,add_zero,show 2*((-⟪v,B v⟫-1)/(2*⟪v,B w⟫))*⟪v,B w⟫=
      -⟪v,B v⟫-1 by field_simp] at hl
    linarith
  have hl := p (-⟪v,B w⟫/⟪w,B w⟫)
  have hpos := lt_of_le_of_ne (h.pos w) (Ne.symm hw)
  field_simp at hl
  linarith

theorem Nice.norm (h : Nice R B) : ‖B‖ ≤ massTr B := by
  apply ContinuousLinearMap.opNorm_le_bound _ h.tr
  intro v
  have hv : ‖B v‖^2 ≤ massTr B * ⟪v,B v⟫ := by
    rw [trace_basis,sum_mul,←(stdOrthonormalBasis ℝ E).sum_sq_inner_right (B v)]
    exact sum_le_sum (fun i _ => h.cs _ _)
  rcases eq_or_ne (B v) 0 with he|he
  · rw [he,norm_zero];exact mul_nonneg h.tr (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr he)
  rw [←sq,mul_assoc]
  exact hv.trans (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) h.tr)

theorem Nice.quad_le (h : Nice R B) (y : E) :
    ⟪y,B y⟫ ≤ massTr B * ‖y‖^2 := by
  have h₁ := (B.le_opNorm y).trans (mul_le_mul_of_nonneg_right h.norm (norm_nonneg y))
  apply (real_inner_le_norm y (B y)).trans
  simpa [sq,mul_left_comm,mul_assoc] using mul_le_mul_of_nonneg_left h₁ (norm_nonneg y)

def wt (B : Op E) (x : E) := ⨅ y : E, exp (⟪y,B y⟫-2*⟪x,y⟫)
theorem wt_nn (B : Op E) (x : E) : 0 ≤ wt B x := le_ciInf fun _ => (exp_pos _).le
theorem wt_le (B : Op E) (x y : E) : wt B x ≤ exp (⟪y,B y⟫-2*⟪x,y⟫) :=
  ciInf_le ⟨0,by rintro _ ⟨u,rfl⟩;exact (exp_pos _).le⟩ _
theorem wt_one (B : Op E) (x : E) : wt B x ≤ 1 := by simpa using wt_le B x 0
theorem Nice.wt_eq (h : Nice R B) (v : E) : wt B (B v)=exp (-⟪v,B v⟫) := by
  apply le_antisymm
  · apply (wt_le B _ v).trans
    rw [real_inner_comm (B v) v]
    exact le_of_eq (by congr 1;ring)
  apply le_ciInf
  intro y
  apply exp_le_exp.mpr
  have hv := h.pos (y-v)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,h.symm v y,
    real_inner_comm (B v) y] at hv
  linarith
theorem Nice.wt0 (h : Nice R B) : wt B 0 = 1 := by simpa using h.wt_eq 0

theorem Nice.repr (h : Nice R B) {x : E} (hp : wt B x ≠ 0) : ∃ y, B y=x := by
  have hs : B.toLinearMap.IsSymmetric := fun v w => (h.symm v w).symm
  change x ∈ LinearMap.range B.toLinearMap
  rw [←Submodule.orthogonal_orthogonal (LinearMap.range B.toLinearMap),hs.orthogonal_range,Submodule.mem_orthogonal]
  intro u hu
  change B u=0 at hu
  by_contra! hn
  rw [real_inner_comm] at hn
  let t := (1-log (wt B x))/(2*⟪x,u⟫)
  have hx := wt_le B x (t • u)
  rw [map_smul,hu,smul_zero,inner_zero_right,real_inner_smul_right,
    show 0-2*(t*⟪x,u⟫)=log (wt B x)-1 by unfold t;field_simp;ring] at hx
  exact (not_le.mpr (sub_lt_self (log (wt B x)) one_pos))
    ((Real.log_le_iff_le_exp (lt_of_le_of_ne (wt_nn _ _) hp.symm)).mpr hx)

theorem Nice.wt_shift (h : Nice R B) (v x : E) :
    wt B (x-B v)=wt B x * wt B (B v) * exp (2*⟪x,v⟫) := by
  by_cases hx : wt B x=0
  · rw [hx,zero_mul,zero_mul]
    by_contra hn
    obtain ⟨y,hy⟩ := h.repr hn
    have e : B (y+v)=x := by rw [map_add,hy,sub_add_cancel]
    rw [←e,h.wt_eq] at hx
    exact (exp_pos _).ne' hx
  obtain ⟨u,rfl⟩ := h.repr hx
  rw [←map_sub,h.wt_eq,h.wt_eq,h.wt_eq,←exp_add,←exp_add]
  congr 1
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,h.symm u v,real_inner_comm (B u) v]
  ring

def term (B : Op E) (x : E) := exp (-(π/2)*massTr B)*wt B x
theorem term_semict (x : E) : UpperSemicontinuous (fun B : Op E => term B x) := by
  have he (B : Op E) : term B x=⨅ y : E,exp (-(π/2)*massTr B+⟪y,B y⟫-2*⟪x,y⟫) := by
    simp only [sub_eq_add_neg,add_assoc,exp_add]
    unfold term wt
    rw [Real.mul_iInf_of_nonneg (exp_pos _).le]
    simp_rw [sub_eq_add_neg,exp_add]
  simp_rw [he]
  apply upperSemicontinuous_ciInf
  · exact fun B => ⟨0,by rintro _ ⟨y,rfl⟩;exact (exp_pos _).le⟩
  intro i
  apply Continuous.upperSemicontinuous
  have ht := trace_cont (E:=E)
  fun_prop

theorem pointing (x : E) : ∃ v : E, ‖v‖ ≤ 1 ∧ ⟪x,v⟫=‖x‖ := by
  by_cases h : x=0
  · exact ⟨0,by simp,by simp [h]⟩
  have hx := norm_pos_iff.mpr h
  refine ⟨‖x‖⁻¹ • x,?_,?_⟩
  · simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg,inv_mul_cancel₀ hx.ne']
  · rw [real_inner_smul_right,real_inner_self_eq_norm_sq];field_simp

theorem Nice.term_le (h : Nice R B) (x : E) :
    term B x ≤ exp (-massTr B/2)*exp (-2*‖x‖) := by
  obtain ⟨v,hv,he⟩ := pointing x
  apply (mul_le_mul_of_nonneg_left (wt_le B x v) (exp_pos _).le).trans
  rw [←exp_add,←exp_add,exp_le_exp,he]
  have ha : ⟪v,B v⟫ ≤ massTr B :=
    (h.quad_le v).trans (mul_le_of_le_one_right h.tr (by nlinarith [norm_nonneg v]))
  nlinarith [mul_le_mul_of_nonneg_right pi_gt_three.le h.tr]
theorem term_nn (B : Op E) (x : E) : 0 ≤ term B x :=
  mul_nonneg (exp_pos _).le (wt_nn _ _)

abbrev Point (ι : Type) := ι → ℤ
variable {G : Point ι →+ E}
def decays (G : Point ι →+ E) := Summable (fun i => exp (-2*‖G i‖))
def total (G : Point ι →+ E) (B : Op E) := ∑' i, wt B (G i)
def score (G : Point ι →+ E) (B : Op E) := ∑' i, term B (G i)
theorem score_eq (G : Point ι →+ E) (B : Op E) :
    score G B=exp (-(π/2)*massTr B)*total G B := by
  rw [total,←tsum_mul_left];rfl
theorem Nice.coarse (h : Nice R B) (x : E) : term B x ≤ exp (-2*‖x‖) :=
  (h.term_le x).trans (mul_le_of_le_one_left (exp_pos _).le
    (Real.exp_le_one_iff.mpr (by linarith [h.tr])))

theorem decays.sum (hg : decays G) (h : Nice R B) : Summable fun i => term B (G i) :=
  Summable.of_nonneg_of_le (fun i => term_nn B _) (fun i => h.coarse _) hg
theorem decays.wt (hg : decays G) (h : Nice R B) : Summable fun i => SmallMass.wt B (G i) := by
  have hh := (hg.sum h).mul_left (exp (-(π/2)*massTr B))⁻¹
  simpa only [term,inv_mul_cancel_left₀ (exp_pos _).ne'] using hh
theorem decays.pos (hg : decays G) (h : Nice R B) : 1 ≤ total G B := by
  have e := (hg.wt h).le_tsum 0 (fun i _ => wt_nn _ _)
  rw [map_zero,h.wt0] at e
  exact e

theorem score_upper (hg : decays G) (R : Rigid E) :
    UpperSemicontinuousOn (score G) {B : Op E | Nice R B} := by
  classical
  let d (i : Point ι) := exp (-2*‖G i‖)
  let D := ∑' i,d i
  let f (l : Finset (Point ι)) (A : Op E) := D + ∑ i ∈ l,(term A (G i)-d i)
  have hu (l : Finset (Point ι)) : UpperSemicontinuous (f l) := by
    induction l using Finset.induction_on with
    | empty =>
      simp only [f,sum_empty,add_zero];exact continuous_const.upperSemicontinuous
    | insert i l hi ih =>
      rw [show f (insert i l)=(fun A => f l A+(term A (G i)+(-d i))) by
        funext A;unfold f;rw [sum_insert hi];ring]
      exact ih.add ((term_semict _).add continuous_const.upperSemicontinuous)
  have hb (l : Finset (Point ι)) (A : Op E) (ha : Nice R A) : score G A ≤ f l A := by
    have hv := (Summable.sub hg (hg.sum ha)).sum_le_tsum l
      (fun i _ => sub_nonneg.mpr (ha.coarse _))
    rw [Summable.tsum_sub hg (hg.sum ha),sum_sub_distrib] at hv
    change (∑ i ∈ l,d i)-(∑ i ∈ l,term A (G i)) ≤ D-score G A at hv
    unfold f;rw [sum_sub_distrib];linarith
  intro B h
  apply upperSemicontinuousWithinAt_iff.mpr
  intro y hy
  have ht : Tendsto (fun l : Finset (Point ι) => f l B) atTop (𝓝 (score G B)) := by
    have hv := ((hg.sum h).sub (show Summable d from hg)).hasSum
    rw [(hg.sum h).tsum_sub hg] at hv
    change Tendsto (fun l : Finset (Point ι) => ∑ i ∈ l,(term B (G i)-d i)) atTop
      (𝓝 (score G B-D)) at hv
    have hv' := (tendsto_const_nhds (x:=D)).add hv
    rw [add_sub_cancel] at hv'
    exact hv'
  obtain ⟨l,hl⟩ := (ht.eventually (gt_mem_nhds hy)).exists
  filter_upwards [((upperSemicontinuousAt_iff.mp (hu l B)) y hl).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with A hA ha
  exact lt_of_le_of_lt (hb l A ha) hA

theorem score_max (hg : decays G) (R : Rigid E) :
    ∃ B, Nice R B ∧ ∀ A, Nice R A → score G A ≤ score G B := by
  let d (i : Point ι) := exp (-2*‖G i‖)
  let D := ∑' i,d i
  have hD : 1 ≤ D := by simpa [D,d] using
    (show Summable d from hg).le_tsum 0 (fun i _ => (exp_pos _).le)
  let K := Metric.closedBall (0:Op E) (2*D) ∩ {A | Nice R A}
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right (nice_closed R)
  have h0 : Nice R 0 := by constructor <;> simp
  have hz : (0:Op E) ∈ K := ⟨Metric.mem_closedBall_self (by linarith),h0⟩
  obtain ⟨B,hb,hm⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨0,hz⟩ hk
    ((score_upper hg R).mono Set.inter_subset_right)
  refine ⟨B,hb.2,fun A ha => ?_⟩
  by_cases he : ‖A‖ ≤ 2*D
  · exact hm (show A ∈ K from ⟨by simpa [Metric.mem_closedBall],ha⟩)
  apply le_trans _ (hm hz)
  have hs : 1 ≤ score G (0:Op E) := by
    rw [score_eq,show massTr (0:Op E)=0 by simp [trace_basis],mul_zero,exp_zero,one_mul]
    exact hg.pos h0
  apply le_trans _ hs
  apply ((hg.sum ha).tsum_le_tsum (fun i => ha.term_le (G i))
    ((show Summable d from hg).mul_left _)).trans
  rw [tsum_mul_left,neg_div,exp_neg,inv_mul_le_iff₀ (by positivity),mul_one]
  change D ≤ _
  linarith [ha.norm,Real.add_one_le_exp (massTr A/2)]

def light (B : Op E) (v x : E) := √(wt B x)*exp ⟪x,v⟫
def tilt (B : Op E) (v x : E) := wt B x*exp (2*⟪x,v⟫)
def moment (G : Point ι →+ E) (B : Op E) (v : E) := ∑' i, tilt B v (G i)
theorem light_nn (B : Op E) (v x : E) : 0 ≤ light B v x :=
  mul_nonneg (Real.sqrt_nonneg _) (exp_pos _).le
theorem tilt_nn (B : Op E) (v x : E) : 0 ≤ tilt B v x :=
  mul_nonneg (wt_nn _ _) (exp_pos _).le
theorem light_sq (B : Op E) (v x : E) : light B v x^2 = tilt B v x := by
  rw [light,mul_pow,Real.sq_sqrt (wt_nn _ _),sq,←exp_add,←two_mul];rfl
theorem moment_zero (G : Point ι →+ E) (B : Op E) : moment G B 0=total G B := by
  simp [moment,tilt,total]
theorem Nice.light_bound (h : Nice R B) (v x : E) :
    light B v x ≤ exp (massTr B*(‖v‖+2)^2/2)*exp (-2*‖x‖) := by
  obtain ⟨u,hu,he⟩ := pointing x
  rw [←exp_add]
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [light_sq,tilt,sq,←exp_add]
  apply (mul_le_mul_of_nonneg_right (wt_le B x (v+(2:ℝ) • u)) (exp_pos _).le).trans
  rw [←exp_add,exp_le_exp,inner_add_right x,real_inner_smul_right,he]
  have ha : ‖v+(2:ℝ) • u‖ ≤ ‖v‖+2 := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  have hb := (h.quad_le (v+(2:ℝ) • u)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha 2) h.tr)
  linarith only [hb]
theorem decays.light (hg : decays G) (h : Nice R B) (v : E) :
    Summable fun i => SmallMass.light B v (G i) :=
  Summable.of_nonneg_of_le (fun i => light_nn _ _ _) (fun i => h.light_bound v _)
    ((show Summable _ from hg).mul_left _)
theorem decays.tilt (hg : decays G) (h : Nice R B) (v : E) :
    Summable fun i => SmallMass.tilt B v (G i) := by
  simp_rw [←light_sq]
  have hs := hg.light h v
  apply Summable.of_nonneg_of_le (fun i => sq_nonneg _) _ (hs.mul_left (∑' i, SmallMass.light B v (G i)))
  intro i
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hs.le_tsum _ (fun j _ => light_nn _ _ _)) (light_nn _ _ _)
theorem Nice.zero_out (h : Nice R B) {x : E} (hx : wt B x=0) (v : E) : x≠B v := by
  intro he;rw [he,h.wt_eq] at hx;exact (exp_pos _).ne' hx

theorem Nice.parallelogram (h : Nice R B) (x y : E) :
    wt B (x+y)*wt B (x-y)=(wt B x*wt B y)^2 := by
  by_cases hk : wt B (x+y)*wt B (x-y)=0
  · rw [hk,eq_comm,sq_eq_zero_iff,mul_eq_zero]
    by_contra! ha
    obtain ⟨v,rfl⟩ := h.repr ha.1
    obtain ⟨w,rfl⟩ := h.repr ha.2
    rw [←map_add,←map_sub,h.wt_eq,h.wt_eq] at hk
    exact (mul_pos (exp_pos _) (exp_pos _)).ne' hk
  obtain ⟨u,hu⟩ := h.repr (left_ne_zero_of_mul hk)
  obtain ⟨v,hv⟩ := h.repr (right_ne_zero_of_mul hk)
  have ex : B ((2:ℝ)⁻¹ • (u+v))=x := by
    rw [map_smul,map_add,hu,hv,show x+y+(x-y)=(2:ℝ) • x by module]
    exact inv_smul_smul₀ (by norm_num) _
  have ey : B ((2:ℝ)⁻¹ • (u-v))=y := by
    rw [map_smul,map_sub,hu,hv,show x+y-(x-y)=(2:ℝ) • y by module]
    exact inv_smul_smul₀ (by norm_num) _
  rw [←hu,←hv,←ex,←ey,h.wt_eq,h.wt_eq,h.wt_eq,h.wt_eq,sq]
  simp only [←exp_add,map_smul,map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,
    inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  congr 1
  ring

theorem Nice.double (h : Nice R B) (z v x y : E) :
    light B (z+v) (x+y)*light B (z-v) (x-y)=tilt B z x*tilt B v y := by
  have e : √(wt B (x+y))*√(wt B (x-y))=wt B x*wt B y := by
    rw [←Real.sqrt_mul (wt_nn _ _),h.parallelogram,Real.sqrt_sq (mul_nonneg (wt_nn _ _) (wt_nn _ _))]
  rw [light,light,tilt,tilt,mul_mul_mul_comm, e,mul_mul_mul_comm (wt B x) (exp (2*⟪x,z⟫)),←exp_add,←exp_add]
  congr 2
  simp only [inner_add_left,inner_sub_left,inner_add_right,inner_sub_right]
  ring

abbrev Tag (ι : Type) := ι → Fin 2
def parity (i : Point ι) : Tag ι :=
  fun j => ⟨(i j%2).toNat,by omega⟩
theorem parity_equal (i j : Point ι) : parity (i+j)=parity (i-j) := by
  funext k;apply Fin.ext;simp only [parity,Pi.add_apply,Pi.sub_apply];omega
theorem parity_sol {i j : Point ι} (h : parity i=parity j) :
    ∃ a b : Point ι, a+b=i ∧ a-b=j := by
  refine ⟨fun k => (i k+j k)/2,fun k => (i k-j k)/2,?_⟩
  constructor <;> funext k <;> have e := congrArg Fin.val (congrFun h k) <;>
    simp only [parity,Pi.add_apply,Pi.sub_apply] at * <;> omega

open scoped Classical
def strip (G : Point ι →+ E) (B : Op E) (v : E) (p : Tag ι) (i : Point ι) :=
  if parity i=p then light B v (G i) else 0
theorem strip_nn (G : Point ι →+ E) (B : Op E) (v : E) (p : Tag ι) (i : Point ι) :
    0 ≤ strip G B v p i := by unfold strip;split;exact light_nn _ _ _;exact le_rfl
theorem decays.strip (hg : decays G) (h : Nice R B) (v : E) (p : Tag ι) :
    Summable (SmallMass.strip G B v p) :=
  Summable.of_nonneg_of_le (strip_nn _ _ _ _) (fun i => by
    unfold SmallMass.strip;split;exact le_rfl;exact light_nn _ _ _) (hg.light h v)

theorem parity_product (G : Point ι →+ E) (h : Nice R B) (z v : E) :
    (∑' q : Point ι × Point ι, ∑ p : Tag ι,
        strip G B (z+v) p q.1 * strip G B (z-v) p q.2)=
      ∑' q : Point ι × Point ι, tilt B z (G q.1) * tilt B v (G q.2) := by
  classical
  apply tsum_eq_tsum_of_ne_zero_bij (fun q => (q.val.1+q.val.2,q.val.1-q.val.2))
  · intro q t e
    apply Subtype.ext
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg Prod.snd e
    apply Prod.ext <;> funext k <;> have e₃ := congrFun e₁ k <;> have e₄ := congrFun e₂ k <;>
      simp only [Pi.add_apply,Pi.sub_apply] at e₃ e₄ <;> omega
  · rintro ⟨i,j⟩ hv
    have f : parity i=parity j := by
      by_contra hn
      apply hv
      simp [strip,ite_mul,mul_ite,Ne.symm hn,hn]
    obtain ⟨a,b,rfl,rfl⟩ := parity_sol f
    refine ⟨⟨(a,b),?_⟩,rfl⟩
    simpa [Function.mem_support,strip,ite_mul,mul_ite,parity_equal,map_add,map_sub,h.double] using hv
  · rintro ⟨⟨a,b⟩,hq⟩
    simp [strip,ite_mul,mul_ite,parity_equal,map_add,map_sub,h.double]

def coset (G : Point ι →+ E) (B : Op E) (v : E) (p : Tag ι) :=
  ∑' i, strip G B v p i

theorem moment_pair (hg : decays G) (h : Nice R B) (z v : E) :
    moment G B z*moment G B v=∑ p,coset G B (z+v) p*coset G B (z-v) p := by
  rw [moment,moment,tsum_mul_tsum_of_summable_norm (hg.tilt h z).norm (hg.tilt h v).norm,
    ←parity_product G h z v,Summable.tsum_finsetSum
      (f:=fun p (q : Point ι × Point ι) => strip G B (z+v) p q.1 * strip G B (z-v) p q.2)
      (fun p _ => (hg.strip h _ _).mul_of_nonneg (hg.strip h _ _) (strip_nn _ _ _ _) (strip_nn _ _ _ _))]
  apply sum_congr rfl
  intro p _
  exact (tsum_mul_tsum_of_summable_norm (hg.strip h _ p).norm (hg.strip h _ p).norm).symm

theorem moment_pow (hg : decays G) (h : Nice R B) (z : E) :
    moment G B z ^ 4 ≤ moment G B (z+z) * (total G B)^3 := by
  have hc := sum_mul_sq_le_sq_mul_sq univ (coset G B (z+z)) (coset G B 0)
  have h₁ := moment_pair hg h z z
  have h₂ := moment_pair hg h (z+z) 0
  have h₃ := moment_pair hg h (0:E) 0
  simp only [sub_self,sub_zero,add_zero,moment_zero] at h₁ h₂ h₃
  simp only [sq] at hc
  rw [←h₁,←h₂,←h₃] at hc
  convert hc using 1 <;> first | rfl | ring
theorem moment_pos (hg : decays G) (h : Nice R B) (z : E) :
    0 < moment G B z := by
  have he := (hg.tilt h z).le_tsum 0 (fun i _ => tilt_nn _ _ _)
  rw [map_zero,tilt,h.wt0,inner_zero_left,mul_zero,exp_zero,one_mul] at he
  exact zero_lt_one.trans_le he

theorem boosted (hg : decays G) (h : Nice R B)
    (hl : ∀ v, total G B*(1+π*‖B v‖^2) ≤ moment G B v) (v : E) :
    total G B * exp (π*‖B v‖^2) ≤ moment G B v := by
  have ht : 0 < total G B := lt_of_lt_of_le zero_lt_one (hg.pos h)
  let l (v : E) := Real.log (moment G B v/total G B)
  have h₂ (v : E) : 4*l v ≤ l (v+v) := by
    have hv := moment_pos hg h v
    have hh : (moment G B v/total G B)^4 ≤ moment G B (v+v)/total G B := by
      rw [div_pow,div_le_div_iff₀ (by positivity) ht]
      apply le_trans (mul_le_mul_of_nonneg_right (moment_pow hg h v) ht.le)
      exact le_of_eq (by ring)
    have he := Real.log_le_log (by positivity) hh
    rw [Real.log_pow] at he
    norm_num at he
    exact he
  have hv (n : ℕ) (z : E) : π*‖B z‖^2 ≤ (1+(1/4:ℝ)^n*(π*‖B z‖^2))*l z := by
    induction n generalizing z with
    | zero =>
      let a := 1+π*‖B z‖^2
      have ha : 0 < a := by unfold a;positivity
      have he : a ≤ moment G B z/total G B := (le_div_iff₀ ht).mpr (by rw [mul_comm];exact hl z)
      have hx := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
      rw [Real.log_inv] at hx
      have hy : Real.log a ≤ l z := Real.log_le_log ha he
      rw [pow_zero,one_mul]
      have he' := mul_le_mul_of_nonneg_left (show 1-a⁻¹ ≤ l z by linarith) ha.le
      rw [mul_sub,mul_inv_cancel₀ ha.ne'] at he'
      unfold a at he';linarith
    | succ n ih =>
      let u : E := (2:ℝ)⁻¹ • z
      have hu : u+u=z := by unfold u;module
      have he := h₂ u
      rw [hu] at he
      have hn : ‖B u‖=2⁻¹*‖B z‖ := by
        rw [show B u=(2:ℝ)⁻¹ • B z by unfold u;rw [map_smul],norm_smul,
          Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
      have hs := ih u
      rw [hn] at hs
      rw [pow_succ (1/4:ℝ) n]
      linarith only [hs,mul_le_mul_of_nonneg_left he
        (show 0 ≤ 1+(1/4:ℝ)^n*(π*((2:ℝ)⁻¹*‖B z‖)^2) by positivity)]
  have ht' := (tendsto_const_nhds (x:=(1:ℝ))).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/4:ℝ) by norm_num)
      (by norm_num)).mul_const (π*‖B v‖^2))
  have hf := ge_of_tendsto' ((ht').mul_const (l v)) (fun n => hv n v)
  rw [zero_mul,add_zero,one_mul] at hf
  rw [mul_comm,←le_div_iff₀ ht,←Real.le_log_iff_exp_le (div_pos (moment_pos hg h v) ht)]
  exact hf

theorem Nice.wt_neg (h : Nice R B) (x : E) : wt B (-x)=wt B x := by
  by_cases hv : wt B x=0
  · rw [hv]
    by_contra hn
    obtain ⟨v,he⟩ := h.repr hn
    have hu : B (-v)=x := by rw [map_neg,he,neg_neg]
    rw [←hu,h.wt_eq] at hv;exact (exp_pos _).ne' hv
  obtain ⟨v,rfl⟩ := h.repr hv
  rw [←map_neg,h.wt_eq,h.wt_eq];simp
theorem Nice.wt_rot (h : Nice R B) (x : E) : wt B (R x)=wt B x := by
  by_cases hv : wt B x=0
  · rw [hv]
    by_contra hn
    obtain ⟨v,e⟩ := h.repr hn
    have hu : B (R.symm v)=x :=
      R.injective (by rw [←h.comm,R.apply_symm_apply,e])
    rw [←hu,h.wt_eq] at hv;exact (exp_pos _).ne' hv
  obtain ⟨v,rfl⟩ := h.repr hv
  rw [←h.comm,h.wt_eq,h.wt_eq,h.comm,R.inner_map_map]

def preserves (G : Point ι →+ E) (R : Rigid E) :=
  ∃ t : Equiv.Perm (Point ι), ∀ i, G (t i)=R (G i)
theorem moment_neg (G : Point ι →+ E) (h : Nice R B) (z : E) :
    moment G B (-z)=moment G B z := by
  unfold moment
  rw [←Equiv.tsum_eq (Equiv.neg (Point ι)) (fun i => tilt B (-z) (G i))]
  simp [tilt,h.wt_neg]
theorem moment_rot (hp : preserves G R) (h : Nice R B) (z : E) (j : ℕ) :
    moment G B ((R^j) z)=moment G B z := by
  obtain ⟨t,ht⟩ := hp
  induction j with
  | zero => rfl
  | succ j ih =>
    conv_rhs => rw [←ih]
    unfold moment
    rw [←Equiv.tsum_eq t (fun i => tilt B ((R^(j+1)) z) (G i))]
    apply tsum_congr;intro i
    rw [pow_succ',ht,tilt,tilt,h.wt_rot]
    change _*exp (2*⟪R _,R _⟫)=_
    rw [R.inner_map_map];rfl

def variance (B : Op E) (v x : E) := wt B x*⟪x,v⟫^2
theorem variance_le (B : Op E) (v x : E) :
    variance B v x ≤ (tilt B v x+tilt B (-v) x-2*wt B x)/4 := by
  let a := ⟪x,v⟫
  have he : a^2 ≤ Real.sinh a^2 := by
    rcases le_total 0 a with ha|ha
    · exact pow_le_pow_left₀ ha (Real.self_le_sinh_iff.mpr ha) 2
    · nlinarith [Real.sinh_le_self_iff.mpr ha]
  have hu : a^2 ≤ (exp (2*a)+exp (-(2*a))-2)/4 := by
    rw [Real.sinh_sq] at he
    linarith [Real.cosh_eq (2*a),Real.cosh_two_mul a,Real.sinh_sq a]
  rw [variance,tilt,tilt,inner_neg_right,mul_neg]
  convert mul_le_mul_of_nonneg_left hu (wt_nn B x) using 1 <;> first | rfl | unfold a;ring
theorem decays.var_bound (hg : decays G) (h : Nice R B) (v : E) :
    Summable (fun i => variance B v (G i)) ∧
    (∑' i, variance B v (G i)) ≤ (moment G B v-total G B)/2 := by
  have hs := (((hg.tilt h v).add (hg.tilt h (-v))).sub ((hg.wt h).mul_left 2)).div_const 4
  have hm := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (wt_nn B (G i)) (sq_nonneg ⟪G i,v⟫))
    (fun i => variance_le B v (G i)) hs
  refine ⟨hm,le_trans (hm.tsum_le_tsum (fun i => variance_le B v (G i)) hs) ?_⟩
  rw [tsum_div_const,((hg.tilt h v).add (hg.tilt h (-v))).tsum_sub ((hg.wt h).mul_left 2),
    (hg.tilt h v).tsum_add (hg.tilt h (-v)),tsum_mul_left,←total,←moment,←moment,moment_neg G h]
  exact le_of_eq (by ring)

open InnerProductSpace
def move (B : Op E) (R : Rigid E) (d : ℕ) (v : E) :=
  ∑ i ∈ range d,rankOne ℝ (B ((R^i) v)) (B ((R^i) v))
theorem Nice.comm_pow (h : Nice R B) (v : E) (i : ℕ) :
    B ((R^i) v)=(R^i) (B v) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ']
    change B (R ((R^i) v))=R ((R^i) (B v))
    rw [h.comm,ih]
theorem move_apply (B : Op E) (R : Rigid E) (d : ℕ) (v x : E) :
    move B R d v x=∑ i ∈ range d, ⟪B ((R^i) v),x⟫ • B ((R^i) v) := by
  simp only [move,ContinuousLinearMap.sum_apply,rankOne_apply]
theorem Nice.move_comm (h : Nice R B) {d : ℕ} (hd : R^d=1) (v x : E) :
    move B R d v (R x)=R (move B R d v x) := by
  let f (i : ℕ) := ⟪B ((R^i) v),R x⟫ • B ((R^i) v)
  have e : f d=f 0 := by simp [f,hd]
  have he : ∑ i ∈ range d, f i=∑ i ∈ range d, f (i+1) := by
    have ht := sum_range_succ' f d
    rw [sum_range_succ,e] at ht
    exact add_right_cancel ht
  rw [move_apply,move_apply,map_sum,he]
  refine sum_congr rfl (fun i _ => ?_)
  unfold f
  rw [pow_succ']
  change ⟪B (R _),R x⟫ • B (R _)=_
  rw [h.comm,R.inner_map_map,map_smul]
  rfl

theorem move_symm (B : Op E) (R : Rigid E) (d : ℕ) (v x y : E) :
    ⟪x,move B R d v y⟫=⟪move B R d v x,y⟫ := by
  rw [move_apply,move_apply,inner_sum,sum_inner]
  exact sum_congr rfl fun i _ => by
    rw [real_inner_smul_right,real_inner_smul_left,real_inner_comm _ x,mul_comm]

theorem move_inner (B : Op E) (R : Rigid E) (d : ℕ) (v x : E) :
    ⟪x,move B R d v x⟫=∑ i ∈ range d, ⟪x,B ((R^i) v)⟫^2 := by
  rw [move_apply,inner_sum]
  exact sum_congr rfl fun i _ => by rw [real_inner_smul_right,real_inner_comm x _,sq]

theorem trace_move (h : Nice R B) (d : ℕ) (v : E) (t : ℝ) :
    massTr (B-t • move B R d v)=massTr B-t*d*‖B v‖^2 := by
  rw [trace_basis,trace_basis,show (∑ i, ⟪stdOrthonormalBasis ℝ E i,B (stdOrthonormalBasis ℝ E i)⟫)
      =massTr B from (trace_basis B).symm]
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    inner_sub_right,real_inner_smul_right,move_inner,sum_sub_distrib,←mul_sum]
  rw [sum_comm (s:=univ) (t:=range d)]
  simp only [OrthonormalBasis.sum_sq_inner_right,h.comm_pow,LinearIsometryEquiv.norm_map,sum_const,
    card_range,nsmul_eq_mul,←trace_basis,mul_assoc]

def rate (B : Op E) (d : ℕ) (v : E) : ℝ := 1+d*⟪v,B v⟫
theorem rate_pos (h : Nice R B) (d : ℕ) (v : E) : 0 < rate B d v :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Nat.cast_nonneg _) (h.pos _))
theorem move_bound (h : Nice R B) (d : ℕ) (v x : E) :
    ⟪x,move B R d v x⟫ ≤ rate B d v*⟪x,B x⟫ := by
  rw [move_inner]
  apply le_trans (sum_le_sum (s:=range d) (fun i _ => h.cs x ((R^i) v)))
  simp only [h.comm_pow,LinearIsometryEquiv.inner_map_map,sum_const,card_range,nsmul_eq_mul]
  unfold rate;linarith [h.pos x]

def shrink (B : Op E) (R : Rigid E) (d : ℕ) (v : E) (t : ℝ) :=
  B-(t/(1+t*rate B d v)) • move B R d v
theorem Nice.shrunk (h : Nice R B) {d : ℕ} (hd : R^d=1) (v : E) {t : ℝ} (ht : 0 < t) :
    Nice R (shrink B R d v t) := by
  have hh := rate_pos h d v
  unfold shrink
  constructor
  · intro x
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,inner_sub_right,
      real_inner_smul_right,sub_nonneg,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0<1+t*rate B d v)]
    linarith only [mul_le_mul_of_nonneg_left (move_bound h d v x) ht.le,h.pos x]
  · intro x y
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,inner_sub_left,
      real_inner_smul_left,inner_sub_right,real_inner_smul_right,h.symm x y,move_symm]
  · intro x
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,h.move_comm hd,
      h.comm,map_sub,map_smul]

theorem shrink_est (h : Nice R B) (d : ℕ) (v y b : E) {t : ℝ} (ht : 0<t) :
    t/(1+t*rate B d v)*⟪y,move B R d v y⟫ ≤
      t*⟪b,move B R d v b⟫+⟪y-b,B (y-b)⟫ := by
  have hp := rate_pos h d v
  let u := t*rate B d v
  have hu : 0 < u := mul_pos ht hp
  have hv (i : ℕ) :
      u*⟪y,B ((R^i) v)⟫^2 ≤ u*(1+u)*⟪b,B ((R^i) v)⟫^2+(1+u)*⟪y-b,B ((R^i) v)⟫^2 := by
    rw [inner_sub_left]
    linarith only [sq_nonneg (⟪y,B ((R^i) v)⟫-(1+u)*⟪b,B ((R^i) v)⟫)]
  have hk := sum_le_sum (s:=range d) (fun i _ => hv i)
  rw [sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,←move_inner,←move_inner,←move_inner] at hk
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hp
  unfold u at hk
  linarith only [hk,mul_le_mul_of_nonneg_left (move_bound h d v (y-b))
    (show 0 ≤ 1+t*rate B d v by positivity)]

def diffSum (B : Op E) (R : Rigid E) (d : ℕ) (v x : E) :=
  ∑ i ∈ range d, variance B ((R^i) v) x
theorem shrink_lower (h : Nice R B) (d : ℕ) (v x : E) {t : ℝ} (ht : 0<t) :
    wt B x-t*diffSum B R d v x ≤ wt (shrink B R d v t) x := by
  by_cases hx : wt B x=0
  · simpa [hx,diffSum,variance] using (wt_nn (shrink B R d v t) x)
  obtain ⟨b,rfl⟩ := h.repr hx
  have eq : diffSum B R d v (B b)=wt B (B b)*⟪b,move B R d v b⟫ := by
    simp only [diffSum,variance,←mul_sum,move_inner,h.symm b]
  rw [eq,h.wt_eq]
  apply le_ciInf
  intro y
  apply le_trans (b:=exp (-⟪b,B b⟫)*exp (-t*⟪b,move B R d v b⟫))
  · linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t*⟪b,move B R d v b⟫))
      (exp_pos (-⟪b,B b⟫)).le]
  rw [←exp_add,exp_le_exp,shrink,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    inner_sub_right,real_inner_smul_right]
  have he := shrink_est h d v y b ht
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,h.symm b y,
    real_inner_comm (B b) y] at he
  linarith only [he]
theorem decays.diff (hg : decays G) (h : Nice R B) (d : ℕ) (v : E) :
    Summable (fun i => diffSum B R d v (G i)) :=
  summable_sum (fun _ _ => (hg.var_bound h _).1)
theorem total_lower (hg : decays G) (h : Nice R B) (hp : preserves G R)
    {d : ℕ} (hd : R^d=1) (v : E) {t : ℝ} (ht : 0<t) :
    total G B-t*(d*((moment G B v-total G B)/2)) ≤ total G (shrink B R d v t) := by
  have hs := (hg.wt h).sub ((hg.diff h d v).mul_left t)
  apply le_trans _ (hs.tsum_le_tsum (fun i => shrink_lower h d v (G i) ht)
    (hg.wt (h.shrunk hd v ht)))
  rw [(hg.wt h).tsum_sub ((hg.diff h d v).mul_left t),tsum_mul_left,←total]
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ ht.le
  simp only [diffSum]
  rw [Summable.tsum_finsetSum (f:=fun i j => variance B ((R^i) v) (G j))
    (fun _ _ => (hg.var_bound h _).1)]
  apply le_trans (sum_le_sum (s:=range d) (fun i _ => (hg.var_bound h ((R^i) v)).2))
  simp only [moment_rot hp h,sum_const,card_range,nsmul_eq_mul,le_refl]

theorem scalar_test (A D H Z : ℝ) (hA : 0 ≤ A) (hD : 0 < D) (hZ : 0 ≤ Z)
    (h : ∀ t : ℝ, 0 < t → exp (t/(1+t*D)*A)*(Z-t*H) ≤ Z) :
    A*Z ≤ H := by
  have e (t : ℝ) (ht : 0 < t) : A*Z ≤ H+t*(D+A)*H := by
    have h₁ : 0 < 1+t*D := by positivity
    have h₂ : 0 ≤ t/(1+t*D)*A := by positivity
    by_cases hh : 0 ≤ Z-t*H
    · have h₃ := (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hh).trans (h t ht)
      apply le_of_mul_le_mul_left _ ht
      have h₄ := mul_le_mul_of_nonneg_left h₃ h₁.le
      field_simp at h₄
      linarith only [h₄]
    · have hh' : 0 < H := by
        by_contra! hx
        exact hh (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos ht.le hx).trans hZ))
      linarith [mul_le_mul_of_nonneg_left (not_le.mp hh).le hA,mul_nonneg (mul_nonneg ht.le hD.le) hh'.le]
  have ht : Tendsto (fun t : ℝ => H+t*(D+A)*H) (𝓝[>] 0) (𝓝 H) := by
    have hf : Continuous (fun t : ℝ => H+t*(D+A)*H) := by fun_prop
    simpa using (hf.continuousWithinAt (x:=(0:ℝ)) (s:=Set.Ioi 0)).tendsto
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono e)

theorem opt_tilt (hg : decays G) (h : Nice R B) (hp : preserves G R) {d : ℕ}
    (hd : R^d=1) (hn : 0<d) (hmax : ∀ A, Nice R A → score G A ≤ score G B) (v : E) :
    total G B*(1+π*‖B v‖^2) ≤ moment G B v := by
  let A := π/2*d*‖B v‖^2
  let H := (d:ℝ)*((moment G B v-total G B)/2)
  have hs : A*total G B ≤ H := by
    apply scalar_test A (rate B d v) H _ (by unfold A;positivity) (rate_pos h _ _) (by linarith [hg.pos h])
    intro t ht
    apply (mul_le_mul_of_nonneg_left (total_lower hg h hp hd v ht) (exp_pos _).le).trans
    apply le_of_mul_le_mul_left _ (exp_pos (-(π/2)*massTr B))
    have he := hmax _ (h.shrunk hd v ht)
    rw [score_eq,score_eq] at he
    apply le_trans _ he
    rw [←mul_assoc,←exp_add,show massTr (shrink B R d v t)=
      massTr B-t/(1+t*rate B d v)*d*‖B v‖^2 from trace_move h _ _ _]
    exact le_of_eq (by unfold A;ring_nf)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<d by positivity)
  unfold A H at hs
  linarith only [hs]

def bump (x : E) := exp (-π*‖x‖^2)
def lump (G : Point ι →+ E) (B : Op E) (y : E) :=
  ∑' i, wt B (G i-y)
theorem lump_eq (G : Point ι →+ E) (h : Nice R B) (v : E) :
    lump G B (B v)=wt B (B v)*moment G B v := by
  rw [lump,moment,←tsum_mul_left]
  exact tsum_congr fun i => by rw [h.wt_shift,tilt];ring
theorem lump_sum (hg : decays G) (h : Nice R B) (v : E) :
    Summable (fun i => wt B (G i-B v)) := by
  have e (i : Point ι) : wt B (G i-B v)=wt B (B v)*tilt B v (G i) := by
    rw [h.wt_shift,tilt];ring
  simp_rw [e];exact (hg.tilt h v).mul_left _
theorem lump_invar (G : Point ι →+ E) (B : Op E) (i : Point ι) (y : E) :
    lump G B (y-G i)=lump G B y := by
  unfold lump
  rw [←Equiv.tsum_eq (Equiv.addRight i) (fun j => wt B (G j-y))]
  apply tsum_congr;intro j
  change wt B _=wt B (G (j+i)-y)
  rw [map_add];congr 1;abel
theorem lump_point (h : Nice R B)
    (he : ∀ v, total G B*exp (π*‖B v‖^2) ≤ moment G B v) (v : E) (i : Point ι) :
    total G B*wt B (G i-B v) ≤ lump G B (B v)*bump (G i-B v) := by
  by_cases ht : wt B (G i-B v)=0
  · rw [ht,mul_zero]
    exact mul_nonneg (tsum_nonneg (fun _ => wt_nn _ _)) (exp_pos _).le
  obtain ⟨u,hu⟩ := h.repr ht
  rw [←hu,←lump_invar G B i (B v),←neg_sub (G i),←hu,←map_neg,lump_eq G h,
    map_neg,h.wt_neg,bump,neg_mul]
  have hn := he (-u)
  rw [map_neg,norm_neg] at hn
  rw [exp_neg,←div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_left hn (wt_nn B (B u))]

def thick (G : Point ι →+ E) (W : Submodule ℝ E) (c : ℝ) :=
  ∀ y ∈ W, ∃ l : Finset (Point ι), (∀ i ∈ l, G i ∈ W) ∧ c ≤ ∑ i ∈ l,bump (G i-y)
theorem thick_of (hg : decays G) (h : Nice R B)
    (he : ∀ v, total G B*exp (π*‖B v‖^2) ≤ moment G B v) {c : ℝ} (hc : c < total G B) :
    thick G (LinearMap.range B.toLinearMap) c := by
  rintro _ ⟨v,rfl⟩
  change ∃ l : Finset (Point ι), (∀ i ∈ l,G i ∈ LinearMap.range B.toLinearMap) ∧
    c ≤ ∑ i ∈ l,bump (G i-B v)
  have hp : 0 < lump G B (B v) := by
    rw [lump_eq G h,h.wt_eq]
    exact mul_pos (exp_pos _) (moment_pos hg h _)
  have hs : Tendsto (fun l : Finset (Point ι) =>
      ∑ i ∈ l, total G B*wt B (G i-B v)) atTop (𝓝 (total G B*lump G B (B v))) :=
    (lump_sum hg h v).hasSum.mul_left _
  obtain ⟨l,hl⟩ := (hs.eventually (lt_mem_nhds (mul_lt_mul_of_pos_right hc hp))).exists
  let p (i : Point ι) := wt B (G i-B v) ≠ 0
  refine ⟨l.filter p,?_,?_⟩
  · intro i hi
    obtain ⟨w,hw⟩ := h.repr (mem_filter.mp hi).2
    exact ⟨w+v,by change B (w+v)=_;rw [map_add,hw,sub_add_cancel]⟩
  apply le_of_mul_le_mul_right _ hp
  apply le_trans hl.le
  rw [mul_comm (∑ _ ∈ _,_),mul_sum]
  apply le_trans _ (sum_le_sum (s:=l.filter p) (fun i _ => lump_point h he v i))
  apply le_of_eq
  symm
  apply sum_subset (filter_subset _ _)
  intro i hi hnot
  have hv : ¬ p i := fun ha => hnot (mem_filter.mpr ⟨hi,ha⟩)
  simp [show wt B (G i-B v)=0 by simpa [p] using hv]

def normal (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Op E :=
  π⁻¹ • ContinuousLinearMap.id ℝ E
theorem normal_nice (R : Rigid E) : Nice R (normal E) := by
  constructor
  · intro v
    simp [normal,real_inner_smul_right,real_inner_self_eq_norm_sq]
    positivity
  · intro v w;simp [normal,real_inner_smul_right,real_inner_smul_left]
  · intro x;simp [normal]
theorem trace_normal : massTr (normal E)=π⁻¹*Module.finrank ℝ E := by
  rw [trace_basis]
  simp [normal,real_inner_smul_right,real_inner_self_eq_norm_sq,OrthonormalBasis.norm_eq_one,mul_comm]
theorem wt_normal (x : E) : wt (normal E) x=bump x := by
  have he : normal E (π • x)=x := inv_smul_smul₀ Real.pi_pos.ne' x
  have hv := (normal_nice (LinearIsometryEquiv.refl ℝ E)).wt_eq (π • x)
  rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,←neg_mul] at hv
  exact hv

def mass (G : Point ι →+ E) := ∑' i,bump (G i)
theorem decays.mass (hg : decays G) : Summable (fun i => bump (G i)) := by
  simp_rw [←wt_normal]
  exact hg.wt (normal_nice (LinearIsometryEquiv.refl ℝ E))

theorem reverse (hg : decays G) (hp : preserves G R)
    {d : ℕ} (hd : R^d=1) (hn : 0<d)
    (hm : exp ((Module.finrank ℝ E:ℝ)/2) < mass G) :
    ∃ (W : Submodule ℝ E) (c : ℝ), 1<c ∧ (∀ x ∈ W, R x ∈ W) ∧ thick G W c := by
  obtain ⟨B,h,hmax⟩ := score_max hg R
  have he : 1 < score G (normal E) := by
    rw [score_eq,trace_normal,show -(π/2)*(π⁻¹*(Module.finrank ℝ E:ℝ))=
      -((Module.finrank ℝ E:ℝ)/2) by field_simp,Real.exp_neg,inv_mul_eq_div,
      one_lt_div (by positivity)]
    simpa only [total,wt_normal,mass] using hm
  have hk := he.trans_le (hmax _ (normal_nice R))
  have hu : 1 < total G B := by
    rw [score_eq] at hk
    exact lt_of_lt_of_le hk (mul_le_of_le_one_left (by linarith [hg.pos h])
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by have := pi_pos;linarith) h.tr)))
  obtain ⟨c,hc,hc'⟩ := exists_between hu
  refine ⟨_,c,hc,?_,thick_of hg h (boosted hg h (opt_tilt hg h hp hd hn hmax)) hc'⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨R x,h.comm x⟩
end SmallMass
end

-- Unfold Gaussian sums on a fundamental cube using finite approximations.
noncomputable section
namespace Pack
open MeasureTheory Finset Real SmallMass
open scoped Classical BigOperators RealInnerProductSpace
variable {ι κ : Type} [Fintype ι]
abbrev V (ι : Type) := ι → ℝ
abbrev H (ι : Type) := EuclideanSpace ℝ ι
def coord : Point ι →+ V ι where
  toFun a i := (a i:ℝ)
  map_zero' := by ext;simp
  map_add' := by intros;ext;simp

theorem coord_val (i : ι) (a : Point ι) : coord a i=(a i:ℝ) := rfl
theorem coord_inj : Function.Injective (coord (ι:=ι)) := by
  intro a b he
  ext i
  simpa [coord_val] using congrFun he i

def cube (ι : Type) := Set.univ.pi (fun _ : ι => Set.Ico (0:ℝ) 1)
theorem cube_sub : cube ι ⊆ Set.Icc (0 : V ι) 1 := by
  intro x hx
  have h := Set.mem_univ_pi.mp hx
  exact ⟨fun i => (h i).1,fun i => (h i).2.le⟩
theorem cube_meas : MeasurableSet (cube ι) := MeasurableSet.univ_pi fun _ => measurableSet_Ico
theorem cube_vol : volume (cube ι)=1 := by
  rw [volume_pi,cube,Measure.pi_pi]
  simp [Real.volume_Ico]
theorem cube_const (c : ℝ) : (∫ _ : V ι in cube ι,c)=c := by
  rw [setIntegral_const,Measure.real,cube_vol,ENNReal.toReal_one,one_smul]
theorem cube_int {A : Type} [NormedAddCommGroup A] {f : V ι → A} (hf : Continuous f) :
    IntegrableOn f (cube ι) volume :=
  (hf.continuousOn.integrableOn_compact (K:=Set.Icc 0 1) isCompact_Icc).mono_set cube_sub

theorem separate {x : V ι} {a b : Point ι} (ha : x-coord a ∈ cube ι) (hb : x-coord b ∈ cube ι) :
    a=b := by
  funext i
  have h₁ := Set.mem_univ_pi.mp ha i
  have h₂ := Set.mem_univ_pi.mp hb i
  simp only [Set.mem_Ico,Pi.sub_apply,coord_val] at h₁ h₂
  rcases lt_trichotomy (a i) (b i) with hab|hab|hab
  · have hh : (a i:ℝ)+1 ≤ (b i:ℝ) := by exact_mod_cast hab
    linarith
  · exact hab
  · have hh : (b i:ℝ)+1 ≤ (a i:ℝ) := by exact_mod_cast hab
    linarith

theorem integral_pieces {f : V ι → ℝ} (hi : Integrable f volume) (hn : ∀ x, 0 ≤ f x)
    (l : Finset (Point ι)) :
    (∑ a ∈ l, ∫ x in cube ι, f (x+coord a)) ≤ ∫ x,f x := by
  let g (a : Point ι) := (cube ι).indicator (fun x => f (x+coord a))
  let h (a : Point ι) (x : V ι) := g a (x-coord a)
  have hg (a : Point ι) : Integrable (h a) volume := by
    simp only [h,sub_eq_add_neg]
    exact ((hi.comp_add_right _).indicator cube_meas).comp_add_right _
  have he (a : Point ι) : (∫ x in cube ι,f (x+coord a))=∫ x,h a x := by
    simp only [h,sub_eq_add_neg,integral_add_right_eq_self]
    exact (integral_indicator cube_meas).symm
  simp_rw [he]
  rw [←integral_finsetSum l (f:=h) (fun a _ => hg a)]
  apply integral_mono (integrable_finsetSum _ (fun a _ => hg a)) hi
  intro x
  dsimp only
  by_cases ha : ∃ a ∈ l, x-coord a ∈ cube ι
  · obtain ⟨a,hal,hc⟩ := ha
    rw [sum_eq_single_of_mem a hal]
    · simp only [h,g,Set.indicator_of_mem hc,sub_add_cancel,le_refl]
    intro b _ hb
    exact Set.indicator_of_notMem (fun hb' => hb (separate hb' hc)) _
  push Not at ha
  rw [sum_eq_zero (f:=fun i => h i x) (fun a hal => Set.indicator_of_notMem (ha a hal) (fun x => f (x+coord a)))]
  exact hn _

theorem compact_sums {X : Type} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    {f : κ → X → ℝ} (hf : ∀ i, Continuous (f i)) (hn : ∀ i x, 0 ≤ f i x)
    {g : X → ℝ} (hg : Continuous g)
    (h : ∀ x ∈ K, ∃ l : Finset κ, g x < ∑ i ∈ l,f i x) :
    ∃ l : Finset κ, ∀ x ∈ K, g x < ∑ i ∈ l,f i x := by
  let U (l : Finset κ) := {x | g x < ∑ i ∈ l,f i x}
  have ho (l : Finset κ) : IsOpen (U l) :=
    isOpen_lt hg (continuous_finsetSum _ (fun i _ => hf i))
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover U ho (fun x hx => Set.mem_iUnion.mpr (h x hx))
  refine ⟨t.biUnion id,fun x hx => ?_⟩
  obtain ⟨l,hl,hx⟩ := Set.mem_iUnion₂.mp (ht hx)
  exact lt_of_lt_of_le hx (sum_le_sum_of_subset_of_nonneg
    (fun i hi => mem_biUnion.mpr ⟨l,hl,hi⟩) (fun i _ _ => hn _ _))

theorem periodic_lower {f : V ι → ℝ} (hf : Continuous f)
    (hi : Integrable f volume) (hn : ∀ x, 0 ≤ f x)
    {a : ℝ} (h : ∀ x, ∃ l : Finset (Point ι), a ≤ ∑ i ∈ l, f (x+coord i)) :
    a ≤ ∫ x,f x := by
  by_contra! hh
  obtain ⟨c,hc,hc'⟩ := exists_between hh
  obtain ⟨l,hl⟩ := compact_sums (isCompact_Icc (a:=(0:V ι)) (b:=1))
    (f:=fun i x => f (x+coord i)) (fun i => by fun_prop) (fun i x => hn _) (g:=fun _ => c)
    continuous_const (fun x _ => by obtain ⟨l,e⟩ := h x;exact ⟨l,hc'.trans_le e⟩)
  apply hc.not_ge
  apply le_trans _ (integral_pieces hi hn l)
  rw [←integral_finsetSum l (f:=fun i x => f (x+coord i)) (fun a _ => (hi.comp_add_right _).integrableOn),
    ←cube_const (ι:=ι) c]
  exact setIntegral_mono_on (cube_int continuous_const) (cube_int (by fun_prop)) cube_meas
    (fun x hx => (hl x (cube_sub hx)).le)

def sqn (x : V ι) := ∑ i,x i^2
def gauss (s : ℝ) (x : V ι) := exp (-π*s^2*sqn x)

theorem gauss_nn (s : ℝ) (x : V ι) : 0 ≤ gauss s x := (exp_pos _).le
theorem gauss_ct (s : ℝ) : Continuous (gauss s (ι:=ι)) := by unfold gauss sqn;fun_prop
theorem gauss_prod (s : ℝ) (x : V ι) :
    gauss s x=∏ i,exp (-(π*s^2)*x i^2) := by
  rw [gauss,sqn,mul_sum,←Real.exp_sum,neg_mul]

theorem gauss_int {s : ℝ} (hs : 0<s) : Integrable (gauss s (ι:=ι)) volume := by
  change Integrable (fun x : V ι => gauss s x) _
  simp_rw [gauss_prod]
  rw [volume_pi]
  exact Integrable.fintype_prod (f:=fun _ x => exp (-(π*s^2)*x^2))
    (fun _ => integrable_exp_neg_mul_sq (by positivity))

theorem integral_gauss {s : ℝ} (hs : 0<s) : (∫ x : V ι,gauss s x)=s⁻¹^Fintype.card ι := by
  simp_rw [gauss_prod]
  rw [volume_pi,integral_fintype_prod_eq_prod (fun _ x => exp (-(π*s^2)*x^2))]
  simp_rw [integral_gaussian, show π/(π*s^2)=s⁻¹^2 by field_simp,Real.sqrt_sq (by positivity : 0 ≤ s⁻¹)]
  simp

abbrev Lin (ι : Type) := V ι →ₗ[ℝ] V ι
theorem unit_det {T : Lin ι} (h : |LinearMap.det T|=1) :
    MeasurePreserving T volume volume := by
  have hn : LinearMap.det T≠0 := by intro e;simp [e] at h
  refine ⟨T.continuous_of_finiteDimensional.measurable,?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn,abs_inv,h]
  simp
theorem integral_comp {T : Lin ι} (h : |LinearMap.det T|=1) {f : V ι → ℝ} (hf : Continuous f) :
    (∫ x,f (T x))=∫ x,f x := by
  rw [←integral_map (unit_det h).measurable.aemeasurable hf.aestronglyMeasurable,(unit_det h).map_eq]

theorem sum_pi {k : Type} [RCLike k] {f : ι → ℤ → k} {c : ι → k}
    (h : ∀ i,HasSum (f i) (c i)) : HasSum (fun x : Point ι => ∏ i,f i (x i)) (∏ i,c i) := by
  have eq : Measure.pi (fun _ : ι => Measure.count (α:=ℤ))=Measure.count := by
    apply Measure.ext_of_singleton
    intro x
    simp [Measure.pi_singleton]
  have hi i := integrable_count_iff.mpr (h i).summable.norm
  have hp := Integrable.fintype_prod hi
  have he := integral_fintype_prod_eq_prod (μ:=fun _ => Measure.count) f
  rw [eq] at hp he
  simp_rw [integral_countable hp,integral_countable (hi _),Measure.real,
    Measure.count_singleton,ENNReal.toReal_one,one_smul,(h _).tsum_eq] at he
  rw [←he]
  exact (integrable_count_iff.mp hp).of_norm.hasSum

theorem geom_sum {s : ℝ} (hs : 0<s) :
    Summable (fun x : ℤ => exp (-s*|(x:ℝ)|)) := by
  have h := summable_geometric_of_lt_one (exp_pos (-s)).le (exp_lt_one_iff.mpr (by linarith))
  simp_rw [←exp_nat_mul] at h
  apply Summable.of_nat_of_neg <;> simpa [mul_comm] using h

def lat (U : V ι ≃ₗ[ℝ] H ι) : Point ι →+ H ι := U.toLinearMap.toAddMonoidHom.comp coord
theorem lat_val (U : V ι ≃ₗ[ℝ] H ι) (i : Point ι) : lat U i=U (coord i) := rfl
theorem lat_inj (U : V ι ≃ₗ[ℝ] H ι) : Function.Injective (lat U) :=
  U.injective.comp coord_inj

theorem lat_decay (U : V ι ≃ₗ[ℝ] H ι) : decays (lat U) := by
  let A := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let C := (Fintype.card ι:ℝ)*‖A‖+1
  have hc : 0<C := by unfold C;positivity
  have hs := (sum_pi (ι:=ι) (fun _ => (geom_sum (inv_pos.mpr hc)).hasSum)).summable
  refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) ?_ hs
  intro x
  simp only [←exp_sum,←mul_sum,exp_le_exp]
  have h : ∑ i,|(x i:ℝ)| ≤ C*‖lat U x‖ := by
    have ha : A (lat U x)=coord x := U.symm_apply_apply _
    calc
      _ ≤ ∑ _i : ι,‖A‖*‖lat U x‖ := by
        apply sum_le_sum
        intro i _
        have he := A.le_opNorm (lat U x)
        rw [ha] at he
        exact (norm_le_pi_norm (coord x) i).trans he
      _ ≤ _ := by simp only [sum_const,card_univ,nsmul_eq_mul,C];nlinarith [norm_nonneg (lat U x)]
  rw [neg_mul,neg_mul,inv_mul_eq_div]
  linarith [(div_le_iff₀ hc).mpr (h.trans_eq (mul_comm _ _)),norm_nonneg (lat U x)]

abbrev D (ι : Type) := ι ⊕ ι
def fst {A : Type} (x : D ι → A) (i : ι) := x (.inl i)
def snd {A : Type} (x : D ι → A) (i : ι) := x (.inr i)
def pair {A : Type} (x y : ι → A) : D ι → A := Sum.elim x y
@[simp] theorem fst_pair {A : Type} (x y : ι → A) : fst (pair x y)=x := rfl
@[simp] theorem snd_pair {A : Type} (x y : ι → A) : snd (pair x y)=y := rfl
@[simp] theorem pair_eta {A : Type} (x : D ι → A) : pair (fst x) (snd x)=x := by
  funext i;cases i <;> rfl

def block (T : Lin ι) : Lin (D ι) where
  toFun x := pair ((128:ℝ)⁻¹ • fst x) ((128:ℝ) • (snd x-T (fst x)))
  map_add' x y := by
    have hl : fst (x+y)=fst x+fst y := rfl
    have hr : snd (x+y)=snd x+snd y := rfl
    rw [hl,hr,map_add,add_sub_add_comm,smul_add,smul_add]
    ext i;cases i <;> rfl
  map_smul' a x := by
    have hl : fst (a • x)=a • fst x := rfl
    have hr : snd (a • x)=a • snd x := rfl
    rw [hl,hr,map_smul,←smul_sub,smul_comm _ a,smul_comm (128:ℝ) a]
    ext i;cases i <;> rfl

theorem block_det (T : Lin ι) : |LinearMap.det (block T)|=1 := by
  have he : LinearMap.toMatrix' (block T)=Matrix.fromBlocks
      ((128:ℝ)⁻¹ • (1:Matrix ι ι ℝ)) 0 ((-128:ℝ) • LinearMap.toMatrix' T)
      ((128:ℝ) • (1:Matrix ι ι ℝ)) := by
    have hl (j : ι) : fst (Pi.single (Sum.inl j) (1:ℝ) : V (D ι))=Pi.single j 1 := by
      ext i;simp [fst,Pi.single_apply]
    have hr (j : ι) : fst (Pi.single (Sum.inr j) (1:ℝ) : V (D ι))=0 := by
      ext i;simp [fst,Pi.single_apply]
    ext i j
    cases i <;> cases j <;>
      simp [LinearMap.toMatrix'_apply,block,pair,hl,hr,snd,Pi.single_apply, Matrix.one_apply]
  rw [←LinearMap.det_toMatrix',he,Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul,Matrix.det_smul]
  simp [←mul_pow]

def embed (T : Lin ι) : V (D ι) ≃ₗ[ℝ] H (D ι) :=
  ((block T).equivOfDetNeZero (by
    intro h;have := block_det T;simp [h] at this)).trans
    (WithLp.linearEquiv 2 ℝ (V (D ι))).symm

theorem embed_bump (T : Lin ι) (x : V (D ι)) :
    bump (embed T x)=gauss 1 (block T x) := by
  change exp (-π*‖(WithLp.toLp 2 (block T x) : H (D ι))‖^2)=_
  rw [PiLp.norm_sq_eq_of_L2]
  simp [gauss,sqn,Real.norm_eq_abs]

def kernel (T : Lin ι) (x : V ι) := gauss 128⁻¹ x*gauss 128 (T x)
theorem embed_pair (T : Lin ι) (x y : V ι) :
    bump (embed T (pair x y))=gauss 128⁻¹ x*gauss 128 (y-T x) := by
  rw [embed_bump,gauss,gauss,gauss,←exp_add]
  congr 1
  simp only [sqn,Fintype.sum_sum_type,block,LinearMap.coe_mk,AddHom.coe_mk,pair,Sum.elim_inl,
    Sum.elim_inr,Pi.smul_apply,smul_eq_mul,mul_pow,←mul_sum, fst,snd]
  change -π*1^2*(_+128^2*∑ i,(y-T x) i ^2)=_
  ring

theorem kernel_int (T : Lin ι) : Integrable (kernel T) volume := by
  have ht := T.continuous_of_finiteDimensional
  apply (gauss_int (by norm_num : (0:ℝ)<128⁻¹)).mono'
    ((gauss_ct _).mul ((gauss_ct _).comp ht)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  dsimp [Function.comp]
  rw [abs_of_nonneg (mul_nonneg (gauss_nn _ _) (gauss_nn _ _))]
  apply mul_le_of_le_one_right (gauss_nn _ _)
  exact exp_le_one_iff.mpr (by rw [neg_mul,neg_mul]; unfold sqn;exact neg_nonpos.mpr (by positivity))

def J (T : Lin ι) := ∫ x,kernel T x
theorem kernel_ct (T : Lin ι) : Continuous (kernel T) :=
  (gauss_ct _).mul ((gauss_ct _).comp T.continuous_of_finiteDimensional)
theorem kernel_nn (T : Lin ι) (x : V ι) : 0 ≤ kernel T x := mul_nonneg (gauss_nn _ _) (gauss_nn _ _)

variable [Fintype κ]
theorem slice {U : V ι ≃ₗ[ℝ] H ι} {W : Submodule ℝ (H ι)} {c : ℝ}
    (h : thick (lat U) W c)
    (L : V κ →ₗ[ℝ] H ι) (hL : ∀ x,L x ∈ W)
    (p : Point ι → Point κ) (hp : ∀ i,lat U i ∈ W → lat U i=L (coord (p i)))
    (t : Finset (Point κ))
    (ht : ∀ a ∈ t,∀ b ∈ t, ∀ i,lat U i ∈ W → ∀ j,lat U j ∈ W → a+p i=b+p j → a=b)
    {f : V κ → ℝ} (hf : ∀ x,bump (L x)=f x)
    (hi : Integrable f volume) (hc : Continuous f) (hn : ∀ x,0 ≤ f x) :
    t.card*c ≤ ∫ x,f x := by
  apply periodic_lower hc hi hn
  intro x
  choose u hu hv using fun a : Point κ => h _ (W.neg_mem (hL (x+coord a)))
  let g (z : (a : Point κ) × Point ι) := z.1+p z.2
  have hj : Set.InjOn g ↑(t.sigma u) := by
    rintro ⟨a,i⟩ ha ⟨b,j⟩ hb he
    obtain ⟨ha,hi⟩ := mem_sigma.mp ha
    obtain ⟨hb,hj⟩ := mem_sigma.mp hb
    have mi := hu a i hi
    have mj := hu b j hj
    have hab := ht a ha b hb i mi j mj he
    subst b
    have hij := add_left_cancel (show a+p i=a+p j from he)
    have : i=j := lat_inj U (by rw [hp i mi,hp j mj,hij])
    subst j;rfl
  refine ⟨(t.sigma u).image g,?_⟩
  have he : (∑ k ∈ (t.sigma u).image g,f (x+coord k))=
      ∑ a ∈ t,∑ i ∈ u a,bump (lat U i - -L (x+coord a)) := by
    rw [sum_image hj,sum_sigma]
    refine sum_congr rfl fun a _ => sum_congr rfl fun i hi => ?_
    dsimp [g]
    rw [map_add,←hf,←add_assoc,map_add,hp i (hu a i hi),sub_neg_eq_add,add_comm]
  exact (show (t.card:ℝ)*c ≤ ∑ k ∈ (t.sigma u).image g,f (x+coord k) by
    rw [he]
    simpa using sum_le_sum (s:=t) (fun a _ => hv a))

def line (A B : Lin ι) : V ι →ₗ[ℝ] V (D ι) where
  toFun x := pair (A x) (B x)
  map_add' x y := by rw [map_add,map_add];ext i;cases i <;> rfl
  map_smul' a x := by rw [map_smul,map_smul];ext i;cases i <;> rfl

theorem coord_pair (a b : Point ι) : coord (pair a b)=pair (coord a) (coord b) := by
  ext i;cases i <;> rfl
theorem split_coord (i : Point (D ι)) : coord i=pair (coord (fst i)) (coord (snd i)) := by
  rw [←coord_pair,pair_eta]

variable {T : Lin ι} {W : Submodule ℝ (H (D ι))} {c : ℝ}
theorem not_full (h : thick (lat (embed T)) W c) (hc : 1<c) :
    ¬∀ x,embed T x ∈ W := by
  intro he
  have hi := ((unit_det (block_det T)).integrable_comp
    (gauss_ct 1).aestronglyMeasurable).2 (gauss_int zero_lt_one)
  have h₁ := slice h (embed T).toLinearMap he id (fun _ _ => rfl)
    {0} (by simp) (embed_bump T) hi ((gauss_ct _).comp (block T).continuous_of_finiteDimensional)
    (fun x => gauss_nn _ _)
  rw [integral_comp (block_det T) (gauss_ct _),integral_gauss zero_lt_one] at h₁
  exact hc.not_ge (by simpa using h₁)

theorem not_vertical (h : thick (lat (embed T)) W c) (hc : 1<c)
    (he : ∀ x,embed T (pair 0 x) ∈ W) :
    ∃ i : Point (D ι),lat (embed T) i ∈ W ∧ fst i≠0 := by
  by_contra! hh
  let L := (embed T).toLinearMap.comp (line 0 LinearMap.id)
  have hl x : bump (L x)=gauss 128 x := by
    change bump (embed T (pair 0 x))=_
    rw [embed_pair,map_zero,sub_zero]
    simp [gauss,sqn]
  have hm (i) (hi : lat (embed T) i ∈ W) : lat (embed T) i=L (coord (snd i)) := by
    rw [lat_val,split_coord,hh i hi,map_zero]
    rfl
  have h₁ := slice h L he snd hm {0} (by simp) hl (gauss_int (by norm_num)) (gauss_ct _) (gauss_nn _)
  rw [integral_gauss (by norm_num)] at h₁
  exact hc.not_ge (le_trans (by simpa using h₁)
    (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 128⁻¹) (by norm_num)))

theorem nonzero_vec (h : thick (lat (embed T)) W c) (hc : 1<c) :
    ∃ i : Point (D ι),lat (embed T) i ∈ W ∧ i≠0 := by
  by_contra! hh
  obtain ⟨l,hl,hs⟩ := h _ W.zero_mem
  have he := sum_le_sum_of_subset_of_nonneg (s:=l) (t:={0})
    (fun i hi => mem_singleton.mpr (hh i (hl i hi)))
    (f:=fun i => bump (lat (embed T) i-0)) (fun i _ _ => (exp_pos _).le)
  exact hc.not_ge (by simpa [bump] using hs.trans he)

theorem graph_bound (h : thick (lat (embed T)) W c) (hc : 1<c)
    (A : Lin ι) (he : ∀ x,embed T (pair x (A x)) ∈ W)
    (hp : ∀ i,lat (embed T) i ∈ W → coord (snd i)=A (coord (fst i)))
    (t : Finset (Point ι)) (htn : t.Nonempty)
    (ht : ∀ a ∈ t,∀ b ∈ t, ∀ i,lat (embed T) i ∈ W → ∀ j,lat (embed T) j ∈ W →
      a+fst i=b+fst j → a=b) :
    (t.card:ℝ)<J (T-A) := by
  let L := (embed T).toLinearMap.comp (line LinearMap.id A)
  have hl x : bump (L x)=kernel (T-A) x := by
    change bump (embed T (pair x (A x)))=_
    rw [embed_pair,kernel,LinearMap.sub_apply,←neg_sub (A x)]
    simp [gauss,sqn,sub_sq_comm]
  have hm (i) (hi : lat (embed T) i ∈ W) : lat (embed T) i=L (coord (fst i)) := by
    rw [lat_val,split_coord,hp i hi]
    rfl
  exact lt_of_lt_of_le (lt_mul_of_one_lt_right (by exact_mod_cast card_pos.mpr htn) hc)
    (slice h L he fst hm t ht hl (kernel_int _) (kernel_ct _) (kernel_nn _))

-- Negacyclic convolution, real Fourier coordinates, and an integrable majorant.
end Pack
end

noncomputable section
namespace Negacyclic
open Pack SmallMass Real Finset MeasureTheory
open scoped Classical BigOperators ComplexConjugate
variable {m l : ℕ} [NeZero m]
abbrev Vec (m : ℕ) := V (Fin m)
abbrev ZV (m : ℕ) := Point (Fin m)
def T (a : Vec m) : Lin (Fin m) where
  toFun x j := ∑ k,(if k≤j then a (j-k) else -a (j-k))*x k
  map_add' x y := by ext;simp [mul_add,sum_add_distrib]
  map_smul' b x := by ext;simp [mul_sum,mul_left_comm]

theorem T_val (a x : Vec m) (j : Fin m) :
    T a x j=∑ k,(if k≤j then a (j-k) else -a (j-k))*x k := rfl
theorem T_sub (a b : Vec m) : T (a-b)=T a-T b := by
  apply LinearMap.ext;intro x; funext i
  simp only [T_val,LinearMap.sub_apply,Pi.sub_apply,←sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  split <;> ring

def ev (z : ℂ) (x : Vec m) := ∑ i,(x i:ℂ)*z^i.val

theorem ev_mul {z : ℂ} (hz : z^m= -1) (a x : Vec m) :
    ev z (T a x)=ev z a*ev z x := by
  rw [show ev z a*ev z x=∑ k,(x k:ℂ)*z^k.val*ev z a by rw [mul_comm];simp only [ev,sum_mul]]
  simp only [ev,T_val,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [←Equiv.sum_comp (Equiv.addRight k),mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Equiv.coe_addRight,add_sub_cancel_right]
  by_cases h : i.val+k.val < m
  · have he := Fin.val_add_eq_of_add_lt h
    rw [if_pos (show k ≤ i+k by rw [Fin.le_def,he];omega),he,pow_add]
    ring
  have he : (i+k).val+m=i.val+k.val := by rw [Fin.val_add_eq_ite,if_pos (by omega)];omega
  rw [if_neg (show ¬k ≤ i+k by rw [Fin.le_def];omega),Complex.ofReal_neg]
  have hh : z^i.val*z^k.val= -(z^(i+k).val) := by
    rw [←pow_add,←he,pow_add,hz,mul_neg_one]
  linear_combination - (a i:ℂ)*(x k:ℂ) * hh

theorem half_neg {A : Type} [CommRing A] [IsDomain A] {z : A}
    (h : IsPrimitiveRoot z (2*m)) : z^m= -1 := by
  have hm := NeZero.pos m
  have he : (z^m)^2=1 := by rw [←pow_mul,mul_comm];exact h.pow_eq_one
  exact (sq_eq_one_iff.mp he).resolve_left (h.pow_ne_one_of_pos_of_lt hm.ne' (by omega))

def base (m : ℕ) := Complex.exp (2*(π:ℂ)*Complex.I/↑(2*m))
def root (m k : ℕ) := base m^(2*k+1)
theorem prim : IsPrimitiveRoot (base m) (2*m) := Complex.isPrimitiveRoot_exp _ (by have := NeZero.pos m;omega)
theorem root_pow (k : ℕ) : root m k ^ m= -1 := by
  rw [root,←pow_mul,mul_comm,pow_mul,half_neg prim,pow_add,pow_mul,neg_one_sq,one_pow,one_mul,pow_one]
theorem root_norm (k : ℕ) : ‖root m k‖=1 := by
  rw [root,norm_pow,prim.norm'_eq_one (by have := NeZero.pos m;omega),one_pow]
theorem root_nz (k : ℕ) : root m k≠0 :=
  pow_ne_zero _ (prim.ne_zero (by have := NeZero.pos m;omega))
theorem root_flip {k : ℕ} (hk : k < m) : root m (m-1-k)=conj (root m k) := by
  rw [←Complex.inv_eq_conj (root_norm _),]
  apply eq_inv_of_mul_eq_one_left
  rw [root,root,←pow_add,
    show 2*(m-1-k)+1+(2*k+1)=2*m by omega]
  exact prim.pow_eq_one

theorem root_sum {d : ℕ} (hd : d≠0) (hm : d < m) :
    ∑ k ∈ range m,root m k^d=0 := by
  have he : (base m^(2*d))^m=1 := by
    rw [←pow_mul,show 2*d*m=2*m*d by ring,pow_mul,prim.pow_eq_one,one_pow]
  have hz := geom_sum_mul (base m^(2*d)) m
  rw [he,sub_self] at hz
  have hh := (mul_eq_zero.mp hz).resolve_right
    (sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by omega) (by omega)))
  rw [←zero_mul (base m^d),←hh,sum_mul]
  apply sum_congr rfl
  intro k _
  rw [root,←pow_mul,←pow_mul,←pow_add]
  congr 1;ring

variable (e : m=l+l)
include e in
theorem half_sum {d : ℕ} (hd : d≠0) (hm : d < m) :
    ∑ k : Fin l,(root m k.val^d).re=0 := by
  have hu : ∑ k ∈ range m,(root m k^d).re=0 := by rw [←Complex.re_sum,root_sum hd hm,Complex.zero_re]
  have hh : ∑ k ∈ range l,(root m (l+k)^d).re=∑ k ∈ range l,(root m k^d).re := by
    rw [←sum_range_reflect (fun k => (root m (l+k)^d).re)]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    rw [show l+(l-1-k)=m-1-k by omega,root_flip (by omega),←map_pow,Complex.conj_re]
  rw [show range m=range (l+l) by rw [e],sum_range_add,hh] at hu
  rw [Fin.sum_univ_eq_sum_range (fun k => (root m k^d).re)]
  linarith

def col (l m i j : ℕ) := ∑ k : Fin l,
  ((root m k.val^i).re*(root m k.val^j).re+(root m k.val^i).im*(root m k.val^j).im)
include e in
theorem col_zero {i j : ℕ} (hi : i < m) (hj : j < i) : col l m i j=0 := by
  rw [←half_sum e (d:=i-j) (by omega) (by omega)]
  apply sum_congr rfl
  intro k _
  rw [pow_sub₀ _ (root_nz _) hj.le,←inv_pow,Complex.inv_eq_conj (root_norm _),
    ←map_pow,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

include e in
theorem col_eq (i j : Fin m) : col l m i.val j.val=if i=j then (l:ℝ) else 0 := by
  split_ifs with h
  · subst j
    unfold col
    simp_rw [←Complex.normSq_apply,Complex.normSq_eq_norm_sq,norm_pow,root_norm,one_pow]
    simp
  · rcases lt_or_gt_of_ne h with h|h
    · rw [show col l m i.val j.val=col l m j.val i.val by
        apply sum_congr rfl;intros;ring]
      exact col_zero e j.isLt h
    exact col_zero e i.isLt h

open Matrix
def pos : D (Fin l) ≃ Fin m := finSumFinEquiv.trans (finCongr e.symm)
def rr (k : Fin l) := pos e (.inl k)
def ii (k : Fin l) := pos e (.inr k)
def mat : Matrix (Fin m) (Fin m) ℝ := Matrix.of (fun i j =>
  Sum.elim (fun k => (root m k.val^j.val).re/√l)
    (fun k => (root m k.val^j.val).im/√l) ((pos e).symm i))

theorem mat_re (k : Fin l) (j : Fin m) : mat e (rr e k) j=(root m k.val^j.val).re/√l := by
  simp [mat,rr]
theorem mat_im (k : Fin l) (j : Fin m) : mat e (ii e k) j=(root m k.val^j.val).im/√l := by
  simp [mat,ii]
include e in
theorem lpos : 0 < l := by have := NeZero.pos m;omega
theorem ortho : (mat e)ᵀ*mat e=1 := by
  ext i j
  rw [Matrix.mul_apply,←Equiv.sum_comp (pos e),Fintype.sum_sum_type]
  change (∑ k, mat e (rr e k) i*mat e (rr e k) j)+(∑ k,mat e (ii e k) i*mat e (ii e k) j)=_
  simp_rw [mat_re,mat_im,div_mul_div_comm,Real.mul_self_sqrt (Nat.cast_nonneg _),←sum_div]
  rw [←add_div,←sum_add_distrib]
  change col l m i.val j.val/(l:ℝ)=_
  rw [col_eq e,Matrix.one_apply]
  split
  · exact div_self (by have := lpos e;positivity)
  · exact zero_div _

def F := Matrix.toLin' (mat e)
theorem F_det : |LinearMap.det (F e)|=1 := by
  rw [F,LinearMap.det_toLin']
  have h := congrArg Matrix.det (ortho e)
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one,←sq,sq_eq_one_iff] at h
  rcases h with h|h <;> simp [h]

theorem F_sqn (x : Vec m) : sqn (F e x)=sqn x := by
  have he (a : Vec m) : sqn a=a ⬝ᵥ a := by simp [sqn,dotProduct,sq]
  rw [he,he,F,Matrix.toLin'_apply,Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec,ortho,Matrix.one_mulVec]

theorem F_re (x : Vec m) (k : Fin l) :
    F e x (rr e k)=(ev (root m k.val) x).re/√l := by
  simp only [F,Matrix.toLin'_apply,mulVec,dotProduct,mat_re,ev,Complex.re_sum,
    Complex.re_ofReal_mul,sum_div]
  apply sum_congr rfl;intros;ring
theorem F_im (x : Vec m) (k : Fin l) :
    F e x (ii e k)=(ev (root m k.val) x).im/√l := by
  simp only [F,Matrix.toLin'_apply,mulVec,dotProduct,mat_im,ev,Complex.im_sum,
    Complex.im_ofReal_mul,sum_div]
  apply sum_congr rfl;intros;ring

include e in
theorem ev_ext {x y : Vec m} (h : ∀ k : Fin l,ev (root m k.val) x=ev (root m k.val) y) :
    x=y := by
  have hn : LinearMap.det (F e)≠0 := by intro h;have := F_det e;simp [h] at this
  apply ((F e).equivOfDetNeZero hn).injective
  change F e x=F e y
  funext i
  obtain ⟨k,rfl⟩ := (pos e).surjective i
  cases k with
  | inl k => change F e x (rr e k)=_;rw [F_re,h,←F_re];rfl
  | inr k => change F e x (ii e k)=_;rw [F_im,h,←F_im];rfl

theorem F_pair (x : Vec m) (k : Fin l) :
    F e x (rr e k)^2+F e x (ii e k)^2=‖ev (root m k.val) x‖^2/l := by
  rw [F_re,F_im,div_pow,div_pow,Real.sq_sqrt (by positivity),←add_div,
    ←Complex.normSq_eq_norm_sq,Complex.normSq_apply,sq,sq]
include e in
theorem parseval (x : Vec m) : sqn x=∑ k : Fin l, ‖ev (root m k.val) x‖^2/l := by
  rw [←F_sqn e,sqn,←Equiv.sum_comp (pos e),Fintype.sum_sum_type,←sum_add_distrib]
  exact sum_congr rfl fun k _ => F_pair e x k

include e in
theorem T_comm (x y : Vec m) : T x y=T y x := by
  apply ev_ext e
  intro k;rw [ev_mul (root_pow _),ev_mul (root_pow _),mul_comm]
include e in
theorem T_assoc (x y z : Vec m) : T (T x y) z=T x (T y z) := by
  apply ev_ext e
  intro k;simp_rw [ev_mul (root_pow _),mul_assoc]

theorem spec_lower (a x : Vec m) :
    ∑ i : Fin m,(√l*F e a i)^2*(F e x i)^2 ≤ sqn (T a x) := by
  rw [parseval e (T a x),←Equiv.sum_comp (pos e),Fintype.sum_sum_type,←sum_add_distrib]
  apply sum_le_sum
  intro k _
  change (√l*F e a (rr e k))^2*F e x (rr e k)^2+
    (√l*F e a (ii e k))^2*F e x (ii e k)^2 ≤ _
  rw [ev_mul (root_pow _),norm_mul,mul_pow ‖_‖ ‖_‖,mul_div_assoc,←F_pair e x k]
  have hs : (√l*F e a (rr e k))^2+(√l*F e a (ii e k))^2=‖ev (root m k.val) a‖^2 := by
    have hl : (l:ℝ)≠0 := by have := lpos e;positivity
    rw [mul_pow,mul_pow,←mul_add,F_pair,Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hl]
  rw [←hs]
  nlinarith only [mul_nonneg (sq_nonneg (√l*F e a (rr e k))) (sq_nonneg (F e x (ii e k))),
    mul_nonneg (sq_nonneg (√l*F e a (ii e k))) (sq_nonneg (F e x (rr e k)))]

def rad (l : ℕ) (x : ℝ) := √(128⁻¹^2+128^2*(√l*x)^2)
theorem rad_pos (l : ℕ) (x : ℝ) : 0<rad l x := by unfold rad;positivity
def sep (s : Vec m) (x : Vec m) := ∏ i,exp (-(π*(s i)^2)*(x i)^2)
theorem sep_ct (s : Vec m) : Continuous (sep s) := by unfold sep;fun_prop
theorem sep_int (s : Vec m) (hs : ∀ i,0<s i) : Integrable (sep s) volume := by
  rw [volume_pi]
  exact Integrable.fintype_prod (f:=fun i x => exp (-(π*(s i)^2)*x^2))
    (fun i => integrable_exp_neg_mul_sq (by have := hs i;positivity))
theorem sep_eval (s : Vec m) (hs : ∀ i,0<s i) : (∫ x,sep s x)=∏ i,(s i)⁻¹ := by
  rw [volume_pi]
  unfold sep
  rw [integral_fintype_prod_eq_prod (fun i x => exp (-(π*(s i)^2)*x^2))]
  apply prod_congr rfl
  intro i _
  have := hs i
  rw [integral_gaussian,show π/(π*s i^2)=(s i)⁻¹^2 by field_simp,Real.sqrt_sq (by positivity)]

include e in
theorem boundJ (a : Vec m) : J (T a) ≤ ∏ i,(rad l (F e a i))⁻¹ := by
  let s i := rad l (F e a i)
  have hs : ∀ i,0<s i := fun i => rad_pos _ _
  rw [←sep_eval s hs,←Pack.integral_comp (F_det e) (sep_ct _)]
  apply integral_mono (kernel_int _) (((unit_det (F_det e)).integrable_comp
    (sep_ct s).aestronglyMeasurable).mpr (sep_int s hs))
  intro x
  simp only [Function.comp_apply,kernel,sep,gauss,←exp_add,←exp_sum,exp_le_exp]
  have he : ∑ i,-(π*s i ^2)*F e x i ^2=
      -π*128⁻¹^2*sqn x+-π*128^2*∑ i,(√l*F e a i)^2*F e x i ^2 := by
    rw [←F_sqn e x,sqn,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [s,rad]
    rw [Real.sq_sqrt (by positivity)]
    ring
  rw [he]
  exact add_le_add_right (mul_le_mul_of_nonpos_left (spec_lower e a x)
    (by rw [neg_mul];exact neg_nonpos.mpr (by positivity))) _

def tail (l : ℕ) (x : ℝ) := 128^4*(1+(128^2*√l*x)^2)⁻¹
theorem tail_pos (l : ℕ) (x : ℝ) : 0<tail l x := by unfold tail;positivity
theorem tail_ct (l : ℕ) : Continuous (tail l) := by unfold tail;fun_prop (disch:=intros;positivity)
theorem rad_le (l : ℕ) (x : ℝ) : (rad l x)⁻¹^4 ≤ tail l x := by
  rw [inv_pow,show (4:ℕ)=2*2 by decide,pow_mul,rad,Real.sq_sqrt (by positivity),tail]
  have hv := sq_nonneg (√l*x)
  field_simp
  nlinarith only [hv,sq_nonneg ((√l*x)^2)]

include e in
theorem tail_int : Integrable (tail l) volume := by
  have := lpos e
  exact ((integrable_comp_mul_left_iff (fun x : ℝ => (1+x^2)⁻¹)
    (show (128:ℝ)^2*√l≠0 by positivity)).mpr integrable_inv_one_add_sq).const_mul _

include e in
theorem tail_upper : (∫ x, tail l x) ≤ exp 14/√m := by
  have := lpos e
  unfold tail
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun x => (1+x^2)⁻¹),
    integral_univ_inv_one_add_sq,smul_eq_mul,abs_of_pos (by positivity)]
  have hl : √(m:ℝ) ≤ 2*√l := by
    rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt (by positivity),e,Nat.cast_add]
    linarith [Nat.cast_nonneg (α:=ℝ) l]
  have hb : 131072 ≤ exp 14 := by
    rw [show (14:ℝ)=(14:ℕ)*1 by norm_num,exp_nat_mul]
    exact le_trans (by norm_num : (131072:ℝ) ≤ (5/2)^14)
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
  have hm := NeZero.pos m
  apply le_trans _ (div_le_div₀ (by positivity) hb (by positivity) hl)
  field_simp
  linarith [pi_lt_four]

def env (a : Vec m) := ∏ i,tail l (F e a i)
theorem env_ct : Continuous (env e) := by
  have ht := (F e).continuous_of_finiteDimensional
  exact continuous_finsetProd _ fun i _ => (tail_ct _).comp ((continuous_apply i).comp ht)
theorem env_nn (a : Vec m) : 0 ≤ env e a := prod_nonneg fun _ _ => (tail_pos _ _).le
theorem env_J (a : Vec m) : J (T a)^4 ≤ env e a := by
  have hn : 0 ≤ J (T a) := integral_nonneg (kernel_nn _)
  apply (pow_le_pow_left₀ hn (boundJ e a) 4).trans
  rw [←prod_pow]
  exact prod_le_prod (fun _ _ => pow_nonneg (inv_nonneg.mpr (rad_pos _ _).le) _)
    (fun _ _ => rad_le _ _)

theorem env_int : Integrable (env e) volume ∧ (∫ x,env e x) ≤ (exp 14/√m)^m := by
  let g := fun x : Vec m => ∏ i,tail l (x i)
  have hc : Continuous g := continuous_finsetProd _ fun i _ => (tail_ct _).comp (continuous_apply i)
  have hi : Integrable g volume := by
    rw [volume_pi];exact Integrable.fintype_prod (f:=fun _ => tail l) (fun _ => tail_int e)
  refine ⟨((unit_det (F_det e)).integrable_comp hc.aestronglyMeasurable).2 hi,?_⟩
  change (∫ x,g (F e x)) ≤ _
  rw [Pack.integral_comp (F_det e) hc,volume_pi]
  dsimp [g]
  rw [integral_fintype_prod_eq_prod (fun _ => tail l),prod_const,card_univ,Fintype.card_fin]
  exact pow_le_pow_left₀ (integral_nonneg (fun x => (tail_pos _ _).le)) (tail_upper e) _

-- A finite sum over ideals and a bound on residue classes of fractions.
end Negacyclic
end

noncomputable section
namespace CountIdeals
open Pack SmallMass Real Finset Ideal UniqueFactorizationMonoid
open scoped Classical BigOperators
variable {O : Type} [CommRing O] [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O]
def cost (I : Ideal O) : ℝ := (absNorm I:ℝ)⁻¹^3
theorem cost_nn (I : Ideal O) : 0 ≤ cost I := by unfold cost;positivity
theorem norm_pos {I : Ideal O} (h : I≠0) : 0 < absNorm I :=
  Nat.pos_iff_ne_zero.mpr (fun he => h (Ideal.absNorm_eq_zero_iff.mp he))
theorem big {I : Ideal O} (h : Prime I) : 1 < absNorm I := by
  have hn := norm_pos h.ne_zero
  have he : absNorm I≠1 := fun he => h.not_unit (Ideal.isUnit_iff.mpr (Ideal.absNorm_eq_one_iff.mp he))
  omega
theorem cost_small {I : Ideal O} (h : Prime I) : cost I ≤ 1/2 := by
  have hn : (2:ℝ) ≤ absNorm I := by exact_mod_cast big h
  have hp : (0:ℝ) < absNorm I := by linarith
  rw [cost,inv_pow,←one_div]
  exact one_div_le_one_div_of_le (by norm_num) (hn.trans (le_self_pow₀ (by linarith) (by decide)))
theorem cost_mul (I J : Ideal O) : cost (I*J)=cost I*cost J := by
  simp [cost,mul_pow,mul_comm]

theorem prime_card {s : Finset (Ideal O)} (hs : ∀ I ∈ s,Prime I)
    {n : ℕ} (hn : 1 < n) (he : ∀ I ∈ s,absNorm I=n) :
    s.card ≤ Module.finrank ℤ O := by
  have hd := prod_primes_dvd (Ideal.span {(n:O)}) hs (by
    intro I hi
    rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
    exact (he I hi) ▸ Ideal.absNorm_mem I)
  have hm := map_dvd absNorm hd
  rw [map_prod,prod_congr rfl he,prod_const,Ideal.absNorm_span_natCast] at hm
  exact (Nat.pow_le_pow_iff_right hn).mp (Nat.le_of_dvd (by positivity) hm)

theorem prime_cost (s : Finset (Ideal O)) (hs : ∀ I ∈ s,Prime I) :
    ∑ I ∈ s,cost I ≤ (Module.finrank ℤ O:ℝ) := by
  let g (I : Ideal O) := absNorm I - 2
  let b := s.sup g+1
  have hb : ∀ I ∈ s,g I ∈ range b := fun I hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup hi))
  let f (n : ℕ) := -((n:ℝ)+1)⁻¹
  rw [←sum_fiberwise_of_maps_to hb]
  calc
    _ ≤ ∑ i ∈ range b,(Module.finrank ℤ O:ℝ)*(f (i+1)-f i) := by
      apply sum_le_sum
      intro i _
      let t := s.filter (fun I => g I=i)
      have he (I : Ideal O) (hi : I ∈ t) : absNorm I=i+2 := by
        obtain ⟨hi,hg⟩ := mem_filter.mp hi
        have := big (hs I hi)
        unfold g at hg
        omega
      have ht := prime_card (s:=t) (fun I hi => hs I (mem_filter.mp hi).1) (by omega) he
      have hi : ((i:ℝ)+2)⁻¹^3 ≤ f (i+1)-f i := by
        simp only [f,Nat.cast_add,Nat.cast_one,show (i:ℝ)+1+1=i+2 by ring]
        field_simp
        nlinarith [Nat.cast_nonneg (α:=ℝ) i]
      have hk (I) (hI : I ∈ t) : cost I=((i:ℝ)+2)⁻¹^3 := by simp [cost,he I hI]
      rw [sum_congr rfl hk,sum_const,nsmul_eq_mul]
      exact mul_le_mul (by exact_mod_cast ht) hi (by positivity) (by positivity)
    _ ≤ _ := by
      rw [←mul_sum,sum_range_sub]
      apply mul_le_of_le_one_right (by positivity)
      simp [f]
      positivity

theorem factor_bound (s P : Finset (Ideal O))
    (hn : ∀ I ∈ s,I≠0) (hd : ∀ I ∈ s,∀ J, J ∣ I → J ∈ s)
    (hp : ∀ I ∈ P,Prime I)
    (hall : ∀ I ∈ s, ∀ p,Prime p → p ∣ I → p ∈ P) :
    ∑ I ∈ s,cost I ≤ exp (2*∑ p ∈ P,cost p) := by
  induction P using Finset.induction_on generalizing s with
  | empty =>
    have he : s ⊆ {1} := by
      intro I hi
      by_cases h : IsUnit I
      · exact mem_singleton.mpr ((Ideal.isUnit_iff.mp h).trans Ideal.one_eq_top.symm)
      obtain ⟨p,hp,hpi⟩ := WfDvdMonoid.exists_irreducible_factor h (hn I hi)
      exact (notMem_empty p (hall I hi p (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp) hpi)).elim
    apply (sum_le_sum_of_subset_of_nonneg he (fun i _ _ => cost_nn i)).trans
    simp [cost]
  | @insert p P hpo ih =>
    have ph := hp p (mem_insert_self _ _)
    let s' := s.filter (fun I => ¬p ∣ I)
    have hh : ∑ I ∈ s',cost I ≤ exp (2*∑ q ∈ P,cost q) := by
      refine ih s' (fun I hi => hn I (mem_filter.mp hi).1) ?_
        (fun q hq => hp q (mem_insert_of_mem hq)) ?_
      · intro I hi J hj
        obtain ⟨hi,he⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨hd I hi J hj, fun h => he (h.trans hj)⟩
      intro I hi q hq hqi
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      exact (mem_insert.mp (hall I hi q hq hqi)).resolve_left fun h => he (h ▸ hqi)
    have hs : s.filter (fun I => p ∣ I) ⊆ s.image (p*·) := by
      intro I hi
      obtain ⟨hi,J,hj⟩ := mem_filter.mp hi
      exact mem_image.mpr ⟨J,hd _ hi _ (by rw [hj];exact dvd_mul_left _ _),hj.symm⟩
    have h₁ := sum_le_sum_of_subset_of_nonneg (f:=cost) hs (fun i _ _ => cost_nn i)
    rw [sum_image (fun _ _ _ _ h => mul_left_cancel₀ ph.ne_zero h)] at h₁
    simp_rw [cost_mul,←mul_sum] at h₁
    let C := exp (2*∑ q ∈ P,cost q)
    have he : (1-cost p)*(∑ i ∈ s,cost i) ≤ C := by
      have hv := sum_filter_add_sum_filter_not s (fun I => p ∣ I) cost
      change _+∑ i ∈ s',cost i=_ at hv
      unfold C;linarith
    rw [sum_insert hpo,mul_add,exp_add]
    have h₀ := cost_small ph
    apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*cost p)) (exp_pos _).le)
    apply (mul_le_mul_iff_right₀ (by linarith : 0 < 1-cost p)).mp
    apply he.trans
    rw [←mul_assoc]
    exact le_mul_of_one_le_left (exp_pos _).le (by nlinarith [cost_nn p])

theorem bound (t : Finset (Ideal O)) (hn : ∀ I ∈ t,I≠0) :
    ∑ I ∈ t,cost I ≤ exp (2*(Module.finrank ℤ O:ℝ)) := by
  let b := t.sup (fun I => absNorm I)
  let s := (Ideal.finite_setOfPred_absNorm_le (S:=O) b).toFinset.erase 0
  have he (I : Ideal O) : I ∈ s ↔ I≠0 ∧ absNorm I ≤ b := by simp [s]
  have hs : t ⊆ s := fun I hi => (he I).mpr ⟨hn I hi,le_sup (f:=fun I => absNorm I) hi⟩
  have hd (I : Ideal O) (h : I ∈ s) (J) (hj : J ∣ I) : J ∈ s := by
    obtain ⟨hi,hh⟩ := (he I).mp h
    exact (he J).mpr ⟨ne_zero_of_dvd_ne_zero hi hj,(Nat.le_of_dvd (norm_pos hi) (map_dvd absNorm hj)).trans hh⟩
  let P := s.filter Prime
  have hp (p : Ideal O) (h : p ∈ P) := (mem_filter.mp h).2
  apply (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => cost_nn i)).trans
  apply (factor_bound s P (fun i hi => ((he _).mp hi).1) hd hp
    (fun I hi p hh hdv => mem_filter.mpr ⟨hd I hi p hdv,hh⟩)).trans
  exact Real.exp_le_exp.mpr (by linarith [prime_cost P hp])

theorem finite_q {I : Ideal O} (hi : I≠0) : Finite (O ⧸ I) :=
  Nat.finite_of_card_ne_zero (norm_pos hi).ne'

def rep (I : Ideal O) : O ⧸ I → O := Function.surjInv Ideal.Quotient.mk_surjective
@[simp] theorem rep_mk (I : Ideal O) (x : O ⧸ I) : Ideal.Quotient.mk I (rep I x)=x :=
  Function.surjInv_eq _ _
theorem rep_sep {I : Ideal O} {x y : O ⧸ I} (h : rep I x-rep I y ∈ I) : x=y := by
  simpa using Ideal.Quotient.eq.mpr h

theorem denom_count {ι : Type} (s : Finset ι) {I : Ideal O} (hi : I ≠ 0)
    {d : O} (hd : d ∈ I) (hdn : d≠0)
    (f : ι → O) (hm : ∀ i ∈ s,∀ a ∈ I,d ∣ f i*a)
    (hp : ∀ i ∈ s,∀ j ∈ s,d ∣ f i-f j → i=j) : s.card ≤ absNorm I := by
  let D := Ideal.span {d}
  have hn : D≠0 := by simpa [D,Ideal.zero_eq_bot] using hdn
  obtain ⟨J,hj⟩ := Ideal.dvd_iff_le.mpr (show D ≤ I from (Ideal.span_singleton_le_iff_mem I).mpr hd)
  have hjn : J≠0 := fun h => hn (by rw [hj,h,mul_zero])
  have hle : D ≤ J := by rw [hj];exact Ideal.mul_le_right
  have hf (i) (h : i ∈ s) : f i ∈ J := by
    rw [←Ideal.span_singleton_le_iff_mem,←Ideal.dvd_iff_le,←mul_dvd_mul_iff_left hi,←hj,
      Ideal.dvd_iff_le,mul_comm,Ideal.span_singleton_mul_le_iff]
    exact fun a ha => Ideal.mem_span_singleton.mpr (hm i h a ha)
  let g (z : s × (O ⧸ J)) := Ideal.Quotient.mk D (f z.1.val+rep J z.2)
  have hg : Function.Injective g := by
    rintro ⟨⟨i,hi⟩,x⟩ ⟨⟨j,hj⟩,y⟩ h
    have hh : f i+rep J x-(f j+rep J y) ∈ D := Ideal.Quotient.eq.mp h
    rw [add_sub_add_comm] at hh
    have he : x=y := rep_sep ((J.add_mem_iff_right (J.sub_mem (hf i hi) (hf j hj))).mp (hle hh))
    subst y
    rw [sub_self,add_zero] at hh
    have he := hp i hi j hj (Ideal.mem_span_singleton.mp hh)
    subst j;rfl
  letI := finite_q hn
  letI := finite_q hjn
  have h := Nat.card_le_card_of_injective _ hg
  rw [Nat.card_prod,Nat.card_eq_fintype_card,Fintype.card_coe] at h
  change s.card*absNorm J ≤ absNorm D at h
  rw [hj,map_mul] at h
  exact Nat.le_of_mul_le_mul_right h (norm_pos hjn)

-- Arithmetic of the power basis, invariant subspaces, and the exceptional set.
end CountIdeals
end

noncomputable section
namespace Negacyclic
open Pack SmallMass Real Finset MeasureTheory CountIdeals
open scoped Classical BigOperators
variable {m l : ℕ} [NeZero m]
variable {O : Type} [CommRing O] [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O]

structure Frame (O : Type) (m : ℕ) [CommRing O] where
  z : O
  b : Module.Basis (Fin m) ℤ O
  hz : z^m= -1
  hb : ∀ i : Fin m,b i=z^i.val

open NumberField
abbrev CF (m : ℕ) := CyclotomicField (2*m) ℚ
def cyclo (k : ℕ) (h : m=2^k) : Frame (𝓞 (CF m)) m := by
  letI : IsCyclotomicExtension {2*m} ℚ (CF m) := CyclotomicField.isCyclotomicExtension _ _
  have hr := IsCyclotomicExtension.zeta_spec (2*m) ℚ (CF m)
  let p := hr.integralPowerBasis
  have hd : p.dim=m := by
    rw [show p.dim=(2*m).totient from hr.integralPowerBasis_dim,h,mul_comm,←pow_succ,
      Nat.totient_prime_pow_succ Nat.prime_two]
    simp
  refine ⟨hr.toInteger,p.basis.reindex (finCongr hd),half_neg hr.toInteger_isPrimitiveRoot,?_⟩
  intro i
  rw [Module.Basis.reindex_apply,p.basis_eq_pow,show p.gen=hr.toInteger from hr.integralPowerBasis_gen]
  rfl

namespace Frame
variable (A : Frame O m)
abbrev enc := A.b.equivFun
def vec : O →+ Vec m := coord.comp A.enc.toLinearMap.toAddMonoidHom
theorem vec_val (a : O) : A.vec a=coord (A.enc a) := rfl
theorem vec_inj : Function.Injective A.vec := coord_inj.comp A.enc.injective
include A in
theorem finrank : Module.finrank ℤ O=m :=
  (Module.finrank_eq_card_basis A.b).trans (Fintype.card_fin _)
theorem vec_pow (i : Fin m) (j : Fin m) :
    A.vec (A.z^i.val) j=if i=j then 1 else 0 := by
  rw [←A.hb,vec_val,coord_val,enc,Module.Basis.equivFun_self]
  simp
theorem ev_pow (w : ℂ) (i : Fin m) : ev w (A.vec (A.z^i.val))=w^i.val := by
  simp [ev,A.vec_pow,apply_ite,ite_mul]
theorem ev_unit (w : ℂ) : ev w (A.vec 1)=1 := by
  simpa using A.ev_pow w 0

theorem ev_power {w : ℂ} (hw : w^m= -1) (n : ℕ) : ev w (A.vec (A.z^n))=w^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hk : n < m
    · exact A.ev_pow w ⟨n,hk⟩
    have hm := NeZero.pos m
    have h' := ih (n-m) (by omega)
    rw [←Nat.sub_add_cancel (by omega : m ≤ n),pow_add,A.hz,mul_neg_one,pow_add,hw,mul_neg_one]
    rw [map_neg,←h']
    simp [ev]

variable (e : m=l+l)
include e in
theorem vec_one (x : Vec m) : T (A.vec 1) x=x := by
  apply ev_ext e
  intro k;rw [ev_mul (root_pow _),A.ev_unit,one_mul]

include e in
theorem vec_prod_pow (i j : Fin m) :
    T (A.vec (A.b i)) (A.vec (A.b j))=A.vec (A.b i*A.b j) := by
  apply ev_ext e
  intro k
  rw [ev_mul (root_pow _),A.hb,A.hb,A.ev_pow,A.ev_pow,←pow_add,←pow_add,A.ev_power (root_pow _)]

theorem extend (L : Lin (Fin m)) (a : O)
    (h : ∀ i,L (A.vec (A.b i))=A.vec (a*A.b i)) (x : O) :
    L (A.vec x)=A.vec (a*x) := by
  have he : L (A.vec (∑ i,A.enc x i • A.b i))=A.vec (a*(∑ i,A.enc x i • A.b i)) := by
    simp_rw [mul_sum,mul_smul_comm,map_sum,map_zsmul,h]
  rw [enc,A.b.sum_equivFun] at he
  exact he

include e in
theorem vec_prod (a b : O) : T (A.vec a) (A.vec b)=A.vec (a*b) := by
  refine A.extend _ _ (fun i => ?_) b
  rw [T_comm e,mul_comm]
  exact A.extend _ _ (A.vec_prod_pow e i) a

include e in
theorem vec_nat (n : ℕ) (x : Vec m) : T (A.vec (n:O)) x=(n:ℝ) • x := by
  rw [T_comm e,←nsmul_one,map_nsmul,map_nsmul,T_comm e,A.vec_one e,Nat.cast_smul_eq_nsmul]

include e in
theorem regular {a : O} (ha : a≠0) : Function.Injective (T (A.vec a)) := by
  let I := Ideal.span {a}
  have hn : I≠0 := by simpa [I,Ideal.zero_eq_bot] using ha
  have hd : (Ideal.absNorm I:ℝ)≠0 := by exact_mod_cast (CountIdeals.norm_pos hn).ne'
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem I)
  have he (x : Vec m) : T (A.vec b) (T (A.vec a) x)=(Ideal.absNorm I:ℝ) • x := by
    rw [←T_assoc e,A.vec_prod e,mul_comm,←hb,A.vec_nat e]
  intro x y h
  have hw := congrArg (T (A.vec b)) h
  rw [he,he] at hw
  exact smul_right_injective _ hd hw

def den (e : m=l+l) (x : Vec m) : Ideal O where
  carrier := {a | ∃ b : O,T (A.vec a) x=A.vec b}
  zero_mem' := ⟨0,by rw [T_comm e,map_zero,map_zero]⟩
  add_mem' := by
    rintro a b ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨c+d,by rw [T_comm e,map_add,map_add,T_comm e x,T_comm e x,hc,hd,map_add]⟩
  smul_mem' := by
    rintro a b ⟨c,hc⟩
    exact ⟨a*c,by rw [smul_eq_mul,←A.vec_prod e, T_assoc e,hc,A.vec_prod e]⟩

theorem den_iff (x : Vec m) (a : O) : a ∈ A.den e x ↔ ∃ b : O,T (A.vec a) x=A.vec b := Iff.rfl

include e in
theorem class_bound (s : Finset (Vec m)) {I : Ideal O} (hi : I≠0)
    (hs : ∀ x ∈ s,A.den e x=I)
    (hp : ∀ x ∈ s,∀ y ∈ s,∀ a : O,x-y=A.vec a → x=y) : s.card ≤ Ideal.absNorm I := by
  let d : O := ↑(Ideal.absNorm I)
  have hdn : d≠0 := by unfold d;exact_mod_cast (CountIdeals.norm_pos hi).ne'
  let f (x : Vec m) := Function.invFun A.vec (T (A.vec d) x)
  have he (x : Vec m) (hx : x ∈ s) : T (A.vec d) x=A.vec (f x) := by
    obtain ⟨b,hb⟩ := (A.den_iff e x d).mp (by rw [hs x hx];exact I.absNorm_mem)
    unfold f
    rw [hb,Function.leftInverse_invFun A.vec_inj b]
  refine denom_count s hi I.absNorm_mem hdn f ?_ ?_
  · intro x hx a ha
    obtain ⟨b,hb⟩ := (A.den_iff e x a).mp (by rw [hs x hx];exact ha)
    refine ⟨b,A.vec_inj ?_⟩
    rw [mul_comm,←A.vec_prod e,←he x hx,←T_assoc e,A.vec_prod e,mul_comm,
      ←A.vec_prod e d a,T_assoc e,hb,A.vec_prod e]
  rintro x hx y hy ⟨a,ha⟩
  apply hp x hx y hy a
  apply A.regular e hdn
  rw [map_sub,he x hx,he y hy,←map_sub,ha,A.vec_prod e]

theorem den_sub_vec (x : Vec m) (a : O) : A.den e (x-A.vec a)=A.den e x := by
  ext z
  rw [den_iff,den_iff,map_sub,A.vec_prod e]
  constructor
  · rintro ⟨b,h⟩;exact ⟨b+z*a,by rw [map_add,←h,sub_add_cancel]⟩
  · rintro ⟨b,h⟩;exact ⟨b-z*a,by rw [map_sub,h]⟩

def weight (I : Ideal O) : ℝ := (Ideal.absNorm I:ℝ)⁻¹^4
theorem weight_nn (I : Ideal O) : 0 ≤ weight I := by unfold weight;positivity
theorem small_sum (s : Finset (Vec m)) (hs : ∀ x ∈ s,x ∈ cube (Fin m)) :
    ∑ x ∈ s,weight (A.den e x) ≤ exp (2*(m:ℝ)) := by
  let t := s.image (A.den e)
  rw [←sum_fiberwise_of_maps_to (g:=A.den e) (t:=t) (fun i hi => mem_image_of_mem _ hi)]
  have hc : ∑ I ∈ t,cost I ≤ exp (2*(m:ℝ)) := by
    have hh := CountIdeals.bound (t.erase 0) (fun _ hi => (mem_erase.mp hi).1)
    rw [A.finrank] at hh
    by_cases hi : 0 ∈ t
    · rw [←sum_erase_add t cost hi,show cost (0:Ideal O)=0 by simp [cost],add_zero]
      exact hh
    rw [erase_eq_of_notMem hi] at hh;exact hh
  apply le_trans _ hc
  apply sum_le_sum
  intro I _
  let u := s.filter (fun x => A.den e x=I)
  have he (x : Vec m) (hx : x ∈ u) := (mem_filter.mp hx).2
  rw [sum_congr rfl (show ∀ x ∈ u, weight (A.den e x)=weight I from
    fun x hx => congrArg weight (he x hx)),sum_const,nsmul_eq_mul]
  by_cases h : I=0
  · simp [h,cost,weight]
  have hp : u.card ≤ Ideal.absNorm I := by
    apply A.class_bound e u h he
    intro x hx y hy a ha
    rw [vec_val] at ha
    have hb := separate (x:=x) (a:=0) (b:=A.enc a)
      (by rw [map_zero,sub_zero];exact hs x (mem_filter.mp hx).1)
      (by rw [←ha,sub_sub_cancel];exact hs y (mem_filter.mp hy).1)
    rw [←hb,map_zero] at ha
    exact sub_eq_zero.mp ha
  have hn : (Ideal.absNorm I:ℝ)≠0 := by exact_mod_cast (CountIdeals.norm_pos h).ne'
  apply le_trans (mul_le_mul_of_nonneg_right (show (u.card:ℝ) ≤ Ideal.absNorm I by exact_mod_cast hp)
    (weight_nn I))
  unfold weight cost;field_simp;exact le_rfl

def fl (x : Vec m) : ZV m := fun i => ⌊x i⌋
def rem (x : Vec m) := x-coord (fl x)
theorem rem_mem (x : Vec m) : rem x ∈ cube (Fin m) := by
  apply Set.mem_univ_pi.mpr
  intro i
  change x i-↑⌊x i⌋ ∈ Set.Ico (0:ℝ) 1
  exact ⟨sub_nonneg.mpr (Int.floor_le _),by linarith [Int.lt_floor_add_one (x i)]⟩
theorem den_rem (x : Vec m) : A.den e (rem x)=A.den e x := by
  simpa only [vec_val,rem,LinearEquiv.apply_symm_apply] using A.den_sub_vec e x (A.enc.symm (fl x))

def major (x y : Vec m) := weight (A.den e x)*env e (y-x)
theorem major_ct (x : Vec m) : Continuous (A.major e x) :=
  continuous_const.mul ((env_ct e).comp (continuous_id.sub continuous_const))
theorem major_nn (x y : Vec m) : 0 ≤ A.major e x y :=
  mul_nonneg (weight_nn _) (env_nn _ _)

theorem local_sum (t : Finset (Vec m)) (z : Vec m) (ht : ∀ x ∈ t,rem x=z) :
    (∑ x ∈ t,∫ y in cube (Fin m),A.major e x y) ≤ weight (A.den e z)*(exp 14/√m)^m := by
  let f y := env e (y-z)
  let g (x : Vec m) := -fl x
  have hi : Integrable f volume := by
    simp only [f,sub_eq_add_neg]; exact (env_int e).1.comp_add_right _
  have hj : Set.InjOn g ↑t := by
    intro x hx y hy h
    have he := (ht x hx).trans (ht y hy).symm
    unfold rem at he
    rw [neg_injective (show -fl x= -fl y from h)] at he
    exact sub_left_inj.mp he
  have he (x) (hx : x ∈ t) : (∫ y in cube (Fin m),A.major e x y)=
      weight (A.den e z)*∫ y in cube (Fin m),f (y+coord (g x)) := by
    rw [←ht x hx,den_rem,←integral_const_mul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    dsimp [major,f,g]
    rw [map_neg,←ht x hx,rem,←sub_eq_add_neg,sub_sub_sub_cancel_right]
  rw [sum_congr rfl he,←mul_sum,←sum_image hj (f:=fun a => ∫ y in cube (Fin m),f (y+coord a))]
  apply mul_le_mul_of_nonneg_left _ (weight_nn _)
  apply (integral_pieces hi (fun y => env_nn _ _) _).trans
  simp only [f,sub_eq_add_neg,integral_add_right_eq_self]
  exact (env_int e).2

theorem all_sum (s : Finset (Vec m)) :
    (∑ x ∈ s,∫ y in cube (Fin m),A.major e x y) ≤ (exp 18/√m)^m := by
  let t := s.image rem
  have ht : ∀ x ∈ t,x ∈ cube (Fin m) := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact rem_mem _
  rw [←sum_fiberwise_of_maps_to (g:=rem) (t:=t) (fun i hi => mem_image_of_mem _ hi)]
  apply (sum_le_sum (s:=t) (fun z _ =>
    A.local_sum e (s.filter (fun x => rem x=z)) z (fun x hx => (mem_filter.mp hx).2))).trans
  rw [←sum_mul]
  apply (mul_le_mul_of_nonneg_right (A.small_sum e t ht) (by positivity :
    (0:ℝ) ≤ (exp 14/√m)^m)).trans
  rw [mul_comm 2,exp_nat_mul,←mul_pow,←mul_div_assoc,←exp_add]
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (by norm_num)) (by positivity)) _

theorem dominates {x y : Vec m} (hi : A.den e x≠0)
    (h : (Ideal.absNorm (A.den e x):ℝ)<J (T y-T x)) : 1 < A.major e x y := by
  have hp : (0:ℝ)<Ideal.absNorm (A.den e x) := by exact_mod_cast CountIdeals.norm_pos hi
  rw [←T_sub] at h
  rw [major,weight,inv_pow,inv_mul_eq_div,one_lt_div (by positivity)]
  exact (pow_lt_pow_left₀ h hp.le (by decide : 4≠0)).trans_le (env_J e _)

include e in
theorem z_isometry (x : Vec m) : sqn (T (A.vec A.z) x)=sqn x := by
  rw [parseval e,parseval e x]
  apply sum_congr rfl
  intro k _
  have hv : ev (root m k.val) (A.vec A.z)=root m k.val := by
    simpa using A.ev_power (root_pow (m:=m) k.val) 1
  rw [ev_mul (root_pow _),hv,norm_mul,root_norm,one_mul]

abbrev Space (m : ℕ) := H (D (Fin m))
def both (U : Lin (Fin m)) : Lin (D (Fin m)) where
  toFun x := pair (U (fst x)) (U (snd x))
  map_add' x y := by
    rw [show fst (x+y)=fst x+fst y from rfl,show snd (x+y)=snd x+snd y from rfl,map_add,map_add]
    ext i;cases i <;> rfl
  map_smul' a x := by
    rw [show fst (a • x)=a • fst x from rfl,show snd (a • x)=a • snd x from rfl,map_smul,map_smul]
    ext i;cases i <;> rfl

variable (y : Vec m)
def rot0 := (embed (T y)).toLinearMap.comp
  ((both (T (A.vec A.z))).comp (embed (T y)).symm.toLinearMap)
theorem rot0_pair (a b : Vec m) :
    A.rot0 y (embed (T y) (pair a b))=embed (T y) (pair (T (A.vec A.z) a) (T (A.vec A.z) b)) := by
  simp only [rot0,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rfl

include e in
theorem rot0_norm (v : Space m) : ‖A.rot0 y v‖=‖v‖ := by
  obtain ⟨w,rfl⟩ := (embed (T y)).surjective v
  rw [←pair_eta w]
  have he (a b : Vec m) : bump (A.rot0 y (embed (T y) (pair a b)))=bump (embed (T y) (pair a b)) := by
    rw [rot0_pair,embed_pair,embed_pair,←T_assoc e y, T_comm e y (A.vec A.z),T_assoc e,
      ←map_sub]
    simp only [gauss,A.z_isometry e]
  have hh := he (fst w) (snd w)
  rw [bump,bump,Real.exp_injective.eq_iff] at hh
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (mul_left_cancel₀ (neg_ne_zero.mpr pi_pos.ne') hh)

def rot (e : m=l+l) (y : Vec m) : Rigid (Space m) :=
  LinearIsometry.toLinearIsometryEquiv
    (⟨A.rot0 y,A.rot0_norm e y⟩ : Space m →ₗᵢ[ℝ] Space m) rfl

theorem rot_power (a b : Vec m) (n : ℕ) :
    (A.rot e y^n) (embed (T y) (pair a b))=
    embed (T y) (pair (T (A.vec (A.z^n)) a) (T (A.vec (A.z^n)) b)) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,A.vec_one e,A.vec_one e];rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    change A.rot0 y ((A.rot e y^n) _) = _
    rw [ih,rot0_pair,←A.vec_prod e,T_assoc e,T_assoc e]

theorem rot_period : A.rot e y^(2*m)=1 := by
  have hh : A.z^(2*m)=1 := by rw [mul_comm,pow_mul,A.hz,neg_one_sq]
  apply LinearIsometryEquiv.ext
  intro x
  obtain ⟨w,rfl⟩ := (embed (T y)).surjective x
  rw [←pair_eta w,rot_power,hh,A.vec_one e,A.vec_one e];rfl

def decode (x : ZV m) := A.enc.symm x
theorem vec_decode (x : ZV m) : A.vec (A.decode x)=coord x := by
  rw [decode,vec_val,LinearEquiv.apply_symm_apply]
theorem lat_pair (i : Point (D (Fin m))) :
    lat (embed (T y)) i=embed (T y) (pair (A.vec (A.decode (fst i))) (A.vec (A.decode (snd i)))) := by
  rw [A.vec_decode,A.vec_decode,lat_val,split_coord]

theorem rot_preserves : preserves (lat (embed (T y))) (A.rot e y) := by
  let f := lat (embed (T y))
  have he (i) (n : ℕ) : ∃ j,f j=(A.rot e y^n) (f i) := by
    refine ⟨pair (A.enc (A.z^n*A.decode (fst i))) (A.enc (A.z^n*A.decode (snd i))),?_⟩
    unfold f
    rw [A.lat_pair y i,rot_power,A.vec_prod e,A.vec_prod e,lat_val,coord_pair]
    rfl
  choose t ht using fun i => he i 1
  simp only [pow_one] at ht
  have hj : Function.Bijective t := by
    constructor
    · intro i j h
      exact lat_inj _ ((A.rot e y).injective (by rw [←ht,←ht,h]))
    intro i
    obtain ⟨j,hj⟩ := he i (2*m-1)
    refine ⟨j,lat_inj (embed (T y)) ?_⟩
    change f (t j)=f i
    rw [ht,hj]
    change (A.rot e y*A.rot e y^(2*m-1)) (f i)=_
    rw [←pow_succ',Nat.sub_add_cancel (by have := NeZero.pos m;omega),A.rot_period]
    rfl
  exact ⟨Equiv.ofBijective t hj,ht⟩

theorem vec_sum (x : Vec m) : ∑ i : Fin m,x i • A.vec (A.z^i.val)=x := by
  funext j
  simp [Finset.sum_apply,A.vec_pow]

variable {y : Vec m} {W : Submodule ℝ (Space m)} {c : ℝ}
def inside (y : Vec m) (W : Submodule ℝ (Space m)) (a b : Vec m) :=
  embed (T y) (pair a b) ∈ W

theorem inside_sub {a b f g : Vec m} (h : inside y W a b) (k : inside y W f g) :
    inside y W (a-f) (b-g) := by
  have he : pair (a-f) (b-g)=pair a b-pair f g := by ext i;cases i <;> rfl
  unfold inside;rw [he,map_sub];exact W.sub_mem h k
theorem inside_sum {a b f g : Vec m} (h : inside y W a b) (k : inside y W f g) :
    inside y W (a+f) (b+g) := by
  have he : pair (a+f) (b+g)=pair a b+pair f g := by ext i;cases i <;> rfl
  unfold inside;rw [he,map_add];exact W.add_mem h k

theorem line_span (hr : ∀ v ∈ W, A.rot e y v ∈ W)
    {a b : Vec m} (h : inside y W a b) (x : Vec m) :
    inside y W (T a x) (T b x) := by
  have he n : (A.rot e y^n) (embed (T y) (pair a b)) ∈ W := by
    induction n with
    | zero => rw [pow_zero];exact h
    | succ n ih => rw [pow_succ'];exact hr _ ih
  let L := (embed (T y)).toLinearMap.comp (line (T a) (T b))
  change L x ∈ W
  rw [←A.vec_sum x,map_sum]
  apply W.sum_mem
  intro i _
  rw [map_smul]
  apply W.smul_mem
  have hh := he i.val
  rw [rot_power,T_comm e _ a,T_comm e _ b] at hh
  exact hh

theorem vert (hr : ∀ v ∈ W,A.rot e y v ∈ W)
    {a : O} (ha : a≠0) (h : inside y W 0 (A.vec a)) (x : Vec m) :
    inside y W 0 x := by
  obtain ⟨t,rfl⟩ := LinearMap.surjective_of_injective (A.regular e ha) x
  have hh := A.line_span e hr h t
  rw [T_comm e 0,map_zero] at hh
  exact hh

theorem no_vertical (hr : ∀ v ∈ W,A.rot e y v ∈ W)
    (h : thick (lat (embed (T y))) W c) (hc : 1<c)
    {a : O} (ha : inside y W 0 (A.vec a)) : a=0 := by
  by_contra hn
  have hv := A.vert e hr hn ha
  obtain ⟨i,hi,hf⟩ := Pack.not_vertical h hc hv
  have hz : A.decode (fst i)≠0 := by
    intro he
    apply hf
    exact coord_inj (by rw [←A.vec_decode,he,map_zero,map_zero])
  rw [A.lat_pair] at hi
  apply Pack.not_full h hc
  intro v
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective (A.regular e hz) (fst v)
  have hh := A.line_span e hr (a:=A.vec (A.decode (fst i))) (b:=A.vec (A.decode (snd i))) hi x
  have hs := inside_sum hh (hv (snd v - T (A.vec (A.decode (snd i))) x))
  rw [hx,add_zero,add_sub_cancel,inside,pair_eta] at hs
  exact hs

theorem graph (hr : ∀ v ∈ W,A.rot e y v ∈ W)
    (h : thick (lat (embed (T y))) W c) (hc : 1<c) :
    ∃ x : Vec m, A.den e x≠0 ∧ (∀ v,inside y W v (T x v)) ∧
      ∀ i,lat (embed (T y)) i ∈ W → coord (snd i)=T x (coord (fst i)) := by
  obtain ⟨i,hi,hn⟩ := nonzero_vec h hc
  rw [A.lat_pair] at hi
  let a := A.decode (fst i)
  let b := A.decode (snd i)
  change inside y W (A.vec a) (A.vec b) at hi
  have ha : a≠0 := by
    intro h0
    rw [h0,map_zero] at hi
    have hb := A.no_vertical e hr h hc hi
    apply hn
    apply coord_inj
    rw [split_coord,←A.vec_decode,←A.vec_decode]
    change pair (A.vec a) (A.vec b)=_
    rw [h0,hb,map_zero,map_zero]
    ext j;cases j <;> rfl
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective (A.regular e ha) (A.vec b)
  refine ⟨x,?_,?_,?_⟩
  · have hh : a ∈ A.den e x := ⟨b,hx⟩
    intro he;rw [he] at hh;exact ha hh
  · intro v
    obtain ⟨r,rfl⟩ := LinearMap.surjective_of_injective (A.regular e ha) v
    rw [←T_assoc e,T_comm e x,hx]
    exact A.line_span e hr hi r
  intro j hj
  rw [A.lat_pair] at hj
  let u := A.decode (fst j)
  let v := A.decode (snd j)
  change inside y W (A.vec u) (A.vec v) at hj
  have hh := inside_sub (A.line_span e hr hj (A.vec a)) (A.line_span e hr hi (A.vec u))
  simp only [A.vec_prod e] at hh
  rw [mul_comm u a,sub_self,←map_sub] at hh
  have he := sub_eq_zero.mp (A.no_vertical e hr h hc hh)
  apply A.regular e ha
  rw [←A.vec_decode,←A.vec_decode,←T_assoc e,hx,A.vec_prod e,A.vec_prod e,mul_comm a,he]

theorem large (hm : exp (m:ℝ) < mass (lat (embed (T y)))) :
    ∃ x : Vec m,1 < A.major e x y := by
  have hdim : (Module.finrank ℝ (Space m):ℝ)/2=m := by
    simp [Space,Pack.H,Pack.D]
  have hn := NeZero.pos m
  obtain ⟨W,c,hc,hr,h⟩ := SmallMass.reverse (lat_decay _) (A.rot_preserves e y)
    (A.rot_period e y) (by omega) (hdim.symm ▸ hm)
  obtain ⟨x,hx,he,hp⟩ := A.graph e hr h hc
  refine ⟨x,A.dominates e hx ?_⟩
  let I := A.den e x
  letI := finite_q hx
  letI := Fintype.ofFinite (O ⧸ I)
  let f : O ⧸ I → ZV m := fun u => A.enc (rep I u)
  let q : ZV m →+ (O ⧸ I) := (Ideal.Quotient.mk I).toAddMonoidHom.comp A.enc.symm.toAddMonoidHom
  have hq u : q (f u)=u := by
    change Ideal.Quotient.mk I (A.enc.symm (A.enc _))=_
    rw [LinearEquiv.symm_apply_apply,rep_mk]
  have hq' i (hi : lat (embed (T y)) i ∈ W) : q (fst i)=0 := by
    change Ideal.Quotient.mk I (A.decode (fst i))=0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨A.decode (snd i),by rw [A.vec_decode,A.vec_decode,T_comm e,hp i hi]⟩
  let t := univ.image f
  have ht : t.card=Ideal.absNorm I := by
    rw [show t=univ.image f from rfl,card_image_of_injective _
      (Function.LeftInverse.injective (show Function.LeftInverse q f from hq)),card_univ,
      ←Nat.card_eq_fintype_card]
    rfl
  rw [←show t.card=Ideal.absNorm (A.den e x) from ht]
  apply graph_bound h hc (T x) he hp t (Finset.univ_nonempty.image f)
  intro a ha b hb i hi j hj hab
  obtain ⟨u,_,rfl⟩ := mem_image.mp ha
  obtain ⟨v,_,rfl⟩ := mem_image.mp hb
  have hh := congrArg q hab
  rw [map_add,map_add,hq,hq,hq' i hi,hq' j hj,add_zero,add_zero] at hh
  rw [hh]

include A e in
theorem exceptional {f : Vec m → ℝ} (hf : Continuous f) (hf₁ : ∀ x,f x ≤ 1)
    {b : ℝ} (hb : 0 ≤ b)
    (hg : ∀ y,mass (lat (embed (T y))) ≤ exp (m:ℝ) → f y ≤ b) :
    (∫ y in cube (Fin m),f y) ≤ b+(exp 18/√m)^m := by
  by_contra! hn
  obtain ⟨d,hd,hd'⟩ := exists_between (show b < (∫ y in cube (Fin m),f y) - (exp 18/√m)^m by linarith)
  obtain ⟨s,hs⟩ := compact_sums (isCompact_Icc (a:=(0:Vec m)) (b:=1))
    (A.major_ct e) (A.major_nn e) (hf.sub (continuous_const (y:=d))) (by
      intro y _
      by_cases hh : mass (lat (embed (T y))) ≤ exp (m:ℝ)
      · exact ⟨∅,by simp;linarith [hg y hh]⟩
      obtain ⟨x,hx⟩ := A.large e (not_le.mp hh)
      exact ⟨{x},by rw [sum_singleton,Pi.sub_apply];linarith [hf₁ y]⟩)
  have hu := A.all_sum e s
  rw [←integral_finsetSum s (f:=A.major e) (fun i _ => cube_int (A.major_ct e i))] at hu
  have hl := setIntegral_mono_on (cube_int (hf.sub (continuous_const (y:=d))))
    (cube_int (continuous_finsetSum _ (fun i _ => A.major_ct e i))) cube_meas
    (fun y hy => (hs y (cube_sub hy)).le)
  simp only [Pi.sub_apply] at hl
  rw [integral_sub (cube_int hf) (cube_int continuous_const),cube_const] at hl
  linarith

end Frame
end Negacyclic
end

-- Gaussian summation and a norm estimate for a block of six binary digits.
noncomputable section
namespace Osc
open Pack SmallMass Negacyclic Real Finset MeasureTheory
open scoped Classical BigOperators ComplexConjugate
variable {ι : Type} [Fintype ι]
def chi (x : ℝ) := Complex.exp ((2*π*x:ℝ)*Complex.I)
theorem chi_cont : Continuous chi := by unfold chi;fun_prop
@[simp] theorem chi_zero : chi 0=1 := by simp [chi]
@[simp] theorem chi_norm (x : ℝ) : ‖chi x‖=1 := Complex.norm_exp_ofReal_mul_I _
theorem chi_add (x y : ℝ) : chi (x+y)=chi x*chi y := by
  rw [chi,chi,chi,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
theorem chi_neg (x : ℝ) : chi (-x)=conj (chi x) := by
  rw [chi,chi,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,mul_neg,
    Complex.ofReal_neg,neg_mul]
theorem chi_sub (x y : ℝ) : chi (x-y)=chi x*conj (chi y) := by rw [sub_eq_add_neg,chi_add,chi_neg]
def g (s x : ℝ) := exp (-(π*s^2)*x^2)
theorem g_pos (s x : ℝ) : 0<g s x := exp_pos _
theorem g_sum {s : ℝ} (hs : 0<s) (t : ℝ) : Summable (fun n : ℤ => g s (n-t)) := by
  have hp : 0 < π*s^2 := by positivity
  have he := (geom_sum hp).mul_left (exp (π*s^2*(t^2+1)))
  apply Summable.of_nonneg_of_le (fun n => (g_pos _ _).le) _ he
  intro n
  rw [g,←exp_add,exp_le_exp]
  have hh : |(n:ℝ)| ≤ ((n:ℝ)-t)^2+(t^2+1) := by
    have hx := sq_nonneg (|(n:ℝ)|-1)
    nlinarith [sq_abs (n:ℝ),sq_nonneg ((n:ℝ)-2*t)]
  linarith [mul_le_mul_of_nonneg_left hh hp.le]

def win (s u : ℝ) := ∑' n : ℤ,g s (n-u)
theorem win_nn (s u : ℝ) : 0 ≤ win s u := tsum_nonneg fun _ => (g_pos _ _).le
theorem phase_sum (u : ℝ) : Summable (fun n : ℤ => (g 128⁻¹ n:ℂ)*chi (n*u)) := by
  apply Summable.of_norm
  simp only [norm_mul,chi_norm,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (g_pos _ _).le]
  simpa using g_sum (by norm_num : (0:ℝ)<128⁻¹) 0

theorem one_dim (u : ℝ) :
    HasSum (fun n : ℤ => (g 128⁻¹ n:ℂ)*chi (n*u)) (128*(win 128 u:ℂ)) := by
  let a := (128:ℝ)⁻¹^2
  have hh : (a:ℂ)^((1:ℂ)/2)=128⁻¹ := by
    rw [show (1:ℂ)/2=↑((1:ℝ)/2) by norm_num,←Complex.ofReal_cpow (by unfold a;positivity),
      ←Real.sqrt_eq_rpow,Real.sqrt_sq (by norm_num : (0:ℝ)≤128⁻¹)]
    norm_num
  have h := Complex.tsum_exp_neg_quadratic (a:=(a:ℂ)) (by rw [Complex.ofReal_re];unfold a;positivity)
    (Complex.I*u)
  rw [hh,one_div,inv_inv] at h
  rw [(phase_sum u).hasSum_iff]
  rw [win,Complex.ofReal_tsum]
  refine Eq.trans ?_ (h.trans ?_)
  · apply tsum_congr
    intro n
    rw [g,Complex.ofReal_exp,chi,←Complex.exp_add]
    congr 1
    unfold a;push_cast;ring
  congr 1
  apply tsum_congr
  intro n
  rw [g,Complex.ofReal_exp,←mul_assoc Complex.I Complex.I,Complex.I_mul_I]
  congr 1
  unfold a;push_cast;ring

theorem chi_sum {κ : Type} (s : Finset κ) (f : κ → ℝ) :
    chi (∑ i ∈ s,f i)=∏ i ∈ s,chi (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,chi_add,ih]

def lump (x : V ι) := ∏ i,win 128 (x i)
theorem lump_nn (x : V ι) : 0 ≤ lump x := prod_nonneg fun _ _ => win_nn _ _
theorem lump_sum (x : V ι) :
    HasSum (fun a : Point ι => gauss 128 (coord a-x)) (lump x) := by
  apply (sum_pi (fun i => (g_sum (by norm_num : (0:ℝ)<128) (x i)).hasSum)).congr_fun
  intro a
  rw [gauss_prod];rfl

def dot (a : Point ι) (u : V ι) := ∑ i,coord a i*u i
theorem dot_sub (a : Point ι) (u v : V ι) : dot a (u-v)=dot a u-dot a v := by
  simp [dot,mul_sub,sum_sub_distrib]
theorem dot_add (a b : Point ι) (u : V ι) : dot (a+b) u=dot a u+dot b u := by
  simp [dot,add_mul,sum_add_distrib]
def rho (a : Point ι) := gauss 128⁻¹ (coord a)
theorem rho_pos (a : Point ι) : 0<rho a := exp_pos _

theorem poisson (u : V ι) :
    HasSum (fun a : Point ι => (rho a:ℂ)*chi (dot a u)) ((128:ℂ)^Fintype.card ι*lump u) := by
  have h := sum_pi (fun i => one_dim (u i))
  rw [prod_mul_distrib,prod_const,card_univ,←Complex.ofReal_prod] at h
  refine h.congr_fun fun a => ?_
  rw [rho,gauss_prod,dot,chi_sum,Complex.ofReal_prod,prod_mul_distrib]
  rfl

def pp : Point ι × Point ι ≃ Point (D ι) where
  toFun p := pair p.1 p.2
  invFun a := (fst a,snd a)
  left_inv _ := rfl
  right_inv a := pair_eta a
theorem mass_sum (U : Lin ι) : HasSum (fun a : Point ι => rho a*lump (U (coord a)))
    (mass (lat (embed U))) := by
  have h := (Equiv.hasSum_iff pp).2 (lat_decay (embed U)).mass.hasSum
  refine h.prod_fiberwise ?_
  intro a
  refine ((lump_sum (U (coord a))).mul_left (rho a)).congr_fun ?_
  intro b
  change bump (lat (embed U) (pair a b))=_
  rw [lat_val,coord_pair,embed_pair]
  rfl

def amp (U : Lin ι) (f : Point ι → ℂ) (s : Finset (Point ι)) (a : Point ι) :=
  ∑ b ∈ s,f b*chi (dot a (U (coord b)))
theorem amp_sq (U : Lin ι) (f : Point ι → ℂ) (s : Finset (Point ι)) (a : Point ι) :
    (↑(‖amp U f s a‖^2):ℂ) =
      ∑ b ∈ s,∑ c ∈ s,f b*conj (f c)*chi (dot a (U (coord (b-c)))) := by
  rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj,amp,map_sum,sum_mul]
  apply sum_congr rfl
  intro b _
  rw [mul_sum]
  apply sum_congr rfl
  intro c _
  rw [map_mul,map_sub,map_sub,dot_sub,chi_sub]
  ring

theorem osc_sum (U : Lin ι) (f : Point ι → ℂ) (s : Finset (Point ι)) :
    HasSum (fun a => (↑(rho a*‖amp U f s a‖^2):ℂ))
      (∑ b ∈ s,∑ c ∈ s,f b*conj (f c)*(128^Fintype.card ι*lump (U (coord (b-c))))) := by
  have h := hasSum_sum (s:=s) fun b _ => hasSum_sum (s:=s) fun c _ =>
    (poisson (U (coord (b-c)))).mul_left (f b*conj (f c))
  refine h.congr_fun ?_
  intro a
  rw [Complex.ofReal_mul,amp_sq,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  apply sum_congr rfl;intros;ring

theorem osc_upper (U : Lin ι) (f : Point ι → ℂ) (s t : Finset (Point ι))
    (hf : ∀ b ∈ s,‖f b‖=1) :
    ∑ a ∈ t,rho a*‖amp U f s a‖^2 ≤
      128^Fintype.card ι*∑ b ∈ s,∑ c ∈ s,lump (U (coord (b-c))) := by
  have h := Complex.reCLM.hasSum (osc_sum U f s)
  simp only [Complex.reCLM_apply,Complex.ofReal_re] at h
  apply le_trans ((h.summable.sum_le_tsum t (fun i _ => mul_nonneg (rho_pos _).le (sq_nonneg _))).trans_eq
    h.tsum_eq)
  rw [Complex.re_sum,mul_sum]
  refine sum_le_sum fun b hb => ?_
  rw [Complex.re_sum,mul_sum]
  refine sum_le_sum fun c hc => (Complex.re_le_norm _).trans ?_
  simp [norm_mul,hf b hb,hf c hc,norm_pow,Real.norm_of_nonneg (lump_nn _)]

def box (ι : Type) [Fintype ι] : Finset (Point ι) :=
  Fintype.piFinset (fun _ => Ico (0:ℤ) 64)
theorem mem_box (x : Point ι) : x ∈ box ι ↔ ∀ i,0 ≤ x i ∧ x i < 64 := by
  simp [box,Fintype.mem_piFinset]
theorem box_card : (box ι).card=64^Fintype.card ι := by
  simp [box,Fintype.card_piFinset,Int.card_Ico]

theorem diff_card (d : Point ι) :
    ((box ι).filter (fun x => x-d ∈ box ι)).card =
      ∏ i,(64-|d i|).toNat := by
  let h i := Ico (max 0 (d i)) (min 64 (64+d i))
  have he : (box ι).filter (fun x => x-d ∈ box ι)=Fintype.piFinset h := by
    ext x
    simp only [mem_filter,mem_box,Fintype.mem_piFinset,h,mem_Ico,Pi.sub_apply]
    constructor
    · rintro ⟨h,g⟩ i;have := h i;have := g i;omega
    intro h;constructor <;> intro i <;> have := h i <;> omega
  rw [he,Fintype.card_piFinset]
  apply prod_congr rfl
  intro i _
  rw [show h i=Ico _ _ from rfl,Int.card_Ico]
  rcases le_total 0 (d i) with h|h
  · rw [abs_of_nonneg h];omega
  rw [abs_of_nonpos h];omega

theorem one_card (d : ℤ) : ((64-|d|).toNat:ℝ) ≤ 64*g 128⁻¹ d := by
  by_cases h : 64 ≤ |d|
  · rw [Int.toNat_of_nonpos (by omega : 64-|d| ≤ 0),Nat.cast_zero]
    exact mul_nonneg (by norm_num) (g_pos _ _).le
  have hu : |(d:ℝ)| ≤ 64 := by exact_mod_cast (not_le.mp h).le
  rw [←Int.cast_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ 64-|d|),Int.cast_sub,Int.cast_abs]
  norm_num only [Int.cast_ofNat]
  unfold g
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by norm_num))
  have he : (d:ℝ)^2 ≤ 64*|(d:ℝ)| := by
    rw [←sq_abs,sq];exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_right pi_lt_four.le (sq_nonneg (d:ℝ)),he]

theorem diff_upper (d : Point ι) :
    (((box ι).filter (fun x => x-d ∈ box ι)).card:ℝ) ≤ 64^Fintype.card ι*rho d := by
  rw [diff_card,Nat.cast_prod,rho,gauss_prod,←card_univ,←prod_const,←prod_mul_distrib]
  exact prod_le_prod (fun i _ => by positivity) fun i _ => one_card _

theorem pair_expansion (s : Finset (Point ι)) (f : Point ι → ℝ) :
    (∑ b ∈ s,∑ c ∈ s,f (b-c))=
    ∑ d ∈ (s ×ˢ s).image (fun p => p.1-p.2),((s.filter (fun x => x-d ∈ s)).card:ℝ)*f d := by
  rw [←sum_product' s s (fun b c => f (b-c))]
  let g (p : Point ι × Point ι) := p.1-p.2
  rw [←sum_fiberwise_of_maps_to' (g:=g) (t:=(s ×ˢ s).image g)
    (fun i hi => mem_image_of_mem _ hi) f]
  apply sum_congr rfl
  intro d _
  rw [sum_const,nsmul_eq_mul]
  congr 2
  apply card_bij' (fun p _ => p.1) (fun b _ => (b,b-d))
  · rintro ⟨b,c⟩ h
    simp [g] at h
    simp [h.1.1,←h.2,h.1.2]
  · intro b hb;simp [g,(mem_filter.mp hb).1,(mem_filter.mp hb).2]
  · rintro ⟨b,c⟩ h
    simp [g] at h
    simp [←h.2]
  · intros;rfl

theorem collision (U : Lin ι) :
    (∑ b ∈ box ι,∑ c ∈ box ι,lump (U (coord (b-c)))) ≤
      64^Fintype.card ι*mass (lat (embed U)) := by
  let s := box ι
  let t := (s ×ˢ s).image (fun p => p.1-p.2)
  rw [pair_expansion s (fun d => lump (U (coord d)))]
  have h := mass_sum U
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((h.summable.sum_le_tsum t (fun i _ => mul_nonneg (rho_pos _).le (lump_nn _))).trans_eq
      h.tsum_eq) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro d _
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (diff_upper d) (lump_nn _)

def centre (ι : Type) : Point ι := fun _ => 32
theorem centre_rho {x : Point ι} (h : x ∈ box ι) :
    1 ≤ (exp (1/4))^Fintype.card ι*rho (x-centre ι) := by
  rw [rho,gauss_prod,←card_univ,←prod_const,←prod_mul_distrib]
  apply one_le_prod
  intro i _
  obtain ⟨hi,hj⟩ := (mem_box x).mp h i
  have hs : (coord (x-centre ι) i)^2 ≤ 1024 := by
    have hu : (x i:ℝ) ≤ 64 := by exact_mod_cast hj.le
    have hl : 0 ≤ (x i:ℝ) := by exact_mod_cast hi
    simp only [coord_val,Pi.sub_apply,centre,Int.cast_sub,Int.cast_ofNat]
    nlinarith
  rw [←exp_add,Real.one_le_exp_iff]
  nlinarith only [mul_le_mul_of_nonneg_right pi_lt_four.le (sq_nonneg (coord (x-centre ι) i)),hs]

theorem base_bound (U : Lin ι) (f : Point ι → ℂ) (hf : ∀ b ∈ box ι,‖f b‖=1) :
    (∑ a ∈ box ι,‖amp U f (box ι) a‖^2) ≤
      exp (1/4)^Fintype.card ι*(128^Fintype.card ι*(64^Fintype.card ι*mass (lat (embed U)))) := by
  let s := box ι
  let c := centre ι
  let w b := f b*chi (dot c (U (coord b)))
  have hw b (hb : b ∈ s) : ‖w b‖=1 := by rw [show w b=_ from rfl,norm_mul,hf b hb,chi_norm,one_mul]
  have he a : amp U w s (a-c)=amp U f s a := by
    conv => rhs;arg 4;rw [←sub_add_cancel a c]
    apply sum_congr rfl
    intro b _
    rw [dot_add,chi_add]
    dsimp [w];ring
  let t := s.image (·-c)
  apply le_trans _ (mul_le_mul_of_nonneg_left ((osc_upper U w s t hw).trans
    (mul_le_mul_of_nonneg_left (collision U) (by positivity))) (by positivity))
  rw [show t=s.image (·-c) from rfl,sum_image (fun _ _ _ _ h => sub_left_inj.mp h),mul_sum]
  apply sum_le_sum
  intro a ha
  rw [he,←mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) (centre_rho ha)

theorem num_bound : exp (1/4)*128*64*exp 1 ≤ exp (-2)*64^3 := by
  have hh : exp (13/4) ≤ 32 := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by norm_num) (by norm_num)
    rw [←exp_nat_mul,show (4:ℕ)*(13/4:ℝ)=(13:ℕ)*(1:ℝ) by norm_num,exp_nat_mul]
    exact le_trans (pow_le_pow_left₀ (exp_pos _).le
      (show exp 1 ≤ 11/4 by linarith [exp_one_lt_d9]) _) (by norm_num)
  rw [exp_neg]
  field_simp
  rw [show exp (13/4)=exp (1/4)*exp 1*exp 2 by rw [←exp_add,←exp_add];congr 1;ring] at hh
  linarith only [hh]

theorem group_bound (U : Lin ι) (hm : mass (lat (embed U)) ≤ exp (Fintype.card ι:ℝ))
    (f : Point ι → ℂ) (hf : ∀ b ∈ box ι,‖f b‖=1) :
    (∑ a ∈ box ι,‖amp U f (box ι) a‖^2) ≤
      exp (-2)^Fintype.card ι*(64^Fintype.card ι)^3 := by
  apply (base_bound U f hf).trans
  rw [←mul_assoc,←mul_assoc,←mul_pow,←mul_pow]
  apply (mul_le_mul_of_nonneg_left hm (by positivity :
    (0:ℝ) ≤ (exp (1/4)*128*64)^Fintype.card ι)).trans
  rw [show (Fintype.card ι:ℝ)=(Fintype.card ι:ℝ)*1 by ring,exp_nat_mul,←mul_pow,
    ←pow_mul,mul_comm (Fintype.card ι),pow_mul,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) num_bound _

-- Fourier orthogonality gives an upper bound for the collision probability.
theorem one_orth (d : ℤ) : (∫ x in Set.Ico (0:ℝ) 1,chi (d*x))=if d=0 then 1 else 0 := by
  split_ifs with h
  · simp [h,setIntegral_const,Measure.real,Real.volume_Ico]
  let c : ℂ := d*(2*π*Complex.I)
  have hc : c≠0 := by
    unfold c;exact mul_ne_zero (by exact_mod_cast h)
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_pos.ne')) Complex.I_ne_zero)
  have he (x : ℝ) : chi (d*x)=Complex.exp (c*x) := by
    unfold chi c;congr 1;push_cast;ring
  simp_rw [he]
  rw [integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one,
    integral_exp_mul_complex hc]
  simp [c,Complex.exp_int_mul_two_pi_mul_I]

theorem orth (a : Point ι) :
    (∫ u in cube ι,chi (dot a u))=if a=0 then 1 else 0 := by
  simp_rw [dot,chi_sum,coord_val]
  rw [cube,volume_pi,Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun i x => chi ((a i:ℝ)*x))]
  simp_rw [one_orth]
  split_ifs with h
  · simp [h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem dot_diff (a b : Point ι) (u : V ι) : dot (a-b) u=dot a u-dot b u := by
  simp [dot,sub_mul,sum_sub_distrib]
theorem chi_integrable (a : Point ι) :
    IntegrableOn (fun u => chi (dot a u)) (cube ι) volume :=
  cube_int (chi_cont.comp (show Continuous (dot a) by unfold dot;fun_prop))
theorem orth_re (a b : Point ι) :
    (∫ u in cube ι,(chi (dot (a-b) u)).re)=if a=b then 1 else 0 := by
  have he := integral_re (chi_integrable (a-b))
  simp only [orth,sub_eq_zero] at he
  split_ifs at he ⊢ <;> simpa using he

variable {Ω : Type} [Fintype Ω]
theorem full_energy (z : Ω → Point ι) (u : V ι) :
    ‖∑ w,chi (dot (z w) u)‖^2=∑ x,∑ y,(chi (dot (z x-z y) u)).re := by
  have h := Complex.mul_conj (∑ w,chi (dot (z w) u))
  rw [Complex.normSq_eq_norm_sq,map_sum,sum_mul] at h
  rw [←Complex.ofReal_re (‖_‖^2),←h,Complex.re_sum]
  apply sum_congr rfl;intro x _
  rw [mul_sum,Complex.re_sum]
  simp_rw [dot_diff,chi_sub]

open OMA.S_mo_176987
theorem project {Y : Type} [DecidableEq Y] (f : Ω → Y) (z : Ω → Point ι)
    (hz : ∀ x y,f x=f y → z x=z y) :
    (∑ w,(fibre f (f w):ℝ)) ≤ ∫ u in cube ι, ‖∑ w,chi (dot (z w) u)‖^2 := by
  let g x y u := (chi (dot (z x-z y) u)).re
  have hi x y : IntegrableOn (g x y) (cube ι) volume := (chi_integrable _).re
  simp_rw [full_energy]
  rw [integral_finsetSum _ (f:=fun x u => ∑ y,g x y u)
    (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  apply sum_le_sum
  intro x _
  rw [integral_finsetSum _ (f:=g x) (fun y _ => hi x y)]
  simp only [g,orth_re,fibre,card_filter,Nat.cast_sum]
  apply sum_le_sum
  intro y _
  split_ifs with h h' <;> first | norm_num | positivity
  exact (h' (hz x y h.symm)).elim

def piece (t : ℝ) := (‖1+chi t‖/2)^2
theorem piece_ct : Continuous piece := ((continuous_const.add chi_cont).norm.div_const _).pow _
theorem piece_nn (t : ℝ) : 0 ≤ piece t := sq_nonneg _
theorem piece_le (t : ℝ) : piece t ≤ 1 := by
  apply pow_le_one₀ (by positivity)
  apply (div_le_one (by norm_num : (0:ℝ)<2)).mpr
  exact (norm_add_le _ _).trans (by simp;norm_num)

abbrev bn (b : Bool) : ℝ := (bit b:ℝ)
variable [DecidableEq ι]
theorem factor (t : ι → ℝ) :
    ‖∑ a : ι → Bool,chi (∑ i,bn (a i)*t i)‖^2=
      (2^Fintype.card ι:ℝ)^2 * ∏ i,piece (t i) := by
  simp_rw [chi_sum]
  rw [←Fintype.prod_sum (κ:=fun _ : ι => Bool) (fun i b => chi (bn b*t i)),norm_prod]
  simp only [Fintype.sum_bool,bn,bit,if_true,Bool.false_eq_true,if_false,
    Int.cast_one,Int.cast_zero,one_mul,zero_mul,chi_zero]
  simp only [piece,prod_pow,prod_div_distrib,prod_const,card_univ,add_comm (1:ℂ)]
  field_simp

def code {k : ℕ} (a : Fin k → Bool) : ℤ := ∑ i,2^i.val*bit (a i)
theorem code_eq {k : ℕ} (a : Fin (k+1) → Bool) :
    code a=bit (a 0)+2*code (fun i : Fin k => a i.succ) := by
  unfold code
  rw [Fin.sum_univ_succ]
  simp [pow_succ',mul_sum,mul_assoc]
theorem code_range {k : ℕ} (a : Fin k → Bool) : 0 ≤ code a ∧ code a < 2^k := by
  induction k with
  | zero => simp [code]
  | succ k ih =>
    rw [code_eq,pow_succ]
    have := ih (fun i => a i.succ)
    unfold bit at *
    split <;> omega
theorem code_inj {k : ℕ} : Function.Injective (code (k:=k)) := by
  induction k with
  | zero => intro x y _;funext i;exact Fin.elim0 i
  | succ k ih =>
    intro x y h
    rw [code_eq,code_eq] at h
    have e : x 0=y 0 := by
      unfold bit at h
      split_ifs at h <;> first | omega | simp_all
    rw [e] at h
    have he : (fun i : Fin k => x i.succ)=(fun i => y i.succ) := ih (by omega)
    funext i
    cases i using Fin.cases with
    | zero => exact e
    | succ i => exact congrFun he i

abbrev Ix (ι : Type) := ι × Fin 6
abbrev Wd (ι : Type) := Ix ι → Bool
def encode (a : Wd ι) (j : ι) := code (fun i => a (j,i))
theorem encode_val (a : Wd ι) (j : ι) :
    coord (encode a) j=∑ i : Fin 6,(2:ℝ)^i.val*bn (a (j,i)) := by
  simp [encode,code,coord_val,bn]
theorem encode_inj : Function.Injective (encode (ι:=ι)) := by
  intro x y h
  funext ⟨j,i⟩
  exact congrFun (code_inj (show code (fun u => x (j,u))=code (fun u => y (j,u)) from congrFun h j)) i
theorem wd_card : Fintype.card (Wd ι)=64^Fintype.card ι := by
  simp [Wd,Ix,Fintype.card_fun,mul_comm (Fintype.card ι),pow_mul]
theorem cover : univ.image encode=box ι := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact (mem_box _).mpr fun i => code_range (fun j => a (i,j))
  rw [card_image_of_injective _ encode_inj,card_univ,wd_card,box_card]

theorem block_bound (U : Lin ι) (hm : mass (lat (embed U)) ≤ exp (Fintype.card ι:ℝ))
    (t : Wd ι → Ix ι → ℝ) (q : Wd ι → ℝ)
    (ht : ∀ a b : Wd ι, (∑ i,bn (a i)*t b i)=q a+dot (encode b) (U (coord (encode a)))) :
    (∑ b : Wd ι,∏ i,piece (t b i)) ≤ exp (-2)^Fintype.card ι*Fintype.card (Wd ι) := by
  let f : Point ι → ℂ := fun a => chi (q (Function.invFun encode a))
  have hf : ∀ b ∈ box ι,‖f b‖=1 := fun _ _ => chi_norm _
  have he (b : Wd ι) : amp U f (box ι) (encode b)=∑ a : Wd ι,chi (∑ i,bn (a i)*t b i) := by
    rw [amp,←cover,sum_image encode_inj.injOn]
    apply sum_congr rfl
    intro a _
    rw [ht,chi_add]
    dsimp [f]
    rw [Function.leftInverse_invFun encode_inj a]
  have hh := group_bound U hm f hf
  conv_lhs at hh => rw [←cover,sum_image encode_inj.injOn]
  simp_rw [cover,he,factor,←mul_sum] at hh
  rw [wd_card,Nat.cast_pow,Nat.cast_ofNat]
  have hN : (2:ℝ)^Fintype.card (Ix ι)=64^Fintype.card ι := by
    simpa only [Wd,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n:ℝ)) (wd_card (ι:=ι))
  rw [hN] at hh
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < ((64:ℝ)^Fintype.card ι)^2)).mp
  exact hh.trans_eq (by ring)

variable {κ : Type} [Fintype κ] [DecidableEq κ]
def patch (p : ι → κ) (v : κ → Bool) (a : ι → Bool) (k : κ) :=
  if h : ∃ i,p i=k then a h.choose else v k
theorem patch_hit {p : ι → κ} (hp : Function.Injective p) (v : κ → Bool) (a : ι → Bool) (i : ι) :
    patch p v a (p i)=a i := by
  have h : ∃ j,p j=p i := ⟨i,rfl⟩
  rw [patch,dif_pos h,hp h.choose_spec]

theorem patch_sum {p : ι → κ} (hp : Function.Injective p) (f : (κ → Bool) → ℝ) :
    (∑ v,∑ a,f (patch p v a))=Fintype.card (ι → Bool)*∑ v,f v := by
  let g (x : (κ → Bool) × (ι → Bool)) := (patch p x.1 x.2,x.1 ∘ p)
  have he : Function.Involutive g := by
    rintro ⟨v,a⟩
    apply Prod.ext
    · change patch p (patch p v a) (v ∘ p)=v
      ext k;unfold patch
      split_ifs with h
      · simp [h.choose_spec]
      rfl
    · funext i;exact patch_hit hp v a i
  have hh := Equiv.sum_comp (Equiv.ofBijective g he.bijective) (fun z => f z.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hh
  simpa only [Equiv.ofBijective_apply,g,sum_const,card_univ,nsmul_eq_mul,←mul_sum] using hh

def lin (w : κ → ℝ) (v : κ → Bool) := ∑ k,w k*bn (v k)
theorem patch_diff {p : ι → κ} (hp : Function.Injective p)
    (w : κ → ℝ) (v : κ → Bool) (a : ι → Bool) :
    lin w (patch p v a)-lin w v=∑ i,w (p i)*(bn (a i)-bn (v (p i))) := by
  rw [lin,lin,←sum_sub_distrib]
  rw [←sum_subset (subset_univ (univ.image p)) (by
    intro k _ hk
    have hn : ¬∃ i,p i=k := by simpa using hk
    rw [patch,dif_neg hn,sub_self]),sum_image hp.injOn]
  simp_rw [patch_hit hp,mul_sub]

theorem patch_lin {p : ι → κ} (hp : Function.Injective p)
    (w : κ → ℝ) (v : κ → Bool) (a : ι → Bool) :
    lin w (patch p v a)=lin w (patch p v (fun _ => false))+∑ i,w (p i)*bn (a i) := by
  have h := patch_diff hp w v a
  have hh := patch_diff hp w v (fun _ => false)
  simp only [mul_sub,sum_sub_distrib,bn,bit,Bool.false_eq_true,if_false,Int.cast_zero,mul_zero,sum_const_zero] at *
  linarith

variable {r : ℕ}
theorem contract (p : Fin r → ι → κ) (hp : ∀ i,Function.Injective (p i))
    (P : Fin r → (κ → Bool) → ℝ) (hn : ∀ i v,0 ≤ P i v)
    {b : ℝ} (hb : 0 ≤ b)
    (ha : ∀ i v,(∑ a,P i (patch (p i) v a)) ≤ b*Fintype.card (ι → Bool))
    (he : ∀ i j,i < j → ∀ v a,P j (patch (p i) v a)=P j v)
    (s : Finset (Fin r)) :
    (∑ v,∏ i ∈ s,P i v) ≤ b^s.card*Fintype.card (κ → Bool) := by
  induction s using Finset.strongInductionOn
  case _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h]
    let i := s.min' h
    have hi := s.min'_mem h
    have ht := ih (s.erase i) (erase_ssubset hi)
    rw [←card_erase_add_one hi,pow_succ',mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left ht hb)
    have hq : (0:ℝ) < Fintype.card (ι → Bool) := by positivity
    apply (mul_le_mul_iff_right₀ hq).mp
    rw [←patch_sum (hp i) (fun v => ∏ k ∈ s,P k v),mul_sum,mul_sum]
    apply sum_le_sum
    intro v _
    let q := ∏ j ∈ s.erase i,P j v
    have hu (a) : (∏ k ∈ s,P k (patch (p i) v a))=P i (patch (p i) v a)*q := by
      rw [←mul_prod_erase _ _ hi]
      congr 1
      apply prod_congr rfl
      intro j hj
      obtain ⟨hji,hj⟩ := mem_erase.mp hj
      exact he _ _ (lt_of_le_of_ne (s.min'_le _ hj) (Ne.symm hji)) _ _
    simp_rw [hu,←sum_mul]
    exact (mul_le_mul_of_nonneg_right (ha i v)
      (show 0 ≤ q from prod_nonneg fun j _ => hn j v)).trans_eq (by unfold q;ring)

variable {m : ℕ} [NeZero m]
abbrev Digit (m : ℕ) := Ix (Fin m)
def cross (y : Vec m) (a b : Digit m) : ℝ :=
  (if a.1≤b.1 then y (b.1-a.1) else -y (b.1-a.1))*2^a.2.val*2^b.2.val

theorem cross_eq (y : Vec m) (a b : Wd (Fin m)) :
    (∑ i,bn (a i)*∑ j,cross y i j*bn (b j))=dot (encode b) (T y (coord (encode a))) := by
  simp_rw [mul_sum]
  rw [sum_comm,Fintype.sum_prod_type,dot]
  apply sum_congr rfl
  intro k _
  rw [encode_val,sum_mul]
  apply sum_congr rfl
  intro l _
  rw [T_val,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [encode_val,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  dsimp [cross]
  ring

theorem once (y : Vec m) (hm : mass (lat (embed (T y))) ≤ exp (m:ℝ))
    (w : Digit m → κ → ℝ) {p : Digit m → κ} (hp : Function.Injective p)
    (hw : ∀ i j,w i (p j)=cross y i j) (v : κ → Bool) :
    (∑ b,∏ i,piece (lin (w i) (patch p v b))) ≤ exp (-2)^m*Fintype.card (Wd (Fin m)) := by
  let q (a : Wd (Fin m)) := ∑ i : Digit m,bn (a i)*lin (w i) (patch p v (fun _ => false))
  have hm' : mass (lat (embed (T y))) ≤ exp (Fintype.card (Fin m):ℝ) := by simpa using hm
  have he (a b : Wd (Fin m)) : (∑ i,bn (a i)*lin (w i) (patch p v b))=
      q a+dot (encode b) (T y (coord (encode a))) := by
    simp_rw [patch_lin hp _ v b,hw,mul_add,sum_add_distrib,cross_eq]
    rfl
  simpa only [Fintype.card_fin] using block_bound (T y) hm'
    (fun b i => lin (w i) (patch p v b)) q he

def contraction (w : κ → κ → ℝ) :=
  (∑ v : κ → Bool,∏ j,piece (lin (w j) v))/(Fintype.card (κ → Bool):ℝ)
theorem contraction_le (w : κ → κ → ℝ) : contraction w ≤ 1 := by
  apply (div_le_one (by positivity : (0:ℝ) < Fintype.card (κ → Bool))).mpr
  have h (v : κ → Bool) : (∏ j,piece (lin (w j) v)) ≤ 1 :=
    prod_le_one (fun _ _ => piece_nn _) (fun _ _ => piece_le _)
  simpa using sum_le_sum (s:=univ) (fun v _ => h v)

theorem many (y : Vec m) (hm : mass (lat (embed (T y))) ≤ exp (m:ℝ))
    (w : κ → κ → ℝ) (X V : Fin r → Digit m → κ)
    (hx : Function.Injective (fun z : Fin r × Digit m => X z.1 z.2))
    (hv : ∀ i,Function.Injective (V i))
    (hw : ∀ g i j,w (X g i) (V g j)=cross y i j)
    (hz : ∀ g h,g < h → ∀ i j,w (X h i) (V g j)=0) :
    contraction w ≤ (exp (-2)^m)^r := by
  let P (g : Fin r) (v : κ → Bool) := ∏ i,piece (lin (w (X g i)) v)
  have hn g v : 0 ≤ P g v := prod_nonneg fun _ _ => piece_nn _
  have he (g h : Fin r) (gh : g < h) (v : κ → Bool) (a : Wd (Fin m)) :
      P h (patch (V g) v a)=P h v := by
    apply prod_congr rfl
    intro i _
    have hh := patch_diff (hv g) (w (X h i)) v a
    simp only [hz g h gh,zero_mul,sum_const_zero,sub_eq_zero] at hh
    rw [hh]
  have hu := contract V hv P hn (by positivity : 0 ≤ exp (-2)^m)
    (fun i v => once y hm (fun j => w (X i j)) (hv i) (hw i) v) he univ
  rw [card_univ,Fintype.card_fin] at hu
  apply (div_le_iff₀ (by positivity : (0:ℝ)<Fintype.card (κ → Bool))).mpr
  apply le_trans _ hu
  apply sum_le_sum
  intro v _
  have hh := prod_le_prod_of_subset_of_le_one (f:=fun j => piece (lin (w j) v))
    (subset_univ (univ.image (fun z : Fin r × Digit m => X z.1 z.2)))
    (fun _ _ => piece_nn _) (fun _ _ _ => piece_le _)
  rw [prod_image hx.injOn,Fintype.prod_prod_type] at hh
  exact hh

-- Select disjoint blocks with a triangular pattern of dependence.
abbrev Tag := Fin 11 × Bool
abbrev Slot (m : ℕ) := Fin m × Tag
def idx (p : Slot m) := 2*m*p.2.1.val+(if p.2.2 then m else 0)+p.1.val
def coeff (u : Tag) : ℤ := if u.2 then 2^u.1.val else -(2^u.1.val)
theorem idx_window (p : Slot m) :
    2*m*p.2.1.val ≤ idx p ∧ idx p < 2*m*(p.2.1.val+1) := by
  rw [idx,mul_add,mul_one]
  split <;> omega
theorem idx_lt (p : Slot m) : idx p < 22*m := by
  apply (idx_window p).2.trans_le
  rw [show 22*m=2*m*11 by ring]
  exact Nat.mul_le_mul_left _ p.2.1.isLt
theorem window_eq {a b c k : ℕ}
    (ha : k*a ≤ c ∧ c < k*(a+1)) (hb : k*b ≤ c ∧ c < k*(b+1)) : a=b := by
  rcases lt_trichotomy a b with h|h|h
  · exact (not_lt_of_ge ((Nat.mul_le_mul_left k h).trans hb.1) ha.2).elim
  · exact h
  exact (not_lt_of_ge ((Nat.mul_le_mul_left k h).trans ha.1) hb.2).elim
theorem idx_inj : Function.Injective (idx (m:=m)) := by
  rintro ⟨i,d,f⟩ ⟨j,g,h⟩ he
  have hd : d=g := Fin.ext (window_eq (idx_window (i,d,f))
    (show 2*m*g.val ≤ idx (i,d,f) ∧ idx (i,d,f) < 2*m*(g.val+1) by rw [he];exact idx_window (j,g,h)))
  subst g
  cases f <;> cases h <;> simp [idx] at he ⊢ <;> omega

variable {n : ℕ}
theorem shift_eq (hn : 0 < n) {d : ℕ} (hd : d < n) (j k : Fin n) :
    shiftIdx n hn d k=j ↔ k.val=j.val+d ∨ k.val+n=j.val+d := by
  rw [Fin.ext_iff,shiftIdx,Fin.val_mk,Nat.mod_eq_of_lt hd]
  by_cases h : d ≤ k.val
  · rw [show k.val+n-d=k.val-d+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

def origin (m : ℕ) (g : Fin r) := 24*m*g.val
theorem orig_lt (h : 24*m*r ≤ n) (g : Fin r) : origin m g+24*m ≤ n := by
  have hh := Nat.mul_le_mul_left (24*m) g.isLt
  rw [Nat.mul_succ] at hh
  exact hh.trans h

def xo (i : Digit m) := 2*m*(5-i.2.val)+i.1.val
def vo (i : Digit m) := 2*m*(5+i.2.val)+m+i.1.val
theorem xo_lt (i : Digit m) : xo i < 11*m := by
  have h := Nat.mul_le_mul_left (2*m) (show 5-i.2.val ≤ 5 by omega)
  unfold xo;omega
theorem vo_lt (i : Digit m) : 11*m ≤ vo i ∧ vo i < 22*m := by
  have h := Nat.mul_le_mul_left (2*m) (show 5+i.2.val ≤ 10 by omega)
  have h' := Nat.mul_le_mul_left (2*m) (show 5 ≤ 5+i.2.val by omega)
  unfold vo;omega

theorem xo_inj : Function.Injective (xo (m:=m)) := by
  have he (i : Digit m) : 2*m*(5-i.2.val) ≤ xo (m:=m) i ∧ xo i < 2*m*((5-i.2.val)+1) := by
    rw [xo,mul_add,mul_one];omega
  rintro ⟨j,i⟩ ⟨k,l⟩ h
  have hh := he (j,i);rw [h] at hh
  have := window_eq hh (he (k,l))
  simp [xo] at h
  simp at this ⊢
  have hil : i=l := by omega
  subst l;omega

theorem vo_inj : Function.Injective (vo (m:=m)) := by
  have he (i : Digit m) : 2*m*(5+i.2.val) ≤ vo i ∧ vo i < 2*m*((5+i.2.val)+1) := by
    rw [show 2*m*(5+i.2.val+1)=2*m*(5+i.2.val)+2*m by ring,vo];omega
  rintro ⟨j,i⟩ ⟨k,l⟩ h
  have hh := he (j,i);rw [h] at hh
  have := window_eq hh (he (k,l))
  simp [vo] at h
  simp at this ⊢
  have hil : i=l := Fin.ext this
  subst l;omega

section
variable (fit : 24*m*r ≤ n)
def X (fit : 24*m*r ≤ n) (g : Fin r) (i : Digit m) : Fin n :=
  ⟨origin m g+xo i,by have := orig_lt fit g;have := xo_lt i;omega⟩
def Vp (fit : 24*m*r ≤ n) (g : Fin r) (i : Digit m) : Fin n :=
  ⟨origin m g+vo i,by have := orig_lt fit g;have := vo_lt i;omega⟩

theorem X_inj : Function.Injective (fun z : Fin r × Digit m => X fit z.1 z.2) := by
  have he (g : Fin r) (i : Digit m) : 24*m*g.val ≤ (X fit g i).val ∧ (X fit g i).val < 24*m*(g.val+1) := by
    rw [Nat.mul_succ];simp only [X,origin];have := xo_lt i;omega
  rintro ⟨g,i⟩ ⟨h,j⟩ hh
  change X fit g i=X fit h j at hh
  have hv := he g i;rw [hh] at hv
  have hgh : g=h := Fin.ext (window_eq hv (he h j))
  subst h
  have hij := xo_inj (Nat.add_left_cancel (congrArg Fin.val hh))
  rw [hij]
theorem Vp_inj (g : Fin r) : Function.Injective (Vp fit g) := by
  intro i j h
  exact vo_inj (Nat.add_left_cancel (congrArg Fin.val h))
end

def slot (i j : Digit m) : Slot m :=
  (j.1-i.1,⟨i.2.val+j.2.val,by omega⟩,decide (i.1≤j.1))

theorem offset (i j : Digit m) : vo j=xo i+idx (slot i j) := by
  have hh : 2*m*(5+j.2.val)=2*m*(5-i.2.val)+2*m*(i.2.val+j.2.val) := by
    rw [←mul_add];congr 1;omega
  rw [vo,xo,idx,hh]
  simp only [slot,Fin.val_sub,decide_eq_true_eq,Fin.le_def]
  split
  · rw [show m-i.1.val+j.1.val=j.1.val-i.1.val+m by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

def w (hn : 0 < n) (y : Vec m) (j k : Fin n) :=
  ∑ a : Slot m,if shiftIdx n hn (idx a) k=j then (coeff a.2:ℝ)*y a.1 else 0

theorem w_ct (hn : 0 < n) (j k : Fin n) : Continuous (fun y : Vec m => w hn y j k) := by
  unfold w
  apply continuous_finsetSum
  intro a _
  by_cases h : shiftIdx n hn (idx a) k=j <;> simp [h] <;> fun_prop

variable (fit : 24*m*r ≤ n)
theorem w_same (hn : 0 < n) (y : Vec m) (g : Fin r) (i j : Digit m) :
    w hn y (X fit g i) (Vp fit g j)=cross y i j := by
  have hh := orig_lt fit g
  have hd (p : Slot m) : idx p < n := by have := idx_lt p;omega
  have hv : (Vp fit g j).val=(X fit g i).val+idx (slot i j) := by
    simp only [Vp,X,offset i j,add_assoc]
  rw [w,sum_eq_single (slot i j)]
  · rw [if_pos ((shift_eq hn (hd _) _ _).mpr (.inl hv))]
    simp only [slot,coeff,decide_eq_true_eq,cross]
    split <;> push_cast <;> rw [pow_add] <;> ring
  · intro p _ hne
    apply if_neg
    intro h
    rw [shift_eq hn (hd _)] at h
    have := hd p
    exact hne (idx_inj (by omega))
  simp

theorem w_later (hn : 0 < n) (y : Vec m) (g h : Fin r) (gh : g < h) (i j : Digit m) :
    w hn y (X fit h i) (Vp fit g j)=0 := by
  have hh := orig_lt fit h
  have hv : origin m g+24*m ≤ origin m h := by
    rw [origin,origin,←Nat.mul_succ]
    exact Nat.mul_le_mul_left _ gh
  apply sum_eq_zero
  intro p _
  apply if_neg
  have hp := idx_lt p
  have hj := vo_lt j
  have hi := xo_lt i
  rw [shift_eq hn (by omega)]
  simp only [Vp,X]
  omega

include fit in
theorem good (hn : 0 < n) (y : Vec m) (hm : mass (lat (embed (T y))) ≤ exp (m:ℝ)) :
    contraction (w hn y) ≤ (exp (-2)^m)^r := by
  exact many y hm _ (X fit) (Vp fit) (X_inj fit) (Vp_inj fit) (w_same fit hn y) (w_later fit hn y)

theorem contraction_ct (hn : 0 < n) :
    Continuous (fun y : Vec m => contraction (w hn y)) := by
  unfold contraction lin
  apply Continuous.div_const
  apply continuous_finsetSum;intro v _
  apply continuous_finsetProd;intro j _
  apply piece_ct.comp
  apply continuous_finsetSum;intro k _
  exact (w_ct _ _ _).mul continuous_const

include fit in
theorem averaged (hn : 0 < n) (k : ℕ) (hk : m=2^k) {l : ℕ} (e : m=l+l) :
    (∫ y in cube (Fin m), contraction (w hn y)) ≤ (exp (-2)^m)^r + (exp 18/√m)^m := by
  exact (cyclo k hk).exceptional e (contraction_ct hn) (fun _ => contraction_le _)
    (by positivity) (good fit hn)

abbrev Bit (n : ℕ) := Fin n → Bool
def proj (m : ℕ) [NeZero m] (hn : 0 < n) (v x : Bit n) : ZV m := fun j =>
  ∑ d : Tag,coeff d * ∑ k,bit (x (shiftIdx n hn (idx (j,d)) k))*bit (v k)
theorem proj_eq (hn : 0 < n) {s : ℕ} (hs : 22*m ≤ s) (v x z : Bit n)
    (h : circ n s hn (bit ∘ x) (bit ∘ v)=circ n s hn (bit ∘ z) (bit ∘ v)) :
    proj m hn v x=proj m hn v z := by
  funext j
  apply sum_congr rfl
  intro d _
  exact congrArg (coeff d*·) (congrFun h ⟨idx (j,d),(idx_lt _).trans_le hs⟩)

theorem proj_dot (hn : 0 < n) (y : Vec m) (v x : Bit n) :
    dot (proj m hn v x) y=∑ j,bn (x j)*lin (w hn y j) v := by
  have he : dot (proj m hn v x) y=
      ∑ a : Slot m,∑ k,(coeff a.2:ℝ)*y a.1*bn (x (shiftIdx n hn (idx a) k))*bn (v k) := by
    rw [dot,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro j _
    rw [coord_val,proj,Int.cast_sum,sum_mul]
    apply sum_congr rfl
    intro d _
    rw [Int.cast_mul,Int.cast_sum,mul_sum,sum_mul]
    apply sum_congr rfl
    intro k _
    rw [Int.cast_mul]
    dsimp [bn];ring
  rw [he,sum_comm]
  conv_rhs =>
    simp only [lin,mul_sum]
    rw [sum_comm]
  apply sum_congr rfl
  intro k _
  conv_rhs =>
    simp only [w,sum_mul,mul_sum]
    rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_eq_single (shiftIdx n hn (idx a) k)]
  · rw [if_pos rfl];ring
  · intro b _ hb;rw [if_neg (Ne.symm hb),zero_mul,mul_zero]
  · simp

theorem proj_energy (hn : 0 < n) (y : Vec m) (v : Bit n) :
    ‖∑ x,chi (dot (proj m hn v x) y)‖^2=
      ((2:ℝ)^n)^2 * ∏ i,piece (lin (w hn y i) v) := by
  simp_rw [proj_dot]
  simpa only [Fintype.card_fin] using factor (fun i => lin (w hn y i) v)

theorem proj_integrable (hn : 0 < n) (v : Bit n) :
    IntegrableOn (fun y : Vec m => ‖∑ x,chi (dot (proj m hn v x) y)‖^2) (cube (Fin m)) volume := by
  apply cube_int
  apply Continuous.pow
  apply Continuous.norm
  apply continuous_finsetSum;intro i _
  apply chi_cont.comp
  unfold dot
  fun_prop

include fit in
theorem pair_bound (hn : 0 < n) (k : ℕ) (hk : m=2^k) {l : ℕ} (e : m=l+l)
    {Y : Type} [DecidableEq Y] (f : Bit n → Bit n → Y)
    (hf : ∀ v x z,f v x=f v z → proj m hn v x=proj m hn v z) :
    (∑ v,∑ x,(fibre (f v) (f v x):ℝ)) ≤
      (2:ℝ)^(3*n)*((exp (-2)^m)^r+(exp 18/√m)^m) := by
  have he (y : Vec m) :
      (∑ v, ‖∑ x,chi (dot (proj m hn v x) y)‖^2)=(2:ℝ)^(3*n)*contraction (w hn y) := by
    simp_rw [proj_energy,←mul_sum]
    rw [contraction,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,
      mul_comm 3,pow_mul]
    field_simp
  apply (sum_le_sum (s:=univ) (fun v _ => project (f v) (proj m hn v) (hf v))).trans
  rw [←integral_finsetSum _ (f:=fun v y => ‖∑ x,chi (dot (proj m hn v x) y)‖^2)
    (fun v _ => proj_integrable hn v)]
  simp_rw [he]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (averaged fit hn k hk e) (by positivity)

end Osc
end

-- Binary projections for log n <= 99. The next part is due to @para1lel.
-- Credit: @para1lel


namespace OMA.S_mo_176987

open Finset
open scoped BigOperators

private theorem circShiftIdx_eq_sub (n : ℕ) (hn : 0 < n) (k : ℕ) (j : Fin n)
    (hkj : k ≤ j.val) :
    shiftIdx n hn k j = ⟨j.val - k, by have := j.isLt; omega⟩ := by
  have hj := j.isLt
  apply Fin.ext
  change (j.val + n - k % n) % n = j.val - k
  rw [Nat.mod_eq_of_lt (show k < n by omega),
    show j.val + n - k = j.val - k + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem circKernel_card_le (n s : ℕ) (hn : 0 < n) (hs : 0 < s) (hsn : s ≤ n)
    (a : Fin s → ZMod 2) (ha : a ≠ 0) :
    (Finset.univ.filter (fun r : Fin n → ZMod 2 =>
      ∀ j : Fin n, (∑ i : Fin s, a i * r (shiftIdx n hn i.val j)) = 0)).card ≤
      2 ^ (s - 1) := by
  classical
  let support : Finset (Fin s) := univ.filter (fun i => a i ≠ 0)
  have hsupport : support.Nonempty := by
    by_contra he
    apply ha
    funext i
    by_contra hi
    exact he ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  let k := support.min' hsupport
  have hk0 : a k ≠ 0 := (mem_filter.mp (support.min'_mem hsupport)).2
  have hk (i : Fin s) (hi : a i ≠ 0) : k.val ≤ i.val :=
    support.min'_le i (mem_filter.mpr ⟨mem_univ i, hi⟩)
  have hks := k.isLt
  let kernel : Finset (Fin n → ZMod 2) := univ.filter (fun r =>
    ∀ j : Fin n, (∑ i : Fin s, a i * r (shiftIdx n hn i.val j)) = 0)
  -- For j from s - 1 through n - 1, the equation at j determines the bit at j - k.
  -- Keep the prefix before this determined interval and the suffix after it.
  let free (u : Fin (s - 1)) : Fin n :=
    ⟨if u.val < s - 1 - k.val then u.val else u.val + (n - (s - 1)), by
      have := u.isLt
      split <;> omega⟩
  let restrictFree (r : Fin n → ZMod 2) (u : Fin (s - 1)) : ZMod 2 := r (free u)
  have hinj : Set.InjOn restrictFree ↑kernel := by
    intro r hr r' hr' heq
    have hrs := (mem_filter.mp (show r ∈ kernel from hr)).2
    have hrs' := (mem_filter.mp (show r' ∈ kernel from hr')).2
    have hfree (u : Fin (s - 1)) : r (free u) = r' (free u) := congrFun heq u
    have hbits : ∀ (t : ℕ) (ht : t < n), r ⟨t, ht⟩ = r' ⟨t, ht⟩ := by
      intro t
      induction t using Nat.strong_induction_on with
      | h t ih =>
        intro ht
        by_cases hprefix : t < s - 1 - k.val
        · let u : Fin (s - 1) := ⟨t, by omega⟩
          have hu : free u = ⟨t, ht⟩ := Fin.ext (if_pos hprefix)
          simpa only [hu] using hfree u
        by_cases hsuffix : n - k.val ≤ t
        · let u : Fin (s - 1) := ⟨t - (n - (s - 1)), by omega⟩
          have hu : free u = ⟨t, ht⟩ := by
            have hup : ¬ u.val < s - 1 - k.val := by
              change ¬ t - (n - (s - 1)) < s - 1 - k.val
              omega
            apply Fin.ext
            change (if u.val < s - 1 - k.val then u.val else u.val + (n - (s - 1))) = t
            rw [if_neg hup]
            change t - (n - (s - 1)) + (n - (s - 1)) = t
            omega
          simpa only [hu] using hfree u
        let j : Fin n := ⟨t + k.val, by omega⟩
        have hij (i : Fin s) : i.val ≤ j.val := by
          have := i.isLt
          change i.val ≤ t + k.val
          omega
        let term (v : Fin n → ZMod 2) (i : Fin s) := a i * v (shiftIdx n hn i.val j)
        have hsum : (∑ i ∈ (univ : Finset (Fin s)).erase k, term r i) =
            ∑ i ∈ (univ : Finset (Fin s)).erase k, term r' i := by
          apply sum_congr rfl
          intro i hi
          by_cases hai : a i = 0
          · simp [term, hai]
          have hki : k.val < i.val :=
            lt_of_le_of_ne (hk i hai) (fun h => (mem_erase.mp hi).1 (Fin.ext h.symm))
          have hjt : j.val - i.val < t := by
            change t + k.val - i.val < t
            omega
          simpa only [term, circShiftIdx_eq_sub n hn i.val j (hij i)] using
            congrArg (fun z => a i * z) (ih (j.val - i.val) hjt (by omega))
        have heqTerms : (∑ i ∈ (univ : Finset (Fin s)).erase k, term r i) + term r k =
            (∑ i ∈ (univ : Finset (Fin s)).erase k, term r' i) + term r' k := by
          rw [sum_erase_add _ _ (mem_univ k), sum_erase_add _ _ (mem_univ k)]
          exact (hrs j).trans (hrs' j).symm
        rw [← hsum] at heqTerms
        have hlast := mul_left_cancel₀ hk0 (add_left_cancel heqTerms)
        have hshift : shiftIdx n hn k.val j = ⟨t, ht⟩ := by
          rw [circShiftIdx_eq_sub n hn k.val j (hij k)]
          apply Fin.ext
          change t + k.val - k.val = t
          omega
        simpa only [hshift] using hlast
    funext i
    exact hbits i.val i.isLt
  have hcard := card_le_card_of_injOn (t := (univ : Finset (Fin (s - 1) → ZMod 2)))
    restrictFree (fun _ _ => mem_univ _) hinj
  change kernel.card ≤ _
  simpa [Fintype.card_fun, ZMod.card] using hcard

end OMA.S_mo_176987

namespace OMA.S_mo_176987

open Finset
open scoped BigOperators

variable {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]

/-- A fibre is contained in any fibre whose defining equality it implies. -/
theorem fibre_le_of_eq_imp {f : Ω → α} {g : Ω → β} {a : α} {b : β}
    (h : ∀ ω, f ω = a → g ω = b) : fibre f a ≤ fibre g b := by
  apply Finset.card_le_card
  intro ω hω
  obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp hω
  exact Finset.mem_filter.mpr ⟨hmem, h ω heq⟩

/-- Postprocessing can only enlarge the fibre through a given output. -/
theorem fibre_le_comp (f : Ω → α) (g : α → β) (a : α) :
    fibre f a ≤ fibre (g ∘ f) (g a) :=
  fibre_le_of_eq_imp (fun _ h => congrArg g h)

private theorem fibre_pos_at (f : Ω → α) (ω : Ω) : 0 < fibre f (f ω) := by
  unfold fibre
  exact Finset.card_pos.mpr ⟨ω, by simp⟩

/-- Entropy is the average information over the sample space. -/
theorem entropy_eq_average_information (f : Ω → α) :
    entropy f =
      (∑ ω, -(Real.log ((fibre f (f ω) : ℝ) / Fintype.card Ω) / Real.log 2)) /
        Fintype.card Ω := by
  let information (a : α) := -(Real.log ((fibre f a : ℝ) / Fintype.card Ω) / Real.log 2)
  change -(∑ a ∈ univ.image f, ((fibre f a : ℝ) / Fintype.card Ω) *
      (Real.log ((fibre f a : ℝ) / Fintype.card Ω) / Real.log 2)) =
    (∑ ω, information (f ω)) / Fintype.card Ω
  rw [← Finset.sum_neg_distrib]
  calc
    _ = (∑ a ∈ univ.image f, (fibre f a : ℝ) * information a) / Fintype.card Ω := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      dsimp [information]
      ring
    _ = _ := by
      have hsum := Finset.sum_fiberwise_of_maps_to'
        (s := (univ : Finset Ω)) (t := univ.image f)
        (fun ω hω => mem_image_of_mem f hω) information
      simpa only [Finset.sum_const, nsmul_eq_mul, fibre] using
        congrArg (fun x : ℝ => x / Fintype.card Ω) hsum

/-- Smaller fibres at every sample point give greater entropy. -/
theorem entropy_le_of_fibre_le (f : Ω → α) (g : Ω → β)
    (h : ∀ ω, fibre f (f ω) ≤ fibre g (g ω)) : entropy g ≤ entropy f := by
  rw [entropy_eq_average_information, entropy_eq_average_information]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro ω _
  have hcard : 0 < (Fintype.card Ω : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨ω⟩
  have hpos : 0 < (fibre f (f ω) : ℝ) := by exact_mod_cast fibre_pos_at f ω
  have hle : (fibre f (f ω) : ℝ) ≤ fibre g (g ω) := by exact_mod_cast h ω
  exact neg_le_neg (div_le_div_of_nonneg_right
    (Real.log_le_log (div_pos hpos hcard) (div_le_div_of_nonneg_right hle hcard.le))
    (Real.log_nonneg (by norm_num)))

/-- Entropy decreases under deterministic postprocessing. -/
theorem entropy_comp_le (f : Ω → α) (g : α → β) : entropy (g ∘ f) ≤ entropy f :=
  entropy_le_of_fibre_le f (g ∘ f) (fun ω => fibre_le_comp f g (f ω))

variable [Nonempty Ω]

/-- A uniform upper bound on occupied fibre sizes gives a lower bound on entropy. -/
theorem entropy_ge_of_fibre_le_real (f : Ω → α) (B : ℝ)
    (h : ∀ ω, (fibre f (f ω) : ℝ) ≤ B) :
    -(Real.log (B / Fintype.card Ω) / Real.log 2) ≤ entropy f := by
  have hcard : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [entropy_eq_average_information]
  apply (le_div_iff₀ hcard).2
  have hsum := Finset.sum_le_sum (s := (univ : Finset Ω)) (fun ω _ => by
    have hpos : 0 < (fibre f (f ω) : ℝ) := by exact_mod_cast fibre_pos_at f ω
    exact neg_le_neg (div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos hpos hcard) (div_le_div_of_nonneg_right (h ω) hcard.le))
      (Real.log_nonneg (by norm_num : 1 ≤ (2 : ℝ)))))
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using hsum

/-- A multiplicative fibre bound using a real exponent gives the same number of entropy bits. -/
theorem le_entropy_of_rpow_mul_fibre_le (f : Ω → α) (b : ℝ)
    (h : ∀ a, (2 : ℝ) ^ b * (fibre f a : ℝ) ≤ Fintype.card Ω) : b ≤ entropy f := by
  have htwo : 0 < (2 : ℝ) := by norm_num
  have hpow := Real.rpow_pos_of_pos htwo b
  have hcard : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hbound := entropy_ge_of_fibre_le_real f (Fintype.card Ω / (2 : ℝ) ^ b)
    (fun ω => (le_div_iff₀ hpow).2 (by simpa only [mul_comm] using h (f ω)))
  have hratio : ((Fintype.card Ω : ℝ) / (2 : ℝ) ^ b) / Fintype.card Ω = ((2 : ℝ) ^ b)⁻¹ := by
    field_simp [hcard.ne', hpow.ne']
  rw [hratio, Real.log_inv, Real.log_rpow htwo, neg_div, neg_neg,
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : 1 < (2 : ℝ))).ne'] at hbound
  exact hbound

/-- If every fibre has at most `card Ω / 2^b` outcomes, entropy is at least `b` bits. -/
theorem le_entropy_of_pow_mul_fibre_le (f : Ω → α) (b : ℕ)
    (h : ∀ a, 2 ^ b * fibre f a ≤ Fintype.card Ω) : (b : ℝ) ≤ entropy f := by
  apply le_entropy_of_rpow_mul_fibre_le f (b : ℝ)
  intro a
  rw [Real.rpow_natCast]
  exact_mod_cast h a

/-- A bound on the fibres of projected outputs also bounds the entropy of the original outputs. -/
theorem le_entropy_of_pow_mul_comp_fibre_le (f : Ω → α) (g : α → β) (b : ℕ)
    (h : ∀ a, 2 ^ b * fibre (g ∘ f) a ≤ Fintype.card Ω) : (b : ℝ) ≤ entropy f :=
  (le_entropy_of_pow_mul_fibre_le (g ∘ f) b h).trans (entropy_comp_le f g)

end OMA.S_mo_176987

namespace OMA.S_mo_176987

open Finset
open scoped BigOperators

/-- The integer-valued Walsh character of one bit. -/
def walshSign (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

private theorem walshSign_add_one (x : ZMod 2) : walshSign (x + 1) = -walshSign x := by
  have hx : x = 0 ∨ x = 1 := by revert x; decide
  rcases hx with rfl | rfl
  · decide
  · decide

private theorem card_binaryWords (d : ℕ) : Fintype.card (Fin d → ZMod 2) = 2 ^ d := by
  simp [Fintype.card_pi, ZMod.card]

private theorem sum_walshSign_dot_add {d : ℕ} (c : Fin d → ZMod 2) (t : ZMod 2) :
    (∑ v : Fin d → ZMod 2, walshSign ((∑ i, c i * v i) + t)) =
      if c = 0 then (2 : ℤ) ^ d * walshSign t else 0 := by
  classical
  by_cases hc : c = 0
  · subst c
    simp
  · obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra! h
      exact hc (funext h)
    have hi' : c i = 1 := by
      have h : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      exact h _ hi
    let e : Fin d → ZMod 2 := Pi.single i 1
    have he : (∑ j, c j * e j) = 1 := by
      calc
        (∑ j, c j * e j) = c i * e i := by
          apply Finset.sum_eq_single i
          · intro j _ hj
            simp [e, Pi.single_eq_of_ne hj]
          · simp
        _ = 1 := by simp [e, hi']
    have hshift (v : Fin d → ZMod 2) :
        walshSign ((∑ j, c j * (v + e) j) + t) =
          -walshSign ((∑ j, c j * v j) + t) := by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, he]
      rw [add_right_comm, walshSign_add_one]
    have h := Equiv.sum_comp (Equiv.addRight e)
      (fun v : Fin d → ZMod 2 => walshSign ((∑ i, c i * v i) + t))
    change (∑ v : Fin d → ZMod 2, walshSign ((∑ i, c i * (v + e) i) + t)) = _ at h
    simp only [hshift, Finset.sum_neg_distrib] at h
    rw [if_neg hc]
    omega

/-- Walsh inversion for a finite mixture of binary linear maps. Each mask contributes its
sign at the target times the number of matrices annihilated by that mask. -/
theorem fibre_binaryMatrix_mul_pow_eq {F : Type*} [Fintype F] {s n : ℕ}
    (A : F → Fin s → Fin n → ZMod 2) (y : Fin s → ZMod 2) :
    (fibre (fun p : F × (Fin n → ZMod 2) => fun i => ∑ j, A p.1 i j * p.2 j) y : ℤ)
        * (2 : ℤ) ^ s =
      (2 : ℤ) ^ n * ∑ a : Fin s → ZMod 2,
        ((univ.filter fun r => ∀ j, ∑ i, a i * A r i j = 0).card : ℤ) *
          walshSign (∑ i, a i * y i) := by
  classical
  let B (p : F × (Fin n → ZMod 2)) (i : Fin s) := ∑ j, A p.1 i j * p.2 j
  let C (a : Fin s → ZMod 2) (r : F) (j : Fin n) := ∑ i, a i * A r i j
  let phase (p : F × (Fin n → ZMod 2)) (a : Fin s → ZMod 2) :=
    walshSign (∑ i, (B p i + y i) * a i)
  have htarget (p : F × (Fin n → ZMod 2)) : (fun i => B p i + y i) = 0 ↔ B p = y := by
    have hbit (x z : ZMod 2) : x + z = 0 ↔ x = z := by revert x z; decide
    exact ⟨fun h => funext fun i => (hbit ..).mp (congrFun h i),
      fun h => funext fun i => (hbit ..).mpr (congrFun h i)⟩
  have hphase (r : F) (v : Fin n → ZMod 2) (a : Fin s → ZMod 2) :
      phase (r, v) a = walshSign ((∑ j, C a r j * v j) + ∑ i, a i * y i) := by
    unfold phase
    congr 1
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    · unfold B C
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hmask (a : Fin s → ZMod 2) (r : F) : C a r = 0 ↔ ∀ j, ∑ i, a i * A r i j = 0 :=
    ⟨fun h j => congrFun h j, fun h => funext h⟩
  change (fibre B y : ℤ) * (2 : ℤ) ^ s = _
  calc
    (fibre B y : ℤ) * (2 : ℤ) ^ s = ∑ p, (if B p = y then 1 else 0) * (2 : ℤ) ^ s := by
      rw [← Finset.sum_mul, Finset.sum_boole, fibre]
    _ = ∑ p, ∑ a, phase p a := by
      apply Finset.sum_congr rfl
      intro p _
      unfold phase
      have hzero : walshSign 0 = 1 := by decide
      simpa only [add_zero, htarget, hzero, mul_one, one_mul, zero_mul, ite_mul] using
        (sum_walshSign_dot_add (fun i => B p i + y i) 0).symm
    _ = ∑ a, ∑ p, phase p a := Finset.sum_comm
    _ = (2 : ℤ) ^ n * ∑ a : Fin s → ZMod 2,
        ((univ.filter fun r => ∀ j, ∑ i, a i * A r i j = 0).card : ℤ) *
          walshSign (∑ i, a i * y i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Fintype.sum_prod_type]
      simp only [hphase, sum_walshSign_dot_add, hmask]
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

/-- A uniform bound on every fibre from bounds on the annihilating matrices of nonzero masks. -/
theorem fibre_binaryMatrix_mul_pow_le {F : Type*} [Fintype F] {s n : ℕ}
    (A : F → Fin s → Fin n → ZMod 2) (y : Fin s → ZMod 2) (K : ℕ)
    (hK : ∀ a : Fin s → ZMod 2, a ≠ 0 →
      (univ.filter fun r => ∀ j, ∑ i, a i * A r i j = 0).card ≤ K) :
    fibre (fun p : F × (Fin n → ZMod 2) => fun i => ∑ j, A p.1 i j * p.2 j) y * 2 ^ s ≤
      2 ^ n * (Fintype.card F + (2 ^ s - 1) * K) := by
  classical
  let f (a : Fin s → ZMod 2) : ℤ :=
    ((univ.filter fun r => ∀ j, ∑ i, a i * A r i j = 0).card : ℤ) *
      walshSign (∑ i, a i * y i)
  have h0 : f 0 = Fintype.card F := by simp [f, walshSign]
  have hnonzero : (∑ a ∈ (univ : Finset (Fin s → ZMod 2)).erase 0, f a) ≤
      ((2 ^ s - 1 : ℕ) : ℤ) * K := by
    have hcard : ((univ : Finset (Fin s → ZMod 2)).erase 0).card = 2 ^ s - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_binaryWords]
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro a ha
    have hcast := Int.ofNat_le.mpr (hK a (Finset.mem_erase.mp ha).1)
    unfold f walshSign
    split_ifs <;> omega
  apply Int.ofNat_le.mp
  push_cast
  rw [fibre_binaryMatrix_mul_pow_eq A y]
  change (2 : ℤ) ^ n * (∑ a, f a) ≤ _
  rw [← Finset.sum_erase_add univ f (Finset.mem_univ (0 : Fin s → ZMod 2)), h0, add_comm]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hnonzero) (by positivity)

end OMA.S_mo_176987

namespace OMA.S_mo_176987

abbrev bitsOut (n m : ℕ) (hn : 0 < n) (p : (Fin n → Bool) × (Fin n → Bool)) : Fin m → ℤ :=
  circ n m hn (bit ∘ p.1) (bit ∘ p.2)

abbrev parOut (n s : ℕ) (hn : 0 < n) (p : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Fin s → ZMod 2 :=
  fun i => ∑ j : Fin n, p.1 (shiftIdx n hn i.val j) * p.2 j

def castBits {n : ℕ} (p : (Fin n → Bool) × (Fin n → Bool)) :
    (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  (fun j => (bit (p.1 j) : ZMod 2), fun j => (bit (p.2 j) : ZMod 2))

private theorem injective_bit : Function.Injective (fun x : Bool => (bit x : ZMod 2)) := by decide

private theorem injective_castBits (n : ℕ) : Function.Injective (@castBits n) := by
  rintro ⟨r,v⟩ ⟨r',v'⟩ h
  apply Prod.ext <;> funext i
  · exact injective_bit (congrFun (congrArg Prod.fst h) i)
  · exact injective_bit (congrFun (congrArg Prod.snd h) i)

theorem fibres_project (n m s : ℕ) (hn : 0<n) (hsm : s ≤ m) (y : Fin m → ℤ) :
    fibre (bitsOut n m hn) y ≤ fibre (parOut n s hn) (fun i => (y (Fin.castLE hsm i) : ZMod 2)) := by
  classical
  apply Finset.card_le_card_of_injOn castBits _ (injective_castBits n).injOn
  intro p hp
  have h := (Finset.mem_filter.mp hp).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  funext i
  rw [← h]
  simp [parOut, castBits, bitsOut, circ]

/-- Dividing out the Fourier estimate costs at most one bit when twice the prefix fits. -/
theorem scaled_fibre_le {n s f : ℕ} (hs : 0<s) (hfit : 2*s-1≤n)
    (h : f*2^s ≤ 2^n*(2^n+(2^s-1)*2^(s-1))) : 2^(s-1)*f ≤ 2^n*2^n := by
  have he : 2^s * 2^(s-1) ≤ 2^n := by
    rw [←pow_add]; apply Nat.pow_le_pow_right (by decide); omega
  have ht : (2^s-1)*2^(s-1) ≤ 2^n := (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans he
  have h' := h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ht _))
  have hpow : 2^s = 2^(s-1)*2 := by cases s <;> simp_all [pow_succ]
  rw [hpow] at h'
  nlinarith only [h']
end OMA.S_mo_176987

namespace OMA.S_mo_176987

theorem output_fibre_bound (n m s : ℕ) (hn : 0 < n) (hs : 0 < s) (hsn : s ≤ n) (hsm : s ≤ m)
    (y : Fin m → ℤ) : fibre (bitsOut n m hn) y * 2^s ≤ 2^n*(2^n+(2^s-1)*2^(s-1)) := by
  have h := fibre_binaryMatrix_mul_pow_le
    (fun (r : Fin n → ZMod 2) (i : Fin s) (j : Fin n) => r (shiftIdx n hn i.val j))
    (fun i => (y (Fin.castLE hsm i) : ZMod 2)) _ (circKernel_card_le n s hn hs hsn)
  apply (Nat.mul_le_mul_right _ (fibres_project n m s hn hsm y)).trans
  simpa [parOut, Fintype.card_pi, ZMod.card] using h

theorem entropy_prefix (n m s : ℕ) (hn : 0 < n) (hs : 0 < s) (hfit : 2*s-1 ≤ n) (hsm : s ≤ m) :
    ((s-1 : ℕ) : ℝ) ≤ entropy (bitsOut n m hn) := by
  apply le_entropy_of_pow_mul_fibre_le
  intro y
  simpa [Fintype.card_pi] using scaled_fibre_le hs hfit
    (output_fibre_bound n m s hn hs (by omega) hsm y)

private theorem entropy_two (m : ℕ) (hm : 0 < m) : (2:ℝ)/10 ≤ entropy (bitsOut 2 m (by decide)) := by
  apply le_entropy_of_rpow_mul_fibre_le
  intro y
  have hf := output_fibre_bound 2 m 1 (by decide) (by decide) (by decide) hm y
  have hf' : fibre (bitsOut 2 m (by decide)) y ≤ 10 := by norm_num at hf; omega
  have hfR : (fibre (bitsOut 2 m (by decide)) y : ℝ) ≤ 10 := by exact_mod_cast hf'
  have hpow : (2:ℝ)^((2:ℝ)/10) ≤ Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]; apply Real.rpow_le_rpow_of_exponent_le <;> norm_num
  have hroot : Real.sqrt 2 ≤ 3/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  norm_num [Fintype.card_pi]
  nlinarith only [mul_le_mul (hpow.trans hroot) hfR (Nat.cast_nonneg _) (by norm_num : (0:ℝ)≤3/2)]

/-- The proposed one-tenth bound holds throughout the range `log n ≤ 99`. -/
theorem entropy_log_le_99 (n : ℕ) (hn : 2≤n) (hlog : Real.log n ≤ 99) :
    (n:ℝ)/10 ≤ entropy (bitsOut n ⌊(10:ℝ)*n/Real.log n⌋₊ (by omega)) := by
  have hl : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  by_cases h2 : n=2
  · subst n
    apply entropy_two
    apply (Nat.one_le_floor_iff _).mpr
    apply (le_div_iff₀ hl).mpr
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at *
    linarith
  let s := (n+9)/10+1
  have hs : 0<s := by dsimp [s]; omega
  have hfit : 2*s-1≤n := by dsimp [s]; omega
  have hval : n ≤ 10*(s-1) := by dsimp [s]; omega
  have hs_le : 10*s ≤ n+19 := by dsimp [s]; omega
  have hsize : (s:ℝ) ≤ (10:ℝ)*n/Real.log n := by
    apply (le_div_iff₀ hl).mpr
    by_cases hn' : 2000≤n
    · have h99 : s*99≤10*n := by omega
      exact (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg s)).trans (by exact_mod_cast h99)
    · have h11 : Real.log (n:ℝ) ≤ 11 := by
        have h := Real.log_le_log (by positivity : (0:ℝ)<n) (show (n:ℝ) ≤ 2^11 by exact_mod_cast (show n ≤ 2^11 by omega))
        rw [Real.log_pow] at h
        have h2' := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
        norm_num at h
        linarith
      have hsmall : s*11≤10*n := by dsimp [s]; omega
      exact (mul_le_mul_of_nonneg_left h11 (Nat.cast_nonneg s)).trans (by exact_mod_cast hsmall)
  have h := entropy_prefix n _ s (by omega) hs hfit (Nat.le_floor hsize)
  apply le_trans _ h
  exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : n≤(s-1)*10))

end OMA.S_mo_176987


namespace Circulant

open OMA.S_mo_176987

/-- The range supplied by anti-concentration of binary projections of the output. -/
def H1 : Prop := ∀ (n : ℕ) (hn : 2 ≤ n), Real.log n ≤ 99 → (n : ℝ) / 10 ≤
  entropy (fun p : (Fin n → Bool) × (Fin n → Bool) =>
    circ n ⌊(10 : ℝ) * n / Real.log n⌋₊ (by omega)
      (fun j => bit (p.1 j)) (fun j => bit (p.2 j)))

/-- The remaining range where the matrix has relatively few rows. -/
def H2 : Prop := ∀ (n : ℕ) (hn : 2 ≤ n), 99 < Real.log n → (n : ℝ) / 10 ≤
  entropy (fun p : (Fin n → Bool) × (Fin n → Bool) =>
    circ n ⌊(10 : ℝ) * n / Real.log n⌋₊ (by omega)
      (fun j => bit (p.1 j)) (fun j => bit (p.2 j)))

theorem close : H1 → H2 → type_of% @OMA.S_mo_176987.main := by
  intro h₁ h₂
  refine ⟨2, fun n hn => ?_⟩
  rcases le_or_gt (Real.log n) 99 with h | h
  · exact h₁ n hn h
  · exact h₂ n hn h

end Circulant

open OMA.S_mo_176987 Finset
namespace Circulant

theorem small : H1 := entropy_log_le_99

-- Conditional entropy and the reduction to collisions.
variable {Ω V Y : Type} [Fintype Ω] [Fintype V] [DecidableEq Y]
theorem fibpos (f : Ω → Y) (w : Ω) : 0 < fibre f (f w) := by
  apply Finset.card_pos.mpr
  exact ⟨w,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem sum_fib (f : Ω → Y) : ∑ y ∈ univ.image f, (fibre f y:ℝ) = Fintype.card Ω := by
  have h := Finset.sum_fiberwise_of_maps_to' (s:=(univ : Finset Ω)) (t:=univ.image f)
    (fun x hx => mem_image_of_mem f hx) (fun _ => (1:ℝ))
  simpa [fibre] using h

def sec (f : Ω × V → Y) (v : V) := fun w => f (w,v)

theorem fib_prod (f : Ω × V → Y) (y : Y) :
    (fibre f y:ℝ) = ∑ v, (fibre (sec f v) y:ℝ) := by
  unfold fibre sec
  rw [card_filter,Fintype.sum_prod_type_right,Nat.cast_sum]
  apply sum_congr rfl
  intro v _
  rw [card_filter]

theorem info_sum [Nonempty Ω] (f : Ω → Y) (q : Y → ℝ)
    (hq : ∀ w, 0 < q (f w)) (hb : ∑ y ∈ univ.image f, q y ≤ 1) :
    ∑ w, Real.log (q (f w)) ≤ ∑ w, Real.log ((fibre f (f w):ℝ)/Fintype.card Ω) := by
  let N : ℝ := Fintype.card Ω
  have hN : 0 < N := by unfold N; positivity
  let a (y : Y) := (fibre f y:ℝ)/N
  have h (w : Ω) : Real.log (q (f w)) - Real.log (a (f w)) ≤ q (f w)/a (f w)-1 := by
    have ha : 0 < a (f w) := div_pos (by exact_mod_cast fibpos f w) hN
    rw [← Real.log_div (hq w).ne' ha.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hq w) ha)
  apply sub_nonpos.mp
  rw [← sum_sub_distrib]
  apply (sum_le_sum (fun w _ => h w)).trans
  rw [sum_sub_distrib,Finset.sum_const,card_univ,nsmul_eq_mul,mul_one,sub_nonpos]
  have he := sum_fiberwise_of_maps_to' (s:=(univ : Finset Ω)) (t:=univ.image f)
    (fun x hx => mem_image_of_mem f hx) (fun y => q y/a y)
  rw [← he]
  apply le_trans (b:=N * ∑ y ∈ univ.image f, q y)
  · rw [mul_sum]
    apply le_of_eq
    apply sum_congr rfl
    intro y hy
    obtain ⟨w,_,rfl⟩ := mem_image.mp hy
    rw [Finset.sum_const,nsmul_eq_mul]
    have hF : (fibre f (f w):ℝ) ≠ 0 := by exact_mod_cast (fibpos f w).ne'
    change (fibre f (f w):ℝ)*(q (f w)/((fibre f (f w):ℝ)/N)) = _
    field_simp
  · exact mul_le_of_le_one_right hN.le hb

theorem conditioned [Nonempty Ω] [Nonempty V] (f : Ω × V → Y) :
    (∑ v, entropy (sec f v))/Fintype.card V ≤ entropy f := by
  let q (y : Y) := (fibre f y:ℝ)/Fintype.card (Ω × V)
  have hq (w : Ω × V) : 0 < q (f w) := div_pos (by exact_mod_cast fibpos f w) (by positivity)
  have hb (v : V) : ∑ y ∈ univ.image (sec f v), q y ≤ 1 := by
    have e : (univ.image (sec f v)) ⊆ univ.image f := by
      intro y hy
      obtain ⟨w,_,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨(w,v),mem_univ _,rfl⟩
    apply (sum_le_sum_of_subset_of_nonneg e (f:=q) (by intro;intros;unfold q;positivity)).trans
    unfold q
    rw [← sum_div,sum_fib,div_self (by positivity)]
  have h (v : V) := info_sum (sec f v) q (fun w => hq (w,v)) (hb v)
  simp_rw [entropy_eq_average_information]
  rw [Fintype.sum_prod_type_right,Fintype.card_prod,Nat.cast_mul]
  rw [← Finset.sum_div,div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro v _
  simp only [Finset.sum_neg_distrib,← Finset.sum_div]
  have hh := h v
  simp only [q,Fintype.card_prod,Nat.cast_mul] at hh
  exact neg_le_neg (div_le_div_of_nonneg_right hh (by positivity))

def pairs (f : Ω × V → Y) : ℝ := ∑ v, ∑ w, (fibre (sec f v) (f (w,v)):ℝ)

theorem pairs_entropy [Nonempty Ω] [Nonempty V] (f : Ω × V → Y)
    (b : ℝ) (h : (2:ℝ)^b * pairs f ≤ Fintype.card V * (Fintype.card Ω:ℝ)^2) :
    b ≤ entropy f := by
  have hn : 0 < (Fintype.card Ω : ℝ) := by positivity
  have hm : 0 < (Fintype.card V : ℝ) := by positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let N : ℝ := Fintype.card Ω
  let M : ℝ := Fintype.card V
  let I (v : V) (w : Ω) := -(Real.log ((fibre (sec f v) (f (w,v)):ℝ)/N)/Real.log 2)
  have hi (v : V) (w : Ω) :
      b - ((2:ℝ)^b * (fibre (sec f v) (f (w,v)):ℝ)/N - 1) / Real.log 2 ≤ I v w := by
    have hr : 0 < (fibre (sec f v) (f (w,v)):ℝ) / N :=
      div_pos (by exact_mod_cast fibpos (sec f v) w) hn
    have ht := Real.log_le_sub_one_of_pos (mul_pos (by positivity : 0 < (2:ℝ)^b) hr)
    rw [Real.log_mul (by positivity) hr.ne',Real.log_rpow (by norm_num : (0:ℝ) < 2)] at ht
    unfold I
    rw [mul_div_assoc]
    field_simp
    rw [← mul_div_assoc] at ht
    linarith
  apply le_trans _ (conditioned f)
  rw [le_div_iff₀ hm]
  change b*M ≤ ∑ v, entropy (sec f v)
  have en (v : V) : entropy (sec f v) = (∑ w, I v w) / N := entropy_eq_average_information _
  simp_rw [en]
  rw [← Finset.sum_div,le_div_iff₀ hn]
  apply le_trans _ (sum_le_sum (s:=univ) (fun v _ => sum_le_sum (s:=univ) (fun w _ => hi v w)))
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_div,← mul_sum,mul_one]
  unfold N M
  apply le_trans (b:=(Fintype.card V:ℝ)*(Fintype.card Ω*b)) (le_of_eq (by ring))
  rw [le_sub_iff_add_le,add_le_iff_nonpos_right]
  apply div_nonpos_of_nonpos_of_nonneg _ hl.le
  rw [sub_nonpos,div_le_iff₀ hn]
  unfold pairs at h
  linarith only [h]

abbrev Bits (n : ℕ) := Fin n → Bool
noncomputable abbrev rows (n : ℕ) := ⌊(10:ℝ)*n/Real.log n⌋₊
theorem sizeBits (n : ℕ) : (Fintype.card (Bits n):ℝ) = 2^n := by simp [Bits,Fintype.card_fun]

theorem reducePairs (h : ∀ (n : ℕ) (hn : 2 ≤ n), 99 < Real.log n →
    (2:ℝ)^((n:ℝ)/10) * pairs (bitsOut n (rows n) (by omega)) ≤ (2:ℝ)^(3*n)) :
    type_of% @OMA.S_mo_176987.main := by
  apply close small
  intro n hn hl
  apply pairs_entropy
  rw [sizeBits,← pow_mul,← pow_add,show n+n*2=3*n by omega]
  exact h n hn hl

-- A finite Fourier argument modulo 16 up to log n <= 250.

abbrev Z := ZMod 16
noncomputable def chi : AddChar Z ℂ := ZMod.stdAddChar

theorem chi_sum {T : Type} (s : Finset T) (f : T → Z) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha,prod_insert ha,AddChar.map_add_eq_mul,ih]

theorem chi_orth (a : Z) : ∑ z : Z, chi (a*z) = if a = 0 then 16 else 0 := by
  split_ifs with h
  · simp [h,Z,ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 16 h)

theorem chi_orth_pi {s : ℕ} (a : Fin s → Z) :
    (∑ w : Fin s → Z, chi (∑ i, a i * w i)) = if a = 0 then 16^s else 0 := by
  simp_rw [chi_sum]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin s => Z) (fun i b => chi (a i*b))]
  simp_rw [chi_orth]
  split_ifs with h
  · simp [h]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (mem_univ i)
    exact if_neg hi

noncomputable def fac (z : Z) : ℝ := ‖1+chi z‖
theorem fac_nonneg (z : Z) : 0 ≤ fac z := norm_nonneg _
theorem fac_le (z : Z) : fac z ≤ 2 := (norm_add_le _ _).trans (by simp [AddChar.norm_apply]; norm_num)



theorem fac_pow (z : Z) : ((fac z ^ 22:ℝ):ℂ) =
    ∑ i ∈ range 23, chi (((i:Z)-11)*z) * ↑(Nat.choose 22 i) := by
  have hz : chi z * chi (-z) = 1 := by rw [← AddChar.map_add_eq_mul];simp
  have h : (((fac z)^2:ℝ):ℂ) = (chi z + 1)^2 * chi (-z) := by
    unfold fac
    rw [Complex.sq_norm,←Complex.mul_conj,map_add,map_one,← AddChar.map_neg_eq_conj]
    linear_combination -(chi z+1) * hz
  rw [show 22 = 2*11 from rfl,pow_mul,Complex.ofReal_pow,h,mul_pow,←pow_mul,
    ←AddChar.map_nsmul_eq_pow,add_pow,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [one_pow,mul_one,←AddChar.map_nsmul_eq_pow]
  rw [mul_right_comm,←AddChar.map_add_eq_mul,nsmul_eq_mul,nsmul_eq_mul]
  push_cast
  rw [sub_mul,mul_neg,sub_eq_add_neg]

theorem fac_moment : (∑ z : Z, fac z ^ 22) = 16 * 705432 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [fac_pow]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,chi_orth]
  rw [sum_eq_single_of_mem 11 (by simp)]
  · have h : Nat.choose 22 11 = 705432 := by decide
    rw [h]
    norm_num
  · intro b hb he
    replace hb := mem_range.mp hb
    have : (b:Z)-11 ≠ 0 := by revert he;interval_cases b <;> decide
    rw [if_neg this,zero_mul]


variable {n s : ℕ}
abbrev charcol (D : Fin s → Fin n → Z) (w : Fin s → Z) (j : Fin n) : Z :=
  ∑ i, D i j * w i
abbrev output (D : Fin s → Fin n → Z) (x : Bits n) (i : Fin s) : Z :=
  ∑ j, D i j * (bit (x j):Z)
theorem charcol_sum (D : Fin s → Fin n → Z) (w : Fin s → Z) (y : Fin s → Z) :
    ‖∑ x : Bits n, chi (∑ i, (output D x i-y i)*w i)‖ =
    ∏ j, fac (charcol D w j) := by
  have e (x : Bits n) : chi (∑ i, (output D x i-y i)*w i) =
      chi (-(∑ i, y i*w i)) * ∏ j, chi (charcol D w j*(bit (x j) : Z)) := by
    rw [←chi_sum,← AddChar.map_add_eq_mul]
    simp only [output,charcol,sub_mul,sum_sub_distrib,Finset.sum_mul]
    rw [sub_eq_neg_add,sum_comm]
    congr 2
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    ring
  simp_rw [e]
  rw [← Finset.mul_sum,norm_mul,AddChar.norm_apply,one_mul]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin n => Bool)
    (fun j b => chi (charcol D w j * (bit b:Z))),norm_prod]
  apply prod_congr rfl
  intro j _
  simp [Fintype.sum_bool,fac,bit,add_comm]

theorem fibre_fourier (D : Fin s → Fin n → Z) (y : Fin s → Z) :
    (fibre (output D) y:ℝ)*16^s ≤ ∑ w : Fin s → Z, ∏ j, fac (charcol D w j) := by
  have e :
      (∑ x : Bits n, ∑ w : Fin s → Z, chi (∑ i, (output D x i-y i)*w i)) =
      (fibre (output D) y:ℂ)*(16:ℂ)^s := by
    have he (x : Bits n) : (∑ w : Fin s → Z, chi (∑ i, (output D x i-y i)*w i)) =
        if output D x = y then 16^s else 0 := by
      simpa only [Pi.sub_apply,sub_eq_zero] using chi_orth_pi (output D x-y)
    simp_rw [he]
    simp [fibre,←Finset.sum_filter]
  rw [Finset.sum_comm] at e
  have h := norm_sum_le (univ : Finset (Fin s → Z))
    (fun w => ∑ x : Bits n, chi (∑ i, (output D x i-y i)*w i))
  rw [e,norm_mul,norm_pow] at h
  simpa [charcol_sum] using h



noncomputable def u (z : Z) := fac z/2
noncomputable def c : ℝ := 705432 / 2^22
theorem hc : 0 < c := by unfold c;positivity
theorem unon (z : Z) : 0 ≤ u z := div_nonneg (fac_nonneg _) (by norm_num)
theorem ule (z : Z) : u z ≤ 1 := (div_le_one (by norm_num : (0:ℝ)<2)).mpr (fac_le z)
theorem umoment : (∑ z : Z, (u z) ^ 22) = 16 * c := by
  simp only [u,div_pow,←Finset.sum_div,fac_moment,c,mul_div_assoc]

theorem amgm22 (f : Fin 22 → ℝ) (h : ∀ i, 0 ≤ f i) :
    ∏ i, f i ≤ (∑ i, (f i)^22) / 22 := by
  have hh := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin 22 => 1/22)
    (fun i => (f i)^22) (by intros; norm_num) (by norm_num)
    (by intro i _;exact pow_nonneg (h _) _)
  have he (i : Fin 22) : ((f i)^22) ^ ((1:ℝ)/22) = f i := by
    rw [←Real.rpow_natCast_mul (h i)]
    norm_num
  simp_rw [he] at hh
  rw [← Finset.mul_sum,one_div,inv_mul_eq_div] at hh
  exact hh

variable {d : ℕ}
theorem block_bound (p : Fin 22 × Fin d → Fin n) (hp : Function.Injective p) (z : Fin n → Z) :
    ∏ j, u (z j) ≤ (∑ b : Fin 22, (∏ k, u (z (p (b,k))))^22) / 22 := by
  apply le_trans _ (amgm22 (fun b => ∏ k, u (z (p (b,k)))) (by
    intro b;exact prod_nonneg (fun _ _ => unon _)))
  have h := prod_le_prod_of_subset_of_le_one (f:=fun j => u (z j))
    (subset_univ (univ.image p)) (fun _ _ => unon _) (fun _ _ _ => ule _)
  rwa [prod_image hp.injOn,Fintype.prod_prod_type] at h

theorem block_sum (T : (Fin s → Z) → (Fin d → Z)) (h : Function.Injective T) :
    ∑ w, (∏ k, u (T w k))^22 ≤ (16 * c)^d := by
  let v (a : Fin d → Z) := ∏ k, u (a k)^22
  have hh := sum_le_sum_of_subset_of_nonneg (f:=v)
    (subset_univ (univ.image T)) (by
      intro x _ _
      exact prod_nonneg (by intro k _;exact pow_nonneg (unon _) _))
  rw [sum_image h.injOn] at hh
  unfold v at hh
  rw [← Fintype.prod_sum (κ:=fun _ : Fin d => Z) (fun _ z => u z ^ 22)] at hh
  simpa only [umoment,prod_const,card_univ,Fintype.card_fin,Finset.prod_pow] using hh



theorem atom_bound (D : Fin s → Fin n → Z) (p : Fin 22 × Fin d → Fin n)
    (hp : Function.Injective p) (ht : ∀ b, Function.Injective
      (fun w : Fin s → Z => fun k : Fin d => charcol D w (p (b,k)))) (y : Fin s → Z) :
    (fibre (output D) y:ℝ)*16^s/2^n ≤ (16 * c)^d := by
  apply (div_le_div_of_nonneg_right (fibre_fourier D y) (by positivity : (0:ℝ) ≤ 2^n)).trans
  rw [Finset.sum_div]
  have hv (w : Fin s → Z) :
      (∏ j, fac (charcol D w j)) / 2^n ≤
      (∑ b : Fin 22, (∏ k, u (charcol D w (p (b,k))))^22) / 22 := by
    apply le_trans _ (block_bound p hp _)
    simp [u,prod_div_distrib]
  apply (Finset.sum_le_sum (fun w _ => hv w)).trans
  rw [←Finset.sum_div,Finset.sum_comm]
  have h (b : Fin 22) := block_sum _ (ht b)
  apply le_trans (div_le_div_of_nonneg_right (sum_le_sum (s:=univ) (fun b _ => h b))
    (by norm_num : (0:ℝ) ≤ 22))
  simp

theorem c_le : (2:ℝ)^((51:ℝ)/20)*c ≤ 1 := by
  apply le_of_pow_le_pow_left₀ (n:=20) (by norm_num) zero_le_one
  rw [mul_pow,←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [c,show (51:ℝ)/20*20 = (51:ℕ) by norm_num, Real.rpow_natCast]



theorem fac_entropy (D : Fin s → Fin n → Z) (p : Fin 22 × Fin (s+15) → Fin n)
    (hp : Function.Injective p) (ht : ∀ b, Function.Injective
      (fun w : Fin s → Z => fun k : Fin (s+15) => charcol D w (p (b,k)))) :
    51 / 20 * ((s:ℝ)+15) - 60 ≤ entropy (output D) := by
  apply le_entropy_of_rpow_mul_fibre_le
  intro y
  have h := atom_bound D p hp ht y
  rw [div_le_iff₀ (by positivity),mul_pow,pow_add] at h
  have hh : (fibre (output D) y:ℝ) ≤ 16^15 * c^(s+15) * 2^n := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<16^s)
    apply h.trans
    exact le_of_eq (by ring)
  rw [sizeBits,Real.rpow_sub (by norm_num : (0:ℝ)<2)]
  have hc' : (2:ℝ)^((51:ℝ)/20*(s+15)) * c^(s+15) ≤ 1 := by
    have hpow := pow_le_one₀ (n:=s+15) (mul_nonneg (by positivity) hc.le) c_le
    rw [mul_pow,←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at hpow
    push_cast at hpow
    exact hpow
  apply (mul_le_mul_of_nonneg_left hh (by positivity)).trans
  have he : (2:ℝ)^(60:ℝ) = 16^15 := by norm_num
  rw [he]
  calc
    _ = ((2:ℝ)^((51:ℝ)/20*(s+15)) * c^(s+15)) * 2^n := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hc'



abbrev B := ZMod 2
def lift8 (a : B) : Z := if a = 0 then 0 else 8
theorem lift8_add : ∀ a b : B, lift8 (a+b) = lift8 a+lift8 b := by decide
theorem lift8_bit : ∀ (f : Bool) (a : B),
    lift8 ((bit f:B)*a) = (bit f:Z)*lift8 a := by decide
theorem lift8_inj : ∀ a : B, lift8 a = 0 → a = 0 := by decide
theorem lift8_sum {T : Type} (t : Finset T) (f : T → B) :
    lift8 (∑ i ∈ t, f i) = ∑ i ∈ t, lift8 (f i) := by
  classical
  induction t using Finset.induction with
  | empty => simp [lift8]
  | @insert a t ha ih => rw [sum_insert ha, sum_insert ha, lift8_add,ih]

theorem mod2_to_16 (D : Fin s → Fin d → Bool)
    (h : ∀ w : Fin s → B, (∀ j, (∑ i, (bit (D i j):B)*w i)=0) → w=0) :
    Function.Injective (fun w : Fin s → Z => fun j : Fin d => ∑ i, (bit (D i j):Z)*w i) := by
  have halve (w : Fin s → Z) (hz : ∀ j, (∑ i, (bit (D i j):Z)*w i)=0)
      (ht : ∀ i, (2:Z)*w i = 0) : w=0 := by
    have hex : ∀ a : Z, 2*a=0 → ∃ b : B, a = lift8 b := by decide
    choose z he using fun i => hex (w i) (ht i)
    have hh : z = 0 := by
      apply h
      intro j
      apply lift8_inj
      rw [lift8_sum]
      simp_rw [lift8_bit,←he]
      exact hz j
    funext i
    simp [he,hh,lift8]
  intro x y hxy
  have step (k : Z) (ht : ∀ i, (2*k)*(x i-y i)=0) : ∀ i, k*(x i-y i)=0 := by
    have e : (fun i => k*(x i-y i)) = (0 : Fin s → Z) := by
      apply halve
      · intro j
        simp_rw [mul_left_comm (bit (D _ j):Z) k,←mul_sum,mul_sub,Finset.sum_sub_distrib]
        have hj : ∑ i, (bit (D i j):Z)*x i = ∑ i, (bit (D i j):Z)*y i := congrFun hxy j
        rw [hj,sub_self,mul_zero]
      · intro i
        rw [← mul_assoc]
        exact ht i
    exact fun i => congrFun e i
  have h0 : (2:Z)*8 = 0 := by decide
  have h8 := step 8 (by simp [h0])
  have h4 := step 4 (by rw [show (2:Z)*4=8 by decide];exact h8)
  have h2 := step 2 (by rw [show (2:Z)*2=4 by decide];exact h4)
  funext i
  simpa [sub_eq_zero] using step 1 (by rw [mul_one];exact h2) i


-- Localized version of para1lel's pivot argument for one block.
theorem blockKernel (n s L d : ℕ) (hn : 0 < n) (hs : 0 < s) (hL : s ≤ L) (hLd : L + d ≤ n)
    (a : Fin s → ZMod 2) (ha : a ≠ 0) :
    (Finset.univ.filter (fun r : Bits n =>
      ∀ j : Fin n, L ≤ j.val → j.val < L+d → (∑ i : Fin s, a i * (bit (r (shiftIdx n hn i.val j)) : B)) = 0)).card ≤
      2 ^ (n - d) := by
  classical
  let support : Finset (Fin s) := univ.filter (fun i => a i ≠ 0)
  have hsupport : support.Nonempty := by
    by_contra he
    apply ha
    funext i
    by_contra hi
    exact he ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  let k := support.min' hsupport
  have hk0 : a k ≠ 0 := (mem_filter.mp (support.min'_mem hsupport)).2
  have hk (i : Fin s) (hi : a i ≠ 0) : k.val ≤ i.val :=
    support.min'_le i (mem_filter.mpr ⟨mem_univ i, hi⟩)
  have hks := k.isLt
  let kernel : Finset (Bits n) := univ.filter (fun r =>
    ∀ j : Fin n, L ≤ j.val → j.val < L+d → (∑ i : Fin s, a i * (bit (r (shiftIdx n hn i.val j)) : B)) = 0)
  -- For j from L through L+d-1, the equation at j determines the bit at j - k.
  -- Keep the prefix before this determined interval and the suffix after it.
  let free (u : Fin (n - d)) : Fin n :=
    ⟨if u.val < L - k.val then u.val else u.val + d, by
      have := u.isLt
      split <;> omega⟩
  let restrictFree (r : Bits n) (u : Fin (n - d)) : Bool := r (free u)
  have hinj : Set.InjOn restrictFree ↑kernel := by
    intro r hr r' hr' heq
    have hrs := (mem_filter.mp (show r ∈ kernel from hr)).2
    have hrs' := (mem_filter.mp (show r' ∈ kernel from hr')).2
    have hfree (u : Fin (n - d)) : r (free u) = r' (free u) := congrFun heq u
    have hbits : ∀ (t : ℕ) (ht : t < n), r ⟨t, ht⟩ = r' ⟨t, ht⟩ := by
      intro t
      induction t using Nat.strong_induction_on with
      | h t ih =>
        intro ht
        by_cases hprefix : t < L - k.val
        · let u : Fin (n - d) := ⟨t, by omega⟩
          have hu : free u = ⟨t, ht⟩ := Fin.ext (if_pos hprefix)
          simpa only [hu] using hfree u
        by_cases hsuffix : L + d - k.val ≤ t
        · let u : Fin (n - d) := ⟨t - d, by omega⟩
          have hu : free u = ⟨t, ht⟩ := by
            have hup : ¬ u.val < L - k.val := by
              change ¬ t - d < L - k.val
              omega
            apply Fin.ext
            change (if u.val < L - k.val then u.val else u.val + d) = t
            rw [if_neg hup]
            change t - d + d = t
            omega
          simpa only [hu] using hfree u
        let j : Fin n := ⟨t + k.val, by omega⟩
        have hij (i : Fin s) : i.val ≤ j.val := by
          have := i.isLt
          change i.val ≤ t + k.val
          omega
        let term (v : Bits n) (i : Fin s) := a i * (bit (v (shiftIdx n hn i.val j)):B)
        have hsum : (∑ i ∈ (univ : Finset (Fin s)).erase k, term r i) =
            ∑ i ∈ (univ : Finset (Fin s)).erase k, term r' i := by
          apply sum_congr rfl
          intro i hi
          by_cases hai : a i = 0
          · simp [term, hai]
          have hki : k.val < i.val :=
            lt_of_le_of_ne (hk i hai) (fun h => (mem_erase.mp hi).1 (Fin.ext h.symm))
          have hjt : j.val - i.val < t := by
            change t + k.val - i.val < t
            omega
          simpa only [term, circShiftIdx_eq_sub n hn i.val j (hij i)] using
            congrArg (fun z => a i * (bit z:B)) (ih (j.val - i.val) hjt (by omega))
        have heqTerms : (∑ i ∈ (univ : Finset (Fin s)).erase k, term r i) + term r k =
            (∑ i ∈ (univ : Finset (Fin s)).erase k, term r' i) + term r' k := by
          rw [sum_erase_add _ _ (mem_univ k), sum_erase_add _ _ (mem_univ k)]
          exact (hrs j (by dsimp [j];omega) (by dsimp [j];omega)).trans (hrs' j (by dsimp [j];omega) (by dsimp [j];omega)).symm
        rw [← hsum] at heqTerms
        have hlast := mul_left_cancel₀ hk0 (add_left_cancel heqTerms)
        have hshift : shiftIdx n hn k.val j = ⟨t, ht⟩ := by
          rw [circShiftIdx_eq_sub n hn k.val j (hij k)]
          apply Fin.ext
          change t + k.val - k.val = t
          omega
        apply injective_bit
        simpa only [term,hshift] using hlast
    funext i
    exact hbits i.val i.isLt
  have hcard := card_le_card_of_injOn (t := (univ : Finset (Fin (n - d) → Bool)))
    restrictFree (fun _ _ => mem_univ _) hinj
  change kernel.card ≤ _
  simpa [Fintype.card_fun] using hcard




def start (s : ℕ) (b : Fin 22) := s+b.val*(s+15)
abbrev fit (s n : ℕ) := s+22*(s+15) ≤ n
theorem start_end (b : Fin 22) (h : fit s n) : start s b+(s+15) ≤ n := by
  have := Nat.mul_le_mul_right (s+15) (show b.val+1 ≤ 22 from b.isLt)
  rw [Nat.add_mul,one_mul] at this
  unfold start
  unfold fit at h
  omega

def posBlock (h : fit s n) (a : Fin 22 × Fin (s+15)) : Fin n :=
  ⟨start s a.1 + a.2.val, by
    have := start_end a.1 h
    have := a.2.isLt
    omega⟩
theorem block_inj (h : fit s n) : Function.Injective (posBlock h) := by
  rintro ⟨b,k⟩ ⟨b',k'⟩ he
  have hval : s+b.val*(s+15)+k.val = s+b'.val*(s+15)+k'.val := congrArg Fin.val he
  have hb : b.val = b'.val := by
    rcases lt_trichotomy b.val b'.val with hlt|he|hgt
    · have := Nat.mul_le_mul_right (s+15) (show b.val+1 ≤ b'.val from hlt)
      rw [Nat.add_mul,one_mul] at this
      omega
    · exact he
    · have := Nat.mul_le_mul_right (s+15) (show b'.val+1 ≤ b.val from hgt)
      rw [Nat.add_mul,one_mul] at this
      omega
  rw [hb] at hval
  exact Prod.ext (Fin.ext hb) (Fin.ext (Nat.add_left_cancel hval))

theorem good_blocks (h : fit s n) (hn : 0<n) (hs : 0<s) :
    ∃ bad : Finset (Bits n), 1000*bad.card ≤ 2^n ∧ ∀ r ∉ bad, ∀ b : Fin 22, ∀ w : Fin s → B,
      (∀ k : Fin (s+15), ∑ i, (bit (r (shiftIdx n hn i.val
        (posBlock h (b,k)))):B)*w i=0) → w=0 := by
  classical
  let T := (univ : Finset (Fin s → B)).erase 0
  let F (b : Fin 22) (a : Fin s → B) := univ.filter (fun r : Bits n =>
    ∀ j : Fin n, start s b ≤ j.val → j.val < start s b+(s+15) →
      (∑ i : Fin s, a i * (bit (r (shiftIdx n hn i.val j)):B)) = 0)
  let bad := univ.biUnion (fun b : Fin 22 => T.biUnion (F b))
  refine ⟨bad,?_,?_⟩
  · have hT : T.card ≤ 2^s := by
      apply (card_le_univ _).trans
      simp [B,Fintype.card_fun,ZMod.card]
    have hbad : bad.card ≤ 22*(2^s * 2^(n-(s+15))) := by
      have hb (b : Fin 22) : (T.biUnion (F b)).card ≤ 2^s * 2^(n-(s+15)) := by
        refine (card_biUnion_le_card_mul T (F b) (2^(n-(s+15))) ?_).trans
          (Nat.mul_le_mul_right _ hT)
        intro a ha
        exact blockKernel n s _ _ hn hs (Nat.le_add_right _ _) (start_end b h) a (mem_erase.mp ha).1
      simpa using card_biUnion_le_card_mul univ _ _ (fun b _ => hb b)
    apply (Nat.mul_le_mul_left 1000 hbad).trans
    rw [←pow_add,←mul_assoc]
    have hpow : 1000*22 ≤ 2^15 := by norm_num
    apply (Nat.mul_le_mul_right _ hpow).trans
    rw [←pow_add,show 15+(s+(n-(s+15)))=n by unfold fit at h;omega]
  · intro r hr b w hw
    by_contra he
    apply hr
    refine mem_biUnion.mpr ⟨b,mem_univ _,mem_biUnion.mpr ⟨w,
      mem_erase.mpr ⟨he,mem_univ _⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
    intro j hj hj'
    let k : Fin (s+15) := ⟨j.val-start s b,by omega⟩
    have he : posBlock h (b,k) = j := by
      apply Fin.ext
      change start s b+(j.val-start s b)=_
      omega
    have hh := hw k
    rw [he] at hh
    simpa only [mul_comm] using hh



theorem comm_entropy [Nonempty Ω] [Nonempty V] (f : Ω × V → Y) :
    (∑ w, entropy (fun v => f (w,v)))/Fintype.card Ω ≤ entropy f := by
  let e := Equiv.prodComm V Ω
  have he (x : V × Ω) : fibre (f ∘ e) ((f ∘ e) x) = fibre f (f (e x)) := by
    simp only [fibre, Function.comp_apply,Finset.card_filter]
    exact e.sum_comp (fun y => if f y = f (e x) then (1:ℕ) else 0)
  have hh : entropy (f ∘ e) = entropy f := by
    rw [entropy_eq_average_information,entropy_eq_average_information]
    simp_rw [he,Fintype.card_congr e]
    exact congrArg (fun r : ℝ => r/(Fintype.card (Ω×V):ℝ))
      (e.sum_comp (fun y => -(Real.log ((fibre f (f y):ℝ)/Fintype.card (Ω×V))/Real.log 2)))
  rw [←hh]
  exact conditioned (f ∘ e)

theorem nonneg_entropy [Nonempty Ω] (f : Ω → Y) : 0 ≤ entropy f := by
  apply le_entropy_of_rpow_mul_fibre_le
  intro a
  simp only [Real.rpow_zero,one_mul]
  exact_mod_cast Finset.card_le_univ _

theorem good_entropy {m : ℕ} (h : fit s n) (hn : 0<n) (hsm : s ≤ m) (r : Bits n)
    (hgood : ∀ b : Fin 22, ∀ w : Fin s → B, (∀ k : Fin (s+15),
      ∑ i, (bit (r (shiftIdx n hn i.val (posBlock h (b,k)))):B)*w i=0) → w=0) :
    51 / 20 * ((s:ℝ)+15) - 60 ≤ entropy (fun v => bitsOut n m hn (r,v)) := by
  let D (i : Fin s) (j : Fin n) := (bit (r (shiftIdx n hn i.val j)):Z)
  let π (y : Fin m → ℤ) (i : Fin s) := (y (Fin.castLE hsm i) : Z)
  have he : π ∘ (fun v => bitsOut n m hn (r,v)) = output D := by
    funext v i
    simp [π,D,output,bitsOut,circ]
  apply le_trans _ (entropy_comp_le _ π)
  rw [he]
  apply fac_entropy _ _ (block_inj h)
  intro b
  exact mod2_to_16 (fun i k => r (shiftIdx n hn i.val (posBlock h (b,k)))) (hgood b)



theorem medium (n : ℕ) (hn : 2 ≤ n) (hl : 99 < Real.log n) (hu : Real.log n ≤ 250) :
    (n:ℝ)/10 ≤ entropy (bitsOut n (rows n) (by omega)) := by
  have hn0 : 0<n := by omega
  have hn' : 30000 ≤ n := by
    by_contra hc
    have h := Real.log_le_log (by positivity : (0:ℝ)<n)
      (show (n:ℝ) ≤ 2^15 by exact_mod_cast (show n ≤ 2^15 by omega))
    rw [Real.log_pow] at h
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    linarith
  let s := n/25
  have hs : 0<s := by unfold s;omega
  have h25 : s*25 ≤ n := Nat.div_mul_le_self n 25
  have h : fit s n := by unfold fit; linarith only [h25,hn']
  have hsm : s ≤ rows n := by
    apply Nat.le_floor
    rw [le_div_iff₀ (by linarith : (0:ℝ)<Real.log n)]
    apply (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg s)).trans
    exact_mod_cast (show s*250 ≤ 10*n by clear_value s;omega)
  obtain ⟨bad,hbad,hgood⟩ := good_blocks h hn0 hs
  let good := (univ : Finset (Bits n)) \ bad
  have hc : 999*(Fintype.card (Bits n):ℝ) ≤ 1000*(good.card:ℝ) := by
    have he := card_sdiff_add_card_eq_card (subset_univ bad)
    rw [card_univ] at he
    have hnB : Fintype.card (Bits n) = 2^n := by simp [Bits,Fintype.card_fun]
    change good.card+bad.card = Fintype.card (Bits n) at he
    exact_mod_cast (show 999*Fintype.card (Bits n) ≤ 1000*good.card by omega)
  let R : ℝ := 51/20*((s:ℝ)+15)-60
  have hr : (n:ℝ)/10 ≤ 999/1000 * R := by
    have hsn : n ≤ 25*s+24 := by unfold s;omega
    have hsn' : (n:ℝ) ≤ 25*s+24 := by exact_mod_cast hsn
    have hn'' : (30000:ℝ) ≤ n := by exact_mod_cast hn'
    unfold R
    linarith
  have hr0 : 0 ≤ R := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  apply le_trans _ (comm_entropy _)
  rw [le_div_iff₀ (by positivity : (0:ℝ)<Fintype.card (Bits n))]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ good)
    (fun _ _ _ => nonneg_entropy _))
  apply le_trans _ (sum_le_sum (s:=good) (f:=fun _ => R)
    (fun r hr' => good_entropy h hn0 hsm r (hgood r (mem_sdiff.mp hr').2)))
  rw [sum_const,nsmul_eq_mul]
  have hp := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (Fintype.card (Bits n)))
  linarith only [hp,mul_le_mul_of_nonneg_right hc hr0]

theorem through250 (n : ℕ) (hn : 2 ≤ n) (hu : Real.log n ≤ 250) :
    (n:ℝ)/10 ≤ entropy (bitsOut n (rows n) (by omega)) := by
  by_cases hl : Real.log n ≤ 99
  · exact small n hn hl
  · exact medium n hn (not_le.mp hl) hu

theorem finish (h : ∀ (n : ℕ) (hn : 2 ≤ n), 250 < Real.log n →
    (2:ℝ)^((n:ℝ)/10) * pairs (bitsOut n (rows n) (by omega)) ≤ (2:ℝ)^(3*n)) :
    type_of% @OMA.S_mo_176987.main := by
  refine ⟨2,fun n hn => ?_⟩
  rcases le_or_gt (Real.log n) 250 with hl|hl
  · exact through250 n hn hl
  · change (n:ℝ)/10 ≤ entropy (bitsOut n (rows n) (by omega))
    apply pairs_entropy
    rw [sizeBits,← pow_mul,← pow_add,show n+n*2=3*n by omega]
    exact h n hn hl


-- Choose the power of two and check the constants for log n > 250.
open Real
theorem log_little {L : ℝ} (h : 250 < L) : log (5*L) ≤ L/10 := by
  have hp : 0 < L := by linarith
  have hs := Real.log_le_sub_one_of_pos (show 0 < L/250 by positivity)
  rw [show 5*L=1250*(L/250) by ring,Real.log_mul (by norm_num) (by positivity)]
  have hh := Real.log_le_log (by norm_num : (0:ℝ)<1250) (by norm_num : (1250:ℝ) ≤ 2^11)
  rw [Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  linarith [log_two_lt_d9]

theorem choose_m (n : ℕ) (hn : 2 ≤ n) (h : 250 < log n) :
    ∃ k : ℕ, 22*2^(k+1) ≤ rows n ∧ 600*2^(k+1) ≤ n ∧
      (n:ℝ) < 5*(2^(k+1):ℕ)*log n := by
  have hp : 0 < log n := by linarith
  have hr : 48 ≤ rows n := by
    have hw := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<n/10)
    rw [Real.log_div (by positivity) (by norm_num)] at hw
    apply Nat.le_floor
    rw [le_div_iff₀ hp]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  let b := rows n/24
  have hb : 2 ≤ b := by unfold b;omega
  have ha := Nat.pow_log_le_self 2 (show b≠0 by omega)
  have hc := Nat.lt_pow_succ_log_self (by decide : 1 < 2) b
  have he : Nat.log 2 b≠0 := by intro e;rw [e] at hc;norm_num at hc;omega
  refine ⟨Nat.log 2 b-1,?_⟩
  rw [Nat.sub_add_cancel (by omega)]
  let m := 2^Nat.log 2 b
  have hm : 24*m ≤ rows n := by
    rw [mul_comm];exact (Nat.le_div_iff_mul_le (by decide : 0<24)).mp ha
  have hu : rows n < 48*m := by
    rw [pow_succ] at hc
    unfold m b at *;omega
  have h1 := (show ((24*m:ℕ):ℝ) ≤ rows n by exact_mod_cast hm).trans
    (Nat.floor_le (by positivity : (0:ℝ) ≤ 10*n/log n))
  rw [le_div_iff₀ hp] at h1
  push_cast at h1
  have h2 := (Nat.floor_lt (by positivity : (0:ℝ) ≤ 10*n/log n)).mp hu
  rw [div_lt_iff₀ hp] at h2
  push_cast at h2
  refine ⟨by omega,?_,?_⟩
  · have h3 : 600*(m:ℝ) ≤ n := by nlinarith [Nat.cast_nonneg (α:=ℝ) m]
    exact_mod_cast h3
  change (n:ℝ) < 5*m*log n
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

theorem numerical (n m : ℕ) (hm : 0 < m) (hl : 250 < log n) (hn : 600*m ≤ n)
    (hu : (n:ℝ)<5*m*log n) :
    (2:ℝ)^((n:ℝ)/10)*((exp (-2)^m)^(n/(24*m))+(exp 18/√m)^m) ≤ 1 := by
  have hp : 0 < n := by omega
  have hh : 0 < log n := by linarith
  have h5 := log_le_log (by positivity : (0:ℝ)<n) hu.le
  rw [show 5*(m:ℝ)*log n=m*(5*log n) by ring,log_mul (by positivity) (by positivity)] at h5
  have hlm : (9/10)*log n ≤ log m := by linarith [log_little hl]
  have hn' : 600*(m:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (exp 18/√m)^m ≤ exp (-3/40*n) := by
    have he : exp 18/√m=exp (18-log m/2) := by
      rw [←log_sqrt (by positivity),Real.exp_sub,Real.exp_log (by positivity)]
    rw [he,←Real.exp_nat_mul,Real.exp_le_exp]
    linarith only [hu,mul_le_mul_of_nonneg_left hlm (Nat.cast_nonneg (α:=ℝ) m),
      mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg (α:=ℝ) m),Nat.cast_nonneg (α:=ℝ) n]
  have h₂ : (exp (-2)^m)^(n/(24*m)) ≤ exp (-3/40*n) := by
    let r := n/(24*m)
    have hw : (n:ℝ) < 24*m*((r:ℝ)+1) := by
      exact_mod_cast Nat.lt_mul_div_succ n (by positivity : 0 < 24*m)
    rw [←Real.exp_nat_mul,←Real.exp_nat_mul,Real.exp_le_exp]
    change (r:ℝ)*((m:ℝ)* -2) ≤ _
    linarith only [hw,hn',Nat.cast_nonneg (α:=ℝ) n]
  apply (mul_le_mul_of_nonneg_left (add_le_add h₂ h₁) (by positivity :
    0 ≤ (2:ℝ)^((n:ℝ)/10))).trans
  rw [←two_mul,Real.rpow_def_of_pos (by norm_num),←Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [Real.log_exp,←Real.exp_add,←Real.exp_add,Real.exp_le_one_iff]
  have he : (600:ℝ) ≤ n := by exact_mod_cast (by omega : 600 ≤ n)
  linarith only [he,Real.log_two_lt_d9,mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le
    (Nat.cast_nonneg (α:=ℝ) n)]

theorem large_n (n : ℕ) (hn : 2 ≤ n) (hl : 250 < log n) :
    (2:ℝ)^((n:ℝ)/10) * pairs (bitsOut n (rows n) (by omega)) ≤ (2:ℝ)^(3*n) := by
  obtain ⟨k,hk,hs,hu⟩ := choose_m n hn hl
  let m := 2^(k+1)
  let r := n/(24*m)
  have hm : 0 < m := by unfold m;positivity
  letI : NeZero m := ⟨hm.ne'⟩
  have he : m=2^k+2^k := by rw [←mul_two,←pow_succ]
  have hfit : 24*m*r ≤ n := by rw [mul_comm];exact Nat.div_mul_le_self _ _
  let f := bitsOut n (rows n) (by omega)
  have hb := Osc.pair_bound hfit (by omega) (k+1) rfl he (sec f)
    (fun v x z hx => Osc.proj_eq (by omega) hk v x z hx)
  apply (mul_le_mul_of_nonneg_left hb (by positivity :
    (0:ℝ) ≤ 2^((n:ℝ)/10))).trans
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (numerical n m hm hl hs hu)
end Circulant

theorem OMA.solution : type_of% @OMA.S_mo_176987.main := by
  exact Circulant.finish Circulant.large_n
