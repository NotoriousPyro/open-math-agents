import OMAReductions.R_arxiv_2204_11472_R1

-- Credit: @longvvy

/-!
Scale to total mass twice the volume of the unit ball. For a spectral parameter
L > d + 2, construct a positive three-dimensional space for Q = L * mass - energy.
The first test is a large cutoff b. For each test u orthogonal to b under Q,
fold the linear coordinates so that Q(u, b * coordinate) vanishes in every
direction. Subtracting multiples of b then enforces orthogonality to b as well.
A two-ball moment estimate gives positivity in at least one coordinate.
Applying this construction first to zero and then to the resulting test suffices.
-/

open MeasureTheory Filter Metric OMA.S_arxiv_2204_11472
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
namespace FoldTest
variable {d : ℕ}

-- Rationalization includes both limiting linear maps at finite parameter values.
private def rad (a t r : ℝ) := √((t + (1-t^2)*r)^2 + ((1-t^2)*a)^2)

private def curve (a t r : ℝ) :=
  (2*t + (1-t^2)*r)*r / (rad a t r + rad a t 0)

private lemma radpos {a : ℝ} (ha : 0 < a) (t r : ℝ) :
    0 < (t + (1-t^2)*r)^2 + ((1-t^2)*a)^2 := by
  by_cases h : 1-t^2 = 0
  · rw [h]; nlinarith
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero h ha.ne'))

private lemma curveSmooth {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => curve a p.1 p.2) := by
  have hr : ContDiff ℝ ∞ (fun p : ℝ × ℝ => rad a p.1 p.2) :=
    ContDiff.sqrt (by fun_prop) (fun p => (radpos ha p.1 p.2).ne')
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => rad a p.1 0) :=
    ContDiff.sqrt (by fun_prop) (fun p => (radpos ha p.1 0).ne')
  unfold curve
  exact ContDiff.div (by fun_prop) (hr.add hs) fun p =>
    (add_pos (Real.sqrt_pos.mpr (radpos ha _ _)) (Real.sqrt_pos.mpr (radpos ha _ _))).ne'

private lemma curveEq {a t : ℝ} (ha : 0 < a) (ht : 0 < 1-t^2) (r : ℝ) :
    curve a t r = √((r+t/(1-t^2))^2+a^2) - rad a t 0 / (1-t^2) := by
  have h : (1-t^2)*curve a t r = rad a t r - rad a t 0 := by
    unfold curve rad
    rw [← mul_div_assoc, div_eq_iff (add_pos (Real.sqrt_pos.mpr (radpos ha t r))
      (Real.sqrt_pos.mpr (radpos ha t 0))).ne', mul_comm (_ - _) (_ + _), ← sq_sub_sq]
    rw [Real.sq_sqrt (radpos ha _ _).le, Real.sq_sqrt (radpos ha _ _).le]
    ring
  have hr : rad a t r = (1-t^2)*√((r+t/(1-t^2))^2+a^2) := by
    unfold rad
    conv => rhs; lhs; rw [← Real.sqrt_sq ht.le]
    rw [← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    field_simp
    ring
  apply mul_left_cancel₀ ht.ne'
  rw [h, hr, mul_sub, mul_div_cancel₀ _ ht.ne']

private lemma curveEnd (r : ℝ) (a : ℝ) :
    curve a (-1) r = -r ∧ curve a 1 r = r := by
  norm_num [curve, rad]; ring

private lemma curveLip {a t : ℝ} (ha : 0 < a) (ht : t ∈ Set.Icc (-1 : ℝ) 1) (r u : ℝ) :
    (curve a t r - curve a t u)^2 ≤ (r-u)^2 := by
  rcases ht.1.eq_or_lt with h|h
  · rw [← h, (curveEnd _ _).1, (curveEnd _ _).1]; exact le_of_eq (by ring)
  rcases ht.2.eq_or_lt with k|k
  · rw [k, (curveEnd _ _).2, (curveEnd _ _).2]
  have hp : 0 < 1-t^2 := by nlinarith
  rw [curveEq ha hp, curveEq ha hp, sub_sub_sub_cancel_right]
  generalize t/(1-t^2) = b
  have H : ∀ x : ℝ, |x| ≤ √(x^2+a^2) := fun x => by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg a])
  have g' : (r+b)*(u+b)+a^2 ≤ √((r+b)^2+a^2)*√((u+b)^2+a^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (a*(r-u))]
  nlinarith [Real.sq_sqrt (show 0 ≤ (r+b)^2+a^2 by positivity),
    Real.sq_sqrt (show 0 ≤ (u+b)^2+a^2 by positivity)]

private def fold (a t : ℝ) (n x : Space d) :=
  x + (curve a t ⟪n,x⟫ - ⟪n,x⟫) • n

private lemma shiftSq (x n : Space d) (hn : ‖n‖ = 1) (c : ℝ) :
    ‖x + c • n‖^2 = ‖x‖^2 - ⟪n,x⟫^2 + (⟪n,x⟫+c)^2 := by
  rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm x n, norm_smul, hn,
    Real.norm_eq_abs, mul_one, sq_abs]
  ring

private lemma foldLip {a t : ℝ} (ha : 0 < a) (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    {n : Space d} (hn : ‖n‖ = 1) (x y : Space d) :
    ‖fold a t n x - fold a t n y‖ ≤ ‖x-y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  unfold fold
  rw [add_sub_add_comm, ← sub_smul, shiftSq _ _ hn, inner_sub_right]
  linarith only [curveLip ha ht ⟪n,x⟫ ⟪n,y⟫]

private lemma twoCenters {a t : ℝ} (ha : 0 < a) (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    {n : Space d} (hn : ‖n‖ = 1) (z : Space d) :
    ∃ p q : Space d, ∀ x, ‖x-p‖ ≤ ‖fold a t n x-z‖+a ∨ ‖x-q‖ ≤ ‖fold a t n x-z‖+a := by
  have aux (c r : ℝ) (x : Space d) (h : |curve a t ⟪n,x⟫ - (r*⟪n,x⟫+c)| ≤ a)
      (hr : r^2 = 1) :
      ‖x - (z + (r*(⟪n,z⟫-c)-⟪n,z⟫) • n)‖ ≤ ‖fold a t n x-z‖+a := by
    let y := x + (r*⟪n,x⟫+c-⟪n,x⟫) • n
    have he : ‖x - (z + (r*(⟪n,z⟫-c)-⟪n,z⟫) • n)‖^2 = ‖y-z‖^2 := by
      dsimp [y]
      rw [← sub_sub, sub_eq_add_neg (x-z), ← neg_smul, shiftSq _ _ hn,
        add_sub_right_comm, shiftSq _ _ hn, inner_sub_right]
      ring_nf
      simp [hr]
    have hle : ‖y-fold a t n x‖ ≤ a := by
      dsimp [y, fold]
      rw [add_sub_add_left_eq_sub, ← sub_smul, sub_sub_sub_cancel_right, norm_smul, hn,
        mul_one, Real.norm_eq_abs, abs_sub_comm]
      exact h
    exact (le_of_sq_le_sq he.le (norm_nonneg _)).trans
      ((norm_sub_le_norm_sub_add_norm_sub y (fold a t n x) z).trans (by linarith))
  suffices ∃ c e : ℝ, ∀ r, |curve a t r - (1*r+c)| ≤ a ∨ |curve a t r - (-1*r+e)| ≤ a by
    obtain ⟨c,e,h⟩ := this
    exact ⟨_, _, fun x => (h ⟪n,x⟫).imp (fun hx => aux c 1 x hx (by norm_num))
      (fun hx => aux e (-1) x hx (by norm_num))⟩
  refine ⟨t/(1-t^2)-rad a t 0/(1-t^2), -t/(1-t^2)-rad a t 0/(1-t^2), fun r => ?_⟩
  rcases ht.1.eq_or_lt with h|h
  · right; rw [← h, (curveEnd _ _).1]; norm_num; exact ha.le
  rcases ht.2.eq_or_lt with k|k
  · left; rw [k, (curveEnd _ _).2]; norm_num; exact ha.le
  rw [curveEq ha (by nlinarith : 0 < 1-t^2)]
  have H (s : ℝ) : |√(s^2+a^2) - (|s|)| ≤ a := by
    have hu : √(s^2+a^2) ≤ |s|+a := by
      rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith [sq_abs s, abs_nonneg s]⟩
    have hl : |s| ≤ √(s^2+a^2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg a])
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  specialize H (r+t/(1-t^2))
  rcases le_total 0 (r+t/(1-t^2)) with h'|h'
  · left; rw [abs_of_nonneg h'] at H; convert H using 2; ring
  · right; rw [abs_of_nonpos h'] at H; convert H using 2; ring

private def nice (u : Space d → ℝ) := ContDiff ℝ ∞ u ∧ HasCompactSupport u

private def integrand (L : ℝ) (u v : Space d → ℝ) (x : Space d) :=
  L * u x * v x - ⟪gradient u x, gradient v x⟫

private def Q (ρ : Space d → ℝ) (L : ℝ) (u v : Space d → ℝ) :=
  ∫ x, ρ x * integrand L u v x

variable {ρ u v w : Space d → ℝ} {L : ℝ}

private lemma gc (hu : ContDiff ℝ ∞ u) : Continuous (gradient u) :=
  (InnerProductSpace.toDual ℝ (Space d)).symm.continuous.comp (hu.continuous_fderiv (by decide))

private lemma gz (hx : x ∉ tsupport u) : gradient u x = 0 := by
  unfold gradient
  rw [fderiv_of_notMem_tsupport ℝ hx, map_zero]

private lemma ig (hi : Integrable ρ) (hu : nice u) (hv : ContDiff ℝ ∞ v) (L : ℝ) :
    Integrable (fun x => ρ x * integrand L u v x) := by
  have hc : Continuous (integrand L u v) :=
    ((continuous_const.mul hu.1.continuous).mul hv.continuous).sub ((gc hu.1).inner (gc hv))
  obtain ⟨C,hC⟩ := hu.2.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine hi.mul_bdd (c := max C 0) hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport u
  · exact (hC x hx).trans (le_max_left _ _)
  simp [integrand, gz hx, image_eq_zero_of_notMem_tsupport hx]

private lemma swapQ (ρ : Space d → ℝ) (L : ℝ) (u v : Space d → ℝ) : Q ρ L u v = Q ρ L v u := by
  unfold Q integrand
  congr 1; ext x; rw [real_inner_comm]; ring

private lemma linQ (hi : Integrable ρ) (hu : nice u)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (a b : ℝ) :
    Q ρ L u (fun x => a*v x+b*w x) = a*Q ρ L u v + b*Q ρ L u w := by
  unfold Q
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((ig hi hu hv L).const_mul a) ((ig hi hu hw L).const_mul b)]
  congr 1; ext x
  have h := (((hv.differentiable (by decide) x).hasFDerivAt.const_mul a).add
    ((hw.differentiable (by decide) x).hasFDerivAt.const_mul b)).fderiv
  unfold integrand gradient
  simp only [Pi.add_def] at h
  rw [h]
  simp [map_add, map_smul, inner_add_right]
  ring

private lemma contQ (hi : Integrable ρ) (hu : nice u)
    {F : ℝ → Space d → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry F)) (L : ℝ) :
    ContinuousOn (fun t => Q ρ L u (F t)) (Set.Icc (-1) 1) := by
  have hf' : Continuous (fun p : ℝ × Space d => fderiv ℝ (F p.1) p.2) := by
    have h : ContDiff ℝ ∞ (Function.uncurry (fun p : ℝ × Space d => F p.1)) :=
      hf.comp ((contDiff_fst.fst).prodMk contDiff_snd)
    exact (h.fderiv (n := 0) contDiff_snd (by decide)).continuous
  have hg : Continuous (fun p : ℝ × Space d => gradient (F p.1) p.2) :=
    (InnerProductSpace.toDual ℝ (Space d)).symm.continuous.comp hf'
  have hc : Continuous (fun p : ℝ × Space d => integrand L u (F p.1) p.2) :=
    ((continuous_const.mul (hu.1.continuous.comp continuous_snd)).mul hf.continuous).sub
      (((gc hu.1).comp continuous_snd).inner hg)
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hu.2.isCompact).exists_bound_of_continuousOn hc.continuousOn
  refine continuousOn_of_dominated (F := fun t x => ρ x * integrand L u (F t) x)
    (fun t _ => hi.aestronglyMeasurable.mul
      (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_ (hi.norm.mul_const (max C 0)) ?_
  · intro t ht
    filter_upwards with x
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    by_cases hx : x ∈ tsupport u
    · exact (hC (t,x) ⟨ht,hx⟩).trans (le_max_left _ _)
    simp [integrand, gz hx, image_eq_zero_of_notMem_tsupport hx]
  · filter_upwards with x
    exact (continuous_const.mul (hc.comp (continuous_id.prodMk continuous_const))).continuousOn

private lemma coord (j : Fin d) : ContDiff ℝ ∞ (fun x : Space d => x j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

private lemma foldCD {a : ℝ} (ha : 0 < a) (t : ℝ) (n : Space d) (j : Fin d) :
    ContDiff ℝ ∞ (fun x => fold a t n x j) := by
  have hc : ContDiff ℝ ∞ (fun x : Space d => curve a t ⟪n,x⟫) :=
    (curveSmooth ha).comp (contDiff_const.prodMk (innerSL ℝ n).contDiff)
  exact (coord j).comp (contDiff_id.add ((hc.sub (innerSL ℝ n).contDiff).smul contDiff_const))

-- The vector A of cross terms determines the normal. Only the normal
-- coordinate needs adjustment, and its pairing varies from -‖A‖ to ‖A‖.
private lemma balance (hd : 2 ≤ d) (hi : Integrable ρ) (hu : nice u) (hb : nice v)
    {a : ℝ} (ha : 0 < a) (L : ℝ) :
    ∃ n : Space d, ‖n‖ = 1 ∧ ∃ t ∈ Set.Icc (-1 : ℝ) 1, ∀ j : Fin d,
      Q ρ L u (fun x => v x * fold a t n x j) = 0 := by
  let A : Space d := WithLp.toLp 2 (fun j => Q ρ L u (fun x => v x * x j))
  obtain ⟨n, hn, he⟩ : ∃ n : Space d, ‖n‖ = 1 ∧ A = ‖A‖ • n := by
    by_cases h : A = 0
    · exact ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp, by simp [h]⟩
    exact ⟨‖A‖⁻¹ • A, by simp [norm_smul, h], (smul_inv_smul₀ (norm_ne_zero_iff.mpr h) A).symm⟩
  have hnA (j : Fin d) : Q ρ L u (fun x => v x * x j) = ‖A‖ * n j :=
    congrArg (fun y : Space d => y j) he
  let R := fun x : Space d => ⟪n,x⟫
  have hr : ContDiff ℝ ∞ R := (innerSL ℝ n).contDiff
  have dot : Q ρ L u (fun x => v x * R x) = ‖A‖ := by
    let g := fun (i : Fin d) (x : Space d) => v x * x i
    have hg (i) : ContDiff ℝ ∞ (g i) := hb.1.mul (coord i)
    have hsum (s : Finset (Fin d)) :
        Q ρ L u (fun x => ∑ i ∈ s, n i * g i x) = ∑ i ∈ s, n i * A i := by
      induction s using Finset.induction_on with
      | empty =>
        have h := linQ (L := L) hi hu hr hr 0 0
        simpa using h
      | @insert i s h ih =>
        simp only [Finset.sum_insert h]
        have hs : ContDiff ℝ ∞ (fun x => ∑ j ∈ s, n j * g j x) :=
          ContDiff.sum fun j _ => contDiff_const.mul (hg j)
        simpa only [one_mul, ih] using (linQ (L := L) hi hu (hg i) hs (n i) 1)
    have heq : (fun x => v x * R x) = fun x => ∑ i, n i * g i x := by
      ext x
      simp only [R, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum, g]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [heq, hsum]
    calc ∑ i, n i * A i = ⟪A,n⟫ := by simp [PiLp.inner_apply, RCLike.inner_apply]
      _ = ‖A‖ := by conv => lhs; rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
  let F (t : ℝ) (x : Space d) := v x * curve a t (R x)
  have hf : ContDiff ℝ ∞ (Function.uncurry F) :=
    (hb.1.comp contDiff_snd).mul ((curveSmooth ha).comp (contDiff_fst.prodMk (hr.comp contDiff_snd)))
  have h1 : Q ρ L u (F 1) = ‖A‖ := by
    simpa only [F, show ∀ r, curve a 1 r = r from fun r => (curveEnd r a).2] using dot
  have h0 : Q ρ L u (F (-1)) = -‖A‖ := by
    have hh := linQ (L := L) hi hu (hb.1.mul hr) hr (-1) 0
    simp only [dot, neg_one_mul, zero_mul, add_zero] at hh
    simpa only [F, show ∀ r, curve a (-1) r = -r from fun r => (curveEnd r a).1, mul_neg] using hh
  obtain ⟨t,ht,htQ⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) (contQ hi hu hf L)
    (show (0 : ℝ) ∈ Set.Icc (Q ρ L u (F (-1))) (Q ρ L u (F 1)) by
      rw [h0,h1]; exact ⟨neg_nonpos.mpr (norm_nonneg _), norm_nonneg _⟩)
  refine ⟨n,hn,t,ht,fun j => ?_⟩
  have hf' : ContDiff ℝ ∞ (F t) := hf.comp (contDiff_const.prodMk contDiff_id)
  let G := fun x => 1*F t x + (-1)*(v x * R x)
  have hg : ContDiff ℝ ∞ G := (contDiff_const.mul hf').add (contDiff_const.mul (hb.1.mul hr))
  have eq : (fun x => v x * fold a t n x j) = fun x => 1*(v x * x j) + n j * G x := by
    ext x; simp [fold,G,F,R]; ring
  rw [eq, linQ hi hu (hb.1.mul (coord j)) hg, hnA]
  change Q ρ L u (F t) = 0 at htQ
  unfold G
  rw [linQ hi hu hf' (hb.1.mul hr), dot, htQ]
  ring

-- Volume, dimension and scaling computations adapted from the reduction.
private lemma volume_unitBall_toReal_eq {d : ℕ} (hd : 1 ≤ d) :
    (volume (Metric.ball (0 : Space d) 1)).toReal =
      √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal]
  positivity

private lemma volume_unitBall_toReal_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < (volume (Metric.ball (0 : Space d) 1)).toReal := by
  rw [volume_unitBall_toReal_eq hd]
  positivity

private lemma volume_ball_toReal {d : ℕ} (hd : 1 ≤ d) (x : Space d) {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.ball x r)).toReal =
      r ^ d * (volume (Metric.ball (0 : Space d) 1)).toReal := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  rw [volume_unitBall_toReal_eq hd, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal]
  positivity

private lemma gamma_polya_pow_bound :
    ∀ d : ℕ, 2 ≤ d → ((d + 2 : ℝ) / 4) ^ d ≤ Real.Gamma ((d : ℝ) / 2 + 1) ^ 4 := by
  intro d hd
  induction d using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 => omega
    | 1 => omega
    | 2 =>
      norm_num [Real.Gamma_nat_eq_factorial]
    | 3 =>
      have hG : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * √Real.pi := by
        rw [Real.Gamma_add_one (by norm_num)]
        have h2 : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
        rw [h2, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
        ring
      push_cast
      rw [hG]
      have hsq : (√Real.pi) ^ 4 = Real.pi ^ 2 := by
        calc (√Real.pi) ^ 4 = ((√Real.pi) ^ 2) ^ 2 := by ring
          _ = Real.pi ^ 2 := by rw [Real.sq_sqrt Real.pi_pos.le]
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hpow : (3 / 4 * √Real.pi) ^ 4 = (81 / 256 : ℝ) * Real.pi ^ 2 := by
        calc (3 / 4 * √Real.pi) ^ 4 = (3 / 4 : ℝ) ^ 4 * (√Real.pi) ^ 4 := by ring
          _ = (81 / 256 : ℝ) * Real.pi ^ 2 := by rw [hsq]; norm_num
      rw [hpow]
      nlinarith
    | 4 =>
      have hG : Real.Gamma ((4 : ℝ) / 2 + 1) = 2 := by
        have h : ((4 : ℝ) / 2 + 1) = ((2 : ℕ) : ℝ) + 1 := by norm_num
        rw [h, Real.Gamma_nat_eq_factorial]
        norm_num
      push_cast
      rw [hG]
      norm_num
    | m' + 5 =>
      set m : ℕ := m' + 3
      have hm_eq : m' + 5 = m + 2 := by omega
      rw [hm_eq]
      have hih := ih m (by omega) (by omega)
      have hG : Real.Gamma (((m + 2 : ℕ) : ℝ) / 2 + 1) =
          ((m : ℝ) / 2 + 1) * Real.Gamma ((m : ℝ) / 2 + 1) := by
        have harg : (((m + 2 : ℕ) : ℝ) / 2 + 1) = ((m : ℝ) / 2 + 1) + 1 := by
          push_cast; ring
        rw [harg, Real.Gamma_add_one (by positivity)]
      rw [hG, mul_pow]
      have hx : (5 : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast (show 5 ≤ m + 2 by omega)
      have hstep1 : (((m + 2 : ℕ) : ℝ) + 2) / 4 =
          ((m : ℝ) + 2) / 4 * (1 + 2 / ((m : ℝ) + 2)) := by
        push_cast; field_simp
      have hpow_split : ((((m + 2 : ℕ) : ℝ) + 2) / 4) ^ (m + 2) =
          (((m : ℝ) + 2) / 4) ^ m * (1 + 2 / ((m : ℝ) + 2)) ^ m *
            (((m : ℝ) + 4) / 4) ^ 2 := by
        rw [pow_add]
        have h1 : ((((m + 2 : ℕ) : ℝ) + 2) / 4) ^ m =
            (((m : ℝ) + 2) / 4) ^ m * (1 + 2 / ((m : ℝ) + 2)) ^ m := by
          rw [hstep1, mul_pow]
        have h2 : ((((m + 2 : ℕ) : ℝ) + 2) / 4) ^ 2 = (((m : ℝ) + 4) / 4) ^ 2 := by
          congr 1; push_cast; ring
        rw [h1, h2]
      rw [hpow_split]
      have hexp_le : (1 + 2 / ((m : ℝ) + 2)) ^ m ≤ Real.exp 2 := by
        have h1 : 1 + 2 / ((m : ℝ) + 2) ≤ Real.exp (2 / ((m : ℝ) + 2)) := by
          linarith [Real.add_one_le_exp (2 / ((m : ℝ) + 2))]
        calc (1 + 2 / ((m : ℝ) + 2)) ^ m
            ≤ (Real.exp (2 / ((m : ℝ) + 2))) ^ m :=
              pow_le_pow_left₀ (by positivity) h1 m
          _ = Real.exp ((m : ℝ) * (2 / ((m : ℝ) + 2))) := by
              rw [← Real.exp_nat_mul]
          _ ≤ Real.exp 2 := by
              apply Real.exp_le_exp.mpr
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]
              linarith
      have hexp2 : Real.exp 2 < 8 := by
        have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        rw [he2]
        nlinarith [Real.exp_pos 1]
      have hfactor : (1 + 2 / ((m : ℝ) + 2)) ^ m * (((m : ℝ) + 4) / 4) ^ 2 ≤
          ((m : ℝ) / 2 + 1) ^ 4 := by
        have h1 : (1 + 2 / ((m : ℝ) + 2)) ^ m * (((m : ℝ) + 4) / 4) ^ 2 ≤
            8 * (((m : ℝ) + 4) / 4) ^ 2 :=
          mul_le_mul_of_nonneg_right (hexp_le.trans hexp2.le) (by positivity)
        have h2 : 8 * (((m : ℝ) + 4) / 4) ^ 2 ≤ ((m : ℝ) / 2 + 1) ^ 4 := by
          have hlin : (m : ℝ) + 4 ≤ 7 / 5 * ((m : ℝ) + 2) := by linarith
          have hsq : ((m : ℝ) + 4) ^ 2 ≤ (49 / 25 : ℝ) * ((m : ℝ) + 2) ^ 2 := by nlinarith
          have hq : 25 * ((m : ℝ) + 2) ^ 2 ≤ ((m : ℝ) + 2) ^ 4 := by nlinarith
          nlinarith
        exact h1.trans h2
      calc (((m : ℝ) + 2) / 4) ^ m * (1 + 2 / ((m : ℝ) + 2)) ^ m * (((m : ℝ) + 4) / 4) ^ 2
          = (((m : ℝ) + 2) / 4) ^ m *
              ((1 + 2 / ((m : ℝ) + 2)) ^ m * (((m : ℝ) + 4) / 4) ^ 2) := by ring
        _ ≤ Real.Gamma ((m : ℝ) / 2 + 1) ^ 4 * ((m : ℝ) / 2 + 1) ^ 4 :=
            mul_le_mul hih hfactor (by positivity) (by positivity)
        _ = ((m : ℝ) / 2 + 1) ^ 4 * Real.Gamma ((m : ℝ) / 2 + 1) ^ 4 := by ring

private lemma dim_add_two_le_polyaBound_unitBall {d : ℕ} (hd : 2 ≤ d)
    {ρ : Space d → ℝ}
    (hmass : (∫ x, ρ x) = 2 * (volume (Metric.ball (0 : Space d) 1)).toReal) :
    (d : ℝ) + 2 ≤ polyaBound ρ 2 := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set volB := (volume (Metric.ball (0 : Space d) 1)).toReal
  have hvolB_pos : 0 < volB := volume_unitBall_toReal_pos hd1
  have hvolB_eq : volB = √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := volume_unitBall_toReal_eq hd1
  have hG_pos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hpolya_def : polyaBound ρ 2 = 4 * Real.pi ^ 2 * (1 / (volB * volB)) ^ (2 / (d : ℝ)) := by
    unfold polyaBound
    dsimp only
    rw [Nat.cast_ofNat, hmass]
    change 4 * Real.pi ^ 2 * ((2 : ℝ) / (volB * (2 * volB))) ^ (2 / (d : ℝ)) = _
    rw [show (2 : ℝ) / (volB * (2 * volB)) = 1 / (volB * volB) by field_simp]
  rw [hpolya_def]
  have hpow : (1 / (volB * volB)) ^ (2 / (d : ℝ)) =
      Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) / Real.pi ^ 2 := by
    have hbase : 1 / (volB * volB) =
        Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 / Real.pi ^ d := by
      rw [hvolB_eq]
      have hsq : (√Real.pi ^ d) ^ 2 = Real.pi ^ d := by
        rw [sq, ← mul_pow, Real.mul_self_sqrt Real.pi_pos.le]
      field_simp
      exact hsq.symm
    rw [hbase, Real.div_rpow (by positivity) (by positivity)]
    have hnum : (Real.Gamma ((d : ℝ) / 2 + 1) ^ 2) ^ (2 / (d : ℝ)) =
        Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hG_pos.le]
      congr 1; push_cast; ring
    have hden : (Real.pi ^ d) ^ (2 / (d : ℝ)) = Real.pi ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
      have hmul : (d : ℝ) * (2 / (d : ℝ)) = 2 := by field_simp
      rw [hmul, Real.rpow_two]
    rw [hnum, hden]
  rw [hpow]
  have hcancel : 4 * Real.pi ^ 2 * (Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) / Real.pi ^ 2) =
      4 * Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) := by
    have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
    field_simp
  rw [hcancel]
  have hmain := gamma_polya_pow_bound d hd
  have h1 : (((d + 2 : ℝ) / 4) ^ d) ^ (1 / (d : ℝ)) ≤
      (Real.Gamma ((d : ℝ) / 2 + 1) ^ 4) ^ (1 / (d : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hmain (by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hd_pos.ne', Real.rpow_one] at h1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hG_pos.le] at h1
  have h4 : ((4 : ℕ) : ℝ) * (1 / (d : ℝ)) = 4 / (d : ℝ) := by push_cast; ring
  rw [h4] at h1
  linarith

private lemma scale_reduction {d : ℕ} (hd : 1 ≤ d)
    {ρ : Space d → ℝ}
    (hInt : Integrable ρ) (hRange : ∀ᵐ x ∂volume, 0 ≤ ρ x ∧ ρ x ≤ 1)
    (hPos : 0 < ∫ x, ρ x)
    {targetMass : ℝ} (htarget : 0 < targetMass)
    {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hscaled : ∀ (σ : Space d → ℝ), Integrable σ → (∀ᵐ x ∂volume, 0 ≤ σ x ∧ σ x ≤ 1) →
      (∫ x, σ x) = targetMass → ∀ (δ : ℝ), 0 < δ →
        ∃ g : Fin (k + 1) → Space d → ℝ,
          (∀ i, ContDiff ℝ ∞ (g i) ∧ HasCompactSupport (g i)) ∧
          ∀ c : Fin (k + 1) → ℝ, c ≠ 0 →
            let v := fun x => ∑ i, c i * g i x
            0 < mass σ v ∧ energy σ v ≤ (polyaBound σ k + δ) * mass σ v) :
    ∃ f : Fin (k + 1) → Space d → ℝ,
      (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) ∧
      ∀ c : Fin (k + 1) → ℝ, c ≠ 0 →
        let u := fun x => ∑ i, c i * f i x
        0 < mass ρ u ∧ energy ρ u ≤ (polyaBound ρ k + ε) * mass ρ u := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set M := ∫ x, ρ x
  set r : ℝ := (M / targetMass) ^ (1 / (d : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hPos htarget) _
  have hr_pow : r ^ d = M / targetMass := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hPos htarget).le,
      one_div_mul_cancel hd_pos.ne', Real.rpow_one]
  set σ : Space d → ℝ := fun y => ρ (r • y)
  have hfinrank : Module.finrank ℝ (Space d) = d := by
    simp [Space, finrank_euclideanSpace, Fintype.card_fin]
  have hσ_int : Integrable σ := hInt.comp_smul hr_pos.ne'
  have hσ_range : ∀ᵐ y ∂volume, 0 ≤ σ y ∧ σ y ≤ 1 := by
    have hsmul : Measure.QuasiMeasurePreserving (fun y : Space d => r • y) volume volume :=
      Measure.quasiMeasurePreserving_smul volume hr_pos.ne'
    exact hsmul.ae hRange
  have hσ_mass : (∫ y, σ y) = targetMass := by
    change (∫ y, ρ (r • y)) = targetMass
    rw [Measure.integral_comp_smul, hfinrank, smul_eq_mul,
      abs_of_pos (inv_pos.mpr (pow_pos hr_pos d)), hr_pow]
    have hM : M ≠ 0 := hPos.ne'
    have ht : targetMass ≠ 0 := htarget.ne'
    change (M / targetMass)⁻¹ * M = targetMass
    field_simp
  have hpolya_scale : polyaBound σ k = r ^ 2 * polyaBound ρ k := by
    set volB := (volume (Metric.ball (0 : Space d) 1)).toReal
    have hvolB_pos : 0 < volB := volume_unitBall_toReal_pos hd
    have hdef1 : polyaBound σ k = 4 * Real.pi ^ 2 * ((k : ℝ) / (volB * targetMass)) ^ (2 / (d : ℝ)) := by
      unfold polyaBound; dsimp only; rw [hσ_mass]; rfl
    have hdef2 : polyaBound ρ k = 4 * Real.pi ^ 2 * ((k : ℝ) / (volB * M)) ^ (2 / (d : ℝ)) := rfl
    rw [hdef1, hdef2]
    have hrat : (k : ℝ) / (volB * targetMass) = r ^ d * ((k : ℝ) / (volB * M)) := by
      rw [hr_pow]; field_simp
    rw [hrat, Real.mul_rpow (by positivity) (by positivity)]
    have hr2 : (r ^ d) ^ (2 / (d : ℝ)) = r ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]
      have hmul : (d : ℝ) * (2 / (d : ℝ)) = 2 := by field_simp
      rw [hmul, Real.rpow_two]
    rw [hr2]; ring
  obtain ⟨g, hg_reg, hg_bound⟩ := hscaled σ hσ_int hσ_range hσ_mass (r ^ 2 * ε) (by positivity)
  refine ⟨fun i x => g i (r⁻¹ • x), ?_, ?_⟩
  · intro i
    refine ⟨(hg_reg i).1.comp (contDiff_const_smul r⁻¹), ?_⟩
    exact (hg_reg i).2.comp_homeomorph (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr_pos.ne'))
  · intro c hc
    set v : Space d → ℝ := fun y => ∑ i, c i * g i y
    set u : Space d → ℝ := fun x => ∑ i, c i * g i (r⁻¹ • x)
    have huv : ∀ x, u x = v (r⁻¹ • x) := fun x => rfl
    have hv_cd : ContDiff ℝ ∞ v :=
      ContDiff.sum fun i _ => contDiff_const.mul (hg_reg i).1
    have hmass_eq : mass ρ u = r ^ d * mass σ v := by
      unfold mass
      have hchg : (∫ y, σ y * (v y) ^ 2) = |(r ^ d)⁻¹| * ∫ x, ρ x * (u x) ^ 2 := by
        have hcomp := Measure.integral_comp_smul volume (fun x : Space d => ρ x * (u x) ^ 2) r
        rw [hfinrank, smul_eq_mul] at hcomp
        have heq : (fun y : Space d => σ y * (v y) ^ 2) =
            fun y => (fun x : Space d => ρ x * (u x) ^ 2) (r • y) := by
          ext y; simp only [σ, huv, inv_smul_smul₀ hr_pos.ne']
        rw [heq]; exact hcomp
      rw [abs_of_pos (inv_pos.mpr (pow_pos hr_pos d))] at hchg
      have hrp : r ^ d ≠ 0 := pow_ne_zero d hr_pos.ne'
      calc (∫ x, ρ x * (u x) ^ 2)
          = r ^ d * ((r ^ d)⁻¹ * ∫ x, ρ x * (u x) ^ 2) := by field_simp
        _ = r ^ d * ∫ y, σ y * (v y) ^ 2 := by rw [← hchg]
    have henergy_eq : energy ρ u = r ^ d * (r⁻¹ ^ 2 * energy σ v) := by
      unfold energy
      have hfderiv_u : ∀ x, fderiv ℝ u x = r⁻¹ • fderiv ℝ v (r⁻¹ • x) := by
        intro x
        have h1 : HasFDerivAt v (fderiv ℝ v (r⁻¹ • x)) (r⁻¹ • x) :=
          (hv_cd.differentiable (by decide) _).hasFDerivAt
        have h2 : HasFDerivAt (fun z : Space d => r⁻¹ • z)
            (r⁻¹ • ContinuousLinearMap.id ℝ (Space d)) x :=
          (r⁻¹ • ContinuousLinearMap.id ℝ (Space d)).hasFDerivAt
        have hcomp := h1.comp x h2
        have heq_fn : (v ∘ fun z : Space d => r⁻¹ • z) = u := by
          ext z; exact (huv z).symm
        rw [heq_fn] at hcomp
        rw [hcomp.fderiv]
        ext w; simp
      have hnorm_u : ∀ x, ‖fderiv ℝ u x‖ ^ 2 = r⁻¹ ^ 2 * ‖fderiv ℝ v (r⁻¹ • x)‖ ^ 2 := by
        intro x
        rw [hfderiv_u x, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), mul_pow]
      have hchg : (∫ y, σ y * ‖fderiv ℝ v y‖ ^ 2) =
          |(r ^ d)⁻¹| * ∫ x, ρ x * ‖fderiv ℝ v (r⁻¹ • x)‖ ^ 2 := by
        have hcomp := Measure.integral_comp_smul volume
          (fun x : Space d => ρ x * ‖fderiv ℝ v (r⁻¹ • x)‖ ^ 2) r
        rw [hfinrank, smul_eq_mul] at hcomp
        have heq : (fun y : Space d => σ y * ‖fderiv ℝ v y‖ ^ 2) =
            fun y => (fun x : Space d => ρ x * ‖fderiv ℝ v (r⁻¹ • x)‖ ^ 2) (r • y) := by
          ext y; simp only [σ, inv_smul_smul₀ hr_pos.ne']
        rw [heq]; exact hcomp
      rw [abs_of_pos (inv_pos.mpr (pow_pos hr_pos d))] at hchg
      have hrp : r ^ d ≠ 0 := pow_ne_zero d hr_pos.ne'
      calc (∫ x, ρ x * ‖fderiv ℝ u x‖ ^ 2)
          = ∫ x, r⁻¹ ^ 2 * (ρ x * ‖fderiv ℝ v (r⁻¹ • x)‖ ^ 2) := by
            congr 1; ext x; rw [hnorm_u x]; ring
        _ = r⁻¹ ^ 2 * ∫ x, ρ x * ‖fderiv ℝ v (r⁻¹ • x)‖ ^ 2 := integral_const_mul _ _
        _ = r ^ d * (r⁻¹ ^ 2 * ((r ^ d)⁻¹ * ∫ x, ρ x * ‖fderiv ℝ v (r⁻¹ • x)‖ ^ 2)) := by
            field_simp
        _ = r ^ d * (r⁻¹ ^ 2 * ∫ y, σ y * ‖fderiv ℝ v y‖ ^ 2) := by rw [← hchg]
    have ⟨hv_pos, hv_le⟩ := hg_bound c hc
    refine ⟨?_, ?_⟩
    · rw [hmass_eq]; positivity
    · rw [henergy_eq, hmass_eq]
      rw [hpolya_scale] at hv_le
      have hmul : r⁻¹ ^ 2 * energy σ v ≤ (polyaBound ρ k + ε) * mass σ v := by
        calc r⁻¹ ^ 2 * energy σ v
            ≤ r⁻¹ ^ 2 * ((r ^ 2 * polyaBound ρ k + r ^ 2 * ε) * mass σ v) := by gcongr
          _ = (polyaBound ρ k + ε) * mass σ v := by
              have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
              field_simp
      calc r ^ d * (r⁻¹ ^ 2 * energy σ v)
          ≤ r ^ d * ((polyaBound ρ k + ε) * mass σ v) := by gcongr
        _ = (polyaBound ρ k + ε) * (r ^ d * mass σ v) := by ring

private lemma integral_norm_sq_unitBall {d : ℕ} (hd : 1 ≤ d) :
    (∫ x in Metric.ball (0 : Space d) 1, ‖x‖ ^ 2) =
      ((d : ℝ) / ((d : ℝ) + 2)) * (volume (Metric.ball (0 : Space d) 1)).toReal := by
  set B : Set (Space d) := Metric.ball (0 : Space d) 1
  set volB := (volume B).toReal
  have hvolB_pos : 0 < volB := volume_unitBall_toReal_pos hd
  have hB_fin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hnn : 0 ≤ᵐ[volume.restrict B] (fun x : Space d => ‖x‖ ^ 2) :=
    Filter.Eventually.of_forall fun x => sq_nonneg _
  have hmeas_nsq : Measurable (fun x : Space d => ‖x‖ ^ 2) :=
    (continuous_norm.pow 2).measurable
  have hint_eq : (∫ x in B, ‖x‖ ^ 2) =
      (∫⁻ x in B, ENNReal.ofReal (‖x‖ ^ 2)).toReal :=
    integral_eq_lintegral_of_nonneg_ae hnn hmeas_nsq.aestronglyMeasurable
  rw [hint_eq, lintegral_eq_lintegral_meas_le (volume.restrict B) hnn hmeas_nsq.aemeasurable]
  have hmeas_t : ∀ t : ℝ, 0 < t →
      (volume.restrict B) {x : Space d | t ≤ ‖x‖ ^ 2} =
        if t < 1 then ENNReal.ofReal (volB * (1 - t ^ ((d : ℝ) / 2))) else 0 := by
    intro t ht
    rw [Measure.restrict_apply (measurableSet_le measurable_const hmeas_nsq)]
    by_cases ht1 : t < 1
    · rw [if_pos ht1]
      have hset : {x : Space d | t ≤ ‖x‖ ^ 2} ∩ B = B \ Metric.ball (0 : Space d) (√t) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, B, Metric.mem_ball,
          dist_zero_right, Set.mem_sdiff, not_lt]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h2, Real.sqrt_le_iff.mpr ⟨norm_nonneg x, h1⟩⟩
        · rintro ⟨h1, h2⟩
          exact ⟨(Real.sqrt_le_iff.mp h2).2, h1⟩
      rw [hset]
      have hsqrt_lt : √t < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using ht1)
      have hsub : Metric.ball (0 : Space d) (√t) ⊆ B :=
        Metric.ball_subset_ball hsqrt_lt.le
      have hb_eq : volume (Metric.ball (0 : Space d) (√t)) =
          ENNReal.ofReal ((√t) ^ d * volB) := by
        rw [← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
          volume_ball_toReal hd 0 (Real.sqrt_nonneg t)]
      have hpow_rt : (√t) ^ d = t ^ ((d : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
        congr 1; ring
      rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne]
      rw [← ENNReal.ofReal_toReal hB_fin, hb_eq, hpow_rt,
        ← ENNReal.ofReal_sub _ (by positivity)]
      congr 1; ring
    · rw [if_neg ht1]
      have hempty : {x : Space d | t ≤ ‖x‖ ^ 2} ∩ B = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, B, Metric.mem_ball, dist_zero_right,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
        linarith
      rw [hempty, measure_empty]
  have hlint : (∫⁻ t in Set.Ioi (0 : ℝ), (volume.restrict B) {x : Space d | t ≤ ‖x‖ ^ 2}) =
      ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (volB * (1 - t ^ ((d : ℝ) / 2))) := by
    have hsplit : (∫⁻ t in Set.Ioi (0 : ℝ), (volume.restrict B) {x : Space d | t ≤ ‖x‖ ^ 2}) =
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (volB * (1 - t ^ ((d : ℝ) / 2))) := by
      have h1 : ∫⁻ t in Set.Ioi (0 : ℝ), (volume.restrict B) {x : Space d | t ≤ ‖x‖ ^ 2} =
          ∫⁻ t in Set.Ioi (0 : ℝ),
            Set.indicator (Set.Ioo 0 1)
              (fun t => ENNReal.ofReal (volB * (1 - t ^ ((d : ℝ) / 2)))) t := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [hmeas_t t ht]
        by_cases ht1 : t < 1
        · rw [if_pos ht1, Set.indicator_of_mem (show t ∈ Set.Ioo (0 : ℝ) 1 from ⟨ht, ht1⟩)]
        · rw [if_neg ht1, Set.indicator_of_notMem (fun h => ht1 h.2)]
      rw [h1, lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_self_of_subset_left Set.Ioo_subset_Ioi_self]
    rw [hsplit, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [hlint]
  have hcont_g : ContinuousOn (fun t : ℝ => volB * (1 - t ^ ((d : ℝ) / 2))) (Set.Icc 0 1) := by
    refine continuousOn_const.mul (continuousOn_const.sub ?_)
    exact ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr (by positivity)
  have hnn_g : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ volB * (1 - t ^ ((d : ℝ) / 2)) := by
    intro t ht
    have hle : t ^ ((d : ℝ) / 2) ≤ 1 := Real.rpow_le_one ht.1.le ht.2 (by positivity)
    exact mul_nonneg hvolB_pos.le (sub_nonneg.mpr hle)
  have hint_g : IntegrableOn (fun t : ℝ => volB * (1 - t ^ ((d : ℝ) / 2))) (Set.Ioc 0 1) volume :=
    (hcont_g.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint_g (ae_restrict_of_forall_mem measurableSet_Ioc hnn_g),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc hnn_g)]
  have hd_half_gt : (-1 : ℝ) < (d : ℝ) / 2 := by
    have : (0 : ℝ) < (d : ℝ) / 2 := by positivity
    linarith
  rw [← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    intervalIntegrable_const (intervalIntegral.intervalIntegrable_rpow' hd_half_gt)]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
    integral_rpow (Or.inl hd_half_gt)]
  rw [Real.one_rpow, Real.zero_rpow (by positivity), sub_zero]
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  have hd2' : (d : ℝ) / 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

private def loss (x : Space d) := (ball (0 : Space d) 1).indicator (fun y => 1 - ‖y‖^2) x

private lemma lossNN (x : Space d) : 0 ≤ loss x := by
  unfold loss
  by_cases h : x ∈ ball (0 : Space d) 1
  · rw [Set.indicator_of_mem h]
    rw [mem_ball,dist_zero_right] at h
    nlinarith [norm_nonneg x]
  rw [Set.indicator_of_notMem h]

private lemma lossBound {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) {x : Space d}
    (hx : ‖x‖ ≤ y+a) : 1 - 2*a - loss x ≤ y^2 := by
  by_cases h : 1 ≤ y
  · nlinarith [lossNN x]
  have he : 1 - ‖x‖^2 ≤ loss x := by
    by_cases k : x ∈ ball (0 : Space d) 1
    · exact le_of_eq (Set.indicator_of_mem k (fun y => 1 - ‖y‖^2)).symm
    rw [mem_ball,dist_zero_right,not_lt] at k
    nlinarith [lossNN x]
  by_cases k : 1 ≤ ‖x‖
  · nlinarith [lossNN x, sq_nonneg (1-y)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ ‖x‖+y by positivity),
    mul_nonneg ha.le (show 0 ≤ 2-(‖x‖+y) by linarith)]

private lemma lossInt (hd : 1 ≤ d) (p : Space d) :
    Integrable (fun x => loss (x-p)) ∧ (∫ x, loss (x-p)) =
      (1 - (d : ℝ) / (d+2)) * (volume (ball (0 : Space d) 1)).toReal := by
  have hs : IntegrableOn (fun x : Space d => ‖x‖^2) (ball 0 1) volume :=
    (continuous_norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _) |>.mono_set ball_subset_closedBall
  have hc : IntegrableOn (fun _ : Space d => (1 : ℝ)) (ball 0 1) volume :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  have hl : Integrable (loss (d := d)) := (hc.sub hs).integrable_indicator measurableSet_ball
  constructor
  · exact hl.comp_sub_right p
  rw [integral_sub_right_eq_self]
  change (∫ x, (ball (0 : Space d) 1).indicator (fun y => 1 - ‖y‖^2) x) = _
  rw [integral_indicator measurableSet_ball, integral_sub hc hs, setIntegral_const,
    smul_eq_mul, Measure.real, integral_norm_sq_unitBall hd]
  ring

private lemma ng (u : Space d → ℝ) (x : Space d) :
    ‖gradient u x‖ = ‖fderiv ℝ u x‖ :=
  (InnerProductSpace.toDual ℝ (Space d)).symm.norm_map _

private lemma diag (hi : Integrable ρ) (hu : nice u) (L : ℝ) :
    Q ρ L u u = L * mass ρ u - energy ρ u := by
  have aux (f : Space d → ℝ) (hf : Continuous f) (hs : HasCompactSupport f) :
      Integrable (fun x => ρ x * f x) := by
    obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hf
    exact hi.mul_bdd hf.aestronglyMeasurable (Eventually.of_forall hC)
  have hm := aux _ (hu.1.continuous.mul hu.1.continuous) (hu.2.mul_right (f' := u))
  have hc := (hu.1.continuous_fderiv (by decide)).norm
  have he := aux _ (hc.mul hc) ((hu.2.fderiv ℝ).norm.mul_right (f' := fun x => ‖fderiv ℝ u x‖))
  simp only [Pi.mul_apply] at hm he
  unfold mass energy Q integrand
  simp only [real_inner_self_eq_norm_sq, ng, sq]
  rw [← integral_const_mul, ← integral_sub (hm.const_mul L) he]
  congr 1; ext x; ring

private def good (b : Space d → ℝ) (R C : ℝ) : Prop :=
  nice b ∧ (∀ x, |b x| ≤ 1) ∧ (∀ x, ‖x‖ < R → b x = 1 ∧ fderiv ℝ b x = 0) ∧
    (∀ x, ‖fderiv ℝ b x‖ * ‖x‖ ≤ C ∧ ‖fderiv ℝ b x‖ * R ≤ C)

private lemma cut (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
    ∃ b : Space d → ℝ, good b R C := by
  let f : ContDiffBump (0 : Space d) :=
    { rIn := 1, rOut := 2, rIn_pos := zero_lt_one, rIn_lt_rOut := one_lt_two }
  have hf : ContDiff ℝ ∞ (f : Space d → ℝ) := f.contDiff
  have hs := f.hasCompactSupport.fderiv ℝ
  obtain ⟨A,hA⟩ := hs.exists_bound_of_continuous (hf.continuous_fderiv (by decide))
  obtain ⟨B,hB⟩ := (hs.norm.mul_right (f' := fun x => ‖x‖)).exists_bound_of_continuous
    ((hf.continuous_fderiv (by decide)).norm.mul continuous_norm)
  refine ⟨max (max A B) 0, le_max_right _ _, fun R hR => ?_⟩
  have hr : 0 < R := by linarith
  let b := fun x : Space d => f (R⁻¹ • x)
  have hb (x : Space d) (hx : ‖x‖ < R) : b x = 1 := by
    apply f.one_of_mem_closedBall
    rw [mem_closedBall,dist_zero_right,norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹),
      inv_mul_le_iff₀ hr]
    simpa [f] using hx.le
  refine ⟨b, ⟨hf.comp (contDiff_const_smul _),
    f.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero _ (inv_ne_zero hr.ne'))⟩,
    fun x => (abs_of_nonneg f.nonneg).le.trans f.le_one, fun x hx => ⟨hb x hx, ?_⟩, fun x => ?_⟩
  · have he : b =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      (continuous_norm.continuousAt.eventually (gt_mem_nhds hx)).mono fun y hy => hb y hy
    rw [he.fderiv_eq, fderiv_const_apply]
  have h1 := (hf.differentiable (by decide) (R⁻¹ • x)).hasFDerivAt
  have h2 : HasFDerivAt (fun z : Space d => R⁻¹ • z)
      (R⁻¹ • ContinuousLinearMap.id ℝ (Space d)) x :=
    (R⁻¹ • ContinuousLinearMap.id ℝ (Space d)).hasFDerivAt
  have he : fderiv ℝ b x = R⁻¹ • fderiv ℝ (f : Space d → ℝ) (R⁻¹ • x) := by
    exact (h1.comp x h2).fderiv.trans (by ext; simp)
  rw [he, norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹)]
  specialize hB (R⁻¹ • x)
  simp only [Pi.mul_apply, norm_mul, norm_norm,
    norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹)] at hB
  constructor
  · rw [mul_comm R⁻¹, mul_assoc]
    exact hB.trans ((le_max_right _ _).trans (le_max_left _ _))
  rw [mul_comm R⁻¹, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
  exact (hA _).trans ((le_max_left _ _).trans (le_max_left _ _))

-- Reserve a small part of the interior mass term to control (z/R)^2.
-- This absorbs the exterior derivative cost even for unbounded centers.
private lemma point {b : Space d → ℝ} {R C D a z : ℝ}
    (hb : good b R C) (hR : 1 ≤ R) (_hC : 0 ≤ C)
    (ha : 0 < a) (hD : 0 < D) (hL : D + 2*a ≤ L)
    (hu : ContDiff ℝ ∞ u) (hu0 : u 0 = 0) (hl : LipschitzWith 1 u) (x : Space d) :
    let f := fun y => b y * (u y - z)
    let Z := (|z|/R)^2
    (if ‖x‖ < R then D * (u x - z)^2 - 1 - 2*a + a*Z
      else -(2*(1+C)^2)*(1+Z)) ≤ integrand L f f x := by
  have hr : 0 < R := by linarith
  have hu' : ‖u x‖ ≤ ‖x‖ := by
    simpa [dist_eq_norm,hu0] using hl.dist_le_mul x 0
  have hd : ‖fderiv ℝ u x‖ ≤ 1 := by simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hl
  let f := fun y => b y * (u y - z)
  have he : fderiv ℝ f x = b x • fderiv ℝ u x + (u x - z) • fderiv ℝ b x := by
    have h := fderiv_mul (hb.1.1.differentiable (by decide) x)
      ((hu.differentiable (by decide) x).sub_const z)
    simpa only [f,Pi.mul_def,fderiv_sub_const] using h
  dsimp only [integrand]
  rw [real_inner_self_eq_norm_sq, ng]
  split_ifs with hx
  · have hz : |z| / R ≤ |u x - z| + 1 := by
      rw [div_le_iff₀ hr,add_mul,one_mul]
      rw [Real.norm_eq_abs] at hu'
      nlinarith [abs_sub_abs_le_abs_sub z (u x),
        abs_sub_comm z (u x), abs_nonneg (u x-z)]
    have hz2 := pow_le_pow_left₀ (by positivity) hz 2
    have he' : fderiv ℝ f x = fderiv ℝ u x := by rw [he,(hb.2.2.1 x hx).1,
      (hb.2.2.1 x hx).2, one_smul, smul_zero, add_zero]
    change _ ≤ L * f x * f x - ‖fderiv ℝ f x‖^2
    rw [he', show f x = u x-z by simp [f,(hb.2.2.1 x hx).1]]
    have hh : (|z|/R)^2 ≤ 2*(u x-z)^2+2 := by
      nlinarith [sq_abs (u x-z), sq_nonneg (|u x-z|-1)]
    nlinarith only [mul_le_mul_of_nonneg_left hh ha.le, mul_le_mul_of_nonneg_right hL (sq_nonneg (u x-z)),
      pow_le_pow_left₀ (norm_nonneg _) hd 2]
  · have hz := mul_le_mul_of_nonneg_right (hb.2.2.2 x).2 (show 0 ≤ |z|/R by positivity)
    rw [mul_assoc, mul_div_cancel₀ _ hr.ne'] at hz
    have hd' : ‖fderiv ℝ f x‖ ≤ (1+C) + (1+C)*(|z|/R) := by
      rw [he]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs (b x)]
      have h1 := mul_le_one₀ (hb.2.1 x) (norm_nonneg _) hd
      have h2 := mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
        (add_le_add_left hu' ‖z‖)) (norm_nonneg (fderiv ℝ b x))
      rw [Real.norm_eq_abs z] at h2
      nlinarith only [h1,h2,hz,(hb.2.2.2 x).1, show 0 ≤ |z|/R by positivity]
    change _ ≤ L * f x * f x - ‖fderiv ℝ f x‖^2
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hd' 2,
      sq_nonneg ((1+C)-(1+C)*(|z|/R)), mul_nonneg (show 0 ≤ L by linarith) (sq_nonneg (f x))]

private lemma compareInt (hi : Integrable ρ) (hr : ∀ᵐ x ∂volume, 0 ≤ ρ x ∧ ρ x ≤ 1)
    {g k : Space d → ℝ} (hg : Integrable (fun x => ρ x * g x)) (hk : Integrable k)
    (hk0 : ∀ x, 0 ≤ k x) (s : Set (Space d)) (hs : MeasurableSet s) (A B : ℝ)
    [DecidablePred (· ∈ s)] (h : ∀ x, (if x ∈ s then A else B) - k x ≤ g x) :
    A * (∫ x in s, ρ x) + B * (∫ x in sᶜ, ρ x) - (∫ x, k x) ≤ ∫ x, ρ x * g x := by
  classical
  rw [← integral_indicator hs, ← integral_indicator hs.compl, ← integral_const_mul,
    ← integral_const_mul, ← integral_add ((hi.indicator hs).const_mul A)
    ((hi.indicator hs.compl).const_mul B)]
  have hm := ((hi.indicator hs).const_mul A).add ((hi.indicator hs.compl).const_mul B)
  simp only [Pi.add_def] at hm
  rw [← integral_sub hm hk]
  refine integral_mono_ae ((((hi.indicator hs).const_mul A).add
    ((hi.indicator hs.compl).const_mul B)).sub hk) hg ?_
  filter_upwards [hr] with x hx
  have h1 := mul_le_mul_of_nonneg_left (h x) hx.1
  have h2 := mul_le_of_le_one_left (hk0 x) hx.2
  by_cases hxs : x ∈ s <;> simp [hxs] at h1 ⊢ <;> linarith

private def T (d : ℕ) (D a : ℝ) := D*(1-2*a) - (d : ℝ)*(1+2*a)
private def K (C : ℝ) := 2*(1+C)^2
private def V (d : ℕ) := (volume (ball (0 : Space d) 1)).toReal
private def J (d : ℕ) (D : ℝ) := 2*D*((1-(d : ℝ)/(d+2))*V d)

-- Each half contributes at most one translated unit-ball deficit. The
-- estimate on the sum forces one strictly positive diagonal entry of Q.
private lemma tracePos (hd : 2 ≤ d) (hi : Integrable ρ)
    (hr : ∀ᵐ x ∂volume, 0 ≤ ρ x ∧ ρ x ≤ 1)
    {a D C R : ℝ} (ha : 0 < a) (hD : 0 < D) (hL : D+2*a ≤ L) (hR : 1 ≤ R) (hC : 0 ≤ C)
    {b : Space d → ℝ} (hb : good b R C)
    (h0 : J d D < T d D a * (∫ x in ball 0 R, ρ x) -
      K C * d * (∫ x in (ball 0 R)ᶜ, ρ x))
    (h1 : 0 < a * (∫ x in ball 0 R, ρ x) - K C * (∫ x in (ball 0 R)ᶜ, ρ x))
    {n : Space d} (hn : ‖n‖ = 1) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    (z : Space d) :
    ∃ j : Fin d, let f := fun x => b x * (fold a t n x j - z j)
                 0 < Q ρ L f f := by
  classical
  let f := fun (j : Fin d) x => b x * (fold a t n x j - z j)
  have hf (j) : nice (f j) :=
    ⟨hb.1.1.mul ((foldCD ha t n j).sub contDiff_const), hb.1.2.mul_right⟩
  have hg (j) := ig hi (hf j) (hf j).1 L
  let g := fun x => ∑ j, integrand L (f j) (f j) x
  have he : (fun x => ρ x * g x) = fun x => ∑ j, ρ x * integrand L (f j) (f j) x := by
    ext x; simp only [g,Finset.mul_sum]
  have hg' : Integrable (fun x => ρ x * g x) := by
    rw [he]; exact integrable_finsetSum _ fun i _ => hg i
  let Z := ∑ j, (|z j|/R)^2
  have hz : 0 ≤ Z := Finset.sum_nonneg fun i _ => sq_nonneg _
  obtain ⟨p,q,hpq⟩ := twoCenters ha ht hn z
  have hp := lossInt (by omega : 1 ≤ d) p
  have hq := lossInt (by omega : 1 ≤ d) q
  let k := fun x => D * (loss (x-p)+loss (x-q))
  have hk : Integrable k := (hp.1.add hq.1).const_mul D
  have hk0 (x) : 0 ≤ k x := mul_nonneg hD.le (add_nonneg (lossNN _) (lossNN _))
  have hJ : (∫ x, k x) = J d D := by
    unfold k J V
    rw [integral_const_mul, integral_add hp.1 hq.1,hp.2,hq.2]; ring
  have h := compareInt hi hr hg' hk hk0 (ball 0 R) measurableSet_ball
    (T d D a + a*Z) (-K C * (d+Z)) (by
      intro x
      have hpt (j : Fin d) := point (z := z j) hb hR hC ha hD hL (foldCD ha t n j)
        (by simp [fold, curve]) (LipschitzWith.of_dist_le_mul (fun y w => by
          rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
          exact (PiLp.norm_apply_le (fold a t n y - fold a t n w) j).trans (foldLip ha ht hn y w))) x
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpt j)
      rw [mem_ball,dist_zero_right]
      change _ ≤ ∑ j, integrand L (f j) (f j) x
      refine le_trans ?_ hs
      by_cases hx : ‖x‖ < R
      · have hlow : 1-2*a-(loss (x-p)+loss (x-q)) ≤ ‖fold a t n x-z‖^2 := by
          rcases hpq x with h|h
          · linarith [lossBound ha (norm_nonneg _) h,lossNN (x-q)]
          linarith [lossBound ha (norm_nonneg _) h,lossNN (x-p)]
        rw [EuclideanSpace.norm_sq_eq] at hlow
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at hlow
        simp only [if_pos hx,Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        unfold T Z k
        linarith only [mul_le_mul_of_nonneg_left hlow hD.le]
      · simp only [if_neg hx,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
          Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
        exact sub_le_self _ (hk0 x))
  rw [he,integral_finsetSum _ fun i _ => hg i,hJ] at h
  have hpos : 0 < ∑ j, Q ρ L (f j) (f j) := by
    refine lt_of_lt_of_le ?_ h
    linarith only [h0,mul_nonneg h1.le hz]
  by_contra! hno
  exact hpos.not_ge (Finset.sum_nonpos fun i _ => le_of_not_gt (hno i))

-- A single cutoff works simultaneously for every normal, offset and centering vector.
private lemma family (hd : 2 ≤ d) (hi : Integrable ρ)
    (hr : ∀ᵐ x ∂volume, 0 ≤ ρ x ∧ ρ x ≤ 1)
    (hm : (∫ x, ρ x) = 2*V d) (hl : (d : ℝ)+2 < L) :
    ∃ b : Space d → ℝ, nice b ∧ 0 < Q ρ L b b ∧
      ∀ u : Space d → ℝ, nice u → Q ρ L u b = 0 →
        ∃ v : Space d → ℝ, nice v ∧ 0 < Q ρ L v v ∧ Q ρ L b v = 0 ∧ Q ρ L u v = 0 := by
  classical
  have hv : 0 < V d := volume_unitBall_toReal_pos (by omega)
  have hd' : 0 < (d : ℝ) := by positivity
  have hL : 0 < L := by linarith
  obtain ⟨D,hD0,hDL⟩ := exists_between hl
  have hD : 0 < D := by linarith
  have hgap : J d D < T d D 0 * (2*V d) := by
    have h : (d : ℝ) < D * (d / ((d : ℝ)+2)) := by
      rw [← mul_div_assoc,lt_div_iff₀ (by positivity)]
      nlinarith
    unfold J T
    linarith only [mul_lt_mul_of_pos_right h hv]
  have hc : Continuous (fun a => T d D a * (2*V d)) := by unfold T; fun_prop
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  obtain ⟨a,ha,h0,haL⟩ := (hpos.and
    (((hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually (lt_mem_nhds hgap)).and
      (eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (show 0 < (L-D)/2 by linarith))))).exists
  change J d D < T d D a * (2*V d) at h0
  change a < (L-D)/2 at haL
  obtain ⟨C,hC,hcut⟩ := cut d
  let m := fun R : ℝ => ∫ x in ball 0 R, ρ x
  let e := fun R : ℝ => ∫ x in (ball 0 R)ᶜ, ρ x
  have tm : Tendsto m atTop (𝓝 (2*V d)) := by
    have h := tendsto_setIntegral_of_monotone (s := fun R : ℝ => ball (0 : Space d) R)
      (fun _ => measurableSet_ball) (fun _ _ h => ball_subset_ball h) hi.integrableOn
    have he : (⋃ R : ℝ, ball (0 : Space d) R) = Set.univ := by
      ext x; simp only [Set.mem_iUnion,mem_ball,Set.mem_univ,iff_true]; exact exists_gt _
    rw [he,setIntegral_univ,hm] at h
    exact h
  have te : Tendsto e atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := 2*V d)).sub tm
    rw [sub_self] at h
    refine h.congr fun R => ?_
    have he : m R + e R = 2*V d := (integral_add_compl measurableSet_ball hi).trans hm
    change 2*V d - m R = e R
    linarith
  have hI := (tm.const_mul (T d D a)).sub (te.const_mul (K C * d))
  have hII := (tm.const_mul a).sub (te.const_mul (K C))
  have hIII := (tm.const_mul L).add (te.const_mul (-(C^2)))
  simp only [mul_zero,sub_zero,add_zero] at hI hII hIII
  obtain ⟨R,hR,hA,hB,hP⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((hI.eventually (lt_mem_nhds h0)).and
    ((hII.eventually (lt_mem_nhds (show 0 < a*(2*V d) by positivity))).and
    (hIII.eventually (lt_mem_nhds (show 0 < L*(2*V d) by positivity)))))).exists
  obtain ⟨b,hb⟩ := hcut R hR
  have hbb : 0 < Q ρ L b b := by
    have h := compareInt (k := fun _ => (0 : ℝ)) hi hr (ig hi hb.1 hb.1.1 L) (integrable_zero (Space d) ℝ volume)
      (fun _ => le_rfl) (ball 0 R) measurableSet_ball L (-(C^2)) (by
        intro x
        unfold integrand
        rw [mem_ball,dist_zero_right,real_inner_self_eq_norm_sq,ng]
        split_ifs with hx
        · simp [(hb.2.2.1 x hx).1,(hb.2.2.1 x hx).2]
        have hle := (le_mul_of_one_le_right (norm_nonneg _) hR).trans (hb.2.2.2 x).2
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hle 2, mul_nonneg hL.le (sq_nonneg (b x))])
    rw [integral_zero,sub_zero] at h
    exact lt_of_lt_of_le hP h
  refine ⟨b,hb.1,hbb,fun u hu hub => ?_⟩
  obtain ⟨n,hn,t,ht,hbal⟩ := balance hd hi hu hb.1 ha L
  let z : Space d := WithLp.toLp 2 (fun j => Q ρ L b (fun x => b x * fold a t n x j) / Q ρ L b b)
  obtain ⟨j,hj⟩ := tracePos hd hi hr ha hD (by linarith : D + 2*a ≤ L) hR hC hb hA hB hn ht z
  let v := fun x => b x * (fold a t n x j - z j)
  have hf := foldCD ha t n j
  have he : v = fun x => 1*(b x * fold a t n x j) + (-z j)*b x := by
    ext x; unfold v; ring
  refine ⟨v,⟨hb.1.1.mul (hf.sub contDiff_const),hb.1.2.mul_right⟩,hj,?_,?_⟩
  · rw [he,linQ hi hb.1 (hb.1.1.mul hf) hb.1.1]
    simp only [z,one_mul,neg_mul,div_mul_cancel₀ _ hbb.ne',add_neg_cancel]
  · rw [he,linQ hi hu (hb.1.1.mul hf) hb.1.1,hbal,hub]; ring

private lemma glue (hu : nice u) (hv : nice v) (a b : ℝ) :
    nice (fun x => a*u x + b*v x) :=
  ⟨(contDiff_const.mul hu.1).add (contDiff_const.mul hv.1),
    (hu.2.mul_left (f := fun _ => a)).add (hv.2.mul_left (f := fun _ => b))⟩

private lemma pyth (hi : Integrable ρ) (hu : nice u) (hv : nice v)
    (h : Q ρ L u v = 0) (a b : ℝ) :
    let f := fun x => a*u x + b*v x
    Q ρ L f f = a^2*Q ρ L u u + b^2*Q ρ L v v := by
  let f := fun x => a*u x + b*v x
  have hf : nice f := glue hu hv a b
  change Q ρ L f f = _
  rw [linQ hi hf hu.1 hv.1, swapQ _ _ f u, swapQ _ _ f v, linQ hi hu hu.1 hv.1,
    linQ hi hv hu.1 hv.1, swapQ _ _ v u, h]
  ring

private lemma triple (hd : 2 ≤ d) (hi : Integrable ρ)
    (hr : ∀ᵐ x ∂volume, 0 ≤ ρ x ∧ ρ x ≤ 1)
    (hm : (∫ x, ρ x) = 2*V d) (hl : (d : ℝ)+2 < L) :
    ∃ f : Fin 3 → Space d → ℝ,
      (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) ∧
      ∀ c : Fin 3 → ℝ, c ≠ 0 →
        let g := fun x => ∑ i, c i * f i x
        0 < mass ρ g ∧ energy ρ g ≤ L * mass ρ g := by
  obtain ⟨b,hb,hbp,hf⟩ := family hd hi hr hm hl
  have hn := glue hb hb 0 0
  simp only [zero_mul, add_zero] at hn
  obtain ⟨u,hu,hup,hbu,_⟩ := hf _ hn (by simp [Q,integrand,gradient])
  obtain ⟨v,hv,hvp,hbv,huv⟩ := hf u hu ((swapQ _ _ _ _).trans hbu)
  refine ⟨![b,u,v], ?_, fun c hc => ?_⟩
  · intro i; fin_cases i
    · exact hb
    · exact hu
    · exact hv
  let w := fun x => c 0*b x + c 1*u x
  let g := fun x => 1*w x + c 2*v x
  have hw : nice w := glue hb hu _ _
  have hg : nice g := glue hw hv _ _
  have hwv : Q ρ L w v = 0 := by
    rw [swapQ,linQ hi hv hb.1 hu.1,swapQ _ _ v b,swapQ _ _ v u,hbv,huv]; ring
  have hgq : 0 < Q ρ L g g := by
    have he : Q ρ L g g = 1^2*Q ρ L w w + c 2 ^ 2 * Q ρ L v v :=
      pyth hi hw hv hwv 1 (c 2)
    have hwq : Q ρ L w w = c 0 ^ 2 * Q ρ L b b + c 1 ^ 2 * Q ρ L u u :=
      pyth hi hb hu hbu _ _
    rw [he,hwq,one_pow,one_mul]
    by_cases h : c 0 = 0
    · by_cases k : c 1 = 0
      · have h2 : c 2 ≠ 0 := by
          intro j; apply hc; ext i; fin_cases i <;> simp [h,k,j]
        positivity
      positivity
    positivity
  have he : (fun x => ∑ i, c i * (![b,u,v] : Fin 3 → Space d → ℝ) i x) = g := by
    ext x; simp [Fin.sum_univ_succ,g,w,add_assoc]
  dsimp only
  rw [he]
  rw [diag hi hg] at hgq
  have hE : 0 ≤ energy ρ g := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hr] with x hx
    exact mul_nonneg hx.1 (sq_nonneg _)
  exact ⟨(mul_pos_iff_of_pos_left (show 0 < L by linarith)).mp (by linarith), by linarith⟩

end FoldTest

open FoldTest

theorem OMA.solution : OMA.R_arxiv_2204_11472_R1.H1 := by
  intro d hd ρ hi hr hm ε hε
  have hd1 : 1 ≤ d := by omega
  have hv : 0 < V d := volume_unitBall_toReal_pos hd1
  refine scale_reduction hd1 hi hr (by rw [hm]; norm_num) (k := 2)
    (show 0 < 2*V d by positivity) hε ?_
  intro σ hσ hσr hσm δ hδ
  have h := dim_add_two_le_polyaBound_unitBall hd hσm
  exact triple hd hσ hσr hσm (lt_add_of_le_of_pos h hδ)

