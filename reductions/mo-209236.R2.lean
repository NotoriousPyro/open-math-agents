import OMAStatements.S_mo_209236

/-! Credit: @bigdegenenergy. -/

namespace OMA.R_mo_209236_R2

open OMA.S_mo_209236 (hex wave bottom)
open scoped BigOperators Classical

/-- The hexagonal value, and the exact attained minimum for at most two
active directions. The latter needs neither normalized weights nor bounded phases. -/
def H1 : Prop :=
  IsLeast (Set.range hex) (-(Real.sqrt 3) / 2) ∧
    ∀ N : ℕ, 3 ≤ N → ∀ a θ φ : Fin N → ℝ,
      Function.Injective θ → (∀ i, θ i ∈ Set.Ico 0 Real.pi) →
      (Finset.univ.filter (fun i => a i ≠ 0)).card ≤ 2 →
      IsLeast (Set.range (wave a θ φ)) (-(∑ i, |a i|))

/-- The remaining bound for sums with at least three active directions. -/
def H2 : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∀ a θ φ : Fin N → ℝ,
    Function.Injective θ → (∀ i, θ i ∈ Set.Ico 0 Real.pi ∧ φ i ∈ Set.Ico 0 Real.pi) →
    (∑ i, a i ^ 2) = 1 → 3 ≤ (Finset.univ.filter (fun i => a i ≠ 0)).card →
    bottom a θ φ ≤ -(Real.sqrt 3) / 2

lemma cosine_term_bound (b t : ℝ) : -|b| ≤ b * Real.cos t := by
  rcases le_or_gt 0 b with h | h
  · rw [abs_of_nonneg h]
    simpa using mul_le_mul_of_nonneg_left (Real.neg_one_le_cos t) h
  · rw [abs_of_neg h, neg_neg]
    simpa using mul_le_mul_of_nonpos_left (Real.cos_le_one t) h.le

private lemma cosine_term_attains (b : ℝ) : ∃ t : ℝ, b * Real.cos t = -|b| := by
  rcases le_or_gt 0 b with h | h
  · exact ⟨Real.pi, by simp [abs_of_nonneg h]⟩
  · exact ⟨0, by simp [abs_of_neg h]⟩

private lemma hex_formula (p : ℝ × ℝ) :
    hex p = (2 * Real.cos (p.1 / 2) ^ 2 - 1 +
      2 * Real.cos (p.1 / 2) * Real.cos (Real.sqrt 3 * p.2 / 2)) / Real.sqrt 3 := by
  have hx : Real.cos p.1 = 2 * Real.cos (p.1 / 2) ^ 2 - 1 := by
    calc
      Real.cos p.1 = Real.cos (2 * (p.1 / 2)) := by congr 1 <;> ring
      _ = _ := Real.cos_two_mul (p.1 / 2)
  unfold hex
  rw [hx, Real.cos_add, show -p.1 / 2 + Real.sqrt 3 * p.2 / 2 =
    Real.sqrt 3 * p.2 / 2 - p.1 / 2 by ring, Real.cos_sub]
  ring

private lemma hex_minimum : IsLeast (Set.range hex) (-(Real.sqrt 3) / 2) := by
  have hr : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · refine ⟨(4 * Real.pi / 3, 0), ?_⟩
    have hu : (4 * Real.pi / 3) / 2 = Real.pi - Real.pi / 3 := by ring
    simp only [hex_formula, hu, Real.cos_pi_sub, Real.cos_pi_div_three,
      mul_zero, zero_div, Real.cos_zero]
    apply (div_eq_iff (ne_of_gt hr)).2
    nlinarith only [hs]
  · rintro _ ⟨p, rfl⟩
    rw [hex_formula]
    apply (le_div_iff₀ hr).2
    have hb := cosine_term_bound (Real.cos (p.1 / 2)) (Real.sqrt 3 * p.2 / 2)
    have hq := sq_nonneg (|Real.cos (p.1 / 2)| - 1 / 2)
    nlinarith only [hb, hq, sq_abs (Real.cos (p.1 / 2)), hs]

private lemma direction_det_ne_zero {u v : ℝ}
    (hu : u ∈ Set.Ico 0 Real.pi) (hv : v ∈ Set.Ico 0 Real.pi) (hne : u ≠ v) :
    Real.cos u * Real.sin v - Real.sin u * Real.cos v ≠ 0 := by
  have hdet : Real.cos u * Real.sin v - Real.sin u * Real.cos v = Real.sin (v - u) := by
    rw [Real.sin_sub]
    ring
  rw [hdet]
  rcases lt_or_gt_of_ne hne with huv | hvu
  · exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr huv)
      (lt_of_le_of_lt (sub_le_self _ hu.1) hv.2))
  · have h : 0 < Real.sin (u - v) := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hvu)
      (lt_of_le_of_lt (sub_le_self _ hv.1) hu.2)
    rw [show v - u = -(u - v) by ring, Real.sin_neg]
    exact neg_ne_zero.mpr (ne_of_gt h)

private lemma solve_pair (A B C D s t : ℝ) (h : A * D - B * C ≠ 0) :
    ∃ p : ℝ × ℝ, A * p.1 + B * p.2 = s ∧ C * p.1 + D * p.2 = t := by
  refine ⟨((s * D - B * t) / (A * D - B * C), (A * t - s * C) / (A * D - B * C)), ?_⟩
  constructor <;> dsimp only <;> rw [← mul_div_assoc, ← mul_div_assoc, ← add_div] <;>
    apply (div_eq_iff h).2 <;> ring

private lemma sparse_minimum {N : ℕ} (hN : 3 ≤ N) (a θ φ : Fin N → ℝ)
    (hinj : Function.Injective θ) (hθ : ∀ i, θ i ∈ Set.Ico 0 Real.pi)
    (hsparse : (Finset.univ.filter (fun i => a i ≠ 0)).card ≤ 2) :
    IsLeast (Set.range (wave a θ φ)) (-(∑ i, |a i|)) := by
  have hcard : 2 ≤ (Finset.univ : Finset (Fin N)).card := by
    simpa using (show 2 ≤ N by omega)
  obtain ⟨T, hsub, _, hT⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (Finset.univ.filter (fun i => a i ≠ 0))) hsparse hcard
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hT
  obtain ⟨s, hs⟩ := cosine_term_attains (a i)
  obtain ⟨t, ht⟩ := cosine_term_attains (a j)
  obtain ⟨p, hi, hj⟩ := solve_pair (Real.cos (θ i)) (Real.sin (θ i))
    (Real.cos (θ j)) (Real.sin (θ j)) (s - φ i) (t - φ j)
    (direction_det_ne_zero (hθ i) (hθ j) (fun e => hij (hinj e)))
  constructor
  · refine ⟨p, ?_⟩
    unfold wave
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hki : k = i
    · subst k
      rw [show Real.cos (θ i) * p.1 + Real.sin (θ i) * p.2 + φ i = s by linarith only [hi]]
      exact hs
    by_cases hkj : k = j
    · subst k
      rw [show Real.cos (θ j) * p.1 + Real.sin (θ j) * p.2 + φ j = t by linarith only [hj]]
      exact ht
    have hz : a k = 0 := by
      by_contra hne
      have hm := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
      simp [hki, hkj] at hm
    simp [hz]
  · rintro _ ⟨p, rfl⟩
    unfold wave
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun k _ => cosine_term_bound (a k) _

/-- The special case does not depend on the open remainder. -/
theorem h1_proved : H1 :=
  ⟨hex_minimum, fun _ hN a θ φ hinj hθ hsparse => sparse_minimum hN a θ φ hinj hθ hsparse⟩

private lemma one_le_sum_abs {N : ℕ} (a : Fin N → ℝ) (h : (∑ i, a i ^ 2) = 1) :
    1 ≤ ∑ i, |a i| := by
  have hp : 1 ≤ (∑ i, |a i|) ^ 2 := by
    have hsq := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun i => |a i|) (fun i _ => abs_nonneg (a i))
    simpa only [sq_abs, h] using hsq
  have hnonneg : 0 ≤ ∑ i, |a i| := Finset.sum_nonneg (fun i _ => abs_nonneg (a i))
  by_contra! hlt
  have hm := mul_pos (sub_pos.mpr hlt) (show 0 < 1 + (∑ i, |a i|) by linarith)
  nlinarith only [hp, hm]

theorem main : H1 → H2 → type_of% @OMA.S_mo_209236.main := by
  intro ⟨hhex, hsparse⟩ hmany
  refine ⟨hhex, ?_⟩
  intro N hN a θ φ hinj hrange hnorm
  by_cases hc : 3 ≤ (Finset.univ.filter (fun i => a i ≠ 0)).card
  · exact hmany N hN a θ φ hinj hrange hnorm hc
  · have h := hsparse N hN a θ φ hinj (fun i => (hrange i).1) (by omega)
    change sInf (Set.range (wave a θ φ)) ≤ -(Real.sqrt 3) / 2
    rw [h.csInf_eq]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hle : Real.sqrt 3 ≤ 2 := by nlinarith only [h3, sq_nonneg (Real.sqrt 3 - 2)]
    linarith only [one_le_sum_abs a hnorm, hle]

end OMA.R_mo_209236_R2
