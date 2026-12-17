import OMAStatements.S_oeis_a363308
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
open PowerSeries

-- Problem: A363308: Expansion of g.f. C(x*C(x)^3), where C(x) = 1 + x*C(x)^2 is the g.f. of the Catalan numbers (A000108).
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! After reducing modulo two, the substitution satisfies F = 1 + x c, where
c is the reduction of C. The equation (x c) + (x c)^2 = x determines the
coefficients of x c by repeatedly halving even indices. -/

namespace OMA.P_oeis_a363308

open OMA.S_oeis_a363308

lemma zmod2_ps_two : (2 : PowerSeries (ZMod 2)) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  rw [← map_ofNat (C (R := ZMod 2)), h, map_zero]

lemma coeff_sq_zmod2 (f : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (f ^ 2) = if Even n then coeff (n / 2) f else 0 := by
  have hsq : ∀ x : ZMod 2, x ^ 2 = x := by decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfrob : frobenius (ZMod 2) 2 = RingHom.id _ := RingHom.ext hsq
  have hs : f ^ 2 = f.expand 2 (by decide) := by
    simpa only [hfrob, MvPowerSeries.map_id, RingHom.id_apply, expand] using
      (MvPowerSeries.map_frobenius_expand 2 (by decide) (f := f)).symm
  simp only [hs, coeff_expand, even_iff_two_dvd]

private theorem pow_two_iff {n : ℕ} (hn : n ≠ 1) :
    (∃ k : ℕ, n = 2 ^ k) ↔ Even n ∧ ∃ k : ℕ, n / 2 = 2 ^ k := by
  constructor
  · rintro ⟨_ | k, rfl⟩
    · exact (hn rfl).elim
    · rw [pow_succ']
      exact ⟨⟨2 ^ k, by omega⟩, k, by omega⟩
  · rintro ⟨⟨m, rfl⟩, k, hk⟩
    exact ⟨k + 1, by rw [pow_succ']; omega⟩

private theorem coeff_from_quad (v : PowerSeries (ZMod 2))
    (hv : v + v ^ 2 = X) (h0 : v.constantCoeff = 0) (n : ℕ) :
    v.coeff n = 1 ↔ ∃ k : ℕ, n = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      rw [coeff_zero_eq_constantCoeff_apply, h0]
      constructor
      · intro h
        exact ((by decide : (0 : ZMod 2) ≠ 1) h).elim
      · rintro ⟨k, hk⟩
        have : 0 < 2 ^ k := by positivity
        omega
    have hc := congrArg (coeff n) hv
    rw [map_add, coeff_sq_zmod2, coeff_X] at hc
    by_cases he : n = 1
    · subst n
      simp [show ¬ Even (1 : ℕ) by decide] at hc
      exact iff_of_true hc ⟨0, rfl⟩
    rw [if_neg he] at hc
    rw [pow_two_iff he]
    by_cases hn : Even n
    · rw [if_pos hn] at hc
      have hval := (show ∀ x y : ZMod 2, x + y = 0 → x = y by decide) _ _ hc
      rw [hval, ih _ (by omega)]
      simp [hn]
    · rw [if_neg hn, add_zero] at hc
      simp [hc, hn]

lemma odd_iff_zmod2_eq_one (z : ℤ) : Odd z ↔ (z : ZMod 2) = 1 := by
  constructor
  · rintro ⟨k, rfl⟩; push_cast; have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add]
  · intro h
    rcases Int.even_or_odd z with ⟨k, rfl⟩ | hodd
    · grind
    · exact hodd

theorem prove_main : type_of% @OMA.S_oeis_a363308.main := by
  classical
  intro C hC n
  let φ := map (Int.castRingHom (ZMod 2))
  have hy0 : constantCoeff (X * C ^ 3) = 0 := by simp
  have hys : HasSubst (X * C ^ 3) :=
    HasSubst.of_constantCoeff_zero' hy0
  -- the functional equation of F = C(y)
  have hFeq : subst (X * C ^ 3) C =
      1 + (X * C ^ 3) * (subst (X * C ^ 3) C) ^ 2 := by
    have h := congrArg (substAlgHom (R := ℤ) hys) hC
    rw [map_add, map_one, map_mul, map_pow, substAlgHom_X,
      coe_substAlgHom] at h
    exact h
  set F : PowerSeries ℤ := subst (X * C ^ 3) C with hF_def
  set c : PowerSeries (ZMod 2) := φ C with hc_def
  set F2 : PowerSeries (ZMod 2) := φ F with hF2_def
  have h2 : (2 : PowerSeries (ZMod 2)) = 0 := zmod2_ps_two
  have hX : φ X = X := map_X _
  have hc : c = 1 + X * c ^ 2 := by
    have h := congrArg φ hC
    rw [map_add, map_one, map_mul, map_pow, hX] at h
    exact h
  have hF2 : F2 = 1 + (X * c ^ 3) * F2 ^ 2 := by
    have h := congrArg φ hFeq
    rw [map_add, map_one, map_mul, map_mul, map_pow, map_pow, hX] at h
    exact h
  have hc1 : c + X * c ^ 2 = 1 := by
    linear_combination hc + X * c ^ 2 * h2
  have hu : X * c + (X * c) ^ 2 = X := by
    linear_combination X * hc1
  have hu0 : constantCoeff (X * c) = 0 := by simp
  -- G = 1 + u satisfies the same equation as F2
  have hG : 1 + X * c = 1 + (X * c ^ 3) * (1 + X * c) ^ 2 := by
    linear_combination (-(X * c) * (1 + c + X * c ^ 2)) * hc1
  have hF2G : F2 = 1 + X * c := by
    have hmul : (1 - (X * c ^ 3) * (F2 + (1 + X * c))) *
        (F2 - (1 + X * c)) = 0 := by
      linear_combination hF2 - hG
    have hunit : IsUnit (1 - (X * c ^ 3) * (F2 + (1 + X * c))) := by
      apply isUnit_iff_constantCoeff.mpr
      simp
    exact sub_eq_zero.mp ((IsUnit.mul_right_eq_zero hunit).mp hmul)
  rw [odd_iff_zmod2_eq_one]
  have hcoeff :
      ((coeff n F : ℤ) : ZMod 2) = coeff n (1 + X * c) := by
    rw [← hF2G, hF2_def, coeff_map]
    rfl
  rw [hcoeff, map_add, coeff_one]
  by_cases hn : n = 0
  · subst n
    simp [coeff_zero_eq_constantCoeff_apply, hu0]
  · simpa [hn] using coeff_from_quad (X * c) hu hu0 n

end OMA.P_oeis_a363308

theorem OMA.solution : type_of% @OMA.S_oeis_a363308.main :=
  OMA.P_oeis_a363308.prove_main
