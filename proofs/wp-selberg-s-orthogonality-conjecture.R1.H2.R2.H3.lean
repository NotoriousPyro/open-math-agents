import OMAReductions.R_wp_selberg_s_orthogonality_conjecture_R1_H2_R2
import Mathlib
open Real

namespace SelbergPartialSummation
open Finset

noncomputable def prefixSum (b : ℕ → ℂ) (n : ℕ) := ∑ k ∈ range (n+1), b k

private theorem prefixSum_succ (b : ℕ → ℂ) (n : ℕ) :
    prefixSum b (n+1) = prefixSum b n + b (n+1) := sum_range_succ ..

noncomputable def remainder (b : ℕ → ℂ) (n : ℕ) :=
  prefixSum (fun k => b k/(k:ℂ)) n - prefixSum b n/(n:ℂ)

private theorem remainder_succ (b : ℕ → ℂ) (n : ℕ) (hn : 0<n) :
    remainder b (n+1)=remainder b n + prefixSum b n / ((n:ℂ)*((n:ℂ)+1)) := by
  have h : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  have H : (n:ℂ)+1≠0 := by exact_mod_cast (show n+1≠0 by omega)
  simp only [remainder, prefixSum_succ, Nat.cast_add, Nat.cast_one]
  field_simp [h,H]
  ring

/-- The difference of successive reciprocal logarithms dominates the error term
in summation by parts for a quadratic logarithmic saving. -/
private theorem reciprocal_log_difference (a : ℝ) (ha : 2≤a) :
    1/((a+1)*(log a)^2) ≤ 2*(1/log a-1/log (a+1)) := by
  have pa : 0<a := by linarith
  have pa1 : 0<a+1 := by linarith
  have l : 0<log a := log_pos (by linarith)
  have l1 : 0<log (a+1) := log_pos (by linarith)
  have sep : 1/(a+1) ≤ log (a+1)-log a := by
    have b := log_le_sub_one_of_pos (div_pos pa pa1)
    rw [log_div pa.ne' pa1.ne'] at b
    have alg : a/(a+1)-1= -(1/(a+1)) := by field_simp; ring
    linarith
  have cmp : log (a+1) ≤ 2*log a := by
    have b := log_le_log pa1 (by nlinarith : a+1 ≤ a^2)
    simpa [log_pow] using b
  have delta : 0≤log (a+1)-log a := by linarith [one_div_pos.mpr pa1]
  have weights : 1/(log a)^2 ≤ 2/(log a*log (a+1)) := by
    apply (div_le_div_iff₀ (sq_pos_of_pos l) (mul_pos l l1)).mpr
    nlinarith [mul_le_mul_of_nonneg_left cmp l.le]
  calc
    1/((a+1)*(log a)^2) = (1/(a+1))*(1/(log a)^2) := by field_simp [l.ne',pa1.ne']
    _ ≤ (log (a+1)-log a)*(1/(log a)^2) :=
      mul_le_mul_of_nonneg_right sep (by positivity)
    _ ≤ (log (a+1)-log a)*(2/(log a*log (a+1))) :=
      mul_le_mul_of_nonneg_left weights delta
    _ = _ := by field_simp [l.ne',l1.ne']

/-- Uniform boundedness of the sharp harmonic sums from a prefix estimate with a
quadratic logarithmic saving. No sign condition is imposed on the coefficients. -/
theorem bounded_of_log_saving (b : ℕ → ℂ) (h : ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, 2≤n →
      ‖∑ k ∈ range (n+1), b k‖ ≤ C*(n:ℝ)/(log n)^2) :
    ∃ M : ℝ, ∀ n : ℕ, 2≤n → ‖∑ k ∈ range (n+1), b k/(k:ℂ)‖ ≤ M := by
  obtain ⟨C,hC,hpref⟩:=h
  let base := ‖remainder b 2‖+2*C/log 2
  have inv : ∀ n : ℕ, 2≤n →
      ‖remainder b n‖+2*C/log n ≤ base := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => simp [base]
    | succ n hn ih =>
      have pos : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
      have pos1 : (0:ℝ)<(n:ℝ)+1 := by linarith
      have term : ‖prefixSum b n/((n:ℂ)*((n:ℂ)+1))‖ ≤ C*(1/(((n:ℝ)+1)*(log n)^2)) := by
        have nn : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
          rw [←Nat.cast_one (R:=ℂ),←Nat.cast_add,Complex.norm_natCast,Nat.cast_add,Nat.cast_one]
        rw [norm_div,norm_mul,Complex.norm_natCast,nn]
        calc
          _ ≤ (C*(n:ℝ)/(log n)^2)/((n:ℝ)*((n:ℝ)+1)) :=
            div_le_div_of_nonneg_right (hpref n hn) (by positivity)
          _ = _ := by field_simp [pos.ne',pos1.ne']
      have dec := mul_le_mul_of_nonneg_left (reciprocal_log_difference (n:ℝ) (by exact_mod_cast hn)) hC
      have tri := norm_add_le (remainder b n) (prefixSum b n / ((n:ℂ)*((n:ℂ)+1)))
      rw [remainder_succ b n (by omega), Nat.cast_add,Nat.cast_one]
      simp only [div_eq_mul_inv] at ih dec term tri ⊢
      linarith
  have l2 : 0<log 2 := log_pos (by norm_num)
  refine ⟨base+C/(log 2)^2,?_⟩
  intro n hn
  have pos : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have ln : log 2 ≤ log n := log_le_log (by norm_num) (by exact_mod_cast hn)
  have rem : ‖remainder b n‖ ≤ base := by
    have g:=inv n hn
    linarith [div_nonneg (show 0≤2*C by positivity) (l2.le.trans ln)]
  have point : ‖prefixSum b n/(n:ℂ)‖ ≤ C/(log 2)^2 := by
    rw [norm_div,Complex.norm_natCast]
    calc
      _ ≤ (C*(n:ℝ)/(log n)^2)/n := div_le_div_of_nonneg_right (hpref n hn) pos.le
      _ = C/(log n)^2 := by field_simp [pos.ne']
      _ ≤ C/(log 2)^2 := by
        apply div_le_div_of_nonneg_left hC (sq_pos_of_pos l2)
        nlinarith [sq_nonneg (log n-log 2),mul_nonneg (sub_nonneg.mpr ln) l2.le]
  have identity : prefixSum (fun k => b k/(k:ℂ)) n=remainder b n+prefixSum b n/(n:ℂ) := by
    unfold remainder;abel
  change ‖prefixSum (fun k => b k/(k:ℂ)) n‖ ≤ _
  rw [identity]
  exact (norm_add_le _ _).trans (add_le_add rem point)

/-- Exact hypothesis used by the uniform cancellation reduction. -/
theorem sharp : ∀ (b : ℕ → ℂ) (C : ℝ), 0 ≤ C → b 0 = 0 →
    (∀ n : ℕ, 2 ≤ n → ‖∑ k ∈ range (n + 1), b k‖ ≤ C * (n : ℝ) / (log n)^2) →
    ∃ M : ℝ, ∀ n : ℕ, 2 ≤ n → ‖∑ k ∈ range (n + 1), b k / (k : ℂ)‖ ≤ M := by
  intro b C hC _ h
  exact bounded_of_log_saving b ⟨C,hC,h⟩

end SelbergPartialSummation

theorem OMA.solution : OMA.R_wp_selberg_s_orthogonality_conjecture_R1_H2_R2.H3 :=
  SelbergPartialSummation.sharp
