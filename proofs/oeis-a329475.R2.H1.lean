import OMAReductions.R_oeis_a329475_R2
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9c5b7d4d3e1365210e0e6f44abff2bc7586eea5c/proofs/oeis-a329475.lean
-- Reuse the merged trinomial reduction through registered_reduction and the small coefficients from registered_three.
import Mathlib

/-
Problem: OEIS A329475, registered Left to Solve statement.
Mathematical sources: Z.-W. Sun, arXiv:1911.05456 (Lemmas 2.3–2.4,
Conjecture 4.11 and telescoping certificates); V. J. W. Guo,
arXiv:1404.6978 (Franel identity and related congruences).
The finite Dixon, gamma and quartic Jacobi-sum argument and its Lean
formalization were developed in the A329475 research investigation,
using Mathlib and building on earlier prime-local arithmetic research
for A364118. Standard mathematical identities are proved in Lean below.
-/

open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
namespace N57.N21.N23
def conv (A B:ℕ → ℚ) (n:ℕ):ℚ :=
  ∑ k ∈ Finset.range (n+1), A k*B (n-k)
theorem conv_weight (A B:ℕ → ℚ) (n:ℕ) :
    ((n:ℚ)+1)*conv A B (n+1) =
      (∑ k ∈ Finset.range (n+1), ((k:ℚ)+1)*A (k+1)*B (n-k)) +
      (∑ k ∈ Finset.range (n+1), ((n:ℚ)-(k:ℚ)+1)*A k*B (n+1-k)):=by
  let f:ℕ → ℚ:=fun k => (k:ℚ)*A k*B (n+1-k)
  let g:ℕ → ℚ:=fun k => ((n:ℚ)+1-(k:ℚ))*A k*B (n+1-k)
  have hf:(∑ k ∈ Finset.range (n+2), f k) =
      ∑ k ∈ Finset.range (n+1), ((k:ℚ)+1)*A (k+1)*B (n-k):=by
    rw [show n+2=(n+1)+1 by omega, Finset.sum_range_succ']
    have h0:f 0 = 0:=by simp [f]
    rw [h0, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    have he:n+1-(k+1)=n-k:=by omega
    simp [f, he, Nat.cast_succ]
  have hg:(∑ k ∈ Finset.range (n+2), g k) =
      ∑ k ∈ Finset.range (n+1), ((n:ℚ)-(k:ℚ)+1)*A k*B (n+1-k):=by
    rw [show n+2=(n+1)+1 by omega, Finset.sum_range_succ]
    have h0:g (n+1) = 0:=by simp [g, Nat.cast_succ]
    rw [h0, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    dsimp [g]
    ring
  rw [← hf, ← hg, ← Finset.sum_add_distrib]
  unfold conv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  dsimp [f,g]
  ring
theorem conv_binomial_step (A B:ℕ → ℚ) (a b:ℚ)
    (ha:∀ k:ℕ, ((k:ℚ)+1)*A (k+1)=(a-k)*A k)
    (hb:∀ k:ℕ, ((k:ℚ)+1)*B (k+1)=(b-k)*B k) (n:ℕ) :
    ((n:ℚ)+1)*conv A B (n+1)=(a+b-n)*conv A B n:=by
  rw [conv_weight]
  have hA:(∑ k ∈ Finset.range (n+1), ((k:ℚ)+1)*A (k+1)*B (n-k)) =
      ∑ k ∈ Finset.range (n+1), (a-k)*A k*B (n-k):=by
    apply Finset.sum_congr rfl
    intro k hk
    rw [ha]
  have hB:(∑ k ∈ Finset.range (n+1), ((n:ℚ)-(k:ℚ)+1)*A k*B (n+1-k)) =
      ∑ k ∈ Finset.range (n+1), (b-((n-k:ℕ):ℚ))*A k*B (n-k):=by
    apply Finset.sum_congr rfl
    intro k hk
    have hle:k ≤ n:=by have:=Finset.mem_range.mp hk; omega
    have he:n+1-k=(n-k)+1:=by omega
    rw [← Nat.cast_sub hle, he]
    calc
      _ = A k * ((((n-k:ℕ):ℚ)+1)*B ((n-k)+1)):=by ring
      _ = _:=by rw [hb]; ring
  rw [hA, hB, ← Finset.sum_add_distrib]
  unfold conv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hle:k ≤ n:=by have:=Finset.mem_range.mp hk; omega
  rw [Nat.cast_sub hle]
  ring
theorem conv_vandermonde (A B C:ℕ → ℚ) (a b:ℚ)
    (hA:A 0=1) (hB:B 0=1) (hC:C 0=1)
    (ha:∀ k:ℕ, ((k:ℚ)+1)*A (k+1)=(a-k)*A k)
    (hb:∀ k:ℕ, ((k:ℚ)+1)*B (k+1)=(b-k)*B k)
    (hc:∀ k:ℕ, ((k:ℚ)+1)*C (k+1)=(a+b-k)*C k) :
    ∀ n, conv A B n=C n:=by
  intro n
  induction n with
  | zero => simp [conv,hA,hB,hC]
  | succ n ih =>
    have h:=conv_binomial_step A B a b ha hb n
    rw [ih, ← hc n] at h
    have hn:(n:ℚ)+1 ≠ 0:=by positivity
    exact mul_left_cancel₀ hn h
end N57.N21.N23
namespace N57.N21.N24
open N57.N21.N23
theorem mixed_weight (A E:ℕ → ℚ) (n:ℕ)
    (he:∀ j:ℕ, ((j:ℚ)+1)*E (j+1) = -2*E j) :
    (∑ k ∈ Finset.range (n+1), ((k:ℚ)+1)*((n:ℚ)-k)*A (k+1)*E (n-k)) =
      -2 * ∑ k ∈ Finset.range (n+1), (k:ℚ)*A k*E (n-k):=by
  rw [Finset.sum_range_succ (f:=fun k => ((k:ℚ)+1)*((n:ℚ)-k)*A (k+1)*E (n-k))]
  simp only [sub_self, mul_zero, zero_mul, add_zero]
  rw [Finset.sum_range_succ' (f:=fun k => (k:ℚ)*A k*E (n-k))]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hlt:k < n:=Finset.mem_range.mp hk
  have hle:k ≤ n:=by omega
  have hle' : k+1 ≤ n:=by omega
  have hh:=he (n-(k+1))
  have hidx:n-(k+1)+1 = n-k:=by omega
  rw [hidx, Nat.cast_sub hle', Nat.cast_succ] at hh
  push_cast
  have hx:(n:ℚ)-(k:ℚ) = (n:ℚ)-((k:ℚ)+1)+1:=by ring
  calc
    _ = ((k:ℚ)+1)*A (k+1)*(((n:ℚ)-((k:ℚ)+1)+1)*E (n-k)):=by rw [hx]; ring
    _ = _:=by rw [hh]; ring
theorem kummer_convolution (A E:ℕ → ℚ) (N:ℚ) (n:ℕ)
    (ha:∀ k ≤ n, ((k:ℚ)+1)*((k:ℚ)-2*N)*A (k+1) = 4*((k:ℚ)-N)*A k)
    (he:∀ j:ℕ, ((j:ℚ)+1)*E (j+1) = -2*E j) :
    ((n:ℚ)+1)*((n:ℚ)-2*N)*conv A E (n+1) =
      -2 * ∑ k ∈ Finset.range (n+1), ((n:ℚ)-k)*A k*E (n-k):=by
  have hA:(∑ k ∈ Finset.range (n+1), ((n:ℚ)-2*N)*(((k:ℚ)+1)*A (k+1)*E (n-k))) =
      (∑ k ∈ Finset.range (n+1), 4*((k:ℚ)-N)*A k*E (n-k)) +
      (∑ k ∈ Finset.range (n+1), ((k:ℚ)+1)*((n:ℚ)-k)*A (k+1)*E (n-k)):=by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hle:k ≤ n:=by have:=Finset.mem_range.mp hk; omega
    linear_combination E (n-k) * ha k hle
  have hE:(∑ k ∈ Finset.range (n+1), ((n:ℚ)-2*N)*(((n:ℚ)-(k:ℚ)+1)*A k*E (n+1-k))) =
      ∑ k ∈ Finset.range (n+1), (-2)*((n:ℚ)-2*N)*A k*E (n-k):=by
    apply Finset.sum_congr rfl
    intro k hk
    have hle:k ≤ n:=by have:=Finset.mem_range.mp hk; omega
    have hidx:n-k+1 = n+1-k:=by omega
    have hh:=he (n-k)
    rw [Nat.cast_sub hle, hidx] at hh
    linear_combination ((n:ℚ)-2*N)*A k*hh
  calc
    _ = ((n:ℚ)-2*N)*(((n:ℚ)+1)*conv A E (n+1)):=by ring
    _ = _:=by
      rw [conv_weight, mul_add, Finset.mul_sum, Finset.mul_sum, hA, hE,
        mixed_weight A E n he, Finset.mul_sum, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      ring
theorem kummer_rhs (A E:ℕ → ℚ) (n:ℕ)
    (he:∀ j:ℕ, ((j:ℚ)+1)*E (j+1) = -2*E j) :
    (∑ k ∈ Finset.range (n+2), (((n+1:ℕ):ℚ)-(k:ℚ))*A k*E (n+1-k)) =
      -2*conv A E n:=by
  rw [show n+2=(n+1)+1 by omega, Finset.sum_range_succ]
  simp only [sub_self, zero_mul, add_zero]
  unfold conv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hle:k ≤ n:=by have:=Finset.mem_range.mp hk; omega
  have h:=he (n-k)
  have hidx:n-k+1=n+1-k:=by omega
  rw [Nat.cast_sub hle,hidx] at h
  push_cast
  linear_combination A k*h
end N57.N21.N24
namespace N57.N21.N24
open N57.N21.N23
def fallK (a:ℚ) (n:ℕ):ℚ := ∏ j ∈ Finset.range n, (a-(j:ℚ))
theorem fallK_succ (a:ℚ) (n:ℕ):fallK a (n+1) = fallK a n*(a-n):=by
  simp [fallK,Finset.prod_range_succ]
theorem fallK_nat_nonzero (L n:ℕ) (hn:n ≤ L):fallK (L:ℚ) n ≠ 0:=by
  induction n with
  | zero => simp [fallK]
  | succ n ih =>
    rw [fallK_succ]
    apply mul_ne_zero (ih (by omega))
    have hlt:(n:ℚ) < (L:ℚ):=by exact_mod_cast (show n<L by omega)
    linarith
def kernelA (L n:ℕ):ℚ:=4^n*fallK ((L:ℚ)/2) n / ((n.factorial:ℚ)*fallK (L:ℚ) n)
def expMinusTwo (n:ℕ):ℚ:=(-2:ℚ)^n/(n.factorial:ℚ)
def kernelG (L n:ℕ):ℚ:=conv (kernelA L) expMinusTwo n
theorem kernelA_step (L n:ℕ) (hn:n < L) :
    ((n:ℚ)+1)*((n:ℚ)-L)*kernelA L (n+1) = 4*((n:ℚ)-(L:ℚ)/2)*kernelA L n:=by
  have hf:(n.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero n
  have hF:=fallK_nat_nonzero L n (by omega)
  have hlt:(n:ℚ) < (L:ℚ):=by exact_mod_cast hn
  have hD:(L:ℚ)-(n:ℚ) ≠ 0:=by linarith
  have hN:(n:ℚ)+1 ≠ 0:=by positivity
  unfold kernelA
  rw [pow_succ,fallK_succ,Nat.factorial_succ,fallK_succ]
  push_cast
  field_simp [hf,hF,hD,hN] <;> ring
theorem expMinusTwo_step (n:ℕ):((n:ℚ)+1)*expMinusTwo (n+1) = -2*expMinusTwo n:=by
  have hf:(n.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero n
  have hn:(n:ℚ)+1 ≠ 0:=by positivity
  unfold expMinusTwo
  rw [pow_succ,Nat.factorial_succ]
  push_cast
  field_simp [hf,hn] <;> ring
theorem kernelG_zero (L:ℕ):kernelG L 0 = 1:=by
  norm_num [kernelG,conv,kernelA,fallK,expMinusTwo]
theorem kernelG_one (L:ℕ) (hL:0 < L):kernelG L 1 = 0:=by
  have hh:=kummer_convolution (kernelA L) expMinusTwo ((L:ℚ)/2) 0
    (fun k hk => by
      have h:=kernelA_step L k (by omega)
      convert h using 1 <;> ring) expMinusTwo_step
  norm_num at hh
  have hL' : (L:ℚ) ≠ 0:=by exact_mod_cast (show L ≠ 0 by omega)
  change conv (kernelA L) expMinusTwo 1 = 0
  exact hh.resolve_left (by omega)
theorem kernelG_step (L n:ℕ) (hn:n+1 < L) :
    ((n:ℚ)+2)*((n:ℚ)+1-L)*kernelG L (n+2) = 4*kernelG L n:=by
  have hh:=kummer_convolution (kernelA L) expMinusTwo ((L:ℚ)/2) (n+1)
    (fun k hk => by
      have h:=kernelA_step L k (by omega)
      convert h using 1 <;> ring) expMinusTwo_step
  rw [kummer_rhs (kernelA L) expMinusTwo n expMinusTwo_step] at hh
  push_cast at hh
  unfold kernelG
  linear_combination hh
theorem kernelG_odd (L s:ℕ) (hs:2*s+1 ≤ L):kernelG L (2*s+1) = 0:=by
  induction s with
  | zero => simpa using kernelG_one L (by omega)
  | succ s ih =>
    have h:=kernelG_step L (2*s+1) (by omega)
    rw [ih (by omega),mul_zero] at h
    have ha:((↑(2*s+1):ℚ)+2) ≠ 0:=by positivity
    have hb:((↑(2*s+1):ℚ)+1-(L:ℚ)) ≠ 0:=by
      have hlt:((↑(2*s+1:ℕ):ℚ)+1) < (L:ℚ):=by
        exact_mod_cast (show (2*s+1)+1 < L by omega)
      exact sub_ne_zero.mpr (ne_of_lt hlt)
    have hzero:=(mul_eq_zero.mp h).resolve_left (mul_ne_zero ha hb)
    simpa only [show 2*(s+1)+1=2*s+1+2 by omega] using hzero
end N57.N21.N24
namespace N57.N21.N25
open N57.N21.N24
def riseE (a:ℚ) (s:ℕ):ℚ := ∏ j ∈ Finset.range s, (a+j)
theorem riseE_succ (a:ℚ) (s:ℕ):riseE a (s+1) = riseE a s * (a+s):=by
  simp [riseE,Finset.prod_range_succ]
theorem riseE_boundary_nonzero (L s:ℕ) (hs:2*s ≤ L) :
    riseE (1/2-(L:ℚ)/2) s ≠ 0:=by
  unfold riseE
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hj' : 2*j+1 < L:=by have:=Finset.mem_range.mp hj; omega
  have hq:(2:ℚ)*(j:ℚ)+1 < (L:ℚ):=by exact_mod_cast hj'
  linarith
theorem kernelG_even (L s:ℕ) (hs:2*s ≤ L) :
    kernelG L (2*s) = 1/((s.factorial:ℚ)*riseE (1/2-(L:ℚ)/2) s):=by
  induction s with
  | zero => simp [riseE,kernelG_zero]
  | succ s ih =>
    have h:=kernelG_step L (2*s) (by omega)
    rw [ih (by omega)] at h
    have hf:(s.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero s
    have hr:=riseE_boundary_nonzero L s (by omega)
    have hlt:(2:ℚ)*(s:ℚ)+1 < (L:ℚ):=by exact_mod_cast (show 2*s+1<L by omega)
    have hz:1/2-(L:ℚ)/2+(s:ℚ) ≠ 0:=by linarith
    have hn:(s:ℚ)+1 ≠ 0:=by positivity
    rw [show 2*(s+1)=2*s+2 by omega, riseE_succ,Nat.factorial_succ]
    have hD:(s.factorial:ℚ)*riseE (1/2-(L:ℚ)/2) s ≠ 0:=mul_ne_zero hf hr
    have hc:4*(1/((s.factorial:ℚ)*riseE (1/2-(L:ℚ)/2) s))*((s.factorial:ℚ)*riseE (1/2-(L:ℚ)/2) s) = 4:=by
      rw [mul_assoc, div_mul_cancel₀ _ hD, mul_one]
    have hh:=congrArg (fun z:ℚ => z*((s.factorial:ℚ)*riseE (1/2-(L:ℚ)/2) s)) h
    change _ = 4*(1/((s.factorial:ℚ)*riseE (1/2-(L:ℚ)/2) s))*((s.factorial:ℚ)*riseE (1/2-(L:ℚ)/2) s) at hh
    rw [hc] at hh
    push_cast at hh ⊢
    apply (eq_div_iff (mul_ne_zero (mul_ne_zero hn hf) (mul_ne_zero hr hz))).2
    linear_combination hh/4
end N57.N21.N25
namespace N57.N21.N23
def fall (a:ℚ) (n:ℕ):ℚ := ∏ j ∈ Finset.range n, (a-(j:ℚ))
def gb (a:ℚ) (n:ℕ):ℚ:=fall a n / (n.factorial:ℚ)
@[simp] theorem fall_zero (a:ℚ):fall a 0 = 1:=by simp [fall]
@[simp] theorem gb_zero (a:ℚ):gb a 0 = 1:=by simp [gb]
theorem fall_succ (a:ℚ) (n:ℕ):fall a (n+1) = fall a n*(a-n):=by
  simp [fall, Finset.prod_range_succ]
theorem fall_shift (a:ℚ) (n:ℕ):fall (a+1) (n+1) = (a+1)*fall a n:=by
  induction n with
  | zero => simp [fall_succ]
  | succ n ih =>
    rw [fall_succ (a+1) (n+1), ih, fall_succ a n]
    push_cast
    ring
theorem gb_pascal (a:ℚ) (n:ℕ):gb (a+1) (n+1) = gb a (n+1)+gb a n:=by
  have hn:(n.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero n
  have hn1:(n:ℚ)+1 ≠ 0:=by positivity
  unfold gb
  rw [fall_shift, fall_succ a n, Nat.factorial_succ]
  push_cast
  field_simp [hn, hn1] <;> ring
theorem gb_nat (a n:ℕ):gb (a:ℚ) n = (a.choose n:ℚ):=by
  induction a generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ n =>
      have hf:fall 0 (n+1) = 0:=by
        unfold fall
        exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega:0 < n+1)) (by norm_num)
      simp [gb, hf]
  | succ a ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.cast_succ, gb_pascal, ih, ih, Nat.choose_succ_succ]
      push_cast
      ring
end N57.N21.N23
namespace N57.N21.N24
open N57.N21.N23
theorem gb_step (a:ℚ) (n:ℕ) :
    ((n:ℚ)+1)*gb a (n+1) = (a-n)*gb a n:=by
  have hf:(n.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero n
  have hn:(n:ℚ)+1 ≠ 0:=by positivity
  unfold gb
  rw [fall_succ, Nat.factorial_succ]
  push_cast
  field_simp [hf,hn] <;> ring
theorem gb_vandermonde (a b:ℚ) (n:ℕ) :
    (∑ k ∈ Finset.range (n+1), gb a k * gb b (n-k)) = gb (a+b) n:=by
  exact conv_vandermonde (gb a) (gb b) (gb (a+b)) a b
    (gb_zero _) (gb_zero _) (gb_zero _) (gb_step _) (gb_step _) (gb_step _) n
def rising (a:ℚ) (n:ℕ):ℚ := ∏ j ∈ Finset.range n, (a+j)
theorem rising_succ (a:ℚ) (n:ℕ):rising a (n+1) = rising a n*(a+n):=by
  simp [rising, Finset.prod_range_succ]
theorem rising_reverse (a:ℚ) (n:ℕ):rising a n = fall (a+n-1) n:=by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    rw [rising_succ, ih]
    have h:a+((n+1:ℕ):ℚ)-1 = (a+(n:ℚ)-1)+1:=by push_cast; ring
    rw [h, fall_shift]
    ring
theorem gb_rising (a:ℚ) (n:ℕ):gb (a+n-1) n = rising a n/(n.factorial:ℚ):=by
  unfold gb
  rw [rising_reverse]
theorem chu_scaled (a:ℚ) (s:ℕ) :
    (∑ k ∈ Finset.range (s+1), (s.choose k:ℚ)*
      (rising (a+k) (s-k)/((s-k).factorial:ℚ))) =
      rising (a+s) s/(s.factorial:ℚ):=by
  calc
    _ = ∑ k ∈ Finset.range (s+1), gb (s:ℚ) k * gb (a+s-1) (s-k):=by
      apply Finset.sum_congr rfl
      intro k hk
      have hle:k ≤ s:=by have:=Finset.mem_range.mp hk; omega
      have h:a+(k:ℚ)+((s-k:ℕ):ℚ)-1 = a+s-1:=by rw [Nat.cast_sub hle]; ring
      rw [gb_nat, ← h, gb_rising]
    _ = gb ((s:ℚ)+(a+s-1)) s:=gb_vandermonde _ _ _
    _ = _:=by
      rw [show (s:ℚ)+(a+s-1) = (a+s)+(s:ℚ)-1 by ring, gb_rising]
end N57.N21.N24
namespace N57.N21.N25
open N57.N21.N23 N57.N21.N24
theorem rising_add (a:ℚ) (s t:ℕ):rising a (s+t) = rising a s * rising (a+s) t:=by
  induction t with
  | zero => simp [rising]
  | succ t ih =>
    rw [show s+(t+1)=(s+t)+1 by omega,rising_succ,ih,rising_succ]
    push_cast
    ring
theorem chu_reciprocal (a:ℚ) (s:ℕ) (ha:∀ k ≤ s, rising a k ≠ 0) :
    (∑ k ∈ Finset.range (s+1), 1/((k.factorial:ℚ)*rising a k*((s-k).factorial:ℚ)^2)) =
      rising (a+s) s / ((s.factorial:ℚ)^2*rising a s):=by
  have hf:(s.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero s
  have hD:(s.factorial:ℚ)*rising a s ≠ 0:=mul_ne_zero hf (ha s le_rfl)
  apply (mul_left_cancel₀ hD)
  calc
    _ = ∑ k ∈ Finset.range (s+1), (s.choose k:ℚ)* (rising (a+k) (s-k)/((s-k).factorial:ℚ)):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hle:k ≤ s:=by have:=Finset.mem_range.mp hk; omega
      have hkf:(k.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero k
      have hsf:((s-k).factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero (s-k)
      have hfact:(s.choose k:ℚ)*(k.factorial:ℚ)*((s-k).factorial:ℚ) = (s.factorial:ℚ):=by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
      have hr:rising a s = rising a k * rising (a+k) (s-k):=by
        simpa [Nat.add_sub_of_le hle] using rising_add a k (s-k)
      rw [hr,← hfact]
      field_simp [hkf,hsf,ha k hle] <;> ring
    _ = rising (a+s) s/(s.factorial:ℚ):=chu_scaled a s
    _ = _:=by field_simp [hf,ha s le_rfl] <;> ring
def coeffD (L s:ℕ):ℚ :=
  fall ((L:ℚ)/2) (2*s)/(s.factorial:ℚ)^2 *
    (rising (1/2-(L:ℚ)/2+s) s / rising (1/2-(L:ℚ)/2) s)
theorem coeffD_cutoff (L s:ℕ) (hs:2*s ≤ L) (hh:L < 4*s):coeffD L s = 0:=by
  by_cases he:L%2=0
  · have hL:(L:ℚ)/2 = ((L/2:ℕ):ℚ):=by
      have h:L=2*(L/2):=by omega
      have hq:(L:ℚ)=2*((L/2:ℕ):ℚ):=by exact_mod_cast h
      linarith
    have hz:fall ((L:ℚ)/2) (2*s) = 0:=by
      unfold fall
      exact Finset.prod_eq_zero (Finset.mem_range.mpr (show L/2 < 2*s by omega)) (by rw [hL,sub_self])
    simp [coeffD,hz]
  · have hL:(L:ℚ)/2 = ((L/2:ℕ):ℚ)+1/2:=by
      have h:L=2*(L/2)+1:=by omega
      have hq:(L:ℚ)=2*((L/2:ℕ):ℚ)+1:=by exact_mod_cast h
      linarith
    have hz:rising (1/2-(L:ℚ)/2+s) s = 0:=by
      unfold rising
      apply Finset.prod_eq_zero (Finset.mem_range.mpr (show L/2-s < s by omega))
      rw [hL,Nat.cast_sub (show s≤L/2 by omega)]
      ring
    unfold coeffD
    rw [hz, zero_div, mul_zero]
end N57.N21.N25
namespace N57.N21.N26
open N57.N21.N23 N57.N21.N24 N57.N21.N25
def evenArray (B:ℕ → ℚ) (n:ℕ):ℚ :=
  if n % 2 = 0 then B (n/2) else 0
theorem evenArray_even (B:ℕ → ℚ) (s:ℕ):evenArray B (2*s) = B s:=by
  unfold evenArray
  rw [if_pos (by omega:(2*s)%2=0), show 2*s/2=s by omega]
theorem evenArray_odd (B:ℕ → ℚ) (s:ℕ):evenArray B (2*s+1) = 0:=by
  unfold evenArray
  rw [if_neg (by omega:¬(2*s+1)%2=0)]
theorem sum_even_terms (f:ℕ → ℚ) (s:ℕ) (h:∀ j < s, f (2*j+1)=0) :
    (∑ j ∈ Finset.range (2*s+1), f j) = ∑ j ∈ Finset.range (s+1), f (2*j):=by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show 2*(s+1)+1=(2*s+1)+2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih (fun j hj => h j (by omega)), h s (by omega), add_zero, Finset.sum_range_succ]
    simp only [Nat.mul_succ, Nat.add_assoc]
    change _ = ∑ x ∈ Finset.range ((s+1)+1), f (2*x)
    simp only [Finset.sum_range_succ, Nat.mul_succ]
theorem conv_even_support (A B:ℕ → ℚ) (s:ℕ) (hA:∀ j < s, A (2*j+1)=0) :
    conv A (evenArray B) (2*s) = ∑ j ∈ Finset.range (s+1), A (2*j)*B (s-j):=by
  unfold conv
  rw [sum_even_terms (fun j => A j * evenArray B (2*s-j)) s (fun j hj => by rw [hA j hj,zero_mul])]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ s:=by have:=Finset.mem_range.mp hj; omega
  rw [show 2*s-2*j=2*(s-j) by omega,evenArray_even]
theorem conv_odd_support (A B:ℕ → ℚ) (s:ℕ) (hA:∀ j ≤ s, A (2*j+1)=0) :
    conv A (evenArray B) (2*s+1) = 0:=by
  unfold conv
  apply Finset.sum_eq_zero
  intro j hj
  have hj' : j ≤ 2*s+1:=by have:=Finset.mem_range.mp hj; omega
  by_cases he:j%2=0
  · have h:2*s+1-j=2*((2*s+1-j)/2)+1:=by omega
    rw [h,evenArray_odd,mul_zero]
  · have h:j=2*(j/2)+1:=by omega
    have hz:A j=0:=by rw [h]; exact hA (j/2) (by omega)
    rw [hz,zero_mul]
def bessel (n:ℕ):ℚ:=evenArray (fun s => 1/(s.factorial:ℚ)^2) n
def transformedCoeff (L j:ℕ):ℚ :=
  fall ((L:ℚ)/2) j * conv (kernelG L) bessel j
theorem transformedCoeff_odd (L s:ℕ) (hs:2*s+1≤L):transformedCoeff L (2*s+1)=0:=by
  unfold transformedCoeff bessel
  rw [conv_odd_support _ _ s (fun j hj => kernelG_odd L j (by omega)),mul_zero]
theorem transformedCoeff_even (L s:ℕ) (hs:2*s≤L):transformedCoeff L (2*s)=coeffD L s:=by
  unfold transformedCoeff bessel
  rw [conv_even_support _ _ s (fun j hj => kernelG_odd L j (by omega))]
  have hsum:(∑ j ∈ Finset.range (s+1), kernelG L (2*j)*(1/((s-j).factorial:ℚ)^2)) =
      ∑ j ∈ Finset.range (s+1), 1/((j.factorial:ℚ)*rising (1/2-(L:ℚ)/2) j*((s-j).factorial:ℚ)^2):=by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ s:=by
      have hjlt:=Finset.mem_range.mp hj
      omega
    rw [kernelG_even L j (by omega)]
    change 1/((j.factorial:ℚ)*rising (1/2-(L:ℚ)/2) j)*(1/((s-j).factorial:ℚ)^2) = _
    rw [div_mul_div_comm,one_mul]
  rw [hsum,chu_reciprocal (1/2-(L:ℚ)/2) s (fun k hk => by
    exact riseE_boundary_nonzero L k (by omega))]
  unfold coeffD
  rw [div_mul_div_comm] <;> ring
theorem transformedCoeff_cutoff (L j:ℕ) (hj:j≤L) (hh:L<2*j):transformedCoeff L j=0:=by
  by_cases he:j%2=0
  · have h:j=2*(j/2):=by omega
    rw [h,transformedCoeff_even L (j/2) (by omega)]
    exact coeffD_cutoff L (j/2) (by omega) (by omega)
  · have h:j=2*(j/2)+1:=by omega
    rw [h]
    exact transformedCoeff_odd L (j/2) (by omega)
end N57.N21.N26
namespace N57.N21.N26
open N57.N21.N23
theorem triangle_swap (f:ℕ → ℕ → ℚ) (n:ℕ) :
    (∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n-i+1), f i j) =
      ∑ j ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n-j+1), f i j:=by
  have hrow (i:ℕ) (hi:i≤n) :
      (∑ j ∈ Finset.range (n-i+1), f i j) =
        ∑ j ∈ Finset.range (n+1), if i+j≤n then f i j else 0:=by
    calc
      _ = ∑ j ∈ Finset.range (n-i+1), if i+j≤n then f i j else 0:=by
        apply Finset.sum_congr rfl
        intro j hj
        rw [if_pos (by have:=Finset.mem_range.mp hj; omega)]
      _ = _:=by
        apply Finset.sum_subset
        · intro j hj
          apply Finset.mem_range.mpr
          have:=Finset.mem_range.mp hj
          omega
        · intro j hj hnot
          have hnot' : ¬j<n-i+1:=fun h => hnot (Finset.mem_range.mpr h)
          rw [if_neg (by omega)]
  calc
    _ = ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1), if i+j≤n then f i j else 0:=by
      apply Finset.sum_congr rfl
      intro i hi
      exact hrow i (by have:=Finset.mem_range.mp hi; omega)
    _ = ∑ j ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n+1), if i+j≤n then f i j else 0:=by
      rw [Finset.sum_comm]
    _ = _:=by
      apply Finset.sum_congr rfl
      intro j hj
      calc
        _ = ∑ i ∈ Finset.range (n-j+1), if i+j≤n then f i j else 0:=by
          symm
          apply Finset.sum_subset
          · intro i hi
            apply Finset.mem_range.mpr
            have:=Finset.mem_range.mp hi
            omega
          · intro i hi hnot
            have hnot' : ¬i<n-j+1:=fun h => hnot (Finset.mem_range.mpr h)
            rw [if_neg (by omega)]
        _ = _:=by
          apply Finset.sum_congr rfl
          intro i hi
          rw [if_pos (by have:=Finset.mem_range.mp hi; have:=Finset.mem_range.mp hj; omega)]
theorem conv_comm (A B:ℕ → ℚ) (n:ℕ):conv A B n=conv B A n:=by
  unfold conv
  have hr:(∑ k ∈ Finset.range (n+1), B (n-k)*A (n-(n-k))) =
      ∑ k ∈ Finset.range (n+1), B k*A (n-k):=by
    simpa [Nat.add_sub_cancel] using
      (Finset.sum_range_reflect (fun k:ℕ => B k*A (n-k)) (n+1))
  rw [← hr]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k≤n:=by have:=Finset.mem_range.mp hk; omega
  rw [show n-(n-k)=k by omega,mul_comm]
theorem conv_assoc (A B C:ℕ → ℚ) (n:ℕ) :
    conv A (fun j => conv B C j) n = conv (fun j => conv A B j) C n:=by
  have hswap (X Y Z:ℕ → ℚ) :
      conv X (fun j => conv Y Z j) n = conv Y (fun j => conv X Z j) n:=by
    unfold conv
    simp only [Finset.mul_sum]
    calc
      _ = ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n-i+1), X i*Y j*Z (n-i-j):=by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = ∑ j ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n-j+1), X i*Y j*Z (n-i-j):=triangle_swap _ n
      _ = _:=by
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro i hi
        rw [show n-i-j=n-j-i by omega]
        ring
  calc
    _ = conv A (fun j => conv C B j) n:=by congr 1; funext j; exact conv_comm B C j
    _ = conv C (fun j => conv A B j) n:=hswap A C B
    _ = _:=conv_comm _ _ _
def expArray (a:ℚ) (n:ℕ):ℚ:=a^n/(n.factorial:ℚ)
theorem expArray_step (a:ℚ) (n:ℕ):((n:ℚ)+1)*expArray a (n+1)=a*expArray a n:=by
  unfold expArray
  rw [pow_succ,Nat.factorial_succ]
  push_cast
  have hf:(n.factorial:ℚ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  have hn:(n:ℚ)+1≠0:=by positivity
  field_simp [hf,hn] <;> ring
theorem exp_conv (a b:ℚ) (n:ℕ):conv (expArray a) (expArray b) n=expArray (a+b) n:=by
  induction n with
  | zero => simp [conv,expArray]
  | succ n ih =>
    have h:=conv_weight (expArray a) (expArray b) n
    have hA:(∑ k ∈ Finset.range (n+1), ((k:ℚ)+1)*expArray a (k+1)*expArray b (n-k)) = a*conv (expArray a) (expArray b) n:=by
      unfold conv
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [expArray_step]
      ring
    have hB:(∑ k ∈ Finset.range (n+1), ((n:ℚ)-(k:ℚ)+1)*expArray a k*expArray b (n+1-k)) = b*conv (expArray a) (expArray b) n:=by
      unfold conv
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k≤n:=by have:=Finset.mem_range.mp hk; omega
      have he:=expArray_step b (n-k)
      rw [Nat.cast_sub hk',show n-k+1=n+1-k by omega] at he
      linear_combination expArray a k*he
    rw [hA,hB,ih] at h
    have hh:=expArray_step (a+b) n
    have hn:(n:ℚ)+1≠0:=by positivity
    apply mul_left_cancel₀ hn
    linear_combination h-hh
theorem conv_exp_zero (A:ℕ → ℚ) (n:ℕ):conv A (expArray 0) n=A n:=by
  unfold conv
  rw [Finset.sum_range_succ]
  have hz:(∑ k ∈ Finset.range n, A k*expArray 0 (n-k))=0:=by
    apply Finset.sum_eq_zero
    intro k hk
    have hn:n-k≠0:=by have:=Finset.mem_range.mp hk; omega
    simp [expArray,zero_pow hn]
  rw [hz]
  simp [expArray]
theorem conv_exp_cancel (A:ℕ → ℚ) (a:ℚ) (n:ℕ) :
    conv (fun j => conv A (expArray a) j) (expArray (-a)) n=A n:=by
  rw [← conv_assoc]
  have he:(fun j => conv (expArray a) (expArray (-a)) j)=expArray 0:=by
    funext j
    rw [exp_conv,add_neg_cancel]
  rw [he,conv_exp_zero]
end N57.N21.N26
namespace N57.N21.N26
open N57.N21.N23 N57.N21.N24
def centralA (n:ℕ):ℚ:=((2*n).factorial:ℚ)/(n.factorial:ℚ)^3
theorem centralA_step (n:ℕ):((n:ℚ)+1)^2*centralA (n+1)=4*((n:ℚ)+1/2)*centralA n:=by
  unfold centralA
  rw [show 2*(n+1)=(2*n+1)+1 by omega,Nat.factorial_succ (2*n+1),Nat.factorial_succ (2*n),Nat.factorial_succ n]
  push_cast
  have hf:(n.factorial:ℚ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  have hn:(n:ℚ)+1≠0:=by positivity
  field_simp [hf,hn] <;> ring
def centralG (n:ℕ):ℚ:=conv centralA expMinusTwo n
theorem centralG_zero:centralG 0=1:=by norm_num [centralG,conv,centralA,expMinusTwo]
theorem centralG_one:centralG 1=0:=by norm_num [centralG,conv,centralA,expMinusTwo,Finset.sum_range_succ]
theorem centralG_step (n:ℕ):((n:ℚ)+2)^2*centralG (n+2)=4*centralG n:=by
  have hh:=kummer_convolution centralA expMinusTwo (-1/2) (n+1)
    (fun k hk => by have h:=centralA_step k; linear_combination h) expMinusTwo_step
  rw [kummer_rhs centralA expMinusTwo n expMinusTwo_step] at hh
  push_cast at hh
  unfold centralG
  linear_combination hh
theorem centralG_odd (s:ℕ):centralG (2*s+1)=0:=by
  induction s with
  | zero => simpa using centralG_one
  | succ s ih =>
    have h:=centralG_step (2*s+1)
    rw [ih,mul_zero] at h
    have hn:((↑(2*s+1:ℕ):ℚ)+2)^2≠0:=by positivity
    have hz:=(mul_eq_zero.mp h).resolve_left hn
    simpa only [show 2*(s+1)+1=2*s+1+2 by omega] using hz
theorem centralG_even (s:ℕ):centralG (2*s)=1/(s.factorial:ℚ)^2:=by
  induction s with
  | zero => simpa using centralG_zero
  | succ s ih =>
    have h:=centralG_step (2*s)
    rw [ih] at h
    have hf:(s.factorial:ℚ)≠0:=by exact_mod_cast Nat.factorial_ne_zero s
    have hn:(s:ℚ)+1≠0:=by positivity
    rw [show 2*(s+1)=2*s+2 by omega,Nat.factorial_succ]
    push_cast at h ⊢
    apply (eq_div_iff (pow_ne_zero 2 (mul_ne_zero hn hf))).2
    field_simp [hf] at h
    linear_combination h/4
theorem centralG_explicit (n:ℕ):centralG n=if n%2=0 then 1/((n/2).factorial:ℚ)^2 else 0:=by
  by_cases he:n%2=0
  · rw [if_pos he]
    have h:n=2*(n/2):=by omega
    exact (congrArg centralG h).trans (centralG_even (n/2))
  · rw [if_neg he]
    have h:n=2*(n/2)+1:=by omega
    rw [h]
    exact centralG_odd (n/2)
end N57.N21.N26
namespace N57.N21.N26
open N57.N21.N23 N57.N21.N24 N57.N21.N25
def signArray (A:ℕ → ℚ) (n:ℕ):ℚ:=(-1:ℚ)^n*A n
theorem conv_sign (A B:ℕ → ℚ) (n:ℕ) :
    conv (signArray A) (signArray B) n=signArray (fun j => conv A B j) n:=by
  unfold conv signArray
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k≤n:=by have:=Finset.mem_range.mp hk; omega
  have hp:(-1:ℚ)^k*(-1:ℚ)^(n-k)=(-1:ℚ)^n:=by
    rw [← pow_add,Nat.add_sub_of_le hk']
  linear_combination A k*B (n-k)*hp
theorem sign_expMinusTwo:signArray expMinusTwo=expArray 2:=by
  funext n
  unfold signArray expMinusTwo expArray
  rw [← mul_div_assoc,← mul_pow]
  norm_num
theorem centralG_eq_bessel:centralG=bessel:=by
  funext n
  exact centralG_explicit n
theorem sign_bessel:signArray bessel=bessel:=by
  funext n
  by_cases he:n%2=0
  · have h:n=2*(n/2):=by omega
    have hp:(-1:ℚ)^n=1:=by
      calc
        _ = (-1:ℚ)^(2*(n/2)):=congrArg (fun m:ℕ => (-1:ℚ)^m) h
        _ = _:=by rw [pow_mul]; norm_num
    unfold signArray
    rw [hp,one_mul]
  · unfold signArray bessel evenArray
    rw [if_neg he,mul_zero]
theorem signed_central_convolution (n:ℕ) :
    signArray centralA n=conv expMinusTwo bessel n:=by
  have h:(fun j => conv (signArray centralA) (expArray 2) j)=bessel:=by
    funext j
    rw [← sign_expMinusTwo,conv_sign]
    change signArray centralG j=bessel j
    rw [centralG_eq_bessel,sign_bessel]
  have hh:=conv_exp_cancel (signArray centralA) 2 n
  rw [h] at hh
  have he:expArray (-(2:ℚ))=expMinusTwo:=rfl
  rw [he,conv_comm] at hh
  exact hh.symm
def directCoeff (L j:ℕ):ℚ :=
  fall ((L:ℚ)/2) j * conv (kernelA L) (signArray centralA) j
theorem directCoeff_eq_transformed (L j:ℕ):directCoeff L j=transformedCoeff L j:=by
  unfold directCoeff transformedCoeff kernelG
  have hh:signArray centralA=(fun n => conv expMinusTwo bessel n):=by
    funext n
    exact signed_central_convolution n
  rw [hh,conv_assoc]
theorem directCoeff_even (L s:ℕ) (hs:2*s≤L):directCoeff L (2*s)=coeffD L s:=by
  rw [directCoeff_eq_transformed]
  exact transformedCoeff_even L s hs
theorem directCoeff_odd (L s:ℕ) (hs:2*s+1≤L):directCoeff L (2*s+1)=0:=by
  rw [directCoeff_eq_transformed]
  exact transformedCoeff_odd L s hs
theorem directCoeff_cutoff (L j:ℕ) (hj:j≤L) (hh:L<2*j):directCoeff L j=0:=by
  rw [directCoeff_eq_transformed]
  exact transformedCoeff_cutoff L j hj hh
end N57.N21.N26
open Polynomial
namespace N57.N21.N27
noncomputable section
def lin {R:Type*} [CommRing R] (a:R):Polynomial R:=C a * X + 1
theorem lin_expand {R:Type*} [CommRing R] (a:R) (m:ℕ) :
    lin a ^ m = ∑ j ∈ Finset.range (m+1), C ((m.choose j:R)*a^j)*X^j:=by
  unfold lin
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [one_pow, mul_one, mul_pow, map_mul, map_pow, C_eq_natCast]
  ring
theorem lin_coeff {R:Type*} [CommRing R] (a:R) (m n:ℕ) :
    (lin a ^ m).coeff n = (m.choose n:R)*a^n:=by
  rw [lin_expand, Polynomial.finsetSum_coeff]
  by_cases h:n ≤ m
  · rw [Finset.sum_eq_single n]
    · simp only [Polynomial.coeff_C_mul_X_pow, if_pos rfl] <;> simp
    · intro j hj hne
      simp only [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hne)]
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim
  · have hz:m.choose n = 0:=Nat.choose_eq_zero_of_lt (by omega)
    rw [hz, Nat.cast_zero, zero_mul]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hne:j ≠ n:=by omega
    simp only [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hne)]
theorem quadratic_poly (m:ℕ) :
    lin ((X:Polynomial ℚ)^2)^m * lin (1:Polynomial ℚ)^m =
      ((lin (X:Polynomial ℚ))^2 + C (((X:Polynomial ℚ)-1)^2)*X)^m:=by
  rw [← mul_pow]
  congr 1
  unfold lin
  simp only [C_pow, C_1, one_mul, map_pow, map_sub, map_one]
  ring
theorem outer_shift {R:Type*} [CommRing R] (a b:R) (m n j:ℕ) :
    (((C a*X)^j * (lin b ^ 2)^(m-j)) * (m.choose j:Polynomial R)).coeff n =
      if j ≤ n then (m.choose j:R)*a^j*((2*(m-j)).choose (n-j):R)*b^(n-j) else 0:=by
  have h:((C a*X)^j * (lin b ^ 2)^(m-j)) * (m.choose j:Polynomial R) =
      C ((m.choose j:R)*a^j)*(lin b^(2*(m-j))*X^j):=by
    rw [← pow_mul (lin b) 2 (m-j), mul_pow]
    simp only [map_mul, map_pow, C_eq_natCast]
    ring
  rw [h, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
  by_cases hj:j ≤ n
  · rw [if_pos hj, if_pos hj, lin_coeff]
    ring
  · rw [if_neg hj, if_neg hj, mul_zero]
theorem left_diagonal (m n:ℕ) :
    ((lin ((X:Polynomial ℚ)^2)^m * lin (1:Polynomial ℚ)^m).coeff n).coeff n =
      if n%2=0 then ((m.choose (n/2):ℚ)^2) else 0:=by
  rw [Polynomial.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun ij => (lin ((X:Polynomial ℚ)^2)^m).coeff ij.1 *
      (lin (1:Polynomial ℚ)^m).coeff ij.2) n]
  simp_rw [lin_coeff, one_pow, mul_one]
  rw [Polynomial.finsetSum_coeff]
  have hterm (i:ℕ) :
      (((m.choose i:Polynomial ℚ) * (X^2)^i) * (m.choose (n-i):Polynomial ℚ)).coeff n =
        if 2*i=n then (m.choose i:ℚ)*(m.choose (n-i):ℚ) else 0:=by
    rw [← pow_mul, ← Polynomial.C_eq_natCast, ← Polynomial.C_eq_natCast]
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases he:2*i=n
    · simp [he]
    · simp [he, Ne.symm he]
  simp_rw [hterm]
  by_cases he:n%2=0
  · rw [if_pos he, Finset.sum_eq_single (n/2)]
    · have h2:2*(n/2)=n:=by omega
      rw [if_pos h2, show n-n/2=n/2 by omega]
      ring
    · intro j hj hne
      rw [if_neg (by omega)]
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg (by omega)]
theorem right_diagonal (m n:ℕ) (hm:n ≤ m) :
    ((((lin (X:Polynomial ℚ))^2 + C (((X:Polynomial ℚ)-1)^2)*X)^m).coeff n).coeff n =
      ∑ j ∈ Finset.range (n+1), (m.choose j:ℚ)*(-1:ℚ)^j*((2*j).choose j:ℚ)*((2*m-2*j).choose (n-j):ℚ):=by
  rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
  simp_rw [outer_shift]
  rw [Polynomial.finsetSum_coeff]
  have hterm (j:ℕ) (hj:j ≤ n) :
      (((m.choose j:Polynomial ℚ)*((X-1)^2)^j*((2*(m-j)).choose (n-j):Polynomial ℚ)*X^(n-j)).coeff n) =
      (m.choose j:ℚ)*(-1:ℚ)^j*((2*j).choose j:ℚ)*((2*m-2*j).choose (n-j):ℚ):=by
    have hidx:n-j+j=n:=by omega
    have hidx' : j+(n-j)=n:=by omega
    rw [← pow_mul, ← Polynomial.C_eq_natCast, ← Polynomial.C_eq_natCast]
    rw [Polynomial.coeff_mul_X_pow', if_pos (by omega:n-j ≤ n)]
    rw [show n-(n-j)=j by omega, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul]
    have hminus:(X:Polynomial ℚ)-1 = X+C (-1:ℚ):=by simp [sub_eq_add_neg]
    rw [hminus, Polynomial.coeff_X_add_C_pow, show 2*j-j=j by omega,
      show 2*(m-j)=2*m-2*j by omega]
    ring
  calc
    _ = ∑ j ∈ Finset.range (n+1),
        ((if j ≤ n then (m.choose j:Polynomial ℚ)*((X-1)^2)^j*((2*(m-j)).choose (n-j):Polynomial ℚ)*X^(n-j) else 0).coeff n):=by
          symm
          apply Finset.sum_subset
          · intro j hj
            exact Finset.mem_range.mpr (by have:=Finset.mem_range.mp hj; omega)
          · intro j hj hnot
            have h:¬j ≤ n:=by intro h; exact hnot (Finset.mem_range.mpr (by omega))
            simp [h]
    _ = _:=by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ n:=by have:=Finset.mem_range.mp hj; omega
      rw [if_pos hj']
      exact hterm j hj'
theorem natural_quadratic (m n:ℕ) (hm:n ≤ m) :
    (∑ j ∈ Finset.range (n+1), (m.choose j:ℚ)*(-1:ℚ)^j*((2*j).choose j:ℚ)*((2*m-2*j).choose (n-j):ℚ)) =
      if n%2=0 then ((m.choose (n/2):ℚ)^2) else 0:=by
  rw [← right_diagonal m n hm, ← quadratic_poly, left_diagonal]
end
end N57.N21.N27
namespace N57.N21.N27
open Polynomial N57.N21.N23
noncomputable section
def gbP (a:Polynomial ℚ) (n:ℕ):Polynomial ℚ :=
  C (1/(n.factorial:ℚ)) * ∏ j ∈ Finset.range n, (a-C (j:ℚ))
theorem eval_gbP (x:ℚ) (a:Polynomial ℚ) (n:ℕ) :
    (gbP a n).eval x = gb (a.eval x) n:=by
  unfold gbP gb fall
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub]
  ring
def quadP (n:ℕ):Polynomial ℚ :=
  ∑ j ∈ Finset.range (n+1), gbP X j * C ((-1:ℚ)^j*((2*j).choose j:ℚ)) *
    gbP (2*X-C (2*(j:ℚ))) (n-j)
def diagP (n:ℕ):Polynomial ℚ:=if n%2=0 then gbP X (n/2)^2 else 0
def quad (a:ℚ) (n:ℕ):ℚ :=
  ∑ j ∈ Finset.range (n+1), gb a j*(-1:ℚ)^j*((2*j).choose j:ℚ)*gb (2*a-2*j) (n-j)
def diag (a:ℚ) (n:ℕ):ℚ:=if n%2=0 then gb a (n/2)^2 else 0
theorem eval_quadP (x:ℚ) (n:ℕ):(quadP n).eval x = quad x n:=by
  unfold quadP quad
  simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, eval_gbP, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_ofNat, Polynomial.eval_natCast]
  apply Finset.sum_congr rfl
  intro j hj
  ring
theorem eval_diagP (x:ℚ) (n:ℕ):(diagP n).eval x = diag x n:=by
  unfold diagP diag
  split <;> simp_all [eval_gbP]
theorem quad_nat (m n:ℕ) (hm:n ≤ m) :
    quad (m:ℚ) n = ∑ j ∈ Finset.range (n+1),
      (m.choose j:ℚ)*(-1:ℚ)^j*((2*j).choose j:ℚ)*((2*m-2*j).choose (n-j):ℚ):=by
  unfold quad
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ m:=by have:=Finset.mem_range.mp hj; omega
  have hcast:2*(m:ℚ)-2*(j:ℚ) = ((2*m-2*j:ℕ):ℚ):=by
    rw [Nat.cast_sub (show 2*j ≤ 2*m by omega)]
    push_cast
    ring
  rw [gb_nat, hcast, gb_nat]
theorem quad_rational_of_nat (n:ℕ)
    (h:∀ m:ℕ, n ≤ m →
      (∑ j ∈ Finset.range (n+1), (m.choose j:ℚ)*(-1:ℚ)^j*((2*j).choose j:ℚ)*((2*m-2*j).choose (n-j):ℚ)) =
        if n%2=0 then ((m.choose (n/2):ℚ)^2) else 0) (x:ℚ):quad x n = diag x n:=by
  have hp:quadP n = diagP n:=by
    apply Polynomial.eq_of_infinite_eval_eq
    let f:ℕ → ℚ:=fun m => ((n+m:ℕ):ℚ)
    have hf:Function.Injective f:=by
      intro a b hab
      dsimp [f] at hab
      have he:n+a=n+b:=by exact_mod_cast hab
      omega
    apply (Set.infinite_range_of_injective hf).mono
    intro y hy
    obtain ⟨m,rfl⟩:=hy
    change (quadP n).eval (f m) = (diagP n).eval (f m)
    rw [eval_quadP, eval_diagP]
    dsimp [f]
    rw [quad_nat (n+m) n (by omega), h (n+m) (by omega)]
    unfold diag
    rw [gb_nat]
  rw [← eval_quadP, ← eval_diagP, hp]
end
end N57.N21.N27
namespace N57.N21.N27
theorem triangle_diag (f:ℕ → ℕ → ℚ) (n:ℕ) :
    (∑ r ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n-r+1), f r j) =
      ∑ t ∈ Finset.range (n+1), ∑ r ∈ Finset.range (t+1), f r (t-r):=by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrow:(∑ r ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1-r+1), f r j) =
        (∑ r ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n-r+1), f r j) +
          ∑ r ∈ Finset.range (n+1), f r (n+1-r):=by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      have hle:r ≤ n:=by have:=Finset.mem_range.mp hr; omega
      rw [show n+1-r+1=(n-r+1)+1 by omega, Finset.sum_range_succ,
        show n-r+1=n+1-r by omega]
    change (∑ r ∈ Finset.range ((n+1)+1), ∑ j ∈ Finset.range (n+1-r+1), f r j) =
      ∑ t ∈ Finset.range ((n+1)+1), ∑ r ∈ Finset.range (t+1), f r (t-r)
    rw [Finset.sum_range_succ
      (f:=fun r => ∑ j ∈ Finset.range (n+1-r+1), f r j) (n+1)]
    rw [Finset.sum_range_succ
      (f:=fun t => ∑ r ∈ Finset.range (t+1), f r (t-r)) (n+1)]
    rw [hrow, ih]
    simp only [Nat.sub_self, zero_add, Finset.sum_range_one]
    rw [Finset.sum_range_succ
      (f:=fun r => f r (n+1-r)) (n+1)]
    simp only [Nat.sub_self]
    ring
theorem central_choose_factorial (j:ℕ) :
    ((2*j).choose j:ℚ)/(j.factorial:ℚ)=((2*j).factorial:ℚ)/(j.factorial:ℚ)^3:=by
  have hn:=Nat.choose_mul_factorial_mul_factorial (n:=2*j) (k:=j) (by omega)
  rw [show 2*j-j=j by omega] at hn
  have hc:((2*j).choose j:ℚ)*(j.factorial:ℚ)*(j.factorial:ℚ)=((2*j).factorial:ℚ):=by exact_mod_cast hn
  have hf:(j.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero j
  apply (div_eq_div_iff hf (pow_ne_zero 3 hf)).2
  linear_combination (j.factorial:ℚ)*hc
end N57.N21.N27
namespace N57.N21.N22
theorem cancel_odd (L:ℕ) (hL:L % 2 = 1) (v:ℕ → ℚ)
    (hv:∀ l ≤ L, v (L-l) = v l) :
    ∑ l ∈ Finset.range (L+1), (-1:ℚ)^l * v l = 0:=by
  let S:ℚ := ∑ l ∈ Finset.range (L+1), (-1:ℚ)^l * v l
  have hneg:(-1:ℚ)^L = -1:=by
    have he:L = 2*(L/2)+1:=by omega
    conv_lhs => rw [he, pow_add, pow_mul]
    norm_num
  have hreflect : ∑ l ∈ Finset.range (L+1), (-1:ℚ)^(L-l)*v (L-l) = S:=by
    simpa [S, Nat.add_sub_cancel] using
      (Finset.sum_range_reflect (fun l:ℕ => (-1:ℚ)^l*v l) (L+1))
  have hterm (l:ℕ) (hl:l ∈ Finset.range (L+1)) :
      (-1:ℚ)^(L-l)*v (L-l) = -((-1:ℚ)^l*v l):=by
    have hle:l ≤ L:=by simp only [Finset.mem_range] at hl; omega
    have hpow:(-1:ℚ)^(L-l)*(-1:ℚ)^l = -1:=by
      rw [← pow_add, Nat.sub_add_cancel hle, hneg]
    have hsquare:((-1:ℚ)^l)^2 = 1:=by
      rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    rw [hv l hle]
    calc
      (-1:ℚ)^(L-l)*v l = ((-1:ℚ)^(L-l)*(-1:ℚ)^l)*(-1:ℚ)^l*v l:=by
        calc
          _ = (-1:ℚ)^(L-l)*(((-1:ℚ)^l)^2)*v l:=by rw [hsquare, mul_one]
          _ = _:=by ring
      _ = _:=by rw [hpow]; ring
  have hS:S = -S:=by
    calc
      S = ∑ l ∈ Finset.range (L+1), (-1:ℚ)^(L-l)*v (L-l):=hreflect.symm
      _ = ∑ l ∈ Finset.range (L+1), -((-1:ℚ)^l*v l):=Finset.sum_congr rfl hterm
      _ = -S:=by rw [Finset.sum_neg_distrib]
  change S = 0
  linarith
end N57.N21.N22
open scoped BigOperators
namespace N57.N21.N23
def basis (L j l:ℕ):ℚ :=
  if j ≤ l ∧ l ≤ L-j then (Nat.choose (L-2*j) (l-j):ℚ) else 0
theorem basis_reflect (L j l:ℕ) (hj:2*j ≤ L) (hl:l ≤ L) :
    basis L j (L-l) = basis L j l:=by
  have hs:(j ≤ L-l ∧ L-l ≤ L-j) ↔ (j ≤ l ∧ l ≤ L-j):=by omega
  unfold basis
  by_cases h:j ≤ l ∧ l ≤ L-j
  · simp only [if_pos h, if_pos (hs.mpr h)]
    have hk:l-j ≤ L-2*j:=by omega
    have he:L-l-j = (L-2*j)-(l-j):=by omega
    rw [he]
    congr 1
    first | exact Nat.choose_symm hk | exact (Nat.choose_symm hk).symm | exact?
  · simp only [if_neg h, if_neg (fun hh => h (hs.mp hh))]
theorem basis_sum_reflect (L n l:ℕ) (hl:l ≤ L) (d:ℕ → ℚ)
    (hd:∀ j < n, 2*j ≤ L) :
    (∑ j ∈ Finset.range n, d j * basis L j (L-l)) =
      ∑ j ∈ Finset.range n, d j * basis L j l:=by
  apply Finset.sum_congr rfl
  intro j hj
  rw [basis_reflect L j l (hd j (Finset.mem_range.mp hj)) hl]
theorem weighted_reflect (L l:ℕ) (hl:l ≤ L) (v:ℕ → ℚ)
    (hv:v (L-l) = v l) :
    (Nat.choose L (L-l):ℚ) * v (L-l) = (Nat.choose L l:ℚ) * v l:=by
  have h:Nat.choose L (L-l) = Nat.choose L l:=by
    first | exact Nat.choose_symm hl | exact (Nat.choose_symm hl).symm | exact?
  rw [h, hv]
end N57.N21.N23
namespace N57.N21.N27
open N57.N21.N23 N57.N21.N26
theorem quad_rational (x:ℚ) (n:ℕ):quad x n = diag x n :=
  quad_rational_of_nat n (fun m hm => natural_quadratic m n hm) x
theorem fall_split (a:ℚ) (r j:ℕ):fall a (r+j) = fall a r * fall (a-r) j:=by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, fall_succ, ih, fall_succ]
    push_cast
    ring
def W (L l:ℕ):ℚ :=
  ∑ r ∈ Finset.range (l+1), N24.kernelA L r * fall ((L:ℚ)/2) r * diag ((L:ℚ)/2-r) (l-r)
theorem W_direct (L l:ℕ):W L l =
    ∑ t ∈ Finset.range (l+1), directCoeff L t * gb ((L:ℚ)-2*t) (l-t):=by
  let N:ℚ:=(L:ℚ)/2
  let f:ℕ → ℕ → ℚ:=fun r j => N24.kernelA L r * fall N r *
    (gb (N-r) j * (-1:ℚ)^j * ((2*j).choose j:ℚ) * gb (2*(N-r)-2*j) (l-r-j))
  calc
    W L l = ∑ r ∈ Finset.range (l+1), ∑ j ∈ Finset.range (l-r+1), f r j:=by
      unfold W
      apply Finset.sum_congr rfl
      intro r hr
      change N24.kernelA L r * fall N r * diag (N-r) (l-r) = _
      rw [← quad_rational, quad, Finset.mul_sum] <;> rfl
    _ = ∑ t ∈ Finset.range (l+1), ∑ r ∈ Finset.range (t+1), f r (t-r):=triangle_diag f l
    _ = _:=by
      apply Finset.sum_congr rfl
      intro t ht
      have ht' : t ≤ l:=by have:=Finset.mem_range.mp ht; omega
      unfold directCoeff conv
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r hr
      have hr' : r ≤ t:=by have:=Finset.mem_range.mp hr; omega
      have hs:r+(t-r)=t:=by omega
      have hfall:fall N r * fall (N-r) (t-r) = fall N t:=by
        rw [← fall_split, hs]
      have harg:2*(N-(r:ℚ))-2*((t-r:ℕ):ℚ) = (L:ℚ)-2*(t:ℚ):=by
        dsimp [N]
        rw [Nat.cast_sub hr']
        ring
      have hidx:l-r-(t-r)=l-t:=by omega
      have hcentral:((2*(t-r)).choose (t-r):ℚ)/((t-r).factorial:ℚ)=centralA (t-r) :=
        central_choose_factorial (t-r)
      dsimp only [f, signArray]
      rw [harg,hidx]
      unfold gb
      have hf:((t-r).factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero (t-r)
      calc
        _ = N24.kernelA L r * (fall N r * fall (N-r) (t-r)) * (-1:ℚ)^(t-r) *
            (((2*(t-r)).choose (t-r):ℚ)/((t-r).factorial:ℚ)) *
            (fall ((L:ℚ)-2*t) (l-t)/((l-t).factorial:ℚ)):=by ring
        _ = _:=by rw [hfall,hcentral] <;> ring
theorem W_basis (L l:ℕ) (hl:l ≤ L):W L l =
    ∑ j ∈ Finset.range (L+1), directCoeff L j * basis L j l:=by
  rw [W_direct]
  have hterm (j:ℕ) (hj:j ≤ l) :
      directCoeff L j * gb ((L:ℚ)-2*j) (l-j) = directCoeff L j * basis L j l:=by
    by_cases hc:2*j ≤ L
    · have hcast:(L:ℚ)-2*(j:ℚ)=((L-2*j:ℕ):ℚ):=by
        rw [Nat.cast_sub hc]
        push_cast
        ring
      rw [hcast, gb_nat]
      unfold basis
      by_cases hs:l ≤ L-j
      · rw [if_pos ⟨hj,hs⟩]
      · rw [if_neg (fun h => hs h.2), Nat.choose_eq_zero_of_lt (by omega:L-2*j < l-j), Nat.cast_zero]
    · rw [directCoeff_cutoff L j (by omega) (by omega),zero_mul,zero_mul]
  calc
    _ = ∑ j ∈ Finset.range (l+1), directCoeff L j * basis L j l:=by
      apply Finset.sum_congr rfl
      intro j hj
      exact hterm j (by have:=Finset.mem_range.mp hj; omega)
    _ = _:=by
      apply Finset.sum_subset
      · intro j hj
        exact Finset.mem_range.mpr (by have:=Finset.mem_range.mp hj; omega)
      · intro j hj hnot
        have hn:¬j ≤ l:=by intro h; exact hnot (Finset.mem_range.mpr (by omega))
        simp [basis, hn]
theorem W_reflect (L l:ℕ) (hl:l ≤ L):W L (L-l) = W L l:=by
  rw [W_basis L (L-l) (by omega), W_basis L l hl]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ L:=by have:=Finset.mem_range.mp hj; omega
  by_cases hc:2*j ≤ L
  · rw [basis_reflect L j l hc hl]
  · rw [directCoeff_cutoff L j hj' (by omega),zero_mul,zero_mul]
theorem W_odd_cancel (L:ℕ) (hL:L%2=1) :
    ∑ l ∈ Finset.range (L+1), (-1:ℚ)^l*((L.choose l:ℚ)*W L l)=0:=by
  apply N57.N21.N22.cancel_odd L hL
  intro l hl
  exact weighted_reflect L l hl (W L) (W_reflect L l hl)
end N57.N21.N27
namespace N57.N21.N28
open N57.N21.N23 N57.N21.N27
def lowerTerm (L r i:ℕ):ℚ :=
  4^r * fall ((L:ℚ)/2) (r+i)^2 * fall ((L:ℚ)-r) (2*i) /
    ((r.factorial:ℚ)*((r+2*i).factorial:ℚ)*(i.factorial:ℚ)^2)
theorem weighted_W_even (L r i:ℕ) (h:r+2*i ≤ L) :
    (L.choose (r+2*i):ℚ) *
      (N24.kernelA L r * fall ((L:ℚ)/2) r * diag ((L:ℚ)/2-r) (r+2*i-r)) =
    lowerTerm L r i:=by
  have hc:(L.choose (r+2*i):ℚ) = fall (L:ℚ) (r+2*i)/((r+2*i).factorial:ℚ) :=
    (gb_nat L (r+2*i)).symm
  have hF:fall (L:ℚ) r ≠ 0:=N24.fallK_nat_nonzero L r (by omega)
  have hf:(r.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero r
  have hg:((r+2*i).factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero (r+2*i)
  have hi:(i.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero i
  rw [hc, show r+2*i-r=2*i by omega]
  unfold diag
  rw [if_pos (by omega:(2*i)%2=0),show 2*i/2=i by omega]
  unfold lowerTerm gb N24.kernelA
  change fall (L:ℚ) (r+2*i)/((r+2*i).factorial:ℚ) *
    (4^r * fall ((L:ℚ)/2) r / ((r.factorial:ℚ)*fall (L:ℚ) r) * fall ((L:ℚ)/2) r *
      (fall ((L:ℚ)/2-r) i/(i.factorial:ℚ))^2) = _
  rw [fall_split (L:ℚ) r (2*i),fall_split ((L:ℚ)/2) r i]
  field_simp [hF,hf,hg,hi] <;> ring
def lowerByIndex (L l r:ℕ):ℚ :=
  if (l-r)%2=0 then lowerTerm L r ((l-r)/2) else 0
theorem weighted_W_factorial (L l:ℕ) (hl:l≤L) :
    (L.choose l:ℚ)*W L l = ∑ r ∈ Finset.range (l+1),lowerByIndex L l r:=by
  unfold W
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hrl:r≤l:=by have:=Finset.mem_range.mp hr; omega
  by_cases he:(l-r)%2=0
  · unfold lowerByIndex
    rw [if_pos he]
    have hh:r+2*((l-r)/2)=l:=by omega
    have h:=weighted_W_even L r ((l-r)/2) (by omega)
    rw [hh] at h
    exact h
  · unfold lowerByIndex diag
    rw [if_neg he,if_neg he,mul_zero,mul_zero]
theorem weighted_factorial_odd_cancel (L:ℕ) (hL:L%2=1) :
    ∑ l ∈ Finset.range (L+1), (-1:ℚ)^l *
      (∑ r ∈ Finset.range (l+1),lowerByIndex L l r) = 0:=by
  calc
    _ = ∑ l ∈ Finset.range (L+1), (-1:ℚ)^l*((L.choose l:ℚ)*W L l):=by
      apply Finset.sum_congr rfl
      intro l hl
      rw [weighted_W_factorial L l (by have:=Finset.mem_range.mp hl; omega)]
    _ = 0:=W_odd_cancel L hL
def step2Fall (L n:ℕ):ℤ := ∏ j ∈ Finset.range n, ((L:ℤ)-2*(j:ℤ))
theorem step2Fall_cast (L n:ℕ):(step2Fall L n:ℚ) = 2^n * fall ((L:ℚ)/2) n:=by
  induction n with
  | zero => simp [step2Fall,fall]
  | succ n ih =>
    have hstep:step2Fall L (n+1) =
        step2Fall L n * ((L:ℤ)-2*(n:ℤ)):=by
      simp only [step2Fall, Finset.prod_range_succ]
    rw [hstep,Int.cast_mul,ih,fall_succ,pow_succ]
    push_cast
    ring
def ordinaryFall (L r n:ℕ):ℤ := ∏ j ∈ Finset.range n, ((L:ℤ)-(r:ℤ)-(j:ℤ))
theorem ordinaryFall_cast (L r n:ℕ):(ordinaryFall L r n:ℚ)=fall ((L:ℚ)-r) n:=by
  unfold ordinaryFall fall
  push_cast <;> rfl
def lowerNum (L r i:ℕ):ℤ:=step2Fall L (r+i)^2 * ordinaryFall L r (2*i)
def lowerDen (r i:ℕ):ℤ:=4^i*(r.factorial:ℤ)*((r+2*i).factorial:ℤ)*(i.factorial:ℤ)^2
theorem lowerTerm_integer_fraction (L r i:ℕ) :
    lowerTerm L r i = (lowerNum L r i:ℚ)/(lowerDen r i:ℚ):=by
  unfold lowerTerm lowerNum lowerDen
  push_cast
  rw [step2Fall_cast, ordinaryFall_cast, pow_add]
  have hf:(r.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero r
  have hg:((r+2*i).factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero (r+2*i)
  have hi:(i.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero i
  have hp:(4:ℚ)^i ≠ 0:=pow_ne_zero _ (by norm_num)
  have h2 (n:ℕ):((2:ℚ)^n)^2 = 4^n:=by rw [←pow_mul, Nat.mul_comm,pow_mul]; norm_num
  rw [mul_pow, mul_pow, h2 r, h2 i]
  field_simp [hf,hg,hi,hp] <;> ring
end N57.N21.N28
open scoped BigOperators
namespace N57.N21.N28
def sumDen (d:ℕ → ℤ):ℕ → ℤ
  | 0 => 1
  | n+1 => sumDen d n*d n
def sumNum (a d:ℕ → ℤ):ℕ → ℤ
  | 0 => 0
  | n+1 => sumNum a d n*d n+a n*sumDen d n
theorem clear_sum {R:Type*} [CommRing R] (a d:ℕ → ℤ) (v:ℕ → R) (n:ℕ)
    (hv:∀ j < n, (d j:R)*v j=1) :
    (sumDen d n:R)*(∑ j ∈ Finset.range n, (a j:R)*v j) = (sumNum a d n:R):=by
  induction n with
  | zero => simp [sumNum,sumDen]
  | succ n ih =>
    have h:=ih (fun j hj => hv j (by omega))
    have hd:=hv n (by omega)
    rw [Finset.sum_range_succ]
    simp only [sumNum,sumDen,Int.cast_add,Int.cast_mul]
    calc
      _ = (d n:R)*((sumDen d n:R)*(∑ j ∈ Finset.range n, (a j:R)*v j)) +
          (a n:R)*(sumDen d n:R)*((d n:R)*v n):=by ring
      _ = _:=by rw [h,hd]; ring
theorem denominator_inverse {R:Type*} [CommRing R] (d:ℕ → ℤ) (v:ℕ → R) (n:ℕ)
    (hv:∀ j < n, (d j:R)*v j=1) :
    (sumDen d n:R)*(∏ j ∈ Finset.range n, v j)=1:=by
  induction n with
  | zero => simp [sumDen]
  | succ n ih =>
    rw [Finset.prod_range_succ]
    simp only [sumDen,Int.cast_mul]
    calc
      _ = ((sumDen d n:R)*(∏ j ∈ Finset.range n, v j))*((d n:R)*v n):=by ring
      _ = 1:=by rw [ih (fun j hj => hv j (by omega)), hv n (by omega),one_mul]
theorem rational_zero_transfer {R:Type*} [CommRing R] (a d:ℕ → ℤ) (v:ℕ → R) (n:ℕ)
    (hd:∀ j < n, d j ≠ 0) (hv:∀ j < n, (d j:R)*v j=1)
    (hz:(∑ j ∈ Finset.range n, (a j:ℚ)/(d j:ℚ))=0) :
    ∑ j ∈ Finset.range n, (a j:R)*v j=0:=by
  have hQ:=clear_sum a d (fun j => ((d j:ℚ))⁻¹) n (fun j hj => by
    apply mul_inv_cancel₀
    exact_mod_cast hd j hj)
  simp only [← div_eq_mul_inv] at hQ
  rw [hz,mul_zero] at hQ
  have hN:sumNum a d n=0:=by exact_mod_cast hQ.symm
  have hR:=clear_sum a d v n hv
  rw [hN,Int.cast_zero] at hR
  have hD:=denominator_inverse d v n hv
  calc
    _ = ((sumDen d n:R)*(∏ j ∈ Finset.range n,v j))*(∑ j ∈ Finset.range n,(a j:R)*v j):=by rw [hD,one_mul]
    _ = (∏ j ∈ Finset.range n,v j)*((sumDen d n:R)*(∑ j ∈ Finset.range n,(a j:R)*v j)):=by ring
    _ = 0:=by rw [hR,mul_zero]
end N57.N21.N28
namespace N57.N21.N29
open N57.N21.N28
theorem row_eval {R:Type*} [CommRing R] (a d:ℕ → ℤ) (v:ℕ → R) (n:ℕ)
    (hv:∀ j < n, (d j:R)*v j=1) :
    (∑ j ∈ Finset.range n, (a j:R)*v j) =
      (sumNum a d n:R)*(∏ j ∈ Finset.range n,v j):=by
  have hc:=clear_sum a d v n hv
  have hi:=denominator_inverse d v n hv
  calc
    _ = ((sumDen d n:R)*(∏ j ∈ Finset.range n,v j)) * (∑ j ∈ Finset.range n,(a j:R)*v j):=by rw [hi,one_mul]
    _ = ((sumDen d n:R)*(∑ j ∈ Finset.range n,(a j:R)*v j)) * (∏ j ∈ Finset.range n,v j):=by ring
    _ = _:=by rw [hc]
theorem nested_zero_transfer {R:Type*} [CommRing R] (a d:ℕ → ℕ → ℤ)
    (v:ℕ → ℕ → R) (m:ℕ → ℕ) (n:ℕ)
    (hd:∀ i < n, ∀ j < m i, d i j ≠ 0)
    (hv:∀ i < n, ∀ j < m i, (d i j:R)*v i j=1)
    (hz:(∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (m i), (a i j:ℚ)/(d i j:ℚ))=0) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (m i), (a i j:R)*v i j=0:=by
  let A:ℕ → ℤ:=fun i => sumNum (a i) (d i) (m i)
  let D:ℕ → ℤ:=fun i => sumDen (d i) (m i)
  let V:ℕ → R:=fun i => ∏ j ∈ Finset.range (m i), v i j
  have hQ (i:ℕ) (hi:i < n):∀ j < m i, (d i j:ℚ)*((d i j:ℚ))⁻¹=1:=by
    intro j hj
    apply mul_inv_cancel₀
    exact_mod_cast hd i hi j hj
  have hDQ (i:ℕ) (hi:i < n):(D i:ℚ) ≠ 0:=by
    have h:=denominator_inverse (d i) (fun j => ((d i j:ℚ))⁻¹) (m i) (hQ i hi)
    change (D i:ℚ)*_ = 1 at h
    intro hzero
    rw [hzero,zero_mul] at h
    norm_num at h
  have hrowQ (i:ℕ) (hi:i < n):(∑ j ∈ Finset.range (m i), (a i j:ℚ)/(d i j:ℚ)) = (A i:ℚ)/(D i:ℚ):=by
    have h:=clear_sum (a i) (d i) (fun j => ((d i j:ℚ))⁻¹) (m i) (hQ i hi)
    simp only [← div_eq_mul_inv] at h
    change (D i:ℚ)*(∑ j ∈ Finset.range (m i), (a i j:ℚ)/(d i j:ℚ)) = (A i:ℚ) at h
    apply (eq_div_iff (hDQ i hi)).2
    rw [mul_comm]
    exact h
  have hzero:(∑ i ∈ Finset.range n, (A i:ℚ)/(D i:ℚ)) = 0:=by
    calc
      _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (m i), (a i j:ℚ)/(d i j:ℚ):=by
        apply Finset.sum_congr rfl
        intro i hi
        exact (hrowQ i (Finset.mem_range.mp hi)).symm
      _ = 0:=hz
  have houter:=rational_zero_transfer A D V n
    (fun i hi => by exact_mod_cast hDQ i hi)
    (fun i hi => denominator_inverse (d i) (v i) (m i) (hv i hi)) hzero
  calc
    _ = ∑ i ∈ Finset.range n, (A i:R)*V i:=by
      apply Finset.sum_congr rfl
      intro i hi
      exact row_eval (a i) (d i) (v i) (m i) (hv i (Finset.mem_range.mp hi))
    _ = 0:=houter
end N57.N21.N29
open scoped BigOperators
namespace N57.N21.N29
theorem small_nat_ne_zero (p n:ℕ) [Fact p.Prime] (hn:n < p) (hpos:0 < n):(n:ZMod p) ≠ 0:=by
  intro hz
  have hdiv:p ∣ n:=by
    first
    | exact (ZMod.natCast_eq_zero_iff n p).mp hz
    | exact (ZMod.natCast_zmod_eq_zero_iff_dvd n p).mp hz
    | exact?
  have hle:=Nat.le_of_dvd hpos hdiv
  omega
theorem factorial_unit (p n:ℕ) [Fact p.Prime] (hn:n < p):(n.factorial:ZMod p) ≠ 0:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_ne_zero (small_nat_ne_zero p (n+1) hn (by omega)) (ih (by omega))
theorem four_unit (p:ℕ) [Fact p.Prime] (hp:2 < p):(4:ZMod p) ≠ 0:=by
  have h2:=small_nat_ne_zero p 2 hp (by decide)
  have he:(4:ZMod p) = (2:ZMod p)*2:=by ring
  rw [he]
  exact mul_ne_zero h2 h2
theorem lower_den_unit (p L r i:ℕ) [Fact p.Prime] (hp:2 < p) (hL:L < p)
    (h:r+2*i ≤ L):(4:ZMod p)^i*(r.factorial:ZMod p)*((r+2*i).factorial:ZMod p)*(i.factorial:ZMod p)^2 ≠ 0:=by
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (four_unit p hp))
    (factorial_unit p r (by omega))) (factorial_unit p (r+2*i) (by omega)))
      (pow_ne_zero _ (factorial_unit p i (by omega)))
end N57.N21.N29
namespace N57.N21.N28
theorem tail_regions (p n L r i:ℕ) (hn:n < p) (hL:2*n=p+L)
    (hr:r ≤ L) (hi:i ≤ n-r) :
    (p ≤ 2*n-r-2*i ↔ r+2*i ≤ L) ∧
    (p ≤ r+2*i ↔ r+2*(n-r-i) ≤ L):=by omega
theorem tail_disjoint (p n L r i:ℕ) (hn:n<p) (hL:2*n=p+L)
    (hr:r≤L) (hi:i≤n-r):¬(r+2*i≤L ∧ r+2*(n-r-i)≤L):=by omega
theorem lower_factorial_unit_bound (p n L r i:ℕ) (hn:n<p) (hL:2*n=p+L)
    (hr:r≤L) (hi:r+2*i≤L):r<p ∧ i<p ∧ r+2*i<p ∧ r+i≤n:=by omega
theorem half_row_bounds (p n r i:ℕ) (hn:n<p) (hr:r≤n)
    (hi:i≤n-r-i):r+2*i≤n ∧ r+2*i<p:=by omega
theorem middle_factor_hits (p n L r i:ℕ) (hn:n<p) (hL:2*n=p+L)
    (hr:r≤L) (hi:r+2*i≤n) (hm:L<r+2*i) :
    ∃ j<2*i, 2*n-r-j=p:=by
  refine ⟨L-r,by omega,by omega⟩
def fallR {R:Type*} [CommRing R] (x:R) (n:ℕ):R :=
    ∏ j ∈ Finset.range n, (x-(j:R))
theorem fallR_congr {R:Type*} [CommRing R] {x y:R} (h:x=y) (n:ℕ) :
    fallR x n=fallR y n:=by rw [h]
theorem fallR_hit {R:Type*} [CommRing R] (x:R) (n j:ℕ) (hj:j<n)
    (hx:x=(j:R)):fallR x n=0:=by
  unfold fallR
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hj)
  rw [hx,sub_self]
theorem middle_fall_zero (p n L r i:ℕ) (hn:n<p) (hL:2*n=p+L)
    (hr:r≤L) (hi:r+2*i≤n) (hm:L<r+2*i) :
    fallR ((2*n-r:ℕ):ZMod p) (2*i)=0:=by
  have hj:L-r<2*i:=by omega
  apply fallR_hit _ _ (L-r) hj
  have he:2*n-r=p+(L-r):=by omega
  rw [he,Nat.cast_add]
  simp
end N57.N21.N28
namespace N57.N21.N29
open N57.N21.N28
def signedNum (L l r:ℕ):ℤ :=
  if (l-r)%2=0 then (-1:ℤ)^l*lowerNum L r ((l-r)/2) else 0
def signedDen (l r:ℕ):ℤ :=
  if (l-r)%2=0 then lowerDen r ((l-r)/2) else 1
theorem signed_fraction (L l r:ℕ) :
    (signedNum L l r:ℚ)/(signedDen l r:ℚ) = (-1:ℚ)^l*lowerByIndex L l r:=by
  by_cases h:(l-r)%2=0
  · simp only [signedNum,signedDen,lowerByIndex,if_pos h,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
    rw [lowerTerm_integer_fraction]
    ring
  · simp [signedNum,signedDen,lowerByIndex,h]
theorem signedDen_nonzero (l r:ℕ):signedDen l r ≠ 0:=by
  by_cases h:(l-r)%2=0
  · simp only [signedDen,if_pos h]
    unfold lowerDen
    positivity
  · simp [signedDen,h]
theorem signedDen_unit (p L l r:ℕ) [Fact p.Prime] (hp:2 < p) (hL:L < p)
    (hl:l ≤ L) (hr:r ≤ l):(signedDen l r:ZMod p) ≠ 0:=by
  by_cases h:(l-r)%2=0
  · simp only [signedDen,if_pos h]
    unfold lowerDen
    push_cast
    exact lower_den_unit p L r ((l-r)/2) hp hL (by omega)
  · simp [signedDen,h]
theorem modular_weighted_odd_cancel (p L:ℕ) [Fact p.Prime] (hp:2 < p)
    (hL:L < p) (ho:L%2=1) :
    ∑ l ∈ Finset.range (L+1), ∑ r ∈ Finset.range (l+1),
      (signedNum L l r:ZMod p)/(signedDen l r:ZMod p)=0:=by
  have hQ:(∑ l ∈ Finset.range (L+1), ∑ r ∈ Finset.range (l+1),
      (signedNum L l r:ℚ)/(signedDen l r:ℚ))=0:=by
    calc
      _ = ∑ l ∈ Finset.range (L+1), (-1:ℚ)^l * (∑ r ∈ Finset.range (l+1),lowerByIndex L l r):=by
        apply Finset.sum_congr rfl
        intro l hl
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r hr
        exact signed_fraction L l r
      _ = 0:=weighted_factorial_odd_cancel L ho
  have h:=nested_zero_transfer (signedNum L) signedDen
    (fun l r => ((signedDen l r:ZMod p))⁻¹) (fun l => l+1) (L+1)
    (fun l hl r hr => signedDen_nonzero l r)
    (fun l hl r hr => mul_inv_cancel₀ (signedDen_unit p L l r hp hL (by omega) (by omega))) hQ
  simpa only [div_eq_mul_inv] using h
theorem fallR_succ' {R:Type*} [CommRing R] (x:R) (m:ℕ) :
    fallR x (m+1)=fallR x m*(x-(m:R)):=by
  simp only [fallR,Finset.prod_range_succ]
theorem step2Fall_mod (p L n m:ℕ) [Fact p.Prime] (hL:2*n=p+L) :
    (step2Fall L m:ZMod p) = 2^m * fallR (n:ZMod p) m:=by
  have hx:(L:ZMod p)=2*(n:ZMod p):=by
    have h:=congrArg (fun x:ℕ => (x:ZMod p)) hL
    push_cast at h
    simpa using h.symm
  induction m with
  | zero => simp [step2Fall,fallR]
  | succ m ih =>
    have hstep:step2Fall L (m+1) = step2Fall L m*((L:ℤ)-2*(m:ℤ)):=by
      simp only [step2Fall,Finset.prod_range_succ]
    rw [hstep,Int.cast_mul,ih,fallR_succ',pow_succ]
    push_cast
    rw [hx]
    ring
theorem ordinaryFall_mod (p L n r m:ℕ) [Fact p.Prime]
    (hL:2*n=p+L) (hr:r ≤ 2*n) :
    (ordinaryFall L r m:ZMod p)=fallR ((2*n-r:ℕ):ZMod p) m:=by
  have hx:((2*n-r:ℕ):ZMod p)=(L:ZMod p)-(r:ZMod p):=by
    rw [Nat.cast_sub hr,hL,Nat.cast_add]
    simp
  unfold ordinaryFall fallR
  push_cast
  rw [hx]
def orientedTerm (p n r i:ℕ) [Fact p.Prime]:ZMod p :=
  4^r * fallR (n:ZMod p) (r+i)^2 * fallR ((2*n-r:ℕ):ZMod p) (2*i) /
    ((r.factorial:ZMod p)*((r+2*i).factorial:ZMod p)*(i.factorial:ZMod p)^2)
theorem oriented_lower_compare (p L n r i:ℕ) [Fact p.Prime] (hp:2 < p)
    (hn:n < p) (hL:2*n=p+L) (hl:r+2*i ≤ L) :
    (lowerNum L r i:ZMod p)/(lowerDen r i:ZMod p)=orientedTerm p n r i:=by
  have hLp:L < p:=by omega
  have hr:r ≤ 2*n:=by omega
  have hf:=factorial_unit p r (by omega)
  have hg:=factorial_unit p (r+2*i) (by omega)
  have hi:=factorial_unit p i (by omega)
  have h4:=pow_ne_zero i (four_unit p hp)
  have h2 (m:ℕ):((2:ZMod p)^m)^2 = 4^m:=by
    rw [←pow_mul,Nat.mul_comm,pow_mul]
    have he:(2:ZMod p)^2=4:=by ring
    rw [he]
  unfold lowerNum lowerDen orientedTerm
  push_cast
  rw [step2Fall_mod p L n (r+i) hL,ordinaryFall_mod p L n r (2*i) hL hr,mul_pow,h2,pow_add]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero h4 hf) hg) (pow_ne_zero _ hi))
    (mul_ne_zero (mul_ne_zero hf hg) (pow_ne_zero _ hi))).2
  ring
theorem oriented_middle_zero (p L n r i:ℕ) [Fact p.Prime] (hn:n < p)
    (hL:2*n=p+L) (hr:r ≤ L) (hi:r+2*i ≤ n) (hm:L < r+2*i) :
    orientedTerm p n r i=0:=by
  unfold orientedTerm
  rw [middle_fall_zero p n L r i hn hL hr hi hm,mul_zero,zero_div]
end N57.N21.N29
open scoped BigOperators
namespace N57.N21.N29
theorem symmetric_endpoints {R:Type*} [CommRing R] (k:ℕ) (f:ℕ → R) (P:ℕ → Prop)
    [DecidablePred P] (hs:∀ i ≤ k, f (k-i)=f i)
    (hd:∀ i ≤ k, ¬(P i ∧ P (k-i)))
    (hz:∀ i ≤ k, ¬P i → ¬P (k-i) → f i=0) :
    (∑ i ∈ Finset.range (k+1), f i) = 2*∑ i ∈ Finset.range (k+1), if P i then f i else 0:=by
  let g:ℕ → R:=fun i => if P i then f i else 0
  have hterm (i:ℕ) (hi:i ∈ Finset.range (k+1)):f i = g i + g (k-i):=by
    have hle:i ≤ k:=by have:=Finset.mem_range.mp hi; omega
    by_cases hp:P i
    · have hn:¬P (k-i):=fun h => hd i hle ⟨hp,h⟩
      simp [g,hp,hn]
    · by_cases hq:P (k-i)
      · simp [g,hp,hq,hs i hle]
      · simp [g,hp,hq,hz i hle hp hq]
  have href:(∑ i ∈ Finset.range (k+1), g (k-i)) = ∑ i ∈ Finset.range (k+1), g i:=by
    simpa [Nat.add_sub_cancel] using (Finset.sum_range_reflect g (k+1))
  change _ = 2*∑ i ∈ Finset.range (k+1), g i
  rw [show (∑ i ∈ Finset.range (k+1), f i) = ∑ i ∈ Finset.range (k+1), (g i+g (k-i)) from Finset.sum_congr rfl hterm,
    Finset.sum_add_distrib,href]
  ring
theorem orient_middle {R:Type*} [CommRing R] (k:ℕ) (f:ℕ → R) (P:ℕ → Prop)
    (hs:∀ i ≤ k, f (k-i)=f i)
    (hz:∀ i ≤ k, i ≤ k-i → ¬P i → f i=0) :
    ∀ i ≤ k, ¬P i → ¬P (k-i) → f i=0:=by
  intro i hi hp hq
  by_cases hh:i ≤ k-i
  · exact hz i hi hh hp
  · have hle:k-i ≤ k:=by omega
    have he:k-(k-i)=i:=by omega
    have ho:k-i ≤ k-(k-i):=by omega
    rw [← hs i hi]
    exact hz (k-i) hle ho hq
end N57.N21.N29
open scoped BigOperators
namespace N57.N21.N30
theorem triangle_diag_ring {R:Type*} [CommRing R] (f:ℕ → ℕ → R) (n:ℕ) :
    (∑ r ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n-r+1), f r j) =
      ∑ t ∈ Finset.range (n+1), ∑ r ∈ Finset.range (t+1), f r (t-r):=by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrow:(∑ r ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1-r+1), f r j) =
        (∑ r ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n-r+1), f r j) +
          ∑ r ∈ Finset.range (n+1), f r (n+1-r):=by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      have hle:r ≤ n:=by have:=Finset.mem_range.mp hr; omega
      rw [show n+1-r+1=(n-r+1)+1 by omega, Finset.sum_range_succ,
        show n-r+1=n+1-r by omega]
    change (∑ r ∈ Finset.range ((n+1)+1), ∑ j ∈ Finset.range (n+1-r+1), f r j) =
      ∑ t ∈ Finset.range ((n+1)+1), ∑ r ∈ Finset.range (t+1), f r (t-r)
    rw [Finset.sum_range_succ
      (f:=fun r => ∑ j ∈ Finset.range (n+1-r+1), f r j) (n+1)]
    rw [Finset.sum_range_succ
      (f:=fun t => ∑ r ∈ Finset.range (t+1), f r (t-r)) (n+1)]
    rw [hrow, ih]
    simp only [Nat.sub_self, zero_add, Finset.sum_range_one]
    rw [Finset.sum_range_succ (f:=fun r => f r (n+1-r)) (n+1)]
    simp only [Nat.sub_self]
    ring
theorem padded_even_sum {R:Type*} [AddCommMonoid R] (f:ℕ → R) (m:ℕ) :
    (∑ j ∈ Finset.range (m+1), if j%2=0 then f (j/2) else 0) =
      ∑ i ∈ Finset.range (m/2+1), f i:=by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ (f:=fun j => if j%2=0 then f (j/2) else 0) (m+1), ih]
    by_cases h:(m+1)%2=0
    · have hs:(m+1)/2=m/2+1:=by omega
      rw [if_pos h, hs, Finset.sum_range_succ (f:=f) (m/2+1)]
    · have hs:(m+1)/2=m/2:=by omega
      rw [if_neg h, hs, add_zero]
theorem extend_cutoff {R:Type*} [AddCommMonoid R] (f:ℕ → R) (a b:ℕ) (hab:a≤b) :
    (∑ i ∈ Finset.range (b+1), if i≤a then f i else 0) =
      ∑ i ∈ Finset.range (a+1), f i:=by
  calc
    _ = ∑ i ∈ Finset.range (a+1), if i≤a then f i else 0:=by
      symm
      apply Finset.sum_subset
      · exact Finset.range_mono (by omega)
      · intro i hi hnot
        have hn:¬i≤a:=by
          intro h
          exact hnot (Finset.mem_range.mpr (by omega))
        rw [if_neg hn]
    _ = _:=by
      apply Finset.sum_congr rfl
      intro i hi
      rw [if_pos (by have:=Finset.mem_range.mp hi; omega)]
theorem padded_row {R:Type*} [AddCommMonoid R] (f:ℕ → R) (L n r:ℕ)
    (hr:r≤L) (hLn:L≤n) :
    (∑ j ∈ Finset.range (L-r+1), if j%2=0 then f (j/2) else 0) =
      ∑ i ∈ Finset.range (n-r+1), if r+2*i≤L then f i else 0:=by
  rw [padded_even_sum]
  calc
    _ = ∑ i ∈ Finset.range (n-r+1), if i≤(L-r)/2 then f i else 0 :=
      (extend_cutoff f ((L-r)/2) (n-r) (by omega)).symm
    _ = _:=by
      apply Finset.sum_congr rfl
      intro i hi
      have he:(i≤(L-r)/2) ↔ r+2*i≤L:=by omega
      simp only [he]
end N57.N21.N30
open scoped BigOperators
namespace N57.N21.N30
def fallProd {R:Type*} [CommRing R] (x:R) (m:ℕ):R :=
  ∏ j ∈ Finset.range m, (x-(j:R))
theorem fallProd_factorial (n m:ℕ) (hm:m≤n) :
    fallProd (n:ℚ) m * ((n-m).factorial:ℚ) = (n.factorial:ℚ):=by
  induction m with
  | zero => simp [fallProd]
  | succ m ih =>
    have he:n-m=(n-(m+1))+1:=by omega
    have h:=ih (by omega)
    rw [he, Nat.factorial_succ, Nat.cast_mul] at h
    have hc:((n-(m+1):ℕ):ℚ)+1=(n:ℚ)-(m:ℚ):=by
      rw [Nat.cast_sub (by omega:m+1≤n)]
      push_cast
      ring
    simp only [Nat.cast_add,Nat.cast_one] at h
    rw [hc] at h
    unfold fallProd at *
    rw [Finset.prod_range_succ]
    linear_combination h
theorem fallProd_factorial_div (n m:ℕ) (hm:m≤n) :
    fallProd (n:ℚ) m = (n.factorial:ℚ)/((n-m).factorial:ℚ):=by
  have hf:((n-m).factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero (n-m)
  exact (eq_div_iff hf).2 (fallProd_factorial n m hm)
def originalQ (n r i:ℕ):ℚ :=
  4^r * (n.factorial:ℚ)^2 * ((2*n-r).factorial:ℚ) /
    ((r.factorial:ℚ)*((2*n-r-2*i).factorial:ℚ)*((r+2*i).factorial:ℚ)*
      (i.factorial:ℚ)^2*((n-r-i).factorial:ℚ)^2)
def orientedQ (n r i:ℕ):ℚ :=
  4^r * fallProd (n:ℚ) (r+i)^2 * fallProd ((2*n-r:ℕ):ℚ) (2*i) /
    ((r.factorial:ℚ)*((r+2*i).factorial:ℚ)*(i.factorial:ℚ)^2)
theorem originalQ_reflect (n r i:ℕ) (hr:r≤n) (hi:i≤n-r) :
    originalQ n r (n-r-i)=originalQ n r i:=by
  unfold originalQ
  rw [show 2*n-r-2*(n-r-i)=r+2*i by omega,
      show r+2*(n-r-i)=2*n-r-2*i by omega,
      show n-r-(n-r-i)=i by omega]
  have hfac (k:ℕ):(k.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero k
  field_simp [hfac] <;> ring
theorem originalQ_eq_oriented (n r i:ℕ) (hr:r≤n) (hi:i≤n-r) :
    originalQ n r i=orientedQ n r i:=by
  unfold originalQ orientedQ
  rw [fallProd_factorial_div n (r+i) (by omega),
      fallProd_factorial_div (2*n-r) (2*i) (by omega),
      show n-(r+i)=n-r-i by omega]
  have hfac (k:ℕ):(k.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero k
  field_simp [hfac] <;> ring
def halfIndex (n r i:ℕ):ℕ:=min i (n-r-i)
theorem halfIndex_reflect (n r i:ℕ) (hi:i≤n-r) :
    halfIndex n r (n-r-i)=halfIndex n r i:=by
  unfold halfIndex
  rw [show n-r-(n-r-i)=i by omega, min_comm]
theorem halfIndex_bound (n r i:ℕ) (hr:r≤n) (hi:i≤n-r) :
    r+2*halfIndex n r i≤n:=by
  have h1:=min_le_left i (n-r-i)
  have h2:=min_le_right i (n-r-i)
  unfold halfIndex
  omega
theorem originalQ_half (n r i:ℕ) (hr:r≤n) (hi:i≤n-r) :
    originalQ n r i=orientedQ n r (halfIndex n r i):=by
  unfold halfIndex
  by_cases h:i≤n-r-i
  · rw [min_eq_left h]
    exact originalQ_eq_oriented n r i hr hi
  · have h' : n - r - i ≤ i:=by omega
    rw [min_eq_right h', ← originalQ_reflect n r i hr hi]
    exact originalQ_eq_oriented n r (n-r-i) hr (by omega)
end N57.N21.N30
namespace N57.N21.N30
open N57.N21.N29 N57.N21.N28
theorem signed_slot (p L r j:ℕ) [Fact p.Prime] :
    (signedNum L (r+j) r:ZMod p)/(signedDen (r+j) r:ZMod p) =
      if j%2=0 then (-1:ZMod p)^r *
        ((lowerNum L r (j/2):ZMod p)/(lowerDen r (j/2):ZMod p)) else 0:=by
  unfold signedNum signedDen
  rw [show r+j-r=j by omega]
  by_cases h:j%2=0
  · simp only [if_pos h]
    have hj:j=2*(j/2):=by omega
    have hs:(-1:ZMod p)^(r+j)=(-1:ZMod p)^r:=by
      calc
        _ = (-1:ZMod p)^r * (-1:ZMod p)^j:=by rw [pow_add]
        _ = _:=by
          have he:(-1:ZMod p)^j=1:=by
            calc
              _ = (-1:ZMod p)^(2*(j/2)):=congrArg (fun k:ℕ => (-1:ZMod p)^k) hj
              _ = 1:=by rw [pow_mul] <;> norm_num
          rw [he,mul_one]
    push_cast
    rw [hs, mul_div_assoc]
  · simp [h]
theorem lower_endpoints_zero (p L n:ℕ) [Fact p.Prime] (hp:2<p)
    (hn:n<p) (hL:2*n=p+L) (ho:L%2=1) :
    (∑ r ∈ Finset.range (L+1), ∑ i ∈ Finset.range (n-r+1),
      if r+2*i≤L then (-1:ZMod p)^r*orientedTerm p n r i else 0)=0:=by
  have hLp:L<p:=by omega
  have hLn:L≤n:=by omega
  let f:ℕ → ℕ → ZMod p:=fun r j =>
    (signedNum L (r+j) r:ZMod p)/(signedDen (r+j) r:ZMod p)
  have hz:(∑ r ∈ Finset.range (L+1), ∑ j ∈ Finset.range (L-r+1), f r j)=0:=by
    rw [triangle_diag_ring f L]
    calc
      _ = ∑ l ∈ Finset.range (L+1), ∑ r ∈ Finset.range (l+1),
          (signedNum L l r:ZMod p)/(signedDen l r:ZMod p):=by
        apply Finset.sum_congr rfl
        intro l hl
        apply Finset.sum_congr rfl
        intro r hr
        have he:r+(l-r)=l:=by have:=Finset.mem_range.mp hr; omega
        simp only [f, he]
      _ = 0:=modular_weighted_odd_cancel p L hp hLp ho
  calc
    _ = ∑ r ∈ Finset.range (L+1), ∑ j ∈ Finset.range (L-r+1), f r j:=by
      apply Finset.sum_congr rfl
      intro r hr
      have hr' : r≤L:=by have:=Finset.mem_range.mp hr; omega
      let g:ℕ → ZMod p:=fun i => (-1:ZMod p)^r *
        ((lowerNum L r i:ZMod p)/(lowerDen r i:ZMod p))
      calc
        _ = ∑ i ∈ Finset.range (n-r+1), if r+2*i≤L then g i else 0:=by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h:r+2*i≤L
          · simp only [if_pos h]
            dsimp [g]
            rw [oriented_lower_compare p L n r i hp hn hL h]
          · simp only [if_neg h]
        _ = ∑ j ∈ Finset.range (L-r+1), if j%2=0 then g (j/2) else 0 :=
          (padded_row g L n r hr' hLn).symm
        _ = _:=by
          apply Finset.sum_congr rfl
          intro j hj
          exact (signed_slot p L r j).symm
    _ = 0:=hz
def tailRowTerm (p n r i:ℕ) [Fact p.Prime]:ZMod p :=
  (-1:ZMod p)^r * orientedTerm p n r (halfIndex n r i)
theorem tailRow_reflect (p n r i:ℕ) [Fact p.Prime] (hi:i≤n-r) :
    tailRowTerm p n r (n-r-i)=tailRowTerm p n r i:=by
  unfold tailRowTerm
  rw [halfIndex_reflect n r i hi]
theorem tailRow_lower (p L n r i:ℕ) [Fact p.Prime] (hn:n<p) (hL:2*n=p+L)
    (h:r+2*i≤L):tailRowTerm p n r i=(-1:ZMod p)^r*orientedTerm p n r i:=by
  unfold tailRowTerm halfIndex
  rw [min_eq_left (by omega:i≤n-r-i)]
theorem tailRow_middle (p L n r i:ℕ) [Fact p.Prime] (hn:n<p) (hL:2*n=p+L)
    (hr:r≤L) (hi:i≤n-r) (hor:i≤n-r-i) (hm:¬r+2*i≤L):tailRowTerm p n r i=0:=by
  unfold tailRowTerm halfIndex
  rw [min_eq_left hor, oriented_middle_zero p L n r i hn hL hr (by omega) (by omega),mul_zero]
theorem tailRow_sum (p L n r:ℕ) [Fact p.Prime] (hn:n<p) (hL:2*n=p+L)
    (hr:r≤L) :
    (∑ i ∈ Finset.range (n-r+1), tailRowTerm p n r i) =
      2*∑ i ∈ Finset.range (n-r+1), if r+2*i≤L then (-1:ZMod p)^r*orientedTerm p n r i else 0:=by
  let P:ℕ → Prop:=fun i => r+2*i≤L
  have hs:∀ i≤n-r, tailRowTerm p n r (n-r-i)=tailRowTerm p n r i :=
    fun i hi => tailRow_reflect p n r i hi
  have hd:∀ i≤n-r, ¬(P i ∧ P (n-r-i)) :=
    fun i hi => tail_disjoint p n L r i hn hL hr hi
  have hm:∀ i≤n-r, i≤n-r-i → ¬P i → tailRowTerm p n r i=0 :=
    fun i hi hor hz => tailRow_middle p L n r i hn hL hr hi hor hz
  have hz:=orient_middle (n-r) (fun i:ℕ => (tailRowTerm p n r i:ZMod p)) P hs hm
  classical
  rw [symmetric_endpoints (n-r) (fun i:ℕ => (tailRowTerm p n r i:ZMod p)) P hs hd hz]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  dsimp [P]
  by_cases h:r+2*i≤L
  · simp only [if_pos h,tailRow_lower p L n r i hn hL h]
  · simp only [if_neg h]
theorem reflected_tail_zero (p L n:ℕ) [Fact p.Prime] (hp:2<p)
    (hn:n<p) (hL:2*n=p+L) (ho:L%2=1) :
    (∑ r ∈ Finset.range (L+1), ∑ i ∈ Finset.range (n-r+1), tailRowTerm p n r i)=0:=by
  calc
    _ = ∑ r ∈ Finset.range (L+1), 2*∑ i ∈ Finset.range (n-r+1),
          if r+2*i≤L then (-1:ZMod p)^r*orientedTerm p n r i else 0:=by
      apply Finset.sum_congr rfl
      intro r hr
      exact tailRow_sum p L n r hn hL (by have:=Finset.mem_range.mp hr; omega)
    _ = 0:=by rw [← Finset.mul_sum, lower_endpoints_zero p L n hp hn hL ho, mul_zero]
theorem original_sign {R:Type*} [CommRing R] (n r:ℕ) (hr:r≤n) :
    (-1:R)^(n-r)=(-1:R)^n*(-1:R)^r:=by
  rw [← pow_add, show n+r=(n-r)+2*r by omega, pow_add, pow_mul] <;> norm_num
def originalTailTerm (p n r i:ℕ) [Fact p.Prime]:ZMod p :=
  (-1:ZMod p)^(n-r)*orientedTerm p n r (halfIndex n r i)
theorem original_tail_zero (p L n:ℕ) [Fact p.Prime] (hp:2<p)
    (hn:n<p) (hL:2*n=p+L) (ho:L%2=1) :
    (∑ r ∈ Finset.range (L+1), ∑ i ∈ Finset.range (n-r+1), originalTailTerm p n r i)=0:=by
  calc
    _ = ∑ r ∈ Finset.range (L+1), (-1:ZMod p)^n *
          ∑ i ∈ Finset.range (n-r+1), tailRowTerm p n r i:=by
      apply Finset.sum_congr rfl
      intro r hr
      have h:r≤n:=by have:=Finset.mem_range.mp hr; omega
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      unfold originalTailTerm tailRowTerm
      rw [original_sign n r h, mul_assoc]
    _ = 0:=by rw [← Finset.mul_sum, reflected_tail_zero p L n hp hn hL ho, mul_zero]
end N57.N21.N30
open scoped BigOperators
namespace N57.N21.N31
def reduceP (p:ℕ):ZMod (p^2) →+* ZMod p :=
  ZMod.castHom (show p ∣ p^2 by rw [pow_two]; exact dvd_mul_right p p) (ZMod p)
theorem p_square_zero (p:ℕ):(p:ZMod (p^2))^2=0:=by
  rw [← Nat.cast_pow]
  exact ZMod.natCast_self _
theorem kernel_annihilate (p:ℕ) [Fact p.Prime] (x:ZMod (p^2))
    (hx:reduceP p x=0):(p:ZMod (p^2))*x=0:=by
  have hp:p.Prime:=Fact.out
  letI:NeZero (p^2):=⟨pow_ne_zero _ hp.ne_zero⟩
  have hv:(x.val:ZMod (p^2))=x:=ZMod.natCast_zmod_val x
  have hz:(x.val:ZMod p)=0:=by
    calc
      _ = reduceP p (x.val:ZMod (p^2)):=(map_natCast (reduceP p) _).symm
      _ = 0:=by rw [hv,hx]
  obtain ⟨k,hk⟩:=(ZMod.natCast_eq_zero_iff x.val p).mp hz
  calc
    _ = (p:ZMod (p^2))*(x.val:ZMod (p^2)):=by rw [hv]
    _ = (p:ZMod (p^2))^2*(k:ZMod (p^2)):=by rw [hk,Nat.cast_mul]; ring
    _ = 0:=by rw [p_square_zero,zero_mul]
theorem small_square_unit (p a:ℕ) [Fact p.Prime] (ha:a<p) (hpos:0<a) :
    IsUnit (a:ZMod (p^2)):=by
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out:p.Prime) (by decide:0<2)).2
  intro h
  have:=Nat.le_of_dvd hpos h
  omega
theorem factorial_square_unit (p a:ℕ) [Fact p.Prime] (ha:a<p) :
    IsUnit (a.factorial:ZMod (p^2)):=by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.factorial_succ,Nat.cast_mul]
    exact (small_square_unit p (a+1) ha (by omega)).mul (ih (by omega))
theorem reduce_inv (p:ℕ) [Fact p.Prime] (x:ZMod (p^2)) (hu:IsUnit x) :
    reduceP p x⁻¹=(reduceP p x)⁻¹:=by
  have h:=congrArg (reduceP p) (ZMod.mul_inv_of_unit x hu)
  simp only [map_mul,map_one] at h
  have hn:reduceP p x ≠ 0:=by
    intro hz
    rw [hz,zero_mul] at h
    exact zero_ne_one h
  calc
    _ = (reduceP p x)⁻¹ * ((reduceP p x)*(reduceP p x⁻¹)):=by
      rw [← mul_assoc, inv_mul_cancel₀ hn,one_mul]
    _ = _:=by rw [h,mul_one]
theorem reduce_div (p:ℕ) [Fact p.Prime] (x y:ZMod (p^2)) (hu:IsUnit y) :
    reduceP p (x*y⁻¹) = reduceP p x / reduceP p y:=by
  simp only [div_eq_mul_inv,map_mul,reduce_inv p y hu]
end N57.N21.N31
open scoped BigOperators
namespace N57.N21.N31
theorem factorial_mod_nonzero (p n:ℕ) [Fact p.Prime] (hn:n<p) :
    (n.factorial:ZMod p) ≠ 0:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.cast_mul]
    apply mul_ne_zero _ (ih (by omega))
    intro h
    have hd:=(ZMod.natCast_eq_zero_iff (n+1) p).mp h
    have:=Nat.le_of_dvd (by omega:0<n+1) hd
    omega
theorem central_choose_dvd (p n:ℕ) [Fact p.Prime] (hn:n<p) (hpn:p≤2*n) :
    p ∣ (2*n).choose n:=by
  have hp:p.Prime:=Fact.out
  have hd:p ∣ (2*n).factorial:=by
    exact Nat.dvd_factorial hp.pos hpn
  have hfac:((2*n).choose n)*n.factorial*n.factorial=(2*n).factorial:=by
    have h:=Nat.choose_mul_factorial_mul_factorial (show n≤2*n by omega)
    rwa [show 2*n-n=n by omega] at h
  have hz:((2*n).factorial:ZMod p)=0:=(ZMod.natCast_eq_zero_iff _ _).2 hd
  have h:=congrArg (fun a:ℕ => (a:ZMod p)) hfac
  push_cast at h
  rw [hz] at h
  have hf:=factorial_mod_nonzero p n hn
  have h0:((2*n).choose n:ZMod p)=0:=by
    rcases mul_eq_zero.mp h with h1|h1
    · exact (mul_eq_zero.mp h1).resolve_right hf
    · exact (hf h1).elim
  exact (ZMod.natCast_eq_zero_iff _ _).1 h0
end N57.N21.N31
namespace N57.N21.N31
open N57.N21.N28 N57.N21.N29 N57.N21.N30
def orientedSquare (p n r i:ℕ):ZMod (p^2) :=
  4^r * fallR (n:ZMod (p^2)) (r+i)^2 * fallR ((2*n-r:ℕ):ZMod (p^2)) (2*i) *
    ((r.factorial:ZMod (p^2))*((r+2*i).factorial:ZMod (p^2))*(i.factorial:ZMod (p^2))^2)⁻¹
theorem reduce_fall (p m k:ℕ) :
    reduceP p (fallR (m:ZMod (p^2)) k)=fallR (m:ZMod p) k:=by
  unfold fallR
  simp only [map_prod,map_sub,map_natCast]
theorem oriented_square_reduce (p n r i:ℕ) [Fact p.Prime] (hn:n<p)
    (hi:r+2*i≤n):reduceP p (orientedSquare p n r i)=orientedTerm p n r i:=by
  have hu:IsUnit ((r.factorial:ZMod (p^2))*((r+2*i).factorial:ZMod (p^2))*(i.factorial:ZMod (p^2))^2) :=
    ((factorial_square_unit p r (by omega)).mul (factorial_square_unit p (r+2*i) (by omega))).mul
      ((factorial_square_unit p i (by omega)).pow 2)
  unfold orientedSquare orientedTerm
  rw [reduce_div p _ _ hu]
  simp only [map_mul,map_pow,map_natCast,map_ofNat,reduce_fall]
def squareTailTerm (p n r i:ℕ):ZMod (p^2) :=
  (-1:ZMod (p^2))^(n-r)*orientedSquare p n r (halfIndex n r i)
def squareTail (p L n:ℕ):ZMod (p^2) :=
  ∑ r ∈ Finset.range (L+1), ∑ i ∈ Finset.range (n-r+1), squareTailTerm p n r i
theorem square_tail_reduce (p L n:ℕ) [Fact p.Prime] (hp:2<p)
    (hn:n<p) (hL:2*n=p+L) (ho:L%2=1):reduceP p (squareTail p L n)=0:=by
  unfold squareTail
  simp only [map_sum]
  calc
    _ = ∑ r ∈ Finset.range (L+1), ∑ i ∈ Finset.range (n-r+1), originalTailTerm p n r i:=by
      apply Finset.sum_congr rfl
      intro r hr
      have hr' : r≤n:=by have:=Finset.mem_range.mp hr; omega
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i≤n-r:=by have:=Finset.mem_range.mp hi; omega
      unfold squareTailTerm originalTailTerm
      rw [map_mul,oriented_square_reduce p n r (halfIndex n r i) hn (halfIndex_bound n r i hr' hi')] <;>
        simp only [map_pow,map_neg,map_one]
    _ = 0:=original_tail_zero p L n hp hn hL ho
theorem central_times_square_tail (p L n:ℕ) [Fact p.Prime] (hp:2<p)
    (hn:n<p) (hL:2*n=p+L) (ho:L%2=1) :
    ((2*n).choose n:ZMod (p^2))*squareTail p L n=0:=by
  have h:=kernel_annihilate p (squareTail p L n) (square_tail_reduce p L n hp hn hL ho)
  obtain ⟨k,hk⟩:=central_choose_dvd p n hn (by omega)
  rw [hk,Nat.cast_mul]
  calc
    _ = (k:ZMod (p^2))*((p:ZMod (p^2))*squareTail p L n):=by ring
    _ = 0:=by rw [h,mul_zero]
end N57.N21.N31
open scoped BigOperators
open Polynomial
namespace N57.N21.N28
noncomputable section
def P:Polynomial ℚ:=X+1
def Q:Polynomial ℚ:=X-1
def altCentral (a b:ℕ):ℚ:=(P^(2*a)*Q^(2*b)).coeff (a+b)
theorem middle_deriv_succ (F:Polynomial ℚ) (n:ℕ) :
    (X * F.derivative).coeff (n+1) = ((n:ℚ)+1)*F.coeff (n+1):=by
  rw [mul_comm X F.derivative, Polynomial.coeff_mul_X, Polynomial.coeff_derivative]
  push_cast <;> ring
theorem derivative_P (n:ℕ):(P^(n+1)).derivative = C ((n:ℚ)+1)*P^n:=by
  rw [Polynomial.derivative_pow_succ]
  have hp:P.derivative = 1:=by simp [P]
  rw [hp,mul_one]
theorem derivative_Q (n:ℕ):(Q^(n+1)).derivative = C ((n:ℚ)+1)*Q^n:=by
  rw [Polynomial.derivative_pow_succ]
  have hq:Q.derivative = 1:=by simp [Q]
  rw [hq,mul_one]
theorem central_poly_relation (a b:ℕ) :
    C (2:ℚ)*X*(P^(2*a+1)*Q^(2*b+1)).derivative -
      C (2*((a:ℚ)+b+1))*(P^(2*a+1)*Q^(2*b+1)) =
    C (2*(a:ℚ)+1)*(P^(2*a)*Q^(2*(b+1))) +
      C (2*(b:ℚ)+1)*(P^(2*(a+1))*Q^(2*b)):=by
  rw [Polynomial.derivative_mul, derivative_P, derivative_Q]
  rw [show 2*(b+1)=2*b+2 by omega, show 2*(a+1)=2*a+2 by omega]
  simp only [pow_add, pow_one, Nat.cast_mul, Nat.cast_ofNat, map_add, map_mul, map_one]
  unfold P Q
  have hC:C (2:ℚ) = (2:Polynomial ℚ):=by
    first
    | exact map_natCast (Polynomial.C:ℚ →+* Polynomial ℚ) 2
    | simpa using (map_natCast (Polynomial.C:ℚ →+* Polynomial ℚ) 2)
    | rw [show (2:ℚ) = 1+1 by norm_num, map_add, map_one] <;> norm_num
  rw [hC]
  ring
theorem altCentral_step (a b:ℕ) :
    (2*(a:ℚ)+1)*altCentral a (b+1)+(2*(b:ℚ)+1)*altCentral (a+1) b = 0:=by
  have h:=congrArg (fun F:Polynomial ℚ => F.coeff (a+b+1)) (central_poly_relation a b)
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul] at h
  rw [mul_assoc, Polynomial.coeff_C_mul, middle_deriv_succ] at h
  have hi:a+(b+1) = a+b+1:=by omega
  have hj:a+1+b = a+b+1:=by omega
  unfold altCentral
  rw [hi,hj]
  push_cast at h
  linear_combination -h
theorem altCentral_base (b:ℕ):altCentral 0 b = (-1:ℚ)^b*((2*b).choose b:ℚ):=by
  unfold altCentral P Q
  simp only [mul_zero, pow_zero, one_mul, zero_add]
  rw [show (X:Polynomial ℚ)-1=X+C (-1:ℚ) by simp [sub_eq_add_neg],
    Polynomial.coeff_X_add_C_pow, show 2*b-b=b by omega]
theorem altCentral_closed (a b:ℕ) :
    altCentral a b * (a.factorial:ℚ)*(b.factorial:ℚ)*((a+b).factorial:ℚ) =
      (-1:ℚ)^b*((2*a).factorial:ℚ)*((2*b).factorial:ℚ):=by
  induction a generalizing b with
  | zero =>
    rw [altCentral_base]
    simp only [Nat.factorial_zero, Nat.cast_one, mul_one, zero_add, one_mul, zero_mul]
    have h:=Nat.choose_mul_factorial_mul_factorial (n:=2*b) (k:=b) (by omega)
    rw [show 2*b-b=b by omega] at h
    have hq:((2*b).choose b:ℚ)*(b.factorial:ℚ)*(b.factorial:ℚ)=((2*b).factorial:ℚ):=by exact_mod_cast h
    linear_combination (-1:ℚ)^b*hq
  | succ a ih =>
    have h:=altCentral_step a b
    have h0:=ih (b+1)
    rw [Nat.factorial_succ b, show 2*(b+1)=2*b+2 by omega,
      Nat.factorial_succ (2*b+1), Nat.factorial_succ (2*b), pow_succ] at h0
    rw [Nat.factorial_succ a, show 2*(a+1)=2*a+2 by omega,
      Nat.factorial_succ (2*a+1), Nat.factorial_succ (2*a),
      show a+1+b=a+(b+1) by omega]
    push_cast at h0 ⊢
    have hb:(b:ℚ)+1 ≠ 0:=by positivity
    have hb' : 2*(b:ℚ)+1 ≠ 0:=by positivity
    apply (mul_left_cancel₀ (mul_ne_zero hb hb'))
    linear_combination ((a:ℚ)+1)*((b:ℚ)+1)*(a.factorial:ℚ)*(b.factorial:ℚ)*((a+(b+1)).factorial:ℚ)*h - ((a:ℚ)+1)*(2*(a:ℚ)+1)*h0
end
end N57.N21.N28
namespace N57.N21.N32
open Polynomial N57.N21.N28
noncomputable section
def shiftedAlt (n s:ℕ):ℚ :=
  ∑ l ∈ Finset.range (2*n+1), (-1:ℚ)^l*((2*n).choose l:ℚ)*
    (if 2*s ≤ l ∧ l ≤ 2*n-2*s then ((2*n-4*s).choose (l-2*s):ℚ) else 0)
theorem neg_power_reflect (n l:ℕ) (hl:l ≤ 2*n) :
    (-1:ℚ)^(2*n-l)=(-1:ℚ)^l:=by
  have h:(-1:ℚ)^(2*n-l)*(-1:ℚ)^l=1:=by
    rw [←pow_add, Nat.sub_add_cancel hl, pow_mul]
    norm_num
  have h2:((-1:ℚ)^l)^2=1:=by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
  calc
    _ = ((-1:ℚ)^(2*n-l)*(-1:ℚ)^l)*(-1:ℚ)^l:=by rw [mul_assoc,←pow_two,h2,mul_one]
    _ = _:=by rw [h,one_mul]
theorem shiftedAlt_eq (n s:ℕ) (hs:2*s ≤ n):shiftedAlt n s=altCentral (n-2*s) n:=by
  let m:=2*n-2*s
  have hm:n-2*s+n=m:=by dsimp [m]; omega
  have ha:2*(n-2*s)=2*n-4*s:=by omega
  unfold altCentral
  rw [hm, mul_comm, Polynomial.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun ij => (Q^(2*n)).coeff ij.1 * (P^(2*(n-2*s))).coeff ij.2) m]
  have hterm (l:ℕ) (hl:l ≤ m) :
      (Q^(2*n)).coeff l * (P^(2*(n-2*s))).coeff (m-l) =
      (-1:ℚ)^l*((2*n).choose l:ℚ)*
      (if 2*s ≤ l ∧ l ≤ 2*n-2*s then ((2*n-4*s).choose (l-2*s):ℚ) else 0):=by
    have hq:Q=X+C (-1:ℚ):=by simp [Q,sub_eq_add_neg]
    have hp:P=X+C (1:ℚ):=by simp [P]
    rw [hq,hp,Polynomial.coeff_X_add_C_pow,Polynomial.coeff_X_add_C_pow,
      neg_power_reflect n l (by dsimp [m] at hl; omega),one_pow,ha]
    by_cases h:2*s ≤ l
    · rw [if_pos ⟨h,by simpa [m] using hl⟩]
      have hidx:m-l=(2*n-4*s)-(l-2*s):=by dsimp [m]; omega
      rw [hidx]
      have hc:(2*n-4*s).choose (2*n-4*s-(l-2*s))=(2*n-4*s).choose (l-2*s):=by
        first | exact Nat.choose_symm (by dsimp [m] at hl; omega) | exact (Nat.choose_symm (by dsimp [m] at hl; omega)).symm
      rw [hc]
      ring
    · have hz:2*n-4*s < m-l:=by omega
      rw [if_neg (fun hh => h hh.1),Nat.choose_eq_zero_of_lt hz,Nat.cast_zero] <;> ring
  unfold shiftedAlt
  calc
    _ = ∑ l ∈ Finset.range (m+1), (-1:ℚ)^l*((2*n).choose l:ℚ)*
        (if 2*s ≤ l ∧ l ≤ 2*n-2*s then ((2*n-4*s).choose (l-2*s):ℚ) else 0):=by
      symm
      apply Finset.sum_subset
      · exact Finset.range_mono (by dsimp [m]; omega)
      · intro l hl hnot
        have h:¬l ≤ 2*n-2*s:=by
          intro hh
          exact hnot (Finset.mem_range.mpr (by dsimp [m]; omega))
        simp [h]
    _ = _:=by
      apply Finset.sum_congr rfl
      intro l hl
      exact (hterm l (by have:=Finset.mem_range.mp hl; omega)).symm
theorem shiftedAlt_closed (n s:ℕ) (hs:2*s ≤ n) :
    shiftedAlt n s=(-1:ℚ)^n*((2*n).factorial:ℚ)*((2*n-4*s).factorial:ℚ)/
      ((n.factorial:ℚ)*((n-2*s).factorial:ℚ)*((2*n-2*s).factorial:ℚ)):=by
  rw [shiftedAlt_eq n s hs]
  have h:=altCentral_closed (n-2*s) n
  rw [show 2*(n-2*s)=2*n-4*s by omega, show n-2*s+n=2*n-2*s by omega] at h
  have hf (k:ℕ):(k.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero k
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero (hf n) (hf (n-2*s))) (hf (2*n-2*s)))).2
  linear_combination h
end
end N57.N21.N32
namespace N57.N21.N32
open N57.N21.N23 N57.N21.N24 N57.N21.N25 N57.N21.N26 N57.N21.N27 N57.N21.N30
noncomputable section
theorem fall_pair (x:ℚ) (s:ℕ) :
    fall (2*x) (2*s)=4^s*fall x s*fall (x-1/2) s:=by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show 2*(s+1)=2*s+1+1 by omega,fall_succ (2*x) (2*s+1),fall_succ (2*x) (2*s),ih,
      pow_succ,fall_succ x s,fall_succ (x-1/2) s]
    push_cast
    ring
theorem rising_neg_fall (x:ℚ) (s:ℕ):rising (-x) s=(-1:ℚ)^s*fall x s:=by
  induction s with
  | zero => simp [rising]
  | succ s ih => rw [rising_succ,ih,pow_succ,fall_succ]; ring
theorem fall_nat_factorial (n s:ℕ) (hs:s ≤ n) :
    fall (n:ℚ) s=(n.factorial:ℚ)/((n-s).factorial:ℚ) :=
  fallProd_factorial_div n s hs
theorem half_fall_factorial (n s:ℕ) (hs:s ≤ n) :
    fall ((n:ℚ)-1/2) s=((2*n).factorial:ℚ)*((n-s).factorial:ℚ)/
      (4^s*((2*n-2*s).factorial:ℚ)*(n.factorial:ℚ)):=by
  have h:=fall_pair (n:ℚ) s
  rw [show 2*(n:ℚ)=((2*n:ℕ):ℚ) by push_cast; ring,
    fall_nat_factorial (2*n) (2*s) (by omega), fall_nat_factorial n s hs] at h
  have hf (k:ℕ):(k.factorial:ℚ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
  have hp:(4:ℚ)^s≠0:=pow_ne_zero _ (by norm_num)
  field_simp [hf,hp] at h ⊢
  linear_combination -h
theorem coeffD_factorial (n s:ℕ) (hs:2*s ≤ n) :
    coeffD (2*n) s=(n.factorial:ℚ)^2*((2*n-2*s).factorial:ℚ)^2 /
      ((s.factorial:ℚ)^2*((2*n-4*s).factorial:ℚ)*((n-s).factorial:ℚ)^2*((2*n).factorial:ℚ)):=by
  unfold coeffD
  rw [show ((2*n:ℕ):ℚ)/2=(n:ℚ) by push_cast; ring,fall_nat_factorial n (2*s) hs]
  rw [show 1/2-(n:ℚ)+(s:ℚ) = -(((n-s:ℕ):ℚ)-1/2) by rw [Nat.cast_sub (show s ≤ n by omega)]; ring,
    show 1/2-(n:ℚ) = -((n:ℚ)-1/2) by ring,
    rising_neg_fall, rising_neg_fall,
    half_fall_factorial (n-s) s (by omega), half_fall_factorial n s (by omega)]
  rw [show 2*(n-s)=2*n-2*s by omega,show 2*n-2*s-2*s=2*n-4*s by omega,
    show n-s-s=n-2*s by omega]
  have hf (k:ℕ):(k.factorial:ℚ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
  have hp:(4:ℚ)^s≠0:=pow_ne_zero _ (by norm_num)
  have hn:(-1:ℚ)^s≠0:=pow_ne_zero _ (by norm_num)
  field_simp [hf,hp,hn] <;> ring
theorem choose_factorialQ (n k:ℕ) (hk:k ≤ n) :
    (n.choose k:ℚ)=(n.factorial:ℚ)/((k.factorial:ℚ)*((n-k).factorial:ℚ)):=by
  have h:(n.choose k:ℚ)*(k.factorial:ℚ)*((n-k).factorial:ℚ)=(n.factorial:ℚ):=by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hf (k:ℕ):(k.factorial:ℚ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
  apply (eq_div_iff (mul_ne_zero (hf k) (hf (n-k)))).2
  linear_combination h
def franelGammaTerm (n s:ℕ):ℚ :=
  (n.choose (2*s):ℚ)*((2*s).choose s:ℚ)*((2*n-2*s).choose (n-s):ℚ)
theorem even_basis_term (n s:ℕ) (hs:2*s ≤ n) :
    (-1:ℚ)^n*directCoeff (2*n) (2*s)*shiftedAlt n s=franelGammaTerm n s:=by
  rw [directCoeff_even (2*n) s (by omega),coeffD_factorial n s hs,shiftedAlt_closed n s hs]
  have hsign:((-1:ℚ)^n)^2=1:=by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have hf (k:ℕ):(k.factorial:ℚ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
  calc
    _ = ((-1:ℚ)^n)^2 * franelGammaTerm n s:=by
      unfold franelGammaTerm
      rw [choose_factorialQ n (2*s) hs,choose_factorialQ (2*s) s (by omega),
        choose_factorialQ (2*n-2*s) (n-s) (by omega),show 2*s-s=s by omega,
        show 2*n-2*s-(n-s)=n-s by omega]
      field_simp [hf] <;> ring
    _ = _:=by rw [hsign,one_mul]
theorem even_W_gamma (n:ℕ) :
    (-1:ℚ)^n * (∑ l ∈ Finset.range (2*n+1), (-1:ℚ)^l*((2*n).choose l:ℚ)*W (2*n) l) =
      ∑ s ∈ Finset.range (n/2+1),franelGammaTerm n s:=by
  let H:ℕ → ℕ → ℚ:=fun j l => (-1:ℚ)^n * directCoeff (2*n) j *
    ((-1:ℚ)^l*((2*n).choose l:ℚ)*basis (2*n) j l)
  calc
    _ = ∑ l ∈ Finset.range (2*n+1), ∑ j ∈ Finset.range (2*n+1), H j l:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl
      rw [W_basis (2*n) l (by have:=Finset.mem_range.mp hl; omega)]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      dsimp [H]
      ring
    _ = ∑ j ∈ Finset.range (2*n+1), ∑ l ∈ Finset.range (2*n+1), H j l:=Finset.sum_comm
    _ = ∑ j ∈ Finset.range (2*n+1), if j%2=0 then
          (if j/2 ≤ n/2 then franelGammaTerm n (j/2) else 0) else 0:=by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ 2*n:=by have:=Finset.mem_range.mp hj; omega
      by_cases he:j%2=0
      · rw [if_pos he]
        by_cases hc:j/2 ≤ n/2
        · rw [if_pos hc]
          have h:2*(j/2) ≤ n:=by omega
          have hj2:2*(j/2)=j:=by omega
          calc
            _ = (-1:ℚ)^n * directCoeff (2*n) (2*(j/2)) * shiftedAlt n (j/2):=by
              unfold shiftedAlt
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro l hl
              dsimp [H]
              rw [hj2]
              unfold basis
              rw [show 2*n-2*j=2*n-4*(j/2) by omega]
            _ = _:=even_basis_term n (j/2) h
        · rw [if_neg hc]
          apply Finset.sum_eq_zero
          intro l hl
          dsimp [H]
          rw [directCoeff_cutoff (2*n) j hj' (by omega),mul_zero,zero_mul]
      · rw [if_neg he]
        have hj2:2*(j/2)+1=j:=by omega
        have hz:=directCoeff_odd (2*n) (j/2) (by omega)
        rw [hj2] at hz
        apply Finset.sum_eq_zero
        intro l hl
        simp [H,hz]
    _ = ∑ s ∈ Finset.range (n+1), if s ≤ n/2 then franelGammaTerm n s else 0:=by
      rw [padded_even_sum (fun s:ℕ => if s ≤ n/2 then franelGammaTerm n s else 0) (2*n)]
      rw [show 2*n/2=n by omega]
    _ = _:=extend_cutoff (franelGammaTerm n) (n/2) n (by omega)
end
end N57.N21.N32
open scoped BigOperators
open scoped BigOperators
open Polynomial
namespace N57.N21.N33
noncomputable section
theorem vandermondeQ (a b m:ℕ) :
    (∑ j ∈ Finset.range (m+1), (a.choose j:ℚ)*(b.choose (m-j):ℚ)) = ((a+b).choose m:ℚ):=by
  have h:=congrArg (fun P:Polynomial ℚ => P.coeff m)
    (pow_add (X+C (1:ℚ)) a b).symm
  rw [Polynomial.coeff_mul] at h
  have hanti:=Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun ij:ℕ × ℕ => ((X+C (1:ℚ))^a).coeff ij.1 * ((X+C (1:ℚ))^b).coeff ij.2) m
  have h' : (∑ j ∈ Finset.range (m+1), ((X+C (1:ℚ))^a).coeff j * ((X+C (1:ℚ))^b).coeff (m-j)) =
      ((X+C (1:ℚ))^(a+b)).coeff m:=hanti.symm.trans h
  simpa only [Polynomial.coeff_X_add_C_pow, one_pow, mul_one, one_mul, mul_comm] using h'
theorem choose_fact (n k:ℕ) (hk:k ≤ n) :
    (n.choose k:ℚ)=(n.factorial:ℚ)/((k.factorial:ℚ)*((n-k).factorial:ℚ)):=by
  have h:(n.choose k:ℚ)*(k.factorial:ℚ)*((n-k).factorial:ℚ)=(n.factorial:ℚ):=by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hf (j:ℕ):(j.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero j
  apply (eq_div_iff (mul_ne_zero (hf k) (hf (n-k)))).2
  linear_combination h
def gammaWeight (n s:ℕ):ℚ:=(n.choose (2*s):ℚ)*((2*s).choose s:ℚ)
def shiftedChoose (n s k:ℕ):ℚ:=if s ≤ k then ((n-2*s).choose (k-s):ℚ) else 0
theorem pair_term (n k s:ℕ) (hk:k ≤ n) (hs:s ≤ k) :
    (n.choose k:ℚ)*((n-k).choose s:ℚ)*(k.choose (k-s):ℚ) = gammaWeight n s * shiftedChoose n s k:=by
  unfold gammaWeight shiftedChoose
  rw [if_pos hs]
  by_cases ht:s ≤ n-k
  · have h2:2*s ≤ n:=by omega
    have h3:k-s ≤ n-2*s:=by omega
    rw [choose_fact n k hk, choose_fact (n-k) s ht, choose_fact k (k-s) (by omega),
      choose_fact n (2*s) h2, choose_fact (2*s) s (by omega), choose_fact (n-2*s) (k-s) h3,
      show k-(k-s)=s by omega, show 2*s-s=s by omega, show n-2*s-(k-s)=n-k-s by omega]
    have hf (j:ℕ):(j.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero j
    field_simp [hf] <;> ring
  · rw [Nat.choose_eq_zero_of_lt (show n-k < s by omega), Nat.cast_zero, mul_zero, zero_mul]
    by_cases h2:2*s ≤ n
    · rw [Nat.choose_eq_zero_of_lt (show n-2*s < k-s by omega),Nat.cast_zero,mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (show n < 2*s by omega),Nat.cast_zero,zero_mul,zero_mul]
theorem pair_square (n k:ℕ) (hk:k ≤ n) :
    (n.choose k:ℚ)^2 = ∑ s ∈ Finset.range (n+1), gammaWeight n s * shiftedChoose n s k:=by
  have h:=vandermondeQ (n-k) k k
  rw [show n-k+k=n by omega] at h
  calc
    _ = (n.choose k:ℚ) * ∑ s ∈ Finset.range (k+1), ((n-k).choose s:ℚ)*(k.choose (k-s):ℚ):=by rw [h,pow_two]
    _ = ∑ s ∈ Finset.range (k+1), gammaWeight n s * shiftedChoose n s k:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      rw [← mul_assoc]
      exact pair_term n k s hk (by have:=Finset.mem_range.mp hs; omega)
    _ = _:=by
      apply Finset.sum_subset
      · exact Finset.range_mono (by omega)
      · intro s hsn hnot
        have hs:¬s ≤ k:=by intro hh; exact hnot (Finset.mem_range.mpr (by omega))
        simp [shiftedChoose,hs]
theorem shifted_vandermonde (n s:ℕ) (hs:2*s ≤ n) :
    (∑ k ∈ Finset.range (n+1), (n.choose k:ℚ)*shiftedChoose n s k) = ((2*n-2*s).choose (n-s):ℚ):=by
  let f:ℕ → ℚ:=fun k => (n.choose k:ℚ)*shiftedChoose n s k
  have href:(∑ k ∈ Finset.range (n+1), f (n-k)) = ∑ k ∈ Finset.range (n+1), f k:=by
    simpa [Nat.add_sub_cancel] using Finset.sum_range_reflect f (n+1)
  change (∑ k ∈ Finset.range (n+1), f k) = _
  rw [← href]
  calc
    _ = ∑ k ∈ Finset.range (n-s+1), f (n-k):=by
      symm
      apply Finset.sum_subset
      · exact Finset.range_mono (by omega)
      · intro k hk hnot
        have hk' : k ≤ n:=by have:=Finset.mem_range.mp hk; omega
        have hh:¬s ≤ n-k:=by intro h; exact hnot (Finset.mem_range.mpr (by omega))
        simp [f,shiftedChoose,hh]
    _ = ∑ k ∈ Finset.range (n-s+1), (n.choose k:ℚ)*((n-2*s).choose (n-s-k):ℚ):=by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ n-s:=by have:=Finset.mem_range.mp hk; omega
      have hc:n.choose (n-k)=n.choose k:=by
        first | exact Nat.choose_symm (by omega) | exact (Nat.choose_symm (by omega)).symm
      simp only [f,shiftedChoose,if_pos (show s ≤ n-k by omega),hc,show n-k-s=n-s-k by omega]
    _ = _:=by
      rw [vandermondeQ, show n+(n-2*s)=2*n-2*s by omega]
theorem franel_gamma (n:ℕ) :
    (∑ k ∈ Finset.range (n+1), (n.choose k:ℚ)^3) =
      ∑ s ∈ Finset.range (n/2+1), gammaWeight n s * ((2*n-2*s).choose (n-s):ℚ):=by
  calc
    _ = ∑ k ∈ Finset.range (n+1), ∑ s ∈ Finset.range (n+1),
        gammaWeight n s * ((n.choose k:ℚ)*shiftedChoose n s k):=by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ n:=by have:=Finset.mem_range.mp hk; omega
      rw [pow_succ, pair_square n k hk', Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s hss
      ring
    _ = ∑ s ∈ Finset.range (n+1), ∑ k ∈ Finset.range (n+1),
        gammaWeight n s * ((n.choose k:ℚ)*shiftedChoose n s k):=Finset.sum_comm
    _ = ∑ s ∈ Finset.range (n+1), gammaWeight n s * ((2*n-2*s).choose (n-s):ℚ):=by
      apply Finset.sum_congr rfl
      intro s hss
      rw [← Finset.mul_sum]
      by_cases hs:2*s ≤ n
      · rw [shifted_vandermonde n s hs]
      · simp [gammaWeight,Nat.choose_eq_zero_of_lt (show n < 2*s by omega)]
    _ = _:=by
      symm
      apply Finset.sum_subset
      · exact Finset.range_mono (by omega)
      · intro s hss hnot
        have hs:n < 2*s:=by
          by_contra hh
          exact hnot (Finset.mem_range.mpr (by omega))
        simp [gammaWeight,Nat.choose_eq_zero_of_lt hs]
end
end N57.N21.N33
namespace N57.N21.N33
open N57.N21.N23 N57.N21.N27 N57.N21.N28 N57.N21.N30
noncomputable section
theorem lower_even_original (n r i:ℕ) (hr:r ≤ n) (hi:i ≤ n-r) :
    lowerTerm (2*n) r i = originalQ n r i:=by
  rw [originalQ_eq_oriented n r i hr hi]
  unfold lowerTerm orientedQ
  rw [show ((2*n:ℕ):ℚ)/2=(n:ℚ) by push_cast; ring,
    ← Nat.cast_sub (show r ≤ 2*n by omega)] <;> rfl
theorem lower_even_zero (n r i:ℕ) (h:n < r+i):lowerTerm (2*n) r i = 0:=by
  unfold lowerTerm
  rw [show ((2*n:ℕ):ℚ)/2=(n:ℚ) by push_cast; ring]
  have hz:fall (n:ℚ) (r+i)=0:=by
    unfold fall
    exact Finset.prod_eq_zero (Finset.mem_range.mpr h) (sub_self (n:ℚ))
  simp [hz]
def evenSlot (n r j:ℕ):ℚ:=(-1:ℚ)^(r+j)*lowerByIndex (2*n) (r+j) r
theorem even_slot (n r j:ℕ) :
    evenSlot n r j = if j%2=0 then (-1:ℚ)^r*lowerTerm (2*n) r (j/2) else 0:=by
  unfold evenSlot lowerByIndex
  rw [show r+j-r=j by omega]
  by_cases h:j%2=0
  · simp only [if_pos h]
    have hj:j=2*(j/2):=by omega
    have hs:(-1:ℚ)^(r+j)=(-1:ℚ)^r:=by
      rw [pow_add]
      have he:(-1:ℚ)^j=1:=by
        calc
          _ = (-1:ℚ)^(2*(j/2)):=congrArg (fun k:ℕ => (-1:ℚ)^k) hj
          _ = 1:=by rw [pow_mul] <;> norm_num
      rw [he,mul_one]
    rw [hs]
  · simp [h]
theorem even_row (n r:ℕ) (hr:r ≤ 2*n) :
    (∑ j ∈ Finset.range (2*n-r+1), evenSlot n r j) =
      if r ≤ n then ∑ i ∈ Finset.range (n-r+1), (-1:ℚ)^r*originalQ n r i else 0:=by
  simp_rw [even_slot]
  rw [padded_even_sum (fun i:ℕ => (-1:ℚ)^r*lowerTerm (2*n) r i) (2*n-r)]
  by_cases h:r ≤ n
  · rw [if_pos h]
    calc
      _ = ∑ i ∈ Finset.range (n-r+1), (-1:ℚ)^r*lowerTerm (2*n) r i:=by
        symm
        apply Finset.sum_subset
        · exact Finset.range_mono (by omega)
        · intro i hi hnot
          have hz:n < r+i:=by
            by_contra hh
            exact hnot (Finset.mem_range.mpr (by omega))
          rw [lower_even_zero n r i hz,mul_zero]
      _ = _:=by
        apply Finset.sum_congr rfl
        intro i hi
        rw [lower_even_original n r i h (by have:=Finset.mem_range.mp hi; omega)]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    rw [lower_even_zero n r i (by omega),mul_zero]
theorem even_W_original_rows (n:ℕ) :
    (-1:ℚ)^n * (∑ l ∈ Finset.range (2*n+1), (-1:ℚ)^l*((2*n).choose l:ℚ)*W (2*n) l) =
      ∑ r ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n-r+1), (-1:ℚ)^(n-r)*originalQ n r i:=by
  calc
    _ = (-1:ℚ)^n * (∑ l ∈ Finset.range (2*n+1), ∑ r ∈ Finset.range (l+1), evenSlot n r (l-r)):=by
      congr 1
      apply Finset.sum_congr rfl
      intro l hl
      rw [mul_assoc,weighted_W_factorial (2*n) l (by have:=Finset.mem_range.mp hl; omega),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have he:r+(l-r)=l:=by have:=Finset.mem_range.mp hr; omega
      simp only [evenSlot,he]
    _ = (-1:ℚ)^n * (∑ r ∈ Finset.range (2*n+1), ∑ j ∈ Finset.range (2*n-r+1), evenSlot n r j):=by
      rw [triangle_diag_ring (evenSlot n) (2*n)]
    _ = (-1:ℚ)^n * (∑ r ∈ Finset.range (2*n+1), if r ≤ n then
        ∑ i ∈ Finset.range (n-r+1), (-1:ℚ)^r*originalQ n r i else 0):=by
      congr 1
      apply Finset.sum_congr rfl
      intro r hr
      exact even_row n r (by have:=Finset.mem_range.mp hr; omega)
    _ = (-1:ℚ)^n * (∑ r ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n-r+1), (-1:ℚ)^r*originalQ n r i):=by
      rw [extend_cutoff (fun r => ∑ i ∈ Finset.range (n-r+1), (-1:ℚ)^r*originalQ n r i) n (2*n) (by omega)]
    _ = _:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [original_sign n r (by have:=Finset.mem_range.mp hr; omega),mul_assoc]
end
end N57.N21.N33
namespace N57.N21.N33
open N57.N21.N30 N57.N21.N32
theorem original_rows_franel (n:ℕ) :
    (∑ r ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n-r+1), (-1:ℚ)^(n-r)*originalQ n r i) =
      ∑ k ∈ Finset.range (n+1), (n.choose k:ℚ)^3:=by
  rw [← even_W_original_rows n, even_W_gamma n, franel_gamma n] <;> rfl
end N57.N21.N33
namespace N57.N21.N33
open Polynomial N57.N21.N30
noncomputable section
def trinomialZ (m:ℕ):ℤ:=((X^2+X+1:Polynomial ℤ)^m).coeff m
theorem evenBinCoeff (m j:ℕ):((X^2+1:Polynomial ℤ)^m).coeff j =
    if j%2=0 then (m.choose (j/2):ℤ) else 0:=by
  rw [add_pow, Polynomial.finsetSum_coeff]
  have ht (i:ℕ):(((X^2:Polynomial ℤ)^i * 1^(m-i)) * (m.choose i:Polynomial ℤ)).coeff j =
      if 2*i=j then (m.choose i:ℤ) else 0:=by
    rw [one_pow,mul_one,←pow_mul,←Polynomial.C_eq_natCast,Polynomial.coeff_mul_C,Polynomial.coeff_X_pow]
    by_cases h:2*i=j
    · simp [h]
    · simp [h,Ne.symm h]
  simp_rw [ht]
  by_cases he:j%2=0
  · rw [if_pos he]
    by_cases hj:j/2 ≤ m
    · rw [Finset.sum_eq_single (j/2)]
      · rw [if_pos (show 2*(j/2)=j by omega)]
      · intro i hi hne
        rw [if_neg (show 2*i≠j by omega)]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (by omega))).elim
    · rw [Nat.choose_eq_zero_of_lt (show m < j/2 by omega),Nat.cast_zero]
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [if_neg (show 2*i≠j by omega)]
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (show 2*i≠j by omega)]
theorem trinomial_expansion (m:ℕ):trinomialZ m =
    ∑ i ∈ Finset.range (m/2+1), (m.choose (2*i):ℤ)*((2*i).choose i:ℤ):=by
  unfold trinomialZ
  rw [show (X^2+X+1:Polynomial ℤ) = (X^2+1)+X by ring,add_pow,Polynomial.finsetSum_coeff]
  have ht (j:ℕ) (hj:j ≤ m) :
      ((((X^2+1:Polynomial ℤ)^j)*X^(m-j))*(m.choose j:Polynomial ℤ)).coeff m =
        if j%2=0 then (m.choose (2*(j/2)):ℤ)*((2*(j/2)).choose (j/2):ℤ) else 0:=by
    rw [←Polynomial.C_eq_natCast,Polynomial.coeff_mul_C,Polynomial.coeff_mul_X_pow',
      if_pos (show m-j ≤ m by omega),show m-(m-j)=j by omega,evenBinCoeff]
    by_cases he:j%2=0
    · simp only [if_pos he]
      rw [show 2*(j/2)=j by omega] <;> ring
    · simp [he]
  calc
    _ = ∑ j ∈ Finset.range (m+1), if j%2=0 then
          (m.choose (2*(j/2)):ℤ)*((2*(j/2)).choose (j/2):ℤ) else 0:=by
      apply Finset.sum_congr rfl
      intro j hj
      exact ht j (by have:=Finset.mem_range.mp hj; omega)
    _ = _:=padded_even_sum (fun i:ℕ => (m.choose (2*i):ℤ)*((2*i).choose i:ℤ)) m
theorem choose_chainQ (m l u:ℕ) (hl:l ≤ m) (hu:u ≤ l) :
    (m.choose l:ℚ)*(l.choose u:ℚ) = (m.choose u:ℚ)*((m-u).choose (l-u):ℚ):=by
  have hfact (n k:ℕ) (hk:k ≤ n):(n.choose k:ℚ)=
      (n.factorial:ℚ)/((k.factorial:ℚ)*((n-k).factorial:ℚ)):=by
    have h:(n.choose k:ℚ)*(k.factorial:ℚ)*((n-k).factorial:ℚ)=(n.factorial:ℚ):=by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
    have hf (k:ℕ):(k.factorial:ℚ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
    apply (eq_div_iff (mul_ne_zero (hf k) (hf (n-k)))).2
    linear_combination h
  rw [hfact m l hl,hfact l u hu,hfact m u (by omega),hfact (m-u) (l-u) (by omega),
    show m-u-(l-u)=m-l by omega]
  have hf (k:ℕ):(k.factorial:ℚ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
  field_simp [hf] <;> ring
def BQ (m i:ℕ):ℚ:=(m.choose (2*i):ℚ)*((2*i).choose i:ℚ)
theorem convolution_term (m l i j:ℕ) (hl:l ≤ m) (hi:2*i ≤ l) (hj:2*j ≤ m-l) :
    (m.choose l:ℚ)^2 * BQ l i * BQ (m-l) j =
      BQ m i * BQ m j * ((m-2*i).choose (l-2*i):ℚ)*((m-2*j).choose (m-l-2*j):ℚ):=by
  have hsym:m.choose (m-l)=m.choose l:=by
    first | exact Nat.choose_symm hl | exact (Nat.choose_symm hl).symm
  have h1:=choose_chainQ m l (2*i) hl hi
  have h2:=choose_chainQ m (m-l) (2*j) (by omega) hj
  rw [hsym] at h2
  unfold BQ
  calc
    _ = ((m.choose l:ℚ)*(l.choose (2*i):ℚ))*((m.choose l:ℚ)*((m-l).choose (2*j):ℚ))*
      ((2*i).choose i:ℚ)*((2*j).choose j:ℚ):=by ring
    _ = _:=by rw [h1,h2]; ring
end
end N57.N21.N33
namespace N57.N21.N34
open N57.N21.N30 N57.N21.N33
noncomputable section
theorem convolution_row_factor (n r i:ℕ) (hr:r ≤ n) (hi:i ≤ n-r) :
    (4:ℚ)^r * ((2*n).choose (2*n-r):ℚ) * BQ (2*n-r) i * BQ (2*n-r) (n-r-i) =
      ((2*n).choose n:ℚ) * originalQ n r i:=by
  unfold BQ originalQ
  rw [choose_fact (2*n) (2*n-r) (by omega), choose_fact (2*n-r) (2*i) (by omega),
    choose_fact (2*i) i (by omega), choose_fact (2*n-r) (2*(n-r-i)) (by omega),
    choose_fact (2*(n-r-i)) (n-r-i) (by omega), choose_fact (2*n) n (by omega)]
  rw [show 2*n-(2*n-r)=r by omega, show 2*i-i=i by omega,
    show 2*(n-r-i)-(n-r-i)=n-r-i by omega,
    show 2*n-r-2*(n-r-i)=r+2*i by omega, show 2*n-n=n by omega]
  have hf (k:ℕ):(k.factorial:ℚ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero k
  field_simp [hf] <;> ring
theorem convolution_row_weight (n r i:ℕ) (hr:r ≤ n) (hi:i ≤ n-r) :
    ((2*n).choose (2*n-r):ℚ) * BQ (2*n-r) i * BQ (2*n-r) (n-r-i) / (-4:ℚ)^(2*n-r) =
      ((2*n).choose n:ℚ) / (-16:ℚ)^n * ((-1:ℚ)^(n-r)*originalQ n r i):=by
  have h:=convolution_row_factor n r i hr hi
  have hsign:(-1:ℚ)^(n-r)*(-4:ℚ)^(2*n-r)*(4:ℚ)^r = (-16:ℚ)^n:=by
    rw [show 2*n-r=n+(n-r) by omega, pow_add]
    have ha:(-1:ℚ)^(n-r)*(-4:ℚ)^(n-r)=4^(n-r):=by rw [← mul_pow]; norm_num
    calc
      _ = (-4:ℚ)^n*((-1:ℚ)^(n-r)*(-4:ℚ)^(n-r))*(4:ℚ)^r:=by ring
      _ = _:=by rw [ha, mul_assoc, ←pow_add, show n-r+r=n by omega, ←mul_pow]; norm_num
  have h4:(4:ℚ)^r ≠ 0:=pow_ne_zero _ (by norm_num)
  have h16:(-16:ℚ)^n ≠ 0:=pow_ne_zero _ (by norm_num)
  have hneg:(-4:ℚ)^(2*n-r) ≠ 0:=pow_ne_zero _ (by norm_num)
  field_simp [h4,h16,hneg]
  calc
    _ = ((2*n).choose (2*n-r):ℚ)*BQ (2*n-r) i*BQ (2*n-r) (n-r-i)*
        ((-1:ℚ)^(n-r)*(-4:ℚ)^(2*n-r)*(4:ℚ)^r):=by rw [hsign] <;> ring
    _ = _:=by
      calc
        _ = ((4:ℚ)^r*((2*n).choose (2*n-r):ℚ)*BQ (2*n-r) i*BQ (2*n-r) (n-r-i))*
            ((-1:ℚ)^(n-r)*(-4:ℚ)^(2*n-r)):=by ring
        _ = _:=by rw [h]; ring
end
end N57.N21.N34
namespace N57.N21.N35
open N57.N21.N28 N57.N21.N29 N57.N21.N30 N57.N21.N31 N57.N21.N33
noncomputable section
theorem nested_integer_transfer {R:Type*} [CommRing R] (a d:ℕ → ℕ → ℤ)
    (v:ℕ → ℕ → R) (m:ℕ → ℕ) (n:ℕ) (b:ℤ)
    (hd:∀ i < n, ∀ j < m i, d i j ≠ 0)
    (hv:∀ i < n, ∀ j < m i, (d i j:R)*v i j=1)
    (hQ:(∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (m i), (a i j:ℚ)/(d i j:ℚ))=(b:ℚ)) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (m i), (a i j:R)*v i j)=(b:R):=by
  let A:ℕ → ℕ → ℤ:=fun i j => if i=n then -b else a i j
  let D:ℕ → ℕ → ℤ:=fun i j => if i=n then 1 else d i j
  let V:ℕ → ℕ → R:=fun i j => if i=n then 1 else v i j
  let M:ℕ → ℕ:=fun i => if i=n then 1 else m i
  have hD (i:ℕ) (hi:i<n+1) (j:ℕ) (hj:j<M i):D i j≠0:=by
    by_cases h:i=n
    · simp [D,h]
    · simp only [M,if_neg h] at hj
      simpa [D,h] using hd i (by omega) j hj
  have hV (i:ℕ) (hi:i<n+1) (j:ℕ) (hj:j<M i):(D i j:R)*V i j=1:=by
    by_cases h:i=n
    · simp [D,V,h]
    · simp only [M,if_neg h] at hj
      simpa [D,V,h] using hv i (by omega) j hj
  have hqrow:(∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (M i), (A i j:ℚ)/(D i j:ℚ)) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (m i), (a i j:ℚ)/(d i j:ℚ):=by
    apply Finset.sum_congr rfl
    intro i hi
    have h:i≠n:=by have:=Finset.mem_range.mp hi; omega
    simp [A,D,M,h]
  have hzero:(∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (M i), (A i j:ℚ)/(D i j:ℚ))=0:=by
    rw [Finset.sum_range_succ,hqrow,hQ]
    simp [A,D,M]
  have hz:=nested_zero_transfer A D V M (n+1) hD hV hzero
  have hrrow:(∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (M i), (A i j:R)*V i j) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (m i), (a i j:R)*v i j:=by
    apply Finset.sum_congr rfl
    intro i hi
    have h:i≠n:=by have:=Finset.mem_range.mp hi; omega
    simp [A,V,M,h]
  rw [Finset.sum_range_succ,hrrow] at hz
  simp [A,V,M] at hz
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hz)
theorem fraction_transfer {R:Type*} [CommRing R] (a b d e:ℤ) (v w:R)
    (hd:d≠0) (he:e≠0) (hv:(d:R)*v=1) (hw:(e:R)*w=1)
    (h:(a:ℚ)/(d:ℚ)=(b:ℚ)/(e:ℚ)):(a:R)*v=(b:R)*w:=by
  have hq:(a:ℚ)*(e:ℚ)=(b:ℚ)*(d:ℚ):=(div_eq_div_iff (by exact_mod_cast hd) (by exact_mod_cast he)).mp h
  have hz:a*e=b*d:=by exact_mod_cast hq
  have hr:(a:R)*(e:R)=(b:R)*(d:R):=by
    simpa only [Int.cast_mul] using congrArg (fun z:ℤ => (z:R)) hz
  calc
    _ = ((a:R)*(e:R))*v*w:=by calc
      _ = (a:R)*v*((e:R)*w):=by rw [hw,mul_one]
      _ = _:=by ring
    _ = _:=by rw [hr]; calc
      _ = (b:R)*w*((d:R)*v):=by ring
      _ = _:=by rw [hv,mul_one]
def rowNum (n r i:ℕ):ℤ :=
  let j:=halfIndex n r i
  (-1:ℤ)^(n-r)*4^r*fallR (n:ℤ) (r+j)^2*fallR ((2*n-r:ℕ):ℤ) (2*j)
def rowDen (n r i:ℕ):ℤ :=
  let j:=halfIndex n r i
  (r.factorial:ℤ)*((r+2*j).factorial:ℤ)*(j.factorial:ℤ)^2
theorem rowDen_ne (n r i:ℕ):rowDen n r i≠0:=by
  unfold rowDen
  positivity
theorem rowDen_square_unit (p n r i:ℕ) [Fact p.Prime] (hn:n<p) (hr:r ≤ n) (hi:i ≤ n-r) :
    IsUnit (rowDen n r i:ZMod (p^2)):=by
  have hb:=halfIndex_bound n r i hr hi
  unfold rowDen
  push_cast
  exact ((factorial_square_unit p r (by omega)).mul
    (factorial_square_unit p (r+2*halfIndex n r i) (by omega))).mul
      ((factorial_square_unit p (halfIndex n r i) (by omega)).pow 2)
theorem rowQ_fraction (n r i:ℕ) (hr:r ≤ n) (hi:i ≤ n-r) :
    (-1:ℚ)^(n-r)*originalQ n r i=(rowNum n r i:ℚ)/(rowDen n r i:ℚ):=by
  rw [originalQ_half n r i hr hi]
  unfold rowNum rowDen orientedQ fallProd fallR
  push_cast <;> ring
theorem rowSquare_fraction (p n r i:ℕ):squareTailTerm p n r i =
    (rowNum n r i:ZMod (p^2))*(rowDen n r i:ZMod (p^2))⁻¹:=by
  unfold rowNum rowDen squareTailTerm orientedSquare fallR
  push_cast <;> ring
def franelZ (n:ℕ):ℤ := ∑ k ∈ Finset.range (n+1), (n.choose k:ℤ)^3
theorem full_square_rows (p n:ℕ) [Fact p.Prime] (hn:n<p) :
    (∑ r ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n-r+1), squareTailTerm p n r i) =
      (franelZ n:ZMod (p^2)):=by
  have hQ:(∑ r ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n-r+1),
      (rowNum n r i:ℚ)/(rowDen n r i:ℚ))=(franelZ n:ℚ):=by
    calc
      _ = ∑ r ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n-r+1), (-1:ℚ)^(n-r)*originalQ n r i:=by
        apply Finset.sum_congr rfl
        intro r hr
        have hr' := Finset.mem_range.mp hr
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        exact (rowQ_fraction n r i (by omega) (by omega)).symm
      _ = _:=by rw [original_rows_franel]; simp [franelZ]
  have h:=nested_integer_transfer (R:=ZMod (p^2)) (rowNum n) (rowDen n)
    (fun r i => (rowDen n r i:ZMod (p^2))⁻¹) (fun r => n-r+1) (n+1) (franelZ n)
    (fun r hr i hi => rowDen_ne n r i)
    (fun r hr i hi => ZMod.mul_inv_of_unit _ (rowDen_square_unit p n r i hn (by omega) (by omega))) hQ
  simpa only [←rowSquare_fraction] using h
theorem truncated_square_rows (p n:ℕ) [Fact p.Prime] (hp:2<p) (hodd:p%2=1) (hn:n<p) :
    ((2*n).choose n:ZMod (p^2)) * (∑ r ∈ Finset.range (n+1),
      if 2*n-r<p then ∑ i ∈ Finset.range (n-r+1), squareTailTerm p n r i else 0) =
    ((2*n).choose n:ZMod (p^2))*(franelZ n:ZMod (p^2)):=by
  let f:ℕ → ZMod (p^2):=fun r => ∑ i ∈ Finset.range (n-r+1), squareTailTerm p n r i
  have hfull:(∑ r ∈ Finset.range (n+1), f r)=(franelZ n:ZMod (p^2)):=full_square_rows p n hn
  by_cases h:2*n<p
  · have hh (r:ℕ):2*n-r<p:=by omega
    simp only [if_pos (hh _)]
    rw [full_square_rows p n hn]
  · let L:=2*n-p
    have hL:2*n=p+L:=by dsimp [L]; omega
    have hLn:L ≤ n:=by omega
    have ho:L%2=1:=by omega
    have hc:=central_times_square_tail p L n hp hn hL ho
    have hsplit:(∑ r ∈ Finset.range (n+1), f r) =
        (∑ r ∈ Finset.range (n+1), if 2*n-r<p then f r else 0) +
        (∑ r ∈ Finset.range (n+1), if r ≤ L then f r else 0):=by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      by_cases hh:r ≤ L
      · rw [if_pos hh,if_neg (show ¬2*n-r<p by omega),zero_add]
      · rw [if_neg hh,if_pos (show 2*n-r<p by omega),add_zero]
    rw [extend_cutoff f L n hLn] at hsplit
    change (∑ r ∈ Finset.range (n+1), f r) = _ + squareTail p L n at hsplit
    rw [←hfull,hsplit,mul_add,hc,add_zero]
end
end N57.N21.N35
namespace N57.N21.N35
open N57.N21.N30 N57.N21.N31 N57.N21.N33 N57.N21.N34
noncomputable section
def BZ (m i:ℕ):ℤ:=(m.choose (2*i):ℤ)*((2*i).choose i:ℤ)
theorem weighted_term_square (p n r i:ℕ) [Fact p.Prime] (hp:4<p) (hn:n<p)
    (hr:r ≤ n) (hi:i ≤ n-r) :
    ((2*n).choose (2*n-r):ZMod (p^2))*(BZ (2*n-r) i:ZMod (p^2))*(BZ (2*n-r) (n-r-i):ZMod (p^2))*
      ((-4:ZMod (p^2))^(2*n-r))⁻¹ =
    ((2*n).choose n:ZMod (p^2))*((-16:ZMod (p^2))^n)⁻¹*squareTailTerm p n r i:=by
  let a:ℤ:=((2*n).choose (2*n-r):ℤ)*BZ (2*n-r) i*BZ (2*n-r) (n-r-i)
  let d:ℤ:=(-4:ℤ)^(2*n-r)
  let b:ℤ:=((2*n).choose n:ℤ)*rowNum n r i
  let e:ℤ:=(-16:ℤ)^n*rowDen n r i
  have hd:d≠0:=by dsimp [d]; exact pow_ne_zero _ (by norm_num)
  have he:e≠0:=by dsimp [e]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (rowDen_ne n r i)
  have h4:IsUnit (4:ZMod (p^2)):=by simpa using small_square_unit p 4 hp (by decide)
  have hneg4:IsUnit (-4:ZMod (p^2)):=by simpa using h4.neg
  have hneg16:IsUnit (-16:ZMod (p^2)):=by
    convert (h4.pow 2).neg using 1 <;> ring
  have h1:=ZMod.mul_inv_of_unit ((-4:ZMod (p^2))^(2*n-r)) (hneg4.pow _)
  have h2:=ZMod.mul_inv_of_unit ((-16:ZMod (p^2))^n) (hneg16.pow _)
  have h3:=ZMod.mul_inv_of_unit (rowDen n r i:ZMod (p^2)) (rowDen_square_unit p n r i hn hr hi)
  have hq:(a:ℚ)/(d:ℚ)=(b:ℚ)/(e:ℚ):=by
    dsimp [a,b,d,e,BZ]
    push_cast
    change ((2*n).choose (2*n-r):ℚ)*BQ (2*n-r) i*BQ (2*n-r) (n-r-i)/(-4:ℚ)^(2*n-r)=_
    rw [convolution_row_weight n r i hr hi,rowQ_fraction n r i hr hi]
    ring
  have hv:(d:ZMod (p^2))*((-4:ZMod (p^2))^(2*n-r))⁻¹=1:=by
    simpa [d] using h1
  have hw:(e:ZMod (p^2))*(((-16:ZMod (p^2))^n)⁻¹*(rowDen n r i:ZMod (p^2))⁻¹)=1:=by
    dsimp [e]
    push_cast
    calc
      _ = (((-16:ZMod (p^2))^n)*((-16:ZMod (p^2))^n)⁻¹)*((rowDen n r i:ZMod (p^2))*(rowDen n r i:ZMod (p^2))⁻¹):=by ring
      _ = 1:=by rw [h2,h3,one_mul]
  have h:=fraction_transfer a b d e _ _ hd he hv hw hq
  rw [rowSquare_fraction]
  simpa [a,b,mul_assoc,mul_left_comm,mul_comm] using h
end
end N57.N21.N35
namespace N57.N21.N35
open N57.N21.N30 N57.N21.N33
noncomputable section
theorem range_shift_guard {R:Type*} [AddCommMonoid R] (f:ℕ → R) (a b:ℕ) :
    (∑ l ∈ Finset.range (a+b+1), if a ≤ l then f (l-a) else 0) = ∑ t ∈ Finset.range (b+1), f t:=by
  induction b with
  | zero =>
    simp only [Nat.add_zero,zero_add,Finset.sum_range_one]
    rw [Finset.sum_eq_single a]
    · simp
    · intro l hl hne
      rw [if_neg (show ¬a ≤ l by have:=Finset.mem_range.mp hl; omega)]
    · intro ha
      exact (ha (Finset.mem_range.mpr (by omega))).elim
  | succ b ih =>
    rw [show a+(b+1)+1=(a+b+1)+1 by omega,
      Finset.sum_range_succ (f:=fun l => if a ≤ l then f (l-a) else 0),ih,
      if_pos (show a ≤ a+b+1 by omega),show a+b+1-a=b+1 by omega,
      Finset.sum_range_succ (f:=f) (b+1)]
theorem BQ_zero (m i:ℕ) (h:m<2*i):BQ m i=0:=by
  unfold BQ
  rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero,zero_mul]
theorem trinomial_padded (m l:ℕ) (hl:l ≤ m) :
    (trinomialZ l:ℚ)=∑ i ∈ Finset.range (m+1), BQ l i:=by
  rw [trinomial_expansion]
  push_cast
  change (∑ i ∈ Finset.range (l/2+1), BQ l i)=_
  symm
  calc
    _ = ∑ i ∈ Finset.range (m+1), if i ≤ l/2 then BQ l i else 0:=by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h:i ≤ l/2
      · rw [if_pos h]
      · rw [if_neg h,BQ_zero l i (by omega)]
    _ = _:=extend_cutoff (BQ l) (l/2) m (by omega)
theorem convolution_pair_eval (m i j:ℕ) :
    (∑ l ∈ Finset.range (m+1), (m.choose l:ℚ)^2*BQ l i*BQ (m-l) j) =
      if 2*i+2*j ≤ m then BQ m i*BQ m j*((2*m-2*i-2*j).choose m:ℚ) else 0:=by
  by_cases h:2*i+2*j ≤ m
  · rw [if_pos h]
    let f:ℕ → ℚ:=fun t => if t ≤ m-2*i-2*j then
      ((m-2*i).choose t:ℚ)*((m-2*j).choose (m-2*i-2*j-t):ℚ) else 0
    calc
      _ = BQ m i*BQ m j*∑ l ∈ Finset.range (m+1), if 2*i ≤ l then f (l-2*i) else 0:=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l hl
        have hl' := Finset.mem_range.mp hl
        by_cases h1:2*i ≤ l
        · rw [if_pos h1]
          by_cases h2:2*j ≤ m-l
          · rw [convolution_term m l i j (by omega) h1 h2]
            simp only [f,if_pos (show l-2*i ≤ m-2*i-2*j by omega),show m-2*i-2*j-(l-2*i)=m-l-2*j by omega]
            ring
          · rw [BQ_zero (m-l) j (by omega)]
            simp [f,show ¬l-2*i ≤ m-2*i-2*j by omega]
        · rw [if_neg h1,BQ_zero l i (by omega)]
          ring
      _ = BQ m i*BQ m j*∑ t ∈ Finset.range (m-2*i+1), f t:=by
        have hs:=range_shift_guard f (2*i) (m-2*i)
        rw [show 2*i+(m-2*i)+1=m+1 by omega] at hs
        rw [hs]
      _ = _:=by
        have hv:=extend_cutoff (fun t => ((m-2*i).choose t:ℚ)*((m-2*j).choose (m-2*i-2*j-t):ℚ)) (m-2*i-2*j) (m-2*i) (by omega)
        change (∑ t ∈ Finset.range (m-2*i+1), f t)=_ at hv
        rw [hv,vandermondeQ]
        have ht:m-2*i+(m-2*j)=2*m-2*i-2*j:=by omega
        rw [ht]
        have hh:(2*m-2*i-2*j).choose (m-2*i-2*j)=(2*m-2*i-2*j).choose m:=by
          have hx:m-2*i-2*j ≤ 2*m-2*i-2*j:=by omega
          have hh:=Nat.choose_symm hx
          rw [show 2*m-2*i-2*j-(m-2*i-2*j)=m by omega] at hh
          first | exact hh | exact hh.symm
        rw [hh]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro l hl
    have hl' := Finset.mem_range.mp hl
    by_cases h1:2*i ≤ l
    · rw [BQ_zero (m-l) j (by omega),mul_zero]
    · rw [BQ_zero l i (by omega),mul_zero,zero_mul]
def convolutionQ (m:ℕ):ℚ := ∑ l ∈ Finset.range (m+1), (m.choose l:ℚ)^2*(trinomialZ l:ℚ)*(trinomialZ (m-l):ℚ)
theorem convolution_expansion (m:ℕ):convolutionQ m =
    ∑ k ∈ Finset.range (m+1), if 2*k ≤ m then
      ((2*m-2*k).choose m:ℚ)*∑ i ∈ Finset.range (k+1), BQ m i*BQ m (k-i) else 0:=by
  let f:ℕ → ℕ → ℕ → ℚ:=fun l i j => (m.choose l:ℚ)^2*BQ l i*BQ (m-l) j
  let g:ℕ → ℕ → ℚ:=fun i j => if 2*i+2*j ≤ m then BQ m i*BQ m j*((2*m-2*i-2*j).choose m:ℚ) else 0
  unfold convolutionQ
  calc
    _ = ∑ l ∈ Finset.range (m+1), ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (m+1), f l i j:=by
      apply Finset.sum_congr rfl
      intro l hl
      have hl' := Finset.mem_range.mp hl
      rw [trinomial_padded m l (by omega),trinomial_padded m (m-l) (by omega)]
      simp only [f, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (m+1), ∑ l ∈ Finset.range (m+1), f l i j:=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (m+1), g i j:=by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact convolution_pair_eval m i j
    _ = ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (m-i+1), g i j:=by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      calc
        _ = ∑ j ∈ Finset.range (m+1), if j ≤ m-i then g i j else 0:=by
          apply Finset.sum_congr rfl
          intro j hj
          by_cases h:j ≤ m-i
          · rw [if_pos h]
          · simp [g,h,show ¬2*i+2*j ≤ m by omega]
        _ = _:=extend_cutoff (g i) (m-i) m (by omega)
    _ = _:=by
      rw [triangle_diag_ring g m]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases h:2*k ≤ m
      · rw [if_pos h,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        simp only [g,if_pos (show 2*i+2*(k-i) ≤ m by omega),show 2*m-2*i-2*(k-i)=2*m-2*k by omega]
        ring
      · rw [if_neg h]
        apply Finset.sum_eq_zero
        intro i hi
        have hi' := Finset.mem_range.mp hi
        simp [g,show ¬2*i+2*(k-i) ≤ m by omega]
end
end N57.N21.N35
namespace N57.N21.N35
open N57.N21.N30 N57.N21.N33
noncomputable section
theorem cutoff_reindex {R:Type*} [CommRing R] (q:ℕ) (f:ℕ → ℕ → R) :
    (∑ m ∈ Finset.range (q+1), ∑ k ∈ Finset.range (m+1), if 2*k ≤ m then f (m-k) (m-2*k) else 0) =
      ∑ n ∈ Finset.range (q+1), ∑ r ∈ Finset.range (n+1), if 2*n-r<q+1 then f n r else 0:=by
  let g:ℕ → ℕ → R:=fun n k => if k ≤ n then f n (n-k) else 0
  calc
    _ = ∑ m ∈ Finset.range (q+1), ∑ n ∈ Finset.range (m+1), g n (m-n):=by
      apply Finset.sum_congr rfl
      intro m hm
      calc
        _ = ∑ k ∈ Finset.range (m+1), g (m-k) (m-(m-k)):=by
          apply Finset.sum_congr rfl
          intro k hk
          have hk' := Finset.mem_range.mp hk
          have h:m-(m-k)=k:=by omega
          rw [h]
          by_cases hh:2*k ≤ m
          · simp [g,hh,show k ≤ m-k by omega,show m-k-k=m-2*k by omega]
          · simp [g,hh,show ¬k ≤ m-k by omega]
        _ = _:=by simpa [Nat.add_sub_cancel] using
          (Finset.sum_range_reflect (fun n:ℕ => g n (m-n)) (m+1))
    _ = ∑ n ∈ Finset.range (q+1), ∑ k ∈ Finset.range (q-n+1), g n k :=
      (triangle_diag_ring g q).symm
    _ = _:=by
      apply Finset.sum_congr rfl
      intro n hn
      have hn' := Finset.mem_range.mp hn
      calc
        _ = ∑ k ∈ Finset.range (q+1), if k ≤ q-n then g n k else 0 :=
          (extend_cutoff (g n) (q-n) q (by omega)).symm
        _ = ∑ k ∈ Finset.range (q+1), if k ≤ n then (if k ≤ q-n then f n (n-k) else 0) else 0:=by
          apply Finset.sum_congr rfl
          intro k hk
          by_cases h:k ≤ n <;> by_cases h' : k ≤ q-n <;> simp [g,h,h']
        _ = ∑ k ∈ Finset.range (n+1), if k ≤ q-n then f n (n-k) else 0 :=
          extend_cutoff (fun k => if k ≤ q-n then f n (n-k) else 0) n q (by omega)
        _ = ∑ k ∈ Finset.range (n+1), if 2*n-(n-k)<q+1 then f n (n-k) else 0:=by
          apply Finset.sum_congr rfl
          intro k hk
          have hk' := Finset.mem_range.mp hk
          have he:(k ≤ q-n) ↔ 2*n-(n-k)<q+1:=by omega
          simp only [he]
        _ = _:=by simpa [Nat.add_sub_cancel] using
          (Finset.sum_range_reflect (fun r:ℕ => if 2*n-r<q+1 then f n r else 0) (n+1))
def BInt (m i:ℕ):ℤ:=(m.choose (2*i):ℤ)*((2*i).choose i:ℤ)
def convolutionZ (m:ℕ):ℤ := ∑ l ∈ Finset.range (m+1), (m.choose l:ℤ)^2*trinomialZ l*trinomialZ (m-l)
theorem convolution_expansionZ (m:ℕ):convolutionZ m =
    ∑ k ∈ Finset.range (m+1), if 2*k ≤ m then
      ((2*m-2*k).choose m:ℤ)*∑ i ∈ Finset.range (k+1), BInt m i*BInt m (k-i) else 0:=by
  have h:=convolution_expansion m
  unfold convolutionQ BQ at h
  have hc (k:ℕ):((if 2*k ≤ m then ((2*m-2*k).choose m:ℤ)*∑ i ∈ Finset.range (k+1), BInt m i*BInt m (k-i) else 0:ℤ):ℚ) =
      if 2*k ≤ m then ((2*m-2*k).choose m:ℚ)*∑ i ∈ Finset.range (k+1), BQ m i*BQ m (k-i) else 0:=by
    by_cases hh:2*k ≤ m <;> simp [hh,BInt,BQ]
  apply (Int.cast_injective (α:=ℚ))
  simpa only [convolutionZ,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,hc,BQ] using h
end
end N57.N21.N35
namespace N57.N21.N35
open N57.N21.N30 N57.N21.N31 N57.N21.N33
noncomputable section
theorem trinomial_franel_reduction (p:ℕ) [Fact p.Prime] (hp:4<p) (hodd:p%2=1) :
    (∑ m ∈ Finset.range p, (convolutionZ m:ZMod (p^2))*((-4:ZMod (p^2))^m)⁻¹) =
    ∑ n ∈ Finset.range p, ((2*n).choose n:ZMod (p^2))*((-16:ZMod (p^2))^n)⁻¹*(franelZ n:ZMod (p^2)):=by
  let f:ℕ → ℕ → ZMod (p^2):=fun n r =>
    ((2*n).choose n:ZMod (p^2))*((-16:ZMod (p^2))^n)⁻¹*∑ i ∈ Finset.range (n-r+1), squareTailTerm p n r i
  have hcast (m:ℕ):(convolutionZ m:ZMod (p^2)) = ∑ k ∈ Finset.range (m+1), if 2*k ≤ m then
      ((2*m-2*k).choose m:ZMod (p^2))*∑ i ∈ Finset.range (k+1), (BZ m i:ZMod (p^2))*(BZ m (k-i):ZMod (p^2)) else 0:=by
    rw [convolution_expansionZ]
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases h:2*k ≤ m <;> simp [h,BInt,BZ]
  calc
    _ = ∑ m ∈ Finset.range p, ∑ k ∈ Finset.range (m+1), if 2*k ≤ m then f (m-k) (m-2*k) else 0:=by
      apply Finset.sum_congr rfl
      intro m hm
      have hm' := Finset.mem_range.mp hm
      rw [hcast m,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases h:2*k ≤ m
      · rw [if_pos h,if_pos h]
        dsimp [f]
        rw [Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
        have he:m-k-(m-2*k)=k:=by omega
        rw [he]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hh:=weighted_term_square p (m-k) (m-2*k) i hp (by omega) (by omega) (by omega)
        rw [show 2*(m-k)-(m-2*k)=m by omega,he,show 2*(m-k)=2*m-2*k by omega] at hh
        simpa only [mul_assoc,show 2*m-2*k=2*(m-k) by omega] using hh
      · simp [h]
    _ = ∑ n ∈ Finset.range p, ∑ r ∈ Finset.range (n+1), if 2*n-r<p then f n r else 0:=by
      have h:=cutoff_reindex (p-1) f
      rw [show p-1+1=p by omega] at h
      exact h
    _ = _:=by
      apply Finset.sum_congr rfl
      intro n hn
      have hn' := Finset.mem_range.mp hn
      calc
        _ = ((2*n).choose n:ZMod (p^2))*((-16:ZMod (p^2))^n)⁻¹*
            ∑ r ∈ Finset.range (n+1), if 2*n-r<p then ∑ i ∈ Finset.range (n-r+1), squareTailTerm p n r i else 0:=by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r hr
          by_cases h:2*n-r<p <;> simp [f,h]
        _ = _:=by
          have h:=truncated_square_rows p n (by omega) hodd hn'
          linear_combination ((-16:ZMod (p^2))^n)⁻¹*h
end
end N57.N21.N35
namespace N57.N21.N37
open N57.N21.N35
noncomputable section
theorem registered_reduction (p:ℕ) [Fact p.Prime] (hp:4<p) (hodd:p%2=1) :
    OMA.S_oeis_a329475.S p =
      ∑ n ∈ Finset.range p, ((2*n).choose n:ZMod (p^2))*((-16:ZMod (p^2))^n)⁻¹*(franelZ n:ZMod (p^2)):=by
  change (∑ m ∈ Finset.range p, (convolutionZ m:ZMod (p^2))*((-4:ZMod (p^2))^m)⁻¹)=_
  exact trinomial_franel_reduction p hp hodd
end
end N57.N21.N37

open OMA.S_oeis_a329475

theorem OMA.solution : OMA.R_oeis_a329475_R2.H1 := by
  intro p hp
  by_cases h : 4 < p
  · letI : Fact p.Prime := ⟨hp⟩
    rw [N57.N21.N37.registered_reduction p h (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)))]
    apply Finset.sum_congr rfl
    intro n _
    rw [mul_right_comm]
    simp [N57.N21.N35.franelZ]
  have hT0:OMA.S_oeis_a329475.T 0 = 1:=by simp [OMA.S_oeis_a329475.T]
  have hT1:OMA.S_oeis_a329475.T 1 = 1:=by
    norm_num [OMA.S_oeis_a329475.T,Polynomial.coeff_add,Polynomial.coeff_X_pow,Polynomial.coeff_one,Polynomial.coeff_X]
  have hT2:OMA.S_oeis_a329475.T 2 = 3:=by
    unfold OMA.S_oeis_a329475.T
    rw [show ((Polynomial.X^2+Polynomial.X+1:Polynomial ℤ)^2)=
      Polynomial.X^4+Polynomial.C 2*Polynomial.X^3+Polynomial.C 3*Polynomial.X^2+Polynomial.C 2*Polynomial.X+1 by norm_num <;> ring]
    norm_num [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_one,Polynomial.coeff_X]
  have ha0:OMA.S_oeis_a329475.a 0 = 1:=by simp [OMA.S_oeis_a329475.a,hT0]
  have ha1:OMA.S_oeis_a329475.a 1 = 2:=by norm_num [OMA.S_oeis_a329475.a,Finset.sum_range_succ,hT0,hT1,Nat.choose]
  have ha2:OMA.S_oeis_a329475.a 2 = 10:=by norm_num [OMA.S_oeis_a329475.a,Finset.sum_range_succ,hT0,hT1,hT2,Nat.choose]
  have small : p = 2 ∨ p = 3 := by
    have := hp.two_le
    have hn : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
    omega
  rcases small with rfl | rfl
  · unfold S
    simp only [show (2 : ℕ) = Nat.succ 1 by rfl, Finset.sum_range_succ, Finset.sum_range_zero, ha0, ha1]
    decide +kernel
  · unfold S
    simp only [show (3 : ℕ) = Nat.succ 2 by rfl, Finset.sum_range_succ, Finset.sum_range_zero, ha0, ha1, ha2]
    decide +kernel
