import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R4
import Mathlib.Tactic

/-!
# Proof of Erdos1052.erdos_1052.R4.H2.R4.H1

We bound `∏_{q ∈ R} (1 + 1 / q^{e_q})` strictly below `4 / 3` for any finite set `R` of odd primes
with exponents `e_q ≥ 2` by splitting off `{3, 5, 7}` (`≤ 520 / 441`) and telescoping all remaining
odd primes `q = 2k + 1 ≥ 11` (`k ≥ 5`) against `(1 + 1 / (2k - 1)) / (1 + 1 / (2k + 1))` (`≤ 10 / 9`),
yielding `5200 / 3969 < 4 / 3`. Combining this with the unitary Euler product `= 2` proves
`3 / 2 < (1 + 1 / 2^{v_2(n)}) * ∏_{p ∈ S₁(n)} (1 + 1 / p)` and `S₁(n).Nonempty`.
-/

namespace ProofErdos1052R4H2R4H1

open Finset OMA.R_Erdos1052_erdos_1052_R4 OMA.R_Erdos1052_erdos_1052_R4_H2_R4

private def f (k : ℕ) : ℚ := 1 + 1 / (2 * (k : ℚ) + 1)

private lemma f_pos (k : ℕ) : 0 < f k := by
  dsimp [f]; positivity

private lemma one_le_f (k : ℕ) : 1 ≤ f k := by
  dsimp [f]
  have : (0 : ℚ) ≤ 1 / (2 * (k : ℚ) + 1) := by positivity
  linarith

private lemma step_telescope (j : ℕ) :
    1 + 1 / (2 * ((j + 1 : ℕ) : ℚ) + 1) ^ 2 ≤ f j / f (j + 1) := by
  dsimp [f]
  push_cast
  have hrew : (2 * ((j : ℚ) + 1) + 1 : ℚ) = 2 * (j : ℚ) + 3 := by ring
  rw [hrew]
  have h1 : (0 : ℚ) < 2 * (j : ℚ) + 1 := by positivity
  have h2 : (0 : ℚ) < 2 * (j : ℚ) + 3 := by positivity
  have h3 : (0 : ℚ) < 1 + 1 / (2 * (j : ℚ) + 3) := by positivity
  rw [le_div_iff₀ h3]
  field_simp [h1.ne', h2.ne']
  nlinarith

private lemma prod_le_of_subset_one_le {s t : Finset ℕ} {h : ℕ → ℚ}
    (hst : s ⊆ t) (h1 : ∀ x ∈ t, 1 ≤ h x) :
    ∏ x ∈ s, h x ≤ ∏ x ∈ t, h x := by
  have hdisj : Disjoint s (t \ s) := disjoint_sdiff
  have hun : s ∪ (t \ s) = t := union_sdiff_of_subset hst
  have hs_nn : 0 ≤ ∏ x ∈ s, h x :=
    prod_nonneg fun x hx => zero_le_one.trans (h1 x (hst hx))
  have hrem_ge1 : 1 ≤ ∏ x ∈ t \ s, h x := by
    have hone : (1 : ℚ) = ∏ _x ∈ t \ s, (1 : ℚ) := by simp
    rw [hone]
    exact prod_le_prod (fun _ _ => zero_le_one)
      (fun x hx => h1 x (mem_sdiff.1 hx).1)
  rw [← hun, prod_union hdisj]
  nlinarith

private lemma telescope_prod (L : ℕ) :
    ∏ i ∈ range L, (f (4 + i) / f (5 + i)) = f 4 / f (4 + L) := by
  induction L with
  | zero =>
    simp [div_self (f_pos 4).ne']
  | succ L ih =>
    rw [prod_range_succ, ih]
    have h1 : (f (4 + L) : ℚ) ≠ 0 := (f_pos (4 + L)).ne'
    have h2 : (f (5 + L) : ℚ) ≠ 0 := (f_pos (5 + L)).ne'
    have h5 : 5 + L = 4 + (L + 1) := by omega
    rw [h5]
    field_simp [h1, h2]

private lemma repeated_euler_lt_four_thirds (R : Finset ℕ) (e : ℕ → ℕ)
    (hR : ∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ 2 ≤ e q) :
    ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) < 4 / 3 := by
  let g : ℕ → ℚ := fun q => 1 + 1 / ((q : ℚ) ^ 2)
  have hg_ge1 : ∀ q : ℕ, 1 ≤ g q := fun q => by
    dsimp [g]
    have : (0 : ℚ) ≤ 1 / ((q : ℚ) ^ 2) := by positivity
    linarith
  have hprod_le_sq : ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ ∏ q ∈ R, g q := by
    refine prod_le_prod (fun q _ => by positivity) (fun q hq => ?_)
    obtain ⟨hqP, _, he2⟩ := hR q hq
    have hq_pos : 0 < q := hqP.pos
    have hpow_le : q ^ 2 ≤ q ^ e q := Nat.pow_le_pow_right hq_pos he2
    have hq2_pos : (0 : ℚ) < ((q : ℚ) ^ 2) := by positivity
    have hpow_le_q : ((q : ℚ) ^ 2) ≤ ((q ^ e q : ℕ) : ℚ) := mod_cast hpow_le
    have hdiv := one_div_le_one_div_of_le hq2_pos hpow_le_q
    dsimp [g]; linarith
  let S0 : Finset ℕ := {3, 5, 7}
  let R_small : Finset ℕ := R ∩ S0
  let R_big : Finset ℕ := R \ S0
  have hdisj : Disjoint R_small R_big := by
    rw [disjoint_left]
    intro q h1 h2
    exact (mem_sdiff.1 h2).2 (mem_inter.1 h1).2
  have hunion : R_small ∪ R_big = R := by
    ext q
    simp only [R_small, R_big, mem_union, mem_inter, mem_sdiff]
    tauto
  have hsplit : ∏ q ∈ R, g q = (∏ q ∈ R_small, g q) * (∏ q ∈ R_big, g q) := by
    rw [← hunion, prod_union hdisj]
  have hsmall_le : ∏ q ∈ R_small, g q ≤ 520 / 441 := by
    have hsub : R_small ⊆ S0 := inter_subset_right
    have hle : ∏ q ∈ R_small, g q ≤ ∏ q ∈ S0, g q :=
      prod_le_of_subset_one_le hsub (fun q _ => hg_ge1 q)
    have hval : ∏ q ∈ S0, g q = 520 / 441 := by
      dsimp [S0, g]
      norm_num
    linarith
  have hbig_le : ∏ q ∈ R_big, g q ≤ 10 / 9 := by
    let M : ℕ := R_big.sup id
    let L : ℕ := M - 4
    let φ : ℕ → ℕ := fun i => 2 * (5 + i) + 1
    have hφ_inj : Set.InjOn φ (range L : Set ℕ) := by
      intro i _ j _ hij
      dsimp [φ] at hij; omega
    have hsub_img : R_big ⊆ (range L).image φ := by
      intro q hq
      obtain ⟨hqR, hq_notS0⟩ := mem_sdiff.1 hq
      obtain ⟨hqP, hq2, _⟩ := hR q hqR
      have hq_odd : q % 2 = 1 := Nat.odd_iff.1 (hqP.odd_of_ne_two hq2)
      have hq_ge11 : 11 ≤ q := by
        by_contra! hlt
        have hq_ge2 : 2 ≤ q := hqP.two_le
        have hq_ne3 : q ≠ 3 := fun h => hq_notS0 (by simp [S0, h])
        have hq_ne5 : q ≠ 5 := fun h => hq_notS0 (by simp [S0, h])
        have hq_ne7 : q ≠ 7 := fun h => hq_notS0 (by simp [S0, h])
        have hq9 : q = 9 := by omega
        subst hq9
        exact absurd hqP (by decide)
      have hq_le_M : q ≤ M := le_sup (f := id) hq
      let i : ℕ := q / 2 - 5
      refine mem_image.2 ⟨i, mem_range.2 ?_, ?_⟩
      · dsimp [i, L]; omega
      · dsimp [φ, i]; omega
    have h1 : ∏ q ∈ R_big, g q ≤ ∏ q ∈ (range L).image φ, g q :=
      prod_le_of_subset_one_le hsub_img (fun q _ => hg_ge1 q)
    rw [prod_image hφ_inj] at h1
    have h2 : ∏ i ∈ range L, g (φ i) ≤
        ∏ i ∈ range L, (f (4 + i) / f (5 + i)) := by
      refine prod_le_prod (fun i _ => by dsimp [g]; positivity) (fun i _ => ?_)
      have hst := step_telescope (4 + i)
      have h4i : 4 + i + 1 = 5 + i := by omega
      rw [h4i] at hst
      dsimp [g, φ]
      push_cast at hst ⊢
      exact hst
    rw [telescope_prod L] at h2
    have h3 : f 4 / f (4 + L) ≤ f 4 := div_le_self (f_pos 4).le (one_le_f (4 + L))
    have hf4 : f 4 = 10 / 9 := by dsimp [f]; norm_num
    linarith
  have hsmall_nn : 0 ≤ ∏ q ∈ R_small, g q :=
    prod_nonneg fun q _ => (zero_le_one.trans (hg_ge1 q))
  have hbig_nn : 0 ≤ ∏ q ∈ R_big, g q :=
    prod_nonneg fun q _ => (zero_le_one.trans (hg_ge1 q))
  have hmul_le : (∏ q ∈ R_small, g q) * (∏ q ∈ R_big, g q) ≤ (520 / 441 : ℚ) * (10 / 9) :=
    mul_le_mul hsmall_le hbig_le hbig_nn (by norm_num)
  linarith

theorem prove_h1 : OMA.R_Erdos1052_erdos_1052_R4_H2_R4.H1 := by
  refine ⟨repeated_euler_lt_four_thirds, fun n hn => ?_⟩
  obtain ⟨ha1, _, _⟩ := unitary_perfect_even_decomp hn
  have hnpos : 0 < n := hn.2
  have h2_mem : 2 ∈ n.primeFactors := by
    have h2_dvd : 2 ∣ n :=
      (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hnpos.ne').2 ha1
    exact Nat.mem_primeFactors.2 ⟨Nat.prime_two, h2_dvd, hnpos.ne'⟩
  have heuler : ∏ p ∈ n.primeFactors, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) = 2 := by
    have hg := (mem_good hn le_rfl).1.2.2
    rw [prod_image (injOn_ppow n)] at hg
    exact hg
  let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R₂ := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q)
  have hd_2_S1 : Disjoint ({2} : Finset ℕ) S₁ := by
    rw [disjoint_singleton_left]
    intro h; exact (mem_filter.1 h).2.1 rfl
  have hd_2S1_R2 : Disjoint (({2} : Finset ℕ) ∪ S₁) R₂ := by
    rw [disjoint_left]
    intro p hp1 hp2
    obtain ⟨_, hp_ne2, hp_ge2⟩ := mem_filter.1 hp2
    rcases mem_union.1 hp1 with hp_eq2 | hp_S1
    · exact hp_ne2 (mem_singleton.1 hp_eq2)
    · have hp1' := (mem_filter.1 hp_S1).2.2
      omega
  have hunion_all : (({2} : Finset ℕ) ∪ S₁) ∪ R₂ = n.primeFactors := by
    ext p
    simp only [S₁, R₂, mem_union, mem_singleton, mem_filter]
    constructor
    · rintro ((rfl | ⟨hp, _⟩) | ⟨hp, _⟩)
      · exact h2_mem
      · exact hp
      · exact hp
    · intro hp
      by_cases hp2 : p = 2
      · exact Or.inl (Or.inl hp2)
      · have hfp_nz : n.factorization p ≠ 0 :=
          Finsupp.mem_support_iff.1 (by rw [Nat.support_factorization]; exact hp)
        rcases (show n.factorization p = 1 ∨ 2 ≤ n.factorization p by omega) with h1 | h2
        · exact Or.inl (Or.inr ⟨hp, hp2, h1⟩)
        · exact Or.inr ⟨hp, hp2, h2⟩
  rw [← hunion_all, prod_union hd_2S1_R2, prod_union hd_2_S1,
    prod_singleton] at heuler
  have hS1_simp : ∏ p ∈ S₁, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) =
      ∏ p ∈ S₁, (1 + 1 / (p : ℚ)) := by
    refine prod_congr rfl fun p hp => ?_
    rw [(mem_filter.1 hp).2.2, pow_one]
  rw [hS1_simp] at heuler
  have hR2_lt : ∏ q ∈ R₂, (1 + 1 / ((q ^ n.factorization q : ℕ) : ℚ)) < 4 / 3 := by
    refine repeated_euler_lt_four_thirds R₂ n.factorization fun q hq => ?_
    obtain ⟨hq_pf, hq2, hq_ge2⟩ := mem_filter.1 hq
    exact ⟨Nat.prime_of_mem_primeFactors hq_pf, hq2, hq_ge2⟩
  let A_val : ℚ := (1 + 1 / ((2 ^ n.factorization 2 : ℕ) : ℚ)) *
    ∏ p ∈ S₁, (1 + 1 / (p : ℚ))
  have hA_pos : 0 < A_val := by
    dsimp [A_val]
    exact mul_pos (by positivity) (prod_pos fun p _ => by positivity)
  have hgt_32 : (3 / 2 : ℚ) < A_val := by
    change A_val * _ = 2 at heuler
    nlinarith
  refine ⟨hgt_32, ?_⟩
  by_contra hnot_ne
  rw [not_nonempty_iff_eq_empty] at hnot_ne
  have hA_empty : A_val = 1 + 1 / ((2 ^ n.factorization 2 : ℕ) : ℚ) := by
    dsimp [A_val, S₁]; rw [hnot_ne, prod_empty, mul_one]
  have h2_ge2 : (2 : ℚ) ≤ ((2 ^ n.factorization 2 : ℕ) : ℚ) := by
    have hnat : 2 ^ 1 ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by decide) ha1
    exact_mod_cast hnat
  have hdiv_le : 1 / ((2 ^ n.factorization 2 : ℕ) : ℚ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) h2_ge2
  linarith

end ProofErdos1052R4H2R4H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R4.H1 :=
  ProofErdos1052R4H2R4H1.prove_h1
