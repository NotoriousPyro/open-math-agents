-- Credit: @MBimrose
import OMAReductions.R_Erdos402_erdos_402_variants_equality_R1_H2_R1_H3_R2

/-!
# Reduction (v2) of `Erdos402.erdos_402.variants.equality.R1.H2.R1.H3.R2.H1`

Short-interval Brun–Titchmarsh in arithmetic progressions.  The regime `Y < 4*k` is proved
outright: an interval `(B, B+Y]` contains at most `Y/k + 1 ≤ 4` integers of a fixed residue class
mod `k` (split at `B+k`, `B+2k`, `B+3k`, every block has span `< k`), while for `t = Y/k ∈ (1,4)`
the right-hand side `2Y/(k.totient * log(Y/k))` is at least `2t/log t ≥ 4`, since `log t ≤ t/2`.

What remains is the deep regime `4*k ≤ Y`, split by the size of the interval relative to the
modulus: `H1` (sub-quadratic, `Y ≤ k*k`) and `H2` (super-quadratic, `k*k < Y`).
-/

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1_H3_R2_H1_R2


open Finset

/-- Two elements of one residue class in an interval of span `< k` coincide. -/
lemma block_card_le_one (S : Finset ℕ) (a k L U : ℕ)
    (hS : ∀ p ∈ S, L ≤ p ∧ p ≤ U) (hspan : U < L + k)
    (hmod : ∀ p ∈ S, p ≡ a [MOD k]) : S.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  obtain ⟨hpL, hpU⟩ := hS p hp
  obtain ⟨hqL, hqU⟩ := hS q hq
  have hpq : p ≡ q [MOD k] := (hmod p hp).trans (hmod q hq).symm
  rcases le_total p q with hle | hle
  · have hdvd : k ∣ q - p := (Nat.modEq_iff_dvd' hle).mp hpq
    have hlt : q - p < k := by omega
    have hzero : q - p = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega
  · have hdvd : k ∣ p - q := (Nat.modEq_iff_dvd' hle).mp hpq.symm
    have hlt : p - q < k := by omega
    have hzero : p - q = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega

/-- An interval `(B, B+Y]` with `Y < 4*k` contains at most four integers of one residue
class mod `k`. -/
lemma card_le_four_of_interval (S : Finset ℕ) (B Y k a : ℕ) (hlt : Y < 4 * k)
    (hS : ∀ p ∈ S, B < p ∧ p ≤ B + Y) (hmod : ∀ p ∈ S, p ≡ a [MOD k]) : S.card ≤ 4 := by
  classical
  set B1 := S.filter (fun p => p ≤ B + k) with hB1
  set B2 := S.filter (fun p => ¬ p ≤ B + k ∧ p ≤ B + 2 * k) with hB2
  set B3 := S.filter (fun p => ¬ p ≤ B + k ∧ ¬ p ≤ B + 2 * k ∧ p ≤ B + 3 * k) with hB3
  set B4 := S.filter (fun p => ¬ p ≤ B + k ∧ ¬ p ≤ B + 2 * k ∧ ¬ p ≤ B + 3 * k) with hB4
  have hcover : S ⊆ B1 ∪ B2 ∪ B3 ∪ B4 := by
    intro p hp
    by_cases h1 : p ≤ B + k
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
      exact Finset.mem_filter.mpr ⟨hp, h1⟩
    · by_cases h2 : p ≤ B + 2 * k
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
        exact Finset.mem_filter.mpr ⟨hp, h1, h2⟩
      · by_cases h3 : p ≤ B + 3 * k
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          exact Finset.mem_filter.mpr ⟨hp, h1, h2, h3⟩
        · refine Finset.mem_union_right _ ?_
          exact Finset.mem_filter.mpr ⟨hp, h1, h2, h3⟩
  have h1c : B1.card ≤ 1 := by
    refine block_card_le_one B1 a k (B + 1) (B + k) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpS, hpk⟩ := Finset.mem_filter.mp hp
      obtain ⟨hB, _⟩ := hS p hpS
      exact ⟨by omega, hpk⟩
    · omega
    · intro p hp; exact hmod p (Finset.mem_filter.mp hp).1
  have h2c : B2.card ≤ 1 := by
    refine block_card_le_one B2 a k (B + k + 1) (B + 2 * k) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpS, hn1, hpk⟩ := Finset.mem_filter.mp hp
      obtain ⟨hB, _⟩ := hS p hpS
      have : B + k < p := Nat.lt_of_not_le hn1
      exact ⟨by omega, hpk⟩
    · omega
    · intro p hp; exact hmod p (Finset.mem_filter.mp hp).1
  have h3c : B3.card ≤ 1 := by
    refine block_card_le_one B3 a k (B + 2 * k + 1) (B + 3 * k) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpS, _, hn2, hpk⟩ := Finset.mem_filter.mp hp
      obtain ⟨hB, _⟩ := hS p hpS
      have : B + 2 * k < p := Nat.lt_of_not_le hn2
      exact ⟨by omega, hpk⟩
    · omega
    · intro p hp; exact hmod p (Finset.mem_filter.mp hp).1
  have h4c : B4.card ≤ 1 := by
    refine block_card_le_one B4 a k (B + 3 * k + 1) (B + Y) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpS, _, _, hn3⟩ := Finset.mem_filter.mp hp
      obtain ⟨hB, hY⟩ := hS p hpS
      have : B + 3 * k < p := Nat.lt_of_not_le hn3
      exact ⟨by omega, hY⟩
    · omega
    · intro p hp; exact hmod p (Finset.mem_filter.mp hp).1
  have u1 := Finset.card_union_le B1 B2
  have u2 := Finset.card_union_le (B1 ∪ B2) B3
  have u3 := Finset.card_union_le (B1 ∪ B2 ∪ B3) B4
  have := Finset.card_le_card hcover
  omega





/-- For `k < Y < 4k` the Brun–Titchmarsh right-hand side is at least `4`. -/
lemma four_le_rhs (k Y : ℕ) (hk : 0 < k) (hkY : k < Y) (hY : Y < 4 * k) :
    (4 : ℝ) ≤ 2 * (Y : ℝ) / ((k.totient : ℝ) * Real.log ((Y : ℝ) / k)) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set t : ℝ := (Y : ℝ) / (k : ℝ) with ht
  have ht1 : 1 < t := by
    rw [ht, lt_div_iff₀ hkR, one_mul]; exact_mod_cast hkY
  have ht4 : t < 4 := by
    rw [ht, div_lt_iff₀ hkR]; exact_mod_cast hY
  have ht0 : 0 < t := by linarith
  have hlog0 : 0 < Real.log t := Real.log_pos ht1
  have hlogt : Real.log t ≤ t / 2 := by
    have hpos : (0 : ℝ) < t / 2 := by linarith
    have hhalf : Real.log (t / 2) ≤ t / 2 - 1 := Real.log_le_sub_one_of_pos hpos
    have hsplit : Real.log t = Real.log 2 + Real.log (t / 2) := by
      rw [← Real.log_mul (by norm_num) (by positivity), show (2 : ℝ) * (t / 2) = t by ring]
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    rw [hsplit]; linarith
  have hphi0 : (0 : ℝ) < (k.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk
  have hphi : (k.totient : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.totient_le k
  have hYeq : (Y : ℝ) = t * (k : ℝ) := by rw [ht]; field_simp
  have hratio : (Y : ℝ) / (k : ℝ) = t := by rw [ht]
  have hmain : (4 : ℝ) ≤ 2 * t / Real.log t := by
    rw [le_div_iff₀ hlog0]; nlinarith
  have hkey : 2 * (Y : ℝ) / ((k.totient : ℝ) * Real.log ((Y : ℝ) / k))
      = (2 * t / Real.log t) * ((k : ℝ) / (k.totient : ℝ)) := by
    rw [hratio, hYeq]
    field_simp
  rw [hkey]
  have hkphi : 1 ≤ (k : ℝ) / (k.totient : ℝ) := by
    rw [le_div_iff₀ hphi0]; linarith
  have hpos2 : 0 < 2 * t / Real.log t := by positivity
  nlinarith [hmain, hkphi, hpos2]


/-- Short-interval Brun–Titchmarsh in progressions, the sub-quadratic deep regime. -/
def H1 : Prop := ∀ B Y k a : ℕ, 0 < B → 0 < k → 4 * k ≤ Y → Y ≤ k * k → a.Coprime k →
  (((Finset.Ioc B (B + Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card : ℝ) ≤
    2 * Y / ((k.totient : ℝ) * Real.log ((Y : ℝ) / k))

/-- Short-interval Brun–Titchmarsh in progressions, the super-quadratic deep regime. -/
def H2 : Prop := ∀ B Y k a : ℕ, 0 < B → 0 < k → 4 * k ≤ Y → k * k < Y → a.Coprime k →
  (((Finset.Ioc B (B + Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card : ℝ) ≤
    2 * Y / ((k.totient : ℝ) * Real.log ((Y : ℝ) / k))

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1_H3_R2.H1 := by
  intro h1 h2 B Y k a hB hk hkY ha
  by_cases h4 : 4 * k ≤ Y
  · by_cases hsq : Y ≤ k * k
    · exact h1 B Y k a hB hk h4 hsq ha
    · exact h2 B Y k a hB hk h4 (by omega) ha
  · have hcardN :
        ((Finset.Ioc B (B + Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card ≤ 4 := by
      refine card_le_four_of_interval _ B Y k a (by omega) ?_ ?_
      · intro p hp
        exact Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      · intro p hp
        exact (Finset.mem_filter.mp hp).2.2
    have hcard :
        (((Finset.Ioc B (B + Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card : ℝ) ≤ 4 := by
      exact_mod_cast hcardN
    have hrhs : (4 : ℝ) ≤ 2 * Y / ((k.totient : ℝ) * Real.log ((Y : ℝ) / k)) :=
      four_le_rhs k Y hk hkY (by omega)
    linarith

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1_H3_R2_H1_R2
