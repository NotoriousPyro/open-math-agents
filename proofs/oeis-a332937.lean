import OMAStatements.S_oeis_a332937
import Mathlib

noncomputable section

namespace Wythoff
open OMA.S_oeis_a332937 Filter Topology Finset ArithmeticFunction
open scoped goldenRatio Moebius

lemma sq5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma bounds : (55 / 34 : ℝ) < φ ∧ φ < 34 / 21 := by
  have := sq5; have := Real.sqrt_nonneg 5
  dsimp [Real.goldenRatio]; constructor <;> nlinarith

lemma sand (m : ℕ) : (base m : ℝ) ≤ m * φ ∧ (m : ℝ) * φ < base m + 1 :=
  ⟨Nat.floor_le (mul_nonneg m.cast_nonneg Real.goldenRatio_pos.le), Nat.lt_floor_add_one _⟩

lemma gcd_base (m : ℕ) : a m = (m - 1).gcd (base m) := by
  unfold a W; norm_num [Nat.fib]
  rw [show 2 * base m + (m - 1) = base m + (base m + (m - 1)) by omega,
    Nat.gcd_add_self_right, Nat.gcd_comm, add_comm, Nat.gcd_add_self_right, Nat.gcd_comm]

lemma all_pairs (m k : ℕ) : (W m k).gcd (W m (k + 1)) = a m := by
  induction k with
  | zero => simp [W, Nat.fib, gcd_base, Nat.gcd_comm]
  | succ k ih =>
    rw [show W m (k + 2) = W m (k + 1) + W m k by
      unfold W; rw [Nat.fib_add_two (n := k + 1), Nat.fib_add_two (n := k)]; ring,
      Nat.gcd_self_add_right, Nat.gcd_comm, ih]

lemma no_six (m : ℕ) (_ : 1 ≤ m) : ∃ i < 6, a (m + i) ≠ 1 := by
  by_contra! h
  have odd {k} (hk : k % 2 = 1) (ha : a k = 1) : base k % 2 = 1 := by
    rw [gcd_base] at ha; by_contra!
    have := Nat.dvd_gcd (show 2 ∣ k - 1 by omega) (show 2 ∣ base k by omega); omega
  have s2 (k : ℕ) : base k + 2 < base (k + 2) := by
    have h2 := (sand (k + 2)).2; push_cast at h2
    exact_mod_cast (by linarith [bounds.1, (sand k).1] : (base k : ℝ) + 2 < base (k + 2))
  have trip (k : ℕ) (hk : k % 2 = 1) (h1 : a k = 1) (h2 : a (k + 2) = 1) (h3 : a (k + 4) = 1) : False := by
    have := odd hk h1; have := odd (by omega) h2; have := odd (by omega) h3
    have := s2 k; have h24 := s2 (k + 2); change base (k + 2) + 2 < base (k + 4) at h24
    have h4 := (sand (k + 4)).1; push_cast at h4
    have : base (k + 4) < base k + 8 := by exact_mod_cast (by linarith [bounds.2, (sand k).2] : (base (k + 4) : ℝ) < base k + 8)
    omega
  by_cases hm : m % 2 = 1
  · exact trip m hm (by simpa using h 0 (by omega)) (h 2 (by omega)) (h 4 (by omega))
  · exact trip (m + 1) (by omega) (h 1 (by omega)) (h 3 (by omega)) (h 5 (by omega))

lemma witness (i : ℕ) (hi : i < 5) : a (36 + i) = 1 := by
  have hb (n b : ℕ) (h1 : (b : ℝ) ≤ n * (55 / 34) := by norm_num)
      (h2 : (n : ℝ) * (34 / 21) < b + 1 := by norm_num) : base n = b :=
    (Nat.floor_eq_iff (mul_nonneg n.cast_nonneg Real.goldenRatio_pos.le)).2
      ⟨by nlinarith [bounds.1], by nlinarith [bounds.2]⟩
  rw [gcd_base]
  interval_cases i <;> norm_num [hb 36 58, hb 37 59, hb 38 61, hb 39 63, hb 40 64]

lemma prime_row (p : ℕ) (hp : p.Prime) (h : 3 < p) : a (p + 1) = 1 := by
  rw [gcd_base, Nat.add_sub_cancel]; apply hp.coprime_iff_not_dvd.mpr
  have : (5 : ℝ) ≤ p := by have : p ≠ 4 := by rintro rfl; norm_num at hp
                           exact_mod_cast (show 5 ≤ p by omega)
  have H := sand (p + 1); push_cast at H
  have : p < base (p + 1) := by exact_mod_cast (by nlinarith [Real.one_lt_goldenRatio] : (p : ℝ) < base (p + 1))
  have : base (p + 1) < 2 * p := by exact_mod_cast (by nlinarith [bounds.2] : (base (p + 1) : ℝ) < 2 * p)
  rintro ⟨l, hl⟩; rcases lt_or_ge l 2 with _ | _ <;> nlinarith

lemma fib_phi (k : ℕ) : (Nat.fib k : ℝ) * φ + ψ ^ k = Nat.fib (k + 1) := by
  have hψ : ψ ^ 2 = ψ + 1 := by have := sq5; dsimp [Real.goldenConj]; nlinarith
  suffices ∀ k, (Nat.fib k : ℝ) * φ + ψ ^ k = Nat.fib (k + 1) ∧
      (Nat.fib (k + 1) : ℝ) * φ + ψ ^ (k + 1) = Nat.fib (k + 2) from (this k).1
  intro k; induction k with
  | zero => simp [Nat.fib, Real.goldenRatio, Real.goldenConj]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [Nat.fib_add_two (n := k + 1)]; push_cast
    have hf : (Nat.fib (k + 2) : ℝ) = Nat.fib k + Nat.fib (k + 1) := by rw [Nat.fib_add_two]; push_cast; ring
    linear_combination ih.1 + ih.2 + ψ ^ k * hψ + φ * hf

lemma fib_lt_pow (k : ℕ) : (Nat.fib k : ℝ) < φ ^ k := by
  suffices ∀ k, (Nat.fib k : ℝ) < φ ^ k ∧ (Nat.fib (k + 1) : ℝ) < φ ^ (k + 1) from (this k).1
  intro k; induction k with
  | zero => simp [Nat.fib, Real.one_lt_goldenRatio]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩; simp only [Nat.fib_add_two, Nat.cast_add]
    linarith [ih.1, ih.2, show φ ^ (k + 2) = φ ^ (k + 1) + φ ^ k by linear_combination φ ^ k * Real.goldenRatio_sq]

lemma fib_coprime (k : ℕ) : (Nat.fib k).Coprime (Nat.fib (k + 1)) := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.coprime_iff_gcd_eq_one, Nat.fib_add_two, Nat.gcd_add_self_right, Nat.gcd_comm]; exact ih

lemma fib_ge (k : ℕ) : k + 1 ≤ Nat.fib (k + 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (Nat.succ_pos k)
    have : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    change k + 2 ≤ Nat.fib (k + 3); omega

lemma fib_block (k : ℕ) (c r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    |(∑ j ∈ range (Nat.fib (k + 2)), if Int.fract (c + j * φ) < r then (1 : ℝ) else 0) -
      r * Nat.fib (k + 2)| ≤ 3 := by
  set F := Nat.fib (k + 2); set F' := Nat.fib (k + 3)
  have hF : 0 < F := lt_of_lt_of_le (Nat.succ_pos k) (fib_ge k)
  have hFr : (0 : ℝ) < F := by exact_mod_cast hF
  set a : ℤ := ⌊c * F⌋
  let m (j : ℕ) : ℕ := ((a + j * F') % (F : ℤ)).toNat
  have hmc (j : ℕ) : (m j : ℤ) = (a + j * F') % (F : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
  have hml (j : ℕ) : m j < F := by exact_mod_cast (hmc j ▸ Int.emod_lt_of_pos _ (by positivity) : (m j : ℤ) < F)
  have hinj : Set.InjOn m (range F) := fun j1 h1 j2 h2 he => by
    have h1 := mem_range.mp h1; have h2 := mem_range.mp h2
    have hmod : (a + j1 * F') % (F : ℤ) = (a + j2 * F') % (F : ℤ) := by rw [← hmc, ← hmc, he]
    have hd : (F : ℤ) ∣ ((j1 : ℤ) - j2) * F' := by
      rw [sub_mul, show (j1 : ℤ) * F' - j2 * F' = (a + j1 * F') - (a + j2 * F') by ring]
      exact Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
    have := Nat.eq_zero_of_dvd_of_lt ((fib_coprime (k + 2)).dvd_of_dvd_mul_right
      (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hd)) (by omega)
    omega
  have himg : (range F).image m = range F :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun j _ => mem_range.mpr (hml j)) (by rw [card_image_of_injOn hinj])
  have hpsi : (F : ℝ) * |ψ| ^ (k + 2) < 1 := by
    have hprod : φ * |ψ| = 1 := by
      rw [abs_of_neg Real.goldenConj_neg]; have := sq5; dsimp [Real.goldenRatio, Real.goldenConj]; nlinarith
    calc (F : ℝ) * |ψ| ^ (k + 2) < φ ^ (k + 2) * |ψ| ^ (k + 2) :=
          mul_lt_mul_of_pos_right (fib_lt_pow (k + 2)) (pow_pos (abs_pos.mpr Real.goldenConj_neg.ne) _)
      _ = 1 := by rw [← mul_pow, hprod, one_pow]
  have hfrac (j : ℕ) (hj : j < F) (h1 : 1 ≤ m j) (h2 : m j + 2 ≤ F) :
      (m j : ℝ) - 1 < F * Int.fract (c + j * φ) ∧ F * Int.fract (c + j * φ) < (m j : ℝ) + 2 := by
    set q : ℤ := (a + j * F') / (F : ℤ)
    set e : ℝ := Int.fract (c * F) - j * ψ ^ (k + 2)
    have hdiv : (a : ℝ) + j * F' = F * q + m j := by
      exact_mod_cast (by rw [hmc j]; exact (Int.mul_ediv_add_emod _ _).symm : a + j * F' = F * q + m j)
    have heq : c + j * φ = (q : ℝ) + ((m j : ℝ) + e) / F := by
      rw [← sub_eq_iff_eq_add', eq_div_iff hFr.ne']; dsimp [a, e] at hdiv ⊢
      linear_combination -(Int.floor_add_fract (c * F)) + hdiv + (j : ℝ) * fib_phi (k + 2)
    have hje : |(j : ℝ) * ψ ^ (k + 2)| < 1 := by
      rw [abs_mul, abs_of_nonneg j.cast_nonneg, abs_pow]
      exact (mul_lt_mul_of_pos_right (by exact_mod_cast hj : (j : ℝ) < F) (pow_pos (abs_pos.mpr Real.goldenConj_neg.ne) _)).trans hpsi
    have he1 : -1 < e := by linarith [(abs_lt.mp hje).2, Int.fract_nonneg (c * F)]
    have he2 : e < 2 := by linarith [(abs_lt.mp hje).1, Int.fract_lt_one (c * F)]
    rw [heq, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨div_nonneg (by linarith [show (1 : ℝ) ≤ m j by exact_mod_cast h1]) hFr.le,
      (div_lt_one hFr).mpr (by linarith [show (m j : ℝ) + 2 ≤ F by exact_mod_cast h2])⟩, mul_div_cancel₀ _ hFr.ne']
    exact ⟨by linarith, by linarith⟩
  set S := (range F).filter (fun j : ℕ => Int.fract (c + j * φ) < r)
  set u := ⌊r * F⌋₊
  have hu1 : (u : ℝ) ≤ r * F := Nat.floor_le (by positivity)
  have hu2 : r * F < u + 1 := Nat.lt_floor_add_one _
  have huF : u ≤ F := by exact_mod_cast (hu1.trans (by nlinarith) : (u : ℝ) ≤ F)
  have hcard : S.card = (S.image m).card := (card_image_of_injOn (hinj.mono (filter_subset _ _))).symm
  have hup : S.card ≤ u + 3 := by
    have hsub : S.image m ⊆ insert (F - 1) (range (u + 2)) := by
      intro n hn; rcases mem_image.mp hn with ⟨j, hj, rfl⟩; rcases mem_filter.mp hj with ⟨hjr, hfr⟩
      by_cases h : 1 ≤ m j ∧ m j + 2 ≤ F
      · have := (hfrac j (mem_range.mp hjr) h.1 h.2).1
        have : (m j : ℝ) < ((u + 2 : ℕ) : ℝ) := by push_cast; nlinarith
        exact mem_insert_of_mem (mem_range.mpr (by exact_mod_cast this))
      · have := hml j; rcases Nat.eq_zero_or_pos (m j) with h0 | h0
        · exact mem_insert_of_mem (mem_range.mpr (by omega))
        · exact mem_insert.mpr (Or.inl (by omega))
    have := (card_le_card hsub).trans (card_insert_le _ _); simp at this; omega
  have hlo : u ≤ S.card + 2 := by
    have hsub : Ico 1 (u - 1) ⊆ S.image m := by
      intro n hn; rcases mem_Ico.mp hn with ⟨hn1, hn2⟩
      rcases mem_image.mp (himg.symm ▸ mem_range.mpr (by omega) : n ∈ (range F).image m) with ⟨j, hj, hmj⟩
      refine mem_image.mpr ⟨j, mem_filter.mpr ⟨hj, ?_⟩, hmj⟩
      have := (hfrac j (mem_range.mp hj) (by omega) (by omega)).2
      have : (m j : ℝ) + 2 ≤ r * F := le_trans (by exact_mod_cast (by omega : m j + 2 ≤ u)) hu1
      nlinarith
    have := (card_le_card hsub).trans hcard.symm.le; simp at this; omega
  rw [show (∑ j ∈ range F, if Int.fract (c + j * φ) < r then (1 : ℝ) else 0) = S.card by rw [← sum_filter]; simp [S], abs_le]
  have : (S.card : ℝ) ≤ u + 3 := by exact_mod_cast hup
  have : (u : ℝ) ≤ S.card + 2 := by exact_mod_cast hlo
  constructor <;> linarith

def hits (d N : ℕ) := (Icc 1 N).filter (fun k => d ∣ k ∧ d ∣ base (k + 1))
def freq (d N : ℕ) : ℝ := ((hits d N).card : ℝ) / N

lemma fixed_divisor (d : ℕ) (hd : 0 < d) : Tendsto (freq d) atTop (𝓝 (1 / (d : ℝ) ^ 2)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hr0 : (0 : ℝ) ≤ 1 / d := by positivity
  have hr1 : (1 : ℝ) / d ≤ 1 := (div_le_one hd').mpr (by exact_mod_cast hd)
  have hiff (j : ℕ) : Int.fract ((φ + φ / d) + j * φ) < 1 / d ↔ d ∣ base ((j + 1) * d + 1) := by
    set y : ℝ := (φ + φ / d) + j * φ
    have hy : 0 ≤ y := by positivity [Real.goldenRatio_pos]
    have hdy : (d : ℝ) * y = (((j + 1) * d + 1 : ℕ) : ℝ) * φ := by dsimp [y]; push_cast; field_simp; ring
    constructor
    · intro hf
      set q : ℕ := ⌊y⌋.toNat
      have hq : (q : ℝ) = (⌊y⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hy)
      have h1 : (q : ℝ) ≤ y := hq ▸ Int.floor_le y
      have h2 : y < q + 1 / d := by linarith [Int.floor_add_fract y]
      refine ⟨q, (Nat.floor_eq_iff (by positivity [Real.goldenRatio_pos])).mpr ⟨?_, ?_⟩⟩
      · rw [← hdy]; push_cast; nlinarith
      · rw [← hdy]; push_cast; have := mul_lt_mul_of_pos_left h2 hd'; field_simp at this; linarith
    · rintro ⟨q, hq⟩
      have H := sand ((j + 1) * d + 1); rw [hq, ← hdy] at H; push_cast at H
      have h1 : (q : ℝ) ≤ y := by nlinarith
      have h2 : y < q + 1 / d := lt_of_mul_lt_mul_left (by field_simp; linarith : (d : ℝ) * y < d * (q + 1 / d)) hd'.le
      rw [Int.fract, Int.floor_eq_iff.mpr ⟨by exact_mod_cast h1, by push_cast; linarith⟩]; push_cast; linarith
  let f (j : ℕ) : ℝ := if Int.fract ((φ + φ / d) + j * φ) < 1 / d then 1 else 0
  have hcard (N : ℕ) : ((hits d N).card : ℝ) = ∑ j ∈ range (N / d), f j := by
    have : (hits d N).card = ((range (N / d)).filter (fun j : ℕ => Int.fract ((φ + φ / d) + j * φ) < 1 / d)).card := by
      simp_rw [hiff]; symm
      refine card_bij (fun j _ => (j + 1) * d)
        (fun j hj => by
          rcases mem_filter.mp hj with ⟨hjr, hdb⟩
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (Nat.succ_pos _) hd,
            (Nat.le_div_iff_mul_le hd).mp (Nat.succ_le_of_lt (mem_range.mp hjr))⟩, dvd_mul_left _ _, hdb⟩)
        (fun _ _ _ _ h => Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hd h))
        (fun k hk => by
          rcases mem_filter.mp hk with ⟨hkI, ⟨q, rfl⟩, hdb⟩; rcases mem_Icc.mp hkI with ⟨h1, h2⟩
          have := Nat.pos_of_mul_pos_left h1; have := (Nat.le_div_iff_mul_le hd).mpr (by linarith : q * d ≤ N)
          exact ⟨q - 1, mem_filter.mpr ⟨mem_range.mpr (by omega),
            by simpa [show q - 1 + 1 = q by omega, mul_comm] using hdb⟩,
            by rw [show q - 1 + 1 = q by omega, mul_comm]⟩)
    rw [this, card_filter]; push_cast; rfl
  have hmult (k q : ℕ) : |(∑ j ∈ range (q * Nat.fib (k + 2)), f j) - q * (1 / d * Nat.fib (k + 2))| ≤ 3 * q := by
    set F := Nat.fib (k + 2)
    induction q with
    | zero => simp
    | succ q ih =>
      rw [add_mul, one_mul, sum_range_add]
      have hb : |(∑ j ∈ range F, f (q * F + j)) - 1 / d * F| ≤ 3 := by
        simpa only [f, Nat.cast_add, add_mul, add_assoc] using fib_block k ((φ + φ / d) + (q * F : ℕ) * φ) (1 / d) hr0 hr1
      rw [Nat.cast_add, Nat.cast_one]; rw [abs_le] at ih hb ⊢; constructor <;> linarith
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (6 / ε)
  set F := Nat.fib (k + 2)
  have hF : 0 < F := lt_of_lt_of_le (Nat.succ_pos k) (fib_ge k)
  have hFr : (0 : ℝ) < F := by exact_mod_cast hF
  have h3F : 3 / (F : ℝ) < ε / 2 := by
    have : 6 / ε < F := hk.trans (by exact_mod_cast (fib_ge k : k + 1 ≤ F))
    rw [div_lt_iff₀ hFr]; linarith [(div_lt_iff₀ hε).mp this]
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * ((F : ℝ) + 1) / ε)
  refine ⟨M + 1, fun N hN => ?_⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hFN : ((F : ℝ) + 1) / N < ε / 2 := by
    have : 2 * ((F : ℝ) + 1) / ε < N := hM.trans (by exact_mod_cast (by omega : M < N))
    rw [div_lt_iff₀ hNr]; linarith [(div_lt_iff₀ hε).mp this]
  set T := N / d; set q := T / F; set rem := T % F
  have hTeq : T = q * F + rem := by rw [mul_comm]; exact (Nat.div_add_mod T F).symm
  have hrem : (rem : ℝ) ≤ F := by exact_mod_cast (Nat.mod_lt T hF).le
  have hsum : ∑ j ∈ range T, f j = (∑ j ∈ range (q * F), f j) + ∑ j ∈ range rem, f (q * F + j) := by
    conv_lhs => rw [hTeq]
    exact sum_range_add f (q * F) rem
  have hf01 (j : ℕ) : 0 ≤ f j ∧ f j ≤ 1 := by dsimp [f]; split_ifs <;> norm_num
  have hrem0 : 0 ≤ ∑ j ∈ range rem, f (q * F + j) := sum_nonneg fun j _ => (hf01 _).1
  have hrem1 : ∑ j ∈ range rem, f (q * F + j) ≤ rem := by
    simpa using sum_le_card_nsmul (range rem) (fun j => f (q * F + j)) 1 fun j _ => (hf01 _).2
  have hTr_eq : (T : ℝ) = q * F + rem := by exact_mod_cast hTeq
  have hTd1 : (T : ℝ) * d ≤ N := by exact_mod_cast Nat.div_mul_le_self N d
  have hTd2 : (N : ℝ) < T * d + d := by exact_mod_cast (show N < N / d * d + d by have := Nat.lt_div_mul_add hd (a := N); omega)
  have hTd : |(T : ℝ) * (1 / d) - N / (d : ℝ) ^ 2| ≤ 1 := by
    have h1 : (T : ℝ) * (1 / d) - N / (d : ℝ) ^ 2 = ((T : ℝ) * d - N) / (d : ℝ) ^ 2 := by field_simp
    rw [h1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ) ^ 2), div_le_one (by positivity), abs_le]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    constructor <;> nlinarith
  have hm := abs_le.mp (hmult k q)
  have hmain : |(∑ j ∈ range T, f j) - N / (d : ℝ) ^ 2| ≤ 3 * q + (F + 1) := by
    have hT1 : |(∑ j ∈ range T, f j) - T * (1 / d)| ≤ 3 * q + F := by
      rw [hsum, hTr_eq, abs_le]; constructor <;> nlinarith
    rw [abs_le] at hT1 hTd ⊢; constructor <;> linarith
  have hqN : (q : ℝ) / N ≤ 1 / F := by
    rw [div_le_div_iff₀ hNr hFr]
    have hqF : (q : ℝ) * F ≤ T := by exact_mod_cast Nat.div_mul_le_self T F
    have hTN : (T : ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N d
    linarith
  rw [Real.dist_eq, freq, hcard N, show (∑ j ∈ range T, f j) / N - 1 / (d : ℝ) ^ 2 =
    ((∑ j ∈ range T, f j) - N / (d : ℝ) ^ 2) / N by field_simp, abs_div, abs_of_pos hNr]
  have := div_le_div_of_nonneg_right hmain hNr.le
  rw [show (3 * (q : ℝ) + (F + 1)) / N = 3 * (q / N) + (F + 1) / N by ring] at this
  linarith [show (3 : ℝ) * (1 / F) = 3 / F by ring]

lemma freq_cap (d N : ℕ) (hd : 0 < d) : freq d N ≤ 10 / (d : ℝ) ^ 2 := by
  rcases N.eq_zero_or_pos with rfl | hn
  · simp only [freq, Nat.cast_zero, div_zero]; positivity
  let bnd (k : ℕ) := ∃ m t : ℕ, k = d * m ∧ 0 ≤ ((t : ℝ) - m * φ) * d ∧ ((t : ℝ) - m * φ) * d ≤ 2
  have hb0 : bnd 0 := ⟨0, 0, by simp, by simp, by simp⟩
  have hbh {k : ℕ} (hk : k ∈ hits d N) : bnd k := by
    rcases mem_filter.mp hk with ⟨_, ⟨m, rfl⟩, ⟨t, ht⟩⟩
    have H := sand (d * m + 1); rw [ht] at H; push_cast at H
    exact ⟨m, t, rfl, by linarith [Real.one_lt_goldenRatio], by linarith [Real.goldenRatio_lt_two]⟩
  let f (k : ℕ) := 10 * k / d ^ 2
  have hsep {k k' : ℕ} (hk : bnd k) (hk' : bnd k') (hlt : k < k') : f k < f k' := by
    rcases hk with ⟨m, t, rfl, h1⟩; rcases hk' with ⟨m', t', rfl, h2⟩
    have hm : m < m' := Nat.lt_of_mul_lt_mul_left hlt
    set j : ℕ := m' - m; set l : ℤ := t' - t
    have hj : 0 < j := Nat.sub_pos_of_lt hm
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hlj : |(l : ℝ) - j * φ| * d ≤ 2 := by
      rw [← abs_of_nonneg (by positivity : (0 : ℝ) ≤ d), ← abs_mul, abs_le]
      dsimp [l, j]; rw [Int.cast_sub, Nat.cast_sub hm.le]; push_cast; constructor <;> linarith
    have h1' : |(l : ℝ) - j * φ| ≤ 2 := (le_mul_of_one_le_right (abs_nonneg _) hd').trans hlj
    have hψ : |(l : ℝ) - j * ψ| ≤ 5 * j := by
      rw [abs_le] at h1' ⊢
      constructor <;> nlinarith [Real.goldenRatio_lt_two, Real.neg_one_lt_goldenConj, Real.goldenRatio_pos, Real.goldenConj_neg]
    have hzn : (1 : ℝ) ≤ |(l : ℝ) - j * φ| * |(l : ℝ) - j * ψ| := by
      have hz : ((l ^ 2 - l * j - (j : ℤ) ^ 2 : ℤ) : ℝ) = ((l : ℝ) - j * φ) * ((l : ℝ) - j * ψ) := by
        push_cast; rw [← Real.one_sub_goldenConj]; linear_combination (j : ℝ) ^ 2 * Real.goldenRatio_sq
      rw [← abs_mul, ← hz]; exact_mod_cast Int.one_le_abs fun h => by
        rw [Nat.cast_pow] at h; rw [h, Int.cast_zero] at hz
        rcases mul_eq_zero.mp hz.symm with h | h
        · exact (Real.goldenRatio_irrational.natCast_mul hj.ne').ne_int l (by linarith)
        · exact (Real.goldenConj_irrational.natCast_mul hj.ne').ne_int l (by linarith)
    have h1 := mul_le_mul_of_nonneg_right hzn (by positivity : (0 : ℝ) ≤ d)
    have h2 := mul_le_mul hlj hψ (abs_nonneg _) (by positivity)
    have hg : d ≤ 10 * j := by exact_mod_cast (by nlinarith : (d : ℝ) ≤ 10 * j)
    have hmul : 10 * (d * m) + d ^ 2 ≤ 10 * (d * m') := by
      have : m + j = m' := by omega
      nlinarith [Nat.mul_le_mul_left d hg]
    have := Nat.div_le_div_right (c := d ^ 2) hmul
    rwa [Nat.add_div_right _ (by positivity)] at this
  have hcap : (hits d N).card ≤ 10 * N / d ^ 2 := by
    have : (hits d N).card ≤ (Icc 1 (10 * N / d ^ 2)).card := card_le_card_of_injOn f
      (fun k hk => by
        have hI := mem_Icc.mp (mem_filter.mp hk).1
        have h0 := hsep hb0 (hbh hk) hI.1
        dsimp [f] at h0; simp only [Nat.zero_div] at h0
        exact mem_Icc.mpr ⟨h0, Nat.div_le_div_right (Nat.mul_le_mul_left 10 hI.2)⟩)
      (fun k hk k' hk' he => by
        by_contra h; rcases lt_or_gt_of_ne h with h | h
        · exact (hsep (hbh hk) (hbh hk') h).ne he
        · exact (hsep (hbh hk') (hbh hk) h).ne he.symm)
    simpa using this
  rw [freq, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (Nat.le_div_iff_mul_le (by positivity : 0 < d ^ 2)).mp hcap

abbrev μr (d : ℕ) : ℝ := (μ d : ℤ)
def I (k : ℕ) : ℝ := if a k = 1 then 1 else 0

lemma weight (N : ℕ) : (∑' d, μr d * freq d N) = (∑ k ∈ Icc 1 N, I (k + 1)) / N := by
  rw [tsum_eq_sum (s := range (N + 1))]
  · trans (∑ d ∈ range (N + 1), ∑ k ∈ Icc 1 N, if d ∣ k ∧ d ∣ base (k + 1) then μr d else 0) / N
    · rw [sum_div]; refine sum_congr rfl fun d _ => ?_
      simp only [freq, hits, card_filter, mul_div_assoc', mul_sum, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero]
    · rw [sum_comm]; congr 1; refine sum_congr rfl fun k hk => ?_
      have hI := mem_Icc.mp hk
      have hg : k.gcd (base (k + 1)) ≠ 0 := by simp [Nat.gcd_eq_zero_iff]; omega
      rw [← sum_filter, show (range (N + 1)).filter (fun d => d ∣ k ∧ d ∣ base (k + 1)) =
          (k.gcd (base (k + 1))).divisors by
        ext d; simp only [mem_filter, mem_range, Nat.mem_divisors, Nat.dvd_gcd_iff]
        exact ⟨fun h => ⟨h.2, hg⟩, fun h => ⟨Nat.lt_succ_of_le ((Nat.le_of_dvd hI.1 h.1.1).trans hI.2), h.1⟩⟩,
        ← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
      unfold I; rw [gcd_base, Nat.add_sub_cancel]; split_ifs <;> norm_num
  · intro d hd
    have : hits d N = ∅ := filter_eq_empty_iff.mpr fun k hk ⟨hdk, _⟩ => by
      have := Nat.le_of_dvd (mem_Icc.mp hk).1 hdk; have := (mem_Icc.mp hk).2
      simp only [mem_range] at hd; omega
    simp [freq, this]

lemma density : Tendsto fraction atTop (𝓝 (6 / Real.pi ^ 2)) := by
  have hbasel : (∑' d : ℕ, μr d * (1 / (d : ℝ) ^ 2)) = 6 / Real.pi ^ 2 := by
    have hs : 1 < (2 : ℂ).re := by norm_num
    have H := LSeries_zeta_mul_Lseries_moebius hs
    rw [LSeries_zeta_eq_riemannZeta hs, riemannZeta_two] at H
    have hser : ((∑' d : ℕ, μr d * (1 / (d : ℝ) ^ 2) : ℝ) : ℂ) = LSeries (fun n => (μ n : ℂ)) 2 := by
      rw [Complex.ofReal_tsum, LSeries]; refine tsum_congr fun d => ?_
      rcases d.eq_zero_or_pos with rfl | hd
      · simp [LSeries.term_def]
      · simp [hd.ne', Complex.cpow_ofNat, div_eq_mul_inv]
    change ((Real.pi : ℂ) ^ 2 / 6) * LSeries (fun n => (μ n : ℂ)) 2 = 1 at H
    rw [← hser] at H
    have H' : Real.pi ^ 2 / 6 * (∑' d : ℕ, μr d * (1 / (d : ℝ) ^ 2)) = 1 := by exact_mod_cast H
    exact (eq_div_iff (pow_ne_zero _ Real.pi_ne_zero)).mpr (by linarith)
  have hab (d : ℕ) : Tendsto (fun N => μr d * freq d N) atTop (𝓝 (μr d * (1 / (d : ℝ) ^ 2))) := by
    rcases d.eq_zero_or_pos with rfl | hd
    · simp [μr]
    · exact tendsto_const_nhds.mul (fixed_divisor d hd)
  have hbd (N d : ℕ) : ‖μr d * freq d N‖ ≤ 10 / (d : ℝ) ^ 2 := by
    rcases d.eq_zero_or_pos with rfl | hd
    · simp [μr]
    · have hf0 : 0 ≤ freq d N := by unfold freq; positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf0]
      exact (mul_le_of_le_one_left hf0 (by exact_mod_cast abs_moebius_le_one (n := d))).trans (freq_cap d N hd)
  have H := tendsto_tsum_of_dominated_convergence
    (by simpa [div_eq_mul_inv] using (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left (10 : ℝ))
    hab (Eventually.of_forall hbd)
  rw [hbasel] at H
  have hdiff : Tendsto (fun N : ℕ => (I 1 - I (N + 1)) / N) atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun N : ℕ => (1 : ℝ) / N)
      (fun N => by
        rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
        exact div_le_div_of_nonneg_right (by unfold I; split_ifs <;> norm_num) N.cast_nonneg)
      (by simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hrow (N : ℕ) : fraction N = (∑' d, μr d * freq d N) + (I 1 - I (N + 1)) / N := by
    rw [weight, ← add_div, fraction]; congr 1
    have hshift : (∑ k ∈ Icc 1 N, I (k + 1)) + I 1 = (∑ k ∈ Icc 1 N, I k) + I (N + 1) := by
      induction N with
      | zero => simp
      | succ N ih => rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega)]; linarith
    rw [card_filter]; push_cast; change (∑ k ∈ Icc 1 N, I k) = _; linarith
  simpa only [← hrow, add_zero] using H.add hdiff

end Wythoff

theorem OMA.solution : type_of% @OMA.S_oeis_a332937.main :=
  ⟨Wythoff.all_pairs, Wythoff.no_six, Wythoff.witness, Wythoff.prime_row, Wythoff.density⟩
