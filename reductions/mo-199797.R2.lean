import OMAStatements.S_mo_199797
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_199797_R2

open OMA.S_mo_199797
open Filter
open scoped Topology

/-- Polynomial word-count growth has an exact, Boolean answer. A productive
cycle is a nonempty closed walk reachable from a start state and able to reach
an accepting state. This criterion only uses the underlying directed graph. -/
def H1 : Prop := by
  classical
  exact ∀ (A : InputNFA),
    (∃ C d : ℕ, ∀ m : ℕ, wordCount A m ≤ C * (m + 1) ^ d) →
    growthRate A = if
      (∃ i ∈ A.toNFA.start, ∃ f ∈ A.toNFA.accept, ∃ q x y z,
        Nonempty (A.toNFA.Path i q x) ∧ Nonempty (A.toNFA.Path q q y) ∧
        y ≠ [] ∧ Nonempty (A.toNFA.Path q f z))
      then 1 else 0

/-- The remaining machine construction. In the polynomial regime it needs only
an exact graph test; relative-error estimation is needed only when no polynomial
bounds the counts. Both branches use the same bit-string machine and tape budget. -/
def H2 : Prop := by
  classical
  exact ∃ (run : List Bool → List Bool) (randomBits : Polynomial ℕ),
    bitPolynomialTime run ∧
    ∀ (A : InputNFA) (k s : ℕ), 0 < A.alphabetSize → 2 ≤ k → 1 ≤ s →
      let r := randomBits.eval (encodeInstance A k s).length
      ∃ G : Finset (Fin r → Bool), (2 ^ s - 1) * 2 ^ r ≤ 2 ^ s * G.card ∧
        ∀ t ∈ G,
          let v := decodeOutput (run (encodeInstance A k s ++ List.ofFn t))
          if (∃ C d : ℕ, ∀ m : ℕ, wordCount A m ≤ C * (m + 1) ^ d) then
            v = (if (∃ i ∈ A.toNFA.start, ∃ f ∈ A.toNFA.accept, ∃ q x y z,
                Nonempty (A.toNFA.Path i q x) ∧ Nonempty (A.toNFA.Path q q y) ∧
                y ≠ [] ∧ Nonempty (A.toNFA.Path q f z)) then 1 else 0)
          else |v - growthRate A| ≤ growthRate A / (k : ℝ)

theorem path_append {α σ : Type*} {N : NFA α σ}
    {i q f : σ} {x y : List α} (p : N.Path i q x) (r : N.Path q f y) :
    Nonempty (N.Path i f (x ++ y)) := by
  induction p with
  | nil => exact ⟨r⟩
  | cons t i q a x h _ ih =>
    obtain ⟨p⟩ := ih r
    exact ⟨NFA.Path.cons t i f a (x ++ y) h p⟩

private theorem paths_of_mem_supp {α σ : Type*} [DecidableEq σ] {N : NFA α σ}
    {i f q : σ} {w : List α} (p : N.Path i f w) (hq : q ∈ p.supp) :
    ∃ x z, Nonempty (N.Path i q x) ∧ Nonempty (N.Path q f z) := by
  induction p with
  | nil i =>
    have h : q = i := by simpa [NFA.Path.supp] using hq
    subst q
    exact ⟨[], [], ⟨NFA.Path.nil i⟩, ⟨NFA.Path.nil i⟩⟩
  | cons t i f a w h p ih =>
    rcases (show q = i ∨ q ∈ p.supp from by simpa [NFA.Path.supp] using hq) with hqi | hqt
    · subst q
      exact ⟨[], a :: w, ⟨NFA.Path.nil i⟩, ⟨NFA.Path.cons t i f a w h p⟩⟩
    · obtain ⟨x, z, ⟨px⟩, pz⟩ := ih hqt
      exact ⟨a :: x, z, ⟨NFA.Path.cons t i q a x h px⟩, pz⟩

private theorem paths_of_long_path {α σ : Type*} [DecidableEq σ] {N : NFA α σ}
    {i f : σ} {w : List α} (p : N.Path i f w) (hlen : p.supp.card ≤ w.length) :
    ∃ q x y z, Nonempty (N.Path i q x) ∧ Nonempty (N.Path q q y) ∧
      y ≠ [] ∧ Nonempty (N.Path q f z) := by
  induction p with
  | nil i => simp [NFA.Path.supp] at hlen
  | cons t i f a w h p ih =>
    by_cases hi : i ∈ p.supp
    · obtain ⟨y, z, ⟨py⟩, pz⟩ := paths_of_mem_supp p hi
      exact ⟨i, [], a :: y, z, ⟨NFA.Path.nil i⟩,
        ⟨NFA.Path.cons t i i a y h py⟩, List.cons_ne_nil _ _, pz⟩
    · have htail : p.supp.card ≤ w.length := by
        simpa [NFA.Path.supp, Finset.singleton_union, Finset.card_insert_of_notMem hi] using hlen
      obtain ⟨q, x, y, z, ⟨px⟩, py, hy, pz⟩ := ih htail
      exact ⟨q, a :: x, y, z, ⟨NFA.Path.cons t i q a x h px⟩, py, hy, pz⟩

private theorem wordCount_pos_iff (A : InputNFA) (m : ℕ) :
    0 < wordCount A m ↔ ∃ w : List (Fin A.alphabetSize),
      w.length = m ∧ w ∈ A.toNFA.accepts := by
  classical
  unfold wordCount
  rw [Fintype.card_pos_iff]
  constructor
  · rintro ⟨⟨w, hw⟩⟩
    exact ⟨List.ofFn w, List.length_ofFn, hw⟩
  · rintro ⟨w, rfl, hw⟩
    exact ⟨⟨w.get, by simpa only [List.ofFn_get] using hw⟩⟩

private theorem long_acceptances_of_cycle {A : InputNFA}
    {i f q : Fin A.stateCount} {x y z : List (Fin A.alphabetSize)}
    (hi : i ∈ A.toNFA.start) (hf : f ∈ A.toNFA.accept)
    (px : A.toNFA.Path i q x) (py : A.toNFA.Path q q y) (pz : A.toNFA.Path q f z)
    (hy : y ≠ []) (b : ℕ) : ∃ m : ℕ, b ≤ m ∧ 0 < wordCount A (m + 1) := by
  have hyl : 0 < y.length := List.length_pos_iff.mpr hy
  have pump (n : ℕ) : ∃ v, n ≤ v.length ∧ Nonempty (A.toNFA.Path q f v) := by
    induction n with
    | zero => exact ⟨z, Nat.zero_le _, ⟨pz⟩⟩
    | succ n ih =>
      obtain ⟨v, hn, ⟨pv⟩⟩ := ih
      refine ⟨y ++ v, ?_, path_append py pv⟩
      simp only [List.length_append]
      omega
  obtain ⟨v, hv, ⟨pv⟩⟩ := pump (b + 1)
  refine ⟨(x ++ v).length - 1, ?_, (wordCount_pos_iff A _).mpr ⟨x ++ v, ?_, ?_⟩⟩
  · simp only [List.length_append]; omega
  · simp only [List.length_append]; omega
  · exact A.toNFA.accepts_iff_exists_path.mpr ⟨i, hi, f, hf, path_append px pv⟩

private theorem poly_growth_majorant (A : InputNFA) (C d : ℕ)
    (h : ∀ m : ℕ, wordCount A m ≤ C * (m + 1) ^ d) :
    ∃ g : ℕ → ℝ, Tendsto g atTop (𝓝 1) ∧
      ∀ m : ℕ, Real.rpow (wordCount A (m + 1) : ℝ) (1 / ((m : ℝ) + 1)) ≤ g m := by
  let X := fun m : ℕ => (m : ℝ) + 1
  let E := fun m : ℕ => 1 / X m
  let B := ((C : ℝ) + 1) * (2 : ℝ) ^ d
  have hx : Tendsto X atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have he : Tendsto E atTop (𝓝 0) := tendsto_const_nhds.div_atTop hx
  have hB : 0 < B := by dsimp [B]; positivity
  have hc : Tendsto (fun m => B ^ E m) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow (b := 0) hB.ne').tendsto.comp he
  have hx' : Tendsto (fun m => X m ^ E m) atTop (𝓝 1) := tendsto_rpow_div.comp hx
  refine ⟨fun m => B ^ E m * (X m ^ E m) ^ d, ?_, ?_⟩
  · simpa only [one_pow, mul_one] using hc.mul (hx'.pow d)
  · intro m
    have hn : 0 ≤ X m := by dsimp [X]; positivity
    have hE : 0 ≤ E m := by dsimp [E, X]; positivity
    have hm : (wordCount A (m + 1) : ℝ) ≤ B * X m ^ d := by
      calc
        _ ≤ (C : ℝ) * ((m : ℝ) + 2) ^ d := by
          exact_mod_cast (show wordCount A (m + 1) ≤ C * (m + 2) ^ d from h (m + 1))
        _ ≤ ((C : ℝ) + 1) * (2 * X m) ^ d := by
          apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
          apply pow_le_pow_left₀ (by positivity) _
          dsimp [X]
          linarith [Nat.cast_nonneg (α := ℝ) m]
        _ = B * X m ^ d := by rw [mul_pow]; dsimp [B]; ac_rfl
    calc
      _ ≤ (B * X m ^ d) ^ E m := Real.rpow_le_rpow (Nat.cast_nonneg _) hm hE
      _ = B ^ E m * (X m ^ E m) ^ d := by
        rw [Real.mul_rpow hB.le (pow_nonneg hn _), ← Real.rpow_natCast_mul hn,
          mul_comm (d : ℝ), Real.rpow_mul_natCast hn]

/-- The polynomial-growth special case, proved without any machine assumptions. -/
theorem polynomial_case : H1 := by
  classical
  intro A hbound
  split_ifs with hcycle
  · obtain ⟨C, d, h⟩ := hbound
    obtain ⟨g, hg, hcomp⟩ := poly_growth_majorant A C d h
    let u := fun m : ℕ => Real.rpow (wordCount A (m + 1) : ℝ) (1 / ((m : ℝ) + 1))
    have hu0 : ∀ m, 0 ≤ u m := fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hub (b : ℝ) (hb : 1 < b) : ∀ᶠ m in atTop, u m ≤ b :=
      (hg.eventually (eventually_lt_nhds hb)).mono fun m hm => (hcomp m).trans hm.le
    change limsup u atTop = 1
    apply le_antisymm
    · exact le_of_forall_gt_imp_ge_of_dense fun b hb =>
        limsup_le_of_le (isCoboundedUnder_le_of_le _ hu0) (hub b hb)
    · apply le_limsup_of_frequently_le _ (isBoundedUnder_of_eventually_le (hub 2 (by norm_num)))
      apply frequently_atTop.mpr
      intro b
      obtain ⟨i, hi, f, hf, q, x, y, z, ⟨px⟩, ⟨py⟩, hy, ⟨pz⟩⟩ := hcycle
      obtain ⟨m, hm, hp⟩ := long_acceptances_of_cycle hi hf px py pz hy b
      refine ⟨m, hm, ?_⟩
      change (1 : ℝ) ≤ (wordCount A (m + 1) : ℝ) ^ (1 / ((m : ℝ) + 1))
      have hc : (1 : ℝ) ≤ (wordCount A (m + 1) : ℝ) := by exact_mod_cast hp
      simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hc
        (by positivity : 0 ≤ 1 / ((m : ℝ) + 1))
  · unfold growthRate
    have hz : ∀ᶠ m : ℕ in atTop,
        Real.rpow (wordCount A (m + 1) : ℝ) (1 / ((m : ℝ) + 1)) = 0 := by
      refine eventually_atTop.mpr ⟨A.stateCount, fun m hm => ?_⟩
      have hw : wordCount A (m + 1) = 0 := by
        by_contra hn
        obtain ⟨w, hlen, hacc⟩ := (wordCount_pos_iff A _).mp (Nat.pos_of_ne_zero hn)
        obtain ⟨i, hi, f, hf, ⟨p⟩⟩ := A.toNFA.accepts_iff_exists_path.mp hacc
        have hc : p.supp.card ≤ A.stateCount := by simpa using Finset.card_le_univ p.supp
        obtain ⟨q, x, y, z, hxyz⟩ := paths_of_long_path p (by omega)
        exact hcycle ⟨i, hi, f, hf, q, x, y, z, hxyz⟩
      simp only [hw, Nat.cast_zero]
      exact Real.zero_rpow (by positivity)
    exact (limsup_congr hz).trans (limsup_const 0)

theorem main : H1 → H2 → type_of% @OMA.S_mo_199797.main := by
  classical
  intro hpoly hmachine
  obtain ⟨run, bits, htime, hbranch⟩ := hmachine
  refine ⟨run, bits, htime, ?_⟩
  intro A k s ha hk hs
  obtain ⟨G, hG, hgood⟩ := hbranch A k s ha hk hs
  refine hG.trans (Nat.mul_le_mul_left _ ?_)
  unfold successfulTapes
  apply Finset.card_le_card
  intro t ht
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have ht' := hgood t ht
  by_cases hp : ∃ C d : ℕ, ∀ m : ℕ, wordCount A m ≤ C * (m + 1) ^ d
  · rw [if_pos hp] at ht'
    rw [ht'.trans (hpoly A hp).symm, sub_self, abs_zero]
    rw [hpoly A hp]
    split_ifs <;> positivity
  · simpa only [if_neg hp] using ht'

end OMA.R_mo_199797_R2
