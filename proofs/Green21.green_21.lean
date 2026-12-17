import FormalConjectures.GreensOpenProblems.«21»
import Mathlib

/-!
# Green's open problem 21: Rado's boundedness conjecture fails in 32 variables

Disproof of the proposition in `FormalConjectures.GreensOpenProblems.«21»`
(`Green21.green_21`): the number of colours needed to avoid a monochromatic solution of a
homogeneous equation in 32 variables is unbounded, so no bound `B k` depending only on the number
of variables exists.

Source: https://github.com/LynnAnalytics/Green21-Palomar, file `Solution.lean`
(Apache License 2.0, Copyright 2026 The Formal Conjectures Authors), Palomar Registry entry
PALOMAR-2026-12-14-000057,
https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000057, proving
`Green21.unbounded_32` and `Green21.not_green_21` there.

This file only adapts that development for the checker: the two definitions `RadoCondition` and
`minColours` are *not* repeated (the module imported below defines them with the same bodies),
the module header and the two `set_option autoImplicit` lines are dropped (the checker forbids
non-numeric options), and the target is transferred to `OMA.disproof`. No proof step is changed.
The mathematical content is entirely the author's.
-/


section Shim

theorem ite_eq_left {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h

theorem ite_eq_right {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := if_neg h

theorem dite_eq_left {α : Sort*} {c : Prop} [Decidable c] {t : c → α} {e : ¬ c → α} (h : c) :
    dite c t e = t h := dif_pos h

theorem dite_eq_right {α : Sort*} {c : Prop} [Decidable c] {t : c → α} {e : ¬ c → α} (h : ¬ c) :
    dite c t e = e h := dif_neg h

end Shim

section

/-!
# Rado's boundedness conjecture fails in 32 variables

`Green21.unbounded_32` proves that for every natural number r some list of
32 integer coefficients fails Rado's condition and has `minColours` greater
than r. Applying this with r = B 32 gives `Green21.not_green_21`.

Choose algebraically independent α, β in (1,2). For each positive integer H set

    c = (H^H)!,    a = (1, c H, c ⌊α H⌋, c ⌊β H⌋).

The equation has four copies of each of the four pairs (aⱼ, c − aⱼ).

    ∑ⱼ ∑ᵢ (aⱼ xⱼᵢ + (c − aⱼ) yⱼᵢ) = 0.

For each fixed positive r, all sufficiently large H give both a row with
no nonempty vanishing subsum and a monochromatic solution in positive
integers for every r-colouring. See `GreenNeg.force_family` for the order
of quantifiers and `GreenNeg.Algebra.Row` for the coefficients.

The statement and definitions come from Formal Conjectures, revision
9c07ad104a66d835e6318480010d5c17f940adec (Lean and Mathlib v4.33.1).
This copy uses Mathlib directly and repeats the two definitions below.
-/



/- ## 1. The 32 coefficients and the arithmetic statement

We index variables by `(Fin 4 × Fin 4) × Bool`. The first coordinate chooses a
pair, the second chooses one of its four copies, and the bit chooses a side.
The first observation `a 0 = 1` and the other three observations `a j = c Hⱼ`
will play different roles in the proof of `Compression` in section 7.
-/

namespace GreenNeg.Algebra

open Filter

/-- Algebraic independence expressed as independence of all finite rectangles of monomials. -/
def GoodPair (α β : ℝ) : Prop :=
  1 < α ∧ α < 2 ∧ 1 < β ∧ β < 2 ∧
  ∀ m n : ℕ, LinearIndependent ℚ
    (fun p : Fin (m+1) × Fin (n+1) ↦ α^p.1.val * β^p.2.val)

def c (H : ℕ) : ℕ := (H^H).factorial
def N (H : ℕ) : ℕ := (c H)^3
noncomputable def a (α β : ℝ) (H : ℕ) (j : Fin 4) : ℕ :=
  ![1, c H*H, c H*⌊α*H⌋₊, c H*⌊β*H⌋₊] j

/-- The number of generators and the height exponent depend only on the number b
of auxiliary frequencies. The threshold for H may depend on all the fixed data. -/
def Compression (α β : ℝ) : Prop :=
  ∀ b : ℕ, ∃ K : ℕ, 1 ≤ K ∧
    ∀ (D n : ℕ) (M : Fin 4 → Fin n → Fin n → ℤ) (R : Fin 4 → Fin n → Fin b → ℤ),
    (∀ j i, ∑ k, (M j i k).natAbs ≤ D) →
    (∀ j i, ∑ k, (R j i k).natAbs ≤ D) →
    ∀ ε : ℝ, 0 < ε →
    ∀ᶠ H : ℕ in atTop, ∀ (s t : Fin n → UnitAddCircle) (l : Fin b → UnitAddCircle),
    (∀ i, c H • t i = s i) →
    (∀ j i, ‖a α β H j • t i -
        ((∑ k, M j i k • s k) + (∑ k, R j i k • l k))‖ ≤ (D : ℝ) / N H) →
    ∃ θ : Fin K → UnitAddCircle, ∀ i, ∃ w : Fin K → ℤ,
        (∀ j, (w j).natAbs ≤ (D+1)^K) ∧
        ‖s i - ∑ j, w j • θ j‖ ≤ ε / N H

end GreenNeg.Algebra

namespace GreenNeg.Algebra

open Polynomial Set

private lemma avoid_powers {ι : Type} [Countable ι] (n : ι → ℕ) (a : ∀ i, Fin (n i) → ℝ) :
    ∃ x : ℝ, 1 < x ∧ x < 2 ∧ ∀ i, ∑ j, a i j * x^j.val = 0 → ∀ j, a i j = 0 := by
  let p (i : ι) : ℝ[X] := ∑ j, C (a i j) * X^j.val
  let U (i : ι) := {x : ℝ | p i ≠ 0 ∧ (p i).IsRoot x}
  have hu : (⋃ i, U i).Countable := by
    apply Set.countable_iUnion
    intro i
    by_cases hi : p i = 0
    · simp [U,hi]
    exact (Polynomial.finite_setOfPred_isRoot hi).countable.mono fun _ hx ↦ hx.2
  obtain ⟨x,hx,hx1,hx2⟩ := (hu.dense_compl ℝ).exists_between (show (1:ℝ)<2 by norm_num)
  refine ⟨x,hx1,hx2,fun i h j ↦ ?_⟩
  have hp : p i = 0 := by
    by_contra hi
    apply hx
    refine Set.mem_iUnion_of_mem i ⟨hi, ?_⟩
    simp only [Polynomial.IsRoot,p,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
    exact h
  have he := congrArg (fun q : ℝ[X] ↦ q.coeff j.val) hp
  simpa only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Polynomial.coeff_zero] using he

/-- First avoid the roots of rational polynomials in α. With α fixed, avoid the
roots of polynomials in β whose coefficients are rational polynomials in α. -/
theorem exists_goodPair : ∃ α β : ℝ, GoodPair α β := by
  let I := Σ m : ℕ, Fin (m+1) → ℚ
  obtain ⟨α,hα,hα',hA⟩ := avoid_powers (ι := I) (fun i ↦ i.1+1) (fun i j ↦ i.2 j)
  let J := Σ m : ℕ, Σ n : ℕ, Fin (m+1) × Fin (n+1) → ℚ
  obtain ⟨β,hβ,hβ',hB⟩ := avoid_powers (ι := J) (fun i ↦ i.2.1+1)
    (fun i k ↦ ∑ j : Fin (i.1+1), (i.2.2 (j,k) : ℝ) * α^j.val)
  refine ⟨α, β, hα, hα', hβ, hβ', fun m n ↦ Fintype.linearIndependent_iff.mpr ?_⟩
  rintro f hf ⟨j,k⟩
  have hb : ∑ y, (∑ x : Fin (m+1), (f (x,y) : ℝ) * α^x.val) * β^y.val = 0 := by
    rw [Fintype.sum_prod_type_right] at hf
    simpa only [Finset.sum_mul, mul_assoc, Rat.smul_def] using hf
  have ha : ∑ x : Fin (m+1), (f (x,k) : ℝ) * α^x.val = 0 := hB ⟨m,n,f⟩ hb k
  have hzero : (f (j,k) : ℝ) = 0 := hA ⟨m,fun x ↦ f (x,k)⟩ ha j
  exact_mod_cast hzero

theorem GoodPair.lin {α β : ℝ} (hp : GoodPair α β) (x y z : ℤ)
    (heq : (x:ℝ)+y*α+z*β=0) : x=0 ∧ y=0 ∧ z=0 := by
  let f : Fin 2 × Fin 2 → ℚ := fun p ↦
    if p.1 = 0 then (if p.2 = 0 then x else z) else (if p.2 = 0 then y else 0)
  have hsum : ∑ p : Fin 2 × Fin 2, f p • (α^p.1.val * β^p.2.val) = 0 := by
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, f, Rat.smul_def]
    linarith
  have h := Fintype.linearIndependent_iff.mp (hp.2.2.2.2 1 1) f hsum
  exact ⟨by simpa [f] using h (0,0), by simpa [f] using h (1,0),
    by simpa [f] using h (0,1)⟩

end GreenNeg.Algebra

namespace GreenNeg.Algebra

open Filter Topology

/-- Real sequences in the integer parameter H. -/
abbrev Streams := ℕ → ℝ

noncomputable def cSeq : Streams := fun H ↦ c H
noncomputable def nSeq : Streams := fun H ↦ N H
noncomputable def hSeq : Streams := fun H ↦ H
noncomputable def hMul (α : ℝ) : Streams := fun H ↦ ⌊α*H⌋₊

lemma cSeq_one (H : ℕ) : 1 ≤ cSeq H := by
  change (1:ℝ) ≤ (c H : ℝ)
  exact_mod_cast Nat.factorial_pos (H^H)

lemma cSeq_pos (H : ℕ) : 0 < cSeq H := zero_lt_one.trans_le (cSeq_one H)

lemma nSeq_cube : nSeq = cSeq^3 := by
  funext H
  simp [N, nSeq, cSeq]

lemma nSeq_pos (H : ℕ) : 0 < nSeq H := by
  rw [nSeq_cube, Pi.pow_apply]
  exact pow_pos (cSeq_pos H) _

/-- We work on an arbitrary filter of natural numbers tending to infinity. -/
structure Axis where
  l : Filter ℕ
  large : l ≤ atTop

namespace Axis

variable {P : Axis} {u v : Streams}

lemma ge (P : Axis) (k : ℕ) : ∀ᶠ H : ℕ in P.l, k ≤ H :=
  (eventually_ge_atTop k).filter_mono P.large

lemma ge_real (P : Axis) (x : ℝ) : ∀ᶠ H : ℕ in P.l, x ≤ (H:ℝ) := by
  filter_upwards [P.ge ⌈x⌉₊] with H h
  exact (Nat.le_ceil x).trans (Nat.cast_le.mpr h)

lemma c_large (P : Axis) (k : ℕ) : ∀ᶠ H : ℕ in P.l, (H:ℝ)^k < cSeq H := by
  filter_upwards [P.ge (k+1), P.ge 2] with H h hk
  have hl := (Nat.pow_lt_pow_right (a := H) (by omega) (show k < H by omega)).trans_le
    (Nat.self_le_factorial _)
  change (H:ℝ)^k < (c H : ℝ)
  exact_mod_cast hl

def Grows (P : Axis) (u : Streams) : Prop := ∃ k : ℕ, ∀ᶠ H : ℕ in P.l, |u H| ≤ (H:ℝ)^k
def Den (P : Axis) (u : Streams) : Prop :=
  ∃ k : ℕ, ∀ᶠ H : ℕ in P.l, ∃ d m : ℤ, d ≠ 0 ∧ |(d:ℝ)| ≤ (H:ℝ)^k ∧ (d:ℝ) * u H = m
/-- Eventually zero modulo one. The integer may depend on H. -/
def ConstMod (P : Axis) (u : Streams) : Prop :=
  ∀ᶠ H : ℕ in P.l, ∃ m : ℤ, u H = m

lemma Grows.of_const_bound {r : ℝ} (h : ∀ᶠ H : ℕ in P.l, |u H| ≤ r) : P.Grows u := by
  refine ⟨1, ?_⟩
  filter_upwards [h, P.ge_real r] with H hv ht
  rw [pow_one]
  exact hv.trans ht

lemma Grows.const (P : Axis) (r : ℝ) : P.Grows (fun _ ↦ r) :=
  Grows.of_const_bound (r := |r|) (Eventually.of_forall fun _ ↦ le_rfl)

lemma Grows.mono (hv : P.Grows v) (huv : ∀ᶠ H : ℕ in P.l, |u H| ≤ |v H|) :
    P.Grows u := by
  obtain ⟨k,hk⟩ := hv
  exact ⟨k, (huv.and hk).mono fun _ h ↦ h.1.trans h.2⟩

lemma Grows.congr (hu : P.Grows u) (h : u =ᶠ[P.l] v) : P.Grows v :=
  hu.mono (h.mono fun _ he ↦ le_of_eq (congrArg abs he.symm))

lemma Grows.add (hu : P.Grows u) (hv : P.Grows v) : P.Grows (u + v) := by
  obtain ⟨k,hk⟩ := hu
  obtain ⟨d,hd⟩ := hv
  refine ⟨max k d+1, ?_⟩
  filter_upwards [hk,hd,P.ge_real 2] with H hk' hd' hH
  have h1 : (1:ℝ) ≤ H := by linarith
  calc |(u + v) H|
    _ ≤ |u H| + |v H| := abs_add_le _ _
    _ ≤ (H:ℝ)^max k d + (H:ℝ)^max k d := add_le_add
      (hk'.trans (pow_le_pow_right₀ h1 (le_max_left _ _)))
      (hd'.trans (pow_le_pow_right₀ h1 (le_max_right _ _)))
    _ ≤ _ := by
      rw [pow_succ, ← mul_two]
      exact mul_le_mul_of_nonneg_left hH (by positivity)

lemma Grows.mul (hu : P.Grows u) (hv : P.Grows v) : P.Grows (u * v) := by
  obtain ⟨k,hk⟩ := hu
  obtain ⟨d,hd⟩ := hv
  refine ⟨k+d, ?_⟩
  filter_upwards [hk,hd] with H hk' hd'
  rw [Pi.mul_apply, abs_mul, pow_add]
  exact mul_le_mul hk' hd' (abs_nonneg _) (by positivity)

lemma Grows.smul (hu : P.Grows u) (r : ℚ) : P.Grows (r • u) := by
  apply ((Grows.const P (r:ℝ)).mul hu).congr
  exact Eventually.of_forall fun H ↦ by simp [Rat.smul_def]

lemma Den.of_constMod (hu : P.ConstMod u) : P.Den u := by
  refine ⟨0, ?_⟩
  filter_upwards [hu] with H hh
  obtain ⟨m,hm⟩ := hh
  exact ⟨1,m,one_ne_zero,by simp,by simpa using hm⟩

lemma Den.rat (P : Axis) (r : ℚ) : P.Den (fun _ ↦ (r:ℝ)) := by
  refine ⟨1, ?_⟩
  filter_upwards [P.ge r.den] with H h
  refine ⟨r.den,r.num,by exact_mod_cast r.den_ne_zero,?_,?_⟩
  · simpa using (Nat.cast_le.mpr h : (r.den : ℝ) ≤ H)
  · have hn : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    rw [Int.cast_natCast, Rat.cast_def, mul_div_cancel₀ _ hn]

lemma Den.add (hu : P.Den u) (hv : P.Den v) : P.Den (u+v) := by
  obtain ⟨k,hk⟩ := hu
  obtain ⟨d,hd⟩ := hv
  refine ⟨k+d, ?_⟩
  filter_upwards [hk,hd] with H hk' hd'
  obtain ⟨x,m,hx,hx',hm⟩ := hk'
  obtain ⟨y,n,hy,hy',hn⟩ := hd'
  refine ⟨x*y, y*m+x*n, mul_ne_zero hx hy, ?_, ?_⟩
  · rw [Int.cast_mul, abs_mul, pow_add]
    exact mul_le_mul hx' hy' (abs_nonneg _) (by positivity)
  · rw [Pi.add_apply, Int.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_mul, ← hm, ← hn]
    ring

lemma Den.mul (hu : P.Den u) (hv : P.Den v) : P.Den (u*v) := by
  obtain ⟨k,hk⟩ := hu
  obtain ⟨d,hd⟩ := hv
  refine ⟨k+d, ?_⟩
  filter_upwards [hk,hd] with H hk' hd'
  obtain ⟨x,m,hx,hx',hm⟩ := hk'
  obtain ⟨y,n,hy,hy',hn⟩ := hd'
  refine ⟨x*y, m*n, mul_ne_zero hx hy, ?_, ?_⟩
  · rw [Int.cast_mul, abs_mul, pow_add]
    exact mul_le_mul hx' hy' (abs_nonneg _) (by positivity)
  · rw [Pi.mul_apply, Int.cast_mul, Int.cast_mul, ← hm, ← hn]
    ring

lemma Den.smul (hu : P.Den u) (r : ℚ) : P.Den (r • u) := by
  have he : r • u = (fun _ ↦ (r:ℝ)) * u := funext fun H ↦ by simp [Rat.smul_def]
  rw [he]
  exact (Den.rat P r).mul hu

/-- The factorial c eventually clears every polynomially bounded denominator. -/
lemma Den.c_mul (hu : P.Den u) : P.ConstMod (cSeq * u) := by
  obtain ⟨k,hk⟩ := hu
  filter_upwards [hk,P.ge k,P.ge 1] with H hx hH h1
  obtain ⟨x,m,hx,hx',hm⟩ := hx
  have hle : x.natAbs ≤ H^k := by
    have hl : (x.natAbs : ℝ) ≤ (H:ℝ)^k := by rw [Nat.cast_natAbs,Int.cast_abs]; exact hx'
    exact_mod_cast hl
  have hd : x ∣ (c H : ℤ) := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact Nat.dvd_factorial (Int.natAbs_pos.mpr hx) (hle.trans (Nat.pow_le_pow_right h1 hH))
  obtain ⟨e,he⟩ := hd
  refine ⟨e*m,?_⟩
  have hc : cSeq H = (x : ℝ) * e := by
    change (c H : ℝ) = _
    exact_mod_cast he
  rw [Pi.mul_apply, hc, Int.cast_mul, ← hm]
  ring

lemma Den.abs_lower {x : ℝ} {d m : ℤ}
    (hd : (d:ℝ) * x = m) (hd' : d ≠ 0) (hx : x ≠ 0) :
    1 ≤ |(d:ℝ)| * |x| := by
  rw [← abs_mul,hd]
  have hm : m ≠ 0 := by
    exact Int.cast_ne_zero.mp (hd ▸ mul_ne_zero (Int.cast_ne_zero.mpr hd') hx : (m:ℝ) ≠ 0)
  exact_mod_cast Int.one_le_abs hm

lemma Den.inv_grows (hu : P.Den u) : P.Grows u⁻¹ := by
  obtain ⟨k,hk⟩ := hu
  refine ⟨k, ?_⟩
  filter_upwards [hk] with H hh
  obtain ⟨x,m,hx,hx',hm⟩ := hh
  by_cases he : u H = 0
  · rw [Pi.inv_apply, he, inv_zero, abs_zero]
    positivity
  rw [Pi.inv_apply, abs_inv, inv_le_iff_one_le_mul₀ (abs_pos.mpr he)]
  exact (Den.abs_lower hm hx he).trans (mul_le_mul_of_nonneg_right hx' (abs_nonneg _))

lemma Den.inv (hu : P.Den u) (hg : P.Grows u) : P.Den u⁻¹ := by
  obtain ⟨k,hk⟩ := hu
  obtain ⟨d,hd⟩ := hg
  refine ⟨k+d, ?_⟩
  filter_upwards [hk,hd,P.ge_real 1] with H hk' hd' hH
  obtain ⟨x,m,hx,hx',hm⟩ := hk'
  by_cases he : u H = 0
  · exact ⟨1,0,one_ne_zero,by simpa using one_le_pow₀ hH (n := k+d),by simp [he]⟩
  have hm' : (m:ℝ) ≠ 0 := hm ▸ mul_ne_zero (Int.cast_ne_zero.mpr hx) he
  refine ⟨m,x,Int.cast_ne_zero.mp hm', ?_, ?_⟩
  · rw [← hm, abs_mul,pow_add]
    exact mul_le_mul hx' hd' (abs_nonneg _) (by positivity)
  · rw [Pi.inv_apply, ← hm, mul_inv_cancel_right₀ he]

end Axis
end GreenNeg.Algebra

namespace GreenNeg.Algebra

open Filter Topology

lemma ratio_lim {α : ℝ} (hα : 1 < α) :
    Tendsto (hMul α / hSeq) atTop (𝓝 α) := by
  have hl : Tendsto (fun n : ℕ ↦ α - 1/(n:ℝ)) atTop (𝓝 α) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := α)).sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with H hH
    have hn : (0:ℝ)<H := by exact_mod_cast hH
    change α - 1/(H:ℝ) ≤ (⌊α*H⌋₊:ℝ) / H
    rw [le_div_iff₀ hn,sub_mul,div_mul_cancel₀ _ hn.ne']
    linarith [Nat.lt_floor_add_one (α*H)]
  · filter_upwards [eventually_ge_atTop 1] with H hH
    have hn : (0:ℝ)<H := by exact_mod_cast hH
    have hα' : 0 < α := by linarith
    exact (div_le_iff₀ hn).mpr (Nat.floor_le (mul_nonneg hα'.le hn.le))

lemma pow_lim {α β : ℝ} (hα : 1 < α) (hβ : 1 < β)
    {i j k : ℕ} (h : i+j ≤ k) :
    Tendsto (fun H : ℕ ↦ (hMul α H)^i * (hMul β H)^j / (H:ℝ)^k) atTop
      (𝓝 (if i+j = k then α^i * β^j else 0)) := by
  have h1 := ((ratio_lim hα).pow i).mul ((ratio_lim hβ).pow j)
  have h2 : Tendsto (fun H : ℕ ↦ (1/(H:ℝ))^(k-(i+j))) atTop
      (𝓝 ((0:ℝ)^(k-(i+j)))) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow _
  have hf := h1.mul h2
  have hv : α^i*β^j*(0:ℝ)^(k-(i+j)) = (if i+j = k then α^i*β^j else 0) := by
    split
    · rename_i he
      simp [he]
    · rename_i he
      rw [zero_pow (by omega : k - (i+j) ≠ 0), mul_zero]
  rw [hv] at hf
  apply hf.congr'
  refine Eventually.of_forall fun H ↦ ?_
  simp only [Pi.div_apply,hSeq,div_pow,one_pow]
  rw [div_mul_div_comm, div_mul_div_comm,mul_one]
  rw [← pow_add, ← pow_add, Nat.add_sub_of_le h]

abbrev Rect (m n : ℕ) := Fin (m+1) × Fin (n+1)
noncomputable def bivar {m n : ℕ} (q : Rect m n → ℚ) (u v : Streams) : Streams :=
  ∑ p, q p • (u^p.1.val * v^p.2.val)

lemma bivar_apply {m n : ℕ} (q : Rect m n → ℚ) (u v : Streams) (H : ℕ) :
    bivar q u v H = ∑ p, (q p : ℝ) * (u H ^ p.1.val * v H ^ p.2.val) := by
  simp only [bivar, Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, Pi.mul_apply, Rat.smul_def]

variable {α β : ℝ} {m n : ℕ}

lemma GoodPair.arch_ne (hp : GoodPair α β) (q : Rect m n → ℚ)
    (hq : ∃ p, q p ≠ 0) :
    ∃ t : ℝ, t ≠ 0 ∧ Tendsto (bivar q (hMul α / hSeq) (hMul β / hSeq)) atTop (𝓝 t) := by
  refine ⟨∑ p, (q p : ℝ)*(α^p.1.val * β^p.2.val), ?_, ?_⟩
  · intro he
    obtain ⟨p,hp'⟩ := hq
    apply hp'
    exact Fintype.linearIndependent_iff.mp (hp.2.2.2.2 m n) q
      (by simpa only [Rat.smul_def] using he) p
  · rw [show bivar q (hMul α / hSeq) (hMul β / hSeq) =
      fun H ↦ ∑ p, (q p : ℝ)*((hMul α/hSeq) H ^ p.1.val * (hMul β/hSeq) H ^ p.2.val)
      from funext (bivar_apply _ _ _)]
    apply tendsto_finsetSum
    intro p _
    exact tendsto_const_nhds.mul (((ratio_lim hp.1).pow _).mul ((ratio_lim hp.2.2.1).pow _))

/-- Dividing by H to the total degree leaves the leading homogeneous part
evaluated at (α, β) in the limit. Algebraic independence makes it nonzero. -/
lemma GoodPair.far_ne (hp : GoodPair α β) (q : Rect m n → ℚ)
    (hq : ∃ p, q p ≠ 0) :
    ∀ᶠ H : ℕ in atTop, bivar q (hMul α) (hMul β) H ≠ 0 := by
  let S := Finset.univ.filter fun p ↦ q p ≠ 0
  have hs : S.Nonempty := by
    obtain ⟨p,hp'⟩ := hq
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp'⟩⟩
  let deg (p : Rect m n) := p.1.val+p.2.val
  obtain ⟨p,hp',hdeg⟩ := S.exists_max_image deg hs
  let k := deg p
  let g (r : Rect m n) := (q r : ℝ) *
    (if deg r = k then α^r.1.val * β^r.2.val else 0)
  have hg : (∑ r, g r) ≠ 0 := by
    intro he
    let v : Rect m n → ℚ := fun r ↦ if deg r = k then q r else 0
    have hv : ∑ r, v r • (α^r.1.val*β^r.2.val) = 0 := by
      have hv' : ∀ r, v r • (α^r.1.val*β^r.2.val) = g r := by
        intro r
        by_cases hx : deg r = k <;> simp [v,hx,Rat.smul_def,g]
      simpa only [hv'] using he
    have hz := Fintype.linearIndependent_iff.mp (hp.2.2.2.2 m n) v hv p
    exact (Finset.mem_filter.mp hp').2 (by simpa [v,k] using hz)
  have hlim : Tendsto (fun H : ℕ ↦ bivar q (hMul α) (hMul β) H / (H:ℝ)^k)
      atTop (𝓝 (∑ r, g r)) := by
    simp only [bivar_apply, Finset.sum_div]
    apply tendsto_finsetSum
    intro r _
    by_cases hz : q r = 0
    · simp [hz,g]
    have hl : r.1.val+r.2.val ≤ k := hdeg r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
    simp only [mul_div_assoc (q r : ℝ)]
    exact tendsto_const_nhds.mul (pow_lim hp.1 hp.2.2.1 hl)
  filter_upwards [hlim.eventually_ne hg] with H hH
  intro he
  exact hH (by rw [he, zero_div])

end GreenNeg.Algebra

namespace GreenNeg.Algebra

open Filter Topology

noncomputable def Row (α β : ℝ) (H : ℕ) (v : (Fin 4 × Fin 4) × Bool) : ℤ :=
  if v.2 then (a α β H v.1.1 : ℤ) else (c H : ℤ) - ↑(a α β H v.1.1)

private def weight (j : Fin 4) (v : (Fin 4 × Fin 4) × Bool) : ℤ :=
  if v.1.1 = j then (if v.2 then 1 else -1) else 0

private def second (v : (Fin 4 × Fin 4) × Bool) : ℤ := if v.2 then 0 else 1

private lemma count_entry (v : (Fin 4 × Fin 4) × Bool) :
    weight 0 v + weight 1 v + weight 2 v + weight 3 v + 2 * second v = 1 := by
  rcases v with ⟨⟨j,k⟩,t⟩
  fin_cases j <;> cases t <;> norm_num [weight, second, Fin.ext_iff]

private lemma expand_entry (α β : ℝ) (H : ℕ) (v : (Fin 4 × Fin 4) × Bool) :
    Row α β H v = weight 0 v + c H * (weight 1 v * H + weight 2 v * ⌊α*H⌋₊
      + weight 3 v * ⌊β*H⌋₊ + second v) := by
  rcases v with ⟨⟨j,k⟩,t⟩
  fin_cases j <;> cases t <;> norm_num [Row, a, weight, second, Fin.ext_iff] <;> ring

private lemma linear_eventually {α β : ℝ} (hp : GoodPair α β) (x y z u : ℤ) :
    ∀ᶠ H : ℕ in atTop, x * (H:ℤ) + y * ⌊α*H⌋₊ + z * ⌊β*H⌋₊ + u = 0 →
      x=0 ∧ y=0 ∧ z=0 ∧ u=0 := by
  by_cases he : (x:ℝ)+y*α+z*β=0
  · obtain ⟨rfl,rfl,rfl⟩ := hp.lin x y z he
    simp
  have hl : Tendsto (fun H : ℕ ↦
      (x:ℝ)+ y*((hMul α / hSeq) H) + z*((hMul β / hSeq) H) + u/(H:ℝ))
      atTop (𝓝 ((x:ℝ)+y*α+z*β)) := by
    simpa only [add_zero] using
      ((((tendsto_const_nhds (x := (x:ℝ))).add
      (tendsto_const_nhds.mul (ratio_lim hp.1))).add
      (tendsto_const_nhds.mul (ratio_lim hp.2.2.1))).add
      ((tendsto_const_nhds (x := (u:ℝ))).div_atTop tendsto_natCast_atTop_atTop) :
        Tendsto (fun H : ℕ ↦
          (x:ℝ)+ y*((hMul α / hSeq) H) + z*((hMul β / hSeq) H) + u/(H:ℝ))
          atTop (𝓝 ((x:ℝ)+y*α+z*β+0)))
  filter_upwards [hl.eventually_ne he, eventually_ge_atTop 1] with H h hH
  intro h0
  have hH' : (H:ℝ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  have hr : (x:ℝ) * H + y*⌊α*H⌋₊ + z*⌊β*H⌋₊ + u = 0 := by exact_mod_cast h0
  apply (h _).elim
  simp only [Pi.div_apply,hMul,hSeq,← mul_div_assoc]
  calc
    _ = ((x:ℝ) * H + y*⌊α*H⌋₊ + z*⌊β*H⌋₊ + u)/H := by
      rw [add_div, add_div, add_div, mul_div_cancel_right₀ _ hH']
    _ = 0 := by rw [hr,zero_div]

private lemma clean_counts {α β : ℝ} (hp : GoodPair α β) (w x y z u : ℤ)
    (hne : w+x+y+z+2*u ≠ 0) :
    ∀ᶠ H : ℕ in atTop, w + (c H:ℤ) *
      (x * (H:ℤ) + y * ⌊α*H⌋₊ + z * ⌊β*H⌋₊ + u) ≠ 0 := by
  filter_upwards [linear_eventually hp x y z u, eventually_gt_atTop w.natAbs] with H h hH
  have hc : |w| < (c H:ℤ) := by
    have hc' := Nat.self_le_factorial (H^H)
    have hpw : H ≤ H^H := by
      simpa using (Nat.pow_le_pow_right (n := H) (show 0 < H by omega) (show 1 ≤ H by omega))
    have ht : w.natAbs < c H := (hH.trans_le hpw).trans_le hc'
    simpa [Int.natCast_natAbs] using (Int.ofNat_lt.mpr ht)
  intro hzero
  let k := x * (H:ℤ) + y * ⌊α*H⌋₊ + z * ⌊β*H⌋₊ + u
  change w + (c H:ℤ) * k = 0 at hzero
  have hk : k = 0 := by
    by_contra hk
    have hw : |w| = (c H:ℤ) * |k| := by
      have he : w = -(c H:ℤ) * k := by linarith
      rw [he, abs_mul,abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
    nlinarith [Int.one_le_abs hk, Int.natCast_nonneg (c H)]
  obtain ⟨hx,hy,hz,hu⟩ := h hk
  exact hne (by rw [hk,mul_zero] at hzero; omega)

/-- For a fixed subset the sum is w + c(xH + y⌊αH⌋ + z⌊βH⌋ + u).
A zero sum eventually forces all five counts to vanish, though their
combination w+x+y+z+2u equals the subset size. -/
theorem GoodPair.clean {α β : ℝ} (hp : GoodPair α β) :
    ∀ᶠ H : ℕ in atTop, ∀ I : Finset ((Fin 4 × Fin 4) × Bool), I.Nonempty →
      ∑ v ∈ I, Row α β H v ≠ 0 := by
  rw [Filter.eventually_all]
  intro I
  have hcount : (∑ v ∈ I, weight 0 v) + (∑ v ∈ I, weight 1 v) + (∑ v ∈ I, weight 2 v)
      + (∑ v ∈ I, weight 3 v) + 2 * (∑ v ∈ I, second v) = (I.card:ℤ) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, count_entry, Finset.sum_const,
      nsmul_eq_mul,mul_one]
  by_cases hI : I.Nonempty
  · have hn : (I.card:ℤ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hI).ne'
    have hn' := hcount.trans_ne hn
    filter_upwards [clean_counts hp _ _ _ _ _ hn'] with H he
    intro _
    simp only [expand_entry, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    exact he
  · exact Eventually.of_forall fun _ h ↦ (hI h).elim

end GreenNeg.Algebra

/- ## 2. Finite Fourier analysis and the passage to a cyclic group

Write `m = q N`. Frequencies in an interval of length q differ by at most 1/N
after division by m. We colour representatives in [−N,N] by sign and absolute
value, omitting zero. The choice q = 128 c H makes the modular equation lift
to an integer equation and gives the counting bound `GridOK`.
-/

noncomputable section
open Finset Filter
open scoped BigOperators ComplexConjugate
namespace GreenNeg

variable {m : ℕ} [NeZero m]

def FT (f : ZMod m → ℂ) (s : ZMod m) : ℂ :=
  (∑ x : ZMod m, ZMod.stdAddChar (s * x) * f x) / (m : ℂ)

def Near (B : ℕ) (x : ZMod m) : Prop :=
  ∃ z : ℤ, z.natAbs ≤ B ∧ x = (z : ZMod m)

def Short {n : ℕ} (q R : ℕ) (u : Fin n → ZMod m) (t : ZMod m) : Prop :=
  ∃ k : Fin n → ℤ, (∀ i, (k i).natAbs ≤ R) ∧
    ∃ z : ℤ, z.natAbs ≤ q * R ∧ t = (∑ i, (k i) • u i) + (z : ZMod m)

def Heavy (q : ℕ) (η : ℝ) (p : ZMod m → ℝ) (s : ZMod m) : Prop :=
  η < ∑ t : ZMod m, if t.val / q = s.val / q then p t else 0

def Wave (p : ZMod m → ℝ) (x : ZMod m) : ℝ :=
  ∑ s : ZMod m, p s * (ZMod.stdAddChar (s * x)).re

def Weight (L : ℕ) (ψ p : ZMod m → ℝ) (x : ZMod m) : ℝ :=
  ψ x * (1 - (1 - Wave p x) / ((L : ℝ)^2 + 1))^(L^3)

def SqTotal (w : ZMod m → ℝ) : ℝ := ∑ x, (w x)^2

def Energy (w : ZMod m → ℝ) (s : ZMod m) : ℝ :=
  (∑ x : ZMod m, (w x)^2 * ‖1 - ZMod.stdAddChar (s*x)‖^2) / SqTotal w

def Normal (w : ZMod m → ℝ) (E : ZMod m → Prop) (x : ZMod m) : ℂ := by
  classical
  exact if E x then (↑(w x) : ℂ) / ↑(Real.sqrt (SqTotal w / (m:ℝ))) else 0

def Piece (F : ZMod m → ℂ) (P : ZMod m → Prop) : ℝ := by
  classical
  exact ∑ v : ZMod m, if P v then ‖F v‖^2 else 0

def GridOK (q L : ℕ) (a : ZMod m) : Prop := by
  classical
  exact ∀ R : ℕ, R ≤ L^40 → ∀ z z' : ZMod m,
    (Finset.univ.filter (fun t : ZMod m => Near (q*R) (t-z) ∧
      Near (q*R) (a*t-z'))).card ≤ 1024*(R+1)

def Avoid (a : Fin 4 → ZMod m) (c : ZMod m) (E : ZMod m → Prop) : Prop :=
  ∀ x y : Fin 4 → Fin 4 → ZMod m, (∀ j i, E (x j i)) → (∀ j i, E (y j i)) →
    ∑ j : Fin 4, ∑ i : Fin 4, (a j * x j i + (c - a j)* y j i) ≠ 0

end GreenNeg
end

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate Classical
namespace GreenNeg

variable {m : ℕ} [NeZero m]

lemma orthog (x : ZMod m) :
    (∑ s : ZMod m, ZMod.stdAddChar (s*x)) = if x=0 then (m:ℂ) else 0 := by
  simp only [mul_comm _ x]
  split_ifs with h
  · simp only [h, zero_mul, AddChar.map_zero_eq_one, sum_const, card_univ,
      ZMod.card, nsmul_eq_mul, mul_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m h)

lemma char_norm (x : ZMod m) : ‖ZMod.stdAddChar x‖ = 1 := by
  exact Circle.norm_coe _

lemma char_conj (x : ZMod m) : conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

lemma FT_inv (f : ZMod m → ℂ) (x : ZMod m) :
    (∑ s : ZMod m, ZMod.stdAddChar (-(s*x)) * FT f s) = f x := by
  have hm : (m:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  simp only [FT, ← mul_div_assoc, ← sum_div, mul_sum, ← mul_assoc,
    ← AddChar.map_add_eq_mul, ← mul_neg, ← mul_add]
  rw [sum_comm]
  simp only [← sum_mul, orthog]
  have iffzero (y : ZMod m) : -x + y = 0 ↔ y = x := by rw [neg_add_eq_zero, eq_comm]
  simp [iffzero, ite_mul, hm]

lemma FT_inner (f g : ZMod m → ℂ) :
    (∑ s, FT f s * conj (FT g s)) = (∑ x, f x * conj (g x)) / (m:ℂ) := by
  trans ∑ s, (∑ x, (ZMod.stdAddChar (-(s*x)) * FT f s) * conj (g x)) / (m:ℂ)
  · refine sum_congr rfl fun s _ => ?_
    unfold FT
    rw [map_div₀, map_natCast, map_sum, ← mul_div_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [map_mul, char_conj]
    ring
  · rw [← sum_div, sum_comm]
    simp_rw [← sum_mul, FT_inv]

lemma FT_sq (f : ZMod m → ℂ) :
    (∑ s, ‖FT f s‖^2) = (∑ x, ‖f x‖^2) / (m:ℝ) := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.mul_conj, Complex.sq_norm] using FT_inner f f

lemma FT_diff_shift (f : ZMod m → ℂ) (a b : ZMod m) :
    (∑ s, ‖FT f (a+s) - FT f (b+s)‖^2) =
      (∑ x, ‖1 - ZMod.stdAddChar ((a-b)*x)‖^2 * ‖f x‖^2) / (m:ℝ) := by
  let g := fun x => (ZMod.stdAddChar (a*x) - ZMod.stdAddChar (b*x)) * f x
  have he (s : ZMod m) : FT f (a+s) - FT f (b+s) = FT g s := by
    simp only [FT, ← sub_div, ← sum_sub_distrib, add_mul, AddChar.map_add_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp [g]
    ring
  have hgn (x : ZMod m) : ‖g x‖ = ‖1 - ZMod.stdAddChar ((a-b)*x)‖ * ‖f x‖ := by
    dsimp [g]
    rw [norm_mul, norm_sub_rev (ZMod.stdAddChar (a*x))]
    congr 1
    have eq : ZMod.stdAddChar (b*x) - ZMod.stdAddChar (a*x) =
        ZMod.stdAddChar (b*x) * (1 - ZMod.stdAddChar ((a-b)*x)) := by
      rw [mul_sub, mul_one, ← AddChar.map_add_eq_mul, ← add_mul, add_sub_cancel]
    rw [eq, norm_mul, char_norm, one_mul]
  simp_rw [he]
  rw [FT_sq]
  simp_rw [hgn, mul_pow]

lemma normal_sq (w : ZMod m → ℝ) (E : ZMod m → Prop)
    (hw : 0 < SqTotal w) (x : ZMod m) :
    ‖Normal w E x‖^2 = (if E x then (w x)^2 else 0) / (SqTotal w / (m:ℝ)) := by
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  by_cases h : E x
  · simp only [Normal, h, ite_true, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow,
      sq_abs, Real.sq_sqrt (div_pos hw hm).le]
  · simp [Normal, h]

lemma FT_sq_normal (w : ZMod m → ℝ) (E : ZMod m → Prop) (hw : 0 < SqTotal w) :
    (∑ s, ‖FT (Normal w E) s‖^2) = (∑ x, if E x then (w x)^2 else 0) / SqTotal w := by
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [FT_sq]
  simp_rw [normal_sq w E hw]
  rw [← sum_div, div_div_eq_mul_div, mul_div_right_comm, mul_div_cancel_right₀ _ hm.ne']

lemma FT_sq_normal_le (w : ZMod m → ℝ) (E : ZMod m → Prop) (hw : 0 < SqTotal w) :
    (∑ s, ‖FT (Normal w E) s‖^2) ≤ 1 := by
  rw [FT_sq_normal w E hw, div_le_iff₀ hw, one_mul]
  exact Finset.sum_le_sum fun x _ => by split <;> first | exact le_rfl | positivity

lemma FT_diff_normal_le (w : ZMod m → ℝ) (E : ZMod m → Prop) (hw : 0 < SqTotal w)
    (a b:ZMod m) :
    (∑ s, ‖FT (Normal w E) (a+s) - FT (Normal w E) (b+s)‖^2) ≤ Energy w (a-b) := by
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [FT_diff_shift, Energy]
  simp_rw [normal_sq w E hw, ← mul_div_assoc]
  rw [← sum_div, div_div_eq_mul_div, mul_div_right_comm, mul_div_cancel_right₀ _ hm.ne']
  apply div_le_div_of_nonneg_right _ hw.le
  exact Finset.sum_le_sum fun x _ => by
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    split <;> first | exact le_rfl | positivity

end GreenNeg
end

/- ### Counting nearby frequencies and lifting colours to the cyclic group

Two frequencies satisfying the grid conditions differ by a small integer.
Their multiples by A also have small difference, and the modulus is large
enough to compare the two differences in ℤ. This bounds the number of choices.
For colours, use separate copies for positive and negative representatives.
The bound on the entire row sum turns a congruence into an integer equality.
-/

noncomputable section
open Finset
open scoped Classical

namespace GreenNeg

namespace Grid

lemma near_diff {m B : ℕ} {x y z : ZMod m}
    (hx : Near B (x - z)) (hy : Near B (y - z)) :
    Near (2*B) (x - y) := by
  obtain ⟨a, ha, ha'⟩ := hx
  obtain ⟨b, hb, hb'⟩ := hy
  refine ⟨a - b, (Int.natAbs_sub_le _ _).trans (by omega), ?_⟩
  rw [Int.cast_sub, ← ha', ← hb']
  abel

lemma short_diff {m N A q L R : ℕ} (hA : 0 < A) (hq : q = 128*A)
    (hm : m = q*N) (hN : 4*(A+1)*L^40 < N) (hR : R ≤ L^40)
    {x : ZMod m} (hu : Near (2*(q*R)) x) (hv : Near (2*(q*R)) ((A : ZMod m)*x)) :
    Near (256*R) x := by
  obtain ⟨u, hu, hxu⟩ := hu
  obtain ⟨v, hv, hxv⟩ := hv
  have hmod : (((A : ℤ)*u - v : ℤ) : ZMod m) = 0 := by
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ← hxu, ← hxv, sub_self]
  have hsmall : ((A : ℤ)*u - v).natAbs < (m : ℤ).natAbs := by
    rw [Int.natAbs_natCast, hm]
    calc
      _ ≤ ((A : ℤ)*u).natAbs + v.natAbs := Int.natAbs_sub_le _ _
      _ = A*u.natAbs + v.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
      _ ≤ A*(2*(q*R)) + 2*(q*R) := Nat.add_le_add (Nat.mul_le_mul_left A hu) hv
      _ = q*(2*(A+1)*R) := by ring
      _ ≤ q*(4*(A+1)*L^40) := Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)) hR)
      _ < q*N := Nat.mul_lt_mul_of_pos_left hN (by omega)
  have huv := sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod) hsmall)
  refine ⟨u, Nat.le_of_mul_le_mul_left ?_ hA, hxu⟩
  calc
    A*u.natAbs = v.natAbs := by rw [← huv, Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ 2*(q*R) := hv
    _ = A*(256*R) := by rw [hq]; ring

end Grid

/-- Bound the cardinality of an intersection of two modular intervals. -/
theorem grid_lemma {m N A q L : ℕ} [NeZero m] (hA : 0 < A) (hq : q = 128*A)
    (hm : m = q*N) (hN : 4*(A+1)*L^40 < N) :
    GridOK q L (A : ZMod m) := by
  intro R hR z z'
  let T := univ.filter (fun t : ZMod m =>
    Near (q*R) (t-z) ∧ Near (q*R) ((A : ZMod m)*t-z'))
  change T.card ≤ _
  by_cases hT : T.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hT
    obtain ⟨hu₀, hv₀⟩ := (mem_filter.mp ht₀).2
    let S := Icc (-(256*(R : ℤ))) (256*(R : ℤ))
    have hsub : T ⊆ S.image (fun u : ℤ => (u : ZMod m) + t₀) := by
      intro t ht
      obtain ⟨hu, hv⟩ := (mem_filter.mp ht).2
      have hdiff := Grid.near_diff hv hv₀
      rw [← mul_sub] at hdiff
      obtain ⟨u, hub, hue⟩ := Grid.short_diff hA hq hm hN hR
        (Grid.near_diff hu hu₀) hdiff
      exact mem_image.mpr ⟨u, mem_Icc.mpr (by omega), by rw [← hue, sub_add_cancel]⟩
    calc
      _ ≤ (S.image (fun u : ℤ => (u : ZMod m) + t₀)).card := card_le_card hsub
      _ ≤ S.card := card_image_le
      _ ≤ 1024*(R+1) := by rw [Int.card_Icc]; omega
  · simp [not_nonempty_iff_eq_empty.mp hT]

namespace Grid

open GreenNeg.Algebra

lemma a_le {H : ℕ} {α β : ℝ} (hp : GoodPair α β) (hH : 2 ≤ H) (j : Fin 4) :
    a α β H j ≤ 2*c H*H := by
  have hc : 0 < c H := Nat.factorial_pos _
  have ha : ∀ x : ℝ, x < 2 → c H*⌊x*H⌋₊ ≤ 2*c H*H := by
    intro x hx
    have h : ⌊x*H⌋₊ ≤ 2*H := Nat.floor_le_of_le (by
      push_cast
      exact mul_le_mul_of_nonneg_right hx.le (by positivity))
    exact (Nat.mul_le_mul_left _ h).trans_eq (by ring)
  fin_cases j
  · exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · exact Nat.mul_le_mul_right _ (by omega)
  · exact ha α hp.2.1
  · exact ha β hp.2.2.2.1

lemma small_row {m H : ℕ} {α β : ℝ} (hp : GoodPair α β) (hH : 2 ≤ H)
    (hm : m = (128*c H*H)*N H)
    {U : (Fin 4 × Fin 4) × Bool → ℕ} (hU : ∀ i, U i ≤ N H) :
    (∑ i, Row α β H i * (U i : ℤ)).natAbs < (m : ℤ).natAbs := by
  have hc : 0 < c H := Nat.factorial_pos _
  have hN : 0 < N H := pow_pos hc _
  have hc' : c H ≤ 2*c H*H :=
    (Nat.le_mul_of_pos_right _ (show 0 < H by omega)).trans
      (Nat.mul_le_mul_right _ (by omega))
  have hrow (i : (Fin 4 × Fin 4) × Bool) :
      (Row α β H i).natAbs ≤ 2*c H*H := by
    have hi := a_le hp hH i.1.1
    unfold Row
    split <;> omega
  rw [Int.natAbs_natCast, hm]
  calc
    _ ≤ ∑ i, (Row α β H i * (U i : ℤ)).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _i : (Fin 4 × Fin 4) × Bool, 2*c H*H*N H := by
      apply sum_le_sum
      intro i _
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (hrow i) (hU i)
    _ = 32*(2*c H*H*N H) := by simp [Fintype.card_prod]
    _ < 128*c H*H*N H := by
      rw [show 32*(2*c H*H*N H) = 64*c H*H*N H by ring]
      gcongr
      omega

def block {m r : ℕ} (B : ℕ) (col : ℕ → Fin r) (σ : ZMod m)
    (j : Fin r) (x : ZMod m) : Prop :=
  ∃ n : ℕ, 0 < n ∧ n ≤ B ∧ col n = j ∧ x = σ*(n : ZMod m)

lemma avoid_block {m H r : ℕ} {α β : ℝ} (hp : GoodPair α β) (hH : 2 ≤ H)
    (hm : m = (128*c H*H)*N H) (col : ℕ → Fin r)
    (hcol : ¬ ∃ x : ((Fin 4 × Fin 4) × Bool) → ℕ,
      (∀ i, 0 < x i) ∧ (∀ i j, col (x i) = col (x j)) ∧
      ∑ i, Row α β H i * (x i : ℤ) = 0)
    {σ : ZMod m} (hσ : σ = 1 ∨ σ = -1) (k : Fin r) :
    Avoid (fun j => (a α β H j : ZMod m)) (c H : ZMod m) (block (N H) col σ k) := by
  intro x y hx hy hz
  unfold block at hx hy
  choose X hX hX' hXc hx using hx
  choose Y hY hY' hYc hy using hy
  let U : (Fin 4 × Fin 4) × Bool → ℕ := fun i =>
    if i.2 then X i.1.1 i.1.2 else Y i.1.1 i.1.2
  have hpos (i) : 0 < U i := by
    dsimp [U]
    split
    · exact hX _ _
    · exact hY _ _
  have hle (i) : U i ≤ N H := by
    dsimp [U]
    split
    · exact hX' _ _
    · exact hY' _ _
  have hcu (i) : col (U i) = k := by
    dsimp [U]
    split
    · exact hXc _ _
    · exact hYc _ _
  have hmod : σ * ((∑ i, Row α β H i * (U i : ℤ) : ℤ) : ZMod m) = 0 := by
    rw [← hz]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Row, U, ite_true, ite_false,
      Bool.false_eq_true, Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_sub,
      Int.cast_natCast, mul_sum]
    refine sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => ?_))
    rw [hx j i, hy j i]
    ring
  have hcast : ((∑ i, Row α β H i * (U i : ℤ) : ℤ) : ZMod m) = 0 := by
    rcases hσ with rfl | rfl <;> simpa using hmod
  apply hcol
  refine ⟨U, hpos, fun i j => (hcu i).trans (hcu j).symm, ?_⟩
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast) (small_row hp hH hm hle)

end Grid

/-- A solution-free colouring yields two solution-free classes per colour. -/
theorem sign_lift {m H r : ℕ} [NeZero m] {α β : ℝ}
    (hp : Algebra.GoodPair α β) (hH : 2 ≤ H)
    (hm : m = (128*Algebra.c H*H)*Algebra.N H) (col : ℕ → Fin r)
    (hcol : ¬ ∃ x : ((Fin 4 × Fin 4) × Bool) → ℕ,
      (∀ i, 0 < x i) ∧ (∀ i j, col (x i) = col (x j)) ∧
      ∑ i, Algebra.Row α β H i * (x i : ℤ) = 0) :
    ∃ E : Fin (r+r) → ZMod m → Prop,
      (∀ x, Near (Algebra.N H) x → x ≠ 0 → ∃ i, E i x) ∧
      (∀ i, Avoid (fun j => (Algebra.a α β H j : ZMod m)) (Algebra.c H : ZMod m) (E i)) := by
  refine ⟨Fin.append (Grid.block (Algebra.N H) col 1)
    (Grid.block (Algebra.N H) col (-1)), ?_, ?_⟩
  · rintro x ⟨z, hz, rfl⟩ hx
    have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr (by
      intro hz'
      exact hx (by rw [hz', Int.cast_zero]))
    rcases Int.natAbs_eq z with he | he
    · refine ⟨Fin.castAdd r (col z.natAbs), ?_⟩
      rw [Fin.append_left]
      refine ⟨z.natAbs, hpos, hz, rfl, ?_⟩
      rw [one_mul, ← Int.cast_natCast, ← he]
    · refine ⟨Fin.natAdd r (col z.natAbs), ?_⟩
      rw [Fin.append_right]
      refine ⟨z.natAbs, hpos, hz, rfl, ?_⟩
      rw [neg_one_mul, ← Int.cast_natCast, ← Int.cast_neg, ← he]
  · intro i
    induction i using Fin.addCases with
    | left k =>
      rw [Fin.append_left]
      exact Grid.avoid_block hp hH hm col hcol (Or.inl rfl) k
    | right k =>
      rw [Fin.append_right]
      exact Grid.avoid_block hp hH hm col hcol (Or.inr rfl) k

end GreenNeg
end

/- ## 3. A weighted colour class has Fourier mass on short sums

For a probability vector p on the frequencies, form a weight by multiplying
a cutoff by a high power of an affine function of the cosine average `Wave p`.
The proof of `massSpec` approximates this power in mean square by a product.
This leaves only short sums of frequencies from intervals with substantial
p-mass, up to a controlled Fourier tail.
-/

noncomputable section
open Finset Filter
open scoped BigOperators ComplexConjugate Classical
namespace GreenNeg

def MassSpec : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ γ' : ℝ, 0 < γ' ∧
  ∀ᶠ L : ℕ in atTop, ∃ η : ℝ, 0 < η ∧
  ∀ᶠ N : ℕ in atTop, ∀ (m q : ℕ) [NeZero m], m = q*N → 16 ≤ q →
    ∃ ψ : ZMod m → ℝ,
      (∀ x, 0 ≤ ψ x) ∧ (∀ x, ψ x ≤ 1) ∧
      (∀ x, Near (N/4) x → ψ x = 1) ∧ (∀ x, ¬ Near N x → ψ x = 0) ∧
      ∀ (p : ZMod m → ℝ), (∀ s, 0 ≤ p s) → (∑ s, p s) = 1 →
      ∀ (E : ZMod m → Prop), let w := Weight L ψ p
      0 < SqTotal w →
      γ * SqTotal w ≤ (∑ x, if E x then (w x)^2 else 0) →
        ∃ n : ℕ, n ≤ L^4 ∧ ∃ u : Fin n → ZMod m,
          (∀ i, u i = 0 ∨ Heavy q η p (u i)) ∧
          γ' ≤ Piece (FT (Normal w E)) (Short q (L^4) u)

end GreenNeg
end

/- ### Approximating a power by a product of independent factors

Each affine factor lies in [1/2,1] and has relative variance at most
4/(L²+1)². For a product of L³ independent factors, the relative variance
is at most 8/L. Averaging the squared error first over the samples and then
over the spatial variable gives one sample with small total squared error.
-/

noncomputable section
open Finset
namespace GreenNeg.Mass

/-- The linear factors used in the random product. -/
def factor (L : ℕ) (x : ℝ) : ℝ := 1 - (1 - x) / ((L : ℝ)^2+1)

lemma factor_bounds {L : ℕ} (hL : 2 ≤ L) {x : ℝ} (hx : |x| ≤ 1) :
    1 / 2 ≤ factor L x ∧ factor L x ≤ 1 := by
  have hl : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hd : 0 < (L:ℝ)^2+1 := by positivity
  obtain ⟨hx, hx'⟩ := abs_le.mp hx
  unfold factor
  constructor
  · rw [le_sub_comm, div_le_iff₀ hd]
    nlinarith
  · exact sub_le_self _ (div_nonneg (by linarith) hd.le)

lemma weighted_abs {ι : Type*} [Fintype ι] (p a : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1) (ha : ∀ i, |a i| ≤ 1) :
    |∑ i, p i * a i| ≤ 1 := by
  calc
    _ ≤ ∑ i, |p i * a i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, p i := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (hp i)]
      exact mul_le_of_le_one_right (hp i) (ha i)
    _ = 1 := hP

lemma factor_mean {ι : Type*} [Fintype ι] (L : ℕ) (p a : ι → ℝ)
    (hP : ∑ i, p i = 1) :
    ∑ i, p i * factor L (a i) = factor L (∑ i, p i * a i) := by
  simp only [factor, mul_sub, mul_one, ← mul_div_assoc, sum_sub_distrib,
    ← sum_div, hP]

lemma factor_variance {ι : Type*} [Fintype ι] {L : ℕ} (hL : 2 ≤ L)
    (p a : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1)
    (ha : ∀ i, |a i| ≤ 1) :
    ∑ i, p i * factor L (a i)^2 ≤
      (factor L (∑ i, p i * a i))^2 * (1 + 4 / ((L:ℝ)^2 + 1)^2) := by
  let d := (L:ℝ)^2 + 1
  have hd : 0 < d := by unfold d; positivity
  let b := 1 - 1 / d
  let μ := factor L (∑ i, p i * a i)
  have hμ : 1 / 2 ≤ μ := (factor_bounds hL (weighted_abs _ _ hp hP ha)).1
  have hvar : ∑ i, p i * (factor L (a i) - b)^2 ≤ 1 / d^2 := by
    calc
      _ ≤ ∑ i, p i * (1 / d^2) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
        rw [show factor L (a i) - b = a i / d by unfold factor b d; ring,
            div_pow]
        have hsq : (a i)^2 ≤ 1 := by
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (ha i)
        exact div_le_div_of_nonneg_right hsq (sq_nonneg _)
      _ = _ := by rw [← sum_mul, hP, one_mul]
  have hmean : ∑ i, p i * factor L (a i) = μ := factor_mean _ _ _ hP
  simp_rw [sub_sq, mul_add, mul_sub, show ∀ i,
      p i * (2 * factor L (a i) * b) = p i * factor L (a i) * (2*b) by
      intro i; ring] at hvar
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, hmean,
      ← sum_mul, hP] at hvar
  change _ ≤ μ^2 * (1 + 4 / d^2)
  have hscale : 1 / d^2 ≤ μ^2 * (4 / d^2) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
  linarith [sq_nonneg (μ-b)]

lemma pow_close {n : ℕ} {a ε : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hsmall : n * a ≤ 1/2) (hε : 2*n*a ≤ ε) :
    (1 + a)^n ≤ 1 + ε := by
  have hbase : (1 + a)^n * (1 - n*a) ≤ 1 := by
    calc
      _ ≤ (1 + a)^n * (1 + -a)^n := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [mul_neg, sub_eq_add_neg] using
          one_add_mul_le_pow (show -(2:ℝ) ≤ -a by linarith) n
      _ = ((1 + a) * (1 + -a))^n := (mul_pow _ _ _).symm
      _ ≤ 1 := pow_le_one₀ (mul_nonneg (by positivity) (by linarith)) (by nlinarith)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 1 - n*a by linarith)
  calc
    _ ≤ 1 := hbase
    _ ≤ (1 + 2*n*a)*(1 - n*a) := by
      have hb : (0:ℝ) ≤ n * a := by positivity
      linarith [mul_nonneg hb (show (0:ℝ) ≤ 1 - 2*(n*a) by linarith)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)

lemma factor_pow_variance {ι : Type*} [Fintype ι] {L : ℕ} (hL : 8 ≤ L)
    {ε : ℝ} (he : 8 ≤ ε * L) (p a : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hP : ∑ i, p i = 1) (ha : ∀ i, |a i| ≤ 1) :
    (∑ i, p i * factor L (a i)^2)^(L^3) ≤
      (factor L (∑ i, p i * a i)^(L^3))^2 * (1 + ε) := by
  let d := 4 / ((L:ℝ)^2 + 1)^2
  have hl : (8:ℝ) ≤ L := by exact_mod_cast hL
  have lp : 0 < (L:ℝ) := by linarith
  have hde : ((L^3:ℕ):ℝ)*d ≤ 4 / L := by
    unfold d
    push_cast
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) lp).mpr
    nlinarith [sq_nonneg (L:ℝ)]
  have hpow : (1+d)^(L^3) ≤ 1+ε := by
    refine pow_close (by unfold d; positivity) ?_ ?_ ?_
    · unfold d
      rw [div_le_one (by positivity)]
      have : 4 ≤ (L:ℝ)^2 := by nlinarith
      nlinarith
    · exact hde.trans ((div_le_iff₀ lp).mpr (by linarith))
    · have h : 8 / (L:ℝ) ≤ ε := (div_le_iff₀ lp).mpr he
      rw [show (8:ℝ) / L = 2*(4/L) by ring] at h
      linarith
  refine (pow_le_pow_left₀
     (sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _))
     (factor_variance (by omega : 2 ≤ L) p a hp hP ha) (L^3)).trans ?_
  rw [mul_pow, ← pow_mul, mul_comm 2 (L^3), pow_mul]
  exact mul_le_mul_of_nonneg_left hpow (sq_nonneg _)

/-- Weighted pigeonhole principle for a probability vector. -/
lemma weighted_choice {ι : Type*} [Fintype ι] (w f : ι → ℝ) {b : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (hf : ∑ i, w i * f i ≤ b) :
    ∃ i, f i ≤ b := by
  have hwpos : 0 < ∑ i, w i := hw' ▸ zero_lt_one
  obtain ⟨i, hi, hwi⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => hw j)).mp hwpos
  by_contra! he
  have hlt : ∑ i, w i * b < ∑ i, w i * f i :=
    Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (he j).le (hw j))
      ⟨i, hi, mul_lt_mul_of_pos_left (he _) hwi⟩
  rw [← sum_mul, hw', one_mul] at hlt
  exact hlt.not_ge hf

def sampleWeight {ι : Type*} {n : ℕ} (p : ι → ℝ) (σ : Fin n → ι) : ℝ :=
  ∏ i, p (σ i)

lemma sampleWeight_total {ι : Type*} [Fintype ι] (p : ι → ℝ) (hP : ∑ i, p i = 1)
    (n : ℕ) : (∑ σ : Fin n → ι, sampleWeight p σ) = 1 := by
  classical
  simpa [sampleWeight, hP] using (Fintype.sum_pow p n).symm

lemma sampleWeight_eval {ι : Type*} [Fintype ι] (p a : ι → ℝ)
    (n : ℕ) :
    (∑ σ : Fin n → ι, sampleWeight p σ * ∏ i, a (σ i)) = (∑ j, p j * a j)^n := by
  classical
  simpa [sampleWeight, Finset.prod_mul_distrib] using
    (Fintype.sum_pow (fun j => p j * a j) n).symm

lemma sample_mse {ι : Type*} [Fintype ι] (p a : ι → ℝ) (hP : ∑ i, p i = 1)
    (n : ℕ) (ε : ℝ) (H : (∑ j, p j * a j ^ 2)^n ≤ ((∑ j, p j * a j)^n)^2 * (1+ε)) :
    (∑ σ : Fin n → ι, sampleWeight p σ *
      ((∑ j, p j * a j)^n - ∏ i, a (σ i))^2) ≤ ε * ((∑ j, p j * a j)^n)^2 := by
  classical
  let b := (∑ j, p j * a j)^n
  have hs := sampleWeight_eval p (fun j => a j ^ 2) n
  simp_rw [Finset.prod_pow] at hs
  change (∑ σ : Fin n → ι, sampleWeight p σ * (b - ∏ i, a (σ i))^2) ≤ ε * b^2
  simp_rw [sub_sq, mul_add, mul_sub,
    show ∀ σ : Fin n → ι, sampleWeight p σ *
      (2 * b * ∏ i, a (σ i)) = (sampleWeight p σ * ∏ i, a (σ i)) * (2*b)
      by intro σ; ring]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, sampleWeight_total p hP,
      ← sum_mul, sampleWeight_eval, hs]
  unfold b
  linarith

/-- Simultaneous approximation in a weighted quadratic norm. -/
lemma sample_factor {ι κ : Type*} [Fintype ι] [Fintype κ] {L : ℕ} (hL : 8 ≤ L)
    {ε : ℝ} (he : 8 ≤ ε * L) (p : ι → ℝ) (a : ι → κ → ℝ) (ψ : κ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1) (ha : ∀ i x, |a i x| ≤ 1) :
    ∃ σ : Fin (L^3) → ι,
      ∑ x, (ψ x * factor L (∑ i, p i * a i x)^(L^3) -
        ψ x * ∏ i, factor L (a (σ i) x))^2 ≤
      ε * ∑ x, (ψ x * factor L (∑ i, p i * a i x)^(L^3))^2 := by
  classical
  let n := L^3
  let b (x : κ) := factor L (∑ i, p i * a i x)^n
  let Y (σ : Fin n → ι) (x : κ) := ∏ i, factor L (a (σ i) x)
  have H (x : κ) :
      ∑ σ : Fin n → ι, sampleWeight p σ * (b x - Y σ x)^2 ≤ ε * (b x)^2 := by
    have h := factor_pow_variance hL he p (fun i => a i x) hp hP (fun i => ha i x)
    unfold b Y
    rw [← factor_mean _ p (fun i => a i x) hP]
    apply sample_mse p (fun i => factor L (a i x)) hP n ε
    rw [factor_mean _ p (fun i => a i x) hP]
    exact h
  refine weighted_choice (sampleWeight p) _
    (fun σ => prod_nonneg fun i _ => hp (σ i)) (sampleWeight_total p hP n) ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  change ∑ σ : Fin n → ι, sampleWeight p σ * (ψ x * b x - ψ x * Y σ x)^2 ≤
    ε * (ψ x * b x)^2
  simp_rw [← mul_sub, mul_pow, mul_left_comm (sampleWeight p _) ((ψ x)^2),
     ← mul_sum]
  rw [mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left (H x) (sq_nonneg _)

end GreenNeg.Mass
end

/- ### A lower bound on the squared norm of the weight

On the central interval the cutoff is one. Each of the L³ factors is
at least 1/2, giving a lower bound uniform in the probability vector.
-/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate Classical
namespace GreenNeg.Mass

variable {m : ℕ} [NeZero m]

lemma wave_abs (p : ZMod m → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1)
    (x : ZMod m) : |Wave p x| ≤ 1 :=
  weighted_abs p (fun s => (ZMod.stdAddChar (s*x)).re) hp hP
    fun _ => (Complex.abs_re_le_norm _).trans (char_norm _).le

lemma plateau_total {N : ℕ} (hNm : N ≤ m)
    (ψ : ZMod m → ℝ) (he : ∀ x, Near (N/4) x → ψ x = 1) :
    (N:ℝ)/4 ≤ SqTotal ψ := by
  let I := range (N/4+1)
  have hm := NeZero.pos m
  have hval (j : ℕ) (hj : j ∈ I) : (j:ZMod m).val = j := by
    unfold I at hj
    rw [mem_range] at hj
    exact ZMod.val_natCast_of_lt (by omega)
  have hinj : Set.InjOn (fun j : ℕ => (j:ZMod m)) I := by
    intro j hj k hk heq
    exact (hval j hj).symm.trans ((congrArg ZMod.val heq).trans (hval k hk))
  calc
    _ ≤ (↑(N/4+1:ℕ):ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (show N ≤ (N/4+1) * 4 by omega)
    _ = ∑ j ∈ I, ψ (j:ZMod m)^2 := by
      have ht (j : ℕ) (hj : j ∈ I) : ψ (j:ZMod m)^2 = 1 := by
        rw [he _ ⟨j, by rw [Int.natAbs_natCast]; exact Nat.le_of_lt_succ (mem_range.mp hj),
                    Int.cast_natCast _ |>.symm⟩]
        simp
      rw [sum_congr rfl ht, sum_const, nsmul_eq_mul, mul_one]
      simp [I]
    _ = ∑ x ∈ I.image (fun j : ℕ => (j:ZMod m)), ψ x^2 := (sum_image (f:=fun x => ψ x^2) hinj).symm
    _ ≤ SqTotal ψ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg _

lemma weight_dom {L : ℕ} (hL : 2 ≤ L) (ψ p : ZMod m → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1) :
    (1/4:ℝ)^(L^3) * SqTotal ψ ≤ SqTotal (Weight L ψ p) := by
  rw [SqTotal, mul_sum, SqTotal]
  apply sum_le_sum
  intro x _
  change (1/4:ℝ)^(L^3) * ψ x^2 ≤ (ψ x * factor L (Wave p x)^(L^3))^2
  rw [mul_pow, mul_comm, ← pow_mul, mul_comm (L^3) 2, pow_mul]
  refine mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) ?_ _) (sq_nonneg _)
  nlinarith [(factor_bounds hL (wave_abs p hp hP x)).1]

lemma weight_lower {N L : ℕ} (hL : 2 ≤ L) (hNm : N ≤ m)
    (ψ p : ZMod m → ℝ) (he : ∀ x, Near (N/4) x → ψ x = 1)
    (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1) :
    (1/4:ℝ)^(L^3) * ((N:ℝ)/4) ≤ SqTotal (Weight L ψ p) :=
  (mul_le_mul_of_nonneg_left (plateau_total hNm ψ he) (by positivity)).trans
    (weight_dom hL ψ p hp hP)

lemma weight_bounds {L : ℕ} (hL : 2 ≤ L) (ψ p : ZMod m → ℝ)
    (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∀ x, ψ x ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1) (x : ZMod m) :
    0 ≤ Weight L ψ p x ∧ Weight L ψ p x ≤ 1 := by
  change 0 ≤ ψ x * factor L (Wave p x)^(L^3) ∧
    ψ x * factor L (Wave p x)^(L^3) ≤ 1
  obtain ⟨ha,hb⟩ := factor_bounds hL (wave_abs p hp hP x)
  have h0 : 0 ≤ factor L (Wave p x) := by linarith
  exact ⟨mul_nonneg (hψ0 x) (pow_nonneg h0 _),
    (mul_le_of_le_one_right (hψ0 x) (pow_le_one₀ h0 hb)).trans (hψ1 x)⟩

end GreenNeg.Mass
end

/- ### Character sums and the partition of frequencies into intervals of length q

For m = qN, frequencies at distance greater than qB from zero give character
sums of norm at most N/B. A ball of radius qB meets at most 2B+1 bins,
so the probability from bins of mass at most η in that ball is at most (2B+1)η.
-/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate Classical
namespace GreenNeg.Mass

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
lemma not_near_neg {B : ℕ} {s : ZMod m} (h : ¬Near B s) : ¬Near B (-s) := by
  rintro ⟨z, hz, he⟩
  apply h
  exact ⟨-z, by simpa using hz, by rw [Int.cast_neg, ← he, neg_neg]⟩

lemma stdAddChar_lower {s : ZMod m} (hs : 2*s.val ≤ m) :
    4 * (s.val : ℝ) / m ≤ ‖ZMod.stdAddChar s - 1‖ := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  let x := Real.pi * (s.val : ℝ) / m
  have hx : x ≤ Real.pi / 2 := by
    unfold x
    rw [div_le_div_iff₀ hm (by norm_num), mul_assoc, mul_comm (s.val:ℝ)]
    apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
    exact_mod_cast hs
  have hx0 : 0 ≤ x := by unfold x; positivity
  have hcos : (ZMod.stdAddChar s).re = Real.cos (2*x) := by
    have hcoe : ((s.val:ℤ) : ZMod m) = s := by simp
    rw [← hcoe, ZMod.stdAddChar_coe, ← Complex.exp_ofReal_mul_I_re]
    unfold x
    push_cast
    ring_nf
  have hsin := Real.mul_le_sin hx0 hx
  have hsx : 4 * (s.val : ℝ) / m ≤ 2 * Real.sin x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsin (by norm_num : (0:ℝ) ≤ 2))
    unfold x
    have hp := Real.pi_pos
    field_simp
    nlinarith
  refine hsx.trans ?_
  refine (sq_le_sq₀ (by linarith [show 0 ≤ 4 * (s.val:ℝ) / m by positivity])
      (norm_nonneg _)).mp ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one,
      map_one, mul_one, Complex.normSq_eq_norm_sq, char_norm, hcos]
  linarith [Real.sin_sq_eq_half_sub x]

lemma char_far {N q B : ℕ} (hm : m = q*N)
    {s : ZMod m} (hs : ¬Near (q*B) s) :
    2 * (B:ℝ) / N ≤ ‖ZMod.stdAddChar s - 1‖ := by
  have hn : 0 < N := Nat.pos_of_ne_zero fun h => (NeZero.ne m) (by simp [hm, h])
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => (NeZero.ne m) (by simp [hm, h])
  have aux (t : ZMod m) (ht : ¬Near (q*B) t) (hle : 2*t.val ≤ m) :
      2 * (B:ℝ) / N ≤ ‖ZMod.stdAddChar t - 1‖ := by
    have hfar : q*B ≤ t.val := le_of_not_gt fun h =>
      ht ⟨(t.val:ℤ), by rw [Int.natAbs_natCast]; exact h.le, by simp⟩
    refine le_trans ?_ (stdAddChar_lower hle)
    rw [show (m:ℝ) = q*(N:ℝ) by exact_mod_cast hm]
    have hfar' : (q:ℝ)*B ≤ t.val := by exact_mod_cast hfar
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : 2 * ((q:ℝ)*B) ≤ 4 * (t.val:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) t.val]
    convert mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) N) using 1
    ring
  by_cases h : 2*s.val ≤ m
  · exact aux _ hs h
  · have hn' : 2*(-s).val ≤ m := by rw [ZMod.neg_val]; split <;> omega
    have hh := aux _ (not_near_neg hs) hn'
    rwa [← char_conj, ← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj] at hh

def charSum (D : ℕ) (s : ZMod m) : ℂ :=
  ∑ j ∈ range D, ZMod.stdAddChar (s*(j:ZMod m))

lemma charSum_bound (D : ℕ) (s : ZMod m) :
    ‖charSum D s‖ ≤ (D:ℝ) := by
  unfold charSum
  refine (norm_sum_le _ _).trans ?_
  simp

lemma charSum_far {N q B : ℕ} (hm : m = q*N) (hB : 0 < B) (D : ℕ)
    {s : ZMod m} (hs : ¬Near (q*B) s) :
    ‖charSum D s‖ ≤ (N:ℝ) / B := by
  have hn : 0 < N := Nat.pos_of_ne_zero fun h => (NeZero.ne m) (by simp [hm, h])
  have h := char_far hm hs
  have hh : charSum D s * (ZMod.stdAddChar s - 1) = ZMod.stdAddChar s ^ D - 1 := by
    unfold charSum
    simp_rw [mul_comm s, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
    exact geom_sum_mul _ _
  have hmul : ‖charSum D s‖ * (2 * (B:ℝ) / N) ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left h (norm_nonneg (charSum D s))).trans ?_
    rw [← norm_mul, hh]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_pow, char_norm, one_pow]
    norm_num
  rw [le_div_iff₀ (by positivity)]
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hmul
  linarith

/-- Only this many bins can meet a short interval, including across the seam. -/
lemma bins_near {N q B : ℕ} (hm : m = q*N) (s : ZMod m) :
    ∃ I : Finset ℕ, I.card ≤ 2*B+1 ∧
      ∀ t : ZMod m, Near (q*B) (s-t) → t.val/q ∈ I := by
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => (NeZero.ne m) (by simp [hm, h])
  have hq' : 0 < (q:ℤ) := by exact_mod_cast hq
  let U := Finset.Icc (-(B:ℤ)) B
  let f : ℤ → ℕ := fun d => (((s.val:ℤ) / q + d) % N).toNat
  refine ⟨U.image f, card_image_le.trans ?_, ?_⟩
  · unfold U
    rw [Int.card_Icc]
    omega
  intro t ht
  obtain ⟨z, hz, he⟩ := ht
  have hz' : -(q:ℤ) * B ≤ z ∧ z ≤ (q:ℤ) * B := by
    rw [neg_mul, ← Nat.cast_mul]
    omega
  have hcast : (((s.val:ℤ) - z : ℤ) : ZMod m) = ((t.val:ℤ) : ZMod m) := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, ← he, sub_sub_cancel]
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mp hcast
  let d : ℤ := ((s.val:ℤ)-z) / q - (s.val:ℤ) / q
  refine mem_image.mpr ⟨d, mem_Icc.mpr ⟨?_,?_⟩, ?_⟩
  · have h := Int.ediv_le_ediv hq'
      (sub_le_sub_left hz'.2 (s.val:ℤ))
    rw [Int.sub_mul_ediv_left _ _ hq'.ne'] at h
    dsimp [d]
    omega
  · have hs : (s.val:ℤ)-z ≤ (s.val:ℤ) + (q:ℤ)*B := by linarith [hz'.1]
    have h := Int.ediv_le_ediv hq' hs
    rw [Int.add_mul_ediv_left _ _ hq'.ne'] at h
    dsimp [d]
    omega
  · have hlt : t.val/q < N := (Nat.div_lt_iff_lt_mul hq).mpr (by
      rw [mul_comm, ← hm]; exact t.val_lt)
    have ht' : (t.val:ℤ) = ((s.val:ℤ)-z) + (q:ℤ)*(N*k) := by
      rw [show (m:ℤ) = (q:ℤ)*N by exact_mod_cast hm] at hk
      linarith
    have hbin : ((t.val/q:ℕ):ℤ) = (s.val:ℤ)/q + d + (N:ℤ)*k := by
      rw [Int.natCast_ediv, ht', Int.add_mul_ediv_left _ _ hq'.ne']
      unfold d
      omega
    have hmod := congrArg (fun x : ℤ => x % N) hbin
    change ((t.val/q:ℕ):ℤ) % (N:ℤ) = ((s.val:ℤ)/q + d + N*k) % N at hmod
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt
        (show (0:ℤ) ≤ ((t.val/q:ℕ):ℤ) by positivity) (by exact_mod_cast hlt)] at hmod
    dsimp [f]
    rw [← hmod, Int.toNat_natCast]

def light (q : ℕ) (η : ℝ) (p : ZMod m → ℝ) (s : ZMod m) : ℝ :=
   if Heavy q η p s then 0 else p s

lemma near_mass {N q B : ℕ} (hm : m = q*N) {η : ℝ} (he : 0 ≤ η)
    (p : ZMod m → ℝ) (hp : ∀ i, 0 ≤ p i) (s : ZMod m) :
    (∑ t : ZMod m, if Near (q*B) (s-t) then light q η p t else 0)
        ≤ (2*(B:ℝ)+1)*η := by
  obtain ⟨I, hi, hcov⟩ := bins_near (B:=B) hm s
  have hn (t) : 0 ≤ light q η p t := by unfold light; split <;> simp [hp]
  calc
    _ ≤ ∑ t : ZMod m, ∑ j ∈ I, if t.val/q=j then light q η p t else 0 := by
      refine sum_le_sum fun t _ => ?_
      by_cases ht : Near (q*B) (s-t)
      · simp [ht, hcov t ht]
      · rw [ite_eq_right ht]
        exact sum_nonneg fun j _ => by split <;> simp [hn]
    _ = ∑ j ∈ I, ∑ t : ZMod m, if t.val/q=j then light q η p t else 0 := sum_comm
    _ ≤ ∑ j ∈ I, η := by
      refine sum_le_sum fun j _ => ?_
      by_cases hj : η < ∑ t : ZMod m, if t.val/q=j then p t else 0
      · have ht (t : ZMod m) (h : t.val/q=j) : Heavy q η p t := by
          unfold Heavy; rwa [h]
        have hz (t : ZMod m) : (if t.val/q=j then light q η p t else 0) = 0 := by
          split
          · rename_i h
            simp [light, ht t h]
          · rfl
        simpa only [hz, sum_const_zero] using he
      · refine le_trans ?_ (le_of_not_gt hj)
        refine sum_le_sum fun t _ => ?_
        unfold light
        split_ifs <;> first | exact le_rfl | exact hp _
    _ ≤ (2*(B:ℝ)+1)*η := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ he
      exact_mod_cast hi

end GreenNeg.Mass
end

/- ### Discarding frequencies in bins of small mass

Expanding the squared norm of the character sum on the spatial interval
gives a double sum over frequencies. Nearby pairs are controlled by the
bin masses, and distant pairs by cancellation in the character sum.
-/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate Classical
namespace GreenNeg.Mass

variable {m : ℕ} [NeZero m]

/-- The integer interval [-N,N] covers Near N, whether or not it wraps. -/
lemma interval_cover (N : ℕ) (g : ZMod m → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ x : ZMod m, (if Near N x then g x else 0) ≤
      ∑ j ∈ range (2*N+1), g ((j:ZMod m) + -(N:ZMod m)) := by
  let v := fun j : ℕ => (j:ZMod m) + -(N:ZMod m)
  trans ∑ x : ZMod m, ∑ j ∈ range (2*N+1), if x = v j then g x else 0
  · refine sum_le_sum fun x _ => ?_
    have hnn (j : ℕ) (_ : j ∈ range (2*N+1)) :
        0 ≤ if x = v j then g x else 0 := by split <;> simp [hg]
    split
    · rename_i hx
      obtain ⟨z,hz,hx⟩ := hx
      let j := (z+(N:ℤ)).toNat
      have hj : j ∈ range (2*N+1) := mem_range.mpr (by dsimp [j]; omega)
      have hcast : ((j:ℤ) : ZMod m) = (z:ZMod m) + (N:ZMod m) := by
        unfold j
        rw [Int.toNat_of_nonneg (by omega), Int.cast_add, Int.cast_natCast]
      rw [Int.cast_natCast] at hcast
      have hxe : x = v j := by dsimp [v]; rw [hcast, add_neg_cancel_right, hx]
      have hs := single_le_sum hnn hj
      rwa [ite_eq_left hxe] at hs
    · exact sum_nonneg hnn
  · rw [sum_comm]
    simp [v]

def cWave (p : ZMod m → ℝ) (x : ZMod m) : ℂ :=
  ∑ s : ZMod m, (p s:ℂ) * ZMod.stdAddChar (s*x)

lemma wave_sq_bound (p : ZMod m → ℝ) (x : ZMod m) :
    Wave p x ^ 2 ≤ ‖cWave p x‖^2 := by
  have he : Wave p x = (cWave p x).re := by simp [Wave, cWave]
  rw [he, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _

lemma cWave_sq (p : ZMod m → ℝ) (x : ZMod m) :
    (↑(‖cWave p x‖^2):ℂ) = ∑ s, ∑ t, (p s:ℂ)*(p t:ℂ)*ZMod.stdAddChar ((s-t)*x) := by
  rw [Complex.sq_norm, ← Complex.mul_conj]
  unfold cWave
  rw [map_sum, sum_mul_sum]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  rw [map_mul (starRingEnd ℂ), char_conj, Complex.conj_ofReal, sub_mul, sub_eq_add_neg,
      AddChar.map_add_eq_mul]
  ring

lemma cWave_interval (p : ZMod m → ℝ) (D : ℕ) (y : ZMod m) :
    (↑(∑ j ∈ range D, ‖cWave p ((j:ZMod m) + y)‖^2):ℂ) =
       ∑ s, ∑ t, (p s:ℂ)*(p t:ℂ)*ZMod.stdAddChar ((s-t)*y) * charSum D (s-t) := by
  rw [Complex.ofReal_sum]
  simp_rw [cWave_sq]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  unfold charSum
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_add, AddChar.map_add_eq_mul]
  ring

lemma wave_interval (p : ZMod m → ℝ) (hp : ∀ i, 0 ≤ p i) (N : ℕ) :
    ∑ x : ZMod m, (if Near N x then Wave p x ^ 2 else 0) ≤
       ∑ s, p s * ∑ t, p t * ‖charSum (2*N+1) (s-t)‖ := by
  let D := 2*N+1
  let y : ZMod m := -(N:ZMod m)
  refine (interval_cover N _ (fun x => sq_nonneg _)).trans ?_
  calc
    _ ≤ ∑ j ∈ range D, ‖cWave p ((j:ZMod m) + y)‖^2 :=
      sum_le_sum fun j _ => wave_sq_bound p _
    _ = ‖(↑(∑ j ∈ range D, ‖cWave p ((j:ZMod m) + y)‖^2):ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    _ ≤ _ := by
      rw [cWave_interval]
      refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
      rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
      rw [norm_mul, norm_mul, norm_mul, char_norm, mul_one, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (hp _), abs_of_nonneg (hp _), mul_assoc]

lemma light_nonneg {q : ℕ} {η : ℝ} {p : ZMod m → ℝ} (hp : ∀ i, 0 ≤ p i) (s) :
    0 ≤ light q η p s := by unfold light; split <;> simp [hp]

lemma light_sum_le {q : ℕ} {η : ℝ} {p : ZMod m → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hP : ∑ i, p i = 1) : ∑ s, light q η p s ≤ 1 := by
  refine le_trans ?_ hP.le
  apply sum_le_sum
  intro i _
  unfold light
  split <;> simp [hp]

lemma light_char_bound {N q B : ℕ} (hm : m=q*N) (hB : 0 < B) {η : ℝ} (he : 0 ≤ η)
    (p : ZMod m → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1)
    (s : ZMod m) :
    ∑ t, light q η p t * ‖charSum (2*N+1) (s-t)‖ ≤
      (N:ℝ) * (3 * ((2*(B:ℝ)+1)*η) + 1 / B) := by
  have hn : 1 ≤ N := Nat.pos_of_ne_zero fun h => (NeZero.ne m) (by simp [hm, h])
  calc
    _ ≤ ∑ t : ZMod m,
        (3*(N:ℝ) * (if Near (q*B) (s-t) then light q η p t else 0)
        + ((N:ℝ)/B) * light q η p t) := by
      refine sum_le_sum fun t _ => ?_
      have hlt := light_nonneg (q:=q) (η:=η) hp t
      rw [mul_comm]
      split
      · refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ?_ hlt) (by positivity)
        refine (charSum_bound _ _).trans ?_
        have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
        push_cast
        linarith
      · rename_i ht
        rw [mul_zero, zero_add]
        exact mul_le_mul_of_nonneg_right (charSum_far hm hB _ ht) hlt
    _ ≤ 3 * (N:ℝ) * ((2*(B:ℝ)+1)*η) + ((N:ℝ)/B)*1 := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (near_mass hm he p hp s) (by positivity))
        (mul_le_mul_of_nonneg_left (light_sum_le hp hP) (by positivity))
    _ = _ := by ring

/-- We may discard bins of sufficiently small probability. The width threshold
    and mass threshold depend only on the requested error. -/
lemma light_small {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (m N q : ℕ) [NeZero m], m = q*N →
      ∀ p : ZMod m → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        ∑ x : ZMod m, (if Near N x then Wave (light q η p) x ^ 2 else 0) ≤
          (N:ℝ) * ξ := by
  obtain ⟨B,hB⟩ := exists_nat_gt (2/ξ)
  have bp : 0 < (B:ℝ) := lt_trans (by positivity) hB
  have hb : 0 < B := by exact_mod_cast bp
  let η := ξ / (6*(2*(B:ℝ)+1))
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η, hη, ?_⟩
  intro m N q inst hm p hp hP
  have hsmall : 3 * ((2*(B:ℝ)+1)*η) + 1 / B ≤ ξ := by
    have hh : 3 * ((2*(B:ℝ)+1)*η) = ξ/2 := by unfold η; field_simp; norm_num
    have hhh : 1 / (B:ℝ) ≤ ξ / 2 := by
      rw [div_le_div_iff₀ bp (by norm_num)]
      linarith [(div_lt_iff₀ hξ).mp hB]
    linarith
  refine (wave_interval _ (light_nonneg hp) N).trans ?_
  have hp' : (∑ s, light q η p s) ≤ 1 := light_sum_le hp hP
  calc
    _ ≤ ∑ s, light q η p s * ((N:ℝ)*ξ) := by
      refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (light_nonneg hp _)
      exact (light_char_bound hm hb hη.le p hp hP s).trans
        (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg _))
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (by positivity) hp'

end GreenNeg.Mass
end

/- ### An interval cutoff with a small Fourier tail

Start with the indicator of the interval of radius N/2 and average it
over a short interval L³ times. The total shift is at most N/4. Outside
the frequency interval of radius qL⁴, each averaging step multiplies the
Fourier coefficients by a number of norm at most 1/4.
-/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate Classical
namespace GreenNeg.Mass

variable {m : ℕ} [NeZero m]

def av {m : ℕ} (D : ℕ) (f : ZMod m → ℝ) (x : ZMod m) : ℝ :=
  (∑ j ∈ range D, f (x + (j:ZMod m))) / D

def smooth {m : ℕ} (N D : ℕ) : ℕ → ZMod m → ℝ
  | 0 => fun x => if Near (N/2) x then 1 else 0
  | k+1 => av D (smooth N D k)

omit [NeZero m] in
lemma smooth_bounds {D : ℕ} (hD : 0 < D) (N k : ℕ) (x : ZMod m) :
    0 ≤ smooth N D k x ∧ smooth N D k x ≤ 1 := by
  induction k generalizing x with
  | zero => simp only [smooth]; split <;> simp
  | succ k ih =>
    rw [smooth, av]
    constructor
    · exact div_nonneg (sum_nonneg fun j _ => (ih _).1) (Nat.cast_nonneg _)
    · rw [div_le_one (by positivity)]
      refine (sum_le_sum fun j _ => (ih _).2).trans ?_
      simp

omit [NeZero m] in
lemma smooth_in {D : ℕ} (hD : 0 < D) (N k : ℕ) (x : ZMod m)
    (h : ∃ z : ℤ, z.natAbs + k*D ≤ N/2 ∧ x = z) :
    smooth N D k x = 1 := by
  induction k generalizing x with
  | zero =>
    simp only [smooth, ite_eq_left_iff]
    have hx : Near (N/2) x := by
      simpa only [Near, zero_mul, add_zero] using h
    simp [hx]
  | succ k ih =>
    obtain ⟨z,hz,rfl⟩ := h
    rw [smooth, av]
    have hh (j : ℕ) (hj : j ∈ range D) :
        smooth N D k ((z:ZMod m) + (j:ZMod m)) = 1 := by
      apply ih
      refine ⟨z+j, ?_, by simp⟩
      rw [Nat.succ_mul] at hz
      rw [mem_range] at hj
      omega
    rw [sum_congr rfl hh, sum_const, card_range, nsmul_eq_mul, mul_one,
        div_self (by positivity)]

omit [NeZero m] in
lemma smooth_out (N D k : ℕ) (x : ZMod m)
    (h : ¬ Near (N/2+k*D) x) :
    smooth N D k x = 0 := by
  induction k generalizing x with
  | zero => simpa [smooth] using (show ¬ Near (N/2) x by simpa using h)
  | succ k ih =>
    rw [smooth, av]
    suffices (∑ j ∈ range D, smooth N D k (x+(j:ZMod m))) = 0 by
      rw [this, zero_div]
    refine sum_eq_zero fun j hj => ih _ ?_
    rintro ⟨z,hz,hx⟩
    apply h
    refine ⟨z-j, ?_, ?_⟩
    · rw [Nat.succ_mul]
      rw [mem_range] at hj
      omega
    · rw [Int.cast_sub, Int.cast_natCast, ← hx, add_sub_cancel_right]

lemma ft_translate (f : ZMod m → ℝ) (s y : ZMod m) :
    (∑ x : ZMod m, ZMod.stdAddChar (s*x)*(f (x+y):ℂ)) =
    ZMod.stdAddChar (-(s*y)) * ∑ x : ZMod m, ZMod.stdAddChar (s*x)*(f x:ℂ) := by
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight y) _ _ fun x => ?_
  change _ = ZMod.stdAddChar (-(s*y)) *
      (ZMod.stdAddChar (s*(x+y)) * (f (x+y):ℂ))
  rw [← mul_assoc, ← AddChar.map_add_eq_mul, mul_add, add_comm (s*x), neg_add_cancel_left]

lemma ft_av (D : ℕ) (f : ZMod m → ℝ) (s : ZMod m) :
    FT (fun x => (av D f x:ℂ)) s =
      (charSum D (-s) / (D:ℂ)) * FT (fun x => (f x:ℂ)) s := by
  unfold FT av
  conv_lhs =>
    simp only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum,
      ← mul_div_assoc, mul_sum]
  rw [← sum_div, sum_comm]
  simp_rw [ft_translate, ← sum_mul]
  unfold charSum
  simp_rw [neg_mul]
  ring

lemma ft_smooth (N D k : ℕ) (s : ZMod m) :
    FT (fun x => (smooth N D k x:ℂ)) s =
      (charSum D (-s) / (D:ℂ))^k * FT (fun x => (smooth N D 0 x:ℂ)) s := by
  induction k with
  | zero => simp
  | succ k ih =>
    change FT (fun x => (av D (smooth N D k) x:ℂ)) s = _
    rw [ft_av, ih, pow_succ', mul_assoc]

def rawFT (f : ZMod m → ℝ) : ZMod m → ℂ :=
  FT (fun x => (f x:ℂ))

lemma rawFT_sq (f : ZMod m → ℝ) :
    ∑ v, ‖rawFT f v‖^2 = SqTotal f / (m:ℝ) := by
  unfold rawFT
  rw [FT_sq]
  simp [Complex.norm_real, SqTotal]

def tail (f : ZMod m → ℝ) (C : ZMod m → Prop) : ℝ :=
  ∑ v, if C v then 0 else ‖rawFT f v‖^2

lemma smooth_step {q N L D : ℕ} (hm : m=q*N) (hL : 32 ≤ L) (hN : N ≤ 8*L^3*D)
    (hD : 0 < D) (s : ZMod m) (hs : ¬Near (q*L^4) s) :
    ‖charSum D (-s) / (D:ℂ)‖ ≤ 1/4 := by
  have hl : 0 < L := by omega
  have hb := charSum_far hm (B:=L^4) (by positivity) D (not_near_neg hs)
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  refine hb.trans ?_
  rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div,
      le_div_iff₀ (by norm_num), one_mul]
  have hnat : N * 4 ≤ D * L^4 := by
    calc
      _ ≤ 8*L^3*D*4 := Nat.mul_le_mul_right _ hN
      _ = D*L^3*32 := by ring
      _ ≤ D*L^3*L := Nat.mul_le_mul_left _ hL
      _ = D*L^4 := by ring
  exact_mod_cast hnat

lemma smooth_base_total {N : ℕ} (hN : 1 ≤ N) (D : ℕ) :
    SqTotal (smooth (m:=m) N D 0) ≤ 3*(N:ℝ) := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  calc
    _ ≤ ∑ x : ZMod m, if Near N x then (1:ℝ) else 0 := by
      refine sum_le_sum fun x _ => ?_
      rw [smooth]
      by_cases hx : Near (N/2) x
      · have hxx : Near N x := by
          obtain ⟨z,hz,he⟩ := hx
          exact ⟨z, by omega, he⟩
        simp [hx, hxx]
      · simp [hx]; split <;> simp
    _ ≤ ∑ _j ∈ range (2*N+1), (1:ℝ) :=
      interval_cover (m:=m) N (fun _ => (1:ℝ)) (by simp)
    _ ≤ 3*(N:ℝ) := by simp; linarith

lemma smooth_tail {q N L D : ℕ} (hm : m=q*N) (hL : 32 ≤ L) (hN : N ≤ 8*L^3*D)
    (hD : 0 < D) :
    tail (smooth (m:=m) N D (L^3)) (Near (q*L^4)) ≤
      (1/16:ℝ)^(L^3) * (3*(N:ℝ) / (m:ℝ)) := by
  have hn : 1 ≤ N := Nat.pos_of_ne_zero fun h => (NeZero.ne m) (by simp [hm,h])
  have h0 : (0:ℝ) ≤ (1/16:ℝ)^(L^3) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
     (div_le_div_of_nonneg_right (smooth_base_total (m:=m) hn D) (Nat.cast_nonneg _)) h0)
  rw [← rawFT_sq, mul_sum]
  unfold tail
  apply sum_le_sum
  intro s _
  split
  · exact mul_nonneg h0 (sq_nonneg _)
  · rename_i hs
    unfold rawFT
    rw [ft_smooth, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm (L^3) 2, pow_mul]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) ?_ _) (sq_nonneg _)
    have hle := smooth_step hm hL hN hD s hs
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans (by norm_num)

lemma smooth_saving {L : ℕ} (hL : 32 ≤ L) {ε : ℝ} (he : 0 < ε)
    (heL : 8 ≤ ε * L) :
    (1/16:ℝ)^(L^3) * 3 ≤ ε * ((1/4:ℝ)^(L^3) / 4) := by
  have hl : (32:ℝ) ≤ L := by exact_mod_cast hL
  have hpower : 12 * (1/4:ℝ)^(L^3) ≤ ε := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have hb := one_add_mul_sub_le_pow (show -(1:ℝ) ≤ 4 by norm_num) (L^3)
    push_cast at hb
    have hh : 2 * (L:ℝ) ≤ 4^(L^3) := by
      have ha : (L:ℝ) ≤ (L:ℝ)^3 := by
        nlinarith [mul_nonneg (show 0 ≤ (L:ℝ) by positivity)
          (show 0 ≤ (L:ℝ)^2 - 1 by nlinarith)]
      linarith
    linarith [mul_le_mul_of_nonneg_left hh he.le]
  calc
    _ = (12*(1/4:ℝ)^(L^3))*((1/4:ℝ)^(L^3)/4) := by
      rw [show (1/16:ℝ) = 1/4 * (1/4) by norm_num, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpower (by positivity)

lemma smooth_scale {N L : ℕ} (hL : 32 ≤ L) (hN : 8*L^3 ≤ N) :
    ∃ D : ℕ, 0 < D ∧ N ≤ 8*L^3*D ∧ 4*L^3*D ≤ N := by
  have hl : 0 < L := by omega
  have hn : 0 < 4*L^3 := by positivity
  let D := N / (4*L^3)
  have hd : 0 < D := Nat.div_pos (by linarith) hn
  have hlt : N < 4*L^3*(D+1) := Nat.lt_mul_div_succ N hn
  refine ⟨D,hd,?_,Nat.mul_div_le _ _⟩
  exact le_trans hlt.le ((Nat.mul_le_mul_left _ (show D+1 ≤ D*2 by omega)).trans
    (by ring_nf; exact le_rfl))

lemma smooth_exists {L : ℕ} (hL : 32 ≤ L) {ε : ℝ} (he : 0 < ε)
    (heL : 8 ≤ ε * L) {q N : ℕ} (hm : m=q*N) (hN : 8*L^3 ≤ N) :
    ∃ ψ : ZMod m → ℝ,
      (∀ x, 0 ≤ ψ x) ∧ (∀ x, ψ x ≤ 1) ∧
      (∀ x, Near (N/4) x → ψ x = 1) ∧ (∀ x, ¬ Near N x → ψ x = 0) ∧
      ∀ p : ZMod m → ℝ, (∀ s, 0 ≤ p s) → (∑ s, p s) = 1 →
        tail ψ (Near (q*L^4)) ≤ ε * (SqTotal (Weight L ψ p) / (m:ℝ)) := by
  obtain ⟨D,hD,h1,h2⟩ := smooth_scale hL hN
  let ψ := smooth (m:=m) N D (L^3)
  have hinner : ∀ x, Near (N/4) x → ψ x = 1 := by
    intro x hx
    obtain ⟨z,hz,hx⟩ := hx
    refine smooth_in hD N _ _ ⟨z, ?_, hx⟩
    rw [mul_assoc] at h2
    omega
  have houter : ∀ x, ¬ Near N x → ψ x = 0 := by
    intro x hx
    apply smooth_out
    rintro ⟨z,hz,he'⟩
    rw [mul_assoc] at h2
    exact hx ⟨z, by omega, he'⟩
  refine ⟨ψ, fun x => (smooth_bounds hD N _ x).1, fun x => (smooth_bounds hD N _ x).2,
    hinner, houter, ?_⟩
  intro p hp hP
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => (NeZero.ne m) (by simp [hm,h])
  have hNm : N ≤ m := by rw [hm]; exact Nat.le_mul_of_pos_left _ hq
  have hlow := weight_lower (by omega : 2 ≤ L) hNm ψ p hinner hp hP
  refine (smooth_tail hm hL h1 hD).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hlow (Nat.cast_nonneg m)) he.le)
  have hh := mul_le_mul_of_nonneg_right (smooth_saving hL he heL)
    (show 0 ≤ (N:ℝ)/m by positivity)
  convert hh using 1 <;> ring

end GreenNeg.Mass
end

/- ### A product approximation using frequencies from heavy bins

Set the oscillatory part of each light frequency to zero, keeping the
probability vector unchanged. The local squared error estimate and the norm
lower bound control this change. The product estimate then selects L³ samples.
-/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate Classical
namespace GreenNeg.Mass

variable {m : ℕ} [NeZero m]

def atom (q : ℕ) (η : ℝ) (p : ZMod m → ℝ) (s x : ZMod m) : ℝ :=
  if Heavy q η p s then (ZMod.stdAddChar (s*x)).re else 0

def reduced (q L : ℕ) (η : ℝ) (ψ p : ZMod m → ℝ) (x : ZMod m) : ℝ :=
  ψ x * factor L (∑ s, p s * atom q η p s x)^(L^3)

lemma atom_bound (q : ℕ) (η : ℝ) (p : ZMod m → ℝ) (s x : ZMod m) :
    |atom q η p s x| ≤ 1 := by
  unfold atom
  split
  · exact (Complex.abs_re_le_norm _).trans (char_norm _).le
  · simp

lemma atom_eq (q : ℕ) (η : ℝ) (p : ZMod m → ℝ) (x : ZMod m) :
    Wave p x - (∑ s, p s * atom q η p s x) = Wave (light q η p) x := by
  unfold Wave
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  unfold light atom
  split <;> simp

lemma factor_pow_lipschitz {L : ℕ} (hL : 2 ≤ L) {a b : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |factor L a^(L^3) - factor L b^(L^3)| ≤ |a-b| * ((L^3:ℕ):ℝ) := by
  obtain ⟨ha',ha''⟩ := factor_bounds hL ha
  obtain ⟨hb',hb''⟩ := factor_bounds hL hb
  have hmax : max |factor L a| |factor L b| ≤ 1 := max_le
    (by rw [abs_of_nonneg (by linarith)]; exact ha'')
    (by rw [abs_of_nonneg (by linarith)]; exact hb'')
  refine (abs_pow_sub_pow_le _ _ _).trans ?_
  refine (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (le_max_of_le_left (abs_nonneg _)) hmax)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [show factor L a - factor L b = (a-b)/((L:ℝ)^2+1) by unfold factor; ring,
    abs_div, abs_of_pos (show 0 < (L:ℝ)^2+1 by positivity)]
  exact div_le_self (abs_nonneg _) (by linarith [sq_nonneg (L:ℝ)])

def errorSq (u v : ZMod m → ℝ) : ℝ :=
  ∑ x, (u x - v x)^2

lemma error_triangle (u v z : ZMod m → ℝ) :
    errorSq u z ≤ 2*errorSq u v + 2*errorSq v z := by
  unfold errorSq
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun x _ => by linarith [sq_nonneg (u x - 2*v x + z x)]

lemma sqTotal_le (u v : ZMod m → ℝ) :
    SqTotal v ≤ 2*SqTotal u + 2*errorSq u v := by
  unfold SqTotal errorSq
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun x _ => by linarith [sq_nonneg (2*u x - v x)]

lemma error_reduced {N q L : ℕ} (hL : 2 ≤ L) (η : ℝ) (ψ p : ZMod m → ℝ)
    (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∀ x, ψ x ≤ 1) (hz : ∀ x, ¬ Near N x → ψ x = 0)
    (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1) :
    errorSq (Weight L ψ p) (reduced q L η ψ p) ≤
      (∑ x : ZMod m, if Near N x then Wave (light q η p) x ^ 2 else 0) *
      (((L^3:ℕ):ℝ))^2 := by
  rw [sum_mul]
  unfold errorSq
  refine sum_le_sum fun x _ => ?_
  by_cases hx : Near N x
  · rw [ite_eq_left hx, ← sq_abs (Wave (light q η p) x), ← mul_pow,
       ← sq_abs (Weight L ψ p x - _)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    change |ψ x * factor L (Wave p x)^(L^3) -
      ψ x * factor L (∑ s, p s * atom q η p s x)^(L^3)| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg (hψ0 x), ← atom_eq]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hψ1 x)).trans ?_
    apply factor_pow_lipschitz hL (wave_abs p hp hP x)
    exact weighted_abs p _ hp hP (fun i => atom_bound _ _ _ _ _)
  · simp [hz x hx, hx, Weight, reduced]

lemma reduced_small {L : ℕ} (hL : 2 ≤ L) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (m N q : ℕ) [NeZero m], m = q*N → N ≤ m →
      ∀ ψ p : ZMod m → ℝ, (∀ x, 0 ≤ ψ x) → (∀ x, ψ x ≤ 1) →
      (∀ x, Near (N/4) x → ψ x = 1) → (∀ x, ¬ Near N x → ψ x = 0) →
      (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
      errorSq (Weight L ψ p) (reduced q L η ψ p) ≤ ε * SqTotal (Weight L ψ p) := by
  let n := L^3
  have hn : 0 < (n:ℝ) := by
    unfold n
    have : 0 < L := by omega
    positivity
  let ξ := ε * (1/4:ℝ)^n / (4*(n:ℝ)^2)
  obtain ⟨η,hη,h⟩ := light_small (ξ:=ξ) (by dsimp [ξ]; positivity)
  refine ⟨η,hη, ?_⟩
  intro m N q inst hm hNm ψ p hψ0 hψ1 hψe hz hp hP
  refine (error_reduced hL η ψ p hψ0 hψ1 hz hp hP).trans ?_
  refine (mul_le_mul_of_nonneg_right (h m N q hm p hp hP) (sq_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight_lower hL hNm ψ p hψe hp hP) he.le)
  change (N:ℝ) * ξ * (n:ℝ)^2 ≤ ε * ((1/4:ℝ)^n * ((N:ℝ)/4))
  unfold ξ
  field_simp
  exact le_rfl

def sampleFn {n : ℕ} (q L : ℕ) (η : ℝ) (ψ p : ZMod m → ℝ) (σ : Fin n → ZMod m)
    (x : ZMod m) : ℝ :=
  ψ x * ∏ i, factor L (atom q η p (σ i) x)

lemma product_sample {L : ℕ} (hL : 8 ≤ L) {ε : ℝ} (he : 0 < ε)
    (he1 : ε ≤ 1) (heL : 8 ≤ ε * L) :
    ∃ η : ℝ, 0 < η ∧ ∀ (m N q : ℕ) [NeZero m], m = q*N → N ≤ m →
      ∀ ψ p : ZMod m → ℝ, (∀ x, 0 ≤ ψ x) → (∀ x, ψ x ≤ 1) →
      (∀ x, Near (N/4) x → ψ x = 1) → (∀ x, ¬ Near N x → ψ x = 0) →
      (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
      ∃ σ : Fin (L^3) → ZMod m, errorSq (Weight L ψ p) (sampleFn q L η ψ p σ) ≤
        10 * ε * SqTotal (Weight L ψ p) := by
  obtain ⟨η,hη,h⟩ := reduced_small (by omega : 2 ≤ L) he
  refine ⟨η,hη, ?_⟩
  intro m N q inst hm hNm ψ p hψ0 hψ1 hψe hz hp hP
  let v := reduced q L η ψ p
  let w := Weight L ψ p
  have hv : errorSq w v ≤ ε * SqTotal w := h m N q hm hNm ψ p hψ0 hψ1 hψe hz hp hP
  have hv' : SqTotal v ≤ 4 * SqTotal w := by
    have hw : 0 ≤ SqTotal w := sum_nonneg fun x _ => sq_nonneg _
    linarith [sqTotal_le w v, mul_le_of_le_one_left hw he1]
  obtain ⟨σ,hσ⟩ := sample_factor hL heL p (atom q η p) ψ hp hP (atom_bound _ _ _)
  change errorSq v (sampleFn q L η ψ p σ) ≤ ε * SqTotal v at hσ
  refine ⟨σ, (error_triangle w v (sampleFn q L η ψ p σ)).trans ?_⟩
  change 2*errorSq w v + 2*errorSq v (sampleFn q L η ψ p σ) ≤ 10*ε * SqTotal w
  linarith [mul_le_mul_of_nonneg_left hv' he.le]

end GreenNeg.Mass
end

/- ### Concentration near short sums of the sampled frequencies

Each factor mixes three translates of the preceding Fourier transform
with nonnegative coefficients of sum at most one. Convexity bounds the
squared norm outside the enlarged set by the preceding tail. Iterating and
applying Parseval to the approximation error gives the desired concentration.
-/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate Classical
namespace GreenNeg.Mass

variable {m : ℕ} [NeZero m]

def centre (q : ℕ) (η : ℝ) (p : ZMod m → ℝ) (s : ZMod m) : ZMod m :=
  if Heavy q η p s then s else 0

/-- Multiplication by a linear factor only moves Fourier mass by the
    corresponding frequency (or its negative). -/
lemma ft_atom (f p : ZMod m → ℝ) (s t : ZMod m) (q L : ℕ) (η : ℝ)
    (a b : ℝ)
    (ha : a = 1 - 1 / ((L:ℝ)^2+1)) (hb : b = 1 / (2 * ((L:ℝ)^2+1))) :
    rawFT (fun x => f x * factor L (atom q η p s x)) t =
      (a:ℂ)*rawFT f t + if Heavy q η p s then
         (b:ℂ)*rawFT f (t+s) + (b:ℂ)*rawFT f (t+ -s) else 0 := by
  by_cases hs : Heavy q η p s
  · rw [ite_eq_left hs]
    unfold rawFT FT
    simp only [← mul_div_assoc, ← add_div]
    congr 1
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [ha, hb, atom, hs, ite_true, factor, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.re_eq_add_conj, char_conj, add_mul, neg_mul, AddChar.map_add_eq_mul]
    ring
  · rw [ite_eq_right hs, add_zero]
    unfold rawFT FT
    rw [← mul_div_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    simp only [atom, hs, ite_false, factor, sub_zero, ← ha, Complex.ofReal_mul]
    ring

lemma convex_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+b+b=1)
    {X Y Z V : ℝ} (hX : 0 ≤ X) (h : X ≤ a*Y + (b*Z + b*V)) :
    X^2 ≤ a*Y^2 + (b*Z^2 + b*V^2) := by
  have hY := mul_nonneg ha (sq_nonneg (X-Y))
  have hZ := mul_nonneg hb (sq_nonneg (X-Z))
  have hV := mul_nonneg hb (sq_nonneg (X-V))
  have hq := mul_le_mul_of_nonneg_left h hX
  have hs : (a+b+b)*X^2 = X^2 := by rw [ht, one_mul]
  linarith

lemma ft_atom_sq (f p : ZMod m → ℝ) (s t : ZMod m) (q L : ℕ) (η : ℝ)
    (a b : ℝ)
    (ha : a = 1 - 1 / ((L:ℝ)^2+1)) (hb : b = 1 / (2 * ((L:ℝ)^2+1)))
    (u : ZMod m) (hu : u = centre q η p s) :
    ‖rawFT (fun x => f x * factor L (atom q η p s x)) t‖^2 ≤
      a*‖rawFT f t‖^2 + (b*‖rawFT f (t+u)‖^2 + b*‖rawFT f (t+ -u)‖^2) := by
  have ha0 : 0 ≤ a := by
    rw [ha, sub_nonneg, div_le_one (by positivity)]
    linarith [sq_nonneg (L:ℝ)]
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have ht : a+b+b=1 := by rw [ha,hb]; field_simp; ring
  refine convex_sq ha0 hb0 ht (norm_nonneg _) ?_
  rw [ft_atom f p s t q L η a b ha hb]
  refine norm_add_le_of_le ?_ ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0]
  · by_cases hs : Heavy q η p s
    · rw [ite_eq_left hs, hu, centre, ite_eq_left hs]
      refine norm_add_le_of_le ?_ ?_ <;>
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb0]
    · rw [ite_eq_right hs, norm_zero]
      positivity

lemma tail_atom (f p : ZMod m → ℝ) (s : ZMod m) (q L : ℕ) (η : ℝ)
    (u : ZMod m) (hu : u = centre q η p s) (C C' : ZMod m → Prop)
    (hC : ∀ t, ¬ C' t → ¬ C t ∧ ¬ C (t+u) ∧ ¬ C (t+ -u)) :
    tail (fun x => f x * factor L (atom q η p s x)) C' ≤ tail f C := by
  let a := 1 - 1 / ((L:ℝ)^2+1)
  let b := 1 / (2 * ((L:ℝ)^2+1))
  let V (t : ZMod m) := if C t then 0 else ‖rawFT f t‖^2
  have hV (t : ZMod m) : 0 ≤ V t := by unfold V; split <;> positivity
  have ha : 0 ≤ a := by
    dsimp [a]
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith [sq_nonneg (L:ℝ)]
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have ht : a+b+b=1 := by dsimp [a,b]; field_simp; ring
  have hsum (v : ZMod m) : (∑ t, V (t+v)) = ∑ t, V t :=
    Fintype.sum_equiv (Equiv.addRight v) _ _ fun _ => rfl
  calc
    _ ≤ ∑ t, (a*V t + (b*V (t+u) + b*V (t+ -u))) := by
      unfold tail
      refine sum_le_sum fun t _ => ?_
      by_cases h : C' t
      · rw [ite_eq_left h]
        exact add_nonneg (mul_nonneg ha (hV _))
          (add_nonneg (mul_nonneg hb (hV _)) (mul_nonneg hb (hV _)))
      · obtain ⟨h0,h1,h2⟩ := hC t h
        simp only [V, ite_eq_right h, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
        exact ft_atom_sq f p s t q L η a b rfl rfl u hu
    _ = tail f C := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
          ← mul_sum, hsum u, hsum (-u), ← add_mul, ← add_mul, ← add_assoc, ht, one_mul]
      rfl

def reachable {n : ℕ} (q R : ℕ) (u : Fin n → ZMod m) (I : Finset (Fin n))
    (t : ZMod m) : Prop :=
  ∃ k : Fin n → ℤ, (∀ i, (k i).natAbs ≤ R) ∧
    ∃ z : ℤ, z.natAbs ≤ q*R ∧ t = (∑ i ∈ I, (k i) • u i) + (z:ZMod m)

omit [NeZero m] in
lemma reach_step {n q R : ℕ} {u : Fin n → ZMod m} {I : Finset (Fin n)}
    {i : Fin n} (hi : i ∉ I) {t : ZMod m} (ht : reachable q R u I t)
    (z : ℤ) (hz : z.natAbs ≤ R) :
    reachable q R u (insert i I) (t+z • u i) := by
  obtain ⟨k,hk,v,hv,he⟩ := ht
  refine ⟨Function.update k i z, ?_, v, hv, ?_⟩
  · intro j
    by_cases h : j=i
    · simp [h, hz]
    · simp [Function.update_of_ne h, hk]
  · have hs : ∑ j ∈ I, Function.update k i z j • u j =
        ∑ j ∈ I, k j • u j := by
      refine sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := by rintro rfl; contradiction
      rw [Function.update_of_ne hji]
    rw [sum_insert hi, Function.update_self, hs, he]
    abel

omit [NeZero m] in
lemma reach_insert {n q R : ℕ} {u : Fin n → ZMod m} {I : Finset (Fin n)}
    {i : Fin n} (hi : i ∉ I) (hR : 1 ≤ R) (t : ZMod m)
    (ht : ¬reachable q R u (insert i I) t) :
    ¬reachable q R u I t ∧ ¬reachable q R u I (t+u i) ∧
      ¬reachable q R u I (t+ -u i) := by
  refine ⟨fun h => ht ?_, fun h => ht ?_, fun h => ht ?_⟩
  · simpa using reach_step hi h 0 (by simp)
  · simpa using reach_step hi h (-1) (by simpa using hR)
  · simpa using reach_step hi h 1 (by simpa using hR)

lemma tail_product {n : ℕ} (σ : Fin n → ZMod m) (q L R : ℕ) (hR : 1 ≤ R)
    (η : ℝ) (ψ p : ZMod m → ℝ) :
    tail (sampleFn q L η ψ p σ)
      (Short q R (fun i => centre q η p (σ i))) ≤ tail ψ (Near (q*R)) := by
  let u := fun i => centre q η p (σ i)
  let f := fun (I : Finset (Fin n)) x => ψ x * ∏ i ∈ I, factor L (atom q η p (σ i) x)
  have aux (I : Finset (Fin n)) :
      tail (f I) (reachable q R u I) ≤ tail ψ (Near (q*R)) := by
    induction I using Finset.induction_on with
    | empty =>
      have he : reachable q R u ∅ = Near (q*R) := by
        funext t
        apply propext
        constructor
        · rintro ⟨_,_,z,hz,ht⟩
          exact ⟨z,hz, by simpa using ht⟩
        · rintro ⟨z,hz,ht⟩
          exact ⟨fun _ => 0, by simp,z,hz,by simpa using ht⟩
      simp [he, f]
    | @insert i I hi ih =>
      have hf : f (insert i I) =
          fun x => f I x * factor L (atom q η p (σ i) x) := by
        funext x
        simp only [f, prod_insert hi]
        ring
      rw [hf]
      exact (tail_atom _ p (σ i) q L η (u i) rfl (reachable q R u I)
        _ (reach_insert hi hR)).trans ih
  exact aux univ

lemma tail_le_error (w v : ZMod m → ℝ) (C : ZMod m → Prop) :
    tail w C ≤ 2 * (errorSq w v / (m:ℝ)) + 2 * tail v C := by
  have hf (t) : rawFT (fun x => w x - v x) t = rawFT w t - rawFT v t := by
    simp only [rawFT, FT, Complex.ofReal_sub, mul_sub, sum_sub_distrib, sub_div]
  have he : ∑ t, ‖rawFT w t - rawFT v t‖^2 = errorSq w v / (m:ℝ) := by
    simp_rw [← hf]
    exact rawFT_sq _
  rw [← he, tail, tail, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  split
  · positivity
  · have h := norm_add_le (rawFT w t - rawFT v t) (rawFT v t)
    rw [sub_add_cancel] at h
    linarith [pow_le_pow_left₀ (norm_nonneg _) h 2,
      sq_nonneg (‖rawFT w t - rawFT v t‖ - ‖rawFT v t‖)]

lemma tail_concentration {L : ℕ} (hL : 32 ≤ L) {ε : ℝ} (he : 0 < ε)
    (he1 : ε ≤ 1) (heL : 8 ≤ ε * L) :
    ∃ η : ℝ, 0 < η ∧ ∀ (m N q : ℕ) [NeZero m], m = q*N → 8*L^3 ≤ N →
    ∃ ψ : ZMod m → ℝ,
      (∀ x, 0 ≤ ψ x) ∧ (∀ x, ψ x ≤ 1) ∧
      (∀ x, Near (N/4) x → ψ x = 1) ∧ (∀ x, ¬ Near N x → ψ x = 0) ∧
      ∀ p : ZMod m → ℝ, (∀ s, 0 ≤ p s) → (∑ s, p s) = 1 →
        ∃ u : Fin (L^3) → ZMod m, (∀ i, u i = 0 ∨ Heavy q η p (u i)) ∧
        tail (Weight L ψ p) (Short q (L^4) u) ≤
          (22 * ε) * (SqTotal (Weight L ψ p) / (m:ℝ)) := by
  obtain ⟨η,hη,h⟩ := product_sample (by omega : 8 ≤ L) he he1 heL
  refine ⟨η,hη, ?_⟩
  intro m N q inst hm hN
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => (NeZero.ne m) (by simp [hm,h])
  have hNm : N ≤ m := by rw [hm]; exact Nat.le_mul_of_pos_left _ hq
  obtain ⟨ψ,hψ0,hψ1,hψe,hz,hψ⟩ := smooth_exists hL he heL hm hN
  refine ⟨ψ,hψ0,hψ1,hψe,hz,?_⟩
  intro p hp hP
  obtain ⟨σ,hσ⟩ := h m N q hm hNm ψ p hψ0 hψ1 hψe hz hp hP
  let u (i) := centre q η p (σ i)
  refine ⟨u, ?_, ?_⟩
  · intro i
    dsimp [u, centre]
    split <;> simp_all only [true_or, or_true, eq_self]
  · have ht := tail_product σ q L (L^4) (Nat.one_le_pow _ _ (by omega))
      η ψ p
    have hw := ht.trans (hψ p hp hP)
    refine (tail_le_error _ (sampleFn q L η ψ p σ) _).trans ?_
    refine (add_le_add
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hσ (Nat.cast_nonneg _))
        (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2))).trans ?_
    exact le_of_eq (by ring)

end GreenNeg.Mass
end

/- ### Passing from the full weight to its restriction

The complement of the set has normalized squared norm at most 1−γ.
Comparing the two pieces on the short sums and using the tail estimate
for the full weight gives a lower bound of γ²/12 for the restricted mass.
-/

noncomputable section
open Finset Filter
open scoped BigOperators ComplexConjugate Classical
namespace GreenNeg
namespace Mass

variable {m : ℕ} [NeZero m]

lemma normal_tail (w : ZMod m → ℝ) (C : ZMod m → Prop) (hw : 0 < SqTotal w)
    {δ : ℝ} (ht : tail w C ≤ δ * (SqTotal w / (m:ℝ))) :
    (∑ s, if C s then 0 else ‖FT (Normal w (fun _ => True)) s‖^2) ≤ δ := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hd := div_pos hw hm
  have he (s) : FT (Normal w (fun _ => True)) s =
      rawFT w s / (Real.sqrt (SqTotal w / (m:ℝ)):ℂ) := by
    simp [FT, Normal, rawFT, div_right_comm, mul_div_assoc, Finset.sum_div]
  simp_rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs,
     Real.sq_sqrt hd.le]
  calc
    _ = tail w C / (SqTotal w / (m:ℝ)) := by
      rw [tail, sum_div]
      refine sum_congr rfl fun s _ => ?_
      split <;> simp
    _ ≤ δ := (div_le_iff₀ hd).mpr ht

lemma normal_complement (w : ZMod m → ℝ) (E : ZMod m → Prop) (s : ZMod m) :
    FT (Normal w (fun _ => True)) s =
      FT (Normal w E) s + FT (Normal w (fun x => ¬E x)) s := by
  unfold FT
  rw [← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : E x <;> simp [Normal,hx]

lemma normal_total (w : ZMod m → ℝ) (hw : 0 < SqTotal w) :
    (∑ s, ‖FT (Normal w (fun _ => True)) s‖^2) = 1 := by
  rw [FT_sq_normal _ _ hw, div_eq_one_iff_eq hw.ne']
  simp only [SqTotal]
  exact Finset.sum_congr rfl fun x _ => if_pos trivial

lemma normal_rest (w : ZMod m → ℝ) (E : ZMod m → Prop) (hw : 0 < SqTotal w)
    {γ : ℝ} (hγ : γ * SqTotal w ≤ ∑ x, if E x then (w x)^2 else 0) :
    (∑ s, ‖FT (Normal w (fun x => ¬ E x)) s‖^2) ≤ 1-γ := by
  rw [FT_sq_normal _ _ hw, div_le_iff₀ hw]
  have hsum : (∑ x, if E x then (w x)^2 else 0) +
      (∑ x, @ite ℝ (¬ E x) (Classical.propDecidable _) ((w x)^2) 0) = SqTotal w := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : E x <;> simp [hx]
  rw [sub_mul, one_mul, le_sub_iff_add_le, add_comm]
  exact (add_le_add_left hγ _).trans hsum.le

lemma cut_young {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1)
    (a b : ℂ) :
    γ * ‖a+b‖^2 ≤ (γ + γ^2/2)*‖b‖^2 + 3*‖a‖^2 := by
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  linarith [mul_le_mul_of_nonneg_left hh hγ.le, sq_nonneg (γ*‖b‖ - 2*‖a‖),
    mul_nonneg (sub_nonneg.mpr hγ1.le) (sq_nonneg ‖a‖)]

lemma capture (w : ZMod m → ℝ) (E C : ZMod m → Prop) (hw : 0 < SqTotal w)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1)
    (hE : γ * SqTotal w ≤ ∑ x, if E x then (w x)^2 else 0)
    (ht : tail w C ≤ γ / 4 * (SqTotal w / (m:ℝ))) :
    γ^2 / 12 ≤ Piece (FT (Normal w E)) C := by
  let a := FT (Normal w E)
  let b := FT (Normal w (fun x => ¬ E x))
  let g := FT (Normal w (fun _ => True))
  have hh : ∀ s, γ * ‖g s‖^2 ≤ (γ + γ^2/2)*‖b s‖^2 +
      3*(if C s then ‖a s‖^2 else 0) + γ*(if C s then 0 else ‖g s‖^2) := by
    intro s
    by_cases hs : C s
    · simp only [hs, ite_true, mul_zero, add_zero]
      unfold g
      rw [normal_complement w E]
      exact cut_young hγ hγ1 _ _
    · simp only [ite_eq_right hs, mul_zero, add_zero]
      exact le_add_of_nonneg_left (by positivity)
  have hsum := sum_le_sum (s:=univ) fun s _ => hh s
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum] at hsum
  unfold g b a at hsum
  rw [normal_total w hw, mul_one] at hsum
  have hr := normal_rest w E hw hE
  have ht' := normal_tail w C hw ht
  unfold Piece
  linarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ γ+γ^2/2 by positivity),
    mul_le_mul_of_nonneg_left ht' hγ.le, show 0 ≤ γ^3 by positivity]

end Mass

theorem massSpec : MassSpec := by
  intro γ hγ hγ1
  refine ⟨γ^2/12, by positivity, ?_⟩
  let ε := γ/100
  have he : 0 < ε := by unfold ε; positivity
  have he1 : ε ≤ 1 := by unfold ε; linarith
  obtain ⟨L₀,hL₀⟩ := exists_nat_gt (8 / ε)
  filter_upwards [eventually_ge_atTop 32, eventually_ge_atTop L₀] with L hL hL'
  have heL : 8 ≤ ε * L := by
    have hlo : (L₀:ℝ) ≤ L := by exact_mod_cast hL'
    linarith [(div_lt_iff₀ he).mp hL₀,
      mul_le_mul_of_nonneg_left hlo he.le]
  obtain ⟨η,hη,h⟩ := Mass.tail_concentration hL he he1 heL
  refine ⟨η, hη, ?_⟩
  filter_upwards [eventually_ge_atTop (8*L^3)] with N hN
  intro m q inst hm _hq
  obtain ⟨ψ,hψ0,hψ1,hψe,hz,hψ⟩ := h m N q hm hN
  refine ⟨ψ,hψ0,hψ1,hψe,hz,?_⟩
  intro p hp hP E w hw hE
  obtain ⟨u,hu,ht⟩ := hψ p hp hP
  refine ⟨L^3, Nat.pow_le_pow_right (by omega) (by omega),u,hu,
    Mass.capture w E _ hw hγ hγ1 hE ?_⟩
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  exact ht.trans (mul_le_mul_of_nonneg_right (by unfold ε; linarith) (div_pos hw hm').le)

end GreenNeg
end

/- ## 4. Detection from the four copies of each coefficient pair

For the Fourier transform F of the normalized weighted class, set

    Cⱼ(t) = ∑ᵥ K(v) F(aⱼ t + v) conj(F((aⱼ − c)t + v)).

The four copies of each pair give ∑ₜ ∏ⱼ Cⱼ(t)⁴ = 0 by orthogonality if the
class avoids the equation. Compare this with the nonnegative expression
obtained by replacing F by |F|. The two arguments of F differ by c t for
every j. By Parseval, low energy at c t controls the translation error for
all four factors at once. If a factor has little local mass, we instead
bound the entire product by Cauchy–Schwarz.

The kernel K counts differences in a box. Choosing the scale of the box
lets us compare the total error to the positive contribution from the
short sums in section 3. The resulting `pairedDetection` gives one t with
large energy at c t and large local Fourier mass at the required shifts.
-/

noncomputable section
open Filter
open scoped BigOperators
namespace GreenNeg

/-- Avoidance with Fourier mass on a short sum set forces one frequency whose
phase has large energy and whose coefficient multiples carry large local mass. -/
def PairedDetection : Prop :=
  ∀ γ : ℝ, 0 < γ → ∃ δ : ℝ, 0 < δ ∧
   ∀ᶠ L : ℕ in atTop, ∀ (q N m : ℕ) [NeZero m], m = q * N → 16 ≤ q → L^60 ≤ N →
   ∀ (a : Fin 4 → ZMod m) (c : ZMod m), a 0 = 1 → GridOK q L (a 1) →
   ∀ (n : ℕ), n ≤ L^4 → ∀ (u : Fin n → ZMod m)
      (E : ZMod m → Prop) (w : ZMod m → ℝ), Avoid a c E → 0 < SqTotal w →
      γ ≤ Piece (FT (Normal w E)) (Short q (L^4) u) →
      ∃ t : ZMod m, δ < Energy w (c*t) ∧
       (∀ j : Fin 4, δ < Piece (fun v => FT (Normal w E) (a j*t + v)) (Short q (L^24) u)) ∧
       δ < Piece (fun v => FT (Normal w E) ((a 0 - c)*t + v)) (Short q (L^24) u)

end GreenNeg
end

noncomputable section
open scoped BigOperators ComplexConjugate
open Finset
namespace GreenNeg.Pair

/- The fourth moment separates two estimates by Cauchy-Schwarz. The mass on
the support of the kernel detects a large Fourier coefficient set, while the
weighted square sum can be averaged without losing a factor for the size of
that support. The phase error is controlled by a translated L² difference. -/

section Weighted

variable {ι : Type*} [Fintype ι]

/-- Two applications of Cauchy--Schwarz, with the support separated. -/
lemma quartic_cs (K P : ι → ℝ) (Ω : Finset ι)
    (hs : ∀ i, i ∉ Ω → K i = 0) (hp : ∀ i, 0 ≤ P i)
    {A B : ℝ} (ha : (∑ i ∈ Ω, P i) ^ 2 ≤ A)
    (hb : (∑ i, K i ^ 2 * P i) ^ 2 ≤ B) :
    (∑ i, K i * P i) ^ 4 ≤ A * B := by
  have h1 : (∑ i, K i * P i) = ∑ i ∈ Ω, K i * P i :=
    (Finset.sum_subset (Finset.subset_univ Ω)
       (fun i _ hi => by rw [hs i hi, zero_mul])).symm
  have h2 : (∑ i ∈ Ω, K i ^ 2 * P i) = ∑ i, K i ^ 2 * P i :=
    Finset.sum_subset (Finset.subset_univ Ω)
       (fun i _ hi => by simp [hs i hi])
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Ω
    (r := fun i => K i * P i) (f := P) (g := fun i => K i ^ 2 * P i)
    (fun i _ => hp i) (fun i _ => mul_nonneg (sq_nonneg _) (hp i))
    (fun i _ => by ring_nf; exact le_rfl)
  rw [h2] at h
  rw [h1, show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul ha hb (sq_nonneg _) ((sq_nonneg _).trans ha)

def mass (Ω : Finset ι) (f : ι → ℂ) : ℝ := ∑ i ∈ Ω, ‖f i‖ ^ 2

def energy (K : ι → ℝ) (f : ι → ℂ) : ℝ := ∑ i, K i ^ 2 * ‖f i‖ ^ 2

def upper (K : ι → ℝ) (f g : ι → ℂ) : ℝ := ∑ i, K i * (‖f i‖ * ‖g i‖)

def corr (K : ι → ℝ) (f g : ι → ℂ) : ℂ := ∑ i, (K i : ℂ) * (f i * conj (g i))

omit [Fintype ι] in
lemma mass_nonneg (Ω : Finset ι) (f : ι → ℂ) : 0 ≤ mass Ω f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma energy_nonneg (K : ι → ℝ) (f : ι → ℂ) : 0 ≤ energy K f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

lemma upper_nonneg {K : ι → ℝ} (hk : ∀ i, 0 ≤ K i) (f g : ι → ℂ) :
    0 ≤ upper K f g :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hk i) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

lemma norm_corr_le_upper {K : ι → ℝ} (hk : ∀ i, 0 ≤ K i) (f g : ι → ℂ) :
    ‖corr K f g‖ ≤ upper K f g := by
  unfold corr upper
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hk i),
      norm_mul, Complex.norm_conj]

lemma energy_cs (K : ι → ℝ) (f g : ι → ℂ) :
    (∑ i, K i ^ 2 * (‖f i‖ * ‖g i‖)) ^ 2 ≤ energy K f * energy K g := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (f := fun i => K i ^ 2 * ‖f i‖ ^ 2) (g := fun i => K i ^ 2 * ‖g i‖ ^ 2)
  · exact fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · exact fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · intro i _
    exact le_of_eq (by ring)

lemma upper_four (K : ι → ℝ) (Ω : Finset ι) (hs : ∀ i, i ∉ Ω → K i = 0)
    (f g : ι → ℂ) :
    upper K f g ^ 4 ≤ (mass Ω f * mass Ω g) * (energy K f * energy K g) :=
  quartic_cs K (fun i => ‖f i‖ * ‖g i‖) Ω hs
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (Finset.sum_mul_sq_le_sq_mul_sq Ω (fun i => ‖f i‖) (fun i => ‖g i‖))
    (energy_cs K f g)

def shiftErr (a b : ℂ) : ℝ := ‖a * conj b - (↑(‖a‖ * ‖b‖) : ℂ)‖

lemma shiftErr_le (a b : ℂ) : shiftErr a b ≤ 2 * (‖a‖ * ‖b‖) := by
  unfold shiftErr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg a) (norm_nonneg b)), two_mul]

lemma shiftErr_le_diff (a b : ℂ) : shiftErr a b ≤ 2 * (‖a‖ * ‖a - b‖) := by
  have heq : a * conj a = ((‖a‖ * ‖a‖ : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_two]
  have ht := norm_sub_le_norm_sub_add_norm_sub (a * conj b)
    (a * conj a) ((‖a‖ * ‖b‖ : ℝ) : ℂ)
  unfold shiftErr
  apply ht.trans
  rw [← mul_sub, ← map_sub, norm_mul, Complex.norm_conj, norm_sub_rev b a, heq,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub,
      abs_mul, abs_of_nonneg (norm_nonneg a), two_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le a b) (norm_nonneg a))

lemma corr_diff_four {K : ι → ℝ} (hk : ∀ i, 0 ≤ K i) (f g : ι → ℂ)
    (hf : (∑ i, ‖f i‖ ^ 2) ≤ 1) {d : ℝ} (hd : (∑ i, ‖f i - g i‖ ^ 2) ≤ d) :
    ‖corr K f g - (upper K f g : ℂ)‖ ^ 4 ≤ 16 * d * (energy K f * energy K g) := by
  have ht : ‖corr K f g - (upper K f g : ℂ)‖ ≤
      ∑ i, K i * shiftErr (f i) (g i) := by
    unfold corr upper
    rw [Complex.ofReal_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [Complex.ofReal_mul, ← mul_sub, norm_mul, Complex.norm_of_nonneg (hk i)]
    rfl
  have ha : (∑ i, shiftErr (f i) (g i)) ^ 2 ≤ 4 * d := by
    have hss := Finset.sum_le_sum (s := univ) (fun i _ => shiftErr_le_diff (f i) (g i))
    rw [← Finset.mul_sum] at hss
    refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hss 2).trans ?_
    rw [mul_pow, show (2 : ℝ)^2 = 4 by norm_num]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (Finset.sum_mul_sq_le_sq_mul_sq univ
      (fun i => ‖f i‖) (fun i => ‖f i - g i‖)).trans ?_
    simpa only [one_mul] using mul_le_mul hf hd
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
  have hb : (∑ i, K i ^ 2 * shiftErr (f i) (g i)) ^ 2 ≤
      4 * (energy K f * energy K g) := by
    have ht' : (∑ i, K i ^ 2 * shiftErr (f i) (g i)) ≤
        2 * ∑ i, K i ^ 2 * (‖f i‖ * ‖g i‖) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (shiftErr_le _ _) (sq_nonneg _)
    refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (sq_nonneg _) (norm_nonneg _)) ht' 2).trans ?_
    rw [mul_pow, show (2 : ℝ)^2 = 4 by norm_num]
    exact mul_le_mul_of_nonneg_left (energy_cs K f g) (by norm_num)
  refine (pow_le_pow_left₀ (norm_nonneg _) ht 4).trans ?_
  refine (quartic_cs K (fun i => shiftErr (f i) (g i)) univ
      (fun i h => False.elim (h (mem_univ _))) (fun i => norm_nonneg _) ha hb).trans ?_
  exact le_of_eq (by ring)

lemma pow_diff_le (a b : ℂ) (n : ℕ) (h : ‖a‖ ≤ ‖b‖) :
    ‖a ^ (n+1) - b ^ (n+1)‖ ≤ (n+1:ℕ) * ‖a-b‖ * ‖b‖^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a ^ (n+1+1) - b ^ (n+1+1) =
      (a ^ (n+1) - b ^ (n+1))*a + b ^ (n+1)*(a-b) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    refine (add_le_add (mul_le_mul ih h (norm_nonneg _)
      (by positivity)) le_rfl).trans ?_
    push_cast
    exact le_of_eq (by ring)

lemma corr_pow_err {K : ι → ℝ} (hk : ∀ i, 0 ≤ K i)
    (f g : ι → ℂ) (hf : (∑ i, ‖f i‖ ^ 2) ≤ 1)
    (hu : upper K f g ^ 4 ≤ energy K f * energy K g)
    {ε : ℝ} (he : 0 ≤ ε) (hd : (∑ i, ‖f i - g i‖ ^ 2) ≤ ε^4) :
    ‖corr K f g ^ 4 - (upper K f g : ℂ) ^ 4‖ ≤
      8 * ε * (energy K f * energy K g) := by
  have hu' := upper_nonneg hk f g
  have hw := mul_nonneg (energy_nonneg K f) (energy_nonneg K g)
  have hc : ‖corr K f g‖ ≤ ‖(upper K f g : ℂ)‖ := by
    rw [Complex.norm_of_nonneg hu']
    exact norm_corr_le_upper hk f g
  refine (pow_diff_le _ _ 3 hc).trans ?_
  rw [Complex.norm_of_nonneg hu']
  norm_num
  refine le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity) ?_
  rw [mul_pow, mul_pow, ← pow_mul, mul_comm 3 4, pow_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (corr_diff_four hk f g hf hd) (by positivity))
    (pow_le_pow_left₀ (by positivity) hu 3)
    (by positivity) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end Weighted

section Product

variable {I : Type*}

lemma prod_err {A B : I → ℂ} {W : I → ℝ} (hw : ∀ i, 0 ≤ W i)
    (ha : ∀ i, ‖A i‖ ≤ W i) (hb : ∀ i, ‖B i‖ ≤ W i)
    {ε : ℝ} (he : 0 ≤ ε) (hd : ∀ i, ‖A i - B i‖ ≤ ε * W i)
    (s : Finset I) :
    ‖(∏ i ∈ s, A i) - ∏ i ∈ s, B i‖ ≤ s.card * ε * ∏ i ∈ s, W i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hm : 0 ≤ ∏ j ∈ s, W j := Finset.prod_nonneg (fun _ _ => hw _)
    have hA : ‖∏ j ∈ s, A j‖ ≤ ∏ j ∈ s, W j := by
      rw [norm_prod]
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => ha _
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
      Finset.card_insert_of_notMem hi]
    rw [show A i * ∏ j ∈ s, A j - B i * ∏ j ∈ s, B j =
      (A i - B i) * (∏ j ∈ s, A j) + B i * ((∏ j ∈ s, A j) - ∏ j ∈ s, B j) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine (add_le_add
      (mul_le_mul (hd i) hA (norm_nonneg _) (mul_nonneg he (hw i)))
      (mul_le_mul (hb i) ih (norm_nonneg _) (hw i))).trans ?_
    push_cast
    exact le_of_eq (by ring)

lemma prod_small {f g : I → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hfg : ∀ i, f i ≤ g i) {s : Finset I} {ε : ℝ}
    (he : 0 ≤ ε) {i : I} (hi : i ∈ s) (h : f i ≤ ε * g i) :
    ∏ j ∈ s, f j ≤ ε * ∏ j ∈ s, g j := by
  classical
  rw [← Finset.mul_prod_erase s _ hi, ← Finset.mul_prod_erase s g hi, ← mul_assoc]
  exact mul_le_mul h
    (Finset.prod_le_prod (fun _ _ => hf _) fun _ _ => hfg _)
    (Finset.prod_nonneg (fun _ _ => hf _)) (mul_nonneg he ((hf i).trans (hfg i)))

lemma prod_err_small {A B : I → ℂ} {W U : I → ℝ}
    (ha : ∀ i, ‖A i‖ ≤ U i) (hb : ∀ i, ‖B i‖ ≤ U i)
    (hu : ∀ i, U i ≤ W i) {s : Finset I} {ε : ℝ}
    (he : 0 ≤ ε) {i : I} (hi : i ∈ s) (h : U i ≤ ε * W i) :
    ‖(∏ j ∈ s, A j) - ∏ j ∈ s, B j‖ ≤ 2 * ε * ∏ j ∈ s, W j := by
  have hU := prod_small (fun j => (norm_nonneg _).trans (ha j)) hu he hi h
  refine (norm_sub_le _ _).trans ?_
  rw [norm_prod, norm_prod, mul_assoc, two_mul]
  exact add_le_add
    ((Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => ha _).trans hU)
    ((Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => hb _).trans hU)

end Product

end GreenNeg.Pair
end

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
namespace GreenNeg.Pair

/- A Gram representation shows that independently translating the eight
arguments of the kernel can only decrease their joint sum. Expanding the
weights as convex combinations gives the same bound for weightedVolume. -/

/-- Explicit Gram representation of a real kernel on a set. -/
def Gram {X : Type} (F : X → X → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (v : X → ι → ℝ), ∀ x y, F x y = ∑ i, v x i * v y i

section Gram
variable {X Y : Type} {F G : X → X → ℝ}

lemma Gram.subst (h : Gram F) (f : Y → X) : Gram (fun x y => F (f x) (f y)) := by
  obtain ⟨ι, hi, v, hv⟩ := h
  exact ⟨ι, hi, fun x => v (f x), fun x y => hv _ _⟩

lemma Gram.mul (h : Gram F) (h' : Gram G) : Gram (fun x y => F x y * G x y) := by
  obtain ⟨ι, hi, v, hv⟩ := h
  obtain ⟨κ, hk, w, hw⟩ := h'
  refine ⟨ι × κ, inferInstance, fun x i => v x i.1 * w x i.2, ?_⟩
  intro x y
  dsimp only
  rw [hv, hw, Fintype.sum_prod_type, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma Gram.sq (h : Gram F) : Gram (fun x y => F x y ^ 2) := by
  simpa only [pow_two] using h.mul h

lemma Gram.prod {I : Type} [Fintype I] {H : I → X → X → ℝ} (h : ∀ i, Gram (H i)) :
    Gram (fun x y => ∏ i, H i x y) := by
  classical
  induction (univ : Finset I) using Finset.induction_on with
  | empty =>
    exact ⟨Unit, inferInstance, fun _ _ => 1, by simp⟩
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (h i).mul ih

lemma Gram.averaged [Fintype Y] (h : Gram F) (f g : Y → X) :
    2 * (∑ t, ∑ u, F (f t) (g u)) ≤
      (∑ t, ∑ u, F (f t) (f u)) + ∑ t, ∑ u, F (g t) (g u) := by
  obtain ⟨ι, hi, v, hv⟩ := h
  have hsum (p q : Y → X) :
      (∑ t, ∑ u, F (p t) (q u)) = ∑ i, (∑ t, v (p t) i) * ∑ u, v (q u) i := by
    simp_rw [hv, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i t => ∑ u, v (p t) i * v (q u) i)]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
  rw [hsum, hsum, hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith [sq_nonneg ((∑ t, v (f t) i) - ∑ t, v (g t) i)]

lemma Gram.symm (h : Gram F) (x y : X) : F x y = F y x := by
  obtain ⟨ι, hi, v, hv⟩ := h
  rw [hv, hv]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _
end Gram

section Translation
variable {m : ℕ} [NeZero m]

def volume (a : Fin 4 → ZMod m) (c : ZMod m) (K : ZMod m → ℝ) : ℝ :=
  ∑ t, ∏ j, K (a j * t) ^ 2 * K ((a j - c) * t) ^ 2

def GramKernel (K : ZMod m → ℝ) : Prop :=
  Gram (fun x y => K (x - y))

omit [NeZero m] in
lemma GramKernel.even {K : ZMod m → ℝ} (hk : GramKernel K) (x : ZMod m) :
    K (-x) = K x := by
  simpa using Gram.symm hk 0 x

lemma volume_nonneg (a : Fin 4 → ZMod m) (c : ZMod m) (K : ZMod m → ℝ) :
    0 ≤ volume a c K :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

lemma sum_sub_sum (f : ZMod m → ℝ) :
    (∑ t, ∑ u, f (t-u)) = (m:ℝ) * ∑ t, f t := by
  rw [Finset.sum_comm]
  have hz (u : ZMod m) : (∑ t, f (t-u)) = ∑ t, f t := by
    simpa only [Equiv.coe_addRight, sub_eq_add_neg] using
      Equiv.sum_comp (Equiv.addRight (-u)) f
  simp_rw [hz, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

lemma translated_volume {K : ZMod m → ℝ} (hk : GramKernel K)
    (a : Fin 4 → ZMod m) (c : ZMod m) (s : Fin 4 → ZMod m × ZMod m) :
    (∑ t, ∏ j, K (a j * t - (s j).1)^2 * K ((a j - c) * t - (s j).2)^2) ≤ volume a c K := by
  let key := fun (f : Fin 4 → ZMod m × ZMod m) (t : ZMod m) (j : Fin 4) =>
    (a j * t + (f j).1, (a j - c) * t + (f j).2)
  let Φ := fun (f g : Fin 4 → ZMod m × ZMod m) =>
      ∏ j, K ((f j).1 - (g j).1)^2 * K ((f j).2 - (g j).2)^2
  have hg : Gram Φ := by
    apply Gram.prod (I := Fin 4) (X := Fin 4 → ZMod m × ZMod m)
      (H := fun j f g => K ((f j).1 - (g j).1)^2 * K ((f j).2 - (g j).2)^2)
    intro j
    exact ((Gram.subst hk fun f : Fin 4 → ZMod m × ZMod m => (f j).1).sq).mul
      ((Gram.subst hk fun f : Fin 4 → ZMod m × ZMod m => (f j).2).sq)
  have hdiag (f : Fin 4 → ZMod m × ZMod m) :
      (∑ t, ∑ u, Φ (key f t) (key f u)) = (m:ℝ) * volume a c K := by
    unfold volume
    rw [← sum_sub_sum]
    simp only [Φ, key, add_sub_add_right_eq_sub, mul_sub]
  have hoff :
      (∑ t, ∑ u, Φ (key 0 t) (key s u)) =
        (m:ℝ) * (∑ t, ∏ j, K (a j * t - (s j).1)^2 * K ((a j - c) * t - (s j).2)^2) := by
    rw [← sum_sub_sum]
    simp only [Φ, key, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, add_zero,
      sub_add_eq_sub_sub, mul_sub]
  have h := hg.averaged (key 0) (key s)
  rw [hdiag, hdiag, hoff] at h
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  exact le_of_mul_le_mul_left (by linarith) hm

lemma energy_expand {K : ZMod m → ℝ} (hk : GramKernel K) (F : ZMod m → ℂ) (z : ZMod m) :
    energy K (fun v => F (z+v)) = ∑ u, ‖F u‖ ^ 2 * K (z-u)^2 := by
  rw [← Equiv.sum_comp (Equiv.addLeft z) (fun u => ‖F u‖ ^ 2 * K (z-u)^2)]
  unfold energy
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Equiv.coe_addLeft, sub_add_cancel_left, hk.even, mul_comm]

lemma energy_pair_expand {K : ZMod m → ℝ} (hk : GramKernel K) (F : ZMod m → ℂ) (z z' : ZMod m) :
    energy K (fun v => F (z+v)) * energy K (fun v => F (z'+v)) =
      ∑ u : ZMod m × ZMod m, (‖F u.1‖ ^ 2 * ‖F u.2‖ ^ 2) * (K (z-u.1)^2 * K (z'-u.2)^2) := by
  rw [energy_expand hk, energy_expand hk, Fintype.sum_prod_type, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

def weightedVolume (a : Fin 4 → ZMod m) (c : ZMod m) (K : ZMod m → ℝ) (F : ZMod m → ℂ) : ℝ :=
  ∑ t, ∏ j, energy K (fun v => F (a j * t + v)) *
                 energy K (fun v => F ((a j - c) * t + v))

lemma weightedVolume_le {K : ZMod m → ℝ} (hk : GramKernel K)
    (a : Fin 4 → ZMod m) (c : ZMod m) (F : ZMod m → ℂ) (hf : (∑ u, ‖F u‖^2) ≤ 1) :
    weightedVolume a c K F ≤ volume a c K := by
  let w (u : ZMod m × ZMod m) := ‖F u.1‖ ^ 2 * ‖F u.2‖ ^ 2
  let T (j : Fin 4) (t : ZMod m) (u : ZMod m × ZMod m) :=
      K (a j * t - u.1)^2 * K ((a j-c) * t - u.2)^2
  have hw : ∀ u, 0 ≤ w u := fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hw1 : (∑ u, w u) ≤ 1 := by
    unfold w
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    simpa only [one_mul] using mul_le_mul hf hf
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
  have hw2 : (∑ v : Fin 4 → ZMod m × ZMod m, ∏ j, w (v j)) ≤ 1 := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin 4 => ZMod m × ZMod m)
        (fun _ : Fin 4 => w), Finset.prod_const]
    exact pow_le_one₀ (Finset.sum_nonneg fun u _ => hw u) hw1
  have expand (t : ZMod m) :
      (∏ j, energy K (fun v => F (a j * t + v)) *
                 energy K (fun v => F ((a j - c) * t + v))) =
      ∑ v : Fin 4 → ZMod m × ZMod m, (∏ j, w (v j)) * ∏ j, T j t (v j) := by
    simp_rw [energy_pair_expand hk]
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun v _ => Finset.prod_mul_distrib
  unfold weightedVolume
  simp_rw [expand]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  calc
    _ ≤ ∑ v : Fin 4 → ZMod m × ZMod m, (∏ j, w (v j)) * volume a c K := by
      refine Finset.sum_le_sum fun v _ => ?_
      exact mul_le_mul_of_nonneg_left (translated_volume hk a c v)
        (Finset.prod_nonneg fun _ _ => hw _)
    _ ≤ volume a c K := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (volume_nonneg _ _ _) hw2

end Translation
end GreenNeg.Pair
end

noncomputable section
open Finset
open scoped BigOperators
namespace GreenNeg.Pair

/- The kernel counts differences of pairs of points in an integer box,
pushed forward to the cyclic group. We keep multiplicities even if the
generators satisfy relations. A short shift translates the first point of
each pair injectively into a larger box. -/

variable {m : ℕ}

section Auto

variable {X : Type} (D : Finset X) (key : X → ZMod m)

def fibre (z : ZMod m) : Finset (X × X) :=
  (D ×ˢ D).filter fun p => key p.1 - key p.2 = z

def ac (z : ZMod m) : ℝ := (fibre D key z).card

lemma mem_fibre {x : X × X} {z : ZMod m} :
    x ∈ fibre D key z ↔ (x.1 ∈ D ∧ x.2 ∈ D) ∧ key x.1 - key x.2 = z := by
  simp only [fibre, mem_filter, mem_product]

lemma ac_nonneg (z : ZMod m) : 0 ≤ ac D key z := Nat.cast_nonneg _

lemma card_le_ac_zero : (D.card : ℝ) ≤ ac D key 0 := by
  unfold ac
  refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun x => (x,x)) ?_ ?_)
  · intro x hx
    exact (mem_fibre _ _).2 ⟨⟨hx,hx⟩, sub_self _⟩
  · intro x _ y _ h
    exact (Prod.mk.inj h).1

lemma ac_gram [NeZero m] : GramKernel (ac D key) := by
  let v (x r : ZMod m) := ∑ i ∈ D, if x-key i = r then (1:ℝ) else 0
  refine ⟨ZMod m, inferInstance, v, ?_⟩
  intro x y
  dsimp only
  have hv (p q : ZMod m) :
      (∑ r : ZMod m, (if x-p = r then (1:ℝ) else 0) *
       (if y-q = r then (1:ℝ) else 0)) = if p-q = x-y then 1 else 0 := by
    have he : y - q = x - p ↔ p - q = x - y := by
      rw [sub_eq_sub_iff_add_eq_add, sub_eq_sub_iff_add_eq_add, add_comm y]
    simp [← he, show x-p = y-q ↔ y-q = x-p from eq_comm]
  simp only [ac, fibre, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, Finset.sum_product, v, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := D), Finset.sum_comm (s := univ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := univ)]
  exact Finset.sum_congr rfl fun j _ => (hv (key j) (key i)).symm

end Auto

section Boxes

variable {n : ℕ}

def seg (h : ℕ) : Finset ℤ := Finset.Icc (-(h:ℤ)) h
def words (n h : ℕ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => seg h
def box (n q h : ℕ) : Finset ((Fin n → ℤ) × ℤ) := words n h ×ˢ seg (q*h)

lemma mem_seg {z : ℤ} {h : ℕ} : z ∈ seg h ↔ z.natAbs ≤ h := by
  rw [seg, mem_Icc]
  omega

lemma card_seg (h : ℕ) : (seg h).card = 2*h+1 := by
  rw [seg, Int.card_Icc]
  omega

lemma mem_words {h : ℕ} {x : Fin n → ℤ} : x ∈ words n h ↔ ∀ i, (x i).natAbs ≤ h := by
  simp only [words, Fintype.mem_piFinset, mem_seg]

lemma card_words (n h : ℕ) : (words n h).card = (2*h+1)^n := by
  simp only [words, Fintype.card_piFinset, card_seg, Finset.prod_const, card_univ, Fintype.card_fin]

lemma card_box (n q h : ℕ) : (box n q h).card = (2*h+1)^n * (2*(q*h)+1) := by
  rw [box, Finset.card_product, card_words, card_seg]

lemma mem_box {q h : ℕ} {x : (Fin n → ℤ) × ℤ} :
    x ∈ box n q h ↔ (∀ i, (x.1 i).natAbs ≤ h) ∧ x.2.natAbs ≤ q*h := by
  simp only [box, mem_product, mem_words, mem_seg]

def wordVal (u : Fin n → ZMod m) (k : Fin n → ℤ) : ZMod m := ∑ i, k i • u i

def keyVal (u : Fin n → ZMod m) (x : (Fin n → ℤ) × ℤ) : ZMod m :=
  wordVal u x.1 + (x.2 : ZMod m)

lemma keyVal_add (u : Fin n → ZMod m) (x y : (Fin n → ℤ) × ℤ) :
    keyVal u (x + y) = keyVal u x + keyVal u y := by
  simp only [keyVal, wordVal, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul,
    Finset.sum_add_distrib, Int.cast_add]
  abel

lemma keyVal_sub (u : Fin n → ZMod m) (x y : (Fin n → ℤ) × ℤ) :
    keyVal u (x - y) = keyVal u x - keyVal u y := by
  simp only [keyVal, wordVal, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_smul,
    Finset.sum_sub_distrib, Int.cast_sub]
  abel

lemma box_of_short {q R : ℕ} {u : Fin n → ZMod m} {t : ZMod m} (ht : Short q R u t) :
    ∃ x ∈ box n q R, keyVal u x = t := by
  obtain ⟨k, hk, z, hz, he⟩ := ht
  exact ⟨(k,z), mem_box.mpr ⟨hk,hz⟩, he.symm⟩

lemma short_of_box {q R : ℕ} {x : (Fin n → ℤ) × ℤ} (u : Fin n → ZMod m)
    (hx : x ∈ box n q R) : Short q R u (keyVal u x) :=
  ⟨x.1, (mem_box.mp hx).1, x.2, (mem_box.mp hx).2, rfl⟩

lemma box_mono {q h H : ℕ} (n : ℕ) (hle : h ≤ H) : box n q h ⊆ box n q H := by
  intro x hx
  obtain ⟨h1,h2⟩ := mem_box.mp hx
  exact mem_box.mpr ⟨fun i => (h1 i).trans hle, h2.trans (Nat.mul_le_mul_left _ hle)⟩

lemma box_add {q h R : ℕ} {x y : (Fin n → ℤ) × ℤ}
    (hx : x ∈ box n q h) (hy : y ∈ box n q R) :
    x+y ∈ box n q (h+R) := by
  obtain ⟨h1,h2⟩ := mem_box.mp hx
  obtain ⟨h3,h4⟩ := mem_box.mp hy
  rw [mem_box, Nat.mul_add]
  exact ⟨fun i => (Int.natAbs_add_le _ _).trans (Nat.add_le_add (h1 i) (h3 i)),
    (Int.natAbs_add_le _ _).trans (Nat.add_le_add h2 h4)⟩

lemma box_sub {q h R : ℕ} {x y : (Fin n → ℤ) × ℤ}
    (hx : x ∈ box n q h) (hy : y ∈ box n q R) :
    x-y ∈ box n q (h+R) := by
  obtain ⟨h1,h2⟩ := mem_box.mp hx
  obtain ⟨h3,h4⟩ := mem_box.mp hy
  rw [mem_box, Nat.mul_add]
  exact ⟨fun i => (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (h1 i) (h3 i)),
    (Int.natAbs_sub_le _ _).trans (Nat.add_le_add h2 h4)⟩

def boxKernel (q h : ℕ) (u : Fin n → ZMod m) : ZMod m → ℝ :=
  ac (box n q h) (keyVal u)

lemma boxKernel_nonneg (q h : ℕ) (u : Fin n → ZMod m) (z : ZMod m) :
    0 ≤ boxKernel q h u z := ac_nonneg _ _ _

lemma boxKernel_gram [NeZero m] (q h : ℕ) (u : Fin n → ZMod m) :
    GramKernel (boxKernel q h u) := ac_gram _ _

lemma boxKernel_lower (q : ℕ) {h : ℕ} (hh : 1 ≤ h) (u : Fin n → ZMod m) :
    (q:ℝ) ≤ boxKernel q h u 0 := by
  have hD : q ≤ (box n q h).card := by
    rw [card_box]
    have hw : 1 ≤ (2*h+1)^n := Nat.one_le_pow _ _ (by omega)
    have ht : q ≤ q*h := Nat.le_mul_of_pos_right q hh
    exact (show q ≤ 2*(q*h)+1 by omega).trans (Nat.le_mul_of_pos_left _ hw)
  exact (Nat.cast_le.mpr hD).trans (card_le_ac_zero (box n q h) (keyVal u))

lemma boxKernel_support {q h : ℕ} {u : Fin n → ZMod m} {z : ZMod m}
    (hz : boxKernel q h u z ≠ 0) : Short q (h+h) u z := by
  have hpos : 0 < boxKernel q h u z := lt_of_le_of_ne (boxKernel_nonneg _ _ _ _) (Ne.symm hz)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  obtain ⟨⟨hx1,hx2⟩,he⟩ := (mem_fibre _ _).mp hx
  rw [← he, ← keyVal_sub]
  exact short_of_box u (box_sub hx1 hx2)

lemma boxKernel_shift {q R : ℕ} (h : ℕ) {u : Fin n → ZMod m} {t : ZMod m}
    (ht : Short q R u t) (z : ZMod m) :
    boxKernel q h u z ≤ boxKernel q (h+R) u (z+t) := by
  obtain ⟨x,hx,he⟩ := box_of_short ht
  unfold boxKernel ac
  refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun p => (p.1+x, p.2)) ?_ ?_)
  · intro p hp
    obtain ⟨⟨h1,h2⟩,hz⟩ := (mem_fibre _ _).mp hp
    refine (mem_fibre _ _).mpr ⟨⟨box_add h1 hx, box_mono n (Nat.le_add_right h R) h2⟩, ?_⟩
    dsimp only
    rw [keyVal_add, he, ← hz]
    abel
  · intro p _ p' _ hpp
    exact Prod.ext (add_right_cancel (Prod.mk.inj hpp).1) (Prod.mk.inj hpp).2

lemma cast_eq_of_seg {B : ℕ} (hm : 2*B < m) {x y : ℤ} (hx : x.natAbs ≤ B) (hy : y.natAbs ≤ B)
    (h : (x : ZMod m) = (y : ZMod m)) : x = y := by
  have hd := ((ZMod.intCast_eq_intCast_iff x y m).mp h).dvd
  have hs := Int.natAbs_sub_le y x
  have hlt : (y-x).natAbs < (m:ℤ).natAbs := by rw [Int.natAbs_natCast]; omega
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hlt)).symm

lemma boxKernel_upper {q h : ℕ} (hm : 2*(q*h) < m) (u : Fin n → ZMod m) (z : ZMod m) :
    boxKernel q h u z ≤ ↑(((2*h+1)^n * (2*(q*h)+1)) * (2*h+1)^n) := by
  have ht : (fibre (box n q h) (keyVal u) z).card ≤ ((box n q h) ×ˢ words n h).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p.1,p.2.1)) ?_ ?_
    · intro p hp
      obtain ⟨⟨h1,h2⟩,_⟩ := (mem_fibre _ _).mp hp
      exact Finset.mem_product.mpr ⟨h1, (Finset.mem_product.mp h2).1⟩
    · rintro ⟨x,y⟩ hp ⟨x',y'⟩ hp' e
      obtain ⟨ex,ey⟩ := Prod.mk.inj e
      dsimp only at ex ey
      subst x'
      obtain ⟨⟨_,h2⟩,he⟩ := (mem_fibre _ _).mp hp
      obtain ⟨⟨_,h2'⟩,he'⟩ := (mem_fibre _ _).mp hp'
      have hkey : keyVal u y = keyVal u y' := sub_right_injective (he.trans he'.symm)
      unfold keyVal at hkey
      rw [ey] at hkey
      have hyy := cast_eq_of_seg hm (mem_box.mp h2).2 (mem_box.mp h2').2 (add_left_cancel hkey)
      exact Prod.ext rfl (Prod.ext ey hyy)
  rw [Finset.card_product, card_box, card_words] at ht
  exact Nat.cast_le.mpr ht

end Boxes
end GreenNeg.Pair
end

noncomputable section
open Finset
open scoped BigOperators Classical
namespace GreenNeg.Pair

/- Compare the kernel volumes at consecutive scales. Their ratio cannot
exceed two at every step. The lower and upper bounds each contain q^16,
so the choice of scale is independent of the size of the cyclic group. -/

variable {m : ℕ} [NeZero m] {n : ℕ}

lemma volume_lower (a : Fin 4 → ZMod m) (c : ZMod m) (K : ZMod m → ℝ) :
    K 0 ^ 16 ≤ volume a c K := by
  unfold volume
  refine le_trans ?_ (Finset.single_le_sum
      (fun _ _ => Finset.prod_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Finset.mem_univ (0 : ZMod m)))
  simp only [mul_zero, Finset.prod_const, card_univ, Fintype.card_fin]
  exact le_of_eq (by ring)

lemma volume_upper (a : Fin 4 → ZMod m) (c : ZMod m) (K : ZMod m → ℝ)
    (hk : ∀ z, 0 ≤ K z) {C : ℝ} (hC : ∀ z, K z ≤ C)
    {T : Finset (ZMod m)}
    (ht : ∀ t, K (a 0 * t) ≠ 0 → K (a 1 * t) ≠ 0 → t ∈ T) :
    volume a c K ≤ T.card * C^16 := by
  let g (t : ZMod m) (j : Fin 4) := K (a j*t)^2 * K ((a j-c)*t)^2
  have heq : volume a c K = ∑ t ∈ T, ∏ j, g t j := by
    refine (Finset.sum_subset (s₁ := T) (s₂ := univ)
      (f := fun t => ∏ j, g t j) (Finset.subset_univ _) ?_).symm
    intro t _ h
    by_cases hz : K (a 0 * t) = 0
    · exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [g,hz])
    · have ho : K (a 1 * t) = 0 := by_contra fun h' => h (ht t hz h')
      exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp [g,ho])
  rw [heq, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun t _ => ?_
  calc
    _ ≤ ∏ _j : Fin 4, C^2 * C^2 :=
      Finset.prod_le_prod (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (fun _ _ => mul_le_mul (pow_le_pow_left₀ (hk _) (hC _) 2)
          (pow_le_pow_left₀ (hk _) (hC _) 2) (sq_nonneg _) (sq_nonneg _))
    _ = _ := by
      rw [Finset.prod_const, card_univ, Fintype.card_fin]
      ring

lemma centre_cover {q L : ℕ} {a : ZMod m} (hg : GridOK q L a)
    (u : Fin n → ZMod m) {R : ℕ} (hR : R ≤ L^40) :
    ∃ T : Finset (ZMod m),
      (∀ t, Short q R u t → Short q R u (a*t) → t ∈ T) ∧
      T.card ≤ ((2*R+1)^n * (2*R+1)^n) * (1024*(R+1)) := by
  let G (p : (Fin n → ℤ) × (Fin n → ℤ)) :=
    univ.filter fun t => Near (q*R) (t - wordVal u p.1) ∧ Near (q*R) (a*t - wordVal u p.2)
  let S := (words n R ×ˢ words n R)
  refine ⟨S.biUnion G, ?_, ?_⟩
  · rintro t ⟨x,hx,z,hz,he⟩ ⟨y,hy,z',hz',he'⟩
    refine Finset.mem_biUnion.mpr ⟨(x,y), Finset.mem_product.mpr
       ⟨mem_words.mpr hx, mem_words.mpr hy⟩, Finset.mem_filter.mpr
       ⟨Finset.mem_univ _, ⟨z,hz,?_⟩, ⟨z',hz',?_⟩⟩⟩
    · simp only [he, wordVal, add_sub_cancel_left]
    · simp only [he', wordVal, add_sub_cancel_left]
  · refine Finset.card_biUnion_le.trans ?_
    have h := Finset.sum_le_card_nsmul S (fun p => (G p).card) (1024*(R+1))
       (fun p _ => hg R hR _ _)
    simpa only [S, Finset.card_product, card_words, smul_eq_mul] using h

lemma boxKernel_v_upper {q L h : ℕ} (u : Fin n → ZMod m)
    {a : Fin 4 → ZMod m} (c : ZMod m) (ha : a 0 = 1) (hg : GridOK q L (a 1))
    (hR : h + h ≤ L^40) (hm : 2*(q*h) < m) {P : ℕ}
    (hP : (2*(h+h)+1)^n ≤ P) (hP' : 2*(h+h)+1 ≤ P)
    (hP'' : 1024 ≤ P) (hq : 1 ≤ q) :
    volume a c (boxKernel q h u) ≤ (P:ℝ)^52 * (q:ℝ)^16 := by
  obtain ⟨T,hT,hcard⟩ := centre_cover hg u hR
  have hnum : T.card ≤ P^4 := by
    refine hcard.trans ?_
    calc
      _ ≤ (P*P)*(P*P) :=
          Nat.mul_le_mul (Nat.mul_le_mul hP hP)
            (Nat.mul_le_mul hP'' (by omega))
      _ = _ := by ring
  have hbound : ∀ z, boxKernel q h u z ≤ (P:ℝ)^3 * q := by
    intro z
    refine (boxKernel_upper hm u z).trans ?_
    have hs : (2*h+1)^n ≤ P := (Nat.pow_le_pow_left (by omega) n).trans hP
    have hx : 2*(q*h)+1 ≤ P*q := by
      calc
        _ ≤ (2*h+1)*q := by nlinarith
        _ ≤ P*q := Nat.mul_le_mul_right _ (by omega)
    have hi : ((2*h+1)^n * (2*(q*h)+1)) * (2*h+1)^n ≤ P^3*q := by
      refine (Nat.mul_le_mul (Nat.mul_le_mul hs hx) hs).trans ?_
      exact le_of_eq (by ring)
    exact_mod_cast hi
  refine (volume_upper a c _ (boxKernel_nonneg q h u) hbound (T := T) ?_).trans ?_
  · intro t h0 h1
    rw [ha,one_mul] at h0
    exact hT t (boxKernel_support h0) (boxKernel_support h1)
  · calc
      _ ≤ (P:ℝ)^4 * ((P:ℝ)^3 * (q:ℝ))^16 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
      _ = _ := by ring

lemma scale_arithmetic {L i : ℕ} (hL : 8 ≤ L) (hi : i ≤ L^12) (hn : n ≤ L^4) :
    let h := 1 + i * L^4
    let P := 2^(L^8)
    h + h ≤ L^24 ∧ (2*(h+h)+1)^n ≤ P ∧ 2*(h+h)+1 ≤ P ∧
       1024 ≤ P ∧ L^24 < L^60 ∧ P^52 < (2:ℕ)^(L^12) := by
  intro h P
  have hL' : 1 < L := by omega
  have hL0 : 0 < L := by omega
  have hp : L^3 ≥ 20 := by
    exact (show 20 ≤ 8^3 by decide).trans (Nat.pow_le_pow_left hL 3)
  have h16 : i * L^4 ≤ L^16 := by
    rw [show (16:ℕ) = 12+4 by rfl, pow_add]
    exact Nat.mul_le_mul_right _ hi
  have h20 : 2*(h+h)+1 ≤ L^20 := by
    have ht : 9 ≤ L^4 := by
      exact (show 9 ≤ 8^4 by decide).trans (Nat.pow_le_pow_left hL 4)
    have hu := Nat.mul_le_mul_left (L^16) ht
    have hv : 1 ≤ L^16 := Nat.one_le_pow _ _ hL0
    rw [show (20:ℕ) = 16+4 by rfl, pow_add]
    dsimp only [h]
    omega
  have hx (j : ℕ) (hj : j ≤ L^4) : (2*(h+h)+1)^j ≤ P := by
    calc
      _ ≤ (L^20)^j := Nat.pow_le_pow_left h20 _
      _ ≤ ((2^L)^20)^j := Nat.pow_le_pow_left (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) _
      _ = 2^(L*20*j) := by simp only [pow_mul]
      _ ≤ P := Nat.pow_le_pow_right (by decide) <| calc
        _ ≤ L*L^3*L^4 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) hj
        _ = L^8 := by ring
  have h24 : L^20 ≤ L^24 := Nat.pow_le_pow_right hL0 (by decide)
  refine ⟨(show h+h ≤ 2*(h+h)+1 by omega).trans (h20.trans h24),
    hx _ hn, by simpa using hx 1 (Nat.one_le_pow _ _ hL0), ?_,
    Nat.pow_lt_pow_right hL' (by decide), ?_⟩
  · have ht : 10 ≤ L^8 := by
      exact (show 10 ≤ 8^8 by decide).trans (Nat.pow_le_pow_left hL 8)
    exact (show 1024 ≤ 2^10 by decide).trans (Nat.pow_le_pow_right (by decide) ht)
  · unfold P
    rw [← pow_mul, show (12:ℕ) = 8+4 by rfl, pow_add]
    refine Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left ?_ (by positivity))
    exact (show 52 < 8^4 by decide).trans_le (Nat.pow_le_pow_left hL 4)

lemma scale_pigeonhole {V : ℕ → ℝ} {P J q : ℕ} (hq : 0 < q)
    (hP : P^52 < 2^J)
    (hlo : (q:ℝ)^16 ≤ V 0)
    (hhi : V J ≤ (P:ℝ)^52 * (q:ℝ)^16) :
    ∃ i < J, V (i+1) ≤ 2 * V i := by
  by_contra! hh
  have hx : ∀ i ≤ J, (2:ℝ)^i * (q:ℝ)^16 ≤ V i := by
    intro i
    induction i with
    | zero => simpa using fun _ : (0:ℕ) ≤ J => hlo
    | succ i ih =>
      intro hi
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)).trans (hh i hi).le
  have hP' : (P:ℝ)^52 < (2:ℝ)^J := by exact_mod_cast hP
  exact not_lt_of_ge ((hx _ le_rfl).trans hhi) (mul_lt_mul_of_pos_right hP' (by positivity))

structure Kernel (a : Fin 4 → ZMod m) (c : ZMod m) (core support : ZMod m → Prop) where
  K : ZMod m → ℝ
  K₀ : ZMod m → ℝ
  hK : ∀ z, 0 ≤ K z
  hK₀ : ∀ z, 0 ≤ K₀ z
  gram : GramKernel K
  gram₀ : GramKernel K₀
  pos : 0 < volume a c K
  ratio : volume a c K ≤ 2 * volume a c K₀
  hs : ∀ z, K z ≠ 0 → support z
  shift : ∀ t, core t → ∀ z, K₀ z ≤ K (z+t)

lemma kernel_exists {q N L : ℕ} (hL : 8 ≤ L) (hm : m = q*N) (hq : 16 ≤ q)
    (hN : L^60 ≤ N) {a : Fin 4 → ZMod m} (c : ZMod m) (ha : a 0 = 1)
    (hg : GridOK q L (a 1)) (hn : n ≤ L^4) (u : Fin n → ZMod m) :
    Nonempty (Kernel a c (Short q (L^4) u) (Short q (L^24) u)) := by
  let h (i : ℕ) := 1 + i * L^4
  let P : ℕ := 2^(L^8)
  let V (i : ℕ) := volume a c (boxKernel q (h i) u)
  have hq0 : 0 < q := by omega
  have vlo (i : ℕ) : (q:ℝ)^16 ≤ V i :=
    (pow_le_pow_left₀ (Nat.cast_nonneg q)
      (boxKernel_lower q (h := h i) (by unfold h; omega) u) 16).trans (volume_lower _ _ _)
  obtain ⟨h24, hs, hr, hp, hlt, hbig⟩ := scale_arithmetic hL (i := L^12) le_rfl hn
  change h (L^12) + h (L^12) ≤ L^24 at h24
  have hmod : 2*(q*h (L^12)) < m := by
    rw [hm, mul_left_comm 2, two_mul]
    exact Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt h24 (hlt.trans_le hN)) hq0
  have vhi : V (L^12) ≤ (P:ℝ)^52 * (q:ℝ)^16 :=
    boxKernel_v_upper u c ha hg (h24.trans (Nat.pow_le_pow_right (by omega) (by decide)))
      hmod hs hr hp hq0
  obtain ⟨i,hi,hv⟩ := scale_pigeonhole hq0 hbig (vlo 0) vhi
  refine ⟨⟨boxKernel q (h (i+1)) u, boxKernel q (h i) u, boxKernel_nonneg _ _ _,
      boxKernel_nonneg _ _ _, boxKernel_gram _ _ _, boxKernel_gram _ _ _,
      lt_of_lt_of_le (by positivity) (vlo _), hv, ?_, ?_⟩⟩
  · intro z hz
    have hbound : h (i+1)+h (i+1) ≤ L^24 := (scale_arithmetic hL (i := i+1) hi hn).1
    obtain ⟨x,hx,he⟩ := box_of_short (boxKernel_support hz)
    rw [← he]
    exact short_of_box u (box_mono _ hbound hx)
  · intro t ht z
    rw [show h (i+1) = h i + L^4 by simp only [h, add_mul, one_mul, add_assoc]]
    exact boxKernel_shift _ ht z

end GreenNeg.Pair
end

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
namespace GreenNeg.Pair

/- Fourier expansion of the four copies of each coefficient pair. The extra
frequency translates both factors together and leaves the coefficient row
unchanged. Orthogonality gives zero for an avoiding colour class. -/

variable {m : ℕ} [NeZero m]

lemma char_sum {I : Type} (s : Finset I) (f : I → ZMod m) :
    (∏ i ∈ s, ZMod.stdAddChar (f i)) = ZMod.stdAddChar (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, AddChar.map_add_eq_mul]

lemma prod_four_sum {I : Type} [Fintype I] (g : Fin 4 → I → ℂ) :
    (∏ j, (∑ x, g j x)^4) =
       ∑ p : Fin 4 → Fin 4 → I, ∏ j, ∏ i, g j (p j i) := by
  have expand (j : Fin 4) : (∑ x, g j x)^4 = ∑ v : Fin 4 → I, ∏ i, g j (v i) := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (Fintype.prod_sum (κ := fun _ : Fin 4 => I) (fun _ : Fin 4 => g j))
  simp_rw [expand]
  exact Fintype.prod_sum _

lemma orthog_avoiding {I : Type} [Fintype I] (w : I → ℂ) (B : Fin 4 → I → ZMod m)
    (h : ∀ p : Fin 4 → Fin 4 → I, (∀ j i, w (p j i) ≠ 0) →
        (∑ j, ∑ i, B j (p j i)) ≠ 0) :
    (∑ t : ZMod m, ∏ j, (∑ x, w x * ZMod.stdAddChar (t * B j x))^4) = 0 := by
  simp_rw [prod_four_sum (fun j x => w x * ZMod.stdAddChar (_ * B j x))]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun p _ => ?_
  simp_rw [Finset.prod_mul_distrib, char_sum, ← Finset.mul_sum, orthog]
  by_cases hz : (∏ j, ∏ i, w (p j i)) = 0
  · rw [hz,zero_mul]
  · have hw (j i : Fin 4) : w (p j i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hz j (mem_univ _)) i (mem_univ _)
    rw [ite_eq_right (h p hw),mul_zero]

abbrev Triple (m : ℕ) := ZMod m × ZMod m × ZMod m

def tripleW (K : ZMod m → ℝ) (f : ZMod m → ℂ) (p : Triple m) : ℂ :=
    K p.1 * ((f p.2.1 / (m:ℂ)) * (conj (f p.2.2) / (m:ℂ))) *
       ZMod.stdAddChar (p.1*(p.2.1 - p.2.2))

def tripleB (a c : ZMod m) (p : Triple m) : ZMod m :=
    a * p.2.1 + (c-a) * p.2.2

lemma corr_expand (K : ZMod m → ℝ) (f : ZMod m → ℂ) (a c t : ZMod m) :
    corr K (fun v => FT f (a*t + v)) (fun v => FT f ((a-c)*t + v)) =
      ∑ p : Triple m, tripleW K f p * ZMod.stdAddChar (t * tripleB a c p) := by
  simp only [corr, FT, map_div₀, map_natCast, map_sum, map_mul, char_conj,
    Finset.sum_div, Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  dsimp only [tripleW, tripleB]
  rw [mul_assoc _ (ZMod.stdAddChar _) (ZMod.stdAddChar _), ← AddChar.map_add_eq_mul]
  have he : v*(x-y) + t*(a*x + (c-a)*y) =
      (a*t+v)*x + -(((a-c)*t+v)*y) := by ring
  rw [he, AddChar.map_add_eq_mul]
  ring

lemma avoid_sum_zero (K : ZMod m → ℝ) (a : Fin 4 → ZMod m) (c : ZMod m)
    (E : ZMod m → Prop) (w : ZMod m → ℝ) (ha : Avoid a c E) :
    (∑ t : ZMod m, ∏ j,
      (corr K (fun v => FT (Normal w E) (a j*t + v))
              (fun v => FT (Normal w E) ((a j-c)*t + v))) ^ 4) = 0 := by
  simp_rw [corr_expand]
  apply orthog_avoiding (tripleW K (Normal w E)) (fun j => tripleB (a j) c)
  intro p hp
  refine ha (fun j i => (p j i).2.1) (fun j i => (p j i).2.2) ?_ ?_
  · intro j i
    by_contra hx
    exact hp j i (by simp [tripleW, Normal, hx])
  · intro j i
    by_contra hy
    exact hp j i (by simp [tripleW, Normal, hy])

end GreenNeg.Pair
end

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate Classical
namespace GreenNeg.Pair

/- Compare the complex product in the avoidance identity with its
nonnegative analogue. A small mass controls the whole product. If all masses
are large, the translated L² differences control the error instead. -/

section Comparison
variable {ι : Type} [Fintype ι]

lemma mass_one (Ω : Finset ι) (f : ι → ℂ) (hf : (∑ i, ‖f i‖^2) ≤ 1) : mass Ω f ≤ 1 :=
  (Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)).trans hf

lemma prod_comparison {K : ι → ℝ} (hk : ∀ i, 0 ≤ K i)
    (Ω : Finset ι) (hs : ∀ i, i ∉ Ω → K i = 0)
    (f g : Fin 4 → ι → ℂ)
    (hf : ∀ j, (∑ i, ‖f j i‖ ^ 2) ≤ 1)
    (hg : ∀ j, (∑ i, ‖g j i‖ ^ 2) ≤ 1)
    {ε : ℝ} (he : 0 ≤ ε)
    (halt : (∀ j, ε^4 < mass Ω (f j) ∧ ε^4 < mass Ω (g j)) →
              ∀ j, (∑ i, ‖f j i - g j i‖ ^ 2) ≤ ε^4) :
    ‖(∏ j, corr K (f j) (g j) ^ 4) - (↑(∏ j, upper K (f j) (g j)^4) : ℂ)‖ ≤
      (2*ε^4+32*ε) * ∏ j, energy K (f j) * energy K (g j) := by
  let A (j : Fin 4) := corr K (f j) (g j)^4
  let U (j : Fin 4) := upper K (f j) (g j)^4
  let B (j : Fin 4) := (U j : ℂ)
  let W (j : Fin 4) := energy K (f j) * energy K (g j)
  have hW (j : Fin 4) : 0 ≤ W j := mul_nonneg (energy_nonneg _ _) (energy_nonneg _ _)
  have hA (j : Fin 4) : ‖A j‖ ≤ U j := by
    rw [show A j = corr K (f j) (g j)^4 by rfl, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_corr_le_upper hk _ _) 4
  have hB (j : Fin 4) : ‖B j‖ ≤ U j :=
    le_of_eq (Complex.norm_of_nonneg
      (pow_nonneg (upper_nonneg hk _ _) 4))
  have hU (j : Fin 4) : U j ≤ W j := by
    refine (upper_four K Ω hs (f j) (g j)).trans ?_
    apply mul_le_of_le_one_left (hW j)
    exact (mul_le_of_le_one_left (mass_nonneg Ω _) (mass_one Ω _ (hf j))).trans
      (mass_one Ω _ (hg j))
  have hp : 0 ≤ ∏ j, W j := Finset.prod_nonneg fun j _ => hW _
  rw [Complex.ofReal_prod]
  change ‖(∏ j, A j) - ∏ j, B j‖ ≤ (2*ε^4+32*ε) * ∏ j, W j
  by_cases hx : ∀ j, ε^4 < mass Ω (f j) ∧ ε^4 < mass Ω (g j)
  · have hD (j : Fin 4) : ‖A j - B j‖ ≤ 8 * ε * W j := by
      unfold A B U W
      rw [Complex.ofReal_pow]
      exact corr_pow_err hk _ _ (hf j) (hU j) he (halt hx j)
    refine (prod_err hW (fun j => (hA j).trans (hU j)) (fun j => (hB j).trans (hU j))
      (by positivity) hD univ).trans (mul_le_mul_of_nonneg_right ?_ hp)
    rw [card_univ,Fintype.card_fin]
    norm_num
    nlinarith [sq_nonneg (ε^2)]
  · obtain ⟨j,hj⟩ := not_forall.mp hx
    have hl : U j ≤ ε ^ 4 * W j := by
      refine (upper_four K Ω hs (f j) (g j)).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (hW j)
      by_cases h₁ : ε^4 < mass Ω (f j)
      · exact (mul_le_of_le_one_left (mass_nonneg Ω _) (mass_one Ω _ (hf j))).trans
          (le_of_not_gt fun h₂ => hj ⟨h₁,h₂⟩)
      · exact (mul_le_of_le_one_right (mass_nonneg Ω _) (mass_one Ω _ (hg j))).trans
          (le_of_not_gt h₁)
    refine (prod_err_small hA hB hU (by positivity) (mem_univ j) hl).trans
      (mul_le_mul_of_nonneg_right ?_ hp)
    exact le_add_of_nonneg_right (by positivity)

/-- A large portion of the first factor, on which the kernel is large,
also controls the weighted product when the two factors are close. -/
lemma upper_large {K : ι → ℝ} (hk : ∀ i, 0 ≤ K i)
    (f g : ι → ℂ) (Ω : Finset ι) {b ε γ : ℝ} (hb : 0 ≤ b)
    (hΩ : ∀ i ∈ Ω, b ≤ K i) (hm : γ ≤ mass Ω f)
    (hf : (∑ i, ‖f i‖ ^ 2) ≤ 1)
    (hd : (∑ i, ‖f i - g i‖ ^ 2) ≤ ε^4) :
    (γ - ε^2) * b ≤ upper K f g := by
  have hE : (∑ i ∈ Ω, ‖f i‖ * ‖f i-g i‖) ≤ ε^2 := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by decide) (sq_nonneg _) ?_
    refine (Finset.sum_mul_sq_le_sq_mul_sq Ω _ _).trans ?_
    rw [←pow_mul]
    refine (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (mass_one Ω f hf)).trans ?_
    exact (Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)).trans hd
  have hM : γ ≤ (∑ i ∈ Ω, ‖f i‖ * ‖g i‖) + ε^2 := by
    refine hm.trans (le_trans ?_ (add_le_add le_rfl hE))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [pow_two, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    linarith only [norm_sub_norm_le (f i) (g i)]
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hM) hb).trans ?_
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg
      (s := Ω) (f := fun i => K i * (‖f i‖ * ‖g i‖))
      (fun i => mul_nonneg (hk i) (mul_nonneg (norm_nonneg _) (norm_nonneg _))))
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hΩ i hi)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

lemma upper_swap (K : ι → ℝ) (f g : ι → ℂ) : upper K f g = upper K g f := by
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm ‖f i‖]

end Comparison

section Large
variable {m : ℕ} [NeZero m]
variable {a : Fin 4 → ZMod m} {c : ZMod m} {core support : ZMod m → Prop}
variable (k : Kernel a c core support)

def shiftF (F : ZMod m → ℂ) (z : ZMod m) : ZMod m → ℂ := fun v => F (z+v)

lemma shift_one {F : ZMod m → ℂ} (hf : (∑ v, ‖F v‖^2) ≤ 1) (z : ZMod m) :
    (∑ v, ‖shiftF F z v‖^2) ≤ 1 := by
  simpa only [Equiv.coe_addLeft, shiftF] using
    (Equiv.sum_comp (Equiv.addLeft z) (fun v => ‖F v‖^2)).trans_le hf

lemma piece_mass (F : ZMod m → ℂ) (P : ZMod m → Prop) :
    Piece F P = mass (univ.filter P) F := by
  simp only [Piece, mass, Finset.sum_filter]

lemma shift_mass (F : ZMod m → ℂ) (z : ZMod m) (P : ZMod m → Prop) :
    Piece F P = mass (univ.filter fun v => P (z+v)) (shiftF F z) := by
  rw [Piece,mass,Finset.sum_filter]
  exact (Equiv.sum_comp (Equiv.addLeft z) (fun v => if P v then ‖F v‖^2 else 0)).symm

lemma Kernel.near (z v : ZMod m) (hv : core (z+v)) : k.K₀ z ≤ k.K v := by
  simpa only [k.gram₀.even,neg_add_cancel_left] using k.shift (z+v) hv (-z)

lemma Kernel.mass_le (F : ZMod m → ℂ) {z : ZMod m} (hz : k.K₀ z ≠ 0) :
    Piece F core ≤ Piece (shiftF F z) support := by
  rw [shift_mass F z, piece_mass]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro v hv
  refine Finset.mem_filter.mpr ⟨mem_univ _, k.hs v ?_⟩
  exact ne_of_gt ((lt_of_le_of_ne (k.hK₀ z) (Ne.symm hz)).trans_le
      (k.near z v (Finset.mem_filter.mp hv).2))

lemma Kernel.shift_lower (F : ZMod m → ℂ) (hf : (∑ v, ‖F v‖^2) ≤ 1)
    {γ ε : ℝ} (hγ : γ ≤ Piece F core)
    {z z' : ZMod m} (hd : (∑ v, ‖shiftF F z v - shiftF F z' v‖^2) ≤ ε^4) :
    (γ - ε^2) * k.K₀ z ≤ upper k.K (shiftF F z) (shiftF F z') := by
  rw [shift_mass F z] at hγ
  exact upper_large k.hK _ _ _ (k.hK₀ z)
    (fun v hv => k.near z v (Finset.mem_filter.mp hv).2) hγ (shift_one hf z) hd

lemma Kernel.shift_lower_four (F : ZMod m → ℂ) (hf : (∑ v, ‖F v‖^2) ≤ 1)
    {γ ε : ℝ} (hγ : γ ≤ Piece F core) (he : ε^2 ≤ γ)
    {z z' : ZMod m} (hd : (∑ v, ‖shiftF F z v - shiftF F z' v‖^2) ≤ ε^4) :
    (γ - ε^2)^4 * (k.K₀ z ^ 2 * k.K₀ z' ^ 2) ≤ upper k.K (shiftF F z) (shiftF F z') ^ 4 := by
  have hd' : (∑ v, ‖shiftF F z' v - shiftF F z v‖^2) ≤ ε^4 := by
    simp_rw [norm_sub_rev (shiftF F z' _) (shiftF F z _)]
    exact hd
  have hz := k.shift_lower F hf hγ hd
  have hz' := k.shift_lower F hf hγ hd'
  rw [upper_swap k.K (shiftF F z')] at hz'
  have h := mul_le_mul hz hz' (mul_nonneg (sub_nonneg.mpr he) (k.hK₀ z'))
    (upper_nonneg k.hK _ _)
  have hh := pow_le_pow_left₀
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr he) (k.hK₀ z))
      (mul_nonneg (sub_nonneg.mpr he) (k.hK₀ z'))) h 2
  calc
    _ = (((γ - ε^2) * k.K₀ z) * ((γ - ε^2) * k.K₀ z'))^2 := by ring
    _ ≤ _ := hh
    _ = _ := by ring

end Large

end GreenNeg.Pair
end

noncomputable section
open Finset Filter
open scoped BigOperators Classical
namespace GreenNeg.Pair

/- If no frequency is detected, the nonnegative sum is small by the
comparison estimate. On the other hand, the core contributes a fixed fraction
of the volume at the preceding scale. These estimates contradict each other. -/

lemma choose_eps {γ : ℝ} (hg : 0 < γ) :
    ∃ ε : ℝ, 0 < ε ∧ ε^2 ≤ γ ∧ ε^4 < γ ∧
      2*(2*ε^4 + 32*ε) < (γ - ε^2)^16 := by
  let ε := min (min (1/2 : ℝ) (γ/2)) ((γ/2)^16 / 200)
  have he : 0 < ε := by unfold ε; positivity
  have h1 : ε ≤ 1/2 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : ε ≤ γ/2 := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : ε ≤ (γ/2)^16 / 200 := min_le_right _ _
  have hs : ε^2 ≤ ε := by nlinarith
  have ht : ε^4 ≤ ε := by nlinarith [pow_le_pow_left₀ (sq_nonneg _) hs 2]
  refine ⟨ε, he, by linarith, by linarith, ?_⟩
  exact lt_of_lt_of_le (show 2*(2*ε^4 + 32*ε) < (γ/2)^16 by linarith)
    (pow_le_pow_left₀ (by positivity) (by linarith) _)

section Detect
variable {m : ℕ} [NeZero m] {a : Fin 4 → ZMod m} {c : ZMod m}
variable {core support : ZMod m → Prop}

def uVol (a : Fin 4 → ZMod m) (c : ZMod m) (K : ZMod m → ℝ) (F : ZMod m → ℂ) : ℝ :=
  ∑ t, ∏ j, upper K (shiftF F (a j*t)) (shiftF F ((a j-c)*t)) ^ 4

def gap (F : ZMod m → ℂ) (z z' : ZMod m) : ℝ :=
  ∑ v, ‖shiftF F z v - shiftF F z' v‖ ^ 2

def NoDetection (a : Fin 4 → ZMod m) (c : ZMod m) (support : ZMod m → Prop)
    (F : ZMod m → ℂ) (ε : ℝ) : Prop :=
    ∀ t, (∀ j, ε^4 < Piece (shiftF F (a j*t)) support ∧
                 ε^4 < Piece (shiftF F ((a j-c)*t)) support) →
      ∀ j, gap F (a j*t) ((a j-c)*t) ≤ ε^4

lemma uVol_lower (k : Kernel a c core support) {F : ZMod m → ℂ}
    (hf : (∑ v, ‖F v‖^2) ≤ 1) {γ ε : ℝ}
    (hγ : γ ≤ Piece F core) (he : ε^2 ≤ γ) (hel : ε^4 < γ)
    (hnd : NoDetection a c support F ε) :
    (γ - ε^2)^16 * volume a c k.K₀ ≤ uVol a c k.K F := by
  rw [volume, Finset.mul_sum, uVol]
  refine Finset.sum_le_sum fun t _ => ?_
  let B (j : Fin 4) := k.K₀ (a j*t)^2 * k.K₀ ((a j-c)*t)^2
  by_cases hz : (∏ j, B j) = 0
  · change (γ - ε^2)^16 * (∏ j, B j) ≤ _
    rw [hz, mul_zero]
    exact Finset.prod_nonneg (fun _ _ => pow_nonneg (upper_nonneg k.hK _ _) 4)
  have hD := hnd t (fun j => by
    obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hz j (mem_univ _))
    refine ⟨(hel.trans_le hγ).trans_le (k.mass_le F ?_),
            (hel.trans_le hγ).trans_le (k.mass_le F ?_)⟩
    · exact fun h => hx (by simp [h])
    · exact fun h => hy (by simp [h]))
  calc
    _ = ∏ j, (γ - ε^2)^4 * B j := by
      rw [Finset.prod_mul_distrib (g:=B), Finset.prod_const, card_univ, Fintype.card_fin, ← pow_mul]
    _ ≤ _ := Finset.prod_le_prod
        (fun j _ => mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
        (fun j _ => k.shift_lower_four F hf hγ he (hD j))

lemma uVol_upper (k : Kernel a c core support) {F : ZMod m → ℂ}
    (hf : (∑ v, ‖F v‖^2) ≤ 1) {ε : ℝ} (he : 0 ≤ ε)
    (hnd : NoDetection a c support F ε)
    (hz : (∑ t, ∏ j, corr k.K (shiftF F (a j*t)) (shiftF F ((a j-c)*t))^4) = 0) :
    uVol a c k.K F ≤ (2*ε^4+32*ε) * volume a c k.K := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (weightedVolume_le k.gram a c F hf) (by positivity))
  let U (t : ZMod m) := ∏ j, upper k.K (shiftF F (a j*t)) (shiftF F ((a j-c)*t))^4
  let A (t : ZMod m) := ∏ j, corr k.K (shiftF F (a j*t)) (shiftF F ((a j-c)*t))^4
  have h0 : 0 ≤ ∑ t, U t :=
    Finset.sum_nonneg fun t _ => Finset.prod_nonneg fun j _ =>
      pow_nonneg (upper_nonneg k.hK _ _) 4
  have heq : uVol a c k.K F = ‖∑ t, (A t - (U t : ℂ))‖ := by
    change (∑ t, A t) = 0 at hz
    rw [Finset.sum_sub_distrib, hz, zero_sub, norm_neg, ← Complex.ofReal_sum,
        Complex.norm_of_nonneg h0]
    rfl
  rw [heq, weightedVolume, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  apply prod_comparison k.hK (univ.filter support) (fun i hi => by
    exact by_contra fun hne => hi (mem_filter.mpr ⟨mem_univ _, k.hs i hne⟩))
    (fun j => shiftF F (a j*t)) (fun j => shiftF F ((a j-c)*t))
    (fun j => shift_one hf _) (fun j => shift_one hf _) he
  intro hall
  apply hnd t
  simpa only [piece_mass] using hall

lemma detect (k : Kernel a c core support) (E : ZMod m → Prop) (w : ZMod m → ℝ)
    (havoid : Avoid a c E) (hw : 0 < SqTotal w) {γ ε : ℝ}
    (he : 0 < ε) (he₂ : ε^2 ≤ γ) (he₄ : ε^4 < γ)
    (hsmall : 2*(2*ε^4 + 32*ε) < (γ - ε^2)^16)
    (hγ : γ ≤ Piece (FT (Normal w E)) core) :
    ∃ t, ε^4 < Energy w (c*t) ∧
      ∀ j, ε^4 < Piece (shiftF (FT (Normal w E)) (a j*t)) support ∧
           ε^4 < Piece (shiftF (FT (Normal w E)) ((a j-c)*t)) support := by
  by_contra! hcontra
  have hno : NoDetection a c support (FT (Normal w E)) ε := by
    intro t hall j
    have hle : Energy w (c*t) ≤ ε^4 := by
      by_contra! hx
      obtain ⟨i,hi⟩ := hcontra t hx
      exact (not_lt_of_ge (hi (hall i).1)) (hall i).2
    refine (FT_diff_normal_le w E hw (a j*t) ((a j-c)*t)).trans ?_
    rw [show a j*t - (a j-c)*t = c*t by ring]
    exact hle
  have hf := FT_sq_normal_le w E hw
  have hlo := uVol_lower k hf hγ he₂ he₄ hno
  have hup := uVol_upper k hf he.le hno (avoid_sum_zero k.K a c E w havoid)
  have hkpos : 0 < volume a c k.K₀ := by linarith [k.pos,k.ratio]
  have ht := mul_le_mul_of_nonneg_left k.ratio
    (show 0 ≤ 2*ε^4+32*ε by positivity)
  apply not_lt_of_ge (hlo.trans (hup.trans ht))
  rw [← mul_assoc, mul_comm _ (2:ℝ)]
  exact mul_lt_mul_of_pos_right hsmall hkpos

end Detect
end GreenNeg.Pair

namespace GreenNeg
open Pair
theorem pairedDetection : PairedDetection := by
  intro γ hγ
  obtain ⟨ε,he,he₂,he₄,hsmall⟩ := choose_eps hγ
  refine ⟨ε^4, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (8:ℕ)] with L hL
  intro q N m hm hmq hq hN a c ha hg n hn u E w hav hw hf
  obtain ⟨k⟩ := kernel_exists hL hmq hq hN c ha hg hn u
  obtain ⟨t,ht,hj⟩ := detect k E w hav hw he he₂ he₄ hsmall hf
  exact ⟨t,ht, fun j => (hj j).1, (hj 0).2⟩

end GreenNeg
end

/- ## 5. Choosing one probability vector

For each probability vector p, at least one frequency s is detected. This
condition is open in p, as all the threshold inequalities are strict.
We need a p for which every s with p(s) > 0 is detected at that very p.
The cubical parity argument below proves the covering lemma `Cube.pick`.
-/

noncomputable section
open Finset Filter
open scoped Classical
namespace GreenNeg.Cube

/- A cubical covering lemma. A parity is assigned to each box and list
   of colours. Subdivision in one direction preserves the boundary rule. -/
variable {ι : Type} [DecidableEq ι]

abbrev Cochain (ι : Type) := Finset ι → (ι → ℝ) → ZMod 2

def step (d : ι → ℝ) (i : ι) : ι → ℝ := Pi.single i (d i)

def Bdy (d : ι → ℝ) (v : Cochain ι) : Cochain ι :=
  fun s x => ∑ i ∈ s, (v (s.erase i) x + v (s.erase i) (x + step d i))

lemma twice (x : ZMod 2) : x+x=0 := by
  rw [← two_mul, show (2:ZMod 2) = 0 by decide, zero_mul]

lemma cancel_pairs (s : Finset ι) (f : ι → ι → ZMod 2)
    (h : ∀ i j, f i j = f j i) : ∑ i ∈ s, ∑ j ∈ s.erase i, f i j = 0 := by
  rw [sum_sigma' (σ := fun _ => ι)]
  apply sum_involution (fun ij _ => ⟨ij.2,ij.1⟩)
  · intro p _; exact (h p.1 p.2 ▸ twice (f p.2 p.1))
  · rintro ⟨i,j⟩ hp _ he
    have hne : j ≠ i := (mem_erase.mp (mem_sigma.mp hp).2).1
    exact hne (congrArg Sigma.fst he)
  · intro p _; rfl
  · rintro ⟨i,j⟩ hp
    simp only [mem_sigma, mem_erase] at *
    exact ⟨hp.2.2, hp.2.1.symm, hp.1⟩

lemma Bdy_Bdy (d : ι → ℝ) (v : Cochain ι) (s : Finset ι) (x : ι → ℝ) :
    Bdy d (Bdy d v) s x = 0 := by
  simp only [Bdy, ← sum_add_distrib]
  apply cancel_pairs
  intro i j
  rw [erase_right_comm, add_right_comm x (step d i)]
  abel

def grow (d : ι → ℝ) (i : ι) : ι → ℝ :=
  fun j => if j = i then d j + d j else d j

def doubleIn (d : ι → ℝ) (i : ι) (v : Cochain ι) : Cochain ι :=
  fun s x => if i ∈ s then v s x + v s (x + step d i) else v s x

lemma step_grow_self (d : ι → ℝ) (i : ι) :
    step (grow d i) i = step d i + step d i := by
  ext j
  by_cases h : j = i <;> simp [step, grow, Pi.single_apply, h]

lemma step_grow_ne (d : ι → ℝ) {i j : ι} (h : j ≠ i) :
    step (grow d i) j = step d j := by simp [step, grow, h]

lemma bdy_double (d : ι → ℝ) (v : Cochain ι) (i : ι) (s : Finset ι) (x : ι → ℝ) :
    Bdy (grow d i) (doubleIn d i v) s x = doubleIn d i (Bdy d v) s x := by
  unfold doubleIn Bdy
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    by_cases hij : j = i
    · subst j
      simp only [notMem_erase, ite_false, step_grow_self, ← add_assoc]
      rw [add_assoc (v _ x) (v _ (x + step d i)), twice, add_zero]
    · have hmem : i ∈ s.erase j := mem_erase.mpr ⟨Ne.symm hij,hi⟩
      simp only [hmem, ite_true, step_grow_ne _ hij]
      rw [add_right_comm x (step d j)]
      abel
  · rw [ite_eq_right hi]
    refine sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [hi, step_grow_ne d hji]

def box (d : ι → ℝ) (s : Finset ι) (x : ι → ℝ) : Set (ι → ℝ) :=
  { y | ∀ j, x j ≤ y j ∧ y j ≤ x j + (if j ∈ s then d j else 0) }

variable {d : ι → ℝ} {s : Finset ι} {x : ι → ℝ} {i : ι}

lemma self_box (hd : ∀ i, 0 ≤ d i) (s : Finset ι) (x : ι → ℝ) : x ∈ box d s x :=
  fun j => ⟨le_rfl, le_add_of_nonneg_right (ite_nonneg (hd j) le_rfl)⟩

lemma faces (hd : ∀ i, 0 ≤ d i) (hi : i ∈ s) :
    box d (s.erase i) x ⊆ box d s x ∧
    box d (s.erase i) (x + step d i) ⊆ box d s x := by
  constructor <;> intro y hy j <;> have H := hy j <;> by_cases h : j = i
  · subst j
    simpa [hi] using And.intro H.1 (H.2.trans (by simpa using hd i) :
      y i ≤ x i + d i)
  · simpa [mem_erase, h] using H
  · subst j
    simp only [Pi.add_apply, step, Pi.single_eq_same, notMem_erase, ite_false, add_zero] at H
    rw [ite_eq_left hi]
    exact ⟨(le_add_of_nonneg_right (hd i)).trans H.1,H.2⟩
  · simpa [mem_erase, h, step, Pi.single_apply] using H

lemma grow_in (hd : ∀ i, 0 ≤ d i) (i : ι) (s : Finset ι) (x : ι → ℝ) :
    box d s x ⊆ box (grow d i) s x := by
  intro y hy j
  refine ⟨(hy j).1, (hy j).2.trans (add_le_add_right ?_ _)⟩
  by_cases h : j = i
  · simp only [grow, h, ite_true]
    split <;> first | exact le_rfl | exact le_add_of_nonneg_right (hd _)
  · simp [grow, h]

lemma grow_in' (hd : ∀ i, 0 ≤ d i) (hi : i ∈ s) :
    box d s (x + step d i) ⊆ box (grow d i) s x := by
  intro y hy j
  have H := hy j
  by_cases h : j = i
  · subst j
    simp only [Pi.add_apply, step, Pi.single_eq_same, hi, ite_true, add_assoc] at H
    simpa [hi,grow] using And.intro ((le_add_of_nonneg_right (hd i)).trans H.1) H.2
  · simpa [grow, h, step, Pi.single_apply] using H

variable (b : ι) (col : (ι → ℝ) → ι)

def Seen (d : ι → ℝ) (s : Finset ι) (x : ι → ℝ) (i : ι) : Prop :=
  ∃ y ∈ box d s x, col y = i

def init : List ι → Cochain ι
  | [], _, x => if col x = b then 1 else 0
  | i::l, s, x => if Seen col d s x i then Bdy d (init l) s x else 0

lemma Bdy_ne {v : Cochain ι} (h : Bdy d v s x ≠ 0) :
    ∃ i ∈ s, v (s.erase i) x ≠ 0 ∨ v (s.erase i) (x+step d i) ≠ 0 := by
  by_contra! he
  exact h (sum_eq_zero fun i hi => by rw [(he i hi).1, (he i hi).2, add_zero])

lemma init_seen (hd : ∀ i, 0 ≤ d i) (l : List ι)
    (hv : init b col (d:=d) l s x ≠ 0) :
    ∀ a ∈ b::l, Seen col d s x a := by
  induction l generalizing s x with
  | nil =>
    intro a ha
    have e : col x = b := by simpa [init] using hv
    exact ⟨x, self_box hd _ _, by simpa [show a = b by simpa using ha] using e⟩
  | cons i l ih =>
    rw [init] at hv
    split at hv
    next h =>
      intro a ha
      by_cases h' : a = i
      · exact h' ▸ h
      have hb : a ∈ b::l := by simpa [h'] using ha
      obtain ⟨j,hj,hv'|hv'⟩ := Bdy_ne hv
      · obtain ⟨y,hy,e⟩ := ih hv' a hb
        exact ⟨y,(faces hd hj).1 hy,e⟩
      · obtain ⟨y,hy,e⟩ := ih hv' a hb
        exact ⟨y,(faces hd hj).2 hy,e⟩
    next => contradiction

lemma init_rule (hd : ∀ i, 0 ≤ d i) (l : List ι) (i : ι)
    (hc : ∀ y ∈ box d s x, col y ∈ b::i::l) :
    init b col (d:=d) (i::l) s x = Bdy d (init b col (d:=d) l) s x := by
  induction l generalizing i s x with
  | nil =>
    rw [init]
    split
    · rfl
    next habs =>
      have h (y) (hy : y ∈ box d s x) : col y = b := by
        have hn : col y ≠ i := fun h => habs ⟨y,hy,h⟩
        simpa [hn] using hc y hy
      symm
      exact sum_eq_zero fun j hj => by
        rw [init, init, ite_eq_left (h _ ((faces hd hj).1 (self_box hd _ _))),
          ite_eq_left (h _ ((faces hd hj).2 (self_box hd _ _))), twice]
  | cons a l ih =>
    rw [init]
    split
    · rfl
    next habs =>
      have h (y) (hy : y ∈ box d s x) : col y ∈ b::a::l := by
        have hn : col y ≠ i := fun h => habs ⟨y,hy,h⟩
        simpa [hn] using hc y hy
      symm
      refine Eq.trans ?_ (Bdy_Bdy d (init b col (d:=d) l) s x)
      refine sum_congr rfl fun j hj => ?_
      rw [ih a (fun y hy => h y ((faces hd hj).1 hy)),
          ih a (fun y hy => h y ((faces hd hj).2 hy))]

def cube (ι : Type) : Set (ι → ℝ) := Set.Icc (fun _ => 0) (fun _ => 1)

structure Valid (d : ι → ℝ) (v : List ι → Cochain ι) : Prop where
  nonneg : ∀ i, 0 ≤ d i
  start : ∀ x, col x = b → v [] ∅ x = 1
  rule : ∀ (l : List ι) i s x, (∀ y ∈ box d s x, col y ∈ b::i::l) →
    v (i::l) s x = Bdy d (v l) s x
  seen : ∀ (l : List ι) s x, v l s x ≠ 0 → ∀ a ∈ b::l, Seen col d s x a
  vanish : ∀ (l : List ι) s x, (∀ a, a ∈ b::l) → box d s x ⊆ cube ι → v l s x = 0

variable {b col} {v : List ι → Cochain ι}

lemma Valid.double (V : Valid b col d v) (i : ι) :
    Valid b col (grow d i) (fun l => doubleIn d i (v l)) := by
  have hd := V.nonneg
  constructor
  · intro a
    unfold grow
    split
    · exact add_nonneg (hd _) (hd _)
    · exact hd _
  · intro x h
    simp [doubleIn,V.start x h]
  · intro l a s x hc
    rw [bdy_double]
    have hx := V.rule l a s x (fun y hy => hc y (grow_in hd i s x hy))
    by_cases hi : i ∈ s
    · have hx' := V.rule l a s (x+step d i) (fun y hy => hc y (grow_in' hd hi hy))
      simp only [doubleIn, hi, ite_true, hx, hx']
    · simp only [doubleIn, hi, ite_false, hx]
  · intro l s x hn a ha
    by_cases hv : v l s x = 0
    · by_cases hi : i ∈ s
      · simp only [doubleIn, hi, ite_true, hv, zero_add] at hn
        obtain ⟨y,hy,he⟩ := V.seen _ _ _ hn a ha
        exact ⟨y,grow_in' hd hi hy,he⟩
      · simp [doubleIn,hi,hv] at hn
    · obtain ⟨y,hy,he⟩ := V.seen _ _ _ hv a ha
      exact ⟨y,grow_in hd i s x hy,he⟩
  · intro l s x hall hc
    have hx := V.vanish l s x hall ((grow_in hd i s x).trans hc)
    by_cases hi : i ∈ s
    · have hx' := V.vanish l s (x+step d i) hall ((grow_in' hd hi).trans hc)
      simp [doubleIn,hi,hx,hx']
    · simp [doubleIn,hi,hx]

lemma grow_many (d : ι → ℝ) (V : ∃ v, Valid b col d v) (s : Finset ι) :
    ∃ v, Valid b col (fun i => if i ∈ s then d i + d i else d i) v := by
  induction s using Finset.induction_on with
  | empty => simpa using V
  | @insert i s hi ih =>
    obtain ⟨v,hv⟩ := ih
    have h : (fun j => if j ∈ insert i s then d j + d j else d j) =
        grow (fun j => if j ∈ s then d j + d j else d j) i := by
      ext j
      by_cases he : j = i <;> simp [grow, he, hi]
    rw [h]
    exact ⟨_,hv.double i⟩

lemma grow_to_one [Fintype ι] (n : ℕ)
    (V : ∃ v, Valid b col (fun _ => ((2:ℝ)^n)⁻¹) v) :
    ∃ v, Valid b col (fun _ => 1) v := by
  induction n with
  | zero => simpa using V
  | succ n ih =>
    have h : ((2:ℝ)^(n+1))⁻¹ + ((2:ℝ)^(n+1))⁻¹ = ((2:ℝ)^n)⁻¹ := by
      rw [pow_succ, mul_inv]
      ring
    apply ih
    simpa only [mem_univ, ite_true, h] using grow_many _ V Finset.univ

structure Boundary (b : ι) (col : (ι → ℝ) → ι) : Prop where
  lo : ∀ x i, i ≠ b → x i = 0 → col x ≠ i
  hi : ∀ x i, i ≠ b → x i = 1 → col x ≠ b

lemma at_zero (C : Boundary b col) (s : Finset ι) (y : ι → ℝ)
    (hy : y ∈ box (fun _ => 1) s 0) : col y = b ∨ col y ∈ s := by
  by_contra! he
  have h := hy (col y)
  simp [he.2] at h
  exact C.lo _ _ he.1 (le_antisymm h.2 h.1) rfl

lemma at_one (C : Boundary b col) (V : Valid b col (fun _ => 1) v)
    (l : List ι) (s : Finset ι) {j : ι} (hj : j ≠ b) :
    v l (s.erase j) (0+step (fun _ => 1) j) = 0 := by
  by_contra hv
  obtain ⟨y,hy,he⟩ := V.seen _ _ _ hv b (List.mem_cons_self)
  have hy' := hy j
  simp [step] at hy'
  exact C.hi y j hj (le_antisymm hy'.2 hy'.1) he

lemma top_value (C : Boundary b col) (V : Valid b col (fun _ => 1) v)
    (l : List ι) (hl : l.Nodup) (hb : b ∉ l) :
    v l l.toFinset 0 = 1 := by
  induction l with
  | nil =>
    have h : col 0 = b := by
      by_contra h
      exact C.lo 0 _ h rfl rfl
    exact V.start _ h
  | cons i l ih =>
    obtain ⟨hi,hl'⟩ := List.nodup_cons.mp hl
    simp only [List.mem_cons, not_or] at hb
    rw [V.rule _ _ _ _ (fun y hy => List.mem_cons.mpr
      ((at_zero C _ y hy).imp_right List.mem_toFinset.mp)), Bdy]
    rw [sum_eq_single_of_mem i (by simp)]
    · rw [at_one C V _ _ (Ne.symm hb.1)]
      simpa [hi] using ih hl' hb.2
    · intro j hj hji
      have hjl : j ∈ l := (List.mem_cons.mp (List.mem_toFinset.mp hj)).resolve_left hji
      have hjb : j ≠ b := fun h => hb.2 (h ▸ hjl)
      rw [at_one C V _ _ hjb, add_zero]
      by_contra h
      obtain ⟨y,hy,hcol⟩ := V.seen _ _ _ h j (List.mem_cons_of_mem _ hjl)
      have hlow := at_zero C _ _ hy
      simp [hcol,hjb] at hlow

variable [Fintype ι]

theorem cover_label (C : Boundary b col) (u : ι → Set (ι → ℝ)) (hu : ∀ i, IsOpen (u i))
    (hc : ∀ x, ∃ i, x ∈ u i) : ∃ x, x ∈ u (col x) := by
  by_contra! miss
  obtain ⟨δ,hδ,hcover⟩ := lebesgue_number_lemma_of_metric
    (show IsCompact (cube ι) from isCompact_Icc) hu
    (fun x _ => Set.mem_iUnion.mpr (hc x))
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hδ (show (2:ℝ)⁻¹ < 1 by norm_num)
  rw [inv_pow] at hn
  let d : ι → ℝ := fun _ => ((2:ℝ)^n)⁻¹
  have hd : ∀ i, 0 ≤ d i := fun _ => by dsimp [d]; positivity
  have valid : Valid b col d (init b col (d:=d)) := by
    refine ⟨hd, fun x hx => by simp [init,hx],
      fun l i s x h => init_rule b col hd l i h, fun l s x hv =>
        init_seen b col hd l hv, ?_⟩
    intro l s x hall hbox
    by_contra he
    obtain ⟨i,hi⟩ := hcover x (hbox (self_box hd _ _))
    obtain ⟨y,hy,he'⟩ := init_seen b col hd l he i (hall i)
    apply miss y
    rw [he']
    apply hi
    rw [Metric.mem_ball]
    apply lt_of_le_of_lt _ hn
    apply (dist_pi_le_iff (by positivity)).mpr
    intro j
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hy j).1)]
    have h := (hy j).2
    simp only [d] at h
    split at h <;> linarith [hd j, show d j = ((2:ℝ)^n)⁻¹ from rfl]
  obtain ⟨v,hv⟩ := grow_to_one n ⟨_,valid⟩
  let l := (Finset.univ.erase b).toList
  have h1 := top_value C hv l (Finset.nodup_toList _) (by simp [l])
  have hall (a : ι) : a ∈ b::l := by by_cases h : a = b <;> simp [l,h]
  have hbox : box (fun _ => 1) l.toFinset 0 ⊆ cube ι := by
    intro y hy
    refine ⟨fun j => (hy j).1,fun j => ?_⟩
    have h := (hy j).2
    simp only [Pi.zero_apply, zero_add] at h
    exact h.trans (by split <;> norm_num)
  have h0 := hv.vanish l _ _ hall hbox
  exact one_ne_zero (h1.symm.trans h0)

def raw (b : ι) (x : ι → ℝ) (i : ι) : ℝ :=
  if i=b then ∏ j ∈ univ.erase b, max 0 (1-x j) else max 0 (x i)

def prob (b : ι) (x : ι → ℝ) (i : ι) : ℝ := raw b x i / ∑ j, raw b x j

lemma raw_nonneg (b : ι) (x : ι → ℝ) (i : ι) : 0 ≤ raw b x i := by
  unfold raw
  split
  · exact prod_nonneg fun j _ => le_max_left _ _
  · exact le_max_left _ _

lemma raw_pos (b : ι) (x : ι → ℝ) : 0 < ∑ j, raw b x j := by
  apply sum_pos' (fun i _ => raw_nonneg b x i)
  by_cases h : ∃ i, i ≠ b ∧ 0 < x i
  · obtain ⟨i,hn,hi⟩ := h
    exact ⟨i, mem_univ _, by simp [raw,hn,hi]⟩
  · push Not at h
    refine ⟨b,mem_univ _, ?_⟩
    simp only [raw, ite_true]
    refine prod_pos fun i hi => lt_max_of_lt_right (by linarith [h i (mem_erase.mp hi).1])

lemma prob_nonneg (b : ι) (x : ι → ℝ) (i : ι) : 0 ≤ prob b x i :=
  div_nonneg (raw_nonneg b x i) (raw_pos b x).le

lemma prob_sum (b : ι) (x : ι → ℝ) : ∑ i, prob b x i = 1 := by
  simp only [prob, ← sum_div]
  exact div_self (raw_pos b x).ne'

lemma prob_continuous (b : ι) : Continuous (prob b) := by
  have hr (i : ι) : Continuous (fun x => raw b x i) := by
    unfold raw
    by_cases h : i = b
    · simp only [ite_eq_left h]
      fun_prop
    · simp only [ite_eq_right h]
      fun_prop
  exact continuous_pi fun i => (hr i).div (continuous_finsetSum _ (fun j _ => hr j))
    (fun x => (raw_pos b x).ne')

theorem pick [Nonempty ι] (U : (ι → ℝ) → ι → Prop)
    (cover : ∀ p : ι → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → ∃ i, U p i)
    (openAt : ∀ p : ι → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      ∀ i, U p i → ∀ᶠ q in nhds p, U q i) :
    ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ ∀ i, 0 < p i → U p i := by
  let b := Classical.arbitrary ι
  by_contra h
  have ex (x : ι → ℝ) : ∃ i, 0 < prob b x i ∧ ¬U (prob b x) i := by
    by_contra! hn
    exact h ⟨_,prob_nonneg b x,prob_sum b x,hn⟩
  choose col hcol hbad using ex
  have pos (x : ι → ℝ) : 0 < raw b x (col x) :=
    (div_pos_iff_of_pos_right (raw_pos b x)).mp (hcol x)
  have hc : Boundary b col := by
    constructor
    · intro x i hi hx he
      have H := pos x
      simp [raw, he, hi, hx] at H
    · intro x i hi hx he
      have H := pos x
      have hz : (∏ j ∈ univ.erase b, max 0 (1 - x j)) = 0 :=
        prod_eq_zero (mem_erase.mpr ⟨hi, mem_univ _⟩) (by simp [hx])
      simp [raw, he, hz] at H
  let u := fun i => {x | U (prob b x) i}
  have hu (i : ι) : IsOpen (u i) := by
    rw [isOpen_iff_mem_nhds]
    exact fun x hx => (prob_continuous b).continuousAt.eventually
      (openAt _ (prob_nonneg b x) (prob_sum b x) i hx)
  obtain ⟨x,hx⟩ := cover_label hc u hu (fun x => cover _ (prob_nonneg b x) (prob_sum b x))
  exact hbad x hx

end GreenNeg.Cube
end

noncomputable section
open Finset Filter
open scoped Classical BigOperators
namespace GreenNeg

variable {m : ℕ} [NeZero m] {L q r : ℕ} {η δ : ℝ}

lemma weight_cont (ψ : ZMod m → ℝ) (x : ZMod m) :
    Continuous (fun p => Weight L ψ p x) := by
  unfold Weight Wave
  fun_prop

lemma sq_cont (ψ : ZMod m → ℝ) :
    Continuous (fun p => SqTotal (Weight L ψ p)) :=
  continuous_finsetSum _ fun x _ => (weight_cont _ x).pow _

lemma energy_cont (ψ p : ZMod m → ℝ)
    (hp : 0 < SqTotal (Weight L ψ p)) (x : ZMod m) :
    ContinuousAt (fun v => Energy (Weight L ψ v) x) p := by
  exact (continuous_finsetSum _ fun y _ => ((weight_cont ψ y).pow 2).mul
    (continuous_const (y := ‖1 - ZMod.stdAddChar (x*y)‖^2))).continuousAt.div
      (sq_cont _).continuousAt hp.ne'

lemma normal_cont (ψ p : ZMod m → ℝ) (hp : 0 < SqTotal (Weight L ψ p))
    (E : ZMod m → Prop) (x : ZMod m) :
    ContinuousAt (fun v => Normal (Weight L ψ v) E x) p := by
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  by_cases he : E x
  · simp only [Normal,he,ite_true]
    have h : (↑(Real.sqrt (SqTotal (Weight L ψ p) / (m:ℝ))) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (div_pos hp hm)).ne'
    exact (Complex.continuous_ofReal.comp (weight_cont ψ x)).continuousAt.div
      (Complex.continuous_ofReal.comp ((sq_cont ψ).div_const _).sqrt).continuousAt h
  · simp only [Normal,he,ite_false]
    exact continuousAt_const

lemma cont_sum {X Y ι : Type} [TopologicalSpace X] [Fintype ι]
    [AddCommMonoid Y] [TopologicalSpace Y] [ContinuousAdd Y]
    {f : ι → X → Y} {x : X} (h : ∀ i, ContinuousAt (f i) x) :
    ContinuousAt (fun z => ∑ i, f i z) x :=
  tendsto_finsetSum _ (fun i _ => h i)

lemma piece_cont (ψ p : ZMod m → ℝ) (hp : 0 < SqTotal (Weight L ψ p))
    (E : ZMod m → Prop) (z : ZMod m) (P : ZMod m → Prop) :
    ContinuousAt (fun v => Piece (fun u => FT (Normal (Weight L ψ v) E) (z+u)) P) p := by
  unfold Piece
  apply cont_sum
  intro t
  by_cases ht : P t
  · simp only [ht, ite_true]
    apply ContinuousAt.pow
    apply ContinuousAt.norm
    apply ContinuousAt.div_const
    apply cont_sum
    intro x
    exact continuousAt_const.mul (normal_cont ψ p hp E x)
  · simp only [ht,ite_false]; exact continuousAt_const

def Detects (L q : ℕ) (η δ : ℝ) (a : Fin 4 → ZMod m) (c : ZMod m)
    (ψ : ZMod m → ℝ) (E : Fin r → ZMod m → Prop) (p : ZMod m → ℝ)
    (s : ZMod m) : Prop :=
  ∃ (t : ZMod m) (e : Fin r) (n : ℕ) (u : Fin n → ZMod m),
    s = c*t ∧ n ≤ L^4 ∧ (∀ i, u i = 0 ∨ Heavy q η p (u i)) ∧
    δ < Energy (Weight L ψ p) s ∧
    (∀ j : Fin 4, δ < Piece
      (fun v => FT (Normal (Weight L ψ p) (E e)) (a j*t+v)) (Short q (L^24) u)) ∧
    δ < Piece (fun v => FT (Normal (Weight L ψ p) (E e)) ((a 0 - c)*t+v))
      (Short q (L^24) u)

lemma heavy_open {s : ZMod m} {p : ZMod m → ℝ}
    (hp : Heavy q η p s) : ∀ᶠ v in nhds p, Heavy q η v s := by
  have hc : Continuous (fun v : ZMod m → ℝ =>
      ∑ t : ZMod m, if t.val / q = s.val / q then v t else 0) := by
    refine continuous_finsetSum _ fun t _ => ?_
    by_cases h : t.val / q = s.val / q <;> simp [h,continuous_apply,continuous_const]
  exact continuousAt_const.eventually_lt hc.continuousAt hp

lemma detects_open {a : Fin 4 → ZMod m} {c s : ZMod m} {ψ p : ZMod m → ℝ}
    {E : Fin r → ZMod m → Prop} (hp : 0 < SqTotal (Weight L ψ p))
    (h : Detects L q η δ a c ψ E p s) :
    ∀ᶠ v in nhds p, Detects L q η δ a c ψ E v s := by
  obtain ⟨t,e,n,u,ht,hn,hu,hg,hj,h0⟩ := h
  have hv : ∀ᶠ v in nhds p, ∀ i, u i = 0 ∨ Heavy q η v (u i) := by
    apply eventually_all.mpr
    intro i
    rcases hu i with hi|hi
    · exact Eventually.of_forall (fun _ => Or.inl hi)
    · exact (heavy_open hi).mono (fun _ hs => Or.inr hs)
  let good (v : ZMod m → ℝ) (z : ZMod m) :=
    δ < Piece (fun x => FT (Normal (Weight L ψ v) (E e)) (z+x)) (Short q (L^24) u)
  have hgood (z : ZMod m) (h : good p z) : ∀ᶠ v in nhds p, good v z :=
    continuousAt_const.eventually_lt (piece_cont ψ p hp (E e) z _) h
  have hh : ∀ᶠ v in nhds p, ∀ j, good v (a j*t) :=
    eventually_all.mpr fun j => hgood _ (hj j)
  filter_upwards [hv, continuousAt_const.eventually_lt (energy_cont ψ p hp s) hg,
      hh,hgood _ h0] with v hv' hg' hj' h0'
  exact ⟨t,e,n,u,ht,hn,hv',hg',hj',h0'⟩

lemma choose_probability (a : Fin 4 → ZMod m) (c : ZMod m) (ψ : ZMod m → ℝ)
    (E : Fin r → ZMod m → Prop)
    (h : ∀ p : ZMod m → ℝ, (∀ s, 0 ≤ p s) → (∑ s, p s) = 1 →
      0 < SqTotal (Weight L ψ p) ∧ ∃ s, Detects L q η δ a c ψ E p s) :
    ∃ p : ZMod m → ℝ, (∀ s, 0 ≤ p s) ∧ (∑ s, p s) = 1 ∧
      ∀ s, 0 < p s → Detects L q η δ a c ψ E p s :=
  Cube.pick _ (fun p hp hs => (h p hp hs).2)
    (fun p hp hs _ hd => detects_open (h p hp hs).1 hd)

end GreenNeg
end

noncomputable section
open Finset Filter
open scoped BigOperators Classical
namespace GreenNeg

variable {r m L q N : ℕ} [NeZero m]

/-- One colour carries a fixed fraction of the weight, even after omitting zero. -/
lemma heavy_colour (hr : 1 ≤ r) (E : Fin r → ZMod m → Prop)
    (he : ∀ x, Near N x → x ≠ 0 → ∃ i, E i x)
    (w : ZMod m → ℝ) (hw : ∀ x, ¬ Near N x → w x = 0)
    (hw0 : w 0 ^ 2 ≤ 1) (hW : 2 ≤ SqTotal w) :
    ∃ i, 1/(2*(r:ℝ)) * SqTotal w ≤ ∑ x, if E i x then (w x)^2 else 0 := by
  let f (i : Fin r) (x : ZMod m) := if E i x then (w x)^2 else 0
  have hf (i x) : 0 ≤ f i x := by unfold f; split <;> positivity
  have h (x : ZMod m) : w x ^ 2 ≤ (if x=0 then (1:ℝ) else 0) + ∑ i, f i x := by
    by_cases hz : x = 0
    · rw [ite_eq_left hz, hz]
      exact hw0.trans (le_add_of_nonneg_right (sum_nonneg fun i _ => hf i _))
    rw [ite_eq_right hz,zero_add]
    by_cases hx : Near N x
    · obtain ⟨i,hi⟩ := he x hx hz
      simpa only [f,hi,ite_true] using
        (single_le_sum (f:=fun j => f j x) (fun j _ => hf j x) (mem_univ i))
    · rw [hw x hx,zero_pow (by decide : 2 ≠ 0)]
      exact sum_nonneg fun i _ => hf i _
  have hsum : SqTotal w ≤ 1 + ∑ i, ∑ x, f i x := by
    have hh := sum_le_sum (s:=univ) fun i _ => h i
    rw [sum_add_distrib,sum_comm (f:=fun x i => f i x)] at hh
    simpa [SqTotal] using hh
  by_contra! hsmall
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  have hlt := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun i _ => hsmall i)
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  change ∑ i, ∑ x, f i x < ∑ _i : Fin r, (1/(2*(r:ℝ))) * SqTotal w at hlt
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hlt
  rw [show (r:ℝ) * (1/(2*(r:ℝ)) * SqTotal w) = SqTotal w / 2 by field_simp] at hlt
  linarith

lemma weight_large (L : ℕ) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ (1/4:ℝ)^(L^3) * ((N:ℝ)/4) := by
  have h : (0:ℝ) < (1/4:ℝ)^(L^3) := by positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (8 / ((1/4:ℝ)^(L^3))))] with n hn
  have := (div_le_iff₀ h).mp hn
  nlinarith

def Window (N : ℕ) (ψ : ZMod m → ℝ) : Prop :=
  (∀ x, 0 ≤ ψ x) ∧ (∀ x, ψ x ≤ 1) ∧
  (∀ x, Near (N/4) x → ψ x = 1) ∧ (∀ x, ¬ Near N x → ψ x = 0)

def Selected (r L : ℕ) (δ η : ℝ) (N : ℕ) : Prop :=
  ∀ (m q : ℕ) [NeZero m], m = q*N → 16 ≤ q →
  ∀ (a : Fin 4 → ZMod m) (c : ZMod m), a 0 = 1 → GridOK q L (a 1) →
  ∀ E : Fin r → ZMod m → Prop,
    (∀ x, Near N x → x ≠ 0 → ∃ i, E i x) → (∀ i, Avoid a c (E i)) →
    ∃ ψ p : ZMod m → ℝ, Window N ψ ∧
      (∀ s, 0 ≤ p s) ∧ (∑ s, p s) = 1 ∧ 0 < SqTotal (Weight L ψ p) ∧
      (∀ s, 0 < p s → Detects L q η δ a c ψ E p s)

theorem select_probability (mass : MassSpec) (pairs : PairedDetection) (r : ℕ)
    (hr : 1 ≤ r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℕ in atTop,
       ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop, Selected r L δ η N := by
  have hr0 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hg : 1 / (2*(r:ℝ)) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨γ,hγ,hMass⟩ := mass _ (by positivity) hg
  obtain ⟨δ,hδ,hPairs⟩ := pairs _ hγ
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hMass,hPairs,eventually_ge_atTop 2] with L hL₁ hL₂ hL
  obtain ⟨η,hη,hη'⟩ := hL₁
  refine ⟨η,hη,?_⟩
  filter_upwards [hη',weight_large L,eventually_ge_atTop (L^60)] with N hN htot hNL
  intro m q inst hm hq a c ha hgrid E he hav
  obtain ⟨ψ,hψ0,hψ1,hψ2,hψ3,hψ⟩ := hN m q hm hq
  have hNm : N ≤ m := by rw [hm]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hw (p : ZMod m → ℝ) (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1) :
      2 ≤ SqTotal (Weight L ψ p) :=
    htot.trans (Mass.weight_lower hL hNm ψ p hψ2 hp hs)
  have hcover (p : ZMod m → ℝ) (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1) :
      0 < SqTotal (Weight L ψ p) ∧ ∃ s, Detects L q η δ a c ψ E p s := by
    have hpos : 0 < SqTotal (Weight L ψ p) := lt_of_lt_of_le (by norm_num) (hw p hp hs)
    have hx (x) (h : ¬Near N x) : Weight L ψ p x = 0 := by
      rw [Weight, hψ3 _ h,zero_mul]
    have hzero : (Weight L ψ p 0)^2 ≤ 1 := by
      obtain ⟨h1,h2⟩ := Mass.weight_bounds hL ψ p hψ0 hψ1 hp hs 0
      nlinarith
    obtain ⟨i,hi⟩ := heavy_colour hr E he _ hx hzero (hw p hp hs)
    obtain ⟨n,hn,u,hu,hpiece⟩ := hψ p hp hs (E i) hpos hi
    obtain ⟨t,ht,hp1,hp2⟩ := hL₂ q N m hm hq hNL a c ha hgrid n hn u (E i)
      (Weight L ψ p) (hav i) hpos hpiece
    exact ⟨hpos,c*t,t,i,n,u,rfl,hn,hu,ht,hp1,hp2⟩
  obtain ⟨p,hp,hs,hp'⟩ := choose_probability a c ψ E hcover
  exact ⟨ψ,p,⟨hψ0,hψ1,hψ2,hψ3⟩,hp,hs,(hcover _ hp hs).1,hp'⟩

end GreenNeg
end

/- ## 6. Packing the detected shifts

Choose representatives z of the heavy frequency intervals. A maximal disjoint
collection of translates of short sums has bounded size by Parseval. Hence
each required shift lies near an integer combination of z plus one of a
bounded number of offsets. The bound on the offsets is independent of L.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical
namespace GreenNeg

variable {m q n b D : ℕ} [NeZero m]

/-- The coefficients have bounded total absolute value, independent of n. -/
def Block (q D : ℕ) (z : Fin n → ZMod m) (x : ZMod m) : Prop :=
  ∃ v : Fin n → ℤ, (∑ i, (v i).natAbs) ≤ D ∧
    Near (q * D) (x - ∑ i, v i • z i)

lemma pad_list {α β : Type} (T : Finset α) (h : T.card ≤ b)
    (f : T → β) (P : β → Prop) (hf : ∀ i, P (f i)) (x₀ : β) (h₀ : P x₀) :
    ∃ g : Fin b → β, (∀ j, P (g j)) ∧ ∀ i, ∃ j, g j = f i := by
  let e := Fintype.equivFin T
  let g := fun j : Fin b => if hj : j.val < Fintype.card T then
    f (e.symm ⟨j.val,hj⟩) else x₀
  refine ⟨g, fun j => ?_, fun i => ?_⟩
  · unfold g
    split
    · exact hf _
    · exact h₀
  · have he : Fintype.card T ≤ b := by simpa using h
    refine ⟨(e i).castLE he, ?_⟩
    unfold g
    rw [dite_eq_left (show ((e i).castLE he).val < Fintype.card T from (e i).isLt)]
    exact congrArg f (e.symm_apply_apply i)

lemma card_mass_bound {α : Type} (S : Finset α) {δ B : ℝ} (hδ : 0 < δ)
    (g : α → ℝ) (hg : ∀ x ∈ S, δ ≤ g x) (ht : (∑ x ∈ S, g x) ≤ B) :
    S.card ≤ ⌈B / δ⌉₊ := by
  have hx : (S.card:ℝ)*δ ≤ B := by
    simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum hg).trans ht
  exact_mod_cast ((le_div_iff₀ hδ).mpr hx).trans (Nat.le_ceil _)

lemma heavy_reps {η : ℝ} (hη : 0 < η) (hq : 0 < q)
    (p : ZMod m → ℝ) (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1) :
    ∃ z : Fin ⌈1 / η⌉₊ → ZMod m, (∀ i, 0 < p (z i)) ∧
    ∀ u, Heavy q η p u → ∃ i, Near q (u - z i) := by
  let mass (j : ℕ) := ∑ t : ZMod m, if t.val / q = j then p t else 0
  let T := (univ.image (fun u : ZMod m => u.val / q)).filter (fun j => η < mass j)
  have hm : (∑ j ∈ T, mass j) ≤ 1 := by
    unfold mass
    rw [sum_comm, ← hs]
    refine sum_le_sum fun t _ => ?_
    rw [sum_ite_eq]
    split
    · exact le_rfl
    · exact hp t
  have hc := card_mass_bound T hη _ (fun j hj => (mem_filter.mp hj).2.le) hm
  have h0 : ∃ x, 0 < p x := by
    by_contra! h
    have := sum_nonpos (s:=univ) (fun i _ => h i)
    linarith
  have hex (j : T) : ∃ t : ZMod m, 0 < p t ∧ t.val / q = j.val := by
    have hj : 0 < mass j.val := hη.trans (mem_filter.mp j.property).2
    by_contra he
    apply (not_le_of_gt hj)
    refine sum_nonpos (fun t _ => ?_)
    split
    next eq => exact le_of_not_gt (fun h => he ⟨t,h,eq⟩)
    next => exact le_rfl
  choose f hf heq using hex
  obtain ⟨x,hx⟩ := h0
  obtain ⟨z,hz,hcov⟩ := pad_list T hc f (fun t => 0 < p t) hf x hx
  refine ⟨z,hz,fun u hu => ?_⟩
  let j : T := ⟨u.val / q, mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ u),hu⟩⟩
  obtain ⟨i,hi⟩ := hcov j
  have he : (z i).val / q = u.val / q := by rw [hi]; exact heq j
  refine ⟨i,(u.val:ℤ) - (z i).val, ?_, ?_⟩
  · have h1 := Nat.mod_add_div u.val q
    have h2 := Nat.mod_add_div (z i).val q
    rw [he] at h2
    have h3 := Nat.mod_lt u.val hq
    have h4 := Nat.mod_lt (z i).val hq
    omega
  · simp

omit [NeZero m] in
lemma block_sub {z : Fin n → ZMod m} {x y : ZMod m}
    (hx : Block q D z x) (hy : Block q D z y) :
    Block q (2*D) z (x-y) := by
  obtain ⟨v,hv,a,ha,he⟩ := hx
  obtain ⟨w,hw,b,hb,hf⟩ := hy
  refine ⟨fun i => v i - w i, ?_, a-b, ?_, ?_⟩
  · exact (sum_le_sum fun i _ => Int.natAbs_sub_le (v i) (w i)).trans (by
      rw [sum_add_distrib]; omega)
  · refine (Int.natAbs_sub_le a b).trans ?_
    rw [show q * (2 * D) = q * D + q * D by ring]
    omega
  · simp only [sub_smul, sum_sub_distrib, Int.cast_sub, ← he, ← hf]
    abel

omit [NeZero m] in
lemma collapse_sum {k : ℕ} (u : Fin k → Fin n) (v : Fin k → ℤ)
    (z : Fin n → ZMod m) :
    ∃ w : Fin n → ℤ, (∑ j, (w j).natAbs) ≤ (∑ i, (v i).natAbs) ∧
      (∑ j, w j • z j) = (∑ i, v i • z (u i)) := by
  refine ⟨fun j => ∑ i : Fin k with u i = j, v i, ?_, ?_⟩
  · exact (sum_le_sum fun j _ => Int.natAbs_sum_le _ v).trans_eq
      (sum_fiberwise univ u (fun i => (v i).natAbs))
  · conv_rhs => rw [← sum_fiberwise univ u (fun i => v i • z (u i))]
    apply sum_congr rfl
    intro j _
    rw [sum_smul]
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2]

lemma short_block {k R L : ℕ} {p : ZMod m → ℝ} {η : ℝ}
    (u : Fin k → ZMod m) (hu : ∀ i, u i = 0 ∨ Heavy q η p (u i))
    (z : Fin n → ZMod m) (hn : 0 < n)
    (hrep : ∀ t, Heavy q η p t → ∃ j, Near q (t - z j))
    (hD : k * R + R ≤ L) (x : ZMod m) (hx : Short q R u x) : Block q L z x := by
  obtain ⟨v,hv,a,ha,hx⟩ := hx
  have hrep' (i : Fin k) :
      ∃ (j : Fin n) (w : ℤ) (e : ℤ), w.natAbs ≤ R ∧ e.natAbs ≤ R*q ∧
        v i • u i = w • z j + (e : ZMod m) := by
    rcases hu i with h|h
    · exact ⟨⟨0,hn⟩,0,0,by simp,by simp,by simp [h]⟩
    · obtain ⟨j,e,he,heq⟩ := hrep _ h
      refine ⟨j,v i,v i * e,hv i, ?_, ?_⟩
      · rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hv i) he
      · rw [Int.cast_mul, ← heq, zsmul_eq_mul, zsmul_eq_mul]
        ring
  choose j w e hw he heq using hrep'
  obtain ⟨t,ht,ht'⟩ := collapse_sum j w z
  refine ⟨t,ht.trans ?_, (∑ i, e i)+a, ?_, ?_⟩
  · refine (sum_le_sum (fun i _ => hw i)).trans ?_
    simpa using Nat.le_trans (Nat.le_add_right (k*R) R) hD
  · refine (Int.natAbs_add_le _ _).trans
      (Nat.add_le_add ((Int.natAbs_sum_le _ e).trans (sum_le_sum (fun i _ => he i))) ha |>.trans ?_)
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact le_trans (le_of_eq (by ring : k*(R*q)+q*R=q*(k*R+R))) (Nat.mul_le_mul_left _ hD)
  · simp only [hx, heq, ht', sum_add_distrib, Int.cast_add, Int.cast_sum]
    abel

lemma pack {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (Ω : X → Finset Y) (f : Y → ℝ) (hf : ∀ t, 0 ≤ f t)
    {B δ : ℝ} (hB : ∑ t, f t ≤ B) (hδ : 0 < δ) :
    ∃ T : Finset X, T.card ≤ ⌈B / δ⌉₊ ∧
      ∀ x, δ < ∑ t ∈ Ω x, f t → ∃ x' ∈ T, ∃ t ∈ Ω x, t ∈ Ω x' := by
  let A : Finset (Finset X) := univ.filter fun T =>
    (T : Set X).PairwiseDisjoint Ω ∧ ∀ x ∈ T, δ < ∑ t ∈ Ω x, f t
  have hA : A.Nonempty := ⟨∅, by simp [A]⟩
  obtain ⟨T,hT,hmax⟩ := A.exists_max_image Finset.card hA
  obtain ⟨hd,hm⟩ := (mem_filter.mp hT).2
  refine ⟨T,card_mass_bound T hδ _ (fun i hi => (hm i hi).le) ?_, ?_⟩
  · rw [← sum_biUnion hd]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun t _ _ => hf t)).trans hB
  intro x hx
  by_cases h : x ∈ T
  · have hne : (Ω x).Nonempty := by
      by_contra! he
      rw [he, sum_empty] at hx
      linarith
    obtain ⟨t,ht⟩ := hne
    exact ⟨x,h,t,ht,ht⟩
  · by_contra! he
    have ha : insert x T ∈ A := by
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · rw [coe_insert, Set.pairwiseDisjoint_insert]
        exact ⟨hd,fun y hy _ => disjoint_left.mpr (fun t ht => he y hy t ht)⟩
      · intro y hy
        rcases mem_insert.mp hy with h'|h'
        · subst y; exact hx
        · exact hm y h'
    have := hmax _ ha
    rw [card_insert_of_notMem h] at this
    omega

lemma pack_centres (z : Fin n → ZMod m) (f : ZMod m → ℝ) (hf : ∀ t, 0 ≤ f t)
    {B δ : ℝ} (hB : ∑ t, f t ≤ B) (hδ : 0 < δ) (q D : ℕ) :
    ∃ l : Fin ⌈B / δ⌉₊ → ZMod m, ∀ x,
      δ < ∑ t ∈ univ.filter (fun t => Block q D z (t-x)), f t →
      ∃ i, Block q (2*D) z (x - l i) := by
  let Ω : ZMod m → Finset (ZMod m) := fun x => univ.filter (fun t => Block q D z (t-x))
  obtain ⟨T,hT,hcov⟩ := pack Ω f hf hB hδ
  obtain ⟨l,_,hl⟩ := pad_list T hT Subtype.val (fun _ => True) (fun _ => trivial) 0 trivial
  refine ⟨l,fun x hx => ?_⟩
  obtain ⟨y,hy,t,ht,ht'⟩ := hcov x hx
  obtain ⟨i,hi⟩ := hl ⟨y,hy⟩
  have h1 : Block q D z (t-x) := (mem_filter.mp ht).2
  have h2 : Block q D z (t-y) := (mem_filter.mp ht').2
  refine ⟨i,?_⟩
  rw [hi]
  simpa only [sub_sub_sub_cancel_left] using block_sub h2 h1

lemma large_translate {P : ZMod m → Prop} (z : Fin n → ZMod m)
    (hP : ∀ v, P v → Block q D z v)
    (f : ZMod m → ℝ) (hf : ∀ t, 0 ≤ f t)
    (F : ZMod m → ℂ) (hF : ∀ t, ‖F t‖^2 ≤ f t) (x : ZMod m) :
    Piece (fun v => F (x+v)) P ≤ ∑ t ∈ univ.filter (fun t => Block q D z (t-x)), f t := by
  rw [sum_filter]
  refine le_trans ?_ (le_of_eq (Fintype.sum_equiv (Equiv.addLeft x) _
    (fun t => if Block q D z (t-x) then f t else 0) (fun i => rfl)))
  unfold Piece
  refine sum_le_sum fun v _ => ?_
  change (if P v then ‖F (x+v)‖^2 else 0) ≤ (if Block q D z (x+v-x) then f (x+v) else 0)
  rw [add_sub_cancel_left]
  by_cases hv : P v
  · simpa [hv,hP v hv] using hF (x+v)
  · simp only [hv, ite_false]
    split
    · exact hf _
    · exact le_rfl

end GreenNeg
end

noncomputable section
open Finset Filter
open scoped BigOperators Classical
namespace GreenNeg

variable {m n b L q r : ℕ} [NeZero m] {δ η : ℝ}

/-- The same finite family of shifts works for every frequency of positive mass. -/
def Traces (q D : ℕ) (a : Fin 4 → ZMod m) (c : ZMod m)
    (p : ZMod m → ℝ) (z : Fin n → ZMod m) (l : Fin b → ZMod m) : Prop :=
  (∀ i, 0 < p (z i)) ∧
  ∀ s, 0 < p s → ∃ t, c*t = s ∧
    (∀ j, ∃ i, Block q D z (a j*t - l i)) ∧
    (∃ i, Block q D z ((a 0 - c)*t - l i))

lemma short_length (hL : 2 ≤ L) {k : ℕ} (hk : k ≤ L^4) :
    k * L^24 + L^24 ≤ L^29 := by
  have h1 : 1 ≤ L := by omega
  have h2 : 1 ≤ L^4 := one_le_pow₀ h1
  calc
    _ = (k+1)*L^24 := by ring
    _ ≤ (L*L^4)*L^24 := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by ring

lemma select_traces (hL : 2 ≤ L) (hq : 0 < q) (hδ : 0 < δ) (hη : 0 < η)
    (a : Fin 4 → ZMod m) (c : ZMod m) (ψ p : ZMod m → ℝ)
    (E : Fin r → ZMod m → Prop)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hw : 0 < SqTotal (Weight L ψ p))
    (h : ∀ s, 0 < p s → Detects L q η δ a c ψ E p s) :
    (∀ s, 0 < p s → δ < Energy (Weight L ψ p) s) ∧
    ∃ (z : Fin ⌈1 / η⌉₊ → ZMod m) (l : Fin ⌈(r:ℝ) / δ⌉₊ → ZMod m),
      Traces q (2*L^29) a c p z l := by
  constructor
  · intro s hsp
    obtain ⟨_,_,_,_,_,_,_,hg,_⟩ := h s hsp
    exact hg
  let w := Weight L ψ p
  let F := fun i => FT (Normal w (E i))
  let f := fun t => ∑ i, ‖F i t‖^2
  have hf (t) : 0 ≤ f t := sum_nonneg fun _ _ => sq_nonneg _
  have hF (i) (t) : ‖F i t‖^2 ≤ f t :=
    single_le_sum (f:=fun j => ‖F j t‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have hB : ∑ t, f t ≤ (r:ℝ) := by
    unfold f
    rw [sum_comm]
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using
      sum_le_sum (s:=univ) (fun i _ => FT_sq_normal_le w (E i) hw)
  obtain ⟨z,hz,hrep⟩ := heavy_reps hη hq p hp hs
  obtain ⟨l,hl⟩ := pack_centres z f hf hB hδ q (L^29)
  refine ⟨z,l,hz,?_⟩
  intro s hsp
  obtain ⟨t,e,k,u,ht,hk,hu,_,hj,h0⟩ := h s hsp
  have hn : 0 < ⌈1/η⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hblock := short_block u hu z hn hrep (short_length hL hk)
  have hcov (x) (hx : δ < Piece (fun v => F e (x+v)) (Short q (L^24) u)) :=
    hl x (lt_of_lt_of_le hx (large_translate z hblock f hf _ (hF e) x))
  exact ⟨t,ht.symm,fun j => hcov _ (hj j),hcov _ h0⟩

end GreenNeg
end

/- ## 7. Compressing the integer relations

Each representative zᵢ has positive p-mass. Applying section 6 to s = zᵢ
gives a tᵢ with c tᵢ = zᵢ. Each aⱼ tᵢ is a short integer combination of the
z's and the offsets, up to error D/N on the circle. We need bounds that
depend only on the number b of offsets, even when the list z is very long.

`FreePair.dim_bound` bounds the dimension of a subspace whose images under
two operators add few dimensions. The key hypothesis is that the rectangular
orbits of every nonzero vector are linearly independent. To obtain integral
coefficients of controlled size, `packed_of_equations` then lowers the rank
of the residual list one step at a time.
-/

namespace GreenNeg.Algebra

open Module
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Every nonzero vector generates arbitrarily large independent rectangular orbits. -/
def FreePair (Y Z : Module.End ℚ V) : Prop :=
  ∀ (x : V), x ≠ 0 → ∀ m n : ℕ, LinearIndependent ℚ
    (fun p : Fin (m+1) × Fin (n+1) ↦ (Y^p.1.val) ((Z^p.2.val) x))

lemma FreePair.inj₁ {Y Z : Module.End ℚ V} (h : FreePair Y Z) :
    Function.Injective Y := by
  apply (injective_iff_map_eq_zero Y).2
  intro x hx
  by_contra hne
  have hb := (h x hne 1 0).ne_zero (1, 0)
  exact hb (by simpa using hx)

lemma FreePair.inj₂ {Y Z : Module.End ℚ V} (h : FreePair Y Z) :
    Function.Injective Z := by
  apply (injective_iff_map_eq_zero Z).2
  intro x hx
  by_contra hne
  have hb := (h x hne 0 1).ne_zero (0, 1)
  exact hb (by simpa using hx)

private def retractSpace (Z : Module.End ℚ V) (W : Submodule ℚ V) : ℕ → Submodule ℚ V
  | 0 => W
  | k+1 => W ⊓ (retractSpace Z W k).comap Z

private lemma retractSpace_le (Z : Module.End ℚ V) (W : Submodule ℚ V) (k : ℕ) :
    retractSpace Z W k ≤ W := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact inf_le_left

private lemma retractSpace_mem (Z : Module.End ℚ V) (W : Submodule ℚ V) {k : ℕ} {x : V}
    (hx : x ∈ retractSpace Z W k) {i : ℕ} (hi : i ≤ k) :
    (Z^i) x ∈ W := by
  induction k generalizing i x with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hi, pow_zero]
    exact hx
  | succ k ih =>
    cases i with
    | zero =>
      rw [pow_zero]
      exact hx.1
    | succ i =>
      rw [pow_succ, Module.End.mul_apply]
      exact ih hx.2 (by omega)

private lemma retractSpace_dim (Z : Module.End ℚ V) (hZ : Function.Injective Z)
    (W : Submodule ℚ V) [FiniteDimensional ℚ W]
    {b : ℕ} (h : finrank ℚ (W ⊔ W.map Z : Submodule ℚ V) ≤ finrank ℚ W + b)
    (k : ℕ) : finrank ℚ W ≤ finrank ℚ (retractSpace Z W k) + k * b := by
  induction k with
  | zero => rw [retractSpace, Nat.zero_mul, Nat.add_zero]
  | succ k ih =>
    let A := retractSpace Z W k
    have hAW : A ≤ W := retractSpace_le Z W k
    let _ : FiniteDimensional ℚ A := Submodule.finiteDimensional_of_le hAW
    have hs := A.finrank_sup_add_finrank_inf_eq (W.map Z)
    have hle : A ⊔ W.map Z ≤ W ⊔ W.map Z := sup_le_sup hAW le_rfl
    have hsup := Submodule.finrank_mono hle
    have hi : (retractSpace Z W (k+1)).map Z = A ⊓ W.map Z := by
      rw [retractSpace, inf_comm A, Submodule.map_inf_eq_map_inf_comap]
    have hid : finrank ℚ (retractSpace Z W (k+1)) = finrank ℚ (A ⊓ W.map Z : Submodule ℚ V) := by
      rw [← hi]
      exact (Submodule.equivMapOfInjective Z hZ _).finrank_eq
    rw [← (Submodule.equivMapOfInjective Z hZ W).finrank_eq] at hs
    rw [hid, Nat.succ_mul]
    change finrank ℚ W ≤ finrank ℚ A + k*b at ih
    omega

private def growSpace (Y : Module.End ℚ V) (W : Submodule ℚ V) : ℕ → Submodule ℚ V
  | 0 => W
  | k+1 => W ⊔ (growSpace Y W k).map Y

private lemma le_growSpace (Y : Module.End ℚ V) (W : Submodule ℚ V) (k : ℕ) :
    W ≤ growSpace Y W k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_sup_left

private lemma growSpace_mem (Y : Module.End ℚ V) (W : Submodule ℚ V) (k : ℕ)
    {x : V} (hx : x ∈ W) {i : ℕ} (hi : i ≤ k) :
    (Y^i) x ∈ growSpace Y W k := by
  induction k generalizing i with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hi, pow_zero]
    exact hx
  | succ k ih =>
    cases i with
    | zero =>
      rw [pow_zero]
      exact le_growSpace Y W _ hx
    | succ i =>
      rw [pow_succ', Module.End.mul_apply, growSpace]
      exact Submodule.mem_sup_right (Submodule.mem_map_of_mem (ih (by omega)))

private lemma growSpace_finite (Y : Module.End ℚ V) (W : Submodule ℚ V)
    [FiniteDimensional ℚ W] (k : ℕ) : FiniteDimensional ℚ (growSpace Y W k) := by
  induction k with
  | zero => exact inferInstanceAs (FiniteDimensional ℚ W)
  | succ k ih =>
    rw [growSpace]
    infer_instance

private lemma growSpace_dim (Y : Module.End ℚ V) (hY : Function.Injective Y)
    (W : Submodule ℚ V) [FiniteDimensional ℚ W]
    {b : ℕ} (h : finrank ℚ (W ⊔ W.map Y : Submodule ℚ V) ≤ finrank ℚ W + b)
    (k : ℕ) : finrank ℚ (growSpace Y W k) ≤ finrank ℚ W + k*b := by
  induction k with
  | zero => rw [growSpace, Nat.zero_mul, Nat.add_zero]
  | succ k ih =>
    let A := growSpace Y W k
    let _ : FiniteDimensional ℚ A := growSpace_finite Y W k
    have hW := W.finrank_sup_add_finrank_inf_eq (W.map Y)
    have hA := W.finrank_sup_add_finrank_inf_eq (A.map Y)
    have hle : W ⊓ W.map Y ≤ W ⊓ A.map Y :=
      inf_le_inf_left _ (Submodule.map_mono (le_growSpace Y W k))
    have hm := Submodule.finrank_mono hle
    rw [← (Submodule.equivMapOfInjective Y hY W).finrank_eq] at hW
    rw [← (Submodule.equivMapOfInjective Y hY A).finrank_eq] at hA
    change finrank ℚ A ≤ finrank ℚ W + k*b at ih
    change finrank ℚ (W ⊔ A.map Y : Submodule ℚ V) ≤ _
    rw [Nat.succ_mul]
    omega

/-- If m = dim W exceeds b², at most b dimensions are lost at each of b successive
intersections with inverse images under Z. A surviving nonzero vector then yields
(m+1)(b+1) independent vectors in W + YW + ⋯ + Y^m W, of dimension at most m+mb. -/
theorem FreePair.dim_bound {Y Z : Module.End ℚ V} (h : FreePair Y Z)
    (W : Submodule ℚ V) [FiniteDimensional ℚ W] {b : ℕ}
    (hY : finrank ℚ (W ⊔ W.map Y : Submodule ℚ V) ≤ finrank ℚ W + b)
    (hZ : finrank ℚ (W ⊔ W.map Z : Submodule ℚ V) ≤ finrank ℚ W + b) :
    finrank ℚ W ≤ b*b := by
  by_contra! hm
  have hr := retractSpace_dim Z h.inj₂ W hZ b
  have he : retractSpace Z W b ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hr
    omega
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  let m := finrank ℚ W
  let T := growSpace Y W m
  let _ : FiniteDimensional ℚ T := growSpace_finite Y W m
  let f : Fin (m+1) × Fin (b+1) → T := fun p ↦
    ⟨(Y^p.1.val) ((Z^p.2.val) x), growSpace_mem Y W m
      (retractSpace_mem Z W hx (Nat.le_of_lt_succ p.2.isLt)) (Nat.le_of_lt_succ p.1.isLt)⟩
  have hli : LinearIndependent ℚ f := LinearIndependent.of_comp T.subtype (h x hne m b)
  have hc := hli.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hc
  have hu : finrank ℚ T ≤ m + m*b := growSpace_dim Y h.inj₁ W hY m
  nlinarith

end GreenNeg.Algebra

namespace GreenNeg.Algebra

open Module

variable {V U : Type*} [AddCommGroup V] [AddCommGroup U] {n m b d D E : ℕ}

/-- The whole list is contained in an integral box on a bounded number of generators. -/
def Packed (b D : ℕ) (s : Fin n → V) : Prop :=
  ∃ θ : Fin b → V, ∃ R : Fin n → Fin b → ℤ, (∀ i j, (R i j).natAbs ≤ D) ∧
    ∀ i, s i = ∑ j, R i j • θ j

def mix (M : Fin m → Fin n → ℤ) (s : Fin n → V) (i : Fin m) : V := ∑ k, M i k • s k

lemma mix_map (M : Fin m → Fin n → ℤ) (s : Fin n → V) (f : V →+ U) (i : Fin m) :
    f (mix M s i) = mix M (fun i ↦ f (s i)) i := by
  simp only [mix, map_sum, map_zsmul]

lemma mix_add (M : Fin m → Fin n → ℤ) (s t : Fin n → V) (i : Fin m) :
    mix M (fun i ↦ s i + t i) i = mix M s i + mix M t i := by
  simp only [mix, smul_add, Finset.sum_add_distrib]

lemma mix_sub (M : Fin m → Fin n → ℤ) (s t : Fin n → V) (i : Fin m) :
    mix M (fun i ↦ s i - t i) i = mix M s i - mix M t i := by
  simp only [mix, smul_sub, Finset.sum_sub_distrib]

lemma packed_mix (M : Fin m → Fin b → ℤ) (s : Fin b → V)
    (h : ∀ i, ∑ j, (M i j).natAbs ≤ D) : Packed b D (mix M s) := by
  refine ⟨s, M, fun i j ↦ ?_, fun _ ↦ rfl⟩
  exact (Finset.single_le_sum (f := fun k ↦ (M i k).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans (h i)

lemma Packed.zero (b D : ℕ) : Packed b D (fun _ : Fin n ↦ (0 : V)) :=
  ⟨fun _ ↦ 0, fun _ _ ↦ 0, by simp, by simp⟩

variable {s t : Fin n → V}

lemma Packed.mono_height (hs : Packed b D s) (h : D ≤ E) : Packed b E s := by
  obtain ⟨θ, R, hR, hθ⟩ := hs
  exact ⟨θ, R, fun i j ↦ (hR i j).trans h, hθ⟩

lemma Packed.add (hs : Packed b D s) (ht : Packed d D t) :
    Packed (b + d) D (fun i ↦ s i + t i) := by
  obtain ⟨θ, R, hR, hθ⟩ := hs
  obtain ⟨θ', R', hR', hθ'⟩ := ht
  refine ⟨Fin.append θ θ', fun i ↦ Fin.append (R i) (R' i), ?_, ?_⟩
  · intro i j
    refine Fin.addCases ?_ ?_ j
    · intro k
      simp only [Fin.append_left]
      exact hR i k
    · intro k
      simp only [Fin.append_right]
      exact hR' i k
  · intro i
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, hθ, hθ']

lemma Packed.mono_size (hs : Packed b D s) (h : b ≤ d) : Packed d D s := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  simpa using hs.add (Packed.zero (V := V) k D)

lemma Packed.mono (hs : Packed b D s) (hb : b ≤ d) (hD : D ≤ E) :
    Packed d E s := (hs.mono_size hb).mono_height hD

lemma Packed.map (hs : Packed b D s) (f : V →+ U) :
    Packed b D (fun i ↦ f (s i)) := by
  obtain ⟨θ,R,hR,hs'⟩ := hs
  refine ⟨fun j ↦ f (θ j), R, hR, fun i ↦ ?_⟩
  simp only [hs', map_sum, map_zsmul]

lemma Packed.neg (hs : Packed b D s) : Packed b D (fun i ↦ -s i) :=
  hs.map (-AddMonoidHom.id V)

lemma Packed.sub (hs : Packed b D s) (ht : Packed d D t) :
    Packed (b+d) D (fun i ↦ s i - t i) := by
  simpa only [sub_eq_add_neg] using hs.add ht.neg

lemma Packed.congr (hs : Packed b D s) (h : ∀ i, s i = t i) : Packed b D t :=
  funext h ▸ hs

lemma Packed.mix (hs : Packed b D s) (M : Fin m → Fin n → ℤ)
    (h : ∀ i, ∑ j, (M i j).natAbs ≤ E) : Packed b (E * D) (mix M s) := by
  obtain ⟨θ,R,hR,hs'⟩ := hs
  refine ⟨θ, fun i j ↦ ∑ k, M i k * R k j, ?_, ?_⟩
  · intro i j
    refine (Int.natAbs_sum_le _ _).trans ?_
    apply le_trans _ (Nat.mul_le_mul_right D (h i))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ ↦ by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul_left _ (hR k j)
  · intro i
    change (∑ k, M i k • s k) = _
    simp only [hs', Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]

section Rank

variable [Module ℚ V]

noncomputable def listSpan (s : Fin n → V) : Submodule ℚ V :=
  Submodule.span ℚ (Set.range s)

instance finite_listSpan (s : Fin n → V) : FiniteDimensional ℚ (listSpan s) :=
  FiniteDimensional.span_of_finite _ (Set.finite_range s)

lemma mem_listSpan (s : Fin n → V) (i : Fin n) : s i ∈ listSpan s :=
  Submodule.subset_span (Set.mem_range_self i)

lemma listSpan_le {W : Submodule ℚ V} (h : ∀ i, s i ∈ W) : listSpan s ≤ W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact h i

lemma map_listSpan_le {W : Submodule ℚ V} (f : V →ₗ[ℚ] V) (h : ∀ i, f (s i) ∈ W) :
    (listSpan s).map f ≤ W :=
  Submodule.map_le_iff_le_comap.mpr (listSpan_le fun i ↦ h i)

lemma mix_mem (M : Fin m → Fin n → ℤ) (s : Fin n → V) (i : Fin m) :
    mix M s i ∈ listSpan s := by
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  exact (listSpan s).toAddSubgroup.zsmul_mem (mem_listSpan s j) (M i j)

lemma Packed.rank (hs : Packed b D s) : finrank ℚ (listSpan s) ≤ b := by
  obtain ⟨θ,R,hR,hs'⟩ := hs
  have hle : listSpan s ≤ listSpan θ :=
    listSpan_le fun i ↦ (hs' i).symm ▸ mix_mem R θ i
  have hr : finrank ℚ (listSpan θ) ≤ Fintype.card (Fin b) := finrank_range_le_card θ
  rw [Fintype.card_fin] at hr
  exact (Submodule.finrank_mono hle).trans hr

end Rank

end GreenNeg.Algebra

namespace GreenNeg.Algebra

open Module
variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]
variable {n b D : ℕ}

lemma linearLifting (f : V →ₗ[ℚ] U) :
    ∃ g : U →ₗ[ℚ] V, ∀ x, f (g (f x)) = f x := by
  obtain ⟨p,hp⟩ := f.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr f.range.subtype_injective)
  obtain ⟨i,hi⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  refine ⟨i.comp p, fun x ↦ ?_⟩
  have he : p (f x) = f.rangeRestrict x := LinearMap.congr_fun hp (f.rangeRestrict x)
  rw [LinearMap.comp_apply, he]
  exact congrArg Subtype.val (LinearMap.congr_fun hi (f.rangeRestrict x))

private lemma liftTerms (B : Submodule ℚ V) (L : Fin 3 → Module.End ℚ V) :
    ∃ g : Fin 3 → Module.End ℚ V,
      (∀ j, ∀ x ∈ B, g j x = 0) ∧
      (∀ x j, L j (x - ∑ k, g k (L k x)) ∈ B) := by
  let f : V →ₗ[ℚ] (Fin 3 → V ⧸ B) := LinearMap.pi fun j ↦ B.mkQ.comp (L j)
  obtain ⟨p,hp⟩ := linearLifting f
  let g (j : Fin 3) : Module.End ℚ V :=
    p.comp ((LinearMap.single ℚ (fun _ : Fin 3 ↦ V ⧸ B) j).comp B.mkQ)
  refine ⟨g, ?_, ?_⟩
  · intro j x hx
    have hb : B.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero B).mpr hx
    simp only [g, LinearMap.comp_apply, hb, map_zero]
  · intro x j
    have hs : (∑ k, g k (L k x)) = p (f x) := by
      simp only [g, LinearMap.comp_apply, LinearMap.single_apply, ← map_sum]
      congr 1
      ext k
      rw [Finset.sum_apply]
      exact Fintype.sum_pi_single k (fun j ↦ B.mkQ (L j x))
    rw [hs]
    have hf : f (x - p (f x)) = 0 := by rw [map_sub, hp, sub_self]
    exact (Submodule.Quotient.mk_eq_zero B).mp (congrFun hf j)

private lemma span_step_bound (s : Fin n → V)
    (T Y : Module.End ℚ V) (M M' : Fin n → Fin n → ℤ)
    (h : Packed b D (fun i ↦ s i - T (mix M s i)))
    (h' : Packed b D (fun i ↦ Y (s i) - T (mix M' s i))) :
    finrank ℚ (listSpan s ⊔ (listSpan s).map Y : Submodule ℚ V) ≤
      finrank ℚ (listSpan s) + (b+b) := by
  let B := (listSpan s).map T
  let A := listSpan (fun i ↦ s i - T (mix M s i))
  let A' := listSpan (fun i ↦ Y (s i) - T (mix M' s i))
  have hle : listSpan s ⊔ (listSpan s).map Y ≤ B ⊔ A ⊔ A' := by
    refine sup_le (listSpan_le fun i ↦ ?_) (map_listSpan_le Y fun i ↦ ?_)
    · apply Submodule.mem_sup_left
      exact Submodule.mem_sup.mpr ⟨_, Submodule.mem_map_of_mem (mix_mem M s i), _,
        mem_listSpan (fun i ↦ s i - T (mix M s i)) i, add_sub_cancel _ _⟩
    · exact Submodule.mem_sup.mpr ⟨_, Submodule.mem_sup_left
        (Submodule.mem_map_of_mem (mix_mem M' s i)), _,
        mem_listSpan (fun i ↦ Y (s i) - T (mix M' s i)) i, add_sub_cancel _ _⟩
  have hB : finrank ℚ B ≤ finrank ℚ (listSpan s) := Submodule.finrank_map_le _ _
  have hA : finrank ℚ A ≤ b := h.rank
  have hA' : finrank ℚ A' ≤ b := h'.rank
  have hu := B.finrank_sup_add_finrank_inf_eq A
  have hv := (B ⊔ A : Submodule ℚ V).finrank_sup_add_finrank_inf_eq A'
  exact (Submodule.finrank_mono hle).trans (by omega)

private lemma rank_drop (B : Submodule ℚ V) [FiniteDimensional ℚ B]
    {L : Fin 3 → Module.End ℚ V} (hL : L 0 = 1) (hf : FreePair (L 1) (L 2))
    (v : Fin n → V) (h : ∀ i j, L j (v i) ∈ B) :
    finrank ℚ (listSpan v) ≤ finrank ℚ B - 1 := by
  have hle : listSpan v ≤ B := listSpan_le fun i ↦ by simpa [hL] using h i 0
  rcases hle.eq_or_lt with heq|hlt
  · have he : ∀ j, (listSpan v).map (L j) ≤ listSpan v :=
      fun j ↦ map_listSpan_le (L j) fun i ↦ heq.symm ▸ h i j
    have hz := hf.dim_bound (listSpan v) (b := 0)
        (by rw [sup_eq_left.mpr (he 1), Nat.add_zero])
        (by rw [sup_eq_left.mpr (he 2), Nat.add_zero])
    omega
  · have := Submodule.finrank_lt_finrank_of_lt hlt
    omega

/-- Lift the three observations of s modulo B = T(span(s-u)). The lift uses only
the already packed u and the three packed errors. The new residual and its two
images lie in B, so its rank drops unless it has already reached zero. -/
private lemma packed_step (s u : Fin n → V)
    {L : Fin 3 → Module.End ℚ V} (hL : L 0 = 1) (hf : FreePair (L 1) (L 2))
    (T : Module.End ℚ V)
    (M : Fin 3 → Fin n → Fin n → ℤ) (hM : ∀ j i, ∑ k, (M j i k).natAbs ≤ D)
    (h : ∀ j, Packed b D (fun i ↦ L j (s i) - T (mix (M j) s i)))
    {A d : ℕ} (hA : 1 ≤ A) (hu : Packed d A u) :
    ∃ u' : Fin n → V, Packed ((d+b)+(d+b)+(d+b)) (D*A) u' ∧
      finrank ℚ (listSpan (fun i ↦ s i - u' i)) ≤
        finrank ℚ (listSpan (fun i ↦ s i - u i)) - 1 := by
  let W := listSpan (fun i ↦ s i - u i)
  let B := W.map T
  obtain ⟨g,hg,hg'⟩ := liftTerms B L
  let u' := fun i ↦ ∑ k, g k (L k (s i))
  refine ⟨u', ?_, ?_⟩
  · have hj : ∀ j, Packed (d+b) (D*A) (fun i ↦ g j (L j (s i))) := by
      intro j
      have hpacked := ((hu.mix (M j) (hM j)).map T.toAddMonoidHom).add
        ((h j).mono_height (show D ≤ D*A by simpa using Nat.mul_le_mul_left D hA))
      apply (hpacked.map (g j).toAddMonoidHom).congr
      intro i
      change g j (T (mix (M j) u i) + (L j (s i) - T (mix (M j) s i))) = _
      have hnull := hg j _ (Submodule.mem_map_of_mem (mix_mem (M j) (fun i ↦ s i - u i) i))
      rw [mix_sub, map_sub, map_sub, sub_eq_zero] at hnull
      rw [map_add, map_sub, hnull, add_sub_cancel]
    exact (((hj 0).add (hj 1)).add (hj 2)).congr fun i ↦
      (Fin.sum_univ_three (fun k ↦ g k (L k (s i)))).symm
  · exact (rank_drop B hL hf _ (fun i ↦ hg' (s i))).trans
      (Nat.sub_le_sub_right (Submodule.finrank_map_le T W) _)

def growth (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (growth b k+b)+(growth b k+b)+(growth b k+b)

def numSteps (b : ℕ) : ℕ := (b+b)*(b+b)

def numGen (b : ℕ) : ℕ := growth b (numSteps b)

/-- Initial rank is at most (2b)². Each rank reduction multiplies the coefficient
bound by D, giving a height estimate uniform in the length of the list. -/
theorem packed_of_equations (s : Fin n → V)
    {L : Fin 3 → Module.End ℚ V} (hL : L 0 = 1) (hf : FreePair (L 1) (L 2))
    (T : Module.End ℚ V)
    (M : Fin 3 → Fin n → Fin n → ℤ) (hM : ∀ j i, ∑ k, (M j i k).natAbs ≤ D)
    (hD : 1 ≤ D)
    (h : ∀ j, Packed b D (fun i ↦ L j (s i) - T (mix (M j) s i))) :
    Packed (numGen b) (D ^ numSteps b) s := by
  have h0 := h 0
  rw [hL] at h0
  have hr : finrank ℚ (listSpan s) ≤ numSteps b :=
    hf.dim_bound (listSpan s)
      (span_step_bound s T _ _ _ h0 (h 1)) (span_step_bound s T _ _ _ h0 (h 2))
  have aux : ∀ k, ∃ u : Fin n → V, Packed (growth b k) (D^k) u ∧
      finrank ℚ (listSpan (fun i ↦ s i - u i)) ≤ numSteps b - k := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ ↦ 0, Packed.zero _ _, ?_⟩
      have hzero : (fun i ↦ s i - (0 : V)) = s := funext fun i ↦ sub_zero _
      rw [hzero, Nat.sub_zero]
      exact hr
    | succ k ih =>
      obtain ⟨u,hu,hrank⟩ := ih
      obtain ⟨u',hu',hrank'⟩ := packed_step s u hL hf T M hM h
        (Nat.one_le_pow k D hD) hu
      refine ⟨u', ?_, by omega⟩
      rw [pow_succ', growth]
      exact hu'
  obtain ⟨u,hu,hrank⟩ := aux (numSteps b)
  have heq : listSpan (fun i ↦ s i - u i) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  refine hu.congr fun i ↦ ?_
  have hx := mem_listSpan (fun i ↦ s i - u i) i
  rw [heq, Submodule.mem_bot, sub_eq_zero] at hx
  exact hx.symm

end GreenNeg.Algebra

/- ### Applying the rank bound at two scales

Work along a filter of putative counterexamples as H tends to infinity.
First quotient real sequences by sums of terms of size H^O(1)/N and rational
terms of denominator H^O(1). Multiplication by ⌊α H⌋ and ⌊β H⌋ gives the
two operators. The leading homogeneous part of a nonzero polynomial in these
multipliers cannot vanish in the limit after normalization by its degree.

After lifting, separate the small errors from the rational terms. Rescale
the small errors by N and use the operators ⌊α H⌋/H and ⌊β H⌋/H modulo
sequences tending to zero. The remaining rational terms are controlled by
the equation for a₀ = 1 because the factorial c clears their denominators.
-/

namespace GreenNeg.Algebra

open Module Filter Topology
namespace Axis

variable {P : Axis} {u v : Streams}

/-- Streams that are within a polynomial factor of the spatial resolution. -/
def tiny (P : Axis) : Submodule ℚ Streams where
  carrier := {u | P.Grows (nSeq * u)}
  zero_mem' := by
    change P.Grows (nSeq * 0)
    rw [mul_zero]
    exact Grows.const P 0
  add_mem' := by
    intro x y hx hy
    change P.Grows (nSeq * (x + y))
    rw [mul_add]
    exact Grows.add hx hy
  smul_mem' := by
    intro r x hx
    change P.Grows (nSeq * (r • x))
    rw [mul_smul_comm]
    exact Grows.smul hx r

/-- The previous subspace enlarged by the multiplier c. -/
def wide (P : Axis) : Submodule ℚ Streams where
  carrier := {u | P.Grows (cSeq^2 * u)}
  zero_mem' := by
    change P.Grows (cSeq^2 * 0)
    rw [mul_zero]
    exact Grows.const P 0
  add_mem' := by
    intro x y hx hy
    change P.Grows (cSeq^2 * (x + y))
    rw [mul_add]
    exact Grows.add hx hy
  smul_mem' := by
    intro r x hx
    change P.Grows (cSeq^2 * (r • x))
    rw [mul_smul_comm]
    exact Grows.smul hx r

/-- Sequences with polynomially bounded denominators. -/
def tors (P : Axis) : Submodule ℚ Streams where
  carrier := {u | P.Den u}
  zero_mem' := by
    have h := Den.rat P 0
    simp only [Rat.cast_zero] at h
    exact h
  add_mem' := fun hx hy ↦ Den.add hx hy
  smul_mem' := fun r _ hx ↦ Den.smul hx r

noncomputable def small (P : Axis) : Submodule ℚ Streams := P.tiny ⊔ P.tors

lemma tiny_le_wide (P : Axis) : P.tiny ≤ P.wide := by
  intro u hu
  change P.Grows (nSeq * u) at hu
  change P.Grows (cSeq^2 * u)
  apply hu.mono
  refine Eventually.of_forall fun H ↦ ?_
  simp only [nSeq_cube,Pi.mul_apply,Pi.pow_apply, abs_mul, abs_pow, abs_of_pos (cSeq_pos H)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (cSeq_one H) (by decide)) (abs_nonneg _)

lemma tiny_mul_c (hu : u ∈ P.tiny) : cSeq * u ∈ P.wide := by
  change P.Grows (cSeq^2 * (cSeq * u))
  rw [← mul_assoc,← pow_succ, ← nSeq_cube]
  exact hu

lemma tiny_mul (hu : u ∈ P.tiny) (hv : P.Grows v) : v * u ∈ P.tiny := by
  change P.Grows (nSeq * (v*u))
  rw [mul_left_comm]
  exact hv.mul hu

lemma tors_mul (hu : u ∈ P.tors) (hv : P.Den v) : v * u ∈ P.tors := hv.mul hu

lemma tiny_of_eventually_zero (h : u =ᶠ[P.l] 0) : u ∈ P.tiny := by
  change P.Grows (nSeq * u)
  apply (Grows.const P 0).congr
  filter_upwards [h] with H he
  rw [Pi.mul_apply, he, Pi.zero_apply, mul_zero]

lemma small_mul (hu : u ∈ P.small) (hv : P.Grows v) (hd : P.Den v) :
    v * u ∈ P.small := by
  obtain ⟨a,ha,j,hj,rfl⟩ := Submodule.mem_sup.mp hu
  rw [mul_add]
  exact Submodule.mem_sup.mpr ⟨_,tiny_mul ha hv,_,tors_mul hj hd,rfl⟩

lemma small_cancel (hv : P.Grows v) (hd : P.Den v)
    (hne : ∀ᶠ H in P.l, v H ≠ 0) (hu : v * u ∈ P.small) : u ∈ P.small := by
  have ht : u - v⁻¹ * (v * u) ∈ P.tiny := by
    apply tiny_of_eventually_zero
    filter_upwards [hne] with H hH
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.inv_apply,
      inv_mul_cancel_left₀ hH,sub_self,Pi.zero_apply]
  have h1 : u - v⁻¹ * (v * u) ∈ P.small := Submodule.mem_sup_left ht
  simpa only [sub_add_cancel] using P.small.add_mem h1 (small_mul hu hd.inv_grows (hd.inv hv))

lemma wide_tors_zero (hu : u ∈ P.wide) (hj : u ∈ P.tors) : u =ᶠ[P.l] 0 := by
  change P.Grows (cSeq^2 * u) at hu
  have hz := (show P.Den u from hj).c_mul
  obtain ⟨k,hk⟩ := hu
  filter_upwards [hk,hz,P.c_large k] with H hH hz' hc
  obtain ⟨m,hm⟩ := hz'
  rw [Pi.mul_apply,Pi.pow_apply,pow_two,mul_assoc] at hH
  rw [Pi.mul_apply] at hm
  rw [hm,abs_mul,abs_of_pos (cSeq_pos H)] at hH
  have eq : m = 0 := by
    by_contra hne
    have h1 : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs hne
    exact (not_le.mpr hc) ((le_mul_of_one_le_right (cSeq_pos H).le h1).trans hH)
  rw [eq,Int.cast_zero] at hm
  exact (mul_eq_zero.mp hm).resolve_left (cSeq_pos H).ne'

/-- A linear map removing polynomial-denominator streams and preserving those
    on the enlarged archimedean scale up to eventual equality. -/
lemma projection (P : Axis) :
    ∃ f : Module.End ℚ Streams, (∀ x ∈ P.tors, f x = 0) ∧
      (∀ x ∈ P.wide, f x =ᶠ[P.l] x) := by
  let p := P.tors.mkQ.comp P.wide.subtype
  obtain ⟨g,hg⟩ := linearLifting p
  let f := P.wide.subtype.comp (g.comp P.tors.mkQ)
  refine ⟨f,?_,?_⟩
  · intro x hx
    have he : P.tors.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
    simp only [f,LinearMap.comp_apply,he,map_zero]
  · intro x hx
    have hj : f x - x ∈ P.tors :=
      (Submodule.Quotient.eq P.tors).mp (hg ⟨x,hx⟩)
    have hw : f x - x ∈ P.wide := P.wide.sub_mem (g (P.tors.mkQ x)).property hx
    filter_upwards [wide_tors_zero hw hj] with H hH
    exact sub_eq_zero.mp hH

/-- Streams tending to 0. -/
def nullSpace (P : Axis) : Submodule ℚ Streams where
  carrier := {u | Tendsto u P.l (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' := fun {u v} hu hv ↦ by
    change Tendsto u P.l (𝓝 0) at hu
    change Tendsto v P.l (𝓝 0) at hv
    have ht := hu.add hv
    rw [add_zero] at ht
    exact ht
  smul_mem' := fun r u hu ↦ by
    change Tendsto u P.l (𝓝 0) at hu
    have ht := hu.const_smul r
    rw [smul_zero] at ht
    exact ht

lemma nullSpace_mul {x : ℝ} (hu : u ∈ P.nullSpace) (hv : Tendsto v P.l (𝓝 x)) :
    v * u ∈ P.nullSpace := by
  change Tendsto u P.l (𝓝 0) at hu
  have ht := hv.mul hu
  rw [mul_zero] at ht
  exact ht

lemma nullSpace_cancel {x : ℝ} (hv : Tendsto v P.l (𝓝 x)) (hx : x ≠ 0)
    (hu : v * u ∈ P.nullSpace) : u ∈ P.nullSpace := by
  have hv' := hv.inv₀ hx
  have h : Tendsto (v⁻¹ * (v * u)) P.l (𝓝 0) := nullSpace_mul hu hv'
  apply h.congr'
  filter_upwards [hv.eventually_ne hx] with H he
  simp only [Pi.mul_apply,Pi.inv_apply, inv_mul_cancel_left₀ he]

end Axis
end GreenNeg.Algebra

namespace GreenNeg.Algebra

open Module Filter Topology

noncomputable def onQuot (B : Submodule ℚ Streams) (u : Streams)
    (hu : ∀ x ∈ B, u * x ∈ B) : Module.End ℚ (Streams ⧸ B) :=
  B.mapQ B (LinearMap.mulLeft ℚ u) (fun x hx ↦ hu x hx)

lemma onQuot_mk (B : Submodule ℚ Streams) (u : Streams)
    (hu : ∀ x ∈ B, u * x ∈ B) (x : Streams) :
    onQuot B u hu (B.mkQ x) = B.mkQ (u*x) := rfl

lemma onQuot_pow (B : Submodule ℚ Streams) (u : Streams)
    (hu : ∀ x ∈ B, u * x ∈ B) (x : Streams) (k : ℕ) :
    (onQuot B u hu ^ k) (B.mkQ x) = B.mkQ (u^k*x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, onQuot_mk, pow_succ', mul_assoc]

/-- Multiplication by y and z gives independent orbits in the quotient if every
nontrivial rational polynomial in y and z can be cancelled modulo B. -/
lemma onQuot_free (B : Submodule ℚ Streams) (y z : Streams)
    (hy : ∀ x ∈ B, y*x ∈ B) (hz : ∀ x ∈ B, z*x ∈ B)
    (h : ∀ m n (q : Rect m n → ℚ), (∃ p, q p ≠ 0) → ∀ x, bivar q y z * x ∈ B → x ∈ B) :
    FreePair (onQuot B y hy) (onQuot B z hz) := by
  intro v hv m n
  obtain ⟨x,rfl⟩ := B.mkQ_surjective v
  refine Fintype.linearIndependent_iff.mpr ?_
  intro q hq p
  by_contra hp
  apply hv
  apply (Submodule.Quotient.mk_eq_zero B).mpr
  apply h m n q ⟨p,hp⟩
  apply (Submodule.Quotient.mk_eq_zero B).mp
  change B.mkQ (bivar q y z * x) = 0
  rw [bivar, Finset.sum_mul, map_sum]
  refine (Finset.sum_congr rfl ?_).trans hq
  intro r _
  rw [smul_mul_assoc, map_smul]
  simp only [onQuot_pow,mul_assoc]

namespace Axis

structure Controlled (P : Axis) (u : Streams) : Prop where
  g : P.Grows u
  d : P.Den u

variable {P : Axis} {u v : Streams}

lemma Controlled.add (hu : P.Controlled u) (hv : P.Controlled v) :
    P.Controlled (u+v) := ⟨hu.g.add hv.g,hu.d.add hv.d⟩

lemma Controlled.mul (hu : P.Controlled u) (hv : P.Controlled v) :
    P.Controlled (u*v) := ⟨hu.g.mul hv.g,hu.d.mul hv.d⟩

lemma Controlled.smul (hu : P.Controlled u) (r : ℚ) :
    P.Controlled (r • u) := ⟨hu.g.smul r,hu.d.smul r⟩

lemma Controlled.const (P : Axis) (r : ℚ) :
    P.Controlled (fun _ ↦ (r:ℝ)) := ⟨Grows.const P _, Den.rat P r⟩

lemma Controlled.ofNat (P : Axis) (n : ℕ) : P.Controlled (n:Streams) := by
  have h := Controlled.const P (n:ℚ)
  simp only [Rat.cast_natCast] at h
  rw [show (n:Streams) = (fun _ : ℕ ↦ (n:ℝ)) by funext H; simp]
  exact h

lemma Controlled.pow (hu : P.Controlled u) (k : ℕ) : P.Controlled (u^k) := by
  induction k with
  | zero => simpa using Controlled.ofNat P 1
  | succ k ih => rw [pow_succ]; exact ih.mul hu

lemma Controlled.sum {ι : Type} (s : Finset ι) (f : ι → Streams)
    (hf : ∀ i, P.Controlled (f i)) : P.Controlled (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Controlled.ofNat P 0
  | insert i s hs ih =>
    rw [Finset.sum_insert hs]
    exact (hf i).add ih

lemma controlled_H (P : Axis) : P.Controlled hSeq := by
  refine ⟨⟨1, Eventually.of_forall fun H ↦ ?_⟩, Den.of_constMod ?_⟩
  · simp [hSeq]
  · exact Eventually.of_forall fun H ↦ ⟨H, by simp [hSeq]⟩

lemma controlled_mul (P : Axis) {α : ℝ} (hα : 1 < α) (hα' : α < 2) :
    P.Controlled (hMul α) := by
  refine ⟨⟨2,?_⟩,Den.of_constMod ?_⟩
  · filter_upwards [P.ge_real 2] with H hH
    have hpos : 0 ≤ α := by linarith
    change |(⌊α*H⌋₊:ℝ)| ≤ _
    rw [abs_of_nonneg (Nat.cast_nonneg _),sq]
    exact (Nat.floor_le (mul_nonneg hpos (Nat.cast_nonneg H))).trans
      (mul_le_mul_of_nonneg_right (hα'.le.trans hH) (Nat.cast_nonneg _))
  · exact Eventually.of_forall fun H ↦ ⟨⌊α*H⌋₊, by simp [hMul]⟩

lemma Controlled.stable (hu : P.Controlled u) : ∀ x ∈ P.small, u*x ∈ P.small :=
  fun _ hx ↦ small_mul hx hu.g hu.d

variable {α β : ℝ}

lemma far_free (P : Axis) (hp : GoodPair α β) :
    FreePair
      (onQuot P.small (hMul α) (P.controlled_mul hp.1 hp.2.1).stable)
      (onQuot P.small (hMul β) (P.controlled_mul hp.2.2.1 hp.2.2.2.1).stable) := by
  apply onQuot_free
  intro m n q hq x hx
  have hg : P.Controlled (bivar q (hMul α) (hMul β)) :=
    Controlled.sum _ _ fun p ↦ (((P.controlled_mul hp.1 hp.2.1).pow _).mul
      ((P.controlled_mul hp.2.2.1 hp.2.2.2.1).pow _)).smul (q p)
  exact small_cancel hg.g hg.d ((hp.far_ne q hq).filter_mono P.large) hx

lemma stable_ratio (P : Axis) {α : ℝ} (hα : 1 < α) :
    ∀ x ∈ P.nullSpace, hMul α / hSeq * x ∈ P.nullSpace :=
  fun _ hx ↦ P.nullSpace_mul hx ((ratio_lim hα).mono_left P.large)

lemma stable_inv (P : Axis) :
    ∀ x ∈ P.nullSpace, hSeq⁻¹ * x ∈ P.nullSpace := by
  have ht : Tendsto hSeq⁻¹ P.l (𝓝 0) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left P.large
    simp only [one_div] at h
    exact h
  exact fun _ hx ↦ P.nullSpace_mul hx ht

lemma arch_free (P : Axis) (hp : GoodPair α β) :
    FreePair
      (onQuot P.nullSpace (hMul α / hSeq) (P.stable_ratio hp.1))
      (onQuot P.nullSpace (hMul β / hSeq) (P.stable_ratio hp.2.2.1)) := by
  apply onQuot_free
  intro m n q hq x hx
  obtain ⟨z,hz,ht⟩ := hp.arch_ne q hq
  exact nullSpace_cancel (ht.mono_left P.large) hz hx

end Axis
end GreenNeg.Algebra

namespace GreenNeg.Algebra

open Module Filter Topology
variable {n b D : ℕ}

lemma lift_packed_mod {V : Type*} [AddCommGroup V] [Module ℚ V] (B : Submodule ℚ V)
    (s : Fin n → V) (hs : Packed b D (fun i ↦ B.mkQ (s i))) :
    ∃ f : Fin n → V, Packed b D f ∧ ∀ i, s i - f i ∈ B := by
  obtain ⟨θ,R,hR,hθ⟩ := hs
  choose g hg using fun j ↦ B.mkQ_surjective (θ j)
  refine ⟨mix R g, ⟨g,R,hR,fun _ ↦ rfl⟩, fun i ↦ ?_⟩
  apply (Submodule.Quotient.eq B).mp
  change B.mkQ (s i) = B.mkQ (mix R g i)
  simpa only [mix, map_sum, map_zsmul, hg] using hθ i

noncomputable def factors (α β : ℝ) : Fin 3 → Streams :=
  ![hSeq, hMul α, hMul β]

namespace Axis

variable {P : Axis} {u : Streams}

def Err (P : Axis) (D : ℕ) (u : Streams) : Prop :=
  ∀ᶠ H in P.l, |(nSeq*u) H| ≤ (D:ℝ)

lemma Err.tiny (h : P.Err D u) : u ∈ P.tiny := Grows.of_const_bound h

variable {α β : ℝ}

lemma control_factor (P : Axis) (hp : GoodPair α β) (j : Fin 3) :
    P.Controlled (factors α β j) := by
  fin_cases j
  · exact P.controlled_H
  · exact P.controlled_mul hp.1 hp.2.1
  · exact P.controlled_mul hp.2.2.1 hp.2.2.2.1

structure Relations (P : Axis) (α β : ℝ) (b D : ℕ) (s : Fin n → Streams) where
  M : Fin 4 → Fin n → Fin n → ℤ
  hM : ∀ j i, ∑ k, (M j i k).natAbs ≤ D
  F : Fin 4 → Fin n → Streams
  hF : ∀ j, Packed b D (F j)
  first : ∀ i, ∃ e, P.Err D e ∧
    P.ConstMod (s i - cSeq * (mix (M 0) s i + F 0 i + e))
  other : ∀ (j : Fin 3) i, ∃ e, P.Err D e ∧
    factors α β j * s i - mix (M j.succ) s i - F j.succ i - e ∈ P.tors

variable {s : Fin n → Streams}

private lemma Relations.far_pack (r : P.Relations α β b D s) (hp : GoodPair α β)
    (j : Fin 3) :
    Packed b (D+1) (fun i ↦
      (onQuot P.small (factors α β j) (P.control_factor hp j).stable)
        (P.small.mkQ (s i)) -
      mix (r.M j.succ) (fun k ↦ P.small.mkQ (s k)) i) := by
  let p := P.small.mkQ
  apply ((r.hF j.succ).map p.toAddMonoidHom).mono_height (Nat.le_succ D) |>.congr
  intro i
  obtain ⟨e,he,hj⟩ := r.other j i
  have h : factors α β j * s i - mix (r.M j.succ) s i - r.F j.succ i ∈ P.small := by
    have h1 : _ ∈ P.small := Submodule.mem_sup_right (S := P.tiny) hj
    have h2 : e ∈ P.small := Submodule.mem_sup_left he.tiny
    simpa only [sub_add_cancel] using P.small.add_mem h1 h2
  have heq : p (factors α β j * s i - mix (r.M j.succ) s i) = p (r.F j.succ i) :=
    (Submodule.Quotient.eq _).mpr h
  simp only [mix,map_sub,map_sum,map_zsmul] at heq
  exact heq.symm

private def delta (i k : Fin n) : ℤ := if i=k then 1 else 0

private lemma mix_delta {V : Type*} [AddCommGroup V] (v : Fin n → V) (i : Fin n) :
    mix delta v i = v i := by
  simp [mix, delta, ite_smul]

private lemma delta_count (i : Fin n) : ∑ k, (delta i k).natAbs ≤ D+1 := by
  simp [delta, apply_ite Int.natAbs]

/-- Use the two floor multipliers modulo small sequences. The packed part f
leaves a remainder u of size H^O(1)/N and a rational part v of denominator H^O(1). -/
lemma Relations.far (r : P.Relations α β b D s) (hp : GoodPair α β) :
    ∃ f u v : Fin n → Streams, Packed (numGen b) ((D+1)^numSteps b) f ∧
      (∀ i, u i ∈ P.tiny) ∧ (∀ i, v i ∈ P.tors) ∧
      ∀ i, s i = f i + u i + v i := by
  let y := onQuot P.small (hMul α) (P.controlled_mul hp.1 hp.2.1).stable
  let z := onQuot P.small (hMul β) (P.controlled_mul hp.2.2.1 hp.2.2.2.1).stable
  let L : Fin 3 → Module.End ℚ (Streams ⧸ P.small) := ![1,y,z]
  let M : Fin 3 → Fin n → Fin n → ℤ := ![delta,r.M 2,r.M 3]
  let t := fun i ↦ P.small.mkQ (s i)
  have hM : ∀ j i, ∑ k, (M j i k).natAbs ≤ D+1 := by
    intro j i
    fin_cases j
    · exact delta_count i
    · exact (r.hM 2 i).trans (Nat.le_succ _)
    · exact (r.hM 3 i).trans (Nat.le_succ _)
  have hf : FreePair (L 1) (L 2) := P.far_free hp
  have hx : ∀ j, Packed b (D+1) (fun i ↦ L j (t i) - mix (M j) t i) := by
    intro j
    fin_cases j
    · change Packed b (D+1) (fun i ↦ t i - mix delta t i)
      simp only [mix_delta,sub_self]
      exact Packed.zero _ _
    · exact r.far_pack hp 1
    · exact r.far_pack hp 2
  have h := packed_of_equations t (L := L) rfl hf 1 M hM (Nat.succ_pos D) hx
  obtain ⟨f,hf',hg⟩ := lift_packed_mod P.small s h
  choose u hu v hv he using fun i ↦ Submodule.mem_sup.mp (hg i)
  refine ⟨f,u,v,hf',hu,hv,fun i ↦ ?_⟩
  rw [add_assoc,he,add_sub_cancel]

end Axis
end GreenNeg.Algebra

namespace GreenNeg.Algebra

open Module Filter Topology
variable {n b D : ℕ}

lemma mix_mem_sub (M : Fin n → Fin n → ℤ) {s : Fin n → Streams}
    {B : Submodule ℚ Streams} (hs : ∀ i, s i ∈ B) (i : Fin n) : mix M s i ∈ B :=
  B.sum_mem fun k _ ↦ B.toAddSubgroup.zsmul_mem (hs k) _

lemma Packed.mul_stream {s : Fin n → Streams} (hs : Packed b D s) (w : Streams) :
    Packed b D (fun i ↦ w * s i) :=
  hs.map (AddMonoidHom.mulLeft w)

lemma mix_mul_stream (M : Fin n → Fin n → ℤ) (s : Fin n → Streams) (w : Streams) (i : Fin n) :
    mix M (fun k ↦ w * s k) i = w * mix M s i :=
  (mix_map M s (AddMonoidHom.mulLeft w) i).symm

def width (b : ℕ) : ℕ := (b+numGen b)+numGen b
def level (b : ℕ) : ℕ := numSteps b + 1

lemma height_orig (D b : ℕ) : D ≤ (D+1)^level b :=
  (Nat.le_succ D).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)

lemma height_far (D b : ℕ) : (D+1)^numSteps b ≤ (D+1)^level b :=
  Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)

lemma height_mix (D b : ℕ) : D*((D+1)^numSteps b) ≤ (D+1)^level b := by
  rw [level, pow_succ']
  exact Nat.mul_le_mul_right _ (Nat.le_succ D)

namespace Axis

variable {P : Axis} {α β : ℝ} {u : Streams}

lemma Err.null (h : P.Err D u) : hSeq⁻¹ * (nSeq * u) ∈ P.nullSpace := by
  change Tendsto (hSeq⁻¹ * (nSeq * u)) P.l (𝓝 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht : Tendsto (fun H : ℕ ↦ (D:ℝ)/H) P.l (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mono_left P.large
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht
  filter_upwards [h] with H hH
  rw [Real.norm_eq_abs, Pi.mul_apply,Pi.inv_apply,abs_mul,abs_inv,div_eq_inv_mul]
  change |(H:ℝ)|⁻¹ * _ ≤ _
  rw [abs_of_nonneg (Nat.cast_nonneg H)]
  exact mul_le_mul_of_nonneg_left hH (by positivity)

lemma null_eq {x y : Streams} (h : x =ᶠ[P.l] y) :
    P.nullSpace.mkQ x = P.nullSpace.mkQ y := by
  apply (Submodule.Quotient.eq _).mpr
  change Tendsto (x-y) P.l (𝓝 0)
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with H hH
  rw [Pi.sub_apply,hH,sub_self]

/-- A linear map separating the archimedean part from rational denominators. -/
structure Split (P : Axis) where
  p : Module.End ℚ Streams
  kills : ∀ x ∈ P.tors, p x = 0
  fixes : ∀ x ∈ P.wide, p x =ᶠ[P.l] x

lemma Split.reduce (f : P.Split) {x e r : Streams} (hx : x ∈ P.tiny)
    (he : P.Err D e) (hj : x - e - r ∈ P.tors) :
    P.nullSpace.mkQ (hSeq⁻¹ * (nSeq * x)) =
      P.nullSpace.mkQ (hSeq⁻¹ * (nSeq * f.p r)) := by
  have hr : f.p (x-e) = f.p r := by
    rw [← sub_eq_zero,← map_sub]
    exact f.kills _ hj
  have ht := f.fixes _ (P.tiny_le_wide (P.tiny.sub_mem hx he.tiny))
  rw [hr] at ht
  have heq : hSeq⁻¹ * (nSeq * f.p r) =ᶠ[P.l] hSeq⁻¹ * (nSeq * (x-e)) :=
    EventuallyEq.rfl.mul (EventuallyEq.rfl.mul ht)
  rw [null_eq heq,mul_sub,mul_sub,map_sub]
  have hzero : P.nullSpace.mkQ (hSeq⁻¹ * (nSeq * e)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr he.null
  rw [hzero,sub_zero]

noncomputable def archOps (P : Axis) (hp : GoodPair α β) :
    Fin 3 → Module.End ℚ (Streams ⧸ P.nullSpace) :=
  ![1, onQuot P.nullSpace (hMul α / hSeq) (P.stable_ratio hp.1),
       onQuot P.nullSpace (hMul β / hSeq) (P.stable_ratio hp.2.2.1)]

noncomputable def archT (P : Axis) : Module.End ℚ (Streams ⧸ P.nullSpace) :=
  onQuot P.nullSpace hSeq⁻¹ P.stable_inv

lemma archOps_apply (P : Axis) (hp : GoodPair α β) (j : Fin 3) (u : Streams) :
    P.archOps hp j (P.nullSpace.mkQ (nSeq * u)) =
      P.nullSpace.mkQ (hSeq⁻¹ * (nSeq * (factors α β j * u))) := by
  have haux (v : Streams) :
      v / hSeq * (nSeq * u) = hSeq⁻¹ * (nSeq * (v * u)) := by
    funext H
    simp only [Pi.mul_apply,Pi.inv_apply,div_eq_inv_mul]
    ring
  fin_cases j
  · change P.nullSpace.mkQ (nSeq*u) = P.nullSpace.mkQ (hSeq⁻¹ * (nSeq * (hSeq*u)))
    apply null_eq
    filter_upwards [P.ge 1] with H hH
    have hz : hSeq H ≠ 0 := by
      change (H:ℝ) ≠ 0
      exact_mod_cast (show H ≠ 0 by omega)
    simp only [Pi.mul_apply,Pi.inv_apply]
    rw [mul_left_comm (nSeq H), inv_mul_cancel_left₀ hz]
  · exact congrArg P.nullSpace.mkQ (haux (hMul α))
  · exact congrArg P.nullSpace.mkQ (haux (hMul β))

lemma archT_apply (P : Axis) (M : Fin n → Fin n → ℤ) (u : Fin n → Streams) (i : Fin n) :
    P.archT (mix M (fun k ↦ P.nullSpace.mkQ (nSeq * u k)) i) =
      P.nullSpace.mkQ (hSeq⁻¹ * (nSeq * mix M u i)) := by
  rw [← mix_mul_stream M u nSeq i, ← onQuot_mk P.nullSpace hSeq⁻¹ P.stable_inv]
  simp only [mix,map_sum,map_zsmul,archT]

end Axis
end GreenNeg.Algebra

namespace GreenNeg.Algebra.Axis

open Module Filter Topology
variable {P : Axis} {α β : ℝ} {n b D : ℕ}
variable {s f u v : Fin n → Streams}

/-- Decomposition obtained after compressing in the far quotient. -/
structure Parts (P : Axis) (b D : ℕ) (s f u v : Fin n → Streams) : Prop where
  hF : Packed (numGen b) ((D+1)^numSteps b) f
  hU : ∀ i, u i ∈ P.tiny
  hV : ∀ i, v i ∈ P.tors
  eq : ∀ i, s i = f i + u i + v i

lemma Parts.mix_eq (w : P.Parts b D s f u v) (M : Fin n → Fin n → ℤ) (i : Fin n) :
    mix M s i = mix M f i + mix M u i + mix M v i := by
  have hs : s = fun k ↦ (f k + u k) + v k := funext w.eq
  rw [hs, mix_add _ (fun k ↦ f k + u k) v, mix_add _ f u]

variable (r : P.Relations α β b D s) (w : P.Parts b D s f u v)

noncomputable def Relations.aux (r : P.Relations α β b D s) (f : Fin n → Streams) (j : Fin 3)
    (i : Fin n) : Streams :=
  r.F j.succ i + mix (r.M j.succ) f i - factors α β j * f i

include r w in
lemma Relations.aux_packed (j : Fin 3) :
    Packed (width b) ((D+1)^level b) (r.aux f j) := by
  have h₁ := (r.hF j.succ).mono_height (height_orig D b)
  have h₂ := (w.hF.mix _ (r.hM j.succ)).mono_height (height_mix D b)
  have h₃ := (w.hF.mul_stream (factors α β j)).mono_height (height_far D b)
  exact (h₁.add h₂).sub h₃

include r w in
lemma Relations.arch_aux (hp : GoodPair α β) (j : Fin 3) (i : Fin n) :
    ∃ e, P.Err D e ∧ factors α β j * u i - mix (r.M j.succ) u i - e -
       r.aux f j i ∈ P.tors := by
  obtain ⟨e,he,hj⟩ := r.other j i
  have hv : factors α β j * v i - mix (r.M j.succ) v i ∈ P.tors :=
    P.tors.sub_mem (tors_mul (w.hV i) (P.control_factor hp j).d) (mix_mem_sub _ w.hV i)
  refine ⟨e,he,?_⟩
  have hsm := w.mix_eq (r.M j.succ) i
  have hh := P.tors.sub_mem hj hv
  rw [hsm, w.eq i] at hh
  convert hh using 1
  unfold Relations.aux
  ring

include r w in
lemma Relations.arch_pack (hp : GoodPair α β) (p : P.Split) (j : Fin 3) :
    Packed (width b) ((D+1)^level b) (fun i ↦
      P.archOps hp j (P.nullSpace.mkQ (nSeq*u i)) -
      P.archT (mix (r.M j.succ) (fun k ↦ P.nullSpace.mkQ (nSeq*u k)) i)) := by
  have hr := (r.aux_packed w j).map p.p.toAddMonoidHom
  have hu := (((hr.mul_stream nSeq).mul_stream hSeq⁻¹).map P.nullSpace.mkQ.toAddMonoidHom)
  apply hu.congr
  intro i
  obtain ⟨e,he,hj⟩ := r.arch_aux w hp j i
  have hx : factors α β j * u i - mix (r.M j.succ) u i ∈ P.tiny :=
    P.tiny.sub_mem (tiny_mul (w.hU i) (P.control_factor hp j).g) (mix_mem_sub _ w.hU i)
  have ha := p.reduce hx he hj
  simp only [mul_sub,map_sub] at ha
  rw [P.archOps_apply, P.archT_apply]
  exact ha.symm

include r w in
/-- Project away rational denominators, then rescale by N/H. The three equations
for N u now have multipliers 1, ⌊αH⌋/H, ⌊βH⌋/H and errors tending to zero. -/
lemma Relations.arch (hp : GoodPair α β) (p : P.Split) :
    ∃ u' : Fin n → Streams,
      Packed (numGen (width b)) (((D+1)^level b)^numSteps (width b)) u' ∧
      ∀ i, nSeq * (u i - u' i) ∈ P.nullSpace := by
  let M := fun j : Fin 3 ↦ r.M j.succ
  let x := fun i ↦ nSeq * u i
  have hM : ∀ j i, ∑ k, (M j i k).natAbs ≤ (D+1)^level b :=
    fun j i ↦ (r.hM j.succ i).trans (height_orig D b)
  have hf : FreePair (P.archOps hp 1) (P.archOps hp 2) := P.arch_free hp
  have ht := packed_of_equations (fun i ↦ P.nullSpace.mkQ (x i))
    (L := P.archOps hp) rfl hf P.archT M hM
      (Nat.one_le_pow _ _ (Nat.succ_pos _)) (r.arch_pack w hp p)
  obtain ⟨g,hg,hg'⟩ := lift_packed_mod P.nullSpace x ht
  refine ⟨_, hg.mul_stream nSeq⁻¹, fun i ↦ ?_⟩
  have he : nSeq * (nSeq⁻¹ * g i) = g i := by
    funext H
    simp only [Pi.mul_apply,Pi.inv_apply, mul_inv_cancel_left₀ (nSeq_pos H).ne']
  rw [mul_sub,he]
  exact hg' i

end GreenNeg.Algebra.Axis

namespace GreenNeg.Algebra

open Module Filter Topology

def exponent (b : ℕ) := level b * (numSteps (width b) + 1)
def bound (b : ℕ) := (numGen b + numGen (width b) + width b) + exponent b

theorem bound_pos (b : ℕ) : 1 ≤ bound b := by
  have hp : 0 < exponent b := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  unfold bound
  omega

lemma bound_far (D b : ℕ) : (D+1)^level b ≤ (D+1)^bound b := by
  apply Nat.pow_le_pow_right (Nat.succ_pos _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

lemma bound_arch (D b : ℕ) : ((D+1)^level b)^numSteps (width b) ≤ (D+1)^bound b := by
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (Nat.succ_pos _)
  exact le_trans (Nat.mul_le_mul_left (level b) (Nat.le_succ _)) (Nat.le_add_left _ _)

namespace Axis

variable {P : Axis} {x y z : Streams} {α β : ℝ} {n b D : ℕ}

lemma ConstMod.add (hx : P.ConstMod x) (hy : P.ConstMod y) : P.ConstMod (x+y) := by
  filter_upwards [hx,hy] with H hx' hy'
  obtain ⟨m,hm⟩ := hx'
  obtain ⟨k,hk⟩ := hy'
  exact ⟨m+k,by rw [Pi.add_apply,hm,hk, Int.cast_add]⟩

lemma Split.remaining (p : P.Split) {v : Streams}
    (hv : v ∈ P.tors) (hy : y ∈ P.wide) (hz : P.ConstMod z)
    (h : v = x + y + z) : P.ConstMod (v - (x - p.p x)) := by
  have hzero := p.kills v hv
  have hzt : z ∈ P.tors := Den.of_constMod hz
  rw [h, map_add,map_add, p.kills z hzt, add_zero] at hzero
  filter_upwards [hz,p.fixes _ hy] with H hH hY
  obtain ⟨m,hm⟩ := hH
  refine ⟨m, ?_⟩
  have hh : p.p x H + y H = 0 := by
    rw [← hY]
    exact congrFun hzero H
  rw [h]
  simp only [Pi.sub_apply, Pi.add_apply]
  linarith

variable {s f u v : Fin n → Streams}
variable (r : P.Relations α β b D s) (w : P.Parts b D s f u v)

include r w in
/-- In the first equation the factor c clears the denominators of v. The terms
from u and the error lie in the enlarged tiny subspace, so subtracting the
projection leaves v modulo integers as a packed combination. -/
lemma Relations.torsion (p : P.Split) :
    ∃ v' : Fin n → Streams, Packed (width b) ((D+1)^level b) v' ∧
      ∀ i, P.ConstMod (v i - v' i) := by
  let g := fun i ↦ cSeq * (r.F 0 i + mix (r.M 0) f i) - f i
  have hg : Packed (width b) ((D+1)^level b) g := by
    have h₁ := (r.hF 0).mono_height (height_orig D b)
    have h₂ := (w.hF.mix _ (r.hM 0)).mono_height (height_mix D b)
    exact ((h₁.add h₂).mul_stream cSeq).sub (w.hF.mono_height (height_far D b))
  let q := (LinearMap.id : Module.End ℚ Streams) - p.p
  refine ⟨_, hg.map q.toAddMonoidHom, fun i ↦ ?_⟩
  obtain ⟨e,he,hz⟩ := r.first i
  have hv : P.ConstMod (cSeq * mix (r.M 0) v i) :=
    Den.c_mul (mix_mem_sub _ w.hV i)
  have hu : cSeq * (mix (r.M 0) u i + e) - u i ∈ P.wide :=
    P.wide.sub_mem (tiny_mul_c (P.tiny.add_mem (mix_mem_sub _ w.hU i) he.tiny))
      (P.tiny_le_wide (w.hU i))
  apply p.remaining (x := g i) (w.hV i) hu (hv.add hz)
  dsimp [g]
  rw [w.mix_eq (r.M 0) i, w.eq i]
  ring

include r in
theorem Relations.compress (hp : GoodPair α β) :
    ∃ h : Fin n → Streams, Packed (bound b) ((D+1)^bound b) h ∧
      ∀ i, ∃ z : Streams, P.ConstMod z ∧ nSeq * (s i - h i - z) ∈ P.nullSpace := by
  obtain ⟨f,u,v,hF,hU,hV,he⟩ := r.far hp
  let w : P.Parts b D s f u v := ⟨hF,hU,hV,he⟩
  obtain ⟨p,hp₁,hp₂⟩ := P.projection
  let p' : P.Split := ⟨p,hp₁,hp₂⟩
  obtain ⟨u',hu,hu'⟩ := r.arch w hp p'
  obtain ⟨v',hv,hv'⟩ := r.torsion w p'
  have h₁ := hF.mono_height ((height_far D b).trans (bound_far D b))
  have h₂ := hu.mono_height (bound_arch D b)
  have h₃ := hv.mono_height (bound_far D b)
  refine ⟨_, ((h₁.add h₂).add h₃).mono_size (Nat.le_add_right _ _), fun i ↦ ?_⟩
  refine ⟨_, hv' i, ?_⟩
  rw [he]
  convert hu' i using 1
  ring

end Axis
end GreenNeg.Algebra

namespace GreenNeg.Algebra

open Module Filter Topology

noncomputable def wrap (H : ℕ) : Streams →+ UnitAddCircle where
  toFun x := (x H : UnitAddCircle)
  map_zero' := AddCircle.coe_zero _
  map_add' x y := AddCircle.coe_add _ (x H) (y H)

lemma wrap_norm (H : ℕ) (x : Streams) :
    ‖wrap H x‖ = |x H - round (x H)| := UnitAddCircle.norm_eq

lemma wrap_zero (H : ℕ) (x : Streams) : wrap H x = 0 ↔ ∃ m : ℤ, x H = m := by
  change ((x H : ℝ) : UnitAddCircle) = 0 ↔ _
  rw [AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one, eq_comm (a := x H)]

lemma wrap_mul (H m : ℕ) (x y : Streams) (hm : x H = (m:ℝ)) :
    wrap H (x*y) = m • wrap H y := by
  change (((x H * y H : ℝ)) : UnitAddCircle) = m • (y H : UnitAddCircle)
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul,hm]

variable {n b D : ℕ} {α β : ℝ}

noncomputable def wrapped (x : Fin n → Streams) (H : ℕ) : Fin n → UnitAddCircle :=
  fun i ↦ wrap H (x i)

lemma wrapped_surj (s : ℕ → Fin n → UnitAddCircle) :
    ∃ x : Fin n → Streams, ∀ H, wrapped x H = s H := by
  have surj : ∀ y : UnitAddCircle, ∃ r : ℝ, (r:UnitAddCircle) = y := by
    rintro ⟨r⟩
    exact ⟨r,rfl⟩
  choose u hu using surj
  exact ⟨fun i H ↦ u (s H i), fun H ↦ funext fun i ↦ hu _⟩

lemma wrapped_mix (M : Fin n → Fin b → ℤ) (x : Fin b → Streams) (i : Fin n) (H : ℕ) :
    wrap H (mix M x i) = mix M (wrapped x H) i :=
  mix_map M x (wrap H) i

lemma wrap_factor (j : Fin 3) (H : ℕ) (s t : Streams)
    (he : c H • wrap H t = wrap H s) :
    wrap H (factors α β j * s) = a α β H j.succ • wrap H t := by
  fin_cases j
  · change wrap H (hSeq*s) = (c H * H) • wrap H t
    rw [wrap_mul H H hSeq s rfl, ← he, smul_smul, Nat.mul_comm]
  · change wrap H (hMul α*s) = (c H * ⌊α*H⌋₊) • wrap H t
    rw [wrap_mul H ⌊α * H⌋₊ (hMul α) s rfl, ← he, smul_smul, Nat.mul_comm]
  · change wrap H (hMul β*s) = (c H * ⌊β*H⌋₊) • wrap H t
    rw [wrap_mul H ⌊β * H⌋₊ (hMul β) s rfl, ← he, smul_smul, Nat.mul_comm]

def Fits (α β : ℝ) (D : ℕ) (M : Fin 4 → Fin n → Fin n → ℤ)
    (R : Fin 4 → Fin n → Fin b → ℤ) (H : ℕ)
    (s t : Fin n → UnitAddCircle) (l : Fin b → UnitAddCircle) : Prop :=
  (∀ i, c H • t i = s i) ∧
  ∀ j i, ‖a α β H j • t i - (mix (M j) s i + mix (R j) l i)‖ ≤ (D : ℝ) / N H

def GoodBox (b D H : ℕ) (s : Fin n → UnitAddCircle) (ε : ℝ) : Prop :=
  ∃ θ : Fin (bound b) → UnitAddCircle, ∀ i, ∃ w : Fin (bound b) → ℤ,
    (∀ j, (w j).natAbs ≤ (D+1)^bound b) ∧
    ‖s i - ∑ j, w j • θ j‖ ≤ ε / N H

namespace Axis

variable {P : Axis}

lemma small_error (u : Streams) (hu : ∀ᶠ H in P.l, ‖wrap H u‖ ≤ (D:ℝ)/N H) :
    ∃ e, P.Err D e ∧ P.ConstMod (u - e) := by
  let e : Streams := fun H ↦ u H - round (u H)
  refine ⟨e, ?_, ?_⟩
  · filter_upwards [hu] with H hH
    rw [wrap_norm] at hH
    change |u H - round (u H)| ≤ (D:ℝ)/nSeq H at hH
    rw [Pi.mul_apply,abs_mul,abs_of_pos (nSeq_pos H),mul_comm]
    exact (le_div_iff₀ (nSeq_pos H)).mp hH
  · exact Eventually.of_forall fun H ↦ ⟨round (u H),by simp [e]⟩

lemma relations_of_fits (M : Fin 4 → Fin n → Fin n → ℤ)
    (R : Fin 4 → Fin n → Fin b → ℤ) (s t : Fin n → Streams) (l : Fin b → Streams)
    (hM : ∀ j i, ∑ k, (M j i k).natAbs ≤ D)
    (hR : ∀ j i, ∑ k, (R j i k).natAbs ≤ D)
    (h : ∀ᶠ H in P.l, Fits α β D M R H (wrapped s H) (wrapped t H) (wrapped l H)) :
    Nonempty (P.Relations α β b D s) := by
  refine ⟨⟨M, hM, fun j ↦ mix (R j) l, fun j ↦ packed_mix _ _ (hR j), ?_, ?_⟩⟩
  · intro i
    have hh : ∀ᶠ H in P.l,
        ‖wrap H (t i - (mix (M 0) s i + mix (R 0) l i))‖ ≤ (D:ℝ)/N H := by
      filter_upwards [h] with H hH
      rw [map_sub,map_add,wrapped_mix,wrapped_mix]
      have h0 := hH.2 0 i
      rw [show a α β H 0 = 1 from rfl,one_smul] at h0
      exact h0
    obtain ⟨e,he,hz⟩ := small_error _ hh
    refine ⟨e,he,?_⟩
    filter_upwards [h,hz] with H hH hz'
    have hw := (wrap_zero H _).mpr hz'
    rw [map_sub,map_sub,sub_eq_zero,sub_eq_iff_eq_add',← map_add] at hw
    apply (wrap_zero H _).mp
    rw [map_sub,sub_eq_zero,wrap_mul H (c H) cSeq _ rfl,← hw]
    exact (hH.1 i).symm
  · intro j i
    have hh : ∀ᶠ H in P.l,
        ‖wrap H (factors α β j * s i - mix (M j.succ) s i - mix (R j.succ) l i)‖ ≤
          (D:ℝ)/N H := by
      filter_upwards [h] with H hH
      rw [map_sub,map_sub,wrap_factor j H _ (t i) (hH.1 i),wrapped_mix,wrapped_mix,sub_sub]
      exact hH.2 _ _
    obtain ⟨e,he,hz⟩ := small_error _ hh
    exact ⟨e,he,Den.of_constMod hz⟩

lemma negligible_mod {x z : Streams} (hz : P.ConstMod z) (hx : nSeq * (x-z) ∈ P.nullSpace)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ H in P.l, ‖wrap H x‖ ≤ ε / N H := by
  change Tendsto (nSeq * (x-z)) P.l (𝓝 0) at hx
  filter_upwards [hz,Metric.tendsto_nhds.mp hx ε hε] with H hz' h
  obtain ⟨m,hm⟩ := hz'
  rw [Real.dist_eq,sub_zero,Pi.mul_apply,Pi.sub_apply,hm,
    abs_mul,abs_of_pos (nSeq_pos H),mul_comm] at h
  rw [wrap_norm]
  exact (round_le _ _).trans ((le_div_iff₀ (nSeq_pos H)).mpr h.le)

lemma to_box {s : Fin n → Streams} (r : P.Relations α β b D s)
    (hp : GoodPair α β) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H in P.l, GoodBox b D H (wrapped s H) ε := by
  obtain ⟨f, ⟨θ,R,hR,hf⟩,ht⟩ := r.compress hp
  have hall : ∀ᶠ H in P.l, ∀ i, ‖wrap H (s i - f i)‖ ≤ ε / N H := by
    rw [Filter.eventually_all]
    intro i
    obtain ⟨z,hz,hz'⟩ := ht i
    exact negligible_mod hz hz' hε
  filter_upwards [hall] with H hH
  refine ⟨wrapped θ H, fun i ↦ ⟨R i, hR i, ?_⟩⟩
  have hi := hH i
  rw [map_sub,hf,map_sum] at hi
  simp only [map_zsmul] at hi
  exact hi

end Axis
end GreenNeg.Algebra

namespace GreenNeg.Algebra

open Module Filter Topology

/-- A failure for arbitrarily large H supplies real sequences of counterexamples
along the filter of bad indices. The sequence decomposition gives the required
box eventually along that same filter. -/
theorem GoodPair.compression {α β : ℝ} (hp : GoodPair α β) : Compression α β := by
  intro b
  refine ⟨bound b, bound_pos b, ?_⟩
  intro D n M R hM hR ε hε
  let bad (H : ℕ) := ∃ (s t : Fin n → UnitAddCircle) (l : Fin b → UnitAddCircle),
    Fits α β D M R H s t l ∧ ¬ GoodBox b D H s ε
  by_contra hfail
  have hbad : ∃ᶠ H in atTop, bad H := by
    apply (Filter.not_eventually.mp hfail).mono
    intro H hH
    by_contra h
    exact hH (fun s t l h₁ h₂ ↦
      Classical.byContradiction fun hn ↦ h ⟨s,t,l,⟨h₁,h₂⟩,hn⟩)
  let P : Axis := ⟨atTop ⊓ 𝓟 {H | bad H}, inf_le_left⟩
  have hP : P.l.NeBot := Filter.frequently_iff_neBot.mp hbad
  have hev : ∀ᶠ H in P.l, bad H :=
    Filter.eventually_inf_principal.mpr (Eventually.of_forall fun _ h ↦ h)
  have hchoose : ∀ H : ℕ, ∃ (s t : Fin n → UnitAddCircle) (l : Fin b → UnitAddCircle),
      bad H → Fits α β D M R H s t l ∧ ¬ GoodBox b D H s ε := by
    intro H
    by_cases hH : bad H
    · obtain ⟨s,t,l,h⟩ := hH
      exact ⟨s,t,l,fun _ ↦ h⟩
    exact ⟨0,0,0,fun h ↦ (hH h).elim⟩
  choose s t l hs using hchoose
  obtain ⟨s',hs'⟩ := wrapped_surj s
  obtain ⟨t',ht'⟩ := wrapped_surj t
  obtain ⟨l',hl'⟩ := wrapped_surj l
  have hfit : ∀ᶠ H in P.l, Fits α β D M R H (wrapped s' H) (wrapped t' H) (wrapped l' H) := by
    filter_upwards [hev] with H hH
    rw [hs',ht',hl']
    exact (hs H hH).1
  obtain ⟨r⟩ := Axis.relations_of_fits M R s' t' l' hM hR hfit
  obtain ⟨H,hH,hbox⟩ := (hev.and (Axis.to_box r hp hε)).exists
  rw [hs'] at hbox
  exact (hs H hH).2 hbox

end GreenNeg.Algebra

/- ## 8. Applying compression on the circle

There are only finitely many integer matrices at fixed dimensions and
coefficient bounds. We can therefore choose H uniformly over these matrices.
The difference between the shifts at t and (1 − c)t recovers c t, so the
resulting approximation holds on the entire support of p.
-/

noncomputable section
open Finset Filter
open scoped Classical BigOperators
namespace GreenNeg

variable {m q N n b D K : ℕ} [NeZero m]

def Approx (θ : Fin K → UnitAddCircle) (B : ℕ) (ε : ℝ) (x : UnitAddCircle) : Prop :=
  ∃ w : Fin K → ℤ, (∀ j, (w j).natAbs ≤ B) ∧ ‖x - ∑ j, w j • θ j‖ ≤ ε

def CompressAt (K D n b H : ℕ) (α β : ℝ) : Prop :=
  ∀ (M : Fin 4 → Fin n → Fin n → ℤ) (R : Fin 4 → Fin n → Fin b → ℤ),
    (∀ j i, ∑ k, (M j i k).natAbs ≤ D) →
    (∀ j i, ∑ k, (R j i k).natAbs ≤ D) →
    ∀ (s t : Fin n → UnitAddCircle) (l : Fin b → UnitAddCircle),
    (∀ i, Algebra.c H • t i = s i) →
    (∀ j i, ‖Algebra.a α β H j • t i -
        ((∑ k, M j i k • s k) + (∑ k, R j i k • l k))‖ ≤ (D : ℝ) / Algebra.N H) →
    ∃ θ : Fin K → UnitAddCircle, ∀ i, Approx θ ((D+1)^K) (1 / Algebra.N H) (s i)

lemma finite_rows (n k D : ℕ) :
    {M : Fin 4 → Fin n → Fin k → ℤ | ∀ j i, ∑ t, (M j i t).natAbs ≤ D}.Finite := by
  have h : {M : Fin 4 → Fin n → Fin k → ℤ |
      ∀ j i t, M j i t ∈ Set.Icc (-(D:ℤ)) (D:ℤ)}.Finite :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ =>
      Set.Finite.pi' fun _ => Set.finite_Icc _ _
  apply h.subset
  intro M hM j i t
  have ha := (single_le_sum (f:=fun t => (M j i t).natAbs)
    (fun _ _ => Nat.zero_le _) (mem_univ t)).trans (hM j i)
  rw [Set.mem_Icc]
  omega

lemma compress_uniform {α β : ℝ} (h : Algebra.Compression α β) (b : ℕ) :
    ∃ K, 1 ≤ K ∧ ∀ D n, ∀ᶠ H in atTop, CompressAt K D n b H α β := by
  obtain ⟨K,hK,h⟩ := h b
  refine ⟨K,hK,fun D n => ?_⟩
  have aux : ∀ᶠ H in atTop, ∀ M ∈ {M : Fin 4 → Fin n → Fin n → ℤ |
      ∀ j i, ∑ t, (M j i t).natAbs ≤ D}, ∀ R ∈ {R : Fin 4 → Fin n → Fin b → ℤ |
      ∀ j i, ∑ t, (R j i t).natAbs ≤ D},
      ∀ (s t : Fin n → UnitAddCircle) (l : Fin b → UnitAddCircle),
        (∀ i, Algebra.c H • t i = s i) →
        (∀ j i, ‖Algebra.a α β H j • t i -
          ((∑ k, M j i k • s k) + (∑ k, R j i k • l k))‖ ≤ (D : ℝ) / Algebra.N H) →
        ∃ θ : Fin K → UnitAddCircle, ∀ i, Approx θ ((D+1)^K) (1 / Algebra.N H) (s i) := by
    exact (eventually_all_finite (finite_rows n n D)).mpr fun M hM =>
      (eventually_all_finite (finite_rows n b D)).mpr fun R hR =>
        h D n M R hM hR 1 one_pos
  exact aux.mono fun _ hx M R hM hR => hx M hM R hR

lemma near_circle {x : ZMod m} (hm : m = q*N) (hx : Near (q*D) x) :
    ‖ZMod.toAddCircle x‖ ≤ (D:ℝ)/N := by
  obtain ⟨z,hz,rfl⟩ := hx
  have hp : 0 < q*N := hm ▸ NeZero.pos m
  have hq : (0:ℝ) < q := by exact_mod_cast (Nat.pos_of_mul_pos_right hp)
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [ZMod.toAddCircle_intCast, UnitAddCircle.norm_eq]
  calc
    _ ≤ |(z:ℝ) / m| := by simpa using round_le ((z:ℝ) / m) 0
    _ = (z.natAbs:ℝ) / (m:ℝ) := by rw [abs_div, abs_of_pos hm', Nat.cast_natAbs, Int.cast_abs]
    _ ≤ (↑(q*D):ℝ) / (m:ℝ) := by gcongr
    _ = (D:ℝ)/N := by
      rw [hm, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hq.ne']

lemma block_circle {z : Fin n → ZMod m} {x l : ZMod m} (hm : m = q*N)
    (h : Block q D z (x-l)) :
    ∃ v : Fin n → ℤ, (∑ i, (v i).natAbs) ≤ D ∧
      ‖ZMod.toAddCircle x - ((∑ i, v i • ZMod.toAddCircle (z i)) +
         ZMod.toAddCircle l)‖ ≤ (D:ℝ)/N := by
  obtain ⟨v,hv,hn⟩ := h
  refine ⟨v,hv,?_⟩
  have hx := near_circle hm hn
  rw [map_sub,map_sub,map_sum] at hx
  simp only [map_zsmul] at hx
  rwa [add_comm, ← sub_sub]

def modularRow (α β : ℝ) (H : ℕ) (m : ℕ) (j : Fin 4) : ZMod m :=
  (Algebra.a α β H j : ZMod m)

lemma char_nsmul (a : ℕ) (t : ZMod m) :
    a • ZMod.toAddCircle t = ZMod.toAddCircle ((a:ZMod m)*t) := by
  rw [← map_nsmul, nsmul_eq_mul]

lemma compressed_base {α β : ℝ} {H : ℕ} (hm : m = q * Algebra.N H)
    (hD : 1 ≤ D) (hC : CompressAt K D n b H α β)
    {p : ZMod m → ℝ} {z : Fin n → ZMod m} {l : Fin b → ZMod m}
    (h : Traces q D (modularRow α β H m) (Algebra.c H : ZMod m) p z l) :
    ∃ θ : Fin K → UnitAddCircle, ∀ i,
      Approx θ ((D+1)^K) (1 / Algebra.N H) (ZMod.toAddCircle (z i)) := by
  choose t ht ht' _ using (fun i => h.2 (z i) (h.1 i))
  choose idx hidx using (fun j i => ht' i j)
  choose M hM hM' using (fun j i => block_circle hm (hidx j i))
  let R := fun (j : Fin 4) (i : Fin n) (k : Fin b) =>
    if idx j i = k then (1:ℤ) else 0
  have hR (j : Fin 4) (i : Fin n) : ∑ k, (R j i k).natAbs ≤ D := by
    simpa [R,apply_ite] using hD
  apply hC M R hM hR (fun i => ZMod.toAddCircle (z i))
    (fun i => ZMod.toAddCircle (t i)) (fun k => ZMod.toAddCircle (l k))
  · intro i; rw [char_nsmul, ht]
  · intro j i
    have he : ∑ k, R j i k • ZMod.toAddCircle (l k) = ZMod.toAddCircle (l (idx j i)) := by
      simp [R,ite_smul]
    rw [he, char_nsmul]
    exact hM' _ _

lemma Approx.sub {θ : Fin K → UnitAddCircle} {x y : UnitAddCircle} {ε : ℝ}
    (hx : Approx θ D ε x) (hy : Approx θ D ε y) :
    Approx θ (D+D) (ε+ε) (x-y) := by
  obtain ⟨u,hu,hux⟩ := hx
  obtain ⟨v,hv,hvy⟩ := hy
  refine ⟨fun i => u i - v i,fun i =>
    (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hu i) (hv i)),?_⟩
  simp only [sub_smul,sum_sub_distrib]
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (add_le_add hux hvy)

lemma Approx.mono {θ : Fin K → UnitAddCircle} {x : UnitAddCircle} {ε ε' : ℝ} {B : ℕ}
    (hx : Approx θ D ε x) (h : D ≤ B) (he : ε ≤ ε') : Approx θ B ε' x := by
  obtain ⟨u,hu,hx⟩ := hx
  exact ⟨u,fun i => (hu i).trans h,hx.trans he⟩

lemma Approx.lin {θ : Fin K → UnitAddCircle} {x : Fin n → UnitAddCircle}
    {ε : ℝ} {B : ℕ} (he : 0 ≤ ε)
    (hx : ∀ i, Approx θ B ε (x i)) (v : Fin n → ℤ) (hv : (∑ i, (v i).natAbs) ≤ D) :
    Approx θ (D*B) ((D:ℝ)*ε) (∑ i, v i • x i) := by
  choose w hw hw' using hx
  refine ⟨fun j => ∑ i, v i * w i j, ?_, ?_⟩
  · intro j
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i, (v i).natAbs * B := sum_le_sum fun i _ => by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (hw _ _)
      _ ≤ _ := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ hv
  · simp only [sum_smul,mul_smul]
    rw [sum_comm (f:=fun j i => v i • w i j • θ j)]
    simp_rw [sum_zsmul, ← sum_sub_distrib, ← smul_sub]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i, ((v i).natAbs:ℝ) * ε := sum_le_sum fun i _ => by
        apply (norm_zsmul_le _ _).trans
        rw [Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
        exact mul_le_mul_of_nonneg_left (hw' _) (abs_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul,← Nat.cast_sum]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv) he

lemma Approx.offset {θ : Fin K → UnitAddCircle} {x y : UnitAddCircle}
    {ε ε' : ℝ} {B : ℕ} (h : Approx θ B ε y)
    (l : Fin b → UnitAddCircle) (j : Fin b)
    (hx : ‖x - (y + l j)‖ ≤ ε') :
    Approx (Fin.append θ l) (B+1) (ε'+ε) x := by
  obtain ⟨v,hv,hv'⟩ := h
  let z := fun i : Fin b => if j = i then (1:ℤ) else 0
  refine ⟨Fin.append v z, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [Fin.append_left]; exact Nat.le_succ_of_le (hv _)
    · rw [Fin.append_right]
      unfold z
      split <;> simp
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    have hz : ∑ i, z i • l i = l j := by simp [z,ite_smul]
    rw [hz, show x - ((∑ i, v i • θ i) + l j) =
        (x - (y + l j)) + (y - ∑ i, v i • θ i) by abel]
    exact (norm_add_le _ _).trans (add_le_add hx hv')

lemma approximate_trace {α β : ℝ} {H : ℕ} (hm : m = q * Algebra.N H)
    (hD : 1 ≤ D) (hC : CompressAt K D n b H α β)
    {p : ZMod m → ℝ} {z : Fin n → ZMod m} {l : Fin b → ZMod m}
    (h : Traces q D (modularRow α β H m) (Algebra.c H : ZMod m) p z l) :
    ∃ θ : Fin (K+b) → UnitAddCircle, ∀ s, 0 < p s →
      Approx θ (4*(D+1)^(K+1)) ((4*D:ℝ) / Algebra.N H) (ZMod.toAddCircle s) := by
  obtain ⟨θ,hθ⟩ := compressed_base hm hD hC h
  let l' := fun i => ZMod.toAddCircle (l i)
  refine ⟨Fin.append θ l', fun s hs => ?_⟩
  obtain ⟨t,ht,ht',ht''⟩ := h.2 s hs
  let B := (D+1)^K
  let ε := (D:ℝ) / Algebra.N H
  have ha (x : ZMod m) (hx : ∃ i, Block q D z (x - l i)) :
      Approx (Fin.append θ l') (D * B + 1) (ε + (D:ℝ) * (1 / Algebra.N H))
        (ZMod.toAddCircle x) := by
    obtain ⟨j,hj⟩ := hx
    obtain ⟨v,hv,hv'⟩ := block_circle hm hj
    exact (Approx.lin (by positivity) hθ v hv).offset l' j hv'
  have he := (ha _ (ht' 0)).sub (ha _ ht'')
  rw [← map_sub, sub_mul, sub_sub_cancel, ht] at he
  refine he.mono ?_ ?_
  · have hb : 1 ≤ (D+1)^K := one_le_pow₀ (by omega)
    unfold B
    rw [pow_succ]
    nlinarith
  · unfold ε
    exact le_of_eq (by ring)

lemma approximate_power {α β : ℝ} {H L : ℕ} (hm : m = q * Algebra.N H)
    (hL : 2 ≤ L) (hC : CompressAt K (2*L^29) n b H α β)
    {p : ZMod m → ℝ} {z : Fin n → ZMod m} {l : Fin b → ZMod m}
    (h : Traces q (2*L^29) (modularRow α β H m) (Algebra.c H : ZMod m) p z l) :
    ∃ θ : Fin (K+b) → UnitAddCircle, ∀ s, 0 < p s →
      Approx θ (L^(2+31*(K+1))) ((L:ℝ)^(2+31*(K+1)) / Algebra.N H)
        (ZMod.toAddCircle s) := by
  have h1 : 1 ≤ L^29 := one_le_pow₀ (by omega)
  have hD : 2*L^29+1 ≤ L^31 := by
    rw [show 31 = 2+29 by rfl, pow_add]
    nlinarith [Nat.mul_le_mul_right (L^29) (show 4 ≤ L^2 by nlinarith)]
  have hB : 4*(2*L^29+1)^(K+1) ≤ L^(2+31*(K+1)) := by
    rw [pow_add L 2, pow_mul L]
    exact Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left hD _)
  obtain ⟨θ,hθ⟩ := approximate_trace hm (by omega) hC h
  refine ⟨θ,fun s hs => (hθ s hs).mono hB ?_⟩
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hx : 4*(2*L^29) ≤ L^(2+31*(K+1)) :=
    le_trans (Nat.mul_le_mul_left 4 ((Nat.le_succ _).trans
      (Nat.le_self_pow (by omega : K+1 ≠ 0) (2*L^29+1)))) hB
  exact_mod_cast hx

end GreenNeg
end

/- ## 9. Concentration contradicts detection

Put g = 1 − Wave p. The p-average of the energies is twice the average of
g with weights w², where w = ψ (1 − g/(L²+1))^(L³). Pigeonholing the
generators gives many integers where all the supported phases are small.
On these integers g is small. Their proportion costs only a power of L,
while the weight decreases exponentially in L where g exceeds any larger
fixed threshold. Thus the average energy falls below the detection bound.
-/

noncomputable section
open Filter Finset
open scoped BigOperators
namespace GreenNeg

/-- A family with large energy on the support of p cannot have a fixed
number of generators with polynomially bounded coefficients and errors. -/
def GibbsSpec : Prop :=
  ∀ (K A : ℕ) (δ : ℝ), 0 < δ →
  ∀ᶠ L : ℕ in atTop, ∀ (q N m : ℕ) [NeZero m], 1 ≤ N → m = q * N → 16 ≤ q →
    ∀ (ψ p : ZMod m → ℝ),
      (∀ x, 0 ≤ ψ x) → (∀ x, ψ x ≤ 1) →
      (∀ x, Near (N/4) x → ψ x = 1) → (∀ x, ¬ Near N x → ψ x = 0) →
      (∀ s, 0 ≤ p s) → (∑ s, p s) = 1 →
      (∀ s, 0 < p s → δ < Energy (Weight L ψ p) s) →
      ∀ θ : Fin K → UnitAddCircle,
      (∀ s, 0 < p s → ∃ w : Fin K → ℤ, (∀ j, (w j).natAbs ≤ L^A) ∧
        ‖ZMod.toAddCircle s - ∑ j, w j • θ j‖ ≤ (L:ℝ)^A / (N:ℝ)) → False

end GreenNeg
end

noncomputable section
open Finset Filter
open scoped BigOperators Classical
namespace GreenNeg.Gibbs

/- A pigeonhole argument gives many small integers at which all the
generators have small phase. Compression then controls every frequency in
the support of p, including the accumulated approximation errors. -/

/-- Divide the additive circle into B cells of diameter at most 1/B. -/
lemma circle_cells {B : ℕ} (hB : 4 ≤ B) :
    ∃ f : UnitAddCircle → Fin B,
      ∀ x y, f x = f y → ‖x-y‖ ≤ 1 / (B:ℝ) := by
  have hb : (4:ℝ) ≤ B := by exact_mod_cast hB
  have hb' : (0:ℝ) < B := by linarith
  let v (x : UnitAddCircle) : ℝ := (AddCircle.equivIco (1:ℝ) 0 x).val
  have hv (x : UnitAddCircle) : 0 ≤ v x ∧ v x < 1 := by
    simpa only [Set.mem_Ico,zero_add,v] using (AddCircle.equivIco (1:ℝ) 0 x).property
  have hvB (x) : 0 ≤ (B:ℝ) * v x := mul_nonneg hb'.le (hv x).1
  have hf (x) : ⌊(B:ℝ) * v x⌋₊ < B := by
    rw [Nat.floor_lt (hvB _)]
    exact mul_lt_of_lt_one_right hb' (hv x).2
  refine ⟨fun x => ⟨_,hf x⟩, ?_⟩
  intro x y he
  have hfl : ⌊(B:ℝ) * v x⌋₊ = ⌊(B:ℝ) * v y⌋₊ := congrArg Fin.val he
  have hx := Nat.floor_le (hvB x)
  have hy := Nat.floor_le (hvB y)
  have hxx := Nat.lt_floor_add_one ((B:ℝ) * v x)
  have hyy := Nat.lt_floor_add_one ((B:ℝ) * v y)
  rw [hfl] at hx hxx
  have hd : |v x - v y| ≤ 1 / (B:ℝ) := by
    rw [abs_le]
    constructor
    · rw [neg_le, le_div_iff₀ hb']
      linarith
    · rw [le_div_iff₀ hb']
      linarith
  have hd' : |v x - v y| ≤ |(1:ℝ)| / 2 := by
    refine hd.trans ?_
    rw [abs_one, div_le_div_iff₀ hb' (by norm_num)]
    linarith
  have heq : ((v x - v y : ℝ) : UnitAddCircle) = x-y := by
    rw [AddCircle.coe_sub, AddCircle.coe_equivIco, AddCircle.coe_equivIco]
  rw [← heq, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr hd']
  exact hd

lemma large_bohr (N : ℕ) {K B : ℕ} (hB : 4 ≤ B) (θ : Fin K → UnitAddCircle) :
    ∃ T : Finset ℕ, N ≤ B^(K+1)*T.card ∧
      ∀ x ∈ T, x ≤ N/B ∧ ∀ j, ‖x • θ j‖ ≤ 1/(B:ℝ) := by
  obtain ⟨f,hf⟩ := circle_cells hB
  let g (x : ℕ) (j : Fin K) := f (x • θ j)
  have hB0 : 0 < B := by omega
  have hh : (univ : Finset (Fin K → Fin B)).card * (N/B/B^K) < (range (N/B+1)).card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, card_range]
    exact Nat.lt_succ_of_le (Nat.mul_div_le _ _)
  obtain ⟨y,_,hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := g) (fun _ _ => mem_univ _) hh
  let S := (range (N/B+1)).filter (fun x => g x = y)
  have huv : N/B/B^K < S.card := hy
  have hs : S.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt huv)
  let x₀ := S.min' hs
  have hmin : ∀ x ∈ S, x₀ ≤ x := fun _ hx => Finset.min'_le _ _ hx
  have h0 : x₀ ∈ S := Finset.min'_mem _ _
  have h0' : g x₀ = y := (Finset.mem_filter.mp h0).2
  have hinj : Set.InjOn (fun x => x-x₀) (S : Set ℕ) := by
    intro x hx y hy hxy
    have h1 := hmin x hx
    have h2 := hmin y hy
    dsimp only at hxy
    omega
  refine ⟨S.image fun x => x-x₀, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj]
    rw [Nat.div_lt_iff_lt_mul (pow_pos hB0 K), Nat.div_lt_iff_lt_mul hB0] at huv
    exact (le_of_lt huv).trans_eq (by ring)
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hxr,hxe⟩ := mem_filter.mp hx
    rw [mem_range] at hxr
    refine ⟨by omega, ?_⟩
    intro j
    rw [show (x-x₀) • θ j = x • θ j - x₀ • θ j by
      rw [eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel (hmin _ hx)]]
    exact hf _ _ (congrFun (hxe.trans h0'.symm) j)

lemma norm_zsmul_natAbs (w : ℤ) (x : UnitAddCircle) :
    ‖w • x‖ ≤ (w.natAbs : ℝ)*‖x‖ := by
  rw [Nat.cast_natAbs, Int.cast_abs, ← Int.norm_eq_abs]
  exact norm_zsmul_le _ _

lemma norm_compressed {K A N L x : ℕ} (hL : 0 < L) (hN : 0 < N)
    (θ : Fin K → UnitAddCircle) (w : Fin K → ℤ) (z : UnitAddCircle)
    (hx : x ≤ N / L^(A+1)) (hT : ∀ j, ‖x • θ j‖ ≤ 1 / (L^(A+1):ℕ))
    (hw : ∀ i, (w i).natAbs ≤ L^A)
    (hz : ‖z - ∑ i, w i • θ i‖ ≤ (L:ℝ)^A / N) :
    ‖x • z‖ ≤ ((K:ℝ)+1)/L := by
  have hL' : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have h1 : ‖x • (z - ∑ i, w i • θ i)‖ ≤ 1/(L:ℝ) := by
    refine norm_nsmul_le.trans ((mul_le_mul_of_nonneg_left hz (by positivity)).trans ?_)
    have hx' : (x:ℝ) * L^(A+1) ≤ N := by
      exact_mod_cast (Nat.le_div_iff_mul_le (by positivity)).mp hx
    rw [← mul_div_assoc,div_le_div_iff₀ hN' hL', mul_assoc,← pow_succ,one_mul]
    exact hx'
  have h2 : ‖x • ∑ i, w i • θ i‖ ≤ (K:ℝ)/L := by
    rw [Finset.smul_sum]
    calc
      _ ≤ ∑ _ : Fin K, 1/(L:ℝ) := by
        apply norm_sum_le_of_le
        intro j _
        rw [smul_comm x (w j)]
        refine (norm_zsmul_natAbs _ _).trans ?_
        calc
          _ ≤ (L:ℝ)^A * (1/(L^(A+1):ℕ)) := mul_le_mul
              (by exact_mod_cast hw j) (hT j) (norm_nonneg _) (by positivity)
          _ = _ := by push_cast; rw [pow_succ]; field_simp
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  rw [smul_sub] at h1
  rw [add_div]
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add h1 h2).trans_eq (add_comm _ _))

lemma circle_re {ρ : ℝ} (hρ : 0 < ρ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (m : ℕ) [NeZero m] (s : ZMod m), ‖ZMod.toAddCircle s‖ < ε →
         1 - (ZMod.stdAddChar s).re ≤ ρ := by
  let r := fun z : UnitAddCircle => ((AddCircle.toCircle z : Circle) : ℂ).re
  have h : Continuous r := Complex.continuous_re.comp
    (continuous_subtype_val.comp AddCircle.continuous_toCircle)
  obtain ⟨ε,he,hv⟩ := Metric.continuousAt_iff.mp (h.continuousAt (x := 0)) ρ hρ
  refine ⟨ε,he,?_⟩
  intro m hNZ s hs
  have hb := hv (x := ZMod.toAddCircle s) (by rwa [dist_zero_right])
  have hr : r 0 = 1 := by simp [r,AddCircle.toCircle_zero]
  have hx : r (ZMod.toAddCircle s) = (ZMod.stdAddChar s).re := rfl
  rw [Real.dist_eq,hr,hx] at hb
  linarith [(abs_lt.mp hb).1]

lemma compressed_wave {K A N L m x : ℕ} [NeZero m] (hL : 0 < L) (hN : 0 < N)
    (θ : Fin K → UnitAddCircle) (p : ZMod m → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hP : (∑ s, p s) = 1)
    (hx : x ≤ N / L^(A+1)) (hT : ∀ j, ‖x • θ j‖ ≤ 1 / (L^(A+1):ℕ))
    (hs : ∀ s, 0 < p s → ∃ w : Fin K → ℤ, (∀ j, (w j).natAbs ≤ L^A) ∧
        ‖ZMod.toAddCircle s - ∑ j, w j • θ j‖ ≤ (L:ℝ)^A / (N:ℝ))
    {ρ ε : ℝ} (hε : ((K:ℝ)+1)/L < ε)
    (hr : ∀ s : ZMod m, ‖ZMod.toAddCircle s‖ < ε → 1 - (ZMod.stdAddChar s).re ≤ ρ) :
    1 - Wave p (x : ZMod m) ≤ ρ := by
  rw [Wave, ← hP, ← Finset.sum_sub_distrib]
  refine le_trans ?_ (le_of_eq (show (∑ s, p s * ρ) = ρ by rw [← sum_mul,hP,one_mul]))
  apply sum_le_sum
  intro s _
  rcases (hp s).eq_or_lt with h|h
  · simp [← h]
  obtain ⟨w,hw,hz⟩ := hs s h
  have hbar := (norm_compressed hL hN θ w _ hx hT hw hz).trans_lt hε
  rw [← map_nsmul, nsmul_eq_mul'] at hbar
  simpa only [mul_sub, mul_one] using mul_le_mul_of_nonneg_left (hr _ hbar) h.le

end GreenNeg.Gibbs
end

noncomputable section
open Finset Filter
open scoped BigOperators Classical
namespace GreenNeg.Gibbs

/- Write g = 1 - Wave p. On the interval where the cutoff equals one, the
squared weight is at least level L ρ when g ≤ ρ. Wherever g ≥ 2ρ, it is at
most (level L ρ)^2. The extra factor decays faster than any fixed power. -/

def level (L : ℕ) (ρ : ℝ) : ℝ := (1 - ρ / ((L:ℝ)^2 + 1))^(L^3*2)

lemma level_base {L : ℕ} {ρ : ℝ} (hL : 2 ≤ L) (hρ : ρ ≤ 1) :
    0 < 1 - ρ / ((L:ℝ)^2 + 1) := by
  have hL' : (2:ℝ) ≤ L := by exact_mod_cast hL
  rw [sub_pos, div_lt_iff₀ (by positivity)]
  nlinarith

lemma level_pos {L : ℕ} {ρ : ℝ} (hL : 2 ≤ L) (hρ : ρ ≤ 1) :
    0 < level L ρ := pow_pos (level_base hL hρ) _

lemma level_upper {L : ℕ} {ρ : ℝ} (hL : 2 ≤ L) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    level L ρ ≤ Real.exp (-ρ * L) := by
  have hL' : (2:ℝ) ≤ L := by exact_mod_cast hL
  let v := ρ / ((L:ℝ)^2 + 1)
  have ht : 1 - v ≤ Real.exp (-v) := by linarith [Real.add_one_le_exp (-v)]
  refine (pow_le_pow_left₀ (level_base hL hρ').le ht (L^3*2)).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hx : (ρ:ℝ) * L ≤ ((L:ℝ)^3*2) * v := by
    rw [show v = ρ / ((L:ℝ)^2+1) by rfl, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    have hs : (1:ℝ) ≤ (L:ℝ)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ ρ * L by positivity)]
  push_cast
  linarith

lemma level_poly_small (A : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∀ᶠ L : ℕ in atTop, 12 * ((L:ℝ)^A * level L ρ) < ρ := by
  have ht : Tendsto (fun L : ℕ => (L:ℝ)^A * Real.exp (-ρ * L)) atTop (nhds 0) := by
    simpa only [Function.comp_def,Real.rpow_natCast] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero A ρ hρ).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (2:ℕ), ht.eventually (gt_mem_nhds
      (show 0 < ρ / 12 by positivity))] with L hL h
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (level_upper hL hρ hρ') (by positivity))
      (show (0:ℝ) ≤ 12 by norm_num)).trans_lt (by linarith)

variable {m : ℕ} [NeZero m]

lemma avg_energy (p w : ZMod m → ℝ) (hP : (∑ s, p s) = 1) :
    (∑ s, p s * Energy w s) =
     (2 * ∑ x, w x^2 * (1 - Wave p x)) / SqTotal w := by
  have he (v : ZMod m) : ‖1 - ZMod.stdAddChar v‖^2 = 2 * (1 - (ZMod.stdAddChar v).re) := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, one_mul, Complex.conj_re,
        Complex.normSq_eq_norm_sq, char_norm]
    ring
  simp only [Energy, ← mul_div_assoc, ← sum_div, mul_sum, he]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  calc
    _ = ∑ s, 2 * (w x ^ 2 * (p s - p s*(ZMod.stdAddChar (s*x)).re)) :=
      Finset.sum_congr rfl fun s _ => by ring
    _ = _ := by rw [← mul_sum,← mul_sum,sum_sub_distrib,hP,Wave]

lemma avg_lower {δ : ℝ} (p w : ZMod m → ℝ) (hp : ∀ s, 0 ≤ p s) (hP : (∑ s, p s) = 1)
    (hall : ∀ s, 0 < p s → δ < Energy w s) :
    δ ≤ ∑ s, p s * Energy w s := by
  calc
    _ = ∑ s, p s * δ := by rw [←sum_mul,hP,one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro s _
      rcases (hp s).eq_or_lt with h|h
      · simp [← h]
      · exact mul_le_mul_of_nonneg_left (hall s h).le h.le

lemma card_near (N : ℕ) :
    (univ.filter fun x : ZMod m => Near N x).card ≤ 2*N+1 := by
  let I := Finset.Icc (-(N:ℤ)) (N:ℤ)
  have ht : (univ.filter fun x : ZMod m => Near N x) ⊆ I.image (fun z : ℤ => (z:ZMod m)) := by
    intro x hx
    obtain ⟨z,hz,he⟩ := (mem_filter.mp hx).2
    exact mem_image.mpr ⟨z, mem_Icc.mpr (by omega), he.symm⟩
  refine (card_le_card ht).trans (card_image_le.trans ?_)
  rw [show I = Finset.Icc (-(N:ℤ)) (N:ℤ) by rfl, Int.card_Icc]
  omega

lemma weight_good {ρ : ℝ} (hρ' : ρ ≤ 1) {L : ℕ} (hL : 2 ≤ L)
    (ψ p : ZMod m → ℝ) (x : ZMod m) (he : ψ x = 1) (hgood : 1 - Wave p x ≤ ρ) :
    level L ρ ≤ (Weight L ψ p x)^2 := by
  rw [Weight,he,one_mul,←pow_mul]
  exact pow_le_pow_left₀ (level_base hL hρ').le
    (sub_le_sub_left (div_le_div_of_nonneg_right hgood (by positivity)) _) _

lemma weight_bad {ρ : ℝ} {L : ℕ} (hL : 2 ≤ L)
    (ψ p : ZMod m → ℝ) (h0 : ∀ x, 0 ≤ ψ x) (h1 : ∀ x, ψ x ≤ 1)
    (hp : ∀ s, 0 ≤ p s) (hP : (∑ s, p s) = 1)
    (x : ZMod m) (hbad : 2*ρ ≤ 1 - Wave p x) :
    (Weight L ψ p x)^2 ≤ (level L ρ)^2 := by
  have hf : 0 ≤ 1 - (1 - Wave p x) / ((L:ℝ)^2 + 1) :=
    le_trans (by norm_num) (Mass.factor_bounds hL (Mass.wave_abs p hp hP x)).1
  have ht : 1 - (1 - Wave p x) / ((L:ℝ)^2 + 1) ≤ (1 - ρ / ((L:ℝ)^2 + 1)) ^ 2 := by
    have h := div_le_div_of_nonneg_right hbad (show 0 ≤ (L:ℝ)^2+1 by positivity)
    rw [mul_div_assoc] at h
    nlinarith [sq_nonneg (ρ / ((L:ℝ)^2 + 1))]
  rw [Weight, mul_pow,←pow_mul]
  refine (mul_le_of_le_one_left (pow_nonneg hf _) (pow_le_one₀ (h0 x) (h1 x))).trans ?_
  unfold level
  rw [← pow_mul, mul_comm (L^3*2) 2, pow_mul _ 2]
  exact pow_le_pow_left₀ hf ht (L^3*2)

lemma weighted_wave_bound {N L : ℕ} (hN : 1 ≤ N) (hL : 2 ≤ L) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (ψ p : ZMod m → ℝ) (h0 : ∀ x, 0 ≤ ψ x) (h1 : ∀ x, ψ x ≤ 1)
    (hvan : ∀ x, ¬ Near N x → ψ x = 0)
    (hp : ∀ s, 0 ≤ p s) (hP : (∑ s, p s) = 1) :
    (2 * ∑ x, Weight L ψ p x^2 * (1 - Wave p x)) ≤
       4*ρ*SqTotal (Weight L ψ p) + 12*N*(level L ρ)^2 := by
  let w := Weight L ψ p
  let u := level L ρ
  have pointwise (x : ZMod m) :
      2 * (w x ^ 2 * (1 - Wave p x)) ≤ 4*ρ*w x^2 + (if Near N x then 4*u^2 else 0) := by
    by_cases hx : Near N x
    · rw [ite_eq_left hx]
      by_cases hv : 2*ρ ≤ 1 - Wave p x
      · have ha : 1 - Wave p x ≤ 2 := by linarith [(abs_le.mp (Mass.wave_abs p hp hP x)).1]
        have hb : w x^2 ≤ u^2 := weight_bad hL ψ p h0 h1 hp hP x hv
        have hw : 0 ≤ ρ := hρ0
        nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg (w x)), mul_nonneg hw (sq_nonneg (w x))]
      · nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hv) (sq_nonneg (w x))]
    · have hw : w x = 0 := by simp [w,Weight,hvan x hx]
      simp [hw,hx]
  have hsum := Finset.sum_le_sum (s := univ) fun x _ => pointwise x
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum
  refine hsum.trans (add_le_add le_rfl ?_)
  have hcard : ((univ.filter (fun x : ZMod m => Near N x)).card : ℝ) ≤ 3 * (N:ℝ) := by
    exact_mod_cast (card_near (m := m) N).trans (show 2*N+1 ≤ 3*N by omega)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

lemma many_weights {K A N L : ℕ} (hL : 4 ≤ L) (hN : 1 ≤ N) (hm : N ≤ m)
    (ψ p : ZMod m → ℝ) (hψ : ∀ x, Near (N/4) x → ψ x = 1)
    (hp : ∀ s, 0 ≤ p s) (hP : (∑ s, p s) = 1)
    (θ : Fin K → UnitAddCircle)
    (hs : ∀ s, 0 < p s → ∃ w : Fin K → ℤ, (∀ j, (w j).natAbs ≤ L^A) ∧
        ‖ZMod.toAddCircle s - ∑ j, w j • θ j‖ ≤ (L:ℝ)^A / (N:ℝ))
    {ρ ε : ℝ} (hρ : ρ ≤ 1) (hε : ((K:ℝ)+1)/L < ε)
    (hr : ∀ s : ZMod m, ‖ZMod.toAddCircle s‖ < ε → 1 - (ZMod.stdAddChar s).re ≤ ρ) :
    (N:ℝ) * level L ρ ≤ (L:ℝ)^((A+1)*(K+1)) * SqTotal (Weight L ψ p) := by
  have hL' : 2 ≤ L := by omega
  have hB : 4 ≤ L^(A+1) := hL.trans ((pow_one L).symm.le.trans
    (Nat.pow_le_pow_right (by omega) (by omega)))
  obtain ⟨T,ht,hT⟩ := large_bohr N hB θ
  have hb (x : ℕ) (hx : x ∈ T) : x ≤ N/4 :=
    (hT x hx).1.trans (Nat.div_le_div_left hB (by decide))
  have hval (x : ℕ) (hx : x ∈ T) : (x : ZMod m).val = x :=
    ZMod.val_natCast_of_lt (by have := hb x hx; omega)
  have hi : Set.InjOn (fun x : ℕ => (x:ZMod m)) T := by
    intro x hx y hy e
    exact (hval x hx).symm.trans ((congrArg ZMod.val e).trans (hval y hy))
  have hg (x : ℕ) (hx : x ∈ T) :
      level L ρ ≤ Weight L ψ p (x:ZMod m)^2 := by
    have hnear : Near (N/4) (x:ZMod m) :=
      ⟨(x:ℤ), by simpa using hb x hx, (Int.cast_natCast x).symm⟩
    exact weight_good hρ hL' ψ p _ (hψ _ hnear)
      (compressed_wave (by omega) hN θ p hp hP (hT x hx).1 (hT x hx).2 hs hε hr)
  have hm' : (T.card:ℝ) * level L ρ ≤ SqTotal (Weight L ψ p) := by
    calc
      _ = ∑ _ ∈ T, level L ρ := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ T, Weight L ψ p (x:ZMod m)^2 := Finset.sum_le_sum hg
      _ = ∑ x ∈ T.image (fun y : ℕ => (y:ZMod m)), Weight L ψ p x^2 :=
        (sum_image (f:=fun x => Weight L ψ p x^2) hi).symm
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
  have hn' : (N:ℝ) ≤ (L:ℝ)^((A+1)*(K+1)) * T.card := by
    rw [pow_mul]
    exact_mod_cast ht
  exact (mul_le_mul_of_nonneg_right hn' (level_pos hL' hρ).le).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hm' (by positivity)))

end GreenNeg.Gibbs
end

noncomputable section
open Finset Filter
open scoped BigOperators Classical
namespace GreenNeg

/- The p-average of the energies equals twice the weighted average of g.
The low-phase set forces this below δ for large L if the compression bound
holds. This contradicts detection on the support of p. -/

open Gibbs

theorem gibbs : GibbsSpec := by
  intro K A δ hδ
  let ρ := min 1 (δ/8)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ' : ρ ≤ 1 := min_le_left _ _
  have hd : 5 * ρ < δ := by linarith [show ρ ≤ δ/8 from min_le_right _ _]
  obtain ⟨ε,hε,hr⟩ := circle_re hρ
  have ht : Tendsto (fun L : ℕ => ((K:ℝ)+1)/L) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (4:ℕ), ht.eventually (gt_mem_nhds hε),
    level_poly_small ((A+1)*(K+1)) hρ hρ'] with L hL he hpL
  intro q N m hNZ hN hm hq ψ p h0 h1 hψ hv hp hP hall θ hs
  have hL' : 2 ≤ L := by omega
  have hnm : N ≤ m := hm ▸ Nat.le_mul_of_pos_left N (by omega : 0 < q)
  let w := Weight L ψ p
  let C := (L:ℝ)^((A+1)*(K+1))
  let U := level L ρ
  have hU : 0 < U := level_pos hL' hρ'
  have hw : 0 < SqTotal w :=
    lt_of_lt_of_le (by have hNp : 0 < (N:ℝ) := Nat.cast_pos.mpr hN; positivity)
    (Mass.weight_lower hL' hnm ψ p hψ hp hP)
  have hW : (N:ℝ) * U ≤ C * SqTotal w :=
    many_weights hL hN hnm ψ p hψ hp hP θ hs hρ' he (hr m)
  have hB : 12 * (N:ℝ) * U^2 ≤ ρ * SqTotal w := by
    calc
      _ = 12 * U * (N * U) := by ring
      _ ≤ 12 * U * (C * SqTotal w) := mul_le_mul_of_nonneg_left hW (by positivity)
      _ = 12 * (C*U) * SqTotal w := by ring
      _ ≤ ρ * SqTotal w := mul_le_mul_of_nonneg_right (le_of_lt hpL) hw.le
  have hav := avg_lower p w hp hP hall
  rw [avg_energy p w hP, le_div_iff₀ hw] at hav
  have hq' : δ * SqTotal w ≤ 4*ρ*SqTotal w + 12 * (N:ℝ) * U^2 :=
    hav.trans (weighted_wave_bound hN hL' hρ.le ψ p h0 h1 hv hp hP)
  linarith only [hq',hB,mul_lt_mul_of_pos_right hd hw]

end GreenNeg
end

/- ## 10. Assembling the bounds

First fix the number of colours. The energy threshold controls the number of
offsets, which controls the compression exponent. We can now choose L and
then let H tend to infinity. These choices precede the colouring.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical
namespace GreenNeg

lemma N_large : Tendsto Algebra.N atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b+1)] with H h
  have hH : 0 < H := by omega
  refine le_trans (by omega : b ≤ H) ?_
  unfold Algebra.N Algebra.c
  exact (Nat.le_self_pow hH.ne' H).trans
    ((Nat.self_le_factorial _).trans (Nat.le_self_pow (by decide : 3 ≠ 0) _))

lemma N_grid_large (L : ℕ) :
    ∀ᶠ H : ℕ in atTop, 4*(Algebra.c H * H + 1)*L^40 < Algebra.N H := by
  filter_upwards [eventually_ge_atTop (8*L^40+2)] with H h
  have hc : H ≤ Algebra.c H :=
    (Nat.le_self_pow (by omega : H ≠ 0) H).trans (Nat.self_le_factorial _)
  set C := Algebra.c H
  have hC : 0 < C := by omega
  change 4*(C*H + 1)*L^40 < C^3
  calc
    _ ≤ 4*(C*C + C*C)*L^40 := by gcongr; nlinarith
    _ = C^2 * (8*L^40) := by ring
    _ < C^2 * C := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = _ := by ring

end GreenNeg
end

noncomputable section
open Finset Filter
open scoped BigOperators Classical
namespace GreenNeg

/-- For fixed r, all sufficiently large H give a row without vanishing nonempty
subsums for which every r-colouring admits a positive monochromatic solution. -/
theorem force_family {α β : ℝ} (hp : Algebra.GoodPair α β)
    (r : ℕ) (hr : 1 ≤ r) :
    ∀ᶠ H : ℕ in atTop,
      (∀ I : Finset ((Fin 4 × Fin 4) × Bool), I.Nonempty →
        ∑ i ∈ I, Algebra.Row α β H i ≠ 0) ∧
      ∀ col : ℕ → Fin r, ∃ x : ((Fin 4 × Fin 4) × Bool) → ℕ,
        (∀ i, 0 < x i) ∧ (∀ i j, col (x i) = col (x j)) ∧
        ∑ i, Algebra.Row α β H i * (x i : ℤ) = 0 := by
  obtain ⟨δ,hδ,hsel⟩ := select_probability massSpec pairedDetection (r+r) (by omega)
  let b := ⌈((r+r:ℕ):ℝ)/δ⌉₊
  obtain ⟨K,_,hc⟩ := compress_uniform hp.compression b
  have hcon := gibbs (K+b) (2+31*(K+1)) δ hδ
  obtain ⟨L,⟨η,hη,hs⟩,hg,hL⟩ := (hsel.and (hcon.and (eventually_ge_atTop 2))).exists
  have hscale := hc (2*L^29) ⌈1/η⌉₊
  filter_upwards [hp.clean, N_large.eventually hs, hscale, N_grid_large L,
    eventually_ge_atTop 2] with H hclean hselection hcomp hN hH
  refine ⟨hclean, fun col => ?_⟩
  by_contra hav
  let q := 128*Algebra.c H*H
  let m := q*Algebra.N H
  have hA : 0 < Algebra.c H * H := Nat.mul_pos (Nat.factorial_pos _) (by omega)
  have hq : q = 128*(Algebra.c H*H) := Nat.mul_assoc _ _ _
  have hq' : 16 ≤ q := by rw [hq]; omega
  have hN' : 0 < Algebra.N H := Nat.pow_pos (Nat.factorial_pos _)
  let : NeZero m := ⟨(Nat.mul_pos (by omega : 0 < q) hN').ne'⟩
  have hgrid : GridOK q L (modularRow α β H m 1) := by
    change GridOK q L (↑(Algebra.c H * H) : ZMod m)
    exact grid_lemma hA hq rfl hN
  obtain ⟨E,hE,hav'⟩ := sign_lift (m:=m) hp hH rfl col hav
  have hzero : modularRow α β H m 0 = 1 := by simp [modularRow, Algebra.a]
  obtain ⟨ψ,p,⟨hψ0,hψ1,hψ2,hψ3⟩,hp0,hp1,hw,h⟩ :=
    hselection m q rfl hq' _ _ hzero hgrid E hE hav'
  obtain ⟨henergy,z,l,ht⟩ :=
    select_traces hL (by omega : 0 < q) hδ hη _ _ ψ p E hp0 hp1 hw h
  obtain ⟨θ,hθ⟩ := approximate_power (m := m) (q := q) rfl hL hcomp ht
  exact hg q (Algebra.N H) m hN' rfl hq' ψ p hψ0 hψ1 hψ2 hψ3 hp0 hp1 henergy θ hθ

end GreenNeg
end

/- ## 11. The minimum number of colours

We prove that the set defining `Green21.minColours` is nonempty for the
constructed equations. Consequently its natural-number infimum is attained.
Reindexing by `Fin 32` preserves both subsums and monochromatic solutions.
-/

namespace GreenNeg

open Finset

/-- For a nonempty coefficient list without a vanishing subsum, the set in
    the definition of minColours is nonempty. Colour by the first nonzero
    digit in base p, using p larger than the absolute value of every subsum. -/
lemma finite_colour_exists {k : ℕ} [Nonempty (Fin k)] {a : Fin k → ℤ}
    (ha : ¬ Green21.RadoCondition a) :
    ∃ r : ℕ, ∃ col : ℕ → Fin r, ∀ x : Fin k → ℕ, (∀ i, 0 < x i) →
      (∀ i j, col (x i) = col (x j)) → ∑ i, a i * x i ≠ 0 := by
  classical
  let mag (I : Finset (Fin k)) := (∑ i ∈ I, a i).natAbs
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (univ.sup mag + 1)
  let : Fact p.Prime := ⟨hprime⟩
  let unit (n : ℕ) := n / p ^ n.factorization p
  let col (n : ℕ) : Fin p := (ZMod.finEquiv p).symm (unit n : ZMod p)
  refine ⟨p, col, ?_⟩
  intro x hx hc hz
  let v (i : Fin k) := (x i).factorization p
  obtain ⟨i₀,_,hi⟩ := Finset.exists_min_image univ v univ_nonempty
  let J := univ.filter (fun i => v i = v i₀)
  have hJ : J.Nonempty := ⟨i₀, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  let y (i) := p^(v i - v i₀) * unit (x i)
  have hx' (i) : p ^ v i₀ * y i = x i := by
    unfold y
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (hi i (mem_univ _))]
    exact Nat.ordProj_mul_ordCompl_eq_self _ _
  have hy : ∑ i, a i * (y i:ℤ) = 0 := by
    apply (mul_eq_zero.mp (show ((p^v i₀:ℕ):ℤ) * (∑ i, a i * (y i:ℤ)) = 0 from ?_)).resolve_left
    · have hpp := hprime.pos
      positivity
    · rw [mul_sum, ← hz]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, ← Nat.cast_mul, hx']
  let u := (unit (x i₀) : ZMod p)
  have hu : u ≠ 0 := by
    unfold u unit
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_ordCompl hprime (hx i₀).ne'
  have hy' (i) : (y i : ZMod p) = if v i = v i₀ then u else 0 := by
    by_cases he : v i = v i₀
    · rw [ite_eq_left he]
      unfold y
      rw [he, Nat.sub_self, pow_zero, one_mul]
      exact (ZMod.finEquiv p).symm.injective (hc i i₀)
    · rw [ite_eq_right he]
      have hv := hi i (mem_univ _)
      have hn : v i - v i₀ ≠ 0 := by omega
      unfold y
      rw [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_self, zero_pow hn, zero_mul]
  have hmod : ((∑ i ∈ J, a i : ℤ) : ZMod p) = 0 := by
    have hmod' := congrArg (fun z : ℤ => (z:ZMod p)) hy
    apply (mul_eq_zero.mp (show ((∑ i ∈ J, a i : ℤ) : ZMod p) * u = 0 from ?_)).resolve_right hu
    rw [Int.cast_sum, sum_mul, sum_filter]
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, hy', mul_ite, mul_zero,
      Int.cast_zero] using hmod'
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod
  have hlt : mag J < p := lt_of_le_of_lt (Finset.le_sup (f:=mag) (mem_univ J)) hp
  have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    (by rw [Int.natAbs_natCast]; exact hlt)
  exact ha ⟨J, hJ, hzero⟩

end GreenNeg

namespace Green21

/-- At the fixed arity 32, the minimum number of avoiding colours is unbounded. -/
theorem unbounded_32 (r : ℕ) :
    ∃ a : Fin 32 → ℤ, ¬ RadoCondition a ∧ r < minColours a := by
  classical
  obtain ⟨α, β, hp⟩ := GreenNeg.Algebra.exists_goodPair
  obtain ⟨H, ha, hcol⟩ := (GreenNeg.force_family hp (r+1) (Nat.succ_pos _)).exists
  let ι := (Fin 4 × Fin 4) × Bool
  let e : Fin 32 ≃ ι := (Fintype.equivFinOfCardEq (show Fintype.card ι = 32 by
    simp [ι])).symm
  let a : ι → ℤ := GreenNeg.Algebra.Row α β H
  let b : Fin 32 → ℤ := a ∘ e
  have hb : ¬ RadoCondition b := by
    rintro ⟨I,hI,hs⟩
    apply ha (I.image e) (hI.image e)
    rw [Finset.sum_image e.injective.injOn]
    exact hs
  refine ⟨b,hb,lt_of_not_ge fun he => ?_⟩
  have hm : ∃ col : ℕ → Fin (minColours b), ∀ x : Fin 32 → ℕ, (∀ i, 0 < x i) →
      (∀ i j, col (x i) = col (x j)) → ∑ i, b i * x i ≠ 0 := by
    unfold minColours
    exact Nat.sInf_mem (GreenNeg.finite_colour_exists hb)
  obtain ⟨col,havoid⟩ := hm
  have hle : minColours b ≤ r + 1 := he.trans (Nat.le_succ _)
  obtain ⟨x,hx,hmono,hs⟩ := hcol (fun n => Fin.castLE hle (col n))
  apply havoid (fun i => x (e i)) (fun i => hx _)
  · intro i j
    exact Fin.castLE_injective hle (hmono (e i) (e j))
  · exact (e.sum_comp (fun j => a j * (x j:ℤ))).trans hs

/-- Negation of the proposition in Formal Conjectures, Green's Problem 21. -/
theorem not_green_21 :
    ¬ (∃ B : ℕ → ℕ, ∀ (k : ℕ) (a : Fin k → ℤ),
      ¬ RadoCondition a → minColours a ≤ B k) := by
  rintro ⟨B, hB⟩
  obtain ⟨a, ha, h⟩ := unbounded_32 (B 32)
  exact h.not_ge (hB 32 a ha)

end Green21

theorem OMA.disproof : ¬ (type_of% @Green21.green_21) := Green21.not_green_21
