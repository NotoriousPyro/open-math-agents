import OMAStatements.S_oeis_a007016
set_option synthInstance.maxHeartbeats 200000 in
section

noncomputable section


namespace A007016

open Polynomial
open scoped Polynomial

/-- The linear functional sending the monomial X^k to k!. -/
def moment {R : Type*} [CommRing R] : R[X] →+ R where
  toFun p := p.sum fun k c => (k.factorial : R) * c
  map_zero' := by simp
  map_add' p q := Polynomial.sum_add_index p q _ (by simp) (by intros; ring)

@[simp] theorem moment_monomial {R : Type*} [CommRing R] (n : ℕ) (c : R) :
    moment (monomial n c) = (n.factorial : R) * c := by
  change (monomial n c).sum _ = _
  rw [sum_monomial_index]
  simp

@[simp] theorem moment_C_mul {R : Type*} [CommRing R] (a : R) (p : R[X]) :
    moment (C a * p) = a * moment p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]
  | monomial n c => rw [C_mul_monomial, moment_monomial, moment_monomial]; ring

@[simp] theorem moment_C {R : Type*} [CommRing R] (a : R) :
    moment (C a) = a := by simp [← monomial_zero_left]

theorem moment_derivative {R : Type*} [CommRing R] (p : R[X]) :
    moment p.derivative = moment p - p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [derivative_add, map_add, hp, hq, map_add, eval_add]
    ring
  | monomial n c =>
    cases n with
    | zero => simp [monomial_zero_left]
    | succ n =>
      rw [derivative_monomial, Nat.add_sub_cancel, moment_monomial, moment_monomial,
        Nat.factorial_succ, Nat.cast_mul, eval_monomial, zero_pow (Nat.succ_ne_zero _)]
      ring

def z : ℤ[X] := X - 2
def q : ℤ[X] := z ^ 2 - 2

def U (m : ℕ) : ℤ := moment (q ^ m)
def V (m : ℕ) : ℤ := moment (z * q ^ m)

theorem U_succ (m : ℕ) : U (m+1) = 2 * (m+1 : ℤ) * V m + 2 * 2^m := by
  have h := moment_derivative (q ^ (m + 1))
  rw [derivative_pow, show derivative q = 2 * z by simp [q, z, derivative_pow]] at h
  rw [show (m+1 : ℕ) - 1 = m by omega,
      show C (↑(m + 1) : ℤ) * q ^ m * (2 * z) =
        C (2 * (m + 1 : ℤ)) * (z * q ^ m) by simp only [Nat.cast_add, Nat.cast_one, map_mul, map_add, map_one, C_ofNat]; ring,
      moment_C_mul] at h
  change _ = U (m+1) - _ at h
  have he : (q ^ (m+1)).eval 0 = 2 * (2:ℤ)^m := by norm_num [q, z, pow_succ]; ring
  rw [he, ← V] at h
  linarith only [h]

theorem V_succ (m : ℕ) :
    V (m + 1) = (2 * (m+1 : ℤ) + 1) * U (m+1) + 4 * (m+1 : ℤ) * U m - 4 * 2^m := by
  have h := moment_derivative (z * q ^ (m + 1))
  rw [derivative_mul, derivative_pow, show derivative z = 1 by simp [z],
      show derivative q = 2 * z by simp [q, z, derivative_pow]] at h
  rw [show (m+1 : ℕ) - 1 = m by omega,
      show 1 * q ^ (m+1) + z * (C (↑(m+1) : ℤ) * q ^ m * (2 * z)) =
        C (2 * (m+1 : ℤ) + 1) * q ^ (m+1) + C (4 * (m+1 : ℤ)) * q ^ m by
          simp only [q, pow_succ, Nat.cast_add, Nat.cast_one, map_mul, map_add, map_one, C_ofNat]; ring,
      map_add, moment_C_mul, moment_C_mul] at h
  change (2 * (m+1 : ℤ) + 1) * U (m+1) + 4 * (m+1 : ℤ) * U m =
    V (m+1) - (z * q ^ (m+1)).eval 0 at h
  have he : (z * q ^ (m+1)).eval 0 = -4 * (2:ℤ)^m := by
    norm_num [q, z, pow_succ]
    ring
  rw [he] at h
  linarith only [h]

def evenHit (m u v u' : ℤ) := 4 * (m + 2) * (m + 1) * (u' + 3 * u + 2 * v)
def oddHit (m u v u' v' u'' : ℤ) :=
  4 * (m + 2) * (m + 1) * (v' + 5 * v + 3 * u' + 7 * u) + u''

theorem evenHit_moment (m : ℕ) :
    evenHit m (U m) (V m) (U (m+1)) =
      4 * (m + 2 : ℤ) * (m + 1 : ℤ) * moment ((X - 1)^2 * q^m) := by
  rw [show (X - 1 : ℤ[X]) ^ 2 * q ^ m =
      q^(m+1) + C 3 * q^m + C 2 * (z * q^m) by
    simp [q, z, pow_succ]; ring]
  simp only [evenHit, U, V, map_add, moment_C_mul]

theorem oddHit_moment (m : ℕ) :
    oddHit m (U m) (V m) (U (m+1)) (V (m+1)) (U (m+2)) =
      4 * (m + 2 : ℤ) * (m + 1 : ℤ) * moment ((X - 1)^3 * q^m) + U (m+2) := by
  rw [show (X - 1 : ℤ[X]) ^ 3 * q ^ m =
      z * q^(m+1) + C 5 * (z * q^m) + C 3 * q^(m+1) + C 7 * q^m by
    simp [q, z, pow_succ]; ring]
  simp only [oddHit, U, V, map_add, moment_C_mul]

def residual (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  (365968635435167109808 * (n : ℤ) ^ 2 - 5566069866485493251505 * (n : ℤ)
        + 20525522573033552369132) * a n +
      (-1215369044326430542311 * (n : ℤ) ^ 2 + 19103429957352794982854 * (n : ℤ)
        - 73690801030090785944295) * a (n - 1) +
      (-365968635435167109808 * (n : ℤ) ^ 4 + 6663975772790994580929 * (n : ℤ) ^ 3
        - 35836353442786038818589 * (n : ℤ) ^ 2 + 34878550744402035813586 * (n : ℤ)
        + 124043542472821007763204) * a (n - 2) +
      (483431773456096322695 * (n : ℤ) ^ 4 - 10754417727097457203127 * (n : ℤ) ^ 3
        + 85154149458907095778621 * (n : ℤ) ^ 2 - 277683967994722584206067 * (n : ℤ)
        + 286254870342835757751852) * a (n - 3) +
      2 * (-393241909113483884738 * (n : ℤ) ^ 4 + 9142334951839265043383 * (n : ℤ) ^ 3
        - 78427160779754271402777 * (n : ℤ) ^ 2 + 309283968160862567580813 * (n : ℤ)
        - 465057422344277141977923) * a (n - 4) +
      2 * (-745044547502580209919 * (n : ℤ) ^ 4 + 21471238686323774026196 * (n : ℤ) ^ 3
        - 222067832543690193789255 * (n : ℤ) ^ 2 + 944698954932049830084232 * (n : ℤ)
        - 1372732531859619119793978) * a (n - 5) +
      4 * (365968635435167109808 * (n : ℤ) ^ 4 - 5227374504728642916627 * (n : ℤ) ^ 3
        + 19793104565012302929789 * (n : ℤ) ^ 2 + 391834816007939927082 * (n : ℤ)
        - 57365695502678698166146) * a (n - 6) +
      4 * (-483431773456096322695 * (n : ℤ) ^ 4 + 7592214312314395379733 * (n : ℤ) ^ 3
        - 45284933032689911393913 * (n : ℤ) ^ 2 + 117535885088909103449165 * (n : ℤ)
        - 84799883220517633629252) * a (n - 7) +
      8 * ((n : ℤ) - 7) * (393241909113483884738 * (n : ℤ) ^ 3 - 4789400677912625536335 * (n : ℤ) ^ 2
        + 17834478528905815208536 * (n : ℤ) - 23668675533486426523455) * a (n - 8) +
      8 * ((n : ℤ) - 7) * ((n : ℤ) - 8) * (745044547502580209919 * (n : ℤ) ^ 2
        - 6086915962816073505121 * (n : ℤ) + 12854159797389104313178) * a (n - 9)

def hits (n : ℕ) : ℤ :=
  let m := n / 2 - 2
  if n = 1 then 1
  else if n < 4 then 0
  else if n % 2 = 0 then evenHit m (U m) (V m) (U (m+1))
  else oddHit m (U m) (V m) (U (m+1)) (V (m+1)) (U (m+2))

theorem hits_even (m : ℕ) :
    hits (2*m+4) = evenHit m (U m) (V m) (U (m+1)) := by
  have h : (2*m+4)/2-2 = m := by omega
  simp [hits, h, show 2*m+4 ≠ 1 by omega, show ¬2*m+4 < 4 by omega,
    show (2*m+4) % 2 = 0 by omega]

theorem hits_odd (m : ℕ) :
    hits (2*m+5) = oddHit m (U m) (V m) (U (m+1)) (V (m+1)) (U (m+2)) := by
  have h : (2*m+5)/2-2 = m := by omega
  simp [hits, h, show 2*m+5 ≠ 1 by omega, show ¬2*m+5 < 4 by omega]

private theorem U_zero : U 0 = 1 := by rw [U, pow_zero, ← C_1, moment_C]
private theorem V_zero : V 0 = -1 := by
  have h : moment (X : ℤ[X]) = 1 := by rw [← monomial_one_one_eq_X]; simp
  simp only [V, pow_zero, mul_one, z, map_sub, h, ← C_ofNat, moment_C]
  norm_num

private theorem residual_even (m : ℕ) : residual hits (2*m+14) = 0 := by
  unfold residual
  rw [show hits (2*m+14) = _ from (show (2*m+14) = 2*(m+5)+4 by omega) ▸ hits_even (m+5)]
  rw [show hits (2*m+14-1) = _ from (show (2*m+14-1) = 2*(m+4)+5 by omega) ▸ hits_odd (m+4)]
  rw [show hits (2*m+14-2) = _ from (show (2*m+14-2) = 2*(m+4)+4 by omega) ▸ hits_even (m+4)]
  rw [show hits (2*m+14-3) = _ from (show (2*m+14-3) = 2*(m+3)+5 by omega) ▸ hits_odd (m+3)]
  rw [show hits (2*m+14-4) = _ from (show (2*m+14-4) = 2*(m+3)+4 by omega) ▸ hits_even (m+3)]
  rw [show hits (2*m+14-5) = _ from (show (2*m+14-5) = 2*(m+2)+5 by omega) ▸ hits_odd (m+2)]
  rw [show hits (2*m+14-6) = _ from (show (2*m+14-6) = 2*(m+2)+4 by omega) ▸ hits_even (m+2)]
  rw [show hits (2*m+14-7) = _ from (show (2*m+14-7) = 2*(m+1)+5 by omega) ▸ hits_odd (m+1)]
  rw [show hits (2*m+14-8) = _ from (show (2*m+14-8) = 2*(m+1)+4 by omega) ▸ hits_even (m+1)]
  rw [show hits (2*m+14-9) = _ from (show (2*m+14-9) = 2*m+5 by omega) ▸ hits_odd m]
  have hU1 := U_succ m
  have hV1 := V_succ m
  have hU2 := U_succ (m+1)
  have hV2 := V_succ (m+1)
  have hU3 := U_succ (m+2)
  have hV3 := V_succ (m+2)
  have hU4 := U_succ (m+3)
  have hV4 := V_succ (m+3)
  have hU5 := U_succ (m+4)
  have hV5 := V_succ (m+4)
  have hU6 := U_succ (m+5)
  simp only [evenHit, oddHit, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hV1, hU1, hV2, hU2, hV3, hU3, hV4, hU4, hV5, hU5, hU6, Nat.add_assoc]
  simp only [pow_add]
  ring

private theorem residual_odd (m : ℕ) : residual hits (2*m+15) = 0 := by
  unfold residual
  rw [show hits (2*m+15) = _ from (show (2*m+15) = 2*(m+5)+5 by omega) ▸ hits_odd (m+5)]
  rw [show hits (2*m+15-1) = _ from (show (2*m+15-1) = 2*(m+5)+4 by omega) ▸ hits_even (m+5)]
  rw [show hits (2*m+15-2) = _ from (show (2*m+15-2) = 2*(m+4)+5 by omega) ▸ hits_odd (m+4)]
  rw [show hits (2*m+15-3) = _ from (show (2*m+15-3) = 2*(m+4)+4 by omega) ▸ hits_even (m+4)]
  rw [show hits (2*m+15-4) = _ from (show (2*m+15-4) = 2*(m+3)+5 by omega) ▸ hits_odd (m+3)]
  rw [show hits (2*m+15-5) = _ from (show (2*m+15-5) = 2*(m+3)+4 by omega) ▸ hits_even (m+3)]
  rw [show hits (2*m+15-6) = _ from (show (2*m+15-6) = 2*(m+2)+5 by omega) ▸ hits_odd (m+2)]
  rw [show hits (2*m+15-7) = _ from (show (2*m+15-7) = 2*(m+2)+4 by omega) ▸ hits_even (m+2)]
  rw [show hits (2*m+15-8) = _ from (show (2*m+15-8) = 2*(m+1)+5 by omega) ▸ hits_odd (m+1)]
  rw [show hits (2*m+15-9) = _ from (show (2*m+15-9) = 2*(m+1)+4 by omega) ▸ hits_even (m+1)]
  have hU1 := U_succ m
  have hV1 := V_succ m
  have hU2 := U_succ (m+1)
  have hV2 := V_succ (m+1)
  have hU3 := U_succ (m+2)
  have hV3 := V_succ (m+2)
  have hU4 := U_succ (m+3)
  have hV4 := V_succ (m+3)
  have hU5 := U_succ (m+4)
  have hV5 := V_succ (m+4)
  have hU6 := U_succ (m+5)
  have hV6 := V_succ (m+5)
  have hU7 := U_succ (m+6)
  simp only [evenHit, oddHit, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hV1, hU1, hV2, hU2, hV3, hU3, hV4, hU4, hV5, hU5, hV6, hU6, hU7, Nat.add_assoc]
  simp only [pow_add]
  ring

theorem residual_hits (n : ℕ) (hn : 9 ≤ n) : residual hits n = 0 := by
  by_cases h : n < 14
  · interval_cases n <;>
    norm_num [residual, hits, evenHit, oddHit, U_succ, V_succ, U_zero, V_zero,
      show (2:ℕ) = 1+1 by decide, show (3:ℕ) = 2+1 by decide,
      show (4:ℕ) = 3+1 by decide, show (5:ℕ) = 4+1 by decide, show (6:ℕ) = 5+1 by decide]
  · let m := (n - 14) / 2
    have he : n = 2*m+14 ∨ n = 2*m+15 := by dsimp [m]; omega
    rcases he with he | he
    · rw [he, residual_even]
    · rw [he, residual_odd]

/-- The algebraic reduction to identifying the factorial-moment sequence with the count. -/
theorem recurrence_of_hits
    (h : ∀ n, (OMA.S_oeis_a007016.a n : ℤ) = hits n) :
    type_of% @OMA.S_oeis_a007016.main := by
  intro n hn
  change residual (fun k => (OMA.S_oeis_a007016.a k : ℤ)) n = 0
  rw [funext h]
  exact residual_hits n hn



end A007016

namespace A007016

open scoped BigOperators Polynomial
open Finset Polynomial

section Weighted

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {β : α → Type*}
variable {R : Type*} [CommRing R]

def agrees (e : ∀ i, β i ↪ α) (c : ∀ i, Option (β i)) (σ : Equiv.Perm α) : Prop :=
  ∀ i x, c i = some x → σ i = e i x

def valid (e : ∀ i, β i ↪ α) (c : ∀ i, Option (β i)) : Prop :=
  ∀ i j x y, c i = some x → c j = some y → e i x = e j y → i = j

open scoped Classical in
def inactive (c : ∀ i, Option (β i)) : Finset α := univ.filter fun i => c i = none

def weight (w : ∀ i, β i → R) (c : ∀ i, Option (β i)) : R :=
  ∏ i, (c i).elim 1 (w i)

private theorem perm_card_extends (e : ∀ i, β i ↪ α) (c : ∀ i, Option (β i))
    (hv : valid e c) :
    Nat.card {σ : Equiv.Perm α // agrees e c σ} = (inactive c).card.factorial := by
  classical
  let p : α → Prop := fun i => c i ≠ none
  have hc (i : Subtype p) : (c i).isSome = true := by
    cases h : c i with
    | none => exact (i.2 h).elim
    | some x => rfl
  let f (i : Subtype p) := e i ((c i).get (hc i))
  have hf (i : Subtype p) : c i = some ((c i).get (hc i)) := by
    exact (Option.some_get (hc i)).symm
  have hinj : Function.Injective f := fun i j h =>
    Subtype.ext (hv i j _ _ (hf i) (hf j) h)
  let er : Subtype p ≃ {j : α // j ∈ Set.range f} := Equiv.ofInjective f hinj
  let q : α → Prop := fun j => j ∈ Set.range f
  have hext (σ : Equiv.Perm α) : agrees e c σ ↔ ∀ i : Subtype p, σ i = f i := by
    constructor
    · exact fun h i => h i _ (hf i)
    · intro h i x hx
      let ii : Subtype p := ⟨i, by simp [p, hx]⟩
      have he : (c ii).get (hc ii) = x := Option.some.inj ((hf ii).symm.trans hx)
      simpa only [f, he] using h ii
  have hpq (σ : {σ : Equiv.Perm α // agrees e c σ}) (i : α) :
      p i ↔ q (σ.1 i) := by
    constructor
    · intro hi
      exact ⟨⟨i, hi⟩, ((hext σ.1).mp σ.2 ⟨i, hi⟩).symm⟩
    · rintro ⟨j, hj⟩
      have hij := σ.1.injective (((hext σ.1).mp σ.2 j).trans hj)
      exact hij ▸ j.2
  have extend_pos (η : {i : α // ¬p i} ≃ {j : α // ¬q j}) (i : α) (hi : p i) :
      Equiv.subtypeCongr er η i = f ⟨i, hi⟩ := by
    simp only [Equiv.subtypeCongr, Equiv.trans_apply]
    rw [Equiv.sumCompl_symm_apply_of_pos hi]
    rfl
  have extend_neg (η : {i : α // ¬p i} ≃ {j : α // ¬q j}) (i : α) (hi : ¬p i) :
      Equiv.subtypeCongr er η i = η ⟨i, hi⟩ := by
    simp only [Equiv.subtypeCongr, Equiv.trans_apply]
    rw [Equiv.sumCompl_symm_apply_of_neg hi]
    rfl
  let E : {σ : Equiv.Perm α // agrees e c σ} ≃
      ({i : α // ¬p i} ≃ {j : α // ¬q j}) :=
    { toFun := fun σ => σ.1.subtypeEquiv fun i => not_congr (hpq σ i)
      invFun := fun η => ⟨Equiv.subtypeCongr er η, (hext _).mpr fun i => extend_pos η i i.2⟩
      left_inv := fun σ => by
        apply Subtype.ext
        ext i
        by_cases hi : p i
        · rw [extend_pos _ _ hi]
          exact ((hext σ.1).mp σ.2 ⟨i, hi⟩).symm
        · rw [extend_neg _ _ hi]
          rfl
      right_inv := fun η => by
        ext i
        exact extend_neg η i i.2 }
  rw [Nat.card_congr (E.trans (Equiv.equivCongr (Equiv.refl _) er.toCompl.symm))]
  change Nat.card (Equiv.Perm {i : α // ¬p i}) = _
  rw [Nat.card_perm, Nat.card_eq_fintype_card]
  congr 1
  calc
    Fintype.card {i : α // ¬p i} = Fintype.card (inactive c) :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp [inactive, p])
    _ = _ := Fintype.card_coe _

variable [∀ i, Fintype (β i)]

open scoped Classical in
def rook (e : ∀ i, β i ↪ α) (w : ∀ i, β i → R) : R[X] :=
  ∑ c : ∀ i, Option (β i),
    if valid e c then monomial (inactive c).card (weight w c) else 0

/-- Sum over full permutations by expanding their marked factors and counting extensions. -/
theorem moment_rook (e : ∀ i, β i ↪ α) (w : ∀ i, β i → R) :
    moment (rook e w) =
      ∑ σ : Equiv.Perm α, ∏ i, (1 + ∑ x : β i, if σ i = e i x then w i x else 0) := by
  classical
  unfold rook
  rw [map_sum]
  symm
  have hsum (σ : Equiv.Perm α) (i : α) :
      (1 + ∑ x : β i, if σ i = e i x then w i x else 0) =
        ∑ x : Option (β i), x.elim (1 : R) (fun x => if σ i = e i x then w i x else 0) := by
    rw [Fintype.sum_option]
    rfl
  simp_rw [hsum]
  simp_rw [Fintype.prod_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  have he (σ : Equiv.Perm α) :
      (∏ i, (c i).elim 1 (fun x => if σ i = e i x then w i x else 0)) =
        if agrees e c σ then weight w c else 0 := by
    split_ifs with h
    · apply Finset.prod_congr rfl
      intro i _
      cases hi : c i with
      | none => rfl
      | some x => simp [h i x hi]
    · have hn : ∃ i x, c i = some x ∧ σ i ≠ e i x := by
        simpa only [agrees, not_forall, exists_prop] using h
      obtain ⟨i, x, hi, hx⟩ := hn
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hx])
  simp_rw [he]
  by_cases hv : valid e c
  · rw [if_pos hv, moment_monomial, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, perm_card_extends e c hv]
  · rw [if_neg hv, map_zero]
    apply Finset.sum_eq_zero
    intro σ _
    rw [if_neg]
    intro h
    apply hv
    intro i j x y hx hy heq
    exact σ.injective ((h i x hx).trans (heq.trans (h j y hy).symm))

end Weighted

section Blocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {γ : ι → Type*} [∀ i, Fintype (γ i)] [∀ i, DecidableEq (γ i)]
variable {R : Type*} [CommRing R]

def blockRow (row : Sigma γ) : γ row.1 ↪ Sigma γ :=
  ⟨Sigma.mk row.1, fun _ _ h => by cases h; rfl⟩

/-- In disjoint row and column blocks, partial placements and their weights factor. -/
theorem rook_blocks (w : ∀ i, γ i → γ i → R) :
    rook blockRow (fun row x => w row.1 row.2 x) =
      ∏ i, rook (fun _ : γ i => Function.Embedding.refl (γ i)) (w i) := by
  classical
  unfold rook
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (Equiv.piCurry (fun i _ => Option (γ i)))
  intro c
  let d (i : ι) (x : γ i) := c ⟨i, x⟩
  change (if valid blockRow c then monomial (inactive c).card (weight _ c) else 0) =
    ∏ i, if valid (fun _ : γ i => Function.Embedding.refl (γ i)) (d i) then
      monomial (inactive (d i)).card (weight (w i) (d i)) else 0
  have hv : valid blockRow c ↔
      ∀ i, valid (fun _ : γ i => Function.Embedding.refl (γ i)) (d i) := by
    constructor
    · intro h i a b x y ha hb hxy
      change x = y at hxy
      subst y
      have h' := h ⟨i,a⟩ ⟨i,b⟩ x x ha hb rfl
      cases h'
      rfl
    · rintro h ⟨i,a⟩ ⟨j,b⟩ x y ha hb hxy
      change Sigma.mk i x = Sigma.mk j y at hxy
      cases hxy
      simp [h i a b x x ha hb rfl]
  by_cases hh : ∀ i, valid (fun _ : γ i => Function.Embedding.refl (γ i)) (d i)
  · rw [if_pos (hv.mpr hh)]
    simp only [hh, if_true]
    have hc : inactive c = univ.sigma (fun i => inactive (d i)) := by
      ext ⟨i,x⟩
      simp [inactive, d]
    rw [hc, Finset.card_sigma]
    have hw : weight (fun row x => w row.1 row.2 x) c = ∏ i, weight (w i) (d i) := by
      unfold weight
      rw [Fintype.prod_sigma]
    rw [hw]
    symm
    induction (univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert i s hi =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi,
        ← monomial_mul_monomial]
      congr 1
  · rw [if_neg (hv.not.mpr hh)]
    obtain ⟨i, hi⟩ := not_forall.mp hh
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

end Blocks

end A007016

namespace A007016


open Polynomial TrivSqZeroExt
open scoped Polynomial RightActions

abbrev Dual (R : Type*) := TrivSqZeroExt R R
abbrev Bi (R : Type*) := Dual (Dual R)

variable {R : Type*} [CommRing R]

def bx : Bi R := inl (inr 1)
def by' : Bi R := inr 1

def pureBi : R →+* Bi R := (inlHom (Dual R) (Dual R)).comp (inlHom R R)

/-- Extract the coefficient of the product of the two square-zero variables. -/
def mixed : Bi R →+ R where
  toFun u := u.snd.snd
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem mixed_apply (u : Bi R) : mixed u = u.snd.snd := rfl

@[simp] theorem mixed_hit (i j : ℕ) :
    mixed ((bx : Bi R)^i * by'^j) = if i = 1 ∧ j = 1 then 1 else 0 := by
  have hx : (bx : Bi R)^2 = 0 := by simp [bx, pow_two, inl_mul_inl]
  have hy : (by' : Bi R)^2 = 0 := by simp [by', pow_two]
  rcases i with (_ | _ | i) <;> rcases j with (_ | _ | j)
  all_goals try simp [show i + 1 + 1 = i + 2 by omega, pow_add, hx]
  all_goals try simp [show j + 1 + 1 = j + 2 by omega, pow_add, hy]
  all_goals simp [bx, by', snd_mul]

private def four {R : Type*} (a b c d : R) : Bi R := ((a, b), (c, d))
@[simp] private theorem four00 {R : Type*} (a b c d : R) : (four a b c d).fst.fst = a := rfl
@[simp] private theorem four10 {R : Type*} (a b c d : R) : (four a b c d).fst.snd = b := rfl
@[simp] private theorem four01 {R : Type*} (a b c d : R) : (four a b c d).snd.fst = c := rfl
@[simp] private theorem four11 {R : Type*} (a b c d : R) : (four a b c d).snd.snd = d := rfl

/-- Lift a coefficient and place it in the chosen square-zero component. -/
def liftBi (f : R →+* ℤ[X]) : Bi R →+* Bi ℤ[X] where
  toFun u := four (f u.fst.fst) (f u.fst.snd) (f u.snd.fst) (f u.snd.snd)
  map_one' := by apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp
  map_zero' := by apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp
  map_add' _ _ := by apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp
  map_mul' _ _ := by apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp [snd_mul, smul_eq_mul]

@[simp] theorem liftBi_apply (f : R →+* ℤ[X]) (u : Bi R) :
    liftBi f u = four (f u.fst.fst) (f u.fst.snd) (f u.snd.fst) (f u.snd.snd) := rfl

def toBiPolynomial : (Bi ℤ)[X] →+* Bi ℤ[X] :=
  eval₂RingHom (liftBi (C : ℤ →+* ℤ[X])) (pureBi (X : ℤ[X]))

theorem mixed_moment (p : (Bi ℤ)[X]) :
    mixed (moment p) = moment (mixed (toBiPolynomial p)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    simp only [toBiPolynomial, coe_eval₂RingHom, eval₂_monomial, ← map_pow, moment_monomial]
    have he : mixed (liftBi C c * pureBi ((X : ℤ[X]) ^ n)) =
        monomial n (mixed c) := by
      simp [pureBi, snd_mul, smul_eq_mul]
      rw [← C_eq_intCast, C_mul_X_pow_eq_monomial]
      simp
    rw [he, moment_monomial]
    simp [snd_mul, smul_eq_mul]

def blockQ (A B : R) : Bi R :=
  four A B B 0

def centerQ (A : R) : Bi R :=
  four A 0 0 1

theorem mixed_block (A B : R) (m : ℕ) :
    mixed (blockQ A B ^ (m+2)) = (m+2 : R)*(m+1 : R)*A^m*B^2 := by
  rw [mixed_apply, snd_pow]
  simp only [nsmul_eq_mul, smul_eq_mul, snd_mul, snd_natCast, fst_natCast,
    op_smul_eq_smul, smul_zero, add_zero, fst_pow, snd_pow]
  simp [blockQ]
  ring

theorem mixed_center (A B T : R) (m : ℕ) :
    mixed (centerQ T * blockQ A B ^ (m+2)) =
      (m+2 : R)*(m+1 : R)*T*A^m*B^2 + A^(m+2) := by
  rw [mixed_apply, snd_mul, snd_pow, fst_pow]
  have hfst : (2 : Dual R).fst = 2 := rfl
  have hsnd : (2 : Dual R).snd = 0 := rfl
  simp [blockQ, centerQ, snd_mul, smul_eq_mul, nsmul_eq_mul, hfst, hsnd]
  ring

end A007016

namespace A007016


open Finset Polynomial TrivSqZeroExt
open scoped BigOperators Polynomial RightActions

def fiber {m b : ℕ} : Fin m ⊕ Fin b → Type
  | .inl _ => Fin 2
  | .inr _ => Fin 1

instance fiberFintype {m b : ℕ} (i : Fin m ⊕ Fin b) : Fintype (fiber i) := by
  cases i <;> exact inferInstanceAs (Fintype (Fin _))

instance fiberDecidableEq {m b : ℕ} (i : Fin m ⊕ Fin b) : DecidableEq (fiber i) := by
  cases i <;> exact inferInstanceAs (DecidableEq (Fin _))

abbrev Board (m b : ℕ) := Sigma (@fiber m b)

def locate {m b : ℕ} (x : Board m b) : Fin (2*m+b) :=
  match x with
  | ⟨.inl i, j⟩ =>
    if (show Fin 2 from j).val = 0 then ⟨i, by omega⟩ else ⟨2*m+b-1-i, by omega⟩
  | ⟨.inr j, _⟩ => ⟨m+j, by omega⟩

def identify {m b : ℕ} (x : Fin (2*m+b)) : Board m b :=
  if h : (x : ℕ) < m then ⟨.inl ⟨x,h⟩, (0 : Fin 2)⟩
  else if h' : (x : ℕ) < m+b then ⟨.inr ⟨x-m, by omega⟩, (0 : Fin 1)⟩
  else ⟨.inl ⟨2*m+b-1-x, by omega⟩, (1 : Fin 2)⟩

def boardEquiv (m b : ℕ) : Board m b ≃ Fin (2*m+b) where
  toFun := locate
  invFun := identify
  left_inv := by
    rintro ⟨i,j⟩
    cases i with
    | inl i =>
      change Fin 2 at j
      fin_cases j
      · simp [locate, identify, i.isLt]
      · have hi : ¬ 2*m+b-1-(i:ℕ) < m := by omega
        have hi' : ¬ 2*m+b-1-(i:ℕ) < m+b := by omega
        have he : 2*m+b-1-(2*m+b-1-(i:ℕ)) = i := by omega
        simp [locate, identify, hi, hi']
        exact congrArg (fun k : Fin m => (⟨Sum.inl k, (1 : Fin 2)⟩ : Board m b))
          (Fin.ext he)
    | inr i =>
      change Fin 1 at j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      have hi : ¬ m+(i:ℕ) < m := by omega
      have hi' : m+(i:ℕ) < m+b := by omega
      simp [locate, identify, hi, hi']
      exact congrArg (fun k : Fin b => (⟨Sum.inr k, (0 : Fin 1)⟩ : Board m b))
        (Fin.ext (by simp))
  right_inv := by
    intro x
    apply Fin.ext
    unfold identify
    split <;> rename_i h
    · simp [locate]
    · split <;> rename_i h'
      · simp [locate]; omega
      · simp [locate]; omega

def reflect {m b : ℕ} (x : Board m b) : Board m b :=
  match x with
  | ⟨.inl i, j⟩ => ⟨.inl i, Fin.rev j⟩
  | ⟨.inr i, j⟩ => ⟨.inr i, j⟩

theorem locate_reflect {m b : ℕ} (hb : b ≤ 1) (i : Board m b) :
    locate (reflect i) = Fin.rev (locate i) := by
  rcases i with ⟨i,j⟩
  apply Fin.ext
  cases i with
  | inl i =>
    change Fin 2 at j
    fin_cases j <;> simp [locate, reflect, Fin.val_rev] <;> omega
  | inr i =>
    simp [locate, reflect, Fin.val_rev]
    omega

def boxWeight (i j : Fin 2) : Bi ℤ := if i = j then bx-1 else by'-1
def pivotWeight (_ _ : Fin 1) : Bi ℤ := bx*by'-1

def boardWeight {m b : ℕ} : ∀ i : Fin m ⊕ Fin b, fiber i → fiber i → Bi ℤ
  | .inl _ => boxWeight
  | .inr _ => pivotWeight

theorem box_rook :
    rook (fun _ : Fin 2 => Function.Embedding.refl (Fin 2)) boxWeight =
      X^2 + C (2*(bx-1)+2*(by'-1)) * X + C ((bx-1)^2+(by'-1)^2) := by
  classical
  let F (c : Fin 2 → Option (Fin 2)) : (Bi ℤ)[X] :=
    if valid (fun _ => Function.Embedding.refl (Fin 2)) c then
      monomial (inactive c).card (weight boxWeight c) else 0
  change (∑ c, F c) = _
  let e := piFinTwoEquiv (fun _ : Fin 2 => Option (Fin 2))
  rw [← e.symm.sum_comp F, Fintype.sum_prod_type]
  simp only [Fintype.sum_option, Fin.sum_univ_two]
  have hc (c : Fin 2 → Option (Fin 2)) :
      (inactive c).card = (if c 0 = none then 1 else 0) + (if c 1 = none then 1 else 0) := by
    unfold inactive
    calc
      _ = ∑ i : Fin 2, if c i = none then 1 else 0 :=
        (Finset.sum_boole (R := ℕ) (fun i => c i = none) univ).symm
      _ = _ := Fin.sum_univ_two _
  simp [F, e, piFinTwoEquiv, valid, hc, weight, boxWeight, Fin.forall_fin_two,
    Fin.prod_univ_two, ← C_mul_X_pow_eq_monomial, C_ofNat]
  ring

theorem pivot_rook :
    rook (fun _ : Fin 1 => Function.Embedding.refl (Fin 1)) pivotWeight =
      X + C (bx*by'-1) := by
  classical
  let F (c : Fin 1 → Option (Fin 1)) : (Bi ℤ)[X] :=
    if valid (fun _ => Function.Embedding.refl (Fin 1)) c then
      monomial (inactive c).card (weight pivotWeight c) else 0
  change (∑ c, F c) = _
  let e := Equiv.funUnique (Fin 1) (Option (Fin 1))
  rw [← e.symm.sum_comp F]
  simp [F, e, Equiv.funUnique, Equiv.piUnique, valid, inactive, weight, pivotWeight,
    Fintype.sum_option, monomial_zero_left, monomial_one_one_eq_X]

theorem box_poly :
    toBiPolynomial
      (X^2 + C (2*((bx : Bi ℤ)-1)+2*(by'-1)) * X + C ((bx-1)^2+(by'-1)^2)) =
      blockQ q (2*(X-1)) := by
  simp only [map_add, map_mul, map_pow, toBiPolynomial, coe_eval₂RingHom, eval₂_X, eval₂_C]
  have h2f : (2 : Bi ℤ).fst = 2 := rfl
  have h2s : (2 : Bi ℤ).snd = 0 := rfl
  have hf : (2 : Dual ℤ).fst = 2 := rfl
  have hs : (2 : Dual ℤ).snd = 0 := rfl
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    simp [pureBi, bx, by', blockQ, q, z, pow_two, snd_mul, smul_eq_mul, h2f, h2s, hf, hs] <;> ring

theorem pivot_poly : toBiPolynomial (X + C ((bx : Bi ℤ)*by'-1)) = centerQ (X-1) := by
  simp only [map_add, toBiPolynomial, coe_eval₂RingHom, eval₂_X, eval₂_C]
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    simp [pureBi, bx, by', centerQ, snd_mul, smul_eq_mul, sub_eq_add_neg]

private theorem localHit {m b : ℕ} (i j : Board m b) :
    (1 + ∑ x : fiber i.1, if j = blockRow i x then boardWeight i.1 i.2 x else 0) =
      (if j = i then bx else 1) * (if j = reflect i then by' else 1) := by
  classical
  rcases i with ⟨i,u⟩
  rcases j with ⟨j,v⟩
  by_cases h : j = i
  · subst j
    cases i with
    | inl i =>
      change Fin 2 at u v
      let B (j : Fin 2) : Board m b := ⟨.inl i,j⟩
      have hB (a d : Fin 2) : B a = B d ↔ a = d := by
        constructor
        · intro h; cases h; rfl
        · intro h; cases h; rfl
      change (1 + ∑ x : Fin 2, if B v = B x then boxWeight u x else 0) =
        (if B v = B u then bx else 1) * (if B v = B (Fin.rev u) then by' else 1)
      fin_cases u <;> fin_cases v <;>
        simp [boxWeight, Fin.rev, hB]
    | inr i =>
      change Fin 1 at u v
      have hv : v = u := Subsingleton.elim _ _
      subst v
      change (1 + ∑ x : Fin 1, if (⟨.inr i,u⟩ : Board m b) = ⟨.inr i,x⟩
        then pivotWeight u x else 0) = (if (⟨.inr i,u⟩ : Board m b) = ⟨.inr i,u⟩
          then bx else 1) * (if (⟨.inr i,u⟩ : Board m b) = ⟨.inr i,u⟩ then by' else 1)
      have hu : u = 0 := Subsingleton.elim _ _
      subst u
      simp [pivotWeight]
  · have hd (x : fiber i) : (⟨j,v⟩ : Board m b) ≠ ⟨i,x⟩ :=
      fun he => h (congrArg Sigma.fst he)
    have hr : (reflect (⟨i,u⟩ : Board m b)).1 = i := by cases i <;> rfl
    have hnr : (⟨j,v⟩ : Board m b) ≠ reflect ⟨i,u⟩ :=
      fun he => h ((congrArg Sigma.fst he).trans hr)
    have hh (x : fiber i) : (⟨j,v⟩ : Board m b) ≠ blockRow ⟨i,u⟩ x := hd x
    simp [hh, hd, hnr]

private theorem product_hits {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    mixed (∏ i : Fin n, (if σ i = i then (bx : Bi ℤ) else 1) *
      (if σ i = Fin.rev i then by' else 1)) =
      if (univ.filter (fun i => σ i = i)).card = 1 ∧
        (univ.filter (fun i => σ i = Fin.rev i)).card = 1 then 1 else 0 := by
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter]
  simp only [Finset.prod_const, mixed_hit]

theorem rook_count (m b : ℕ) (hb : b ≤ 1) :
    (OMA.S_oeis_a007016.a (2*m+b) : ℤ) =
      mixed (moment (rook blockRow (fun row : Board m b => fun x => boardWeight row.1 row.2 x))) := by
  classical
  rw [moment_rook]
  simp_rw [localHit]
  rw [map_sum]
  let e := boardEquiv m b
  calc
    _ = ∑ σ : Equiv.Perm (Fin (2*m+b)),
        mixed (∏ i, (if σ i = i then (bx : Bi ℤ) else 1) *
          (if σ i = Fin.rev i then by' else 1)) := by
      simp_rw [product_hits]
      simp [OMA.S_oeis_a007016.a]
    _ = _ := by
      symm
      apply Fintype.sum_equiv e.permCongr
      intro σ
      congr 1
      apply Fintype.prod_equiv e
      intro i
      have hr : e (reflect i) = Fin.rev (e i) := locate_reflect hb i
      simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, ← hr, e.injective.eq_iff]

private theorem weight_polynomial (m b : ℕ) :
    toBiPolynomial
      (rook blockRow
        (fun row : Board m b => fun x => boardWeight row.1 row.2 x)) =
      blockQ q (2*(X-1))^m * centerQ (X-1)^b := by
  rw [rook_blocks, map_prod, Fintype.prod_sum_type]
  congr 1
  · change (∏ _ : Fin m,
      toBiPolynomial (rook (fun _ : Fin 2 => Function.Embedding.refl (Fin 2)) boxWeight)) = _
    simp only [box_rook, box_poly, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · change (∏ _ : Fin b,
      toBiPolynomial (rook (fun _ : Fin 1 => Function.Embedding.refl (Fin 1)) pivotWeight)) = _
    simp only [pivot_rook, pivot_poly, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem even_count (m : ℕ) :
    (OMA.S_oeis_a007016.a (2*m+4) : ℤ) = hits (2*m+4) := by
  rw [show 2*m+4 = 2*(m+2)+0 by omega, rook_count (m+2) 0 (by omega),
    mixed_moment, weight_polynomial, pow_zero, mul_one, mixed_block]
  rw [show 2*(m+2)+0 = 2*m+4 by omega, hits_even, evenHit_moment]
  have hm : (m + 2 : ℤ[X]) * (m + 1 : ℤ[X]) * q^m * (2*(X-1))^2 =
      C (4*(m+2 : ℤ)*(m+1 : ℤ)) * ((X-1)^2 * q^m) := by
    simp only [map_mul, map_add, map_one, C_ofNat, map_natCast]
    ring
  rw [hm, moment_C_mul]

theorem odd_count (m : ℕ) :
    (OMA.S_oeis_a007016.a (2*m+5) : ℤ) = hits (2*m+5) := by
  rw [show 2*m+5 = 2*(m+2)+1 by omega, rook_count (m+2) 1 (by omega),
    mixed_moment, weight_polynomial, pow_one,
    mul_comm (blockQ q (2*(X-1))^(m+2)) (centerQ (X-1)), mixed_center]
  rw [show 2*(m+2)+1 = 2*m+5 by omega, hits_odd, oddHit_moment]
  have hm : (m + 2 : ℤ[X]) * (m + 1 : ℤ[X]) * (X-1)*q^m*(2*(X-1))^2 =
      C (4*(m+2 : ℤ)*(m+1 : ℤ)) * ((X-1)^3 * q^m) := by
    simp only [map_mul, map_add, map_one, C_ofNat, map_natCast]
    ring
  rw [hm, map_add, moment_C_mul, U]

theorem count_eq_hits (n : ℕ) : (OMA.S_oeis_a007016.a n : ℤ) = hits n := by
  by_cases hn : n < 4
  · interval_cases n <;> decide
  · have he : n = 2*((n-4)/2)+4 ∨ n = 2*((n-4)/2)+5 := by omega
    rcases he with h | h
    · rw [h]
      exact even_count _
    · rw [h]
      exact odd_count _

end A007016

theorem OMA.solution : type_of% @OMA.S_oeis_a007016.main := by
  exact A007016.recurrence_of_hits A007016.count_eq_hits
