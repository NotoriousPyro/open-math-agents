import OMAStatements.S_mo_239965
import Mathlib

-- Credit: @bigdegenenergy
namespace OMA.R_mo_239965_R1

open OMA.S_mo_239965

/-- Adjoin a root of a monic polynomial, taking the last power-basis
coordinate as the functional. This is the one-variable construction. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] (r : Nat), 1 ≤ r →
  ∀ c : Fin (r + 1) → R, c ⟨0, by omega⟩ = 1 →
  ∃ (A : CommRAlg R) (h : A.carrier) (t : A.carrier → R),
    IsProjBundleRing R r c A h ∧ IsFiberPushforward R r A h t

/-- Tensor-square construction from a given free monogenic algebra.
The two functionals are obtained by tensoring its functional with the identity. -/
def H2 : Prop :=
  ∀ (R : Type) [CommRing R] (r : Nat), 1 ≤ r →
  ∀ (c : Fin (r + 1) → R) (A : CommRAlg R) (h : A.carrier) (t : A.carrier → R),
    IsProjBundleRing R r c A h → IsFiberPushforward R r A h t →
    ∃ (B : CommRAlg R) (u v : B.carrier) (p q : RAlgHom A B)
      (s w : B.carrier → A.carrier),
      IsRelProdRing R r c A h B u v p q ∧
      IsRelPushforward1 R r A B v p s ∧ IsRelPushforward2 R r A B u q w

/-- Polynomial divided differences, without imposing any root relations.
Read the triangle by rows, telescope after multiplication by x-y,
and count terms on each antidiagonal when y=x. -/
def H3 : Prop :=
  ∀ (R : Type) [CommRing R] (r : Nat) (c : Fin (r + 1) → R)
    (B : CommRAlg R) (x y : B.carrier),
    relDiagClass c B x y = finSum (fun i : Fin r =>
      x ^ i.val * quotChernClass c B y ⟨r - 1 - i.val, by omega⟩) ∧
    (x - y) * relDiagClass c B x y = evalChernPoly c B x - evalChernPoly c B y ∧
    relDiagClass c B x x = chernPolyDeriv c B x

/-- Coordinate lemma for a reproducing tensor in a power basis. Comparing
coefficients gives the dual basis. Testing against those dual elements then
recovers every row of an arbitrary tensor from its operator. -/
def H4 : Prop :=
  ∀ (R : Type) [CommRing R] (r : Nat) (c : Fin (r + 1) → R)
    (A : CommRAlg R) (h : A.carrier) (B : CommRAlg R) (u v : B.carrier)
    (p q : RAlgHom A B) (t : A.carrier → R) (w : B.carrier → A.carrier),
    IsProjBundleRing R r c A h → IsRelProdRing R r c A h B u v p q →
    IsFiberPushforward R r A h t → IsRelPushforward2 R r A B u q w →
    ∀ b : Fin r → A.carrier,
    (∀ x, w (p.toFun x * finSum (fun j : Fin r => p.toFun (b j) * v ^ j.val)) = x) →
    (∀ i j : Fin r, t (h ^ i.val * b j) = if i = j then 1 else 0) ∧
    Function.Injective (fun D : B.carrier => fun x : A.carrier => w (p.toFun x * D))

lemma sum_fin {S : Type} [CommRing S] {n : Nat} (f : Fin n → S) :
    finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]

lemma add_sum {S T : Type} [CommRing S] [CommRing T]
    (P : S → T) (ha : ∀ x y, P (x + y) = P x + P y)
    {n : Nat} (f : Fin n → S) : P (finSum f) = ∑ i, P (f i) := by
  let F : S →+ T := AddMonoidHom.mk' P ha
  rw [sum_fin]
  exact map_sum F f Finset.univ

variable {R : Type} [CommRing R] {r : Nat} {A B : CommRAlg R}

lemma hom_pow (p : RAlgHom A B) (x : A.carrier) (n : Nat) :
    p.toFun (x ^ n) = p.toFun x ^ n := by
  induction n with
  | zero => simp only [pow_zero, p.map_one]
  | succ n ih => rw [pow_succ, p.map_mul, ih, pow_succ]

lemma hom_quot (p : RAlgHom A B) (c : Fin (r+1) → R) (h : A.carrier) (m : Fin r) :
    p.toFun (quotChernClass c A h m) = quotChernClass c B (p.toFun h) m := by
  unfold quotChernClass
  rw [add_sum p.toFun p.map_add, sum_fin]
  simp only [p.map_mul, p.commutes, hom_pow]

lemma hom_diag (p : RAlgHom A B) (c : Fin (r+1) → R) (u v : A.carrier) :
    p.toFun (relDiagClass c A u v) = relDiagClass c B (p.toFun u) (p.toFun v) := by
  unfold relDiagClass
  simp only [add_sum p.toFun p.map_add, p.map_mul, p.commutes, hom_pow]
  simp only [sum_fin]

lemma swap_diag (c : Fin (r+1) → R) (u v : B.carrier) :
    relDiagClass c B u v = relDiagClass c B v u := by
  unfold relDiagClass
  simp only [sum_fin]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have e : relDiagCoeff c i j = relDiagCoeff c j i := by
    unfold relDiagCoeff
    simp only [Nat.add_comm i.val j.val]
  rw [e, mul_right_comm]

-- Strip the constant term from a truncated Chern polynomial.
lemma row_step (c : Fin (r+1) → R) (h : A.carrier) (n : Nat) (hn : n ≤ r) (hp : 1 ≤ n) :
    finSum (fun j : Fin (n+1) => A.algebraMap (c ⟨n - j.val, by omega⟩) * h ^ j.val) =
      A.algebraMap (c ⟨n, by omega⟩) + h * quotChernClass c A h ⟨n-1, by omega⟩ := by
  cases n with
  | zero => omega
  | succ n =>
    unfold quotChernClass
    rw [sum_fin, Fin.sum_univ_succ, sum_fin, Finset.mul_sum]
    simp only [Fin.val_zero, Nat.sub_zero, pow_zero, mul_one, Fin.val_succ,
      Nat.succ_sub_succ_eq_sub, pow_succ']
    apply congrArg (_ + ·)
    refine Finset.sum_congr rfl fun j _ => ?_
    exact mul_left_comm _ _ _

lemma transfer {c : Fin (r+1) → R} {h : A.carrier}
    (ha : IsProjBundleRing R r c A h) {u v : B.carrier} {p q : RAlgHom A B}
    (hb : IsRelProdRing R r c A h B u v p q) {D : B.carrier} (hd : (u-v)*D = 0)
    (x : A.carrier) : p.toFun x * D = q.toFun x * D := by
  have e := sub_eq_zero.mp ((sub_mul u v D).symm.trans hd)
  have powers : ∀ n : Nat, u ^ n * D = v ^ n * D := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_assoc, e, mul_left_comm, ih, ← mul_assoc, ← pow_succ']
  obtain ⟨a, hx, _⟩ := ha.basis_repr x
  rw [hx, add_sum p.toFun p.map_add, add_sum q.toFun q.map_add,
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [p.map_mul, q.map_mul, p.commutes, q.commutes, hom_pow, hom_pow,
    hb.pr1_h, hb.pr2_h, mul_assoc, mul_assoc, powers]

lemma integrate (hr : 1 ≤ r) (p : RAlgHom A B) (u : B.carrier)
    (T : B.carrier → A.carrier) (ha : ∀ x y, T (x+y) = T x + T y)
    (hf : ∀ x y, T (p.toFun x * y) = x * T y)
    (ht : ∀ i : Fin r, T (u^i.val) = if i.val = r-1 then 1 else 0)
    (b : Fin r → A.carrier) (hb : b ⟨r-1, by omega⟩ = 1) :
    T (finSum (fun i : Fin r => u^i.val * p.toFun (b i))) = 1 := by
  let k : Fin r := ⟨r-1, by omega⟩
  rw [add_sum T ha, Finset.sum_eq_single k]
  · rw [mul_comm, hf, ht k, if_pos (show k.val = r-1 from rfl), mul_one]
    exact hb
  · intro i _ hi
    have ne : i.val ≠ r-1 := fun he => hi (Fin.ext he)
    rw [mul_comm, hf, ht i, if_neg ne, mul_zero]
  · simp

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_239965.main := by
  intro single square poly coord R inst r hr c hc
  constructor
  · obtain ⟨A, h, t, ha, ht⟩ := single R r hr c hc
    obtain ⟨B, u, v, p, q, s, w, hb, hs, hw⟩ := square R r hr c A h t ha ht
    exact ⟨A, h, B, u, v, p, q, t, s, w, ha, hb, ht, hs, hw⟩
  intro A h B u v p q t s w ha hb ht hs hw
  let D := relDiagClass c B u v
  let b := fun i : Fin r => quotChernClass c A h ⟨r-1-i.val, by omega⟩
  have q0 : quotChernClass c A h ⟨0, by omega⟩ = 1 := by
    simp [quotChernClass, finSum]
    exact (congrArg A.algebraMap hc).trans A.map_one
  have top : b ⟨r-1, by omega⟩ = 1 := by
    simpa only [b, Nat.sub_self] using q0
  have rows : D = finSum (fun i : Fin r => u^i.val * q.toFun (b i)) := by
    simpa only [b, hom_quot, hb.pr2_h] using (poly R r c B u v).1
  have cols : D = finSum (fun i : Fin r => v^i.val * p.toFun (b i)) := by
    apply (swap_diag c u v).trans
    simpa only [b, hom_quot, hb.pr1_h] using (poly R r c B v u).1
  have cols' : D = finSum (fun i : Fin r => p.toFun (b i) * v^i.val) := by
    rw [cols]
    exact congrArg finSum (funext fun i => mul_comm _ _)
  have diff : (u-v) * D = 0 := by
    exact (poly R r c B u v).2.1.trans (by rw [hb.chern_rel1, hb.chern_rel2, sub_self])
  have normw : w D = 1 := by
    rw [rows]
    exact integrate hr q u w hw.map_add hw.proj_formula hw.push_pow b top
  have norms : s D = 1 := by
    rw [cols]
    exact integrate hr p v s hs.map_add hs.proj_formula hs.push_pow b top
  have repro : ∀ (E : B.carrier), (u-v)*E = 0 → w E = 1 → ∀ x, w (p.toFun x * E) = x := by
    intro E he hn x
    rw [transfer ha hb he, hw.proj_formula, hn, mul_one]
  have rwD := repro D diff normw
  obtain ⟨dual, inj⟩ := coord R r c A h B u v p q t w ha hb ht hw b (by rw [← cols']; exact rwD)
  refine ⟨?_, ?_, ?_, ⟨q0, ?_, ?_, rows, cols'⟩, dual, ?_⟩
  · intro x
    rw [sub_mul, transfer ha hb diff, sub_self]
  · intro x
    refine ⟨rwD x, ?_⟩
    rw [← transfer ha hb diff, hs.proj_formula, norms, mul_one]
  · intro E he
    have rep : ∀ x, w (p.toFun x * E) = x := he.elim id (fun e => repro E e.1 e.2)
    exact inj (funext fun x => (rep x).trans (rwD x).symm)
  · intro m hm
    exact sub_eq_iff_eq_add.mpr (row_step c h m.val (by omega) hm)
  · have e := ha.chern_rel
    unfold evalChernPoly at e
    rw [row_step c h r le_rfl hr, add_comm] at e
    exact e
  · intro δ hu hv
    have pull : δ.toFun D = relDiagClass c A h h := by
      unfold D
      rw [hom_diag, hu, hv]
    refine ⟨pull.trans (poly R r c A h h).2.2, ?_⟩
    rw [pull, (poly R r c A h h).1, add_sum t ht.map_add]
    change (∑ i : Fin r, t (h ^ i.val * b i)) = _
    simp [dual]

end OMA.R_mo_239965_R1
