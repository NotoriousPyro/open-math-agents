import OMAStatements.S_oeis_a281180

namespace OMA.Bala
open Polynomial OMA.S_oeis_a281180

noncomputable def DL (R : Type*) [CommRing R] : R[X] →ₗ[R] R[X] where
  toFun g := derivative g * (1 + X ^ 2) ^ 2
  map_add' f g := by simp only [derivative_add, add_mul]
  map_smul' c g := by simp only [derivative_smul, smul_mul_assoc, RingHom.id_apply]

noncomputable abbrev D : ℤ[X] →ₗ[ℤ] ℤ[X] := DL ℤ
noncomputable abbrev π (p : ℕ) : ℤ[X] := X ^ p
abbrev mp (p : ℕ) := Int.castRingHom (ZMod p)

lemma DL_mul (R : Type*) [CommRing R] (f g : R[X]) :
    DL R (f * g) = DL R f * g + f * DL R g := by
  simp only [DL, LinearMap.coe_mk, AddHom.coe_mk, derivative_mul]; ring

lemma DL_leibniz (R : Type*) [CommRing R] (n : ℕ) (f g : R[X]) :
    (DL R ^ n) (f * g) =
      ∑ k ∈ Finset.range (n + 1), n.choose k • ((DL R ^ (n - k)) f * (DL R ^ k) g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (DL R), Module.End.mul_apply, ih, map_sum]
    simp_rw [map_nsmul, DL_mul, ← Module.End.mul_apply, ← pow_succ' (DL R), smul_add,
      Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' _ n, Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.choose_zero_right, one_smul, Nat.sub_zero, Nat.choose_succ_succ,
      Nat.succ_sub_succ, add_smul, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun k => n.choose (k + 1) • _) n]
    simp only [Nat.choose_succ_self, zero_smul, add_zero]
    rw [Finset.sum_congr rfl fun k hk => by
      rw [show n - (k + 1) + 1 = n - k by have := Finset.mem_range.mp hk; omega]]
    abel

noncomputable def flow (f : ℤ[X]) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (((D ^ n) f).coeff 0 : ℚ) / n.factorial

lemma eCoeff_flow (f : ℤ[X]) (n : ℕ) : eCoeff (flow f) n = (((D ^ n) f).coeff 0 : ℚ) := by
  simp only [eCoeff, flow, PowerSeries.coeff_mk]
  exact mul_div_cancel₀ _ (by exact_mod_cast n.factorial_ne_zero)

lemma flow_one : flow 1 = 1 := by
  ext n
  cases n with
  | zero => simp [flow]
  | succ n =>
    simp [flow, PowerSeries.coeff_one, pow_succ, Module.End.mul_apply,
      show D 1 = 0 by simp [D, DL]]

lemma flow_add (f g : ℤ[X]) : flow (f + g) = flow f + flow g := by
  ext n; simp [flow, map_add, add_div]

lemma flow_mul (f g : ℤ[X]) : flow (f * g) = flow f * flow g := by
  ext n
  have h1 : (((D ^ n) (f * g)).coeff 0 : ℚ) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℚ) * (((D ^ k) f).coeff 0 : ℚ) * (((D ^ (n - k)) g).coeff 0 : ℚ) := by
    rw [mul_comm f g, DL_leibniz]
    simp only [← constantCoeff_apply, map_sum, map_mul, nsmul_eq_mul, map_natCast,
      Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (flow f) * PowerSeries.coeff j (flow g)), flow,
    PowerSeries.coeff_mk, h1, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := Finset.mem_range_succ_iff.mp hk
  have hfac : (n.choose k : ℚ) * k.factorial * (n - k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hch : (n.choose k : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hle).ne'
  have hkf : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hnkf : ((n - k).factorial : ℚ) ≠ 0 := by exact_mod_cast (n - k).factorial_ne_zero
  simp only [flow, PowerSeries.coeff_mk]
  rw [← hfac]; field_simp

lemma flow_deriv (f : ℤ[X]) : PowerSeries.derivative ℚ (flow f) = flow (D f) := by
  ext n
  simp only [PowerSeries.coeff_derivative, flow, PowerSeries.coeff_mk, pow_succ,
    Module.End.mul_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have h2 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

lemma map_DL (p : ℕ) (g : ℤ[X]) : (D g).map (mp p) = DL (ZMod p) (g.map (mp p)) := by
  simp [D, DL, derivative_map]

lemma map_DL_pow (p n : ℕ) (g : ℤ[X]) :
    ((D ^ n) g).map (mp p) = (DL (ZMod p) ^ n) (g.map (mp p)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, map_DL, ih]

lemma Ep_mul {p : ℕ} (hp : p.Prime) (f g : (ZMod p)[X]) :
    (DL (ZMod p) ^ p) (f * g) = (DL (ZMod p) ^ p) f * g + f * (DL (ZMod p) ^ p) g := by
  have hp0 : ((p : ℕ) : (ZMod p)[X]) = 0 := by
    rw [← map_natCast C, ZMod.natCast_self, map_zero]
  rw [DL_leibniz, Finset.sum_eq_add_of_mem 0 p (Finset.mem_range.2 (Nat.succ_pos p))
      (Finset.mem_range.2 (Nat.lt_succ_self p)) hp.pos.ne]
  · simp
  · intro c hc hc2
    obtain ⟨d, hd⟩ := hp.dvd_choose_self hc2.1 (by have := Finset.mem_range.1 hc; omega)
    rw [nsmul_eq_mul, hd, Nat.cast_mul, hp0, zero_mul, zero_mul]

lemma Ep_eq {p : ℕ} (hp : p.Prime) (f : (ZMod p)[X]) :
    (DL (ZMod p) ^ p) f = derivative f * (DL (ZMod p) ^ p) X := by
  have h1 : (DL (ZMod p) ^ p) 1 = 0 := by
    have h0 : (DL (ZMod p) ^ (p - 1 + 1)) 1 = 0 := by
      rw [pow_succ, Module.End.mul_apply, show DL (ZMod p) 1 = 0 by simp [DL], map_zero]
    rwa [Nat.sub_add_cancel hp.pos] at h0
  induction f using Polynomial.induction_on with
  | C a =>
    rw [derivative_C, zero_mul, show C a = a • (1 : (ZMod p)[X]) by simp [smul_eq_C_mul],
      map_smul, h1, smul_zero]
  | add f g hf hg => rw [map_add, hf, hg, derivative_add, add_mul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, Ep_mul hp, ih, derivative_mul (f := C a * X ^ n) (g := X),
      derivative_X, mul_one]; ring

lemma key_mod {p : ℕ} (hp : p.Prime) (f : (ZMod p)[X]) :
    (X ^ p : (ZMod p)[X]) ∣
      (DL (ZMod p) ^ p) f - C (((DL (ZMod p) ^ p) X).coeff 0) * DL (ZMod p) f := by
  have := Fact.mk hp
  set P : (ZMod p)[X] := (1 + X ^ 2) ^ 2
  set E := DL (ZMod p) ^ p
  set Q : (ZMod p)[X] := E X - C ((E X).coeff 0) * P
  have hP0 : P.coeff 0 = 1 := by simp [P, coeff_zero_eq_eval_zero]
  have hcomm : derivative (E X) * P = derivative P * E X := by
    have h1 : DL (ZMod p) (E X) = E (DL (ZMod p) X) := by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ', ← pow_succ]
    rw [show DL (ZMod p) X = P by simp [DL, P]] at h1
    rw [Ep_eq hp P] at h1
    exact h1
  have hQ : derivative Q * P = derivative P * Q := by
    simp only [Q, derivative_sub, derivative_C_mul]
    linear_combination hcomm
  have hQ0 : ∀ k < p, Q.coeff k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hkp
      cases k with
      | zero => simp [Q, hP0]
      | succ m =>
        have hc := congrArg (coeff · m) hQ
        have hrhs : (derivative P * Q).coeff m = 0 := by
          rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => (derivative P).coeff i * Q.coeff j)]
          exact Finset.sum_eq_zero fun i hi => by
            have := Finset.mem_range.1 hi
            rw [ih (m - i) (by omega) (by omega), mul_zero]
        have hlhs : (derivative Q * P).coeff m = ((m + 1 : ℕ) : ZMod p) * Q.coeff (m + 1) := by
          rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => (derivative Q).coeff i * P.coeff j), Finset.sum_eq_single m]
          · rw [Nat.sub_self, coeff_derivative, hP0, mul_one]; push_cast; ring
          · intro i hi hne
            have := Finset.mem_range.1 hi
            rw [coeff_derivative, ih (i + 1) (by omega) (by omega), zero_mul, zero_mul]
          · intro hm; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self m)) hm
        rw [hlhs, hrhs] at hc
        have hnz : ((m + 1 : ℕ) : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) hkp
        exact (mul_eq_zero.mp hc).resolve_left hnz
  rw [show E f - C ((E X).coeff 0) * DL (ZMod p) f = derivative f * Q by
    rw [Ep_eq hp]
    change derivative f * E X - C ((E X).coeff 0) * (derivative f * P) = _
    simp only [Q]; ring]
  exact dvd_mul_of_dvd_right (X_pow_dvd_iff.2 hQ0) _

inductive J (p : ℕ) : ℕ → ℤ[X] → Prop
  | top (f) : J p 0 f
  | mk {m u v} : J p (m - 1) u → J p m v → J p (m + 1) (C (p : ℤ) * u + π p * v)

lemma J_zero {p : ℕ} : ∀ m, J p m 0
  | 0 => J.top 0
  | m + 1 => by simpa using J.mk (J_zero (m - 1)) (J_zero m)

lemma J_add {p : ℕ} : ∀ {m f g}, J p m f → J p m g → J p m (f + g)
  | _, _, _, J.top _, _ => J.top _
  | _, _, _, J.mk hu1 hv1, J.mk hu2 hv2 => by
    convert J.mk (J_add hu1 hu2) (J_add hv1 hv2) using 1; ring

lemma J_mul {p : ℕ} (g : ℤ[X]) : ∀ {m f}, J p m f → J p m (g * f)
  | _, _, J.top _ => J.top _
  | _, _, J.mk hu hv => by convert J.mk (J_mul g hu) (J_mul g hv) using 1; ring

lemma J_sub {p m : ℕ} {f g : ℤ[X]} (hf : J p m f) (hg : J p m g) : J p m (f - g) := by
  rw [sub_eq_add_neg, ← neg_one_mul]; exact J_add hf (J_mul (-1) hg)

lemma J_C {p m : ℕ} {u : ℤ[X]} (hu : J p (m - 1) u) : J p (m + 1) (C (p : ℤ) * u) := by
  simpa using J.mk hu (J_zero m)

lemma J_pi {p m : ℕ} {v : ℤ[X]} (hv : J p m v) : J p (m + 1) (π p * v) := by
  simpa using J.mk (J_zero (m - 1)) hv

lemma J_step {p : ℕ} : ∀ {k f}, J p (k + 1) f → J p k f
  | 0, _, _ => J.top _
  | k + 1, _, J.mk hu hv =>
    J_add (J_C (by cases k with | zero => exact J.top _ | succ k => exact J_step hu))
      (J_pi (J_step hv))

lemma J_anti {p m n : ℕ} {f : ℤ[X]} (hmn : m ≤ n) (hf : J p n f) : J p m f := by
  induction hmn with | refl => exact hf | step _ ih => exact ih (J_step hf)

lemma J_C_pow {p m v : ℕ} {f : ℤ[X]} (hf : J p m f) : J p (2 * v + m) (C ((p : ℤ) ^ v) * f) := by
  induction v with
  | zero => simpa using hf
  | succ v ih =>
    rw [show 2 * (v + 1) + m = (2 * v + m + 1) + 1 by omega, pow_succ', C_mul, mul_assoc]
    exact J_C (by simpa using ih)

lemma J_coeff_zero {p : ℕ} (hp : 0 < p) : ∀ {m f}, J p m f → (p : ℤ) ^ ((m + 1) / 2) ∣ f.coeff 0
  | _, _, J.top _ => by simp
  | m + 1, _, J.mk hu _ => by
    have hpi : (π p).coeff 0 = 0 := by simp [π, coeff_X_pow, hp.ne]
    rw [coeff_add, coeff_C_mul, mul_coeff_zero, hpi, zero_mul, add_zero,
      show (m + 1 + 1) / 2 = (m - 1 + 1) / 2 + 1 by omega, pow_succ']
    exact mul_dvd_mul_left _ (J_coeff_zero hp hu)

lemma J_one_of_map_dvd {p : ℕ} {f : ℤ[X]} (h : (X ^ p : (ZMod p)[X]) ∣ f.map (mp p)) :
    J p 1 f := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨Q, rfl⟩ := Polynomial.map_surjective (mp p) ZMod.intCast_surjective q
  have h0 : (f - π p * Q).map (mp p) = 0 := by simp [π, hq]
  obtain ⟨a, ha⟩ : C (p : ℤ) ∣ f - π p * Q := (C_dvd_iff_dvd_coeff _ _).2 fun i =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      (by simpa only [coeff_map, coeff_zero, eq_intCast] using congrArg (coeff · i) h0)
  exact (show f = C (p : ℤ) * a + π p * Q by linear_combination ha) ▸ J.mk (J.top a) (J.top Q)

lemma der_pi (p : ℕ) : derivative (π p) = C (p : ℤ) * X ^ (p - 1) := by simp [π, derivative_X_pow]

lemma J_der {p : ℕ} : ∀ {m f}, J p m f → J p m (derivative f)
  | _, _, J.top _ => J.top _
  | m + 1, _, J.mk hu hv => by
    rw [derivative_add, derivative_C_mul, derivative_mul, der_pi, mul_assoc]
    exact J_add (J_C (J_der hu))
      (J_add (J_C (J_mul _ (J_anti (Nat.sub_le m 1) hv))) (J_pi (J_der hv)))

lemma J_DL {p m : ℕ} {f : ℤ[X]} (hf : J p m f) : J p m (D f) := by
  rw [show D f = (1 + X ^ 2) ^ 2 * derivative f by change derivative f * _ = _; ring]
  exact J_mul _ (J_der hf)

lemma J_DL_pow {p m : ℕ} (n : ℕ) {f : ℤ[X]} (hf : J p m f) : J p m ((D ^ n) f) := by
  induction n with | zero => simpa using hf | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact J_DL ih

lemma J_aeval_DL {p m : ℕ} (q : ℤ[X]) : ∀ {f}, J p m f → J p m (aeval D q f) := by
  induction q using Polynomial.induction_on with
  | C a => intro f hf; simp only [aeval_C, Module.algebraMap_end_apply, smul_eq_C_mul]; exact J_mul _ hf
  | add q1 q2 h1 h2 => intro f hf; simp only [map_add, LinearMap.add_apply]; exact J_add (h1 hf) (h2 hf)
  | monomial n a ih =>
    intro f hf; rw [pow_succ, ← mul_assoc, map_mul (aeval D), aeval_X, Module.End.mul_apply]
    exact ih (J_DL hf)

lemma DL_comm_pi {p m : ℕ} {f : ℤ[X]} (hf : J p m f) : J p (m + 2) (D (π p * f) - π p * D f) := by
  convert J_C (m := m + 1) (J_mul (X ^ (p - 1) * (1 + X ^ 2) ^ 2) hf) using 1
  change derivative (π p * f) * (1 + X ^ 2) ^ 2 - π p * (derivative f * (1 + X ^ 2) ^ 2) = _
  rw [derivative_mul, der_pi]; ring

lemma DL_pow_comm_pi {p : ℕ} (n : ℕ) : ∀ {m f}, J p m f →
    J p (m + 2) ((D ^ n) (π p * f) - π p * (D ^ n) f) := by
  induction n with
  | zero => intro _ _ _; simpa using J_zero _
  | succ n ih =>
    intro m f hf
    have h1 := J_DL (ih hf); rw [map_sub] at h1
    simpa [pow_succ', Module.End.mul_apply, sub_add_sub_cancel] using
      J_add h1 (DL_comm_pi (J_DL_pow n hf))

lemma aeval_z (h : ℕ) (lam : ℤ) (f : ℤ[X]) :
    aeval D (X ^ (h + 1) - C lam * X) f = (D ^ (h + 1)) f - C lam * D f := by
  simp [smul_eq_C_mul]

lemma aeval_z_J {p h : ℕ} {lam : ℤ}
    (hz : ∀ g, J p 1 (aeval D (X ^ (h + 1) - C lam * X) g)) :
    ∀ {m f}, J p m f → J p (m + 1) (aeval D (X ^ (h + 1) - C lam * X) f)
  | _, _, J.top _ => hz _
  | m + 1, _, J.mk (u := u) (v := v) hu hv => by
    rw [map_add, ← smul_eq_C_mul (p : ℤ), map_smul, smul_eq_C_mul]
    refine J_add (J_C (J_anti (by omega) (aeval_z_J hz hu))) ?_
    have hcomm := J_sub (DL_pow_comm_pi (h + 1) hv) (J_mul (C lam) (DL_comm_pi hv))
    convert J_add hcomm (J_pi (aeval_z_J hz hv)) using 1
    simp only [aeval_z]; ring

noncomputable def seq (n : ℕ) : ℤ := ((D ^ n) X).coeff 0

def EvPer (k M : ℕ) : Prop := ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (k : ℤ) ∣ seq (n + M) - seq n

lemma EvPer_mul {k M : ℕ} (h : EvPer k M) (c : ℕ) : EvPer k (M * c) := by
  obtain ⟨N, hN⟩ := h; refine ⟨N, ?_⟩
  induction c with
  | zero => intro n _; simp
  | succ c ih =>
    intro n hn
    rw [show seq (n + M * (c + 1)) - seq n =
        (seq (n + M * c + M) - seq (n + M * c)) + (seq (n + M * c) - seq n) by
        rw [Nat.mul_succ, ← Nat.add_assoc]; ring]
    exact dvd_add (hN _ (le_trans hn (Nat.le_add_right _ _))) (ih n hn)

lemma pp_period {p e a0 m h : ℕ} {lam : ℤ} (hp : p.Prime) (he : 0 < e) {g c : ℤ[X]}
    (hz : ∀ f, J p 1 (aeval D (X ^ (h + 1) - C lam * X) f))
    (hy : X ^ a0 * (X ^ m - 1) = (X ^ (h + 1) - C lam * X) * g + C (p : ℤ) * c) :
    EvPer (p ^ e) (m * p ^ (2 * e - 2)) := by
  set y : ℤ[X] := X ^ a0 * (X ^ m - 1)
  have hy_step : ∀ {k f}, J p k f → J p (k + 1) (aeval D y f) := fun {k f} hf => by
    rw [show y = _ from hy]
    simp only [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, aeval_C,
      Module.algebraMap_end_apply, smul_eq_C_mul]
    exact J_add (aeval_z_J hz (J_aeval_DL g hf))
      (J_anti (by omega : k + 1 ≤ k + 2) (J_C (m := k + 1) (J_aeval_DL c hf)))
  have hy_pow : ∀ j f, J p j (aeval D (y ^ j) f) := fun j => by
    induction j with
    | zero => intro _; exact J.top _
    | succ j ih => intro f; rw [pow_succ', map_mul, Module.End.mul_apply]; exact hy_step (ih f)
  set K := p ^ (2 * e - 2)
  refine ⟨a0 * K, fun n hn => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hmem : J p (2 * e - 1) (aeval D (X ^ (a0 * K) * (X ^ (m * K) - 1) : ℤ[X]) ((D ^ d) X)) := by
    have hbin : (X ^ (m * K) - 1 : ℤ[X]) =
        ∑ j ∈ Finset.range K, (X ^ m - 1) ^ (j + 1) * ((K.choose (j + 1) : ℕ) : ℤ[X]) := by
      have h1 := (add_pow (X ^ m - 1 : ℤ[X]) 1 K).symm
      rw [sub_add_cancel, ← pow_mul, Finset.sum_range_succ'] at h1
      simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one] at h1
      rw [← h1]; ring
    rw [hbin, Finset.mul_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_induction _ (J p (2 * e - 1)) (fun _ _ => J_add) (J_zero _) fun j hj => ?_
    have hjn : j + 1 ≤ K := Finset.mem_range.1 hj
    by_cases hc : K.choose (j + 1) = 0
    · simpa [hc] using J_zero _
    · set v := (K.choose (j + 1)).factorization p
      obtain ⟨q, hq⟩ := Nat.ordProj_dvd (K.choose (j + 1)) p
      have hbound : 2 * e - 1 ≤ 2 * v + (j + 1) := by
        by_cases he1 : e = 1
        · omega
        · have hK : K = (K - 1) + 1 := by have := pow_pos hp.pos (2 * e - 2); omega
          have h1 : K ∣ K.choose (j + 1) * (j + 1) := by
            rw [hK, ← Nat.add_one_mul_choose_eq, ← hK]; exact dvd_mul_right _ _
          have h2 := (hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hc (Nat.succ_ne_zero j))).1 h1
          rw [Nat.factorization_mul hc (Nat.succ_ne_zero j), Finsupp.coe_add, Pi.add_apply] at h2
          set w := (j + 1).factorization p
          have hw : 2 * w ≤ j + 1 :=
            le_trans (by cases w with | zero => simp | succ w => rw [pow_succ]; have := Nat.lt_two_pow_self (n := w); omega)
              (le_trans (Nat.pow_le_pow_left hp.two_le w)
                (Nat.le_of_dvd (Nat.succ_pos j) (Nat.ordProj_dvd (j + 1) p)))
          omega
      have hterm : (X : ℤ[X]) ^ (a0 * K) * ((X ^ m - 1) ^ (j + 1) * ((K.choose (j + 1) : ℕ) : ℤ[X])) =
          C ((p : ℤ) ^ v) * C (q : ℤ) * X ^ (a0 * (K - (j + 1))) * y ^ (j + 1) := by
        rw [show a0 * K = a0 * (j + 1) + a0 * (K - (j + 1)) by rw [← Nat.mul_add]; congr 1; omega,
          hq, Nat.cast_mul, Nat.cast_pow]
        simp only [y, mul_pow, ← pow_mul, pow_add, map_pow, map_natCast]; ring
      rw [hterm]
      simp only [map_mul, Module.End.mul_apply, aeval_C, Module.algebraMap_end_apply, smul_eq_C_mul]
      exact J_anti hbound (J_C_pow (J_mul _ (J_aeval_DL _ (hy_pow (j + 1) _))))
  have heq : D ^ (a0 * K + d + m * K) - D ^ (a0 * K + d) =
      aeval D (X ^ (a0 * K) * (X ^ (m * K) - 1) : ℤ[X]) * D ^ d := by
    rw [map_mul, map_sub, map_pow, map_pow, aeval_X, map_one,
      show a0 * K + d + m * K = a0 * K + m * K + d by omega, pow_add, pow_add, pow_add]
    noncomm_ring
  have hdvd := J_coeff_zero hp.pos hmem
  rw [show (2 * e - 1 + 1) / 2 = e by omega, ← Module.End.mul_apply, ← heq, LinearMap.sub_apply,
    coeff_sub] at hdvd
  exact hdvd

lemma z_dvd (h : ℕ) (lam : ℤ) (j : ℕ) :
    (X ^ (h + 1) - C lam * X : ℤ[X]) ∣ X ^ (h * j + 1) - (C lam) ^ j * X := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨g, hg⟩ := ih
    exact ⟨X ^ h * g + (C lam) ^ j, by
      rw [show h * (j + 1) + 1 = h + (h * j + 1) by ring, pow_add]; linear_combination (X ^ h) * hg⟩

lemma pp_all {p e : ℕ} (hp : p.Prime) (he : 0 < e) : EvPer (p ^ e) ((p ^ e).totient ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  set h := p - 1
  have hh : h + 1 = p := Nat.sub_add_cancel hp.pos
  have htot : (p ^ e).totient ^ 2 = h * h * p ^ (2 * e - 2) := by
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [Nat.totient_prime_pow hp he, show 2 * (e' + 1) - 2 = 2 * e' by omega,
      Nat.add_sub_cancel, Nat.mul_comm 2 e', pow_mul]; ring
  rw [htot]
  set lam : ℤ := ((((DL (ZMod p) ^ p) X).coeff 0).val : ℤ)
  have hz : ∀ f, J p 1 (aeval D (X ^ (h + 1) - C lam * X) f) := fun f => by
    apply J_one_of_map_dvd
    rw [aeval_z h lam, hh]
    simp only [Polynomial.map_sub, Polynomial.map_mul, map_C, map_DL_pow, map_DL]
    rw [show mp p lam = ((DL (ZMod p) ^ p) X).coeff 0 by simp [mp, lam]]
    exact key_mod hp _
  obtain ⟨g, hg⟩ := z_dvd h lam h
  obtain ⟨s, hs⟩ : (p : ℤ) ∣ lam ^ p - lam :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by push_cast; simp [ZMod.pow_card])
  have hs' : (C lam) ^ h * C lam - C lam = C (p : ℤ) * C s := by
    rw [← C_pow, ← C_mul, ← C_sub, ← C_mul, ← hs, ← pow_succ, hh]
  have hy : (X : ℤ[X]) ^ (h + 1) * (X ^ (h * h) - 1) =
      (X ^ (h + 1) - C lam * X) * (X ^ h * g + ((C lam) ^ h - 1)) +
      C (p : ℤ) * (C s * X) := by linear_combination (X ^ h) * hg + X * hs'
  exact pp_period hp he hz hy

lemma all_moduli (k : ℕ) : EvPer k (k.totient ^ 2) := by
  induction k using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he => exact pp_all hp he
  | zero => exact ⟨0, fun _ _ => by simp⟩
  | one => exact ⟨0, fun _ _ => by simp⟩
  | coprime x y _ _ hxy ihx ihy =>
    obtain ⟨N1, h1⟩ := EvPer_mul ihx (y.totient ^ 2)
    obtain ⟨N2, h2⟩ := EvPer_mul ihy (x.totient ^ 2)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    rw [Nat.totient_mul hxy, mul_pow, Nat.cast_mul]
    exact (Nat.isCoprime_iff_coprime.2 hxy).mul_dvd
      (h1 n (le_trans (le_max_left _ _) hn))
      (by rw [mul_comm]; exact h2 n (le_trans (le_max_right _ _) hn))

end OMA.Bala

theorem OMA.solution : type_of% @OMA.S_oeis_a281180.main := by
  refine ⟨OMA.Bala.flow Polynomial.X, ?_, ?_, fun n => OMA.Bala.seq (2 * n - 1), ?_, ?_⟩
  · simp [OMA.Bala.flow]
  · rw [OMA.Bala.flow_deriv, show OMA.Bala.D Polynomial.X = (1 + Polynomial.X ^ 2) ^ 2 by
      simp [OMA.Bala.D, OMA.Bala.DL]]
    simp [pow_two, OMA.Bala.flow_mul, OMA.Bala.flow_add, OMA.Bala.flow_one]
  · intro n _; exact (OMA.Bala.eCoeff_flow Polynomial.X (2 * n - 1)).symm
  · intro k _
    obtain ⟨N, hN⟩ := OMA.Bala.EvPer_mul (OMA.Bala.all_moduli k) 2
    refine ⟨N + 1, by omega, fun n hn => ?_⟩
    have hd := hN (2 * n - 1) (by omega)
    rw [show 2 * n - 1 + k.totient ^ 2 * 2 = 2 * (n + k.totient ^ 2) - 1 by omega] at hd
    exact (Int.modEq_iff_dvd.2 hd).symm
