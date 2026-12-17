import OMAStatements.S_oeis_a281183

namespace OMA.Bala
open Polynomial OMA.S_oeis_a281183

noncomputable def DL (R : Type*) [CommRing R] : R[X] →ₗ[R] R[X] where
  toFun g := (X ^ 2 - 1) * X ^ 6 * derivative (derivative g) + (4 * X ^ 2 - 3) * X ^ 5 * derivative g
  map_add' f g := by simp only [derivative_add, mul_add]; ring
  map_smul' c g := by simp only [derivative_smul, mul_smul_comm, smul_add, RingHom.id_apply]

noncomputable abbrev D : ℤ[X] →ₗ[ℤ] ℤ[X] := DL ℤ
noncomputable abbrev π (p : ℕ) : ℤ[X] := X ^ p - 1
abbrev mp (p : ℕ) := Int.castRingHom (ZMod p)

lemma DL_X_pow (k : ℕ) :
    D (X ^ k) = C ((k : ℤ) * (k + 3)) * X ^ (k + 6) - C ((k : ℤ) * (k + 2)) * X ^ (k + 4) := by
  match k with
  | 0 => simp [D, DL]
  | 1 => simp [D, DL]; ring
  | m + 2 =>
    change (X ^ 2 - 1) * X ^ 6 * derivative (derivative (X ^ (m + 2) : ℤ[X])) +
      (4 * X ^ 2 - 3) * X ^ 5 * derivative (X ^ (m + 2)) = _
    have hsub : m + 2 - 1 = m + 1 := rfl
    rw [derivative_X_pow, hsub, derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel]
    simp only [Nat.cast_add, Nat.cast_ofNat, map_add, map_mul, map_natCast, map_ofNat]; ring

lemma A_eq_eval (n k : ℕ) : A n k = ((D ^ n) (X ^ k)).eval 1 := by
  induction n generalizing k with
  | zero => simp [A]
  | succ n ih =>
    rw [A, pow_succ, Module.End.mul_apply, DL_X_pow, map_sub, ← smul_eq_C_mul, ← smul_eq_C_mul,
      map_smul, map_smul]
    simp [ih]

lemma map_DL (p : ℕ) (g : ℤ[X]) : (D g).map (mp p) = DL (ZMod p) (g.map (mp p)) := by
  simp [D, DL, Polynomial.derivative_map]

lemma map_DL_pow (p n : ℕ) (g : ℤ[X]) :
    ((D ^ n) g).map (mp p) = (DL (ZMod p) ^ n) (g.map (mp p)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, map_DL, ih]

section Quad
open QuadraticAlgebra
variable (p : ℕ)

abbrev BB : Type := QuadraticAlgebra (ZMod p)[X] (X ^ 2 - 1) 0

noncomputable def Dq : BB p →ₗ[ZMod p] BB p where
  toFun x := ⟨derivative x.im * (X ^ 2 - 1) * X ^ 3 + x.im * X ^ 4, derivative x.re * X ^ 3⟩
  map_add' x y := by ext1 <;> simp [derivative_add] <;> ring
  map_smul' c x := by ext1 <;> simp

lemma Dq_re (x : BB p) : (Dq p x).re = derivative x.im * (X ^ 2 - 1) * X ^ 3 + x.im * X ^ 4 := rfl
lemma Dq_im (x : BB p) : (Dq p x).im = derivative x.re * X ^ 3 := rfl

lemma Dq_mul (x y : BB p) : Dq p (x * y) = Dq p x * y + x * Dq p y := by
  ext1 <;> simp [Dq_re, Dq_im, derivative_add, derivative_mul] <;> ring

lemma leibniz_pow (n : ℕ) (x y : BB p) :
    (Dq p ^ n) (x * y) =
      ∑ k ∈ Finset.range (n + 1), n.choose k • ((Dq p ^ (n - k)) x * (Dq p ^ k) y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (Dq p), Module.End.mul_apply, ih, map_sum]
    simp_rw [map_nsmul, Dq_mul, ← Module.End.mul_apply, ← pow_succ' (Dq p), smul_add,
      Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' _ n, Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.choose_zero_right, one_smul, Nat.sub_zero, Nat.choose_succ_succ,
      Nat.succ_sub_succ, add_smul, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun k => n.choose (k + 1) • _) n]
    simp only [Nat.choose_succ_self, zero_smul, add_zero]
    rw [Finset.sum_congr rfl fun k hk => by
      rw [show n - (k + 1) + 1 = n - k by have := Finset.mem_range.mp hk; omega]]
    abel

lemma E_inj (E : BB p →ₗ[ZMod p] BB p) (hE : ∀ x y, E (x * y) = E x * y + x * E y)
    (g : (ZMod p)[X]) : E ⟨g, 0⟩ = ⟨derivative g, 0⟩ * E ⟨X, 0⟩ := by
  have h1 : E 1 = 0 := by have h := hE 1 1; rw [mul_one, mul_one, one_mul] at h; exact left_eq_add.mp h
  induction g using Polynomial.induction_on with
  | C a =>
    rw [show (⟨C a, 0⟩ : BB p) = a • 1 by ext1 <;> simp [smul_eq_C_mul, re_one, im_one],
      map_smul, h1, smul_zero, derivative_C]
    ext1 <;> simp
  | add f g hf hg =>
    rw [show (⟨f + g, 0⟩ : BB p) = ⟨f, 0⟩ + ⟨g, 0⟩ by ext1 <;> simp,
      map_add, hf, hg, derivative_add]
    ext1 <;> simp <;> ring
  | monomial n a ih =>
    rw [show (⟨C a * X ^ (n + 1), 0⟩ : BB p) = ⟨C a * X ^ n, 0⟩ * ⟨X, 0⟩ by
        ext1 <;> simp [pow_succ, mul_assoc],
      hE, ih, pow_succ X n, ← mul_assoc]
    ext1 <;> simp [derivative_mul] <;> ring

lemma Dq_parity (n : ℕ) (x : BB p) :
    (x.im = 0 → ((Dq p ^ (2 * n + 1)) x).re = 0) ∧
    (x.re = 0 → ((Dq p ^ (2 * n + 1)) x).im = 0) := by
  induction n with
  | zero => exact ⟨fun h => by simp [Dq_re, h], fun h => by simp [Dq_im, h]⟩
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring,
      pow_succ' (Dq p), pow_succ' (Dq p), Module.End.mul_apply, Module.End.mul_apply]
    exact ⟨fun h => by simp [Dq_re, Dq_im, ih.1 h], fun h => by simp [Dq_re, Dq_im, ih.2 h]⟩

lemma Dq_pow_inj (n : ℕ) (g : (ZMod p)[X]) :
    (Dq p ^ (2 * n)) ⟨g, 0⟩ = ⟨(DL (ZMod p) ^ n) g, 0⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, pow_succ' (Dq p), pow_succ' (Dq p),
      Module.End.mul_apply, Module.End.mul_apply, ih, pow_succ' (DL (ZMod p)),
      Module.End.mul_apply]
    ext1
    · simp only [Dq_re, Dq_im, DL, LinearMap.coe_mk, AddHom.coe_mk, derivative_mul]
      rw [derivative_X_pow 3, map_natCast]; norm_num; ring
    · simp [Dq_re, Dq_im]

noncomputable def alpha : (ZMod p)[X] := ((Dq p ^ p) ⟨0, 1⟩).re
noncomputable def beta : (ZMod p)[X] := ((Dq p ^ p) ⟨X, 0⟩).im

variable {p}

lemma Ep_mul (hp : p.Prime) (x y : BB p) :
    (Dq p ^ p) (x * y) = (Dq p ^ p) x * y + x * (Dq p ^ p) y := by
  have hp0 : ((p : ℕ) : BB p) = 0 := by ext1 <;> simp
  rw [leibniz_pow, Finset.sum_eq_add_of_mem 0 p (Finset.mem_range.2 (Nat.succ_pos p))
      (Finset.mem_range.2 (Nat.lt_succ_self p)) hp.pos.ne]
  · simp
  · intro c hc hc2
    obtain ⟨d, hd⟩ := hp.dvd_choose_self hc2.1 (by have := Finset.mem_range.1 hc; omega)
    rw [nsmul_eq_mul, hd, Nat.cast_mul, hp0, zero_mul, zero_mul]

lemma Ep_T {h : ℕ} (hodd : p = 2 * h + 1) : (Dq p ^ p) ⟨0, 1⟩ = ⟨alpha p, 0⟩ :=
  QuadraticAlgebra.ext rfl (hodd ▸ (Dq_parity p h ⟨0, 1⟩).2 rfl)

lemma Ep_inj (hp : p.Prime) {h : ℕ} (hodd : p = 2 * h + 1) (g : (ZMod p)[X]) :
    (Dq p ^ p) ⟨g, 0⟩ = ⟨0, derivative g * beta p⟩ := by
  rw [E_inj p _ (Ep_mul hp),
    show (Dq p ^ p) ⟨X, 0⟩ = ⟨0, beta p⟩ from
      QuadraticAlgebra.ext (hodd ▸ (Dq_parity p h ⟨X, 0⟩).1 rfl) rfl]
  ext1 <;> simp

lemma alpha_eq (hp : p.Prime) {h : ℕ} (hodd : p = 2 * h + 1) : alpha p = X * beta p := by
  have := Fact.mk hp
  have h1 := Ep_mul hp ⟨0, 1⟩ ⟨0, 1⟩
  rw [show (⟨0, 1⟩ : BB p) * ⟨0, 1⟩ = ⟨X ^ 2 - 1, 0⟩ by ext1 <;> simp,
    Ep_inj hp hodd, Ep_T hodd] at h1
  have h2 := congrArg im h1; simp at h2
  have h2nz : (2 : (ZMod p)[X]) ≠ 0 := by
    rw [← map_ofNat C 2, Ne, C_eq_zero, ← Nat.cast_two, ZMod.natCast_eq_zero_iff]
    intro hd; have := Nat.le_of_dvd two_pos hd; have := hp.two_le; omega
  exact mul_left_cancel₀ h2nz (by linear_combination -h2)

lemma alpha_coeff (hp : p.Prime) {h : ℕ} (hodd : p = 2 * h + 1) (i : ℕ)
    (hi : (alpha p).coeff i ≠ 0) : (i : ZMod p) = 4 := by
  have := Fact.mk hp
  have h1 : (Dq p ^ p) (Dq p ⟨0, 1⟩) = Dq p ((Dq p ^ p) ⟨0, 1⟩) := by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ, ← pow_succ']
  rw [show Dq p ⟨0, 1⟩ = ⟨X ^ 4, 0⟩ by ext1 <;> simp [Dq_re, Dq_im],
    Ep_inj hp hodd, Ep_T hodd] at h1
  have h2 := congrArg im h1
  simp only [Dq_im, derivative_X_pow, map_natCast] at h2; norm_num at h2
  have hder : X * derivative (alpha p) = 4 * alpha p :=
    mul_left_cancel₀ (pow_ne_zero 3 X_ne_zero) (by
      have ha := alpha_eq hp hodd
      linear_combination (-X : (ZMod p)[X]) * h2 - 4 * X ^ 3 * ha)
  have hc := congrArg (coeff · i) hder
  have h3 : (alpha p).coeff i * ((i : ZMod p) - 4) = 0 := by
    cases i with
    | zero => simp only [coeff_X_mul_zero, coeff_ofNat_mul] at hc; linear_combination hc
    | succ j => simp only [coeff_X_mul, coeff_derivative, coeff_ofNat_mul] at hc; push_cast; linear_combination hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hi)

lemma key_odd_mod (hp : p.Prime) {h : ℕ} (hodd : p = 2 * h + 1) (g : (ZMod p)[X]) :
    (X ^ p - 1 : (ZMod p)[X]) ∣
      (DL (ZMod p) ^ (h + 1)) g - C ((alpha p).eval 1) * DL (ZMod p) g := by
  set α := alpha p; set L := DL (ZMod p)
  have hkey : X ^ 4 * (L ^ (h + 1)) g = α * L g := by
    have h1 : (Dq p ^ (2 * (h + 1))) ⟨g, 0⟩ = (Dq p ^ p) (Dq p ⟨g, 0⟩) := by
      rw [show 2 * (h + 1) = p + 1 by omega, pow_succ (Dq p), Module.End.mul_apply]
    rw [Dq_pow_inj, show Dq p ⟨g, 0⟩ = ⟨0, 1⟩ * ⟨derivative g * X ^ 3, 0⟩ by
        ext1 <;> simp [Dq_re, Dq_im],
      Ep_mul hp, Ep_inj hp hodd, Ep_T hodd] at h1
    have h2 := congrArg re h1; simp only [re_add, re_mul, mul_one, mul_zero, add_zero, zero_add] at h2
    rw [h2, show α = X * beta p from alpha_eq hp hodd, alpha_eq hp hodd]
    simp only [L, DL, LinearMap.coe_mk, AddHom.coe_mk, derivative_mul]
    rw [derivative_X_pow 3, map_natCast]; norm_num; ring
  have hdiv : (X ^ p - 1 : (ZMod p)[X]) ∣ α - C (α.eval 1) * X ^ 4 := by
    have hd : ∀ a b, a ≤ b → p ∣ b - a → (X ^ p - 1 : (ZMod p)[X]) ∣ X ^ b - X ^ a := by
      rintro a b hab ⟨q, hq⟩
      rw [show b = a + p * q by omega, pow_add, pow_mul,
        show (X : (ZMod p)[X]) ^ a * (X ^ p) ^ q - X ^ a = X ^ a * ((X ^ p) ^ q - 1 ^ q) by ring]
      exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow (X ^ p : (ZMod p)[X]) 1 q) _
    conv_rhs => arg 1; rw [α.as_sum_support_C_mul_X_pow]
    conv_rhs => arg 2; rw [eval_eq_sum, sum_def, map_sum, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i hi => ?_
    rw [one_pow, mul_one, ← mul_sub]
    refine dvd_mul_of_dvd_right ?_ _
    have hmod : i ≡ 4 [MOD p] := (ZMod.natCast_eq_natCast_iff i 4 p).1
      (by simpa using alpha_coeff hp hodd i (mem_support_iff.mp hi))
    rcases le_total 4 i with h4 | h4
    · exact hd 4 i h4 ((Nat.modEq_iff_dvd' h4).1 hmod.symm)
    · exact dvd_neg.mp (by simpa using hd i 4 h4 ((Nat.modEq_iff_dvd' h4).1 hmod))
  have hcop1 : IsCoprime (X ^ p - 1 : (ZMod p)[X]) X :=
    ⟨-1, X ^ (p - 1), by rw [← pow_succ, Nat.sub_add_cancel hp.pos]; ring⟩
  exact hcop1.pow_right.dvd_of_dvd_mul_left (by
    rw [show X ^ 4 * ((L ^ (h + 1)) g - C (α.eval 1) * L g) = (α - C (α.eval 1) * X ^ 4) * L g by
      linear_combination hkey]
    exact dvd_mul_of_dvd_left hdiv _)

end Quad

lemma key_two_mod (g : (ZMod 2)[X]) :
    (X ^ 2 - 1 : (ZMod 2)[X]) ∣ (DL (ZMod 2) ^ 2) g - DL (ZMod 2) g := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 by decide, map_zero]
  have hdd : ∀ f : (ZMod 2)[X], derivative (derivative f) = 0 := fun f => by
    ext n; rw [coeff_derivative, coeff_derivative, coeff_zero]
    have h0 : ((n + 1 : ℕ) : ZMod 2) * ((n + 1 + 1 : ℕ) : ZMod 2) = 0 := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]; exact (Nat.even_mul_succ_self (n + 1)).two_dvd
    push_cast at h0 ⊢; linear_combination f.coeff (n + 1 + 1) * h0
  have hDL : ∀ f : (ZMod 2)[X], DL (ZMod 2) f = derivative f * X ^ 5 := fun f => by
    change (X ^ 2 - 1) * X ^ 6 * derivative (derivative f) +
      (4 * X ^ 2 - 3) * X ^ 5 * derivative f = _
    rw [hdd]; linear_combination (derivative f * (2 * X ^ 7 - 2 * X ^ 5)) * h2
  have h5 : derivative (X ^ 5 : (ZMod 2)[X]) = X ^ 4 := by
    rw [derivative_X_pow, show ((5 : ℕ) : ZMod 2) = 1 by decide]; simp
  rw [pow_two (DL (ZMod 2)), Module.End.mul_apply, hDL, hDL, derivative_mul, hdd, zero_mul,
    zero_add, h5]
  exact ⟨(X ^ 2 + 1) * derivative g * X ^ 5, by ring⟩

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

lemma J_eval_one {p : ℕ} : ∀ {m f}, J p m f → (p : ℤ) ^ ((m + 1) / 2) ∣ f.eval 1
  | _, _, J.top _ => by simp
  | m + 1, _, J.mk hu _ => by
    rw [eval_add, eval_mul, eval_C, eval_mul, eval_sub, eval_pow, eval_X, eval_one, one_pow,
      sub_self, zero_mul, add_zero, show (m + 1 + 1) / 2 = (m - 1 + 1) / 2 + 1 by omega, pow_succ']
    exact mul_dvd_mul_left _ (J_eval_one hu)

lemma J_one_of_map_dvd {p : ℕ} {f : ℤ[X]} (h : (X ^ p - 1 : (ZMod p)[X]) ∣ f.map (mp p)) :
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

lemma J_DL {p m : ℕ} {f : ℤ[X]} (hf : J p m f) : J p m (D f) :=
  J_add (J_mul _ (J_der (J_der hf))) (J_mul _ (J_der hf))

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
  have hd1 : derivative (π p * f) = π p * derivative f + C (p : ℤ) * (X ^ (p - 1) * f) := by
    rw [derivative_mul, der_pi]; ring
  have hd2 : derivative (derivative (π p * f)) = π p * derivative (derivative f) +
      C (p : ℤ) * (X ^ (p - 1) * derivative f + derivative (X ^ (p - 1) * f)) := by
    rw [hd1, derivative_add, derivative_mul, der_pi, derivative_C_mul]; ring
  convert J_C (m := m + 1) (J_add (J_mul ((X ^ 2 - 1) * X ^ 6)
    (J_add (J_mul (X ^ (p - 1)) (J_der hf)) (J_der (J_mul (X ^ (p - 1)) hf))))
    (J_mul ((4 * X ^ 2 - 3) * X ^ 5) (J_mul (X ^ (p - 1)) hf))) using 1
  change (X ^ 2 - 1) * X ^ 6 * derivative (derivative (π p * f)) +
    (4 * X ^ 2 - 3) * X ^ 5 * derivative (π p * f) -
    π p * ((X ^ 2 - 1) * X ^ 6 * derivative (derivative f) +
      (4 * X ^ 2 - 3) * X ^ 5 * derivative f) = _
  rw [hd2, hd1]; ring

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

def EvPer (k M : ℕ) : Prop := ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (k : ℤ) ∣ a (n + M) - a n

lemma EvPer_mul {k M : ℕ} (h : EvPer k M) (c : ℕ) : EvPer k (M * c) := by
  obtain ⟨N, hN⟩ := h; refine ⟨N, ?_⟩
  induction c with
  | zero => intro n _; simp
  | succ c ih =>
    intro n hn
    rw [show a (n + M * (c + 1)) - a n =
        (a (n + M * c + M) - a (n + M * c)) + (a (n + M * c) - a n) by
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
  have hmem : J p (2 * e - 1) (aeval D (X ^ (a0 * K) * (X ^ (m * K) - 1) : ℤ[X]) ((D ^ d) (X ^ 2))) := by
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
  have hdvd := J_eval_one hmem
  rw [show (2 * e - 1 + 1) / 2 = e by omega, ← Module.End.mul_apply, ← heq, LinearMap.sub_apply,
    eval_sub, ← A_eq_eval, ← A_eq_eval] at hdvd
  simpa [a] using hdvd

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
  have htot : (p ^ e).totient ^ 2 = (p - 1) ^ 2 * p ^ (2 * e - 2) := by
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [Nat.totient_prime_pow hp he, show 2 * (e' + 1) - 2 = 2 * e' by omega,
      Nat.add_sub_cancel, Nat.mul_comm 2 e', pow_mul]; ring
  rw [htot]
  by_cases hp2 : p = 2
  · subst hp2
    have hz : ∀ f, J 2 1 (aeval D (X ^ (1 + 1) - C (1 : ℤ) * X) f) := fun f =>
      J_one_of_map_dvd (by rw [aeval_z 1 (1 : ℤ)]; simpa [map_DL_pow, map_DL] using key_two_mod _)
    simpa using pp_period hp he hz
      (show (X : ℤ[X]) ^ 1 * (X ^ 1 - 1) = (X ^ (1 + 1) - C (1 : ℤ) * X) * 1 + C ((2 : ℕ) : ℤ) * 0 by
        simp; ring)
  · obtain ⟨h, hh⟩ := hp.odd_of_ne_two hp2
    set lam : ℤ := (((alpha p).eval 1).val : ℤ)
    have hz : ∀ f, J p 1 (aeval D (X ^ (h + 1) - C lam * X) f) := fun f => by
      apply J_one_of_map_dvd
      rw [aeval_z h lam]
      simp only [Polynomial.map_sub, Polynomial.map_mul, map_C, map_DL_pow, map_DL]
      rw [show mp p lam = (alpha p).eval 1 by simp [mp, lam]]; exact key_odd_mod hp hh _
    obtain ⟨g, hg⟩ := z_dvd h lam (2 * h)
    obtain ⟨s, hs⟩ : (p : ℤ) ∣ lam ^ p - lam :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by push_cast; simp [ZMod.pow_card])
    have hs' : (C lam) ^ (2 * h) * C lam - C lam = C (p : ℤ) * C s := by
      rw [← C_pow, ← C_mul, ← C_sub, ← C_mul, ← hs, hh, pow_succ]
    have hy : (X : ℤ[X]) ^ (h + 1) * (X ^ (h * (2 * h)) - 1) =
        (X ^ (h + 1) - C lam * X) * (X ^ h * g + ((C lam) ^ (2 * h) - 1)) +
        C (p : ℤ) * (C s * X) := by linear_combination (X ^ h) * hg + X * hs'
    rw [show (p - 1) ^ 2 * p ^ (2 * e - 2) = h * (2 * h) * p ^ (2 * e - 2) * 2 by
      rw [show p - 1 = 2 * h by omega]; ring]
    exact EvPer_mul (pp_period hp he hz hy) 2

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

theorem OMA.solution : type_of% @OMA.S_oeis_a281183.main := fun k _ => by
  obtain ⟨N, hN⟩ := OMA.Bala.all_moduli k
  exact ⟨N, fun n hn => (Int.modEq_iff_dvd.2 (hN n hn)).symm⟩
