import OMAStatements.S_mo_383589

open scoped Polynomial

open Polynomial in
private theorem bezout {f g : ℂ[X]} (hf : 0 < f.natDegree) (hc : IsCoprime f g)
    {n : ℕ} (hn : f.natDegree + g.natDegree ≤ n) (w : ℂ[X]) (hw : w.natDegree ≤ n) :
    ∃ a b : ℂ[X], w = f * a + g * b ∧
      a.natDegree + f.natDegree ≤ n ∧ b.natDegree + g.natDegree ≤ n := by
  obtain ⟨u, v, huv⟩ := hc
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  let a := w * u + g * (w * v / f); let b := w * v % f
  have hb : b.natDegree < f.natDegree := natDegree_mod_lt (w * v) hf.ne'
  have hab : w = f * a + g * b := by
    dsimp [a, b]; linear_combination -w * huv - g * EuclideanDomain.mod_add_div (w * v) f
  refine ⟨a, b, hab, ?_, by omega⟩
  by_cases ha : a = 0
  · simp [ha]; omega
  have h : (f * a).natDegree ≤ n := by
    rw [show f * a = w - g * b by linear_combination -hab]
    exact (natDegree_sub_le _ _).trans (max_le hw (natDegree_mul_le.trans (by omega)))
  rw [natDegree_mul hf0 ha] at h; omega

open OMA.S_mo_383589 MvPolynomial Module
open Ideal.Quotient (mk mk_surjective eq_zero_iff_mem)
open LinearMap (ker mem_ker ker_eq_bot range_eq_top finrank_range_of_inj)
open Submodule (finrank_mono map_mono mem_bot)

private abbrev AP := AffinePoint
private abbrev SP := SpacePolynomial
private noncomputable abbrev vI (S : Set AP) := vanishingIdeal ℂ S
private noncomputable abbrev hF := hilbertFunction
private noncomputable abbrev rTD (ι : Type*) (n : ℕ) := restrictTotalDegree ι ℂ n

private theorem mem_rTD {ι n} {p : MvPolynomial ι ℂ} : p ∈ rTD ι n ↔ p.totalDegree ≤ n :=
  mem_restrictTotalDegree _ _ _

private theorem mVI {S : Set AP} {p : SP} : p ∈ vI S ↔ ∀ x ∈ S, eval x p = 0 :=
  mem_vanishingIdeal_iff

private theorem vIA {A B : Set AP} (h : A ⊆ B) : vI B ≤ vI A := vanishingIdeal_anti_mono h

private noncomputable def bQ (I : Ideal SP) (n : ℕ) : Submodule ℂ (SP ⧸ I) :=
  (rTD (Fin 3) n).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap

private instance (I : Ideal SP) (n : ℕ) : Module.Finite ℂ (bQ I n) := by unfold bQ; infer_instance

private theorem aff_lo (h : ℕ → ℕ) (D K : ℕ) (b : ℤ)
    (he : ∃ N, ∀ n ≥ N, (h n : ℤ) = D * n + b)
    (hc : ∀ n ≥ K, (h (n + 2) : ℤ) + h n ≤ 2 * h (n + 1)) : -(D : ℤ) * K ≤ b := by
  obtain ⟨N, hN⟩ := he
  have h1 (n : ℕ) (hn : K ≤ n) (i : ℕ) : (h (n + i + 1) : ℤ) - h (n + i) ≤ h (n + 1) - h n := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := hc (n + i) (by omega)
      rw [show n + (i + 1) + 1 = n + i + 2 by omega, show n + (i + 1) = n + i + 1 by omega]; omega
  have h2 (i : ℕ) : (D : ℤ) * i ≤ h (K + i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h3 := h1 (K + i) (by omega) N
      rw [hN (K + i + N + 1) (by omega), hN (K + i + N) (by omega)] at h3
      rw [show K + (i + 1) = K + i + 1 by omega]; push_cast at h3 ⊢; linarith
  have := h2 N; rw [hN (K + N) (by omega)] at this; push_cast at this; linarith

private theorem sdeg {ι κ : Type*} (v : ι → MvPolynomial κ ℂ)
    (hv : ∀ i, (v i).totalDegree ≤ 1) (p : MvPolynomial ι ℂ) :
    (aeval v p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun d hd => ?_
  rw [aeval_monomial]
  have hp : (∏ i ∈ d.support, v i ^ d i).totalDegree ≤ d.sum fun _ e => e :=
    (totalDegree_finsetProd _ _).trans <| Finset.sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hv i))
  exact (totalDegree_mul _ _).trans
    (by simpa [algebraMap_eq, Finsupp.prod] using hp.trans (le_totalDegree hd))

private theorem ldiv {n : ℕ} (i : Fin 3) (v : Fin 3 → SP) (hv : ∀ j ≠ i, v j = X j)
    (hd : ∀ j, (v j).totalDegree ≤ 1) (hl : (X i - v i).totalDegree = 1)
    (P : SP) (hP : P.totalDegree ≤ n + 1) :
    ∃ q, q.totalDegree ≤ n ∧ P - aeval v P = (X i - v i) * q := by
  have hdvd : X i - v i ∣ P - aeval v P := by
    clear hP; induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      rw [map_add, show p + q - (aeval v p + aeval v q) = (p - aeval v p) + (q - aeval v q) by ring]
      exact dvd_add hp hq
    | mul_X p j hp =>
      rw [map_mul, aeval_X, show p * X j - aeval v p * v j =
        (p - aeval v p) * X j + aeval v p * (X j - v j) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hp _)
        (dvd_mul_of_dvd_right (if h : j = i then h ▸ dvd_rfl else by rw [hv j h, sub_self]; exact dvd_zero _) _)
  obtain ⟨q, hq⟩ := hdvd; refine ⟨q, ?_, hq⟩
  by_cases h0 : q = 0
  · simp [h0]
  have h1 := (totalDegree_sub P (aeval v P)).trans (max_le hP ((sdeg v hd P).trans hP))
  rw [hq, totalDegree_mul_of_isDomain (fun h => by rw [h, totalDegree_zero] at hl; omega) h0, hl] at h1; omega

private theorem ltop (v u : AP) (P : SP) :
    let w : Fin 3 → ℂ[X] := fun i => Polynomial.C (v i) * Polynomial.X + Polynomial.C (u i)
    (aeval w P).natDegree ≤ P.totalDegree ∧
      (aeval w P).coeff P.totalDegree = eval v (homogeneousComponent P.totalDegree P) := by
  classical
  intro w
  have hlin (i : Fin 3) (k : ℕ) : (w i ^ k).natDegree ≤ k ∧ (w i ^ k).coeff k = v i ^ k := by
    have hd : (w i).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))
    exact ⟨by simpa using Polynomial.natDegree_pow_le_of_le k hd,
      by simpa [w, Polynomial.coeff_add, Polynomial.coeff_C] using Polynomial.coeff_pow_of_natDegree_le (m := k) hd⟩
  have hmon (d : Fin 3 →₀ ℕ) (c : ℂ) :
      (aeval w (monomial d c)).natDegree ≤ d.degree ∧
      (aeval w (monomial d c)).coeff d.degree = eval v (monomial d c) := by
    have fp {R : Type} [CommMonoid R] (f : Fin 3 → R) :
        d.prod (fun i e => f i ^ e) = f 0 ^ d 0 * f 1 ^ d 1 * f 2 ^ d 2 := by
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _), Fin.prod_univ_three]
    rw [aeval_monomial, Polynomial.algebraMap_apply, eval_monomial, fp w, fp v]
    obtain ⟨d0, c0⟩ := hlin 0 (d 0); obtain ⟨d1, c1⟩ := hlin 1 (d 1); obtain ⟨d2, c2⟩ := hlin 2 (d 2)
    have h01 := Polynomial.natDegree_mul_le_of_le d0 d1
    have hs : d 0 + d 1 + d 2 = d.degree := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
    refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans (hs ▸ Polynomial.natDegree_mul_le_of_le h01 d2), ?_⟩
    rw [Polynomial.coeff_C_mul, ← hs, Polynomial.coeff_mul_add_eq_of_natDegree_le h01 d2,
      Polynomial.coeff_mul_add_eq_of_natDegree_le d0 d1, c0, c1, c2, Algebra.algebraMap_self_apply]
  refine ⟨?_, ?_⟩
  · conv_lhs => arg 1; rw [P.as_sum, map_sum]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => (hmon d _).1.trans (le_totalDegree hd)
  · conv_lhs => arg 1; rw [P.as_sum, map_sum]
    rw [Polynomial.finsetSum_coeff, homogeneousComponent_apply, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨h1, h2⟩ := hmon d (coeff d P)
    by_cases he : d.degree = P.totalDegree
    · simpa [he] using h2
    · rw [if_neg he]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (h1.trans_lt (lt_of_le_of_ne (le_totalDegree hd) he))

private theorem prel {V : Set AP} {D : ℕ} {b : ℤ}
    (hV : ∃ N, ∀ n ≥ N, (hF V n : ℤ) = D * n + b)
    (W : Fin 2 → SP) (hW : ∀ i, (W i).totalDegree ≤ 1) :
    ∃ R : MvPolynomial (Fin 2) ℂ, R ≠ 0 ∧ aeval W R ∈ vI V := by
  classical
  obtain ⟨N, hN⟩ := hV
  set k := N + 2 * D + b.natAbs + 1; let I := vI V; let M := rTD (Fin 2) (2 * k)
  let emb : M →ₗ[ℂ] SP ⧸ I := ((Ideal.Quotient.mkₐ ℂ I).comp (aeval W)).toLinearMap.comp M.subtype
  have hrng : LinearMap.range emb ≤ bQ I (2 * k) := by
    rintro _ ⟨r, rfl⟩; exact ⟨aeval W r.1, mem_rTD.mpr ((sdeg W hW r.1).trans (mem_rTD.mp r.2)), rfl⟩
  let e (p : Fin (k + 1) × Fin (k + 1)) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![p.1.1, p.2.1]
  have he : Function.Injective e := fun a b h => Prod.ext
    (Fin.ext <| by simpa [e] using DFunLike.congr_fun h 0)
    (Fin.ext <| by simpa [e] using DFunLike.congr_fun h 1)
  let fam (p : Fin (k + 1) × Fin (k + 1)) : M := ⟨monomial (e p) 1, mem_rTD.mpr (by
    rw [totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    have := p.1.2; have := p.2.2; simp [e]; omega)⟩
  have hli : LinearIndependent ℂ fam :=
    LinearIndependent.of_comp M.subtype ((basisMonomials (Fin 2) ℂ).linearIndependent.comp e he)
  have hpl : (k + 1) ^ 2 ≤ finrank ℂ M := by simpa [Fintype.card_prod, pow_two] using hli.fintype_card_le_finrank
  by_contra! h
  have hinj : Function.Injective emb := by
    rw [← ker_eq_bot, eq_bot_iff]; intro r hr; rw [mem_bot]; apply Subtype.ext; by_contra! hn
    exact h r.1 hn (eq_zero_iff_mem.mp (mem_ker.mp hr))
  have hle : ((k + 1 : ℕ) ^ 2 : ℤ) ≤ hF V (2 * k) :=
    Int.ofNat_le.mpr (hpl.trans ((finrank_range_of_inj hinj).symm.le.trans (finrank_mono hrng)))
  rw [hN (2 * k) (by omega)] at hle; push_cast at hle
  have hk : (k : ℤ) = N + 2 * D + b.natAbs + 1 := by simp [k]
  nlinarith [Int.le_natAbs (a := b), mul_nonneg (show (0 : ℤ) ≤ k by omega) (show (0 : ℤ) ≤ k - 2 * D by omega)]

private theorem neval {ι : Type*} {p : MvPolynomial ι ℂ} (hp : p ≠ 0) :
    ∃ x : ι → ℂ, eval x p ≠ 0 := by
  by_contra! h; exact hp (MvPolynomial.funext (by simpa using h))

private theorem fstep {M : Type*} [AddCommGroup M] [Module ℂ M]
    (A B C : Submodule ℂ M) [Module.Finite ℂ A] [Module.Finite ℂ B]
    (s t : M →ₗ[ℂ] M) (hs : Function.Injective s) (ht : Function.Injective t)
    (hcomm : s.comp t = t.comp s) (hsA : A.map s ≤ B) (htA : A.map t ≤ B)
    (hBC : B.map s ⊔ B.map t = C) : finrank ℂ C + finrank ℂ A ≤ 2 * finrank ℂ B := by
  have hmeq (f : M →ₗ[ℂ] M) (hf : Function.Injective f) (S : Submodule ℂ M) :
      finrank ℂ (S.map f) = finrank ℂ S := by
    rw [← LinearMap.range_domRestrict]; exact finrank_range_of_inj (hf.comp Subtype.val_injective)
  have h1 := finrank_mono (le_inf (by rw [Submodule.map_comp]; exact map_mono htA)
    (by rw [hcomm, Submodule.map_comp]; exact map_mono hsA) : A.map (s.comp t) ≤ B.map s ⊓ B.map t)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (B.map s) (B.map t)
  rw [hmeq (s.comp t) (hs.comp ht)] at h1; rw [hBC, hmeq s hs, hmeq t ht] at h2; omega

private theorem hi_union {U V : Set AP} (hU : (vI U).IsPrime) (hV : (vI V).IsPrime)
    {F G : SP} (hF0 : 0 < F.totalDegree) (hG0 : 0 < G.totalDegree)
    (hZ : U ∪ V = {x | eval x F = 0 ∧ eval x G = 0})
    {D : ℕ} {b : ℤ} (hD : ∃ N, ∀ n ≥ N, (hF (U ∪ V) n : ℤ) = D * n + b) :
    -(D : ℤ) * (F.totalDegree + G.totalDegree : ℕ) ≤ b := by
  classical
  have htop (p : SP) (hp : 0 < p.totalDegree) : homogeneousComponent p.totalDegree p ≠ 0 := by
    obtain ⟨d, hd, hdeg⟩ := Finset.exists_mem_eq_sup p.support
      (support_nonempty.mpr (by rintro rfl; simp at hp)) Finsupp.degree
    intro h; have he : d.degree = p.totalDegree := hdeg.symm
    have hz := congrArg (coeff d) h; rw [coeff_homogeneousComponent, if_pos he, coeff_zero] at hz
    exact mem_support_iff.mp hd hz
  obtain ⟨v0, hv0⟩ := neval
    (mul_ne_zero (mul_ne_zero (htop F hF0) (htop G hG0)) (X_ne_zero (2 : Fin 3)))
  simp only [map_mul, eval_X, mul_ne_zero_iff] at hv0
  obtain ⟨⟨hv0F, hv0G⟩, hv02⟩ := hv0
  let v : AP := (v0 2)⁻¹ • v0
  have hv2 : v 2 = 1 := inv_mul_cancel₀ hv02
  have hsc (P : SP) (hP : eval v0 (homogeneousComponent P.totalDegree P) ≠ 0) :
      eval v (homogeneousComponent P.totalDegree P) ≠ 0 := by
    have : eval v (homogeneousComponent P.totalDegree P) =
        (v0 2)⁻¹ ^ P.totalDegree * eval v0 (homogeneousComponent P.totalDegree P) := by
      rw [homogeneousComponent_apply, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      simp only [eval_monomial, v, Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod_mul]
      rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, show ∑ i ∈ d.support, d i = d.degree from rfl,
        (Finset.mem_filter.mp hd).2]; ring
    rw [this]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hv02)) hP
  have hvF := hsc F hv0F; have hvG := hsc G hv0G
  obtain ⟨x, hx⟩ : U.Nonempty := Set.nonempty_iff_ne_empty.mpr fun e => hU.ne_top (e ▸ vanishingIdeal_empty)
  obtain ⟨y, hy⟩ : V.Nonempty := Set.nonempty_iff_ne_empty.mpr fun e => hV.ne_top (e ▸ vanishingIdeal_empty)
  let W (i : Fin 2) : SP := X i.castSucc - C (v i.castSucc) * X 2
  have hW (i : Fin 2) : (W i).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))
  obtain ⟨R, hR, hRZ⟩ := prel hD W hW
  let l (i : Fin 2) (q : AP) : MvPolynomial (Fin 2) ℂ := X i - C (eval q (W i))
  have hl (i : Fin 2) (q : AP) : l i q ≠ 0 := fun h => by
    simpa [l] using congrArg (eval fun _ => eval q (W i) + 1) h
  obtain ⟨u, hu⟩ := neval (p := R * l 0 x * l 0 y * l 1 x * l 1 y)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hR (hl 0 x)) (hl 0 y)) (hl 1 x)) (hl 1 y))
  simp only [l, map_mul, map_sub, eval_X, eval_C, mul_ne_zero_iff] at hu
  obtain ⟨⟨⟨⟨huR, hux0⟩, huy0⟩, hux1⟩, huy1⟩ := hu
  let u3 : AP := ![u 0, u 1, 0]
  let rL : SP →ₐ[ℂ] ℂ[X] := aeval fun i => Polynomial.C (v i) * Polynomial.X + Polynomial.C (u3 i)
  let lL : ℂ[X] →ₐ[ℂ] SP := Polynomial.aeval (X 2)
  have hdeg (P : SP) (hP : eval v (homogeneousComponent P.totalDegree P) ≠ 0) :
      (rL P).natDegree = P.totalDegree :=
    Polynomial.eq_natDegree_of_le_mem_support (ltop v u3 P).1
      (Polynomial.mem_support_iff.mpr ((ltop v u3 P).2.symm ▸ hP))
  have hfdeg := hdeg F hvF; have hgdeg := hdeg G hvG
  have hc : IsCoprime (rL F) (rL G) := by
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) ℂ]
    intro t; by_contra! h
    let pt : AP := ![u 0 + v 0 * t, u 1 + v 1 * t, t]
    have hev (P : SP) : Polynomial.aeval t (rL P) = eval pt P :=
      DFunLike.congr_fun (show (Polynomial.aeval t).comp rL = aeval pt by
        apply algHom_ext; intro i; fin_cases i <;> simp [rL, pt, u3, hv2] <;> ring) P
    have hz := mVI.mp hRZ pt (by rw [hZ]; exact ⟨hev F ▸ h.1, hev G ▸ h.2⟩)
    have hr : eval pt (aeval W R) = eval u R := DFunLike.congr_fun (show (aeval pt).comp (aeval W) = aeval u by
      apply algHom_ext; intro i; fin_cases i <;> simp [W, pt]) R
    exact huR (hr ▸ hz)
  let c (i : Fin 2) : SP := C (v i.castSucc) * X 2 + C (u i)
  have hcdeg (i : Fin 2) : (c i).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))
  let L (i : Fin 2) : SP := X i.castSucc - c i
  have hLdeg (i : Fin 2) : (L i).totalDegree = 1 := by
    refine le_antisymm ((totalDegree_sub _ _).trans (max_le (by simp) (hcdeg i)))
      (Nat.one_le_iff_ne_zero.mpr fun h0 => ?_)
    have ha := congrArg (eval fun j => if j = i.castSucc then (1 : ℂ) else 0) (totalDegree_eq_zero_iff_eq_C.mp h0)
    fin_cases i <;> simp [L, c] at ha
  let I := vI (U ∪ V)
  let s := LinearMap.mul ℂ (SP ⧸ I) (mk I (L 0)); let t := LinearMap.mul ℂ (SP ⧸ I) (mk I (L 1))
  have hinj (i : Fin 2) (hxi : u i - eval x (W i) ≠ 0) (hyi : u i - eval y (W i) ≠ 0) :
      Function.Injective (LinearMap.mul ℂ (SP ⧸ I) (mk I (L i))) := by
    rw [← ker_eq_bot, eq_bot_iff]; rintro z hz; obtain ⟨p, rfl⟩ := mk_surjective z
    have hp : L i * p ∈ I := by
      rw [mem_ker] at hz; change mk I (L i) * mk I p = 0 at hz; rwa [← map_mul, eq_zero_iff_mem] at hz
    have hnot (S : Set AP) (q : AP) (hq : q ∈ S) (hne : u i - eval q (W i) ≠ 0) : L i ∉ vI S := fun h =>
      hne (by have := mVI.mp h q hq; simp [L, c, W] at this ⊢; linear_combination -this)
    have hu' := (hU.mem_or_mem (vIA Set.subset_union_left hp)).resolve_left (hnot U x hx hxi)
    have hv' := (hV.mem_or_mem (vIA Set.subset_union_right hp)).resolve_left (hnot V y hy hyi)
    exact eq_zero_iff_mem.mpr (mVI.mpr fun q hq => hq.elim (mVI.mp hu' q) (mVI.mp hv' q))
  have hs : Function.Injective s := hinj 0 hux0 huy0
  have ht : Function.Injective t := hinj 1 hux1 huy1
  have hmul (i : Fin 2) (k : ℕ) : (bQ I k).map (LinearMap.mul ℂ _ (mk I (L i))) ≤ bQ I (k + 1) := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨L i * p, mem_rTD.mpr ((totalDegree_mul _ _).trans
      (by have := mem_rTD.mp hp; have := hLdeg i; omega)), map_mul (mk I) (L i) p⟩
  have hlL (r : ℂ[X]) : (lL r).totalDegree ≤ r.natDegree := by
    conv_lhs => rw [← r.sum_monomial_eq, Polynomial.sum, map_sum]
    refine totalDegree_finsetSum_le fun k hk => ?_
    rw [Polynomial.aeval_monomial, algebraMap_eq]
    exact (totalDegree_mul _ _).trans <| by
      simpa using (totalDegree_pow (X (2 : Fin 3) : SP) k).trans
        (by simpa [totalDegree_X] using Polynomial.le_natDegree_of_mem_supp k hk)
  have hLift (p : ℂ[X]) : rL (lL p) = p := by
    rw [← Polynomial.aeval_algHom_apply]; simp [rL, u3, hv2]
  let w (i : Fin 2) (j : Fin 3) : SP := if j = i.castSucc then c i else X j
  have hw (i : Fin 2) (j : Fin 3) : (w i j).totalDegree ≤ 1 := by
    by_cases h : j = i.castSucc <;> simp [w, h, hcdeg]
  have hcomp : (aeval (w 1)).comp (aeval (w 0)) = lL.comp rL := by
    apply algHom_ext; intro i; fin_cases i <;> simp [w, c, lL, rL, u3, hv2]
  have hFV : F ∈ I := mVI.mpr fun p hp => (hZ ▸ hp).1
  have hGV : G ∈ I := mVI.mpr fun p hp => (hZ ▸ hp).2
  apply aff_lo (hF (U ∪ V)) D (F.totalDegree + G.totalDegree) b hD
  intro n hn
  have hBC : (bQ I (n + 1)).map s ⊔ (bQ I (n + 1)).map t = bQ I (n + 2) := by
    refine le_antisymm (sup_le (hmul 0 _) (hmul 1 _)) ?_
    rintro _ ⟨P, hP, rfl⟩
    have hP' := mem_rTD.mp hP
    obtain ⟨a', b', hab, hda, hdb⟩ := bezout (hfdeg.symm ▸ hF0) hc
      (n := n + 2) (by rw [hfdeg, hgdeg]; omega) (rL P) ((ltop v u3 P).1.trans hP')
    let Q := F * lL a' + G * lL b'
    have hQ : Q.totalDegree ≤ n + 2 := by
      have := hlL a'; have := hlL b'
      exact (totalDegree_add _ _).trans (max_le
        ((totalDegree_mul _ _).trans (by rw [hfdeg] at hda; omega))
        ((totalDegree_mul _ _).trans (by rw [hgdeg] at hdb; omega)))
    have hPQ : (P - Q).totalDegree ≤ n + 2 := (totalDegree_sub _ _).trans (max_le hP' hQ)
    have hZero : rL (P - Q) = 0 := by simp only [Q, map_sub, map_add, map_mul, hLift]; exact sub_eq_zero.mpr hab
    obtain ⟨A, hA, hPA⟩ := ldiv 0 (w 0) (by simp +contextual [w]) (hw 0) (by simpa [w, L] using hLdeg 0) (P - Q) hPQ
    obtain ⟨B, hB, hPB⟩ := ldiv 1 (w 1) (by simp +contextual [w]) (hw 1) (by simpa [w, L] using hLdeg 1)
      (aeval (w 0) (P - Q)) ((sdeg (w 0) (hw 0) _).trans hPQ)
    have h0 : aeval (w 1) (aeval (w 0) (P - Q)) = 0 := (DFunLike.congr_fun hcomp (P - Q)).trans (by simp [hZero])
    have hEq : P = L 0 * A + L 1 * B + Q := by
      have h1 : P - Q - aeval (w 0) (P - Q) = L 0 * A := hPA
      have h2 : aeval (w 0) (P - Q) - aeval (w 1) (aeval (w 0) (P - Q)) = L 1 * B := hPB
      linear_combination h1 + h2 + h0
    refine Submodule.mem_sup.mpr ⟨s (mk I A), ⟨_, ⟨A, mem_rTD.mpr hA, rfl⟩, rfl⟩,
      t (mk I B), ⟨_, ⟨B, mem_rTD.mpr hB, rfl⟩, rfl⟩, ?_⟩
    change mk I (L 0) * mk I A + mk I (L 1) * mk I B = mk I P
    rw [hEq, map_add, map_add, map_mul, map_mul,
      eq_zero_iff_mem.mpr (Ideal.add_mem _ (Ideal.mul_mem_right _ _ hFV) (Ideal.mul_mem_right _ _ hGV)), add_zero]
  exact_mod_cast (fstep (bQ I n) (bQ I (n + 1)) (bQ I (n + 2)) s t hs ht
    (LinearMap.ext fun z => mul_left_comm (mk I (L 0)) (mk I (L 1)) z) (hmul 0 n) (hmul 1 n) hBC :
    hF (U ∪ V) (n + 2) + hF (U ∪ V) n ≤ 2 * hF (U ∪ V) (n + 1))

private noncomputable def evV {V : Set AP} (x : V) : (SP ⧸ vI V) →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ _ (aeval (x : AP)) fun _ h => mVI.mp h x x.2

private theorem hi_dbl {V : Set AP} (hV : (vI V).IsPrime) (n : ℕ) (hn : 0 < hF V n) :
    2 * hF V n ≤ hF V (n + n) + 1 := by
  let I := vI V; let : I.IsPrime := hV; let A := bQ I n; let B := bQ I (n + n); let r := finrank ℂ A
  let ev (k : ℕ) (p : Fin k → V) (S : Submodule ℂ (SP ⧸ I)) : S →ₗ[ℂ] (Fin k → ℂ) :=
    LinearMap.pi fun i => (evV (p i)).toLinearMap.comp S.subtype
  have hker (k : ℕ) (p : Fin k → V) (hp : Function.Surjective (ev k p A)) (hk : k < r) :
      ∃ a : A, a.1 ≠ 0 ∧ ∀ i, evV (p i) a.1 = 0 := by
    have hdim := (ev k p A).finrank_range_add_finrank_ker
    rw [range_eq_top.mpr hp, finrank_top, finrank_fin_fun] at hdim
    by_contra! h
    have hbot : ker (ev k p A) = ⊥ := eq_bot_iff.mpr fun a ha => by
      rw [mem_bot]; apply Subtype.ext; by_contra ha0
      obtain ⟨i, hi⟩ := h a ha0; exact hi (congrFun (mem_ker.mp ha) i)
    rw [hbot, finrank_bot] at hdim; omega
  have hsurj : ∀ k ≤ r, ∃ p : Fin k → V, Function.Surjective (ev k p A) := by
    intro k hk; induction k with
    | zero => exact ⟨Fin.elim0, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
    | succ k ih =>
      obtain ⟨p, hp⟩ := ih (by omega)
      obtain ⟨a, ha0, ha⟩ := hker k p hp (by omega)
      obtain ⟨x, hx⟩ : ∃ x : V, evV x a.1 ≠ 0 := by
        by_contra! hz; obtain ⟨P, hP⟩ := mk_surjective a.1
        exact ha0 <| hP ▸ eq_zero_iff_mem.mpr (mVI.mpr fun x hx => by have := hz ⟨x, hx⟩; rwa [← hP] at this)
      refine ⟨Fin.snoc p x, fun w => ?_⟩
      obtain ⟨u, hu⟩ := hp (Fin.init w)
      let c := (w (Fin.last k) - evV x u.1) / evV x a.1
      refine ⟨u + c • a, ?_⟩
      rw [map_add, map_smul]; funext i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [ev, c, div_mul_cancel₀ _ hx]
      · simpa [ev, Fin.snoc_castSucc, ha j, Fin.init] using congrFun hu j
  obtain ⟨p, hp⟩ := hsurj (r - 1) (Nat.sub_le _ _)
  obtain ⟨z, hz0, hz⟩ := hker (r - 1) p hp (by change 0 < r at hn; omega)
  have hAB : A ≤ B := map_mono fun P hP => mem_rTD.mpr ((mem_rTD.mp hP).trans (Nat.le_add_right n n))
  have hdimB := (ev (r - 1) p B).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr (fun w => let ⟨u, hu⟩ := hp w; ⟨⟨u.1, hAB u.2⟩, hu⟩),
    finrank_top, finrank_fin_fun] at hdimB
  let fmul : A →ₗ[ℂ] B := ((LinearMap.mul ℂ _ z.1).comp A.subtype).codRestrict B fun u => by
    obtain ⟨P, hP, hu'⟩ := u.2; obtain ⟨Z, hZ, hz'⟩ := z.2
    refine ⟨Z * P, mem_rTD.mpr ((totalDegree_mul _ _).trans (add_le_add (mem_rTD.mp hZ) (mem_rTD.mp hP))), ?_⟩
    change mk I (Z * P) = z.1 * u.1; rw [map_mul]; exact congrArg₂ (· * ·) hz' hu'
  have hle : r ≤ finrank ℂ (ker (ev (r - 1) p B)) :=
    (finrank_range_of_inj (f := fmul) fun u v huv => Subtype.ext <| mul_left_cancel₀ hz0 (congrArg Subtype.val huv)).symm.le.trans <|
      finrank_mono fun _ ⟨u, hu⟩ => by
        rw [← hu, mem_ker]; funext i; change evV (p i) (z.1 * u.1) = 0; rw [map_mul, hz i, zero_mul]
  change 0 < r at hn; change 2 * r ≤ finrank ℂ B + 1; omega

private theorem hi_prime {V : Set AP} {D : ℕ} {b : ℤ}
    (hV : (vI V).IsPrime) (hD : ∃ N, ∀ n ≥ N, (hF V n : ℤ) = D * n + b) : b ≤ 1 := by
  obtain ⟨N, hN⟩ := hD
  by_cases h : 0 < hF V N
  · have hi : 2 * (hF V N : ℤ) ≤ (hF V (N + N) : ℤ) + 1 := by exact_mod_cast hi_dbl hV N h
    rw [hN N le_rfl, hN (N + N) (by omega)] at hi; push_cast at hi; linarith
  · have hi := hN N le_rfl
    rw [show hF V N = 0 by omega, Nat.cast_zero] at hi
    have : (0 : ℤ) ≤ D * N := by positivity
    omega

private theorem hi_u_pts (U V S : Set AP) (hS : S ⊆ U ∩ V) (n : ℕ) :
    hF (U ∪ V) n + hF S n ≤ hF U n + hF V n := by
  let W := rTD (Fin 3) n
  let f (T : Set AP) := (Ideal.Quotient.mkₐ ℂ (vI T)).toLinearMap.comp W.subtype
  let K (T : Set AP) := ker (f T)
  have hK (T : Set AP) (p : W) : p ∈ K T ↔ p.1 ∈ vI T := eq_zero_iff_mem
  have hinf : K (U ∪ V) = K U ⊓ K V := by
    ext p; simp only [Submodule.mem_inf, hK, mVI]
    exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩, fun h x hx => hx.elim (h.1 x) (h.2 x)⟩
  have hsup : K U ⊔ K V ≤ K S := sup_le
    (fun p hp => (hK S p).mpr (vIA (hS.trans Set.inter_subset_left) ((hK U p).mp hp)))
    (fun p hp => (hK S p).mpr (vIA (hS.trans Set.inter_subset_right) ((hK V p).mp hp)))
  have hd (T : Set AP) : hF T n + finrank ℂ (K T) = finrank ℂ W := by
    unfold hF hilbertFunction; rw [← LinearMap.range_domRestrict]; exact (f T).finrank_range_add_finrank_ker
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (K U) (K V); rw [← hinf] at hh
  have := finrank_mono hsup; have := hd (U ∪ V); have := hd S; have := hd U; have := hd V; omega

private theorem hi_fin (S : Finset AP) : ∃ N, ∀ n ≥ N, S.card ≤ hF (S : Set AP) n := by
  classical
  have hinterp (p : S) : ∃ P : SP, ∀ q : S, eval q.1 P = if q = p then 1 else 0 := by
    have hex (q : AP) (hq : q ≠ p.1) : ∃ j, p.1 j ≠ q j := by by_contra! h; exact hq (funext fun j => (h j).symm)
    let j (q : AP) := if hq : q ≠ p.1 then Classical.choose (hex q hq) else 0
    refine ⟨∏ q ∈ S.erase p.1, C ((p.1 (j q) - q (j q))⁻¹) * (X (j q) - C (q (j q))), fun q => ?_⟩
    rw [map_prod]; split_ifs with hq
    · subst hq; exact Finset.prod_eq_one fun r hr => by
        have hr' := (Finset.mem_erase.mp hr).1
        simpa [j, hr'] using inv_mul_cancel₀ (sub_ne_zero.mpr (Classical.choose_spec (hex r hr')))
    · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun h => hq (Subtype.ext h), q.2⟩) (by simp)
  choose P hP using hinterp
  refine ⟨S.attach.sup fun p => (P p).totalDegree, fun n hn => ?_⟩
  let A := bQ (vI (S : Set AP)) n
  let e : A →ₗ[ℂ] (S → ℂ) := LinearMap.pi fun x : S =>
    (evV (V := (S : Set AP)) x).toLinearMap.comp A.subtype
  have hsurj : Function.Surjective e := fun w => by
    let Q := ∑ p ∈ S.attach, C (w p) * P p
    have hQ : Q.totalDegree ≤ n := totalDegree_finsetSum_le fun p hp =>
      (totalDegree_mul _ _).trans (by simpa using (Finset.le_sup (f := fun p => (P p).totalDegree) hp).trans hn)
    refine ⟨⟨mk _ Q, ⟨Q, mem_rTD.mpr hQ, rfl⟩⟩, funext fun q => ?_⟩
    change eval q.1 Q = w q; simp [Q, map_sum, hP]
  have hdim := e.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hsurj, finrank_top, finrank_pi, Fintype.card_coe] at hdim
  change S.card ≤ finrank ℂ A; omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383589.main) := by
  rintro ⟨c, C, hc, _, h⟩
  obtain ⟨M, hM⟩ := exists_nat_gt ((8 * C + 2) / (4 * c))
  obtain ⟨m, hm, hm0, U, V, _, ⟨_, hU, _, bU, NU, hNU⟩, ⟨_, hV, _, bV, NV, hNV⟩,
    ⟨_, bUV, NUV, hNUV⟩, ⟨S, hS, hcard⟩, F, G, hF0, hG0, hFb, hGb, hZ⟩ := h M
  obtain ⟨NS, hNS⟩ := hi_fin S; set n := NU + NV + NUV + NS
  have hup : (S.card : ℝ) ≤ 2 + 4 * (m : ℝ) ^ 2 * (F.totalDegree + G.totalDegree) := by
    have : (S.card : ℤ) ≤ 2 + (4 * m ^ 2 : ℕ) * (F.totalDegree + G.totalDegree : ℕ) := by
      have := hi_u_pts U V _ hS n; have := hNS n (by omega)
      have hi : (hF (U ∪ V) n : ℤ) + S.card ≤ hF U n + hF V n := by
        exact_mod_cast (by omega : hF (U ∪ V) n + S.card ≤ hF U n + hF V n)
      rw [hNU n (by omega), hNV n (by omega), hNUV n (by omega)] at hi
      have := hi_prime hU ⟨NU, hNU⟩; have := hi_prime hV ⟨NV, hNV⟩
      have := hi_union hU hV hF0 hG0 hZ ⟨NUV, hNUV⟩; push_cast at hi this ⊢; linarith
    exact_mod_cast this
  have hlg : 8 * C + 2 < 4 * c * m := by
    simpa [mul_comm (m : ℝ)] using (div_lt_iff₀ (by positivity : 0 < 4 * c)).mp (hM.trans_le (Nat.cast_le.mpr hm))
  have hm3 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hm0)
  push_cast at hcard
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hFb hGb) (show (0 : ℝ) ≤ 4 * (m : ℝ) ^ 2 by positivity),
    mul_lt_mul_of_pos_right hlg (show (0 : ℝ) < (m : ℝ) ^ 3 by positivity)]
