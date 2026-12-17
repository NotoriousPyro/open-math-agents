import OMAStatements.S_mo_280285
import Mathlib

namespace W21mo280285

open OMA.S_mo_280285

lemma addf_zero {α β : Type} [AddGroup α] [AddGroup β] (f : α → β)
    (hf : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := (AddMonoidHom.mk' f hf).map_zero

lemma addf_neg {α β : Type} [AddGroup α] [AddGroup β] (f : α → β)
    (hf : ∀ x y, f (x + y) = f x + f y) (x : α) : f (-x) = -f x := (AddMonoidHom.mk' f hf).map_neg x

lemma addf_sub {α β : Type} [AddGroup α] [AddGroup β] (f : α → β)
    (hf : ∀ x y, f (x + y) = f x + f y) (x y : α) : f (x - y) = f x - f y :=
  (AddMonoidHom.mk' f hf).map_sub x y

variable {A : Type} [Ring A] {D : DGAlg A}

lemma Md_zero (M : DGMod D) : M.d 0 = 0 := addf_zero M.d M.d_add
lemma Md_neg (M : DGMod D) (x : M.carrier) : M.d (-x) = -M.d x := addf_neg M.d M.d_add x
lemma Md_sub (M : DGMod D) (x y : M.carrier) : M.d (x - y) = M.d x - M.d y := addf_sub M.d M.d_add x y
lemma Msmul_zero (M : DGMod D) (a : A) : M.smul a 0 = 0 := addf_zero (M.smul a) (M.smul_add a)
lemma Msmul_neg (M : DGMod D) (a : A) (x : M.carrier) : M.smul a (-x) = -M.smul a x :=
  addf_neg (M.smul a) (M.smul_add a) x
lemma Msmul_sub (M : DGMod D) (a : A) (x y : M.carrier) :
    M.smul a (x - y) = M.smul a x - M.smul a y := addf_sub (M.smul a) (M.smul_add a) x y
lemma Mzero_smul (M : DGMod D) (x : M.carrier) : M.smul 0 x = 0 :=
  addf_zero (fun a => M.smul a x) (fun a b => M.add_smul a b x)

lemma acyclic_shift {E : DGMod D} (hE : IsAcyclic E) : IsAcyclic (shiftDG E) := by
  intro e he
  have he' : E.d e = 0 := by
    have : -E.d e = 0 := he
    exact neg_eq_zero.1 this
  obtain ⟨y, hy⟩ := hE e he'
  refine ⟨-y, ?_⟩
  show -E.d (-y) = e
  rw [Md_neg, neg_neg, hy]

lemma kproj_shift (P : DGMod D) (hP : IsKProjective D P) : IsKProjective D (shiftDG P) := by
  intro E hE f
  let ff : P.carrier → E.carrier := fun x => f.toFun x
  have f_add : ∀ x y : P.carrier, ff (x + y) = ff x + ff y := f.map_add
  have f_neg : ∀ x : P.carrier, ff (-x) = -ff x := fun x => addf_neg ff f_add x
  have f_smul : ∀ (a : A) (x : P.carrier), ff (P.smul (D.ε a) x) = E.smul a (ff x) := f.map_smul
  have f_d : ∀ x : P.carrier, ff (-P.d x) = E.d (ff x) := f.map_d
  let g : DGMor D P (shiftDG E) :=
    { toFun := fun x => ff x
      map_add := f_add
      map_smul := fun a x => by
        have h := f_smul (D.ε a) x
        rw [D.ε_invol] at h
        exact h
      map_d := fun x => by
        have h1 := f_d x
        rw [f_neg] at h1
        show ff (P.d x) = -E.d (ff x)
        rw [← h1, neg_neg] }
  obtain ⟨k, hk⟩ := hP _ (acyclic_shift hE) g
  let kk : P.carrier → E.carrier := fun x => k.toFun x
  have k_add : ∀ x y : P.carrier, kk (x + y) = kk x + kk y := k.map_add
  have k_neg : ∀ x : P.carrier, kk (-x) = -kk x := fun x => addf_neg kk k_add x
  have k_smul : ∀ (a : A) (x : P.carrier), kk (P.smul a x) = E.smul a (kk x) := by
    intro a x
    have h : kk (P.smul a x) = E.smul (D.ε (D.ε a)) (kk x) := k.map_smul a x
    rw [D.ε_invol] at h
    exact h
  have hk' : ∀ x : P.carrier, ff x = -E.d (kk x) + kk (P.d x) := hk
  refine ⟨{ toFun := fun (x : P.carrier) => -(kk x)
            map_add := fun (x y : P.carrier) => ?_
            map_smul := fun a (x : P.carrier) => ?_ }, fun (x : P.carrier) => ?_⟩
  · show -(kk (x + y)) = -(kk x) + -(kk y)
    rw [k_add, neg_add]
  · show -(kk (P.smul (D.ε a) x)) = E.smul (D.ε a) (-(kk x))
    rw [k_smul, Msmul_neg]
  · show ff x = E.d (-(kk x)) + -(kk (-P.d x))
    rw [Md_neg, k_neg, neg_neg, hk']

lemma kproj_cone (P Q : DGMod D) (φ : DGMor D P Q) (hP : IsKProjective D P)
    (hQ : IsKProjective D Q) : IsKProjective D (coneDG φ) := by
  intro E hE f
  have f_add : ∀ x y : P.carrier × Q.carrier, f.toFun (x + y) = f.toFun x + f.toFun y := f.map_add
  have f_split : ∀ (x : P.carrier) (y : Q.carrier), f.toFun (x, y) = f.toFun (x, 0) + f.toFun (0, y) := by
    intro x y
    rw [← f_add, Prod.mk_add_mk, add_zero, zero_add]
  have f_smul : ∀ (a : A) (x : P.carrier) (y : Q.carrier),
      f.toFun (P.smul (D.ε a) x, Q.smul a y) = E.smul a (f.toFun (x, y)) :=
    fun a x y => f.map_smul a (x, y)
  have f_d : ∀ (x : P.carrier) (y : Q.carrier),
      f.toFun (-P.d x, φ.toFun x + Q.d y) = E.d (f.toFun (x, y)) := fun x y => f.map_d (x, y)
  have φ_zero : φ.toFun 0 = 0 := addf_zero φ.toFun φ.map_add
  have φ_neg : ∀ x, φ.toFun (-x) = -φ.toFun x := addf_neg φ.toFun φ.map_add
  let f2 : DGMor D Q E :=
    { toFun := fun y => f.toFun (0, y)
      map_add := fun y y' => by
        show f.toFun (0, y + y') = f.toFun (0, y) + f.toFun (0, y')
        rw [← f_add, Prod.mk_add_mk, add_zero]
      map_smul := fun a y => by
        show f.toFun (0, Q.smul a y) = E.smul a (f.toFun (0, y))
        rw [← f_smul, Msmul_zero]
      map_d := fun y => by
        show f.toFun (0, Q.d y) = E.d (f.toFun (0, y))
        rw [← f_d, Md_zero, neg_zero, φ_zero, zero_add] }
  obtain ⟨h2, hh2⟩ := hQ E hE f2
  have h2_add : ∀ x y : Q.carrier, h2.toFun (x + y) = h2.toFun x + h2.toFun y := h2.map_add
  have h2_neg : ∀ x : Q.carrier, h2.toFun (-x) = -h2.toFun x := addf_neg h2.toFun h2.map_add
  have hh2' : ∀ y : Q.carrier, f.toFun (0, y) = E.d (h2.toFun y) + h2.toFun (Q.d y) := hh2
  let g : DGMor D (shiftDG P) E :=
    { toFun := fun (p : P.carrier) => f.toFun (p, 0) - h2.toFun (φ.toFun p)
      map_add := fun (p p' : P.carrier) => by
        show f.toFun (p + p', 0) - h2.toFun (φ.toFun (p + p')) =
          (f.toFun (p, 0) - h2.toFun (φ.toFun p)) + (f.toFun (p', 0) - h2.toFun (φ.toFun p'))
        have e : (p + p', (0 : Q.carrier)) = (p, 0) + (p', 0) := by
          rw [Prod.mk_add_mk, add_zero]
        rw [e, f_add, φ.map_add, h2_add]
        abel
      map_smul := fun a (p : P.carrier) => by
        show f.toFun (P.smul (D.ε a) p, 0) - h2.toFun (φ.toFun (P.smul (D.ε a) p)) =
          E.smul a (f.toFun (p, 0) - h2.toFun (φ.toFun p))
        have e : (P.smul (D.ε a) p, (0 : Q.carrier)) = (P.smul (D.ε a) p, Q.smul a 0) := by
          rw [Msmul_zero]
        rw [e, f_smul, φ.map_smul, h2.map_smul, D.ε_invol, Msmul_sub]
      map_d := fun (p : P.carrier) => by
        show f.toFun (-P.d p, 0) - h2.toFun (φ.toFun (-P.d p)) =
          E.d (f.toFun (p, 0) - h2.toFun (φ.toFun p))
        rw [Md_sub, ← f_d, Md_zero, add_zero, f_split (-P.d p) (φ.toFun p), hh2', ← φ.map_d,
          φ_neg, h2_neg]
        abel }
  obtain ⟨k, hk⟩ := kproj_shift P hP E hE g
  have k_add : ∀ x y : P.carrier, k.toFun (x + y) = k.toFun x + k.toFun y := k.map_add
  have k_smul : ∀ (a : A) (x : P.carrier), k.toFun (P.smul (D.ε a) x) = E.smul (D.ε a) (k.toFun x) :=
    k.map_smul
  have hk' : ∀ p : P.carrier, f.toFun (p, 0) - h2.toFun (φ.toFun p) =
      E.d (k.toFun p) + k.toFun (-P.d p) := hk
  refine ⟨{ toFun := fun z => k.toFun z.1 + h2.toFun z.2
            map_add := fun z w => ?_
            map_smul := fun a z => ?_ }, fun z => ?_⟩
  · show k.toFun (z.1 + w.1) + h2.toFun (z.2 + w.2) =
      (k.toFun z.1 + h2.toFun z.2) + (k.toFun w.1 + h2.toFun w.2)
    rw [k_add, h2_add]; abel
  · show k.toFun (P.smul (D.ε a) z.1) + h2.toFun (Q.smul a z.2) =
      E.smul (D.ε a) (k.toFun z.1 + h2.toFun z.2)
    rw [k_smul, h2.map_smul, E.smul_add]
  · obtain ⟨x, y⟩ := z
    show f.toFun (x, y) = E.d (k.toFun x + h2.toFun y) +
      (k.toFun (-P.d x) + h2.toFun (φ.toFun x + Q.d y))
    have e1 := hk' x
    have e2 := hh2' y
    rw [f_split, E.d_add, h2_add, e2]
    rw [sub_eq_iff_eq_add] at e1
    rw [e1]
    abel


lemma kinj_shift (I : DGMod D) (hI : IsKInjective D I) : IsKInjective D (shiftDG I) := by
  intro E hE f
  let ff : E.carrier → I.carrier := fun x => f.toFun x
  have f_add : ∀ x y : E.carrier, ff (x + y) = ff x + ff y := f.map_add
  have f_smul : ∀ (a : A) (x : E.carrier), ff (E.smul a x) = I.smul (D.ε a) (ff x) := f.map_smul
  have f_d : ∀ x : E.carrier, ff (E.d x) = -I.d (ff x) := f.map_d
  let g : DGMor D (shiftDG E) I :=
    { toFun := fun (x : E.carrier) => ff x
      map_add := fun (x y : E.carrier) => f_add x y
      map_smul := fun a (x : E.carrier) => by
        show ff (E.smul (D.ε a) x) = I.smul a (ff x)
        rw [f_smul, D.ε_invol]
      map_d := fun (x : E.carrier) => by
        show ff (-E.d x) = I.d (ff x)
        rw [addf_neg ff f_add, f_d, neg_neg] }
  obtain ⟨k, hk⟩ := hI _ (acyclic_shift hE) g
  let kk : E.carrier → I.carrier := fun x => k.toFun x
  have k_add : ∀ x y : E.carrier, kk (x + y) = kk x + kk y := k.map_add
  have k_neg : ∀ x : E.carrier, kk (-x) = -kk x := fun x => addf_neg kk k_add x
  have k_smul : ∀ (a : A) (x : E.carrier), kk (E.smul a x) = I.smul a (kk x) := by
    intro a x
    have h : kk (E.smul (D.ε (D.ε a)) x) = I.smul (D.ε (D.ε a)) (kk x) := k.map_smul (D.ε a) x
    rw [D.ε_invol] at h
    exact h
  have hk' : ∀ x : E.carrier, ff x = I.d (kk x) + kk (-E.d x) := hk
  refine ⟨{ toFun := fun (x : E.carrier) => -(kk x)
            map_add := fun (x y : E.carrier) => ?_
            map_smul := fun a (x : E.carrier) => ?_ }, fun (x : E.carrier) => ?_⟩
  · show -(kk (x + y)) = -(kk x) + -(kk y)
    rw [k_add, neg_add]
  · show -(kk (E.smul a x)) = I.smul (D.ε (D.ε a)) (-(kk x))
    rw [k_smul, D.ε_invol, Msmul_neg]
  · show ff x = -I.d (-(kk x)) + -(kk (E.d x))
    rw [Md_neg, neg_neg, hk', k_neg]

lemma kinj_cone (I J : DGMod D) (φ : DGMor D I J) (hI : IsKInjective D I)
    (hJ : IsKInjective D J) : IsKInjective D (coneDG φ) := by
  intro E hE f
  let f1 : E.carrier → I.carrier := fun e => (f.toFun e).1
  let f2 : E.carrier → J.carrier := fun e => (f.toFun e).2
  have f_add : ∀ x y : E.carrier, f.toFun (x + y) = f.toFun x + f.toFun y := f.map_add
  have f1_add : ∀ x y : E.carrier, f1 (x + y) = f1 x + f1 y := fun x y => by
    have e := congrArg Prod.fst (f_add x y)
    exact e
  have f2_add : ∀ x y : E.carrier, f2 (x + y) = f2 x + f2 y := fun x y => by
    have e := congrArg Prod.snd (f_add x y)
    exact e
  have f1_smul : ∀ (a : A) (x : E.carrier), f1 (E.smul a x) = I.smul (D.ε a) (f1 x) :=
    fun a x => by
      have e := congrArg Prod.fst (f.map_smul a x)
      exact e
  have f2_smul : ∀ (a : A) (x : E.carrier), f2 (E.smul a x) = J.smul a (f2 x) :=
    fun a x => by
      have e := congrArg Prod.snd (f.map_smul a x)
      exact e
  have f1_d : ∀ x : E.carrier, f1 (E.d x) = -I.d (f1 x) := fun x => by
    have e := congrArg Prod.fst (f.map_d x)
    exact e
  have f2_d : ∀ x : E.carrier, f2 (E.d x) = φ.toFun (f1 x) + J.d (f2 x) := fun x => by
    have e := congrArg Prod.snd (f.map_d x)
    exact e
  have φ_add : ∀ x y : I.carrier, φ.toFun (x + y) = φ.toFun x + φ.toFun y := φ.map_add
  have φ_neg : ∀ x : I.carrier, φ.toFun (-x) = -φ.toFun x := addf_neg φ.toFun φ.map_add
  let g1 : DGMor D E (shiftDG I) :=
    { toFun := fun (x : E.carrier) => f1 x
      map_add := fun (x y : E.carrier) => f1_add x y
      map_smul := fun a (x : E.carrier) => f1_smul a x
      map_d := fun (x : E.carrier) => f1_d x }
  obtain ⟨k, hk⟩ := kinj_shift I hI E hE g1
  let kk : E.carrier → I.carrier := fun x => k.toFun x
  have k_add : ∀ x y : E.carrier, kk (x + y) = kk x + kk y := k.map_add
  have k_smul : ∀ (a : A) (x : E.carrier), kk (E.smul a x) = I.smul a (kk x) := by
    intro a x
    have h : kk (E.smul a x) = I.smul (D.ε (D.ε a)) (kk x) := k.map_smul a x
    rw [D.ε_invol] at h
    exact h
  have hk' : ∀ x : E.carrier, f1 x = -I.d (kk x) + kk (E.d x) := hk
  let g2 : DGMor D E J :=
    { toFun := fun (x : E.carrier) => f2 x - φ.toFun (kk x)
      map_add := fun (x y : E.carrier) => by
        show f2 (x + y) - φ.toFun (kk (x + y)) =
          (f2 x - φ.toFun (kk x)) + (f2 y - φ.toFun (kk y))
        rw [f2_add, k_add, φ_add]
        abel
      map_smul := fun a (x : E.carrier) => by
        show f2 (E.smul a x) - φ.toFun (kk (E.smul a x)) = J.smul a (f2 x - φ.toFun (kk x))
        rw [f2_smul, k_smul, φ.map_smul, Msmul_sub]
      map_d := fun (x : E.carrier) => by
        show f2 (E.d x) - φ.toFun (kk (E.d x)) = J.d (f2 x - φ.toFun (kk x))
        have e1 := hk' x
        rw [f2_d, Md_sub, ← φ.map_d, e1, φ_add, φ_neg]
        abel }
  obtain ⟨h2, hh2⟩ := hJ E hE g2
  let hh : E.carrier → J.carrier := fun x => h2.toFun x
  have h2_add : ∀ x y : E.carrier, hh (x + y) = hh x + hh y := h2.map_add
  have h2_smul : ∀ (a : A) (x : E.carrier), hh (E.smul a x) = J.smul (D.ε a) (hh x) :=
    h2.map_smul
  have hh2' : ∀ x : E.carrier, f2 x - φ.toFun (kk x) = J.d (hh x) + hh (E.d x) := hh2
  refine ⟨{ toFun := fun (x : E.carrier) => ((kk x, hh x) : I.carrier × J.carrier)
            map_add := fun (x y : E.carrier) => ?_
            map_smul := fun a (x : E.carrier) => ?_ }, fun (x : E.carrier) => ?_⟩
  · show ((kk (x + y), hh (x + y)) : I.carrier × J.carrier) = (kk x, hh x) + (kk y, hh y)
    rw [k_add, h2_add, Prod.mk_add_mk]
  · show ((kk (E.smul a x), hh (E.smul a x)) : I.carrier × J.carrier) =
      (I.smul (D.ε (D.ε a)) (kk x), J.smul (D.ε a) (hh x))
    rw [k_smul, h2_smul, D.ε_invol]
  · show f.toFun x = ((-I.d (kk x), φ.toFun (kk x) + J.d (hh x)) : I.carrier × J.carrier) +
      (kk (E.d x), hh (E.d x))
    refine Prod.ext ?_ ?_
    · show f1 x = -I.d (kk x) + kk (E.d x)
      exact hk' x
    · show f2 x = φ.toFun (kk x) + J.d (hh x) + hh (E.d x)
      have e := hh2' x
      rw [sub_eq_iff_eq_add] at e
      rw [e]
      abel

lemma kproj_lift (P X Y : DGMod D) (q : DGMor D X Y) (u : DGMor D P Y)
    (hP : IsKProjective D P) (hq : IsQuasiIso q) :
    ∃ v : DGMor D P X, Homotopic u (compDGMor q v) := by
  have q_zero : q.toFun 0 = 0 := addf_zero q.toFun q.map_add
  have u_add : ∀ x y : P.carrier, u.toFun (x + y) = u.toFun x + u.toFun y := u.map_add
  let w : DGMor D P (coneDG q) :=
    { toFun := fun (p : P.carrier) => (((0 : X.carrier), u.toFun p) : X.carrier × Y.carrier)
      map_add := fun (p p' : P.carrier) => by
        show (((0 : X.carrier), u.toFun (p + p')) : X.carrier × Y.carrier) =
          ((0 : X.carrier), u.toFun p) + ((0 : X.carrier), u.toFun p')
        rw [u_add, Prod.mk_add_mk, add_zero]
      map_smul := fun a (p : P.carrier) => by
        show (((0 : X.carrier), u.toFun (P.smul a p)) : X.carrier × Y.carrier) =
          (X.smul (D.ε a) (0 : X.carrier), Y.smul a (u.toFun p))
        rw [u.map_smul, Msmul_zero]
      map_d := fun (p : P.carrier) => by
        show (((0 : X.carrier), u.toFun (P.d p)) : X.carrier × Y.carrier) =
          (-X.d (0 : X.carrier), q.toFun 0 + Y.d (u.toFun p))
        rw [u.map_d, Md_zero, neg_zero, q_zero, zero_add] }
  obtain ⟨H, hH⟩ := hP (coneDG q) hq w
  let H1 : P.carrier → X.carrier := fun p => (H.toFun p).1
  let H2 : P.carrier → Y.carrier := fun p => (H.toFun p).2
  have H_add : ∀ x y : P.carrier, H.toFun (x + y) = H.toFun x + H.toFun y := H.map_add
  have H1_add : ∀ x y : P.carrier, H1 (x + y) = H1 x + H1 y := fun x y => by
    have e := congrArg Prod.fst (H_add x y)
    exact e
  have H2_add : ∀ x y : P.carrier, H2 (x + y) = H2 x + H2 y := fun x y => by
    have e := congrArg Prod.snd (H_add x y)
    exact e
  have H1_smul : ∀ (a : A) (x : P.carrier), H1 (P.smul a x) = X.smul (D.ε (D.ε a)) (H1 x) :=
    fun a x => by
      have e := congrArg Prod.fst (H.map_smul a x)
      exact e
  have H2_smul : ∀ (a : A) (x : P.carrier), H2 (P.smul a x) = Y.smul (D.ε a) (H2 x) :=
    fun a x => by
      have e := congrArg Prod.snd (H.map_smul a x)
      exact e
  have hH1 : ∀ p : P.carrier, (0 : X.carrier) = -X.d (H1 p) + H1 (P.d p) := fun p => by
    have e := congrArg Prod.fst (hH p)
    exact e
  have hH2 : ∀ p : P.carrier, u.toFun p = q.toFun (H1 p) + Y.d (H2 p) + H2 (P.d p) :=
    fun p => by
      have e := congrArg Prod.snd (hH p)
      exact e
  have H1_d : ∀ p : P.carrier, H1 (P.d p) = X.d (H1 p) := by
    intro p
    have e := hH1 p
    rw [eq_comm, neg_add_eq_zero] at e
    exact e.symm
  let v : DGMor D P X :=
    { toFun := H1
      map_add := H1_add
      map_smul := fun a x => by rw [H1_smul, D.ε_invol]
      map_d := H1_d }
  let hv : DGHomotopy D P Y :=
    { toFun := H2
      map_add := H2_add
      map_smul := H2_smul }
  refine ⟨v, hv, fun (p : P.carrier) => ?_⟩
  show u.toFun p - q.toFun (H1 p) = Y.d (H2 p) + H2 (P.d p)
  rw [hH2 p]
  abel

lemma kinj_extend (I X Y : DGMod D) (q : DGMor D X Y) (u : DGMor D X I)
    (hI : IsKInjective D I) (hq : IsQuasiIso q) :
    ∃ v : DGMor D Y I, Homotopic u (compDGMor v q) := by
  have u_add : ∀ x y : X.carrier, u.toFun (x + y) = u.toFun x + u.toFun y := u.map_add
  have u_zero : u.toFun 0 = 0 := addf_zero u.toFun u.map_add
  have u_neg : ∀ x : X.carrier, u.toFun (-x) = -u.toFun x := addf_neg u.toFun u.map_add
  have q_zero : q.toFun 0 = 0 := addf_zero q.toFun q.map_add
  let F : DGMor D (coneDG q) (shiftDG I) :=
    { toFun := fun (z : X.carrier × Y.carrier) => u.toFun z.1
      map_add := fun (z w : X.carrier × Y.carrier) => u_add z.1 w.1
      map_smul := fun a (z : X.carrier × Y.carrier) => u.map_smul (D.ε a) z.1
      map_d := fun (z : X.carrier × Y.carrier) => by
        show u.toFun (-X.d z.1) = -I.d (u.toFun z.1)
        rw [u_neg, u.map_d] }
  obtain ⟨H, hH⟩ := kinj_shift I hI (coneDG q) hq F
  let HH : X.carrier × Y.carrier → I.carrier := fun z => H.toFun z
  have H_add : ∀ z w : X.carrier × Y.carrier, HH (z + w) = HH z + HH w := H.map_add
  have H_smul : ∀ (a : A) (x : X.carrier) (y : Y.carrier),
      HH (X.smul (D.ε a) x, Y.smul a y) = I.smul (D.ε (D.ε a)) (HH (x, y)) :=
    fun a x y => H.map_smul a (x, y)
  have hH' : ∀ (x : X.carrier) (y : Y.carrier),
      u.toFun x = -I.d (HH (x, y)) + HH (-X.d x, q.toFun x + Y.d y) := fun x y => hH (x, y)
  have H_split : ∀ (x : X.carrier) (y : Y.carrier), HH (x, y) = HH (x, 0) + HH (0, y) := by
    intro x y
    rw [← H_add, Prod.mk_add_mk, add_zero, zero_add]
  have H_neg1 : ∀ x : X.carrier, HH (-x, 0) = -HH (x, 0) := by
    intro x
    have e : ((-x, (0 : Y.carrier)) : X.carrier × Y.carrier) = -(x, 0) := by
      rw [Prod.neg_mk, neg_zero]
    rw [e]
    exact addf_neg HH H_add (x, 0)
  refine ⟨{ toFun := fun (y : Y.carrier) => HH (0, y)
            map_add := fun (y y' : Y.carrier) => ?_
            map_smul := fun a (y : Y.carrier) => ?_
            map_d := fun (y : Y.carrier) => ?_ },
          { toFun := fun (x : X.carrier) => -HH (x, 0)
            map_add := fun (x x' : X.carrier) => ?_
            map_smul := fun a (x : X.carrier) => ?_ }, fun (x : X.carrier) => ?_⟩
  · show HH (0, y + y') = HH (0, y) + HH (0, y')
    rw [← H_add, Prod.mk_add_mk, add_zero]
  · show HH (0, Y.smul a y) = I.smul a (HH (0, y))
    have e := H_smul a 0 y
    rw [Msmul_zero, D.ε_invol] at e
    exact e
  · show HH (0, Y.d y) = I.d (HH (0, y))
    have e := hH' 0 y
    rw [u_zero, Md_zero, neg_zero, q_zero, zero_add, eq_comm, neg_add_eq_zero] at e
    exact e.symm
  · show -HH (x + x', 0) = -HH (x, 0) + -HH (x', 0)
    have e : ((x + x', (0 : Y.carrier)) : X.carrier × Y.carrier) = (x, 0) + (x', 0) := by
      rw [Prod.mk_add_mk, add_zero]
    rw [e, H_add, neg_add]
  · show -HH (X.smul a x, 0) = I.smul (D.ε a) (-HH (x, 0))
    have e := H_smul (D.ε a) x 0
    rw [D.ε_invol, Msmul_zero] at e
    rw [e, Msmul_neg]
  · show u.toFun x - HH (0, q.toFun x) = I.d (-HH (x, 0)) + -HH (X.d x, 0)
    have e := hH' x 0
    rw [Md_zero, add_zero, H_split (-X.d x) (q.toFun x), H_neg1 (X.d x)] at e
    rw [e, Md_neg]
    abel

lemma kproj_of_len (M : DGMod D) (n : Nat) (h : HasKProjConeLen D M n) :
    IsKProjective D M := by
  induction h with
  | base hP => exact hP
  | cone φ _ _ ihM ihN => exact kproj_cone _ _ φ ihM ihN

lemma kproj_free (R : Type) [CommRing R] : IsKProjective (ringDGA R) (freeDG R) := by
  intro E hE f
  let ff : R → E.carrier := fun x => f.toFun x
  have f_smul : ∀ a x : R, ff (a * x) = E.smul a (ff x) := f.map_smul
  have f_d : ∀ x : R, ff 0 = E.d (ff x) := f.map_d
  have f_zero : ff 0 = 0 := addf_zero ff f.map_add
  have hc : E.d (ff 1) = 0 := by rw [← f_d 1, f_zero]
  obtain ⟨y, hy⟩ := hE (ff 1) hc
  refine ⟨{ toFun := fun (r : R) => E.smul r y
            map_add := fun (r s : R) => E.add_smul r s y
            map_smul := fun a (r : R) => E.mul_smul a r y }, fun (r : R) => ?_⟩
  show ff r = E.d (E.smul r y) + E.smul 0 y
  rw [E.d_smul, Mzero_smul, add_zero, hy]
  show ff r = E.smul 0 y + E.smul r (ff 1)
  rw [Mzero_smul, zero_add, ← f_smul, mul_one]

lemma koszul_len (R : Type) [CommRing R] (fs : List R) :
    HasKProjConeLen (ringDGA R) (koszulDG R fs) fs.length := by
  induction fs with
  | nil => exact HasKProjConeLen.base (kproj_free R)
  | cons f fs ih => exact HasKProjConeLen.cone (smulEndo f (koszulDG R fs)) ih ih

end W21mo280285

open OMA.S_mo_280285 W21mo280285 in
theorem OMA.solution : type_of% @OMA.S_mo_280285.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A _ D P Q φ hP hQ
    exact ⟨kproj_shift P hP, kproj_cone P Q φ hP hQ⟩
  · intro A _ D I J φ hI hJ
    exact ⟨kinj_shift I hI, kinj_cone I J φ hI hJ⟩
  · intro A _ D P X Y q u hP hq
    exact kproj_lift P X Y q u hP hq
  · intro A _ D I X Y q u hI hq
    exact kinj_extend I X Y q u hI hq
  · intro A _ D M n h
    exact kproj_of_len M n h
  · intro R _ fs
    exact ⟨koszul_len R fs, kproj_of_len _ _ (koszul_len R fs)⟩
  · intro R _ f hf z hz
    apply hf
    refine (add_zero _).symm.trans ?_
    exact congrArg Prod.snd hz
