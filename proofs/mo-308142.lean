import OMAStatements.S_mo_308142

open Matrix TensorProduct AlgebraicGeometry OMA.S_mo_308142

namespace OrthogonalDescent

universe u

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

theorem sign_of_sq [ConnectedSpace (Spec (CommRingCat.of R))]
    (h2 : IsUnit (2 : R)) (d : R) (hd : d * d = 1) : d = 1 ∨ d = -1 := by
  have : ConnectedSpace (PrimeSpectrum R) :=
    inferInstanceAs (ConnectedSpace (Spec (CommRingCat.of R)))
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h2
  let x := (1 - d) * b
  have hx : 2 * x = 1 - d := by
    dsimp [x]
    rw [mul_left_comm, hb, mul_one]
  have hi : IsIdempotentElem x := by
    change x * x = x
    apply (h2.mul h2).mul_left_cancel
    calc
      _ = (2 * x) * (2 * x) := by ring
      _ = (2 * 2) * x := by rw [mul_assoc (2 : R) 2 x, hx]; linear_combination hd
  let f := PrimeSpectrum.isIdempotentElemEquivClopens (R := R)
  let y := f ⟨x, hi⟩
  have hy : f.symm y = ⟨x, hi⟩ := f.symm_apply_apply _
  rcases isClopen_iff.mp y.isClopen with h | h
  · have h0 : y = ⊥ := TopologicalSpace.Clopens.ext h
    rw [h0, map_bot] at hy
    have hx0 : (0 : R) = x := congrArg Subtype.val hy
    left
    linear_combination hx + 2 * hx0
  · have h1 : y = ⊤ := TopologicalSpace.Clopens.ext h
    rw [h1, map_top] at hy
    have hx1 : (1 : R) = x := congrArg Subtype.val hy
    right
    linear_combination hx + 2 * hx1

theorem descend [Algebra R S] [Module.FaithfullyFlat R S] (x : S)
    (h : (1 : S) ⊗ₜ[R] x = x ⊗ₜ[R] (1 : S)) :
    ∃ r : R, algebraMap R S r = x := by
  let P := LinearMap.range (Algebra.linearMap R S)
  change x ∈ P
  apply (Submodule.Quotient.mk_eq_zero P).mp
  apply (Module.FaithfullyFlat.one_tmul_eq_zero_iff R _ (A := S) _).mp
  have ho : P.mkQ 1 = 0 := (Submodule.Quotient.mk_eq_zero P).mpr ⟨1, map_one (algebraMap R S)⟩
  have ht := congrArg (P.mkQ.lTensor S) h
  rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, ho, tmul_zero] at ht
  exact ht

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem det_transport (p : ι) (g : S →+* T)
    (F : Matrix ι ι S →+* Matrix ι ι T)
    (hs : ∀ (s : S) (M : Matrix ι ι S), F (s • M) = g s • F M)
    (M : Matrix ι ι S) : (F M).det = g M.det := by
  let E (i j : ι) := F (single i j 1)
  let c (i : ι) := E i i p p
  have hc : ∑ i, c i = 1 := by
    simp only [c, E, ← Matrix.sum_apply, ← map_sum, sum_single_one, map_one, one_apply_eq]
  let J : Ideal T := (LinearMap.mul T T ((F M).det - g M.det)).ker
  suffices h : J = ⊤ by
    have ht : (1 : T) ∈ J := h.symm ▸ Submodule.mem_top
    change ((F M).det - g M.det) * 1 = 0 at ht
    exact sub_eq_zero.mp (by simpa using ht)
  by_contra hj
  obtain ⟨I, hI, hle⟩ := J.exists_le_maximal hj
  apply (Ideal.ne_top_iff_one I).mp hI.ne_top
  rw [← hc]
  apply I.sum_mem
  intro i _
  let G : Matrix ι ι T := of fun k j => E j i k p
  let H : Matrix ι ι T := of fun k j => E i k p j
  have hHG : H * G = c i • (1 : Matrix ι ι T) := by
    ext k j
    change (E i k * E j i) p p = _
    unfold E
    rw [← map_mul]
    by_cases h : k = j
    · subst j
      simp [c, E]
    · simp [h]
  have hMG : F M * G = G * g.mapMatrix M := by
    ext k j
    change (F M * E j i) k p = ∑ l, E l i k p * g (M l j)
    have hM : M * single j i 1 = ∑ l, M l j • single l i (1 : S) := by
      ext a b
      by_cases h : b = i
      · subst b
        simp [Matrix.sum_apply, single_apply]
      · simp [Matrix.sum_apply, h, Ne.symm h]
    unfold E
    rw [← map_mul, hM, map_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun l _ => by rw [hs, Matrix.smul_apply, smul_eq_mul, mul_comm]
  have he := congrArg Matrix.det hMG
  rw [det_mul, det_mul, ← g.map_det] at he
  have hd := congrArg Matrix.det hHG
  rw [det_mul, det_smul, det_one, mul_one] at hd
  apply hI.isPrime.mem_of_pow_mem (Fintype.card ι)
  apply hle
  change ((F M).det - g M.det) * c i ^ Fintype.card ι = 0
  rw [← hd, mul_left_comm, sub_mul, he, mul_comm (g M.det), sub_self, mul_zero]


variable {A : Type u} [Ring A] [Algebra R A] [Algebra R S]
open Algebra.TensorProduct

theorem det_agree [Algebra R T] (p : ι) (f g : S →ₐ[R] T)
    (a : A) :
    letI := rightAlgebra (R := R) (A := A) (B := S)
    ∀ e : (A ⊗[R] S) ≃ₐ[S] Matrix ι ι S,
      f (e (a ⊗ₜ 1)).det = g (e (a ⊗ₜ 1)).det := by
  let _ := rightAlgebra (R := R) (A := A) (B := S)
  intro e
  let l : A →ₐ[R] Matrix ι ι T :=
    f.mapMatrix.comp ((e.restrictScalars R).toAlgHom.comp includeLeft)
  let r : S →ₐ[R] Matrix ι ι T := (Algebra.ofId T _ |>.restrictScalars R).comp g
  have comm : ∀ x y, Commute (l x) (r y) :=
    fun x y => (Algebra.commutes (g y) (l x)).symm
  let L : (A ⊗[R] S) →ₐ[R] Matrix ι ι T := Algebra.TensorProduct.lift l r comm
  let F := L.toRingHom.comp e.symm.toRingEquiv.toRingHom
  have hs (s : S) (M : Matrix ι ι S) : F (s • M) = g s • F M := by
    change L (e.symm (s • M)) = g s • L (e.symm M)
    rw [map_smul, Algebra.smul_def, map_mul, right_algebraMap_apply]
    have hr : L (1 ⊗ₜ s) = r s := by
      dsimp only [L]
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rw [hr, Algebra.smul_def]
    rfl
  have ha : F (e (a ⊗ₜ 1)) = f.mapMatrix (e (a ⊗ₜ 1)) := by
    change L (e.symm (e (a ⊗ₜ 1))) = _
    rw [e.symm_apply_apply]
    dsimp only [L]
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  rw [f.map_det, ← ha]
  exact det_transport p g.toRingHom F hs _

theorem det_sign [Module.FaithfullyFlat R S] [ConnectedSpace (Spec (CommRingCat.of R))]
    (h2 : IsUnit (2 : R)) (p : ι) (σ : A → A) (a : A) (ha : σ a * a = 1) :
    letI := rightAlgebra (R := R) (A := A) (B := S)
    ∀ e : (A ⊗[R] S) ≃ₐ[S] Matrix ι ι S,
      (∀ b : A, e (σ b ⊗ₜ 1) = (e (b ⊗ₜ 1))ᵀ) →
      (e (a ⊗ₜ 1)).det = 1 ∨ (e (a ⊗ₜ 1)).det = -1 := by
  let _ := rightAlgebra (R := R) (A := A) (B := S)
  intro e ht
  let d := (e (a ⊗ₜ 1)).det
  have hd : d * d = 1 := by
    have hm : e (σ a ⊗ₜ 1) * e (a ⊗ₜ 1) = 1 := by
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, ha, one_mul, ← Algebra.TensorProduct.one_def, map_one]
    rw [ht] at hm
    simpa only [det_mul, det_transpose, det_one] using congrArg Matrix.det hm
  obtain ⟨x, hx⟩ := descend (R := R) d
    (det_agree p (includeRight (A := S)) (includeLeft (B := S)) a e)
  have hxx : x * x = 1 := by
    apply FaithfulSMul.algebraMap_injective R S
    rw [map_mul, hx, hd, map_one]
  change d = 1 ∨ d = -1
  rw [← hx]
  rcases sign_of_sq h2 x hxx with h | h <;> simp [h]

end OrthogonalDescent

namespace OrthogonalDescent
universe u
open CliffordAlgebra
variable {S T : Type u} [CommRing S] [CommRing T]
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev form (I : Type) [Fintype I] (S : Type u) [CommRing S] : QuadraticForm S (I → S) :=
  LinearMap.BilinMap.toQuadraticMap (dotProductBilin S S : LinearMap.BilinForm S (I → S))

abbrev Cl (I : Type) [Fintype I] (S : Type u) [CommRing S] := CliffordAlgebra (form I S)
abbrev vec (v : I → S) := CliffordAlgebra.ι (form I S) v
abbrev gen (S : Type u) [CommRing S] (i : I) := vec ((Pi.single i (1 : S) : I → S))

omit [DecidableEq I] in
theorem vec_sq (v : I → S) : vec v * vec v = algebraMap S (Cl I S) (v ⬝ᵥ v) :=
  ι_sq_scalar (form I S) v

omit [DecidableEq I] in
theorem vec_swap (v w : I → S) :
    vec v * vec w + vec w * vec v = algebraMap S (Cl I S) (2 * (v ⬝ᵥ w)) := by
  have h := vec_sq (v + w)
  rw [show vec (v+w) = vec v + vec w from map_add _ _ _, add_mul, mul_add, mul_add,
    vec_sq, vec_sq, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm w v,
    map_add, map_add, map_add] at h
  rw [two_mul, map_add]
  exact add_left_cancel (a := algebraMap S (Cl I S) (v ⬝ᵥ v))
    (add_right_cancel (b := algebraMap S (Cl I S) (w ⬝ᵥ w)) (by simpa only [add_assoc] using h))

theorem gen_sq (i : I) : gen S i * gen S i = 1 := by
  rw [gen, vec_sq]; simp

theorem gen_swap {i j : I} (h : i ≠ j) : gen S i * gen S j = -(gen S j * gen S i) := by
  apply eq_neg_of_add_eq_zero_left
  rw [gen, gen, vec_swap]
  simp [Ne.symm h]

theorem vec_sum (v : I → S) : vec v = ∑ i, v i • gen S i := by
  have hv : v = ∑ i, v i • (Pi.single i (1 : S) : I → S) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  exact (congrArg (CliffordAlgebra.ι (form I S)) hv).trans (by rw [map_sum]; simp only [map_smul])

theorem orth_dot (g : Matrix I I S) (hg : gᵀ * g = 1) (v w : I → S) :
    (g *ᵥ v) ⬝ᵥ (g *ᵥ w) = v ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hg, one_mulVec]


def twist (g : Matrix I I S) (v : I → S) : Cl I S →ₗ[S] Cl I S :=
  (LinearMap.mulLeft S (vec (g *ᵥ v))).comp
    ((LinearMap.mulRight S (vec v)).comp involute.toLinearMap)

abbrev flipAt (g : Matrix I I S) (i : I) := twist g (Pi.single i 1)

theorem flip_eq (g : Matrix I I S) (i : I) (x : Cl I S) :
    flipAt g i x = vec (g.col i) * (involute x * gen S i) := by
  change vec (g *ᵥ Pi.single i 1) * _ = _
  rw [mulVec_single_one]
  rfl

theorem col_sq {g : Matrix I I S} (hg : gᵀ * g = 1) (i : I) :
    vec (g.col i) * vec (g.col i) = 1 := by
  rw [← mulVec_single_one, vec_sq, orth_dot _ hg]
  simp

theorem col_swap {g : Matrix I I S} (hg : gᵀ * g = 1) {i j : I} (h : i ≠ j) :
    vec (g.col i) * vec (g.col j) = -(vec (g.col j) * vec (g.col i)) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← mulVec_single_one, ← mulVec_single_one g j, vec_swap, orth_dot _ hg]
  simp [Ne.symm h]

theorem flip_flip {g : Matrix I I S} (hg : gᵀ * g = 1) (i : I) (x : Cl I S) :
    flipAt g i (flipAt g i x) = x := by
  simp only [flip_eq, map_mul, gen, vec, involute_ι, involute_involute, mul_neg, neg_mul, neg_neg]
  rw [← mul_assoc, ← mul_assoc, col_sq hg, one_mul, mul_assoc, gen_sq, mul_one]

theorem flip_comm {g : Matrix I I S} (hg : gᵀ * g = 1) (i j : I) (x : Cl I S) :
    flipAt g i (flipAt g j x) = flipAt g j (flipAt g i x) := by
  by_cases h : i = j
  · rw [h]
  simp only [flip_eq, map_mul, gen, vec, involute_ι, involute_involute, mul_neg, neg_mul, neg_neg]
  simp only [mul_assoc]
  rw [← mul_assoc, col_swap hg h, gen_swap (S := S) (Ne.symm h), neg_mul, mul_neg, mul_neg,
    neg_neg, mul_assoc]

def avg (b : S) (g : Matrix I I S) (i : I) : Cl I S →ₗ[S] Cl I S :=
  b • (LinearMap.id + flipAt g i)

def sweep (b : S) (g : Matrix I I S) : List I → Cl I S →ₗ[S] Cl I S
  | [] => LinearMap.id
  | i :: l => (avg b g i).comp (sweep b g l)

theorem sweep_cons (b : S) (g : Matrix I I S) (i : I) (l : List I) (x : Cl I S) :
    sweep b g (i :: l) x = b • (sweep b g l x + flipAt g i (sweep b g l x)) := rfl

theorem sweep_comm (b : S) {g : Matrix I I S} (hg : gᵀ * g = 1) (i : I)
    (l : List I) (x : Cl I S) :
    sweep b g l (flipAt g i x) = flipAt g i (sweep b g l x) := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [sweep_cons, sweep_cons, ih, map_smul, map_add, flip_comm hg j i]

theorem sweep_fixed (b : S) {g : Matrix I I S} (hg : gᵀ * g = 1) {i : I}
    {l : List I} (hi : i ∈ l) (x : Cl I S) :
    flipAt g i (sweep b g l x) = sweep b g l x := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [sweep_cons, map_smul, map_add]
    rcases List.mem_cons.mp hi with h | h
    · subst j
      rw [flip_flip hg, add_comm]
    · rw [flip_comm hg i j, ih h]

omit [DecidableEq I] in
theorem half {b : S} (hb : 2 * b = 1) (x : Cl I S) : b • (x + x) = x := by
  rw [← two_smul S, smul_smul, mul_comm, hb, one_smul]

theorem sweep_id {b : S} (hb : 2 * b = 1) {g : Matrix I I S} (l : List I)
    (x : Cl I S) (hx : ∀ i, flipAt g i x = x) : sweep b g l x = x := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [sweep_cons, ih, hx, half hb]

noncomputable def proj (b : S) (g : Matrix I I S) : Cl I S →ₗ[S] Cl I S :=
  sweep b g Finset.univ.toList

theorem proj_fixed (b : S) {g : Matrix I I S} (hg : gᵀ * g = 1) (i : I) (x : Cl I S) :
    flipAt g i (proj b g x) = proj b g x :=
  sweep_fixed b hg (by simp) _

theorem proj_flip (b : S) {g : Matrix I I S} (hg : gᵀ * g = 1) (i : I) (x : Cl I S) :
    proj b g (flipAt g i x) = proj b g x :=
  (sweep_comm b hg i _ x).trans (proj_fixed b hg i x)

def Fixed (g : Matrix I I S) (x : Cl I S) : Prop :=
  ∀ v : I → S, vec (g *ᵥ v) * involute x = x * vec v

theorem fixed_iff (g : Matrix I I S) (x : Cl I S) :
    Fixed g x ↔ ∀ i, flipAt g i x = x := by
  constructor
  · intro h i
    rw [flip_eq, ← mulVec_single_one, ← mul_assoc, h, mul_assoc, gen_sq, mul_one]
  · intro h v
    have hh (i : I) : vec (g.col i) * involute x = x * gen S i := by
      conv => rhs; rw [← h i, flip_eq, mul_assoc, mul_assoc, gen_sq, mul_one]
    have hv : g *ᵥ v = ∑ i, v i • g.col i := by
      ext j
      simp [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.col, mul_comm]
    rw [hv, vec_sum v, Finset.mul_sum]
    unfold vec
    rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_mul_assoc, hh, mul_smul_comm]

theorem fixed_proj (b : S) {g : Matrix I I S} (hg : gᵀ * g = 1) (x : Cl I S) :
    Fixed g (proj b g x) := (fixed_iff _ _).mpr fun i => proj_fixed b hg i x

theorem proj_move (b : S) {g : Matrix I I S} (hg : gᵀ * g = 1)
    (v : I → S) (x : Cl I S) :
    proj b g (vec (g *ᵥ v) * involute x) = -proj b g (x * vec v) := by
  have hh (i : I) : proj b g (vec (g.col i) * involute x) = -proj b g (x * gen S i) := by
    have h := proj_flip b hg i (x * gen S i)
    rw [flip_eq, map_mul involute, show involute (gen S i) = -gen S i from involute_ι _,
      mul_neg, neg_mul, mul_neg, mul_assoc, gen_sq, mul_one, map_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  have hv : g *ᵥ v = ∑ i, v i • g.col i := by
    ext j
    simp [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.col, mul_comm]
  rw [hv, vec_sum v, Finset.mul_sum]
  unfold vec
  rw [map_sum, Finset.sum_mul, map_sum, map_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul, smul_mul_assoc, map_smul, hh, mul_smul_comm, map_smul, smul_neg]

theorem proj_twist (b : S) {g : Matrix I I S} (hg : gᵀ * g = 1)
    (v : I → S) (hv : v ⬝ᵥ v = 1) (x : Cl I S) :
    proj b g (twist g v x) = proj b g x := by
  have h := proj_move b hg v (x * vec v)
  rw [map_mul involute, show involute (vec v) = -vec v from involute_ι _, mul_neg, mul_neg,
    map_neg, mul_assoc, vec_sq, hv, map_one, mul_one] at h
  exact neg_injective h

theorem proj_grade (b : S) (g : Matrix I I S) (x : Cl I S) :
    involute (proj b g x) = proj b g (involute x) := by
  unfold proj
  induction (Finset.univ : Finset I).toList with
  | nil => rfl
  | cons i l ih =>
    rw [sweep_cons, sweep_cons, map_smul, map_add, ← ih, flip_eq, flip_eq]
    simp only [map_mul, gen, vec, involute_ι, mul_neg, neg_mul, neg_neg]

theorem mapVec (f : S →+* T) (g : Matrix I I S) (v : I → S) :
    f ∘ (g *ᵥ v) = f.mapMatrix g *ᵥ (f ∘ v) := funext (f.map_mulVec g v)

theorem orth_map (f : S →+* T) {g : Matrix I I S} (hg : gᵀ * g = 1) :
    (f.mapMatrix g)ᵀ * f.mapMatrix g = 1 := by
  change f.mapMatrix gᵀ * f.mapMatrix g = 1
  rw [← map_mul, hg, map_one]

theorem cl_lift (f : S →+* T) (q : Matrix I I T) (hq : qᵀ * q = 1) :
    ∃ F : Cl I S →+* Cl I T,
      (∀ r, F (algebraMap S _ r) = algebraMap T _ (f r)) ∧
      (∀ v, F (vec v) = vec (q *ᵥ (f ∘ v))) := by
  let _ := f.toAlgebra
  let _ : Algebra S (Cl I T) := Algebra.compHom (Cl I T) f
  let L : (I → S) →ₗ[S] Cl I T := {
    toFun := fun v => vec (q *ᵥ (f ∘ v))
    map_add' := fun v w => by
      rw [show f ∘ (v + w) = f ∘ v + f ∘ w from funext fun i => map_add _ _ _,
        mulVec_add]
      exact map_add _ _ _
    map_smul' := fun r v => by
      rw [show f ∘ (r • v) = f r • (f ∘ v) from funext fun i => map_mul _ _ _,
        mulVec_smul]
      change vec (f r • _) = r • vec _
      rw [show ∀ w : I → T, vec (f r • w) = f r • vec w from fun w => map_smul _ _ _,
        Algebra.smul_def, Algebra.smul_def]
      rfl }
  have hL (v : I → S) : L v * L v = algebraMap S _ (form I S v) := by
    change vec (q *ᵥ (f ∘ v)) * vec (q *ᵥ (f ∘ v)) = algebraMap T _ (f (v ⬝ᵥ v))
    rw [vec_sq, orth_dot _ hq, f.map_dotProduct]
  let F := CliffordAlgebra.lift (form I S) ⟨L, hL⟩
  exact ⟨F.toRingHom, F.commutes, fun v => lift_ι_apply _ _ _⟩

structure Change (I : Type) [Fintype I] [DecidableEq I] (f : S →+* T) where
  q : Matrix I I T
  orth : qᵀ * q = 1
  F : Cl I S →+* Cl I T
  scal : ∀ r, F (algebraMap S _ r) = algebraMap T _ (f r)
  vec_eq : ∀ v, F (vec v) = vec (q *ᵥ (f ∘ v))

variable {f : S →+* T}

theorem Change.smul (c : Change I f) (r : S) (x : Cl I S) :
    c.F (r • x) = f r • c.F x := by
  rw [Algebra.smul_def, map_mul, c.scal, Algebra.smul_def]

theorem Change.grade (c : Change I f) (x : Cl I S) :
    c.F (involute x) = involute (c.F x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, c.scal, AlgHom.commutes]
  | ι v => rw [involute_ι, map_neg, c.vec_eq, involute_ι]
  | mul _ _ ha hb => rw [map_mul, map_mul, map_mul, map_mul, ha, hb]
  | add _ _ ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

theorem Change.rev (c : Change I f) (x : Cl I S) :
    c.F (reverse x) = reverse (c.F x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => rw [reverse.commutes, c.scal, reverse.commutes]
  | ι v => rw [reverse_ι, c.vec_eq, reverse_ι]
  | mul _ _ ha hb => rw [reverse.map_mul, map_mul, map_mul, reverse.map_mul, ha, hb]
  | add _ _ ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

theorem Change.gen_eq (c : Change I f) (i : I) :
    c.F (gen S i) = vec (c.q.col i) := by
  rw [gen, c.vec_eq, show f ∘ (Pi.single i 1 : I → S) = Pi.single i 1 by
    ext j; simp [Pi.single_apply], mulVec_single_one]

theorem Change.inter (c : Change I f) {g : Matrix I I S} {k : Matrix I I T}
    (h : c.q * f.mapMatrix g = k * c.q) (v : I → S) :
    c.F (vec (g *ᵥ v)) = vec (k *ᵥ (c.q *ᵥ (f ∘ v))) := by
  rw [c.vec_eq, mapVec, mulVec_mulVec, h, mulVec_mulVec]

theorem Change.fixed (c : Change I f) {g : Matrix I I S} {k : Matrix I I T}
    (h : c.q * f.mapMatrix g = k * c.q) {x : Cl I S} (hx : Fixed g x) :
    Fixed k (c.F x) := by
  intro v
  have he (i : I) : vec (k *ᵥ c.q.col i) * involute (c.F x) = c.F x * vec (c.q.col i) := by
    have ht := congrArg c.F (hx (Pi.single i 1))
    rw [map_mul, c.inter h, c.grade, map_mul, c.gen_eq,
      show f ∘ (Pi.single i 1 : I → S) = Pi.single i 1 by ext j; simp [Pi.single_apply],
      mulVec_single_one] at ht
    exact ht
  let w := c.qᵀ *ᵥ v
  have hv : v = ∑ i, w i • c.q.col i := by
    calc
      v = c.q *ᵥ w := by
        unfold w
        rw [mulVec_mulVec,
          (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl I)).mp c.orth, one_mulVec]
      _ = _ := by
        ext j
        simp [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.col, mul_comm]
  rw [hv, Matrix.mulVec_sum]
  simp only [mulVec_smul, vec, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm]
  exact Finset.sum_congr rfl fun i _ => congrArg (w i • ·) (he i)

theorem Change.projection (c : Change I f) {g : Matrix I I S} {k : Matrix I I T}
    (hg : gᵀ * g = 1) (hk : kᵀ * k = 1) (h : c.q * f.mapMatrix g = k * c.q)
    {b : S} (hb : 2 * b = 1) (x : Cl I S) :
    c.F (proj b g x) = proj (f b) k (c.F x) := by
  have hb' : 2 * f b = 1 := by rw [← map_ofNat f 2, ← map_mul, hb, map_one]
  have aux (l : List I) :
      proj (f b) k (c.F (sweep b g l x)) = proj (f b) k (c.F x) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      let v := c.q *ᵥ (f ∘ (Pi.single i 1 : I → S))
      have hv : v ⬝ᵥ v = 1 := by
        unfold v
        rw [orth_dot _ c.orth, ← f.map_dotProduct]
        simp
      have ht (z : Cl I S) : c.F (flipAt g i z) = twist k v (c.F z) := by
        change c.F (vec (g *ᵥ Pi.single i 1) * (involute z * vec (Pi.single i 1))) = _
        rw [map_mul, c.inter h, map_mul, c.grade, c.vec_eq]
        rfl
      rw [sweep_cons, c.smul, map_add, ht, map_smul, map_add, proj_twist _ hk v hv, half hb', ih]
  have hh := (fixed_iff _ _).mp (c.fixed h (fixed_proj b hg x))
  exact (sweep_id hb' _ _ hh).symm.trans (aux _)

def mon (S : Type u) [CommRing S] : List I → Cl I S
  | [] => 1
  | i :: l => gen S i * mon S l

theorem mon_move {i : I} {l : List I} (h : i ∉ l) :
    involute (mon S l) * gen S i = gen S i * mon S l := by
  induction l with
  | nil => simp [mon]
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at h
    rw [mon, map_mul, show involute (gen S j) = -gen S j from involute_ι _,
      mul_assoc, ih h.2, ← mul_assoc, neg_mul, gen_swap (Ne.symm h.1), neg_neg, mul_assoc]

theorem mon_erase {i : I} {l : List I} (h : i ∈ l) :
    ∃ r : S, gen S i * mon S l = r • mon S (l.erase i) := by
  induction l with
  | nil => simp at h
  | cons j l ih =>
    by_cases e : j = i
    · subst j
      exact ⟨1, by rw [mon, ← mul_assoc, gen_sq, one_mul, List.erase_cons_head, one_smul]⟩
    obtain ⟨r, hr⟩ := ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))
    refine ⟨-r, ?_⟩
    rw [mon, ← mul_assoc, gen_swap (Ne.symm e), neg_mul, mul_assoc, hr, mul_smul_comm,
      List.erase_cons_tail (by simpa using e), mon, neg_smul]

theorem mon_scalar {b : S} (hb : 2 * b = 1) (l : List I) :
    ∃ r : S, proj b (1 : Matrix I I S) (mon S l) = algebraMap S _ r := by
  have ho : (1 : Matrix I I S)ᵀ * 1 = 1 := by simp
  match l with
  | [] =>
    refine ⟨1, ?_⟩
    rw [mon, map_one (algebraMap S (Cl I S))]
    apply sweep_id hb
    intro i
    change vec ((1 : Matrix I I S) *ᵥ Pi.single i 1) * (involute 1 * gen S i) = 1
    rw [one_mulVec, map_one, one_mul, gen_sq]
  | i :: l =>
    by_cases h : i ∈ l
    · obtain ⟨r, hr⟩ := mon_erase (S := S) h
      obtain ⟨s, hs⟩ := mon_scalar hb (l.erase i)
      exact ⟨r * s, by rw [mon, hr, map_smul, hs, Algebra.smul_def, map_mul]⟩
    have he : flipAt (1 : Matrix I I S) i (mon S (i :: l)) = -mon S (i :: l) := by
      rw [flip_eq, ← mulVec_single_one, one_mulVec, mon, map_mul,
        show involute (gen S i) = -gen S i from involute_ι _, mul_assoc, mon_move h,
        neg_mul, ← mul_assoc (gen S i), gen_sq, one_mul, mul_neg]
    have hz := proj_flip b ho i (mon S (i :: l))
    rw [he, map_neg] at hz
    refine ⟨0, ?_⟩
    rw [map_zero, ← half hb (proj b (1 : Matrix I I S) (mon S (i :: l)))]
    conv => lhs; arg 2; lhs; rw [← hz]
    rw [neg_add_cancel, smul_zero]
termination_by l.length
decreasing_by simp [List.length_erase_of_mem h]

theorem cl_span (P : Submodule S (Cl I S)) (h : ∀ l, mon S l ∈ P) (x : Cl I S) :
    x ∈ P := by
  suffices ∀ l, mon S l * x ∈ P by simpa [mon] using this []
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    intro l
    rw [← Algebra.commutes, ← Algebra.smul_def]
    exact P.smul_mem _ (h _)
  | add x y hx hy =>
    intro l
    rw [mul_add]
    exact P.add_mem (hx l) (hy l)
  | ι_mul x v hx =>
    intro l
    change mon S l * (vec v * x) ∈ P
    rw [vec_sum, Finset.sum_mul, Finset.mul_sum]
    apply P.sum_mem
    intro i _
    rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc]
    apply P.smul_mem
    have hh (w : List I) : mon S (w ++ [i]) = mon S w * gen S i := by
      induction w with
      | nil => simp [mon]
      | cons j w ih => rw [List.cons_append, mon, ih, mon, mul_assoc]
    rw [← hh]
    exact hx _

theorem scalar_fixed {b : S} (hb : 2 * b = 1) {x : Cl I S}
    (hx : Fixed 1 x) : ∃ r : S, algebraMap S _ r = x := by
  let P := (Algebra.linearMap S (Cl I S)).range.comap (proj b (1 : Matrix I I S))
  have hp : x ∈ P := cl_span P (fun l => by
    obtain ⟨r, hr⟩ := mon_scalar hb l
    exact ⟨r, hr.symm⟩) x
  obtain ⟨r, hr⟩ := hp
  exact ⟨r, hr.trans (sweep_id hb _ _ ((fixed_iff _ _).mp hx))⟩

omit [DecidableEq I] in
theorem scalar_inj (I : Type) [Fintype I] {b : S} (hb : 2 * b = 1) :
    Function.Injective (algebraMap S (Cl I S)) := by
  let _ : Invertible (2 : S) := (isUnit_iff_exists_inv.mpr ⟨b, hb⟩).invertible
  intro r s h
  have he := congrArg (changeForm (Q := form I S) changeForm.associated_neg_proof) h
  rw [changeForm_algebraMap, changeForm_algebraMap] at he
  exact (ExteriorAlgebra.algebraMap_leftInverse (I → S)).injective he

omit [DecidableEq I] in
theorem fixed_mul {g k : Matrix I I S} {x y : Cl I S}
    (hx : Fixed g x) (hy : Fixed k y) : Fixed (g * k) (x * y) := by
  intro v
  rw [← mulVec_mulVec, map_mul, ← mul_assoc, hx, mul_assoc, hy, mul_assoc]

theorem fixed_rev {g : Matrix I I S} (hg : gᵀ * g = 1) {x : Cl I S} (hx : Fixed g x) :
    Fixed gᵀ (reverse x) := by
  intro v
  have h := congrArg reverse (hx (gᵀ *ᵥ v))
  rw [mulVec_mulVec, (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl I)).mp hg, one_mulVec,
    reverse.map_mul, reverse.map_mul, reverse_ι, reverse_ι] at h
  have h' := congrArg involute h
  rw [map_mul, map_mul, involute_ι, involute_ι, reverse_involute, involute_involute,
    mul_neg, neg_mul] at h'
  exact (neg_injective h').symm


theorem fixed_scalar {b : S} (hb : 2 * b = 1) {g : Matrix I I S} (hg : gᵀ * g = 1)
    {x y : Cl I S} (hx : Fixed g x) (hy : Fixed g y) :
    ∃ r : S, algebraMap S _ r = x * reverse y := by
  apply scalar_fixed hb
  have h := fixed_mul hx (fixed_rev hg hy)
  rwa [(Matrix.mul_eq_one_comm_of_equiv (Equiv.refl I)).mp hg] at h

def pairVec (m : Matrix I I S) : Cl I S :=
  ∑ j, vec (m.col j) * gen S j

theorem pairVec_sum (m : Matrix I I S) :
    pairVec m = ∑ i, ∑ j, m i j • (gen S i * gen S j) := by
  rw [Finset.sum_comm]
  unfold pairVec
  apply Finset.sum_congr rfl
  intro j _
  rw [vec_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => smul_mul_assoc _ _ _

theorem pairVec_single (i j : I) :
    pairVec (single i j (1 : S)) = gen S i * gen S j := by
  rw [pairVec_sum]
  simp [single_apply, ite_and]

theorem Change.pair (c : Change I f) {m : Matrix I I S} {n : Matrix I I T}
    (h : c.q * f.mapMatrix m = n * c.q) : c.F (pairVec m) = pairVec n := by
  unfold pairVec
  rw [map_sum]
  have he (j : I) : c.F (vec (m.col j)) = vec (n *ᵥ c.q.col j) := by
    rw [← mulVec_single_one, c.inter h,
      show f ∘ (Pi.single j 1 : I → S) = Pi.single j 1 by ext k; simp [Pi.single_apply],
      mulVec_single_one]
  simp only [map_mul, he, c.gen_eq]
  have hc (j : I) :
      vec (n *ᵥ c.q.col j) * vec (c.q.col j) =
        ∑ i, vec (c.q i j • (n *ᵥ c.q.col j)) * gen T i := by
    rw [vec_sum (c.q.col j), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_smul_comm, show vec (c.q i j • _) = _ from map_smul (ι (form I T)) _ _,
        smul_mul_assoc]; rfl
  simp_rw [hc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hi : ∑ j, c.q i j • (n *ᵥ c.q.col j) = n.col i := by
    simp_rw [← mulVec_smul]
    rw [← Matrix.mulVec_sum]
    have hv : ∑ j, c.q i j • c.q.col j = Pi.single i 1 := by
      ext k
      have ho := congrArg (fun m : Matrix I I T => m i k)
        ((Matrix.mul_eq_one_comm_of_equiv (Equiv.refl I)).mp c.orth)
      simpa [Finset.sum_apply, col, Matrix.mul_apply, one_apply, Pi.single_apply, eq_comm] using ho
    rw [hv, mulVec_single_one]
  unfold vec
  rw [← Finset.sum_mul, ← map_sum, hi]

variable {A : Type u}

def word (d : A → Matrix I I S) : List A → Cl I S
  | [] => 1
  | a :: l => pairVec (d a) * word d l

noncomputable def spin (b : S) (d : A → Matrix I I S) (a : A) (l : List A) (i : I) :=
  proj b (d a) (gen S i * word d l)

theorem Change.spin_eq (c : Change I f) {d : A → Matrix I I S} {e : A → Matrix I I T}
    (h : ∀ z, c.q * f.mapMatrix (d z) = e z * c.q)
    {b : S} (hb : 2 * b = 1) {a : A} (hg : (d a)ᵀ * d a = 1) (hk : (e a)ᵀ * e a = 1)
    (l : List A) (i : I) :
    c.F (spin b d a l i) = ∑ j, c.q j i • spin (f b) e a l j := by
  have hw : c.F (word d l) = word e l := by
    induction l with
    | nil => simp [word]
    | cons z l ih => rw [word, word, map_mul, ih, c.pair (h z)]
  unfold spin
  rw [c.projection hg hk (h a) hb, map_mul, c.gen_eq, hw, vec_sum, Finset.sum_mul, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc, map_smul]; rfl

def Gram (x y : I → Cl I S) (m : Matrix I I S) : Prop :=
  ∀ i j, algebraMap S _ (m i j) = x i * reverse (y j)

theorem gram_exists {b : S} (hb : 2 * b = 1) {d : A → Matrix I I S}
    {a : A} (hg : (d a)ᵀ * d a = 1) (l t : List A) :
    ∃ m, Gram (spin b d a l) (spin b d a t) m := by
  choose m hm using fun i j => fixed_scalar hb hg
    (fixed_proj b hg (gen S i * word d l)) (fixed_proj b hg (gen S j * word d t))
  exact ⟨of m, hm⟩

omit [DecidableEq I] in
theorem gram_unique {b : S} (hb : 2 * b = 1) {x y : I → Cl I S} {m n : Matrix I I S}
    (hm : Gram x y m) (hn : Gram x y n) : m = n :=
  Matrix.ext fun i j => scalar_inj I hb ((hm i j).trans (hn i j).symm)

theorem Change.gram (c : Change I f) {d : A → Matrix I I S} {e : A → Matrix I I T}
    (h : ∀ z, c.q * f.mapMatrix (d z) = e z * c.q)
    {b : S} (hb : 2 * b = 1) {a : A} (hg : (d a)ᵀ * d a = 1) (hk : (e a)ᵀ * e a = 1)
    {l t : List A} {m : Matrix I I S} (hm : Gram (spin b d a l) (spin b d a t) m)
    {n : Matrix I I T} (hn : Gram (spin (f b) e a l) (spin (f b) e a t) n) :
    f.mapMatrix m = c.qᵀ * n * c.q := by
  have hb' : 2 * f b = 1 := by rw [← map_ofNat f 2, ← map_mul, hb, map_one]
  ext i j
  apply scalar_inj I hb'
  change algebraMap T _ (f (m i j)) = _
  rw [← c.scal, hm, map_mul, c.rev, c.spin_eq h hb hg hk, c.spin_eq h hb hg hk,
    map_sum, Matrix.mul_apply, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, Finset.sum_mul, Matrix.mul_apply, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [smul_mul_assoc, mul_smul_comm, ← hn, smul_smul, Algebra.smul_def, ← map_mul,
    transpose_apply, mul_right_comm]

theorem Change.gram_image (c : Change I f) {d : A → Matrix I I S} {e : A → Matrix I I T}
    (h : ∀ z, c.q * f.mapMatrix (d z) = e z * c.q)
    {b : S} (hb : 2 * b = 1) {a : A} (hg : (d a)ᵀ * d a = 1) (hk : (e a)ᵀ * e a = 1)
    {l t : List A} {m : Matrix I I S} (hm : Gram (spin b d a l) (spin b d a t) m) :
    Gram (spin (f b) e a l) (spin (f b) e a t) (c.q * f.mapMatrix m * c.qᵀ) := by
  have hb' : 2 * f b = 1 := by rw [← map_ofNat f 2, ← map_mul, hb, map_one]
  obtain ⟨n, hn⟩ := gram_exists hb' hk l t
  have ho := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl I)).mp c.orth
  rw [c.gram h hb hg hk hm hn, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ho, one_mul,
    Matrix.mul_assoc, ho, Matrix.mul_one]
  exact hn

theorem gram_map (f : S →+* T) {d : A → Matrix I I S} {b : S} (hb : 2 * b = 1)
    {a : A} (hg : (d a)ᵀ * d a = 1) {l t : List A} {m : Matrix I I S}
    (hm : Gram (spin b d a l) (spin b d a t) m) :
    Gram (spin (f b) (fun z => f.mapMatrix (d z)) a l)
      (spin (f b) (fun z => f.mapMatrix (d z)) a t) (f.mapMatrix m) := by
  have ho : (1 : Matrix I I T)ᵀ * 1 = 1 := by simp
  obtain ⟨F, hs, hv⟩ := cl_lift f 1 ho
  let c : Change I f := ⟨1, ho, F, hs, hv⟩
  have h (z : A) : c.q * f.mapMatrix (d z) = f.mapMatrix (d z) * c.q := by simp [c]
  simpa only [c, transpose_one, one_mul, Matrix.mul_one] using
    c.gram_image (e := fun z => f.mapMatrix (d z)) h hb hg (orth_map f hg) hm

variable {U : Type u} [CommRing U]

theorem norm_map (τ : T →+* U) {G : Matrix I I T} {c : T} (hc : Gᵀ * G = c • 1) :
    (τ.mapMatrix G)ᵀ * τ.mapMatrix G = τ c • 1 := by
  change τ.mapMatrix Gᵀ * τ.mapMatrix G = _
  rw [← map_mul, hc, show τ.mapMatrix (c • (1 : Matrix I I T)) = τ c • τ.mapMatrix 1 from
    Matrix.map_smulₛₗ τ τ c (fun z => map_mul τ c z) _, map_one]

theorem orth_test (p : I) (f : S →+* T) (F : Matrix I I S →+* Matrix I I T)
    (hs : ∀ s M, F (s • M) = f s • F M) (ht : ∀ M, F Mᵀ = (F M)ᵀ)
    (m n : Matrix I I T)
    (test : ∀ (B : Type u) [CommRing B] (τ : T →+* B) (q : Matrix I I B),
      qᵀ * q = 1 → (∀ M, q * (τ.comp f).mapMatrix M = τ.mapMatrix (F M) * q) →
      τ.mapMatrix m = τ.mapMatrix n) : m = n := by
  let E (i j : I) := F (single i j 1)
  let c (i : I) := E i i p p
  have hc : ∑ i, c i = 1 := by
    simp only [c, E, ← Matrix.sum_apply, ← map_sum, sum_single_one, map_one, one_apply_eq]
  ext x y
  let J : Ideal T := (LinearMap.mul T T (m x y - n x y)).ker
  suffices h : J = ⊤ by
    have hh : (1 : T) ∈ J := h.symm ▸ Submodule.mem_top
    change (m x y - n x y) * 1 = 0 at hh
    exact sub_eq_zero.mp (by simpa using hh)
  by_contra hj
  obtain ⟨P, hP, hle⟩ := J.exists_le_maximal hj
  apply (Ideal.ne_top_iff_one P).mp hP.ne_top
  rw [← hc]
  apply P.sum_mem
  intro i _
  by_contra hi
  let G : Matrix I I T := of fun k j => E j i k p
  have hG : Gᵀ * G = c i • (1 : Matrix I I T) := by
    ext k j
    have hh : (E k i)ᵀ = E i k := by simp [E, ← ht]
    change ((E k i)ᵀ * E j i) p p = _
    rw [hh]
    unfold E
    rw [← map_mul]
    by_cases h : k = j
    · subst j
      simp [c, E]
    · simp [h]
  have hMG (M : Matrix I I S) : F M * G = G * f.mapMatrix M := by
    ext k j
    change (F M * E j i) k p = ∑ l, E l i k p * f (M l j)
    have hM : M * single j i 1 = ∑ l, M l j • single l i (1 : S) := by
      ext a b
      by_cases h : b = i
      · subst b
        simp [Matrix.sum_apply, single_apply]
      · simp [Matrix.sum_apply, h, Ne.symm h]
    unfold E
    rw [← map_mul, hM, map_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun l _ => by rw [hs, Matrix.smul_apply, smul_eq_mul, mul_comm]
  let L := Localization.AtPrime P
  let j := algebraMap T L
  have hj' : IsUnit (j (c i)) := IsLocalization.map_units L (⟨c i, hi⟩ : P.primeCompl)
  obtain ⟨d, hd⟩ := isUnit_iff_exists_inv.mp hj'
  let B := QuadraticAlgebra L d 0
  let k := algebraMap L B
  let τ := k.comp j
  let z : B := QuadraticAlgebra.omega
  have hz : z * z = k d := QuadraticAlgebra.omega_mul_omega_eq_mk
  let q := z • τ.mapMatrix G
  have hq : qᵀ * q = 1 := by
    unfold q
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, norm_map τ hG, smul_smul, hz,
      smul_smul, RingHom.comp_apply, ← map_mul, mul_comm d, hd, map_one, one_smul]
  have he := test B τ q hq (fun M => by
    change z • τ.mapMatrix G * τ.mapMatrix (f.mapMatrix M) = _
    unfold q
    rw [Matrix.smul_mul, Matrix.mul_smul, ← map_mul, ← map_mul, hMG])
  have he' : k (j (m x y)) = k (j (n x y)) :=
    congrArg (fun u : Matrix I I B => u x y) he
  obtain ⟨r, hr⟩ := (IsLocalization.eq_iff_exists P.primeCompl L).mp
    (QuadraticAlgebra.algebraMap_injective he')
  apply r.property
  apply hle
  change (m x y - n x y) * r.val = 0
  rw [mul_comm, mul_sub, hr, sub_self]

theorem gram_transport (p : I) (f : S →+* T) (F : Matrix I I S →+* Matrix I I T)
    (hs : ∀ s M, F (s • M) = f s • F M) (ht : ∀ M, F Mᵀ = (F M)ᵀ)
    {d : A → Matrix I I S} {e : A → Matrix I I T} (he : ∀ z, F (d z) = e z)
    {b : S} (hb : 2 * b = 1) {a : A} (hg : (d a)ᵀ * d a = 1) (hk : (e a)ᵀ * e a = 1)
    {l t : List A} {m : Matrix I I S} (hm : Gram (spin b d a l) (spin b d a t) m) :
    Gram (spin (f b) e a l) (spin (f b) e a t) (F m) := by
  have hb' : 2 * f b = 1 := by rw [← map_ofNat f 2, ← map_mul, hb, map_one]
  obtain ⟨n, hn⟩ := gram_exists hb' hk l t
  suffices F m = n by rwa [this]
  apply orth_test p f F hs ht
  intro B _ τ q hq h
  obtain ⟨G, hG, hv⟩ := cl_lift (τ.comp f) q hq
  let c : Change I (τ.comp f) := ⟨q, hq, G, hG, hv⟩
  have hi (z : A) : c.q * (τ.comp f).mapMatrix (d z) = τ.mapMatrix (e z) * c.q := by
    rw [← he]
    exact h _
  have h₁ := c.gram_image (e := fun z => τ.mapMatrix (e z)) hi hb hg (orth_map τ hk) hm
  change Gram _ _ (q * (τ.comp f).mapMatrix m * qᵀ) at h₁
  rw [h, Matrix.mul_assoc, (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl I)).mp hq,
    Matrix.mul_one] at h₁
  have hb'' : 2 * τ (f b) = 1 := by rw [← map_ofNat τ 2, ← map_mul, hb', map_one]
  exact gram_unique hb'' h₁ (gram_map τ hb' hk hn)

variable {R : Type u} [CommRing R] [Ring A] [Algebra R A] [Algebra R S]
open Algebra.TensorProduct

theorem tensor_descent [Module.FaithfullyFlat R S] (x : A ⊗[R] S)
    (h : TensorProduct.map (LinearMap.id (M := A) (R := R))
      (includeLeft (R := R) (A := S) (B := S)).toLinearMap x =
      TensorProduct.map LinearMap.id (includeRight (R := R) (A := S) (B := S)).toLinearMap x) :
    ∃ y : A, y ⊗ₜ[R] (1 : S) = x := by
  let L : A →ₗ[R] A ⊗[R] S := (includeLeft (R := R) (B := S)).toLinearMap
  let P := L.range
  change x ∈ P
  apply (Submodule.Quotient.mk_eq_zero P).mp
  apply (Module.FaithfullyFlat.one_tmul_eq_zero_iff R _ (A := S) _).mp
  let F := (P.mkQ.lTensor S).comp (TensorProduct.leftComm R A S S).toLinearMap
  apply_fun F at h
  have h₁ (z : A ⊗[R] S) :
      F (TensorProduct.map LinearMap.id
        (includeLeft (R := R) (A := S) (B := S)).toLinearMap z) = 0 := by
    induction z with
    | zero => simp
    | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
    | tmul a s =>
      have hz : P.mkQ (a ⊗ₜ[R] (1 : S)) = 0 :=
        (Submodule.Quotient.mk_eq_zero P).mpr ⟨a, rfl⟩
      change s ⊗ₜ[R] P.mkQ (a ⊗ₜ[R] (1 : S)) = 0
      rw [hz, tmul_zero]
  have h₂ (z : A ⊗[R] S) :
      F (TensorProduct.map LinearMap.id
        (includeRight (R := R) (A := S) (B := S)).toLinearMap z) =
        (1 : S) ⊗ₜ[R] P.mkQ z := by
    induction z with
    | zero => simp
    | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, tmul_add]
    | tmul a s => rfl
  rw [h₁, h₂] at h
  exact h.symm

theorem right_tmul (z : A) (s : S) :
    letI := rightAlgebra (R := R) (A := A) (B := S)
    z ⊗ₜ[R] s = s • (z ⊗ₜ[R] (1 : S)) := by
  let _ := rightAlgebra (R := R) (A := A) (B := S)
  rw [Algebra.smul_def, right_algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one]

theorem matrix_descend [Module.FaithfullyFlat R S] (x : A ⊗[R] S) :
    letI := rightAlgebra (R := R) (A := A) (B := S)
    ∀ (e : (A ⊗[R] S) ≃ₐ[S] Matrix I I S)
      (F : Matrix I I S →+* Matrix I I (S ⊗[R] S)),
    (∀ (s : S) M, F (s • M) = (1 ⊗ₜ[R] s : S ⊗[R] S) • F M) →
    (∀ z : A, F (e (z ⊗ₜ 1)) = (includeLeft : S →ₐ[R] S ⊗[R] S).toRingHom.mapMatrix (e (z ⊗ₜ 1))) →
    F (e x) = (includeLeft : S →ₐ[R] S ⊗[R] S).toRingHom.mapMatrix (e x) →
    ∃ z : A, z ⊗ₜ[R] (1 : S) = x := by
  let _ := rightAlgebra (R := R) (A := A) (B := S)
  intro e F hs hz he
  let l : S →ₐ[R] S ⊗[R] S := includeLeft
  let r : S →ₐ[R] S ⊗[R] S := includeRight
  let u : Matrix Unit Unit S ≃ₗ[R] S := Matrix.uniqueLinearEquiv
  let E := ((TensorProduct.assoc R A S S).symm.trans
    (TensorProduct.congr (e.restrictScalars R).toLinearEquiv u.symm)).trans
    (kroneckerTMulLinearEquiv I I Unit Unit R R S S)
  apply tensor_descent
  apply E.injective
  apply Matrix.ext
  rintro ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
  have h₁ (w : A ⊗[R] S) :
      E (TensorProduct.map LinearMap.id l.toLinearMap w) (i, ()) (j, ()) =
      l.mapMatrix (e w) i j := by
    induction w with
    | zero => simp
    | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, map_add, Matrix.add_apply, Matrix.add_apply,
        h₁, h₂]
    | tmul z s => rfl
  have h₂ (w : A ⊗[R] S) :
      E (TensorProduct.map LinearMap.id r.toLinearMap w) (i, ()) (j, ()) =
      F (e w) i j := by
    induction w with
    | zero => simp
    | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, map_add, Matrix.add_apply, Matrix.add_apply,
        h₁, h₂]
    | tmul z s =>
      change (e (z ⊗ₜ 1) i j) ⊗ₜ[R] s = F (e (z ⊗ₜ s)) i j
      rw [right_tmul (R := R) z s, map_smul, hs, hz, Matrix.smul_apply, smul_eq_mul]
      change _ = ((1 : S) ⊗ₜ[R] s) * ((e (z ⊗ₜ 1) i j) ⊗ₜ[R] (1 : S))
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  exact (h₁ x).trans ((congrArg (fun w : Matrix I I (S ⊗[R] S) => w i j) he.symm).trans
    (h₂ x).symm)

theorem descend_gram [Module.FaithfullyFlat R S] (p : I) (σ : A → A) {c : R}
    (hc : 2 * c = 1) (a : A) (ha : σ a * a = 1) :
    letI := rightAlgebra (R := R) (A := A) (B := S)
    ∀ (e : (A ⊗[R] S) ≃ₐ[S] Matrix I I S),
      (∀ z : A, e (σ z ⊗ₜ 1) = (e (z ⊗ₜ 1))ᵀ) →
      let d := fun z : A => e (z ⊗ₜ 1)
      let b := algebraMap R S c
      ∀ l t, ∃ z : A, Gram (spin b d a l) (spin b d a t) (d z) := by
  let _ := rightAlgebra (R := R) (A := A) (B := S)
  intro e ht d b l t
  have hb : 2 * b = 1 := by
    unfold b
    rw [← map_ofNat (algebraMap R S) 2, ← map_mul, hc, map_one]
  have hg : (d a)ᵀ * d a = 1 := by
    unfold d
    rw [← ht, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, ha, one_mul,
      ← Algebra.TensorProduct.one_def, map_one]
  obtain ⟨m, hm⟩ := gram_exists hb hg l t
  let T := S ⊗[R] S
  let f : S →ₐ[R] T := includeLeft
  let g : S →ₐ[R] T := includeRight
  let L₁ : A →ₐ[R] Matrix I I T :=
    f.mapMatrix.comp ((e.restrictScalars R).toAlgHom.comp includeLeft)
  let L₂ : S →ₐ[R] Matrix I I T := (Algebra.ofId T _ |>.restrictScalars R).comp g
  have comm : ∀ x y, Commute (L₁ x) (L₂ y) :=
    fun x y => (Algebra.commutes (g y) (L₁ x)).symm
  let L := Algebra.TensorProduct.lift L₁ L₂ comm
  let F := L.toRingHom.comp e.symm.toRingEquiv.toRingHom
  have hs (s : S) (M : Matrix I I S) : F (s • M) = g s • F M := by
    change L (e.symm (s • M)) = g s • L (e.symm M)
    rw [map_smul, Algebra.smul_def, map_mul, right_algebraMap_apply]
    have hr : L (1 ⊗ₜ s) = L₂ s := by
      dsimp only [L]
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rw [hr, Algebra.smul_def]
    rfl
  have hz (z : A) : F (d z) = f.toRingHom.mapMatrix (d z) := by
    change L (e.symm (e (z ⊗ₜ 1))) = _
    rw [e.symm_apply_apply]
    dsimp only [L]
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  have htr (M : Matrix I I S) : F Mᵀ = (F M)ᵀ := by
    obtain ⟨w, rfl⟩ := e.surjective M
    induction w with
    | zero => simp
    | add _ _ hi hj => rw [map_add, transpose_add, map_add, hi, hj, map_add, transpose_add]
    | tmul z s =>
      rw [right_tmul (R := R), map_smul, transpose_smul, hs, hs, transpose_smul, ← ht]
      change g s • F (d (σ z)) = g s • (F (d z))ᵀ
      rw [hz, hz, show d (σ z) = (d z)ᵀ from ht z]
      rfl
  have hk := orth_map f.toRingHom hg
  have hh := gram_transport p g.toRingHom F hs htr
    (e := fun z => f.toRingHom.mapMatrix (d z)) hz hb hg hk hm
  have hfg : g.toRingHom b = f.toRingHom b := (g.commutes c).trans (f.commutes c).symm
  rw [hfg] at hh
  have hb' : 2 * f.toRingHom b = 1 := by
    rw [← map_ofNat f.toRingHom 2, ← map_mul, hb, map_one]
  have he := gram_unique hb' hh (gram_map f.toRingHom hb hg hm)
  obtain ⟨w, hw⟩ := e.surjective m
  obtain ⟨z, rfl⟩ := matrix_descend w e F hs hz (by rw [hw]; exact he)
  exact ⟨z, by unfold d at *; rw [hw]; exact hm⟩

section Reflection
variable {K : Type u} [Field K]

def reflM (w : I → K) : Matrix I I K := 1 + (-2 / (w ⬝ᵥ w)) • vecMulVec w w

theorem refl_mv (w v : I → K) :
    reflM w *ᵥ v = v + (-2 / (w ⬝ᵥ w) * (w ⬝ᵥ v)) • w := by
  rw [reflM, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
  congr 1
  ext i
  simp [mul_assoc, mul_comm]

theorem refl_orth (w : I → K) (h : w ⬝ᵥ w ≠ 0) :
    (reflM w)ᵀ * reflM w = 1 := by
  let c := -2 / (w ⬝ᵥ w)
  let m := vecMulVec w w
  have hm : m * m = (w ⬝ᵥ w) • m := by
    rw [show m = vecMulVec w w from rfl, vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have he : c + c + c * c * (w ⬝ᵥ w) = 0 := by unfold c; field_simp; ring
  change (1 + c • m)ᵀ * (1 + c • m) = 1
  rw [transpose_add, transpose_one, transpose_smul, show mᵀ = m from transpose_vecMulVec w w,
    add_mul, one_mul, mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hm,
    smul_smul, smul_smul, ← add_assoc, add_assoc 1, ← add_smul, add_assoc 1, ← add_smul,
    he, zero_smul, add_zero]

theorem refl_det (w : I → K) (h : w ⬝ᵥ w ≠ 0) : (reflM w).det = -1 := by
  rw [reflM, ← smul_vecMulVec, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow,
    dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ h]
  ring

theorem refl_fixed (w : I → K) (h : w ⬝ᵥ w ≠ 0) : Fixed (reflM w) (vec w) := by
  intro v
  have he : -2 / (w ⬝ᵥ w) * (w ⬝ᵥ v) * (w ⬝ᵥ w) = -(2 * (w ⬝ᵥ v)) := by
    field_simp
  rw [refl_mv, involute_ι]
  unfold vec
  rw [map_add, map_smul, mul_neg, add_mul, smul_mul_assoc, vec_sq, Algebra.smul_def,
    ← map_mul (algebraMap K (Cl I K)), he, map_neg, ← vec_swap]
  abel

omit [DecidableEq I] in
theorem refl_vec_unit (w : I → K) (h : w ⬝ᵥ w ≠ 0) : IsUnit (vec w) :=
  (isUnit_pow_iff (n := 2) (by decide)).mp (by rw [sq, vec_sq]; exact (isUnit_iff_ne_zero.mpr h).map _)

def Lifted (g : Matrix I I K) : Prop :=
  ∃ x : Cl I K, IsUnit x ∧ Fixed g x ∧ involute x = g.det • x

theorem lift_step {g : Matrix I I K} {w : I → K} (hw : w ⬝ᵥ w ≠ 0)
    (h : Lifted (reflM w * g)) : Lifted g := by
  obtain ⟨x, hx, hf, hi⟩ := h
  refine ⟨vec w * x, (refl_vec_unit w hw).mul hx, ?_, ?_⟩
  · have he : (reflM w)ᵀ = reflM w := by simp [reflM, transpose_vecMulVec]
    have hh := refl_orth w hw
    rw [he] at hh
    have hm := fixed_mul (refl_fixed w hw) hf
    rwa [← Matrix.mul_assoc, hh, one_mul] at hm
  · rw [map_mul, involute_ι, hi, det_mul, refl_det _ hw, neg_one_mul, neg_smul, neg_mul,
      mul_neg, neg_neg, mul_smul_comm]

theorem refl_hits (v z : I → K) (hv : v ⬝ᵥ v = 1) (hz : z ⬝ᵥ z = 1)
    (h : (v-z) ⬝ᵥ (v-z) ≠ 0) : reflM (v-z) *ᵥ v = z := by
  have he : -2 / ((v-z) ⬝ᵥ (v-z)) * ((v-z) ⬝ᵥ v) = -1 := by
    rw [div_mul_eq_mul_div, div_eq_iff h, sub_dotProduct, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, hv, hz, dotProduct_comm z v]
    ring
  rw [refl_mv, he, neg_one_smul]
  abel


theorem orth_mul {g k : Matrix I I K} (hg : gᵀ * g = 1) (hk : kᵀ * k = 1) :
    (g * k)ᵀ * (g * k) = 1 := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc gᵀ, hg, one_mul, hk]

theorem lifted_aux (h2 : (2 : K) ≠ 0) (s : Finset I) (g : Matrix I I K) (hg : gᵀ * g = 1)
    (hs : ∀ j ∉ s, g *ᵥ Pi.single j 1 = Pi.single j 1) : Lifted g := by
  induction s using Finset.induction_on generalizing g with
  | empty =>
    have he : g = 1 := by
      ext i j
      have h := hs j (by simp)
      rw [mulVec_single_one] at h
      simpa [col, Pi.single_apply, one_apply] using congrFun h i
    subst g
    exact ⟨1, isUnit_one, fun v => by simp, by simp⟩
  | @insert i s hi ih =>
    let z : I → K := Pi.single i 1
    let v := g *ᵥ z
    have hz : z ⬝ᵥ z = 1 := by simp [z]
    have hv : v ⬝ᵥ v = 1 := (orth_dot g hg z z).trans hz
    have fix (j : I) (hj : j ∉ s) (hji : j ≠ i) :
        g *ᵥ Pi.single j 1 = Pi.single j 1 ∧ z ⬝ᵥ Pi.single j 1 = 0 ∧
        v ⬝ᵥ Pi.single j 1 = 0 := by
      have h := hs j (by simp [hji, hj])
      have he : z ⬝ᵥ Pi.single j 1 = 0 := by simp [z, hji]
      exact ⟨h, he, by rw [← h]; exact (orth_dot g hg _ _).trans he⟩
    by_cases h : (v-z) ⬝ᵥ (v-z) ≠ 0
    · apply lift_step h
      apply ih _ (orth_mul (refl_orth _ h) hg)
      intro j hj
      rw [← mulVec_mulVec]
      by_cases e : j = i
      · subst j; exact refl_hits v z hv hz h
      obtain ⟨h₁, h₂, h₃⟩ := fix j hj e
      rw [h₁, refl_mv, sub_dotProduct v z (Pi.single j 1), h₂, h₃, sub_self, mul_zero, zero_smul, add_zero]
    have hp : (v - -z) ⬝ᵥ (v - -z) ≠ 0 := by
      have hsum : (v-z) ⬝ᵥ (v-z) + (v - -z) ⬝ᵥ (v - -z) = 2 * 2 := by
        simp only [sub_neg_eq_add, sub_dotProduct, dotProduct_sub, add_dotProduct,
          dotProduct_add, hv, hz]
        ring
      rw [not_ne_iff.mp h, zero_add] at hsum
      exact hsum.symm ▸ mul_ne_zero h2 h2
    have hn : z ⬝ᵥ z ≠ 0 := by rw [hz]; exact one_ne_zero
    apply lift_step hp
    apply lift_step hn
    apply ih _ (orth_mul (refl_orth _ hn) (orth_mul (refl_orth _ hp) hg))
    intro j hj
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    by_cases e : j = i
    · subst j
      change reflM z *ᵥ (reflM (v - -z) *ᵥ v) = z
      rw [refl_hits v (-z) hv (by simp [hz]) hp, refl_mv, dotProduct_neg, hz, div_one,
        mul_neg, mul_one, neg_neg, two_smul]
      abel
    obtain ⟨h₁, h₂, h₃⟩ := fix j hj e
    rw [h₁, refl_mv (v - -z), sub_neg_eq_add, add_dotProduct v z (Pi.single j 1), h₂, h₃, add_zero, mul_zero,
      zero_smul, add_zero, refl_mv, h₂, mul_zero, zero_smul, add_zero]
end Reflection

section Span
variable {D : Type u}

def Full (d : D → Matrix I I S) : Prop :=
  ∀ P : Submodule S (Matrix I I S), (∀ z, d z ∈ P) → ∀ m, m ∈ P

def pairLin : Matrix I I S →ₗ[S] Cl I S where
  toFun := pairVec
  map_add' m n := by
    simp only [pairVec_sum, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' s m := by
    simp only [pairVec_sum, RingHom.id_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.smul_sum, smul_smul]

theorem odd_span {d : D → Matrix I I S} (hd : Full d)
    (L : Cl I S →ₗ[S] Cl I S) (h : ∀ i l, L (gen S i * word d l) = 0)
    (x : Cl I S) : L (x - involute x) = 0 := by
  let P := Submodule.span S (Set.range (word d))
  have hpair (i j : I) (y : Cl I S) (hy : y ∈ P) : gen S i * gen S j * y ∈ P := by
    let E := (LinearMap.mulRight S y).comp pairLin
    rw [← pairVec_single]
    apply hd (P.comap E) _ (single i j 1)
    intro z
    change pairVec (d z) * y ∈ P
    induction hy using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨l, rfl⟩ := hw
      exact Submodule.subset_span ⟨z :: l, rfl⟩
    | zero => rw [mul_zero]; exact P.zero_mem
    | add _ _ _ _ ha hb => rw [mul_add]; exact P.add_mem ha hb
    | smul r _ _ ha => rw [mul_smul_comm]; exact P.smul_mem r ha
  have kill (i : I) (y : Cl I S) (hy : y ∈ P) : L (gen S i * y) = 0 := by
    induction hy using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨l, rfl⟩ := hw
      exact h i l
    | zero => simp
    | add _ _ _ _ ha hb => rw [mul_add, map_add, ha, hb, add_zero]
    | smul r _ _ ha => rw [mul_smul_comm, map_smul, ha, smul_zero]
  let rec even_part (l : List I) : mon S l + involute (mon S l) ∈ P := by
    match l with
    | [] =>
      rw [mon, map_one]
      have h₁ : (1 : Cl I S) ∈ P := Submodule.subset_span ⟨[], rfl⟩
      exact P.add_mem h₁ h₁
    | [i] =>
      simp only [mon, mul_one, gen, vec, involute_ι, add_neg_cancel, P.zero_mem]
    | i :: j :: l =>
      simp only [mon, map_mul, gen, vec, involute_ι, neg_mul, mul_neg, neg_neg]
      simpa only [mul_add, mul_assoc] using hpair i j _ (even_part l)
  let E : Cl I S →ₗ[S] Cl I S := L.comp (LinearMap.id - involute.toLinearMap)
  change x ∈ E.ker
  apply cl_span
  intro l
  change L (mon S l - involute (mon S l)) = 0
  cases l with
  | nil => simp [mon]
  | cons i l =>
    rw [mon, map_mul involute, show involute (gen S i) = -gen S i from involute_ι _,
      neg_mul, sub_neg_eq_add, ← mul_add]
    exact kill i _ (even_part l)

theorem gram_nonzero {K : Type u} [Field K] {d : D → Matrix I I K}
    (hd : Full d) {b : K} (hb : 2 * b = 1) {a : D} (hg : (d a)ᵀ * d a = 1)
    (hdet : (d a).det = -1) :
    ¬ ∀ (l t : List D) (i j : I), spin b d a l i * reverse (spin b d a t j) = 0 := by
  intro hz
  have h2 : (2 : K) ≠ 0 := left_ne_zero_of_mul_eq_one hb
  obtain ⟨x, hu, hx, hi⟩ := lifted_aux h2 Finset.univ (d a) hg (by simp)
  rw [hdet, neg_one_smul] at hi
  have hp : proj b (d a) x = x := sweep_id hb _ _ ((fixed_iff _ _).mp hx)
  have kill (L : Cl I K →ₗ[K] Cl I K) (h : ∀ i l, L (spin b d a l i) = 0) :
      L x = 0 := by
    have he := odd_span hd (L.comp (proj b (d a))) h x
    rw [hi, sub_neg_eq_add, LinearMap.comp_apply, map_add, hp, ← two_smul K, map_smul] at he
    calc
      L x = b • ((2 : K) • L x) := by rw [smul_smul, mul_comm, hb, one_smul]
      _ = 0 := by rw [he, smul_zero]
  have h₁ (i : I) (l : List D) : spin b d a l i * reverse x = 0 :=
    kill ((LinearMap.mulLeft K (spin b d a l i)).comp reverse) (fun j t => hz l t i j)
  have he : x * reverse x = 0 := kill (LinearMap.mulRight K (reverse x)) h₁
  have hr : reverse x = 0 := hu.mul_left_cancel (by rw [he, mul_zero])
  have hx0 : x = 0 := by rw [← reverse_reverse x, hr, map_zero]
  have h10 : (1 : Cl I K) = 0 := hu.mul_left_cancel (by rw [hx0, zero_mul, zero_mul])
  exact one_ne_zero (scalar_inj I hb (show algebraMap K _ 1 = algebraMap K _ 0 by
    rw [map_one, map_zero, h10]))
end Span



theorem split_full :
    letI := rightAlgebra (R := R) (A := A) (B := S)
    ∀ e : (A ⊗[R] S) ≃ₐ[S] Matrix I I S, Full (fun z : A => e (z ⊗ₜ 1)) := by
  let _ := rightAlgebra (R := R) (A := A) (B := S)
  intro e P h m
  obtain ⟨w, rfl⟩ := e.surjective m
  induction w with
  | zero => rw [map_zero]; exact P.zero_mem
  | add _ _ hx hy => rw [map_add]; exact P.add_mem hx hy
  | tmul a s =>
    rw [right_tmul (R := R), map_smul]
    exact P.smul_mem _ (h a)

section Coverage
variable {D : Type u}

theorem full_quot {d : D → Matrix I I S} (hd : Full d) (J : Ideal S) :
    Full (fun z => (Ideal.Quotient.mk J).mapMatrix (d z)) := by
  let q := Ideal.Quotient.mk J
  intro P hp m
  let L : Matrix I I S →ₗ[S] Matrix I I (S ⧸ J) :=
    (Ideal.Quotient.mkₐ S J).mapMatrix.toLinearMap
  choose v hv using fun i j => Ideal.Quotient.mk_surjective (m i j)
  have he : m = L (of v) := Matrix.ext fun i j => (hv i j).symm
  rw [he]
  exact hd ((P.restrictScalars S).comap L) hp _

theorem cover {d : D → Matrix I I S} (hd : Full d) {b : S} (hb : 2 * b = 1)
    {a : D} (hg : (d a)ᵀ * d a = 1) (hdet : (d a).det = -1)
    (M : List D → List D → Matrix I I S)
    (hm : ∀ l t, Gram (spin b d a l) (spin b d a t) (M l t))
    (P : Submodule S (Matrix I I S))
    (hp : ∀ x y l t, d x * M l t * d y ∈ P) : (1 : Matrix I I S) ∈ P := by
  have hall (u v : Matrix I I S) (l t : List D) : u * M l t * v ∈ P := by
    apply hd (P.comap (LinearMap.mulLeft S (u * M l t))) _ v
    intro y
    exact hd (P.comap ((LinearMap.mulRight S (d y)).comp (LinearMap.mulRight S (M l t))))
      (fun x => hp x y l t) u
  let J : Ideal S := P.comap (LinearMap.toSpanSingleton S _ (1 : Matrix I I S))
  suffices (1 : S) ∈ J by
    change (1 : S) • (1 : Matrix I I S) ∈ P at this
    rwa [one_smul] at this
  by_contra h
  obtain ⟨K, hK, hle⟩ := J.exists_le_maximal ((Ideal.ne_top_iff_one J).mpr h)
  let _ : Field (S ⧸ K) := Ideal.Quotient.field K
  let q := Ideal.Quotient.mk K
  have hb' : 2 * q b = 1 := by rw [← map_ofNat q 2, ← map_mul, hb, map_one]
  have hdet' : (q.mapMatrix (d a)).det = -1 := by rw [← q.map_det, hdet, map_neg, map_one]
  apply gram_nonzero (full_quot hd K) hb' (orth_map q hg) hdet'
  intro l t i j
  rw [← gram_map q hb hg (hm l t) i j]
  suffices M l t i j ∈ K by
    change algebraMap (S ⧸ K) _ (q (M l t i j)) = 0
    rw [show q (M l t i j) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr this, map_zero]
  apply hle
  change M l t i j • (1 : Matrix I I S) ∈ P
  rw [← sum_single_one, Finset.smul_sum]
  apply P.sum_mem
  intro k _
  simpa [single_mul_mul_single] using hall (single k i 1) (single j k 1) l t
end Coverage

theorem span_one [Module.FaithfullyFlat R S] (a : A) (B : List A → List A → A)
    {b : S} (hb : 2 * b = 1) :
    letI := rightAlgebra (R := R) (A := A) (B := S)
    ∀ e : (A ⊗[R] S) ≃ₐ[S] Matrix I I S,
      let d := fun z : A => e (z ⊗ₜ 1)
      (d a)ᵀ * d a = 1 → (d a).det = -1 →
      (∀ l t, Gram (spin b d a l) (spin b d a t) (d (B l t))) →
      (1 : A) ∈ Submodule.span R (Set.range (fun w : (A × List A) × (A × List A) =>
        w.1.1 * B w.1.2 w.2.2 * w.2.1)) := by
  let _ := rightAlgebra (R := R) (A := A) (B := S)
  intro e d hg hdet hm
  let P := Submodule.span R (Set.range (fun w : (A × List A) × (A × List A) =>
    w.1.1 * B w.1.2 w.2.2 * w.2.1))
  let L := (P.mkQ.lTensor S).comp (TensorProduct.comm R A S).toLinearMap
  let W : Submodule S (Matrix I I S) := {
    carrier := {m | ∀ s : S, L (e.symm (s • m)) = 0}
    zero_mem' := fun s => by simp
    add_mem' := fun {m n} hm hn s => by rw [smul_add, map_add, map_add, hm, hn, zero_add]
    smul_mem' := fun r _ h s => by rw [smul_smul]; exact h _ }
  have hw : (1 : Matrix I I S) ∈ W := by
    apply cover (split_full e) hb hg hdet (fun l t => d (B l t)) hm
    intro x y l t s
    let z := x * B l t * y
    have hz : P.mkQ z = 0 :=
      (Submodule.Quotient.mk_eq_zero P).mpr (Submodule.subset_span ⟨((x,l),(y,t)), rfl⟩)
    have he : d x * d (B l t) * d y = d z := by
      unfold d z
      rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul]
    rw [he, ← map_smul, e.symm_apply_apply, ← right_tmul (R := R)]
    change s ⊗ₜ[R] P.mkQ z = 0
    rw [hz, tmul_zero]
  have he := hw 1
  rw [one_smul, map_one, Algebra.TensorProduct.one_def] at he
  apply (Submodule.Quotient.mk_eq_zero P).mp
  exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff R _ (A := S) _).mp he


theorem descend_line [Module.FaithfullyFlat R S] {x b : A} {s : S}
    (h : x ⊗ₜ[R] (1 : S) = b ⊗ₜ[R] s) :
    ∃ r : R, x = r • b := by
  let P := Submodule.span R ({b} : Set A)
  have hb : P.mkQ b = 0 :=
    (Submodule.Quotient.mk_eq_zero P).mpr (Submodule.subset_span (by simp))
  have ht := congrArg ((P.mkQ.lTensor S).comp (TensorProduct.comm R A S).toLinearMap) h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
    LinearMap.lTensor_tmul, hb, tmul_zero] at ht
  have hx := (Module.FaithfullyFlat.one_tmul_eq_zero_iff R _ (A := S) _).mp ht
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero P).mp hx)
  exact ⟨r, hr.symm⟩


section Product
variable {D : Type u}

theorem gram_product {b : S} (hb : 2 * b = 1) {d : D → Matrix I I S}
    {a : D} (hg : (d a)ᵀ * d a = 1)
    (M : List D → List D → Matrix I I S)
    (hm : ∀ l t, Gram (spin b d a l) (spin b d a t) (M l t))
    (j k : List D) (Z : Matrix I I S) :
    ∃ s : S, ∀ i l : List D, M i j * Z * M k l = s • M i l := by
  have scalar (p q : I) :
      ∃ r : S, algebraMap S _ r = reverse (spin b d a j p) * spin b d a k q := by
    apply scalar_fixed hb
    have h₁ : Fixed (d a) (spin b d a j p) := fixed_proj b hg _
    have h₂ : Fixed (d a) (spin b d a k q) := fixed_proj b hg _
    have he := fixed_mul (fixed_rev hg h₁) h₂
    rwa [hg] at he
  choose r hr using scalar
  refine ⟨∑ q, ∑ p, Z p q * r p q, fun i l => ?_⟩
  ext u v
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [mul_comm _ (Z p q), mul_assoc, mul_assoc]
  congr 1
  apply scalar_inj I hb
  rw [map_mul, map_mul, hm, hm, hm, mul_assoc, ← mul_assoc
    (reverse (spin b d a j p)), ← hr, ← mul_assoc (spin b d a i u), ← Algebra.commutes, mul_assoc]

theorem descend_factor [Module.FaithfullyFlat R S] (Q : D → D → A)
    (hQ : (1 : A) ∈ Submodule.span R (Set.range (fun v : D × D => Q v.1 v.2)))
    (j k : D) (s : S) :
    letI := rightAlgebra (R := R) (A := A) (B := S)
    ∀ (e : (A ⊗[R] S) ≃ₐ[S] Matrix I I S),
    (∀ i l, e ((Q i j * Q k l) ⊗ₜ 1) = s • e (Q i l ⊗ₜ 1)) →
    ∃ r : R, ∀ i l, Q i j * Q k l = r • Q i l := by
  let _ := rightAlgebra (R := R) (A := A) (B := S)
  intro e hf
  let d : A →ₐ[R] Matrix I I S := (e.restrictScalars R).toAlgHom.comp includeLeft
  have inj : Function.Injective d := by
    intro x y h
    apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := S) A
    apply (TensorProduct.comm R S A).injective
    exact e.injective h
  have he : ∃ x, d x = s • d 1 := by
    generalize (1 : A) = y at hQ ⊢
    induction hQ using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨i,l⟩, rfl⟩ := hw
      exact ⟨_, hf i l⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨x,hx⟩ := ha
      obtain ⟨y,hy⟩ := hb
      exact ⟨x+y, by rw [map_add, hx, hy, map_add, smul_add]⟩
    | smul r _ _ h =>
      obtain ⟨x,hx⟩ := h
      exact ⟨r • x, by rw [map_smul, hx, smul_comm r s, map_smul]⟩
  obtain ⟨x,hx⟩ := he
  have he' : x ⊗ₜ[R] (1 : S) = (1 : A) ⊗ₜ[R] s := by
    apply e.injective
    rw [right_tmul (R := R) (1 : A) s, map_smul]
    exact hx
  obtain ⟨r,hr⟩ := descend_line he'
  rw [hr, map_smul, map_one] at hx
  refine ⟨r, fun i l => inj ?_⟩
  rw [show d (Q i j * Q k l) = s • d (Q i l) from hf i l, map_smul]
  simpa using congrArg (fun m => m * d (Q i l)) hx.symm

set_option maxHeartbeats 800000 in
theorem product_law [Module.FaithfullyFlat R S] {b : S} (hb : 2 * b = 1)
    (a : A) (B : List A → List A → A) :
    letI := rightAlgebra (R := R) (A := A) (B := S)
    ∀ e : (A ⊗[R] S) ≃ₐ[S] Matrix I I S,
      let d := fun z : A => e (z ⊗ₜ 1)
      let Q := fun i j : A × List A => i.1 * B i.2 j.2 * j.1
      (d a)ᵀ * d a = 1 →
      (∀ l t, Gram (spin b d a l) (spin b d a t) (d (B l t))) →
      (1 : A) ∈ Submodule.span R (Set.range (fun v : (A × List A) × (A × List A) => Q v.1 v.2)) →
      ∀ j k, ∃ r : R, ∀ i l, Q i j * Q k l = r • Q i l := by
  let _ := rightAlgebra (R := R) (A := A) (B := S)
  intro e d Q hg hm hQ j k
  obtain ⟨s,hs⟩ := gram_product hb hg (fun i l => d (B i l)) hm j.2 k.2 (d j.1 * d k.1)
  apply descend_factor Q hQ j k s e
  intro i l
  have mul (x y : A) : d (x * y) = d x * d y := by
    unfold d
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  change d (Q i j * Q k l) = s • d (Q i l)
  unfold Q
  simp only [mul]
  simpa only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul] using
    congrArg (fun m => d i.1 * m * d l.1) (hs i.2 l.2)
end Product


section Endomorphisms
variable {D : Type u}

theorem finite_frame (Q : D → D → A)
    (h : (1 : A) ∈ Submodule.span R (Set.range (fun v : D × D => Q v.1 v.2))) :
    ∃ (N : Type u) (_ : Fintype N) (c : N → R) (i j : N → D),
      ∑ n, c n • Q (i n) (j n) = 1 := by
  classical
  obtain ⟨w,hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  refine ⟨w.support, inferInstance, fun n => w n.val, fun n => n.val.1, fun n => n.val.2, ?_⟩
  exact (Finset.sum_attach w.support (fun v => w v • Q v.1 v.2)).trans hw

theorem frame_cancel [FaithfulSMul R A] (Q : D → D → A)
    {N : Type u} [Fintype N] (c : N → R) (i j : N → D)
    (h : ∑ n, c n • Q (i n) (j n) = 1)
    {r s : R} (he : ∀ u v, r • Q u v = s • Q u v) : r = s := by
  apply FaithfulSMul.algebraMap_injective R A
  have he' : r • (1 : A) = s • (1 : A) := by
    rw [← h, Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [smul_comm r, he, smul_comm s]
  simpa only [Algebra.smul_def, mul_one] using he'

theorem frame_dual [FaithfulSMul R A] (Q : D → D → A)
    (h : (1 : A) ∈ Submodule.span R (Set.range (fun v : D × D => Q v.1 v.2)))
    (hm : ∀ j k, ∃ r : R, ∀ i l, Q i j * Q k l = r • Q i l) :
    let P := Submodule.span R (Set.range Q)
    ∃ f : D → P →ₗ[R] R, ∀ (u v : P) (j k : D), u.val j * v.val k = f j v • u.val k := by
  intro P
  obtain ⟨N, inst, c, i, j, hc⟩ := finite_frame Q h
  have ex (y : D) (v : P) : ∃ r : R, ∀ x z, Q x y * v.val z = r • Q x z := by
    obtain ⟨v,hv⟩ := v
    change ∃ r : R, ∀ x z, Q x y * v z = r • Q x z
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨k, rfl⟩ := hw
      exact hm y k
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨r,hr⟩ := ha
      obtain ⟨s,hs⟩ := hb
      exact ⟨r+s, fun x z => by rw [Pi.add_apply, mul_add, hr, hs, add_smul]⟩
    | smul r _ _ ha =>
      obtain ⟨s,hs⟩ := ha
      exact ⟨r*s, fun x z => by rw [Pi.smul_apply, mul_smul_comm, hs, smul_smul]⟩
  choose f hf using ex
  let L (y : D) : P →ₗ[R] R := {
    toFun := f y
    map_add' := fun v w => by
      apply frame_cancel Q c i j hc
      intro x z
      rw [← hf, add_smul, ← hf, ← hf]
      exact mul_add _ _ _
    map_smul' := fun r v => by
      apply frame_cancel Q c i j hc
      intro x z
      rw [RingHom.id_apply, smul_eq_mul, ← hf, ← smul_smul, ← hf]
      exact mul_smul_comm _ _ _ }
  refine ⟨L, ?_⟩
  rintro ⟨u, hu⟩ v y z
  change u y * v.val z = f y v • u z
  induction hu using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x,rfl⟩ := hw
    exact hf y v x z
  | zero => simp
  | add _ _ _ _ ha hb => rw [Pi.add_apply, Pi.add_apply, add_mul, ha, hb, smul_add]
  | smul r _ _ ha => rw [Pi.smul_apply, Pi.smul_apply, smul_mul_assoc, ha, smul_comm]


theorem frame_action (Q : D → D → A)
    (ha : ∀ a i, ∃ k, ∀ j, a * Q i j = Q k j) :
    let P := Submodule.span R (Set.range Q)
    ∃ φ : A →ₐ[R] Module.End R P, ∀ a (v : P) j, (φ a v).val j = a * v.val j := by
  intro P
  have hp (a : A) (v : D → A) (hv : v ∈ P) : (fun j => a * v j) ∈ P := by
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      obtain ⟨k,hk⟩ := ha a i
      exact Submodule.subset_span ⟨k, (funext hk).symm⟩
    | zero =>
      rw [show (fun j => a * (0 : D → A) j) = 0 from funext fun _ => mul_zero _]
      exact P.zero_mem
    | add x y _ _ hx hy =>
      simpa only [Pi.add_apply, mul_add, ← Pi.add_def] using P.add_mem hx hy
    | smul r x _ hx =>
      simpa only [Pi.smul_apply, mul_smul_comm, ← Pi.smul_def] using P.smul_mem r hx
  let act (a : A) : Module.End R P := {
    toFun := fun v => ⟨_, hp a _ v.property⟩
    map_add' := fun v w => Subtype.ext (funext fun j => mul_add _ _ _)
    map_smul' := fun r v => Subtype.ext (funext fun j => mul_smul_comm _ _ _) }
  let φ : A →ₐ[R] Module.End R P := {
    toFun := act
    map_zero' := LinearMap.ext fun v => Subtype.ext (funext fun j => zero_mul _)
    map_one' := LinearMap.ext fun v => Subtype.ext (funext fun j => one_mul _)
    map_add' := fun x y => LinearMap.ext fun v => Subtype.ext (funext fun j => add_mul _ _ _)
    map_mul' := fun x y => LinearMap.ext fun v => Subtype.ext (funext fun j => mul_assoc _ _ _)
    commutes' := fun r => LinearMap.ext fun v =>
      Subtype.ext (funext fun j => (Algebra.smul_def r (v.val j)).symm) }
  exact ⟨φ, fun _ _ _ => rfl⟩

set_option maxHeartbeats 800000 in
theorem trivial_frame [FaithfulSMul R A] (Q : D → D → A)
    (ha : ∀ a i, ∃ k, ∀ j, a * Q i j = Q k j)
    (h : (1 : A) ∈ Submodule.span R (Set.range (fun v : D × D => Q v.1 v.2)))
    (hm : ∀ j k, ∃ r : R, ∀ i l, Q i j * Q k l = r • Q i l) :
    IsBrauerTrivial R A := by
  let P := Submodule.span R (Set.range Q)
  let v (i : D) : P := ⟨Q i, Submodule.subset_span ⟨i, rfl⟩⟩
  obtain ⟨N, inst, c, i, j, hc⟩ := finite_frame Q h
  obtain ⟨f,hf⟩ := frame_dual Q h hm
  obtain ⟨φ,hφ⟩ := frame_action (R := R) Q ha
  have hid (p : P) : ∑ n, c n • (f (j n) p • v (i n)) = p := by
    apply Subtype.ext
    funext k
    rw [Submodule.coe_sum, Finset.sum_apply]
    calc
      _ = ∑ n, (c n • Q (i n) (j n)) * p.val k := by
        apply Finset.sum_congr rfl
        intro n _
        rw [smul_mul_assoc]
        exact congrArg (c n • ·) (hf (v (i n)) p (j n) k).symm
      _ = _ := by rw [← Finset.sum_mul, hc, one_mul]
  let σ : P →ₗ[R] (N → R) := LinearMap.pi fun n => f (j n)
  let τ : (N → R) →ₗ[R] P := {
    toFun := fun x => ∑ n, c n • (x n • v (i n))
    map_add' := fun x y => by simp only [Pi.add_apply, add_smul, smul_add, Finset.sum_add_distrib]
    map_smul' := fun r x => by
      rw [RingHom.id_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun n _ => by
        rw [Pi.smul_apply, smul_eq_mul, ← smul_smul, smul_comm r (c n)] }
  have split : τ ∘ₗ σ = LinearMap.id := LinearMap.ext hid
  have sur : Function.Surjective τ := fun p => ⟨σ p, hid p⟩
  have inj : Function.Injective φ := by
    intro x y hxy
    have h₁ (a b : D) : x * Q a b = y * Q a b := by
      rw [show Q a b = (v a).val b from rfl, ← hφ, ← hφ, hxy]
    calc
      x = x * (∑ n, c n • Q (i n) (j n)) := by rw [hc, mul_one]
      _ = y * (∑ n, c n • Q (i n) (j n)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by rw [mul_smul_comm, h₁, mul_smul_comm]
      _ = y := by rw [hc, mul_one]
  have faithful : FaithfulSMul R P := by
    constructor
    intro r s hrs
    apply FaithfulSMul.algebraMap_injective R A
    apply inj
    rw [φ.commutes, φ.commutes]
    exact LinearMap.ext hrs
  refine ⟨P, inferInstance, inferInstance, Module.Projective.of_split σ τ split,
    Module.Finite.of_surjective τ sur, faithful, ⟨AlgEquiv.ofBijective φ ⟨inj, ?_⟩⟩⟩
  intro F
  refine ⟨∑ n, c n • (F (v (i n))).val (j n), ?_⟩
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  funext k
  rw [hφ, Finset.sum_mul]
  conv => rhs; rw [← hid p, map_sum, Submodule.coe_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro n _
  rw [smul_mul_assoc, hf, map_smul, map_smul]
  rfl
end Endomorphisms


set_option maxHeartbeats 800000 in
theorem improper_trivial [Module.FaithfullyFlat R S] [IsAzumaya R A]
    (p : I) (h2 : IsUnit (2 : R)) (σ : A → A) (a : A) (ha : σ a * a = 1) :
    letI := rightAlgebra (R := R) (A := A) (B := S)
    ∀ e : (A ⊗[R] S) ≃ₐ[S] Matrix I I S,
      (∀ z : A, e (σ z ⊗ₜ 1) = (e (z ⊗ₜ 1))ᵀ) →
      (e (a ⊗ₜ 1)).det = -1 → IsBrauerTrivial R A := by
  let _ := rightAlgebra (R := R) (A := A) (B := S)
  intro e ht hdet
  obtain ⟨c,hc⟩ := isUnit_iff_exists_inv.mp h2
  let b := algebraMap R S c
  have hb : 2 * b = 1 := by
    unfold b
    rw [← map_ofNat (algebraMap R S) 2, ← map_mul, hc, map_one]
  have hg : (e (a ⊗ₜ 1))ᵀ * e (a ⊗ₜ 1) = 1 := by
    rw [← ht, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, ha, one_mul,
      ← Algebra.TensorProduct.one_def, map_one]
  choose B hB using descend_gram p σ hc a ha e ht
  have h := span_one a B hb e hg hdet hB
  have hm := product_law hb a B e hg hB h
  let Q := fun i j : A × List A => i.1 * B i.2 j.2 * j.1
  apply trivial_frame Q _ h hm
  intro x i
  exact ⟨(x * i.1, i.2), fun j => by simp only [Q, mul_assoc]⟩

end OrthogonalDescent

theorem OMA.solution : type_of% @OMA.S_mo_308142.main := by
  intro R A _ _ _ _ _ h2 σ _ hn a ha S _ f hf n hn'
  let _ := f.toAlgebra
  let _ := Algebra.TensorProduct.rightAlgebra (R := R) (A := A) (B := S)
  intro e ht
  have : Module.FaithfullyFlat R S := RingHom.faithfullyFlat_algebraMap_iff.mp hf
  let p : Fin n := ⟨0, Nat.pos_of_ne_zero hn'⟩
  rcases OrthogonalDescent.det_sign h2 p σ a ha e ht with h | h
  · exact h
  exact (hn (OrthogonalDescent.improper_trivial p h2 σ a ha e ht h)).elim
