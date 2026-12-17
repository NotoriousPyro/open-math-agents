import OMAReductions.R_mo_339013_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/604132617e032befc1b9a7001303dba270606fce/proofs/mo-339013.lean (via LTS Wiki)

open scoped TensorProduct InnerProductSpace
open CategoryTheory

namespace OMA.Virasoro

open OMA.S_mo_339013

noncomputable section

private lemma desc_mem {V : Type} [AddCommGroup V] [Module ℂ V]
    (L : ℤ → Module.End ℂ V) (v : V) (w : List ℕ) :
    descendant L v w ∈ cyclic L v :=
  Submodule.subset_span ⟨w, rfl⟩

private lemma cyclic_closed {V : Type} [AddCommGroup V] [Module ℂ V]
    (L : ℤ → Module.End ℂ V) (c h : ℝ) (v : V)
    (rel : ∀ m n x, L m (L n x) - L n (L m x) =
      ((m : ℂ) - (n : ℂ)) • L (m + n) x + (centralTerm m n * (c : ℂ)) • x)
    (kill : ∀ n : ℤ, 0 < n → L n v = 0) (energy : L 0 v = (h : ℂ) • v) :
    ∀ n x, x ∈ cyclic L v → L n x ∈ cyclic L v := by
  have neg (k : ℕ) (x : V) (hx : x ∈ cyclic L v) :
      L (-(k : ℤ) - 1) x ∈ cyclic L v := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨w, rfl⟩ := hy
        exact desc_mem L v (k :: w)
    | zero => simp
    | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
    | smul a x _ hx => simpa only [map_smul] using Submodule.smul_mem _ a hx
  have gen (w : List ℕ) (n : ℤ) : L n (descendant L v w) ∈ cyclic L v := by
    induction w generalizing n with
    | nil =>
        change L n v ∈ cyclic L v
        rcases lt_trichotomy n 0 with hn | rfl | hn
        · have hk : -(((-n - 1).toNat : ℕ) : ℤ) - 1 = n := by omega
          rw [← hk]
          exact neg _ _ (desc_mem L v [])
        · rw [energy]
          exact Submodule.smul_mem _ _ (desc_mem L v [])
        · rw [kill n hn]
          exact Submodule.zero_mem _
    | cons k w ih =>
        let j : ℤ := -(k : ℤ) - 1
        change L n (L j (descendant L v w)) ∈ cyclic L v
        rw [sub_eq_iff_eq_add.mp (rel n j (descendant L v w))]
        exact Submodule.add_mem _
          (Submodule.add_mem _ (Submodule.smul_mem _ _ (ih _))
            (Submodule.smul_mem _ _ (desc_mem L v w))) (neg k _ (ih n))
  intro n x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      exact gen w n
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | smul a x _ hx => simpa only [map_smul] using Submodule.smul_mem _ a hx

private lemma generated_induction (X : HighestWeightModule) {P : X.V → Prop}
    (gen : ∀ w, P (descendant X.L X.topVector w)) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (a : ℂ) x, P x → P (a • x)) (x : X.V) : P x := by
  have hx : x ∈ cyclic X.L X.topVector := by rw [X.generated]; trivial
  exact Submodule.span_induction (fun _ ⟨w, hw⟩ => hw ▸ gen w) zero
    (fun x y _ _ => add x y) (fun a x _ => smul a x) hx

private lemma desc_map {V U : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] {L : ℤ → Module.End ℂ V}
    {K : ℤ → Module.End ℂ U} (f : V →ₗ[ℂ] U)
    (hf : ∀ n x, f (L n x) = K n (f x)) (v : V) (w : List ℕ) :
    f (descendant L v w) = descendant K (f v) w := by
  induction w with
  | nil => rfl
  | cons n w ih => simp only [descendant, hf, ih]

private lemma inner_cons (X : HighestWeightModule) (n : ℕ) (w : List ℕ) :
    ⟪X.topVector, descendant X.L X.topVector (n :: w)⟫_ℂ = 0 := by
  rw [descendant, show -(n : ℤ) - 1 = -((n : ℤ) + 1) by ring, ← X.adjoint,
    X.positive_kills _ (by omega), inner_zero_left]

private lemma topInner_ne (X : HighestWeightModule) :
    ⟪X.topVector, X.topVector⟫_ℂ ≠ 0 :=
  fun h => X.top_ne_zero (inner_self_eq_zero.mp h)

private lemma detects (X : HighestWeightModule) (x : X.V)
    (hx : ∀ w, ⟪descendant X.L X.topVector w, x⟫_ℂ = 0) : x = 0 := by
  suffices h : ⟪x, x⟫_ℂ = 0 from inner_self_eq_zero.mp h
  exact generated_induction X (P := fun y => ⟪y, x⟫_ℂ = 0) hx (by simp)
    (fun _ _ ha hb => by simp [ha,hb]) (fun _ _ ha => by simp [ha]) x

-- The diagonal cyclic space pairs words, including all their linear relations.
private theorem normalized (X Y : HighestWeightModule) (hc : X.c = Y.c) (hh : X.h = Y.h) :
    ∃ e : X ≅ Y, e.hom.linear X.topVector = Y.topVector := by
  let L : ℤ → Module.End ℂ (X.V × Y.V) := fun n => (X.L n).prodMap (Y.L n)
  let v : X.V × Y.V := (X.topVector,Y.topVector)
  let W := cyclic L v
  have stable : ∀ n z, z ∈ W → L n z ∈ W := by
    apply cyclic_closed L X.c X.h v
    · intro m n z
      apply Prod.ext
      · exact X.relations m n z.1
      · rw [hc]
        exact Y.relations m n z.2
    · intro n hn
      exact Prod.ext (X.positive_kills n hn) (Y.positive_kills n hn)
    · apply Prod.ext
      · exact X.energy_top
      · rw [hh]
        exact Y.energy_top
  have fst_word (w : List ℕ) : (descendant L v w).1 = descendant X.L X.topVector w :=
    desc_map (LinearMap.fst ℂ X.V Y.V) (L := L) (K := X.L) (fun _ _ => rfl) v w
  have snd_word (w : List ℕ) : (descendant L v w).2 = descendant Y.L Y.topVector w :=
    desc_map (LinearMap.snd ℂ X.V Y.V) (L := L) (K := Y.L) (fun _ _ => rfl) v w
  let a := ⟪X.topVector, X.topVector⟫_ℂ
  let b := ⟪Y.topVector, Y.topVector⟫_ℂ
  have top (z : X.V × Y.V) (hz : z ∈ W) :
      ⟪X.topVector, z.1⟫_ℂ * b = ⟪Y.topVector, z.2⟫_ℂ * a := by
    induction hz using Submodule.span_induction with
    | mem z h =>
      obtain ⟨w,rfl⟩ := h
      rw [fst_word, snd_word]
      cases w with
      | nil => exact mul_comm a b
      | cons i l => rw [inner_cons, inner_cons, zero_mul, zero_mul]
    | zero => simp
    | add x y _ _ hx hy => simp only [Prod.fst_add, Prod.snd_add, inner_add_right, add_mul, hx, hy]
    | smul c x _ hx => simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, mul_assoc, hx]
  have pair (w : List ℕ) (z : X.V × Y.V) (hz : z ∈ W) :
      ⟪descendant X.L X.topVector w, z.1⟫_ℂ * b =
        ⟪descendant Y.L Y.topVector w, z.2⟫_ℂ * a := by
    induction w generalizing z with
    | nil => exact top z hz
    | cons i w ih =>
      rw [descendant, descendant, X.adjoint, Y.adjoint]
      exact ih _ (stable _ _ hz)
  let f : W →ₗ[ℂ] X.V := (LinearMap.fst ℂ X.V Y.V).comp W.subtype
  let g : W →ₗ[ℂ] Y.V := (LinearMap.snd ℂ X.V Y.V).comp W.subtype
  have fi : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    change z.val.1 = 0 at hz
    apply Subtype.ext
    refine Prod.ext hz (detects Y z.val.2 ?_)
    intro w
    have hp := pair w _ z.property
    rw [hz, inner_zero_right, zero_mul] at hp
    exact (mul_eq_zero.mp hp.symm).resolve_right (topInner_ne X)
  have gi : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    change z.val.2 = 0 at hz
    apply Subtype.ext
    refine Prod.ext (detects X z.val.1 ?_) hz
    intro w
    have hp := pair w _ z.property
    rw [hz, inner_zero_right, zero_mul] at hp
    exact (mul_eq_zero.mp hp).resolve_right (topInner_ne Y)
  have fs : Function.Surjective f := by
    rw [← LinearMap.range_eq_top]
    apply top_unique
    rw [← X.generated]
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact ⟨⟨_,desc_mem L v w⟩,fst_word w⟩
  have gs : Function.Surjective g := by
    rw [← LinearMap.range_eq_top]
    apply top_unique
    rw [← Y.generated]
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact ⟨⟨_,desc_mem L v w⟩,snd_word w⟩
  let e := (LinearEquiv.ofBijective f ⟨fi,fs⟩).symm.trans (LinearEquiv.ofBijective g ⟨gi,gs⟩)
  have eg (z : W) : e (f z) = g z := by
    change LinearEquiv.ofBijective g ⟨gi,gs⟩ ((LinearEquiv.ofBijective f ⟨fi,fs⟩).symm
      ((LinearEquiv.ofBijective f ⟨fi,fs⟩) z)) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have modes (n : ℤ) (x : X.V) : e (X.L n x) = Y.L n (e x) := by
    obtain ⟨z,rfl⟩ := fs x
    rw [eg]
    exact eg ⟨_,stable n _ z.property⟩
  let i : X ≅ Y :=
    { hom := ⟨e.toLinearMap, modes, fun x => by simp [hc]⟩
      inv := ⟨e.symm.toLinearMap, fun n y => e.injective (by
        change e (e.symm (Y.L n y)) = e (X.L n (e.symm y))
        rw [modes, e.apply_symm_apply, e.apply_symm_apply]), fun y => by simp [hc]⟩
      hom_inv_id := by
        change (Intertwiner.mk _ _ _) = (Intertwiner.mk _ _ _)
        congr 1
        exact LinearMap.ext (fun x => e.symm_apply_apply x)
      inv_hom_id := by
        change (Intertwiner.mk _ _ _) = (Intertwiner.mk _ _ _)
        congr 1
        exact LinearMap.ext (fun y => e.apply_symm_apply y) }
  exact ⟨i, eg ⟨v,desc_mem L v []⟩⟩

end
end OMA.Virasoro

theorem OMA.solution : OMA.R_mo_339013_R1.H3 := OMA.Virasoro.normalized
