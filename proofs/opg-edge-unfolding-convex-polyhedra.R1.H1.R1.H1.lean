import OMAReductions.R_opg_edge_unfolding_convex_polyhedra_R1_H1_R1

-- Credit: @longvvy

/-!
# Star unfolding of a triangular bipyramid

Radon's partition singles out the two poles U,V and the three equatorial
vertices A,B,C. Cut the four edges incident to C. Lay out the two faces
on AB first and attach the remaining four by Gram–Schmidt hinges.

The distance between any two placed vertices is at least their spatial
distance. For the remote pole and a copy of C this follows from the
squared distance between the two planar Radon combinations (`across`).
The inequality persists on the convex hulls of the face graphs, so a
common planar point has just one spatial preimage. An interior intersection
would then violate the supporting inequality of one of the two facets.
-/

open OMA.S_opg_edge_unfolding_convex_polyhedra
open scoped RealInnerProductSpace

namespace Bipyramid

private lemma two_le {P : ConvexPolyhedron} {S T : Finset Point3}
    (hs : S ⊆ P.vertices) (ht : T ⊆ P.vertices) (hd : Disjoint S T)
    {p : Point3} (hp : p ∈ convexHull ℝ (S : Set Point3))
    (hq : p ∈ convexHull ℝ (T : Set Point3)) : 2 ≤ S.card := by
  by_contra! h
  have h0 : S.card ≠ 0 := by
    intro he
    rw [Finset.card_eq_zero.mp he] at hp
    simp at hp
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
  simp at hp
  subst p
  apply P.vertices_extreme x (hs (by simp))
  refine convexHull_mono ?_ hq
  intro y hy
  exact Finset.mem_erase.mpr ⟨fun he => Finset.disjoint_left.mp hd (by simp [he]) hy, ht hy⟩

private lemma partition5 (P : ConvexPolyhedron) (hc : P.vertices.card = 5) :
    ∃ S T : Finset Point3, S.card = 2 ∧ T.card = 3 ∧ Disjoint S T ∧ P.vertices = S ∪ T ∧
      (convexHull ℝ (S : Set Point3) ∩ convexHull ℝ (T : Set Point3)).Nonempty := by
  classical
  let f : P.vertices → Point3 := Subtype.val
  have hi : ¬AffineIndependent ℝ f := by
    rw [← finrank_vectorSpan_le_iff_not_affineIndependent ℝ f (n := 3)]
    · simpa using Submodule.finrank_le (vectorSpan ℝ (Set.range f))
    · simp [hc]
  obtain ⟨I,p,hp,hq⟩ := Convex.radon_partition hi
  let S := P.vertices.filter (fun x => ∃ i ∈ I, f i = x)
  let T := P.vertices \ S
  have hs : S ⊆ P.vertices := Finset.filter_subset _ _
  have ht : T ⊆ P.vertices := Finset.sdiff_subset
  have hd : Disjoint S T := Finset.disjoint_left.mpr fun _ h k => (Finset.mem_sdiff.mp k).2 h
  have hu : P.vertices = S ∪ T := (Finset.union_sdiff_of_subset hs).symm
  have hp' : p ∈ convexHull ℝ (S : Set Point3) := by
    refine convexHull_mono ?_ hp
    rintro _ ⟨i,hi',rfl⟩
    exact Finset.mem_filter.mpr ⟨i.property,i,hi',rfl⟩
  have hq' : p ∈ convexHull ℝ (T : Set Point3) := by
    refine convexHull_mono ?_ hq
    rintro _ ⟨i,hi',rfl⟩
    refine Finset.mem_sdiff.mpr ⟨i.property, ?_⟩
    intro h
    obtain ⟨j,hj,he⟩ := (Finset.mem_filter.mp h).2
    exact hi' ((Subtype.ext he : j = i) ▸ hj)
  have h1 := two_le hs ht hd hp' hq'
  have h2 := two_le ht hs hd.symm hq' hp'
  rw [hu, Finset.card_union_of_disjoint hd] at hc
  by_cases h : S.card = 2
  · exact ⟨S,T,h,by omega,hd,hu,p,hp',hq'⟩
  · exact ⟨T,S,by omega,by omega,hd.symm,hu.trans (Finset.union_comm _ _),p,hq',hp'⟩

private lemma noncol {P : ConvexPolyhedron} {X Y Z : Point3}
    (hx : X ∈ P.vertices) (hy : Y ∈ P.vertices) (hz : Z ∈ P.vertices)
    (hxy : X ≠ Y) (hxz : X ≠ Z) (hyz : Y ≠ Z) :
    ¬ Collinear ℝ ({X,Y,Z} : Set Point3) := by
  have aux : ∀ {a b c : Point3}, a ∈ P.vertices → b ∈ P.vertices → c ∈ P.vertices →
      a ≠ b → c ≠ b → Wbtw ℝ a b c → False := by
    intro a b c ha hb hc hab hcb h
    apply P.vertices_extreme b hb
    have h' := h.mem_segment
    rw [← convexHull_pair] at h'
    exact convexHull_mono (by simp [Set.insert_subset_iff,ha,hc,hab,hcb]) h'
  intro h
  rcases h.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact aux hx hy hz hxy hyz.symm h
  · exact aux hy hz hx hyz hxz h
  · exact aux hz hx hy hxz.symm hxy.symm h

private lemma normal (X Y Z : Point3) (hXY : X ≠ Y) (hXZ : X ≠ Z) :
    ∃ n : Point3, n ≠ 0 ∧ ⟪n,Y⟫ = ⟪n,X⟫ ∧ ⟪n,Z⟫ = ⟪n,X⟫ := by
  let U : Submodule ℝ Point3 := Submodule.span ℝ {Y - X, Z - X}
  have hU_le2 : Module.finrank ℝ U ≤ 2 := by
    have h1 : U = Submodule.span ℝ ({Y - X} : Set Point3) ⊔ Submodule.span ℝ ({Z - X} : Set Point3) := by
      rw [← Submodule.span_union]; rfl
    rw [h1]
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {Y - X}) (Submodule.span ℝ {Z - X})
    have h3 : Module.finrank ℝ (Submodule.span ℝ {Y - X}) = 1 :=
      finrank_span_singleton (sub_ne_zero.mpr hXY.symm)
    have h4 : Module.finrank ℝ (Submodule.span ℝ {Z - X}) = 1 :=
      finrank_span_singleton (sub_ne_zero.mpr hXZ.symm)
    omega
  have horth_pos : 0 < Module.finrank ℝ Uᗮ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal U
    rw [finrank_euclideanSpace_fin] at hsum; omega
  have horth_ne : Uᗮ ≠ ⊥ := fun h => by rw [h, finrank_bot] at horth_pos; omega
  obtain ⟨n₀, hn₀_orth, hn₀_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  have hn₀_Y : ⟪n₀, Y - X⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_insert (Y - X) _)) hn₀_orth
  have hn₀_Z : ⟪n₀, Z - X⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) hn₀_orth
  rw [inner_sub_right] at hn₀_Y hn₀_Z
  exact ⟨n₀, hn₀_ne0, sub_eq_zero.mp hn₀_Y, sub_eq_zero.mp hn₀_Z⟩

private structure Five (P : ConvexPolyhedron) : Prop where
  card : P.vertices.card = 5
  tri : ∀ F ∈ facets P, F.card = 3

variable {P : ConvexPolyhedron} {X Y Z W D : Point3}

private lemma Five.four (h : Five P) (hv : P.vertices = {X,Y,Z,W,D}) :
    ({X,Y,Z,W} : Finset Point3).card = 4 := by
  have h1 := h.card
  have he : P.vertices = insert D ({X,Y,Z,W} : Finset Point3) := by
    rw [hv]; ext; simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm]
  rw [he] at h1
  have h2 := Finset.card_insert_le D ({X,Y,Z,W} : Finset Point3)
  have h3 := Finset.card_insert_le X ({Y,Z,W} : Finset Point3)
  have h4 := Finset.card_insert_le Y ({Z,W} : Finset Point3)
  have h5 := Finset.card_insert_le Z ({W} : Finset Point3)
  simp only [Finset.card_singleton] at h5
  omega

private lemma Five.ne (h : Five P) (hv : P.vertices = {X,Y,Z,W,D}) : X ≠ Y := by
  intro he
  have hc := h.four hv
  rw [he, Finset.insert_idem] at hc
  have h4 := Finset.card_insert_le Y ({Z,W} : Finset Point3)
  have h5 := Finset.card_insert_le Z ({W} : Finset Point3)
  simp only [Finset.card_singleton] at h5
  omega

private lemma Five.off (h : Five P) (hv : P.vertices = {X,Y,Z,W,D})
    {n : Point3} (hn : n ≠ 0) {c : ℝ}
    (hx : ⟪n,X⟫ = c) (hy : ⟪n,Y⟫ = c) (hz : ⟪n,Z⟫ = c) : ⟪n,W⟫ ≠ c := by
  classical
  intro hw
  suffices aux : ∀ (v : Point3) (b : ℝ), v ≠ 0 → ⟪v,X⟫ = b → ⟪v,Y⟫ = b →
      ⟪v,Z⟫ = b → ⟪v,W⟫ = b → ⟪v,D⟫ ≤ b → False by
    rcases le_total ⟪n,D⟫ c with hd|hd
    · exact aux n c hn hx hy hz hw hd
    · exact aux (-n) (-c) (neg_ne_zero.mpr hn) (by simp [hx]) (by simp [hy])
        (by simp [hz]) (by simp [hw]) (by simpa using hd)
  intro v b hv0 ex ey ez ew ed
  let F := P.vertices.filter (fun x => ⟪v,x⟫ = b)
  have sub : ({X,Y,Z,W} : Finset Point3) ⊆ F := by
    simp [F,hv,Finset.insert_subset_iff,ex,ey,ez,ew]
  have hc := Finset.card_le_card sub
  rw [h.four hv] at hc
  have hxy := h.ne hv
  have hxz : X ≠ Z := h.ne (W := W) (D := D) (Z := Y) (by rw [hv, Finset.insert_comm Y Z])
  have hyz : Y ≠ Z := h.ne (W := W) (D := D) (Z := X) (by
    rw [hv]; ext; simp only [Finset.mem_insert, Finset.mem_singleton, or_left_comm])
  have hf : IsFacet P F := by
    refine ⟨Finset.filter_subset _ _, v,hv0,b,?_,rfl,by omega,?_⟩
    · rw [hv]
      simp [ex,ey,ez,ew,ed]
    · intro col
      apply noncol (P := P) (by rw [hv]; simp) (by rw [hv]; simp) (by rw [hv]; simp)
        hxy hxz hyz
      exact col.subset (by simp [Set.insert_subset_iff,F,hv,ex,ey,ez])
  have := h.tri F (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hf.1,hf⟩)
  omega

variable {U V A B C : Point3}

private structure Shape (P : ConvexPolyhedron) (U V A B C : Point3) extends Five P where
  verts : P.vertices = {U,V,A,B,C}
  p : ℝ
  q : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  hp : 0 < p
  hq : 0 < q
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  sum1 : p + q = 1
  sum2 : a + b + c = 1
  eq : p • U + q • V = a • A + b • B + c • C

private lemma Five.weight (h : Five P) (hv : P.vertices = {X,Y,Z,W,D})
    {x y z w d : ℝ} (hs : x + y + z + w + d = 0)
    (he : x • X + y • Y + z • Z + w • W + d • D = 0)
    (hw : w ≠ 0) : d ≠ 0 := by
  intro hd
  have hxy := h.ne hv
  have hxz : X ≠ Z := h.ne (W := W) (D := D) (Z := Y) (by rw [hv, Finset.insert_comm Y Z])
  obtain ⟨n,hn,hy,hz⟩ := normal X Y Z hxy hxz
  have ht := congrArg (fun r : Point3 => ⟪n,r⟫) he
  simp only [inner_add_right,inner_smul_right,hy,hz,inner_zero_right,hd,zero_mul] at ht
  apply h.off hv hn rfl hy hz
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show w * (⟪n,W⟫ - ⟪n,X⟫) = 0 by
    linear_combination ht - (⟪n,X⟫) * hs + (⟪n,X⟫) * hd)).resolve_left hw

set_option maxHeartbeats 800000 in
private lemma shape_exists (h : Five P) :
    ∃ U V A B C, Nonempty (Shape P U V A B C) := by
  obtain ⟨S,T,hs,ht,_,hu,r,h1,h2⟩ := partition5 P h.card
  obtain ⟨U,V,huv,rfl⟩ := Finset.card_eq_two.mp hs
  obtain ⟨A,B,C,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp ht
  have hv : P.vertices = {U,V,A,B,C} := by
    rw [hu]; ext; simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]; tauto
  obtain ⟨f,hf,hfs,hfr⟩ := Finset.mem_convexHull'.mp h1
  obtain ⟨g,hg,hgs,hgr⟩ := Finset.mem_convexHull'.mp h2
  rw [Finset.sum_pair huv] at hfs hfr
  rw [Finset.sum_insert (by simp [hab,hac]),Finset.sum_pair hbc] at hgs hgr
  have he := hfr.trans hgr.symm
  have hp : f U ≠ 0 := by
    intro h0
    have hf1 : f V ≠ 0 := by linarith
    exact h.weight (by
        rw [hv]; ext
        simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm] : P.vertices = {A,B,C,V,U})
      (x := -g A) (y := -g B) (z := -g C) (w := f V) (d := f U)
      (by linarith) (by rw [← sub_eq_zero] at he; simp only [neg_smul]; rw [← he]; abel) hf1 h0
  refine ⟨U,V,A,B,C,⟨h,hv,f U,f V,g A,g B,g C,
    lt_of_le_of_ne (hf U (by simp)) hp.symm,?_,?_,?_,?_,hfs,by linarith,by rw [he,add_assoc]⟩⟩
  · apply lt_of_le_of_ne (hf V (by simp))
    intro h0
    apply h.weight (by
        rw [hv]; ext
        simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm] : P.vertices = {A,B,C,U,V})
      (x := -g A) (y := -g B) (z := -g C) (w := f U) (d := f V)
      (by linarith) (by rw [← sub_eq_zero] at he; simp only [neg_smul]; rw [← he]; abel) hp
    linarith
  · apply lt_of_le_of_ne (hg A (by simp))
    intro h0
    apply h.weight (by
        rw [hv]; ext
        simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm] : P.vertices = {V,B,C,U,A})
      (x := f V) (y := -g B) (z := -g C) (w := f U) (d := -g A)
      (by linarith) (by rw [← sub_eq_zero] at he; simp only [neg_smul]; rw [← he]; abel) hp
    linarith
  · apply lt_of_le_of_ne (hg B (by simp))
    intro h0
    apply h.weight (by
        rw [hv]; ext
        simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm] : P.vertices = {V,A,C,U,B})
      (x := f V) (y := -g A) (z := -g C) (w := f U) (d := -g B)
      (by linarith) (by rw [← sub_eq_zero] at he; simp only [neg_smul]; rw [← he]; abel) hp
    linarith
  · apply lt_of_le_of_ne (hg C (by simp))
    intro h0
    apply h.weight (by
        rw [hv]; ext
        simp only [Finset.mem_insert, Finset.mem_singleton, or_left_comm] : P.vertices = {V,A,B,U,C})
      (x := f V) (y := -g A) (z := -g B) (w := f U) (d := -g C)
      (by linarith) (by rw [← sub_eq_zero] at he; simp only [neg_smul]; rw [← he]; abel) hp
    linarith

private noncomputable def Shape.flip (s : Shape P U V A B C) : Shape P V U A B C :=
  ⟨s.toFive, by rw [s.verts, Finset.insert_comm],s.q,s.p,s.a,s.b,s.c,
    s.hq,s.hp,s.ha,s.hb,s.hc,by rw [add_comm,s.sum1],s.sum2,by rw [add_comm,s.eq]⟩

private noncomputable def Shape.swap (s : Shape P U V A B C) : Shape P U V B A C :=
  ⟨s.toFive, by rw [s.verts, Finset.insert_comm A B],s.p,s.q,s.b,s.a,s.c,
    s.hp,s.hq,s.hb,s.ha,s.hc,s.sum1,by rw [add_comm s.b,s.sum2],
    by rw [s.eq,add_comm (s.b • B)]⟩

private noncomputable def Shape.turn (s : Shape P U V A B C) : Shape P U V B C A :=
  ⟨s.toFive, (by
        rw [s.verts]; ext
        simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm] : P.vertices = {U,V,B,C,A}),s.p,s.q,s.b,s.c,s.a,
    s.hp,s.hq,s.hb,s.hc,s.ha,s.sum1,by linarith [s.sum2],by rw [s.eq]; abel⟩

private lemma Shape.balance (s : Shape P U V A B C) (n : Point3) (t : ℝ) :
    s.p * (⟪n,U⟫ - t) + s.q * (⟪n,V⟫ - t) =
      s.a * (⟪n,A⟫ - t) + s.b * (⟪n,B⟫ - t) + s.c * (⟪n,C⟫ - t) := by
  have h := congrArg (fun r : Point3 => ⟪n,r⟫) s.eq
  simp only [inner_add_right,inner_smul_right] at h
  linear_combination h - t * s.sum1 + t * s.sum2

private lemma Shape.facet (s : Shape P U V A B C) : IsFacet P {U,A,B} := by
  have hu := s.verts
  have hua := s.toFive.ne (by
        rw [hu]; ext
        simp only [Finset.mem_insert, Finset.mem_singleton, or_left_comm] : P.vertices = {U,A,V,B,C})
  have hub := s.toFive.ne (by
        rw [hu]; ext
        simp only [Finset.mem_insert, Finset.mem_singleton, or_left_comm] : P.vertices = {U,B,V,A,C})
  have hab := s.toFive.ne (by
        rw [hu]; ext
        simp only [Finset.mem_insert, Finset.mem_singleton, or_left_comm] : P.vertices = {A,B,U,V,C})
  obtain ⟨n,hn,ha,hb⟩ := normal U A B hua hub
  have hv := s.toFive.off (by
        rw [hu]; ext
        simp only [Finset.mem_insert, Finset.mem_singleton, or_left_comm] : P.vertices = {U,A,B,V,C}) hn rfl ha hb
  obtain ⟨m,hm,hma,hmb,hmv⟩ : ∃ m : Point3, m ≠ 0 ∧ ⟪m,A⟫ = ⟪m,U⟫ ∧
      ⟪m,B⟫ = ⟪m,U⟫ ∧ ⟪m,V⟫ < ⟪m,U⟫ := by
    rcases lt_or_gt_of_ne hv with h|h
    · exact ⟨n,hn,ha,hb,h⟩
    · exact ⟨-n,neg_ne_zero.mpr hn,by simp [ha],by simp [hb],by simpa using h⟩
  have hmc : ⟪m,C⟫ < ⟪m,U⟫ := by
    have h := s.balance m ⟪m,U⟫
    simp only [hma,hmb,sub_self,mul_zero,zero_add] at h
    exact sub_neg.mp (neg_of_mul_neg_right
      (h ▸ mul_neg_of_pos_of_neg s.hq (sub_neg.mpr hmv) :
        s.c * (⟪m,C⟫ - ⟪m,U⟫) < 0) s.hc.le)
  refine ⟨by rw [hu]; simp [Finset.insert_subset_iff],m,hm,⟪m,U⟫,?_,?_,?_,?_⟩
  · rw [hu]; simp [hma,hmb,hmv.le,hmc.le]
  · rw [hu]
    simp [Finset.filter_insert,Finset.filter_singleton,hma,hmb,hmv.ne,hmc.ne]
  · rw [Finset.card_insert_of_notMem (by simp [hua,hub]),Finset.card_pair hab]
  · simpa using noncol (P := P) (by rw [hu]; simp) (by rw [hu]; simp)
      (by rw [hu]; simp) hua hub hab

set_option maxHeartbeats 600000 in
private lemma Shape.classify (s : Shape P U V A B C) {F : Finset Point3} (hf : F ∈ facets P) :
    F = {U,A,B} ∨ F = {U,B,C} ∨ F = {U,C,A} ∨
    F = {V,A,B} ∨ F = {V,B,C} ∨ F = {V,C,A} := by
  classical
  have hcard := s.tri F hf
  obtain ⟨hs,n,hn,t,hl,he,_⟩ := (Finset.mem_filter.mp hf).2
  have hv := s.verts
  have hm : ∀ x ∈ P.vertices, x ∈ F ↔ ⟪n,x⟫ = t := by
    intro x hx
    rw [he]; simp [hx]
  have hbal := s.balance n t
  have hu := hl U (by rw [hv]; simp)
  have hv' := hl V (by rw [hv]; simp)
  have ha := hl A (by rw [hv]; simp)
  have hb := hl B (by rw [hv]; simp)
  have hc := hl C (by rw [hv]; simp)
  have h1 : V ∉ F ∨ U ∉ F := by
    by_contra! h
    have ev := (hm V (by rw [hv]; simp)).mp h.1
    have eu := (hm U (by rw [hv]; simp)).mp h.2
    have ea : ⟪n,A⟫ = t := by
      by_contra ne
      rw [eu,ev] at hbal
      linarith only [hbal,mul_neg_of_pos_of_neg s.ha (sub_neg.mpr (lt_of_le_of_ne ha ne)),
        mul_nonpos_of_nonneg_of_nonpos s.hb.le (sub_nonpos.mpr hb),
        mul_nonpos_of_nonneg_of_nonpos s.hc.le (sub_nonpos.mpr hc)]
    have eb : ⟪n,B⟫ ≠ t := s.toFive.off hv hn eu ev ea
    rw [eu,ev,ea] at hbal
    linarith only [hbal,mul_neg_of_pos_of_neg s.hb (sub_neg.mpr (lt_of_le_of_ne hb eb)),
      mul_nonpos_of_nonneg_of_nonpos s.hc.le (sub_nonpos.mpr hc)]
  have h2 : C ∉ F ∨ A ∉ F ∨ B ∉ F := by
    by_contra! h
    rw [(hm C (by rw [hv]; simp)).mp h.1,(hm A (by rw [hv]; simp)).mp h.2.1,
        (hm B (by rw [hv]; simp)).mp h.2.2] at hbal
    rcases h1 with e|e
    · have ne := mt (hm V (by rw [hv]; simp)).mpr e
      linarith only [hbal,mul_neg_of_pos_of_neg s.hq (sub_neg.mpr (lt_of_le_of_ne hv' ne)),
        mul_nonpos_of_nonneg_of_nonpos s.hp.le (sub_nonpos.mpr hu)]
    · have ne := mt (hm U (by rw [hv]; simp)).mpr e
      linarith only [hbal,mul_neg_of_pos_of_neg s.hp (sub_neg.mpr (lt_of_le_of_ne hu ne)),
        mul_nonpos_of_nonneg_of_nonpos s.hq.le (sub_nonpos.mpr hv')]
  have aux : ∀ {x y z w d : Point3}, P.vertices = {x,y,z,w,d} → w ∉ F → d ∉ F →
      F = {x,y,z} := by
    intro x y z w d e hw hd
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      have h := hs hr
      rw [e] at h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h ⊢
      exact h.imp_right fun l => l.imp_right fun k => k.resolve_right (by
        rintro (rfl|rfl) <;> contradiction)
    · rw [hcard]
      have h3 := Finset.card_insert_le x ({y,z} : Finset Point3)
      have h4 := Finset.card_insert_le y ({z} : Finset Point3)
      rw [Finset.card_singleton] at h4
      omega
  rcases h1 with e|e <;> rcases h2 with f|f|f
  · left; exact aux (by
        rw [hv]; ext
        simp only [Finset.mem_insert, Finset.mem_singleton, or_left_comm] : P.vertices = {U,A,B,V,C}) e f
  · right; left; exact aux (by
        rw [hv]; ext
        simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm] : P.vertices = {U,B,C,V,A}) e f
  · right; right; left; exact aux (by
        rw [hv]; ext
        simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm] : P.vertices = {U,C,A,V,B}) e f
  · right; right; right; left; exact aux (by
        rw [hv]; ext
        simp only [Finset.mem_insert, Finset.mem_singleton, or_left_comm] : P.vertices = {V,A,B,U,C}) e f
  · right; right; right; right; left; exact aux (by
        rw [hv]; ext
        simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm] : P.vertices = {V,B,C,U,A}) e f
  · right; right; right; right; right; exact aux (by
        rw [hv]; ext
        simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm] : P.vertices = {V,C,A,U,B}) e f

private lemma edge_of_faces (h : Five P) (hv : P.vertices = {X,Y,Z,W,D})
    (hf : IsFacet P {X,Y,Z}) (hg : IsFacet P {X,Y,W}) : IsEdge P X Y := by
  classical
  have hxy := h.ne hv
  have hxz := h.ne (X := X) (Y := Z) (Z := Y) (W := W) (D := D)
    (by rw [hv,Finset.insert_comm Y Z])
  have hyz := h.ne (X := Y) (Y := Z) (Z := X) (W := W) (D := D)
    (by rw [hv]; ext; simp only [Finset.mem_insert,Finset.mem_singleton,or_left_comm])
  have hzw := h.ne (X := Z) (Y := W) (Z := X) (W := Y) (D := D)
    (by rw [hv]; ext; simp only [Finset.mem_insert,Finset.mem_singleton,or_left_comm])
  have hz : Z ∉ ({X,Y,W} : Finset Point3) := by simp [hxz.symm,hyz.symm,hzw]
  refine ⟨by rw [hv]; simp,by rw [hv]; simp,hxy,_,_,hf,hg,
    fun e => hz (e ▸ (by simp : Z ∈ ({X,Y,Z} : Finset Point3))),
    by simp,by simp,by simp,by simp,?_⟩
  apply Set.Subset.antisymm
  · rintro r ⟨hr,hr'⟩
    obtain ⟨_,n,_,t,_,he,_⟩ := hg
    have hm : ∀ x ∈ ({X,Y,W} : Finset Point3), ⟪n,x⟫ = t := by
      rw [he]; exact fun _ h' => (Finset.mem_filter.mp h').2
    have hnz : ⟪n,Z⟫ ≠ t := by
      intro e; apply hz; rw [he]; exact Finset.mem_filter.mpr ⟨by rw [hv]; simp,e⟩
    have hnr : ⟪n,r⟫ = t := by
      obtain ⟨g,_,hs,heq⟩ := Finset.mem_convexHull'.mp hr'
      rw [← heq,inner_sum]
      calc
        _ = ∑ y ∈ ({X,Y,W} : Finset Point3), g y * t := Finset.sum_congr rfl fun y hy => by
          rw [inner_smul_right,hm y hy]
        _ = t := by rw [← Finset.sum_mul,hs,one_mul]
    obtain ⟨f,hp,hs,heq⟩ := Finset.mem_convexHull'.mp hr
    rw [Finset.sum_insert (by simp [hxy,hxz]), Finset.sum_pair hyz] at hs heq
    rw [← heq,inner_add_right,inner_add_right,inner_smul_right,inner_smul_right,
      inner_smul_right,hm X (by simp),hm Y (by simp)] at hnr
    have fz : f Z = 0 := (mul_eq_zero.mp (show f Z * (⟪n,Z⟫ - t) = 0 by
      linear_combination hnr - t * hs)).resolve_right (sub_ne_zero.mpr hnz)
    rw [fz,zero_smul,add_zero] at heq
    exact ⟨f X,f Y,hp _ (by simp),hp _ (by simp),by linarith,heq⟩
  · rw [← convexHull_pair]
    exact Set.subset_inter (convexHull_mono (by simp [Set.insert_subset_iff]))
      (convexHull_mono (by simp [Set.insert_subset_iff]))

private noncomputable def cuts (P : ConvexPolyhedron) (C : Point3) :=
  (P.vertices.erase C).image (fun x => ({C,x} : Finset Point3))

private lemma Shape.tree (s : Shape P U V A B C) : IsSpanningTree P (cuts P C) := by
  have hv := s.verts
  have hc : C ∈ P.vertices := by rw [hv]; simp
  have polar : ∀ {u v : Point3}, Shape P u v A B C → IsEdge P C u := by
    intro u v t
    apply edge_of_faces t.toFive (X := C) (Y := u) (Z := A) (W := B) (D := v)
      (by rw [t.verts]; ext; simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm])
    · rw [Finset.insert_comm C u]; exact t.turn.turn.facet
    · rw [Finset.insert_comm C u]; exact t.swap.turn.turn.facet
  have belt : ∀ {a b : Point3}, Shape P U V a b C → IsEdge P C a := by
    intro a b t
    apply edge_of_faces t.toFive (X := C) (Y := a) (Z := U) (W := V) (D := b)
      (by rw [t.verts]; ext; simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm])
    · convert t.turn.turn.facet using 1
      ext; simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
    · convert t.flip.turn.turn.facet using 1
      ext; simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
  have link : ∀ x ∈ P.vertices, x ≠ C → ({C,x} : Finset Point3) ∈ cuts P C :=
    fun x hx h => Finset.mem_image.mpr ⟨x,Finset.mem_erase.mpr ⟨h,hx⟩,rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro e he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hx
    refine ⟨Finset.card_pair hne.symm,C,by simp,x,by simp,hne.symm,?_⟩
    rw [hv] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl
    · exact polar s
    · exact polar s.flip
    · exact belt s
    · exact belt s.swap
    · contradiction
  · intro x hx y hy
    apply Relation.ReflTransGen.trans (b := C)
    · by_cases h : x = C
      · subst x; exact .refl
      · exact .single ⟨hx,hc,by rw [Finset.pair_comm]; exact link x hx h⟩
    · by_cases h : y = C
      · subst y; exact .refl
      · exact .single ⟨hc,hy,link y hy h⟩
  · intro e he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    have hne := (Finset.mem_erase.mp hx).1
    refine ⟨C,x,rfl,hne.symm,?_⟩
    intro path
    cases path with
    | refl => contradiction
    | tail _ hz =>
      obtain ⟨ne,hm⟩ := Finset.mem_erase.mp hz
      obtain ⟨y,_,ey⟩ := Finset.mem_image.mp hm
      have h : x ∈ ({C,y} : Finset Point3) := by rw [ey]; simp
      have : x = y := by simpa [hne] using h
      subst y
      exact ne ey.symm

/-! A correspondence between space and plane is rigid on each face, and
distance nondecreasing between faces. These facts pass to convex hulls. -/

private abbrev Pair := Point3 × Point2

private noncomputable def gap (x y : Pair) : ℝ :=
  dist x.2 y.2 ^ 2 - dist x.1 y.1 ^ 2

private lemma gap_symm (x y : Pair) : gap x y = gap y x := by
  simp only [gap,dist_comm]

@[simp] private lemma gap_self (x : Pair) : gap x x = 0 := by simp [gap]

private lemma variance {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y z : E) {a b : ℝ} (h : a+b=1) :
    dist (a • x + b • y) z ^ 2 =
      a * dist x z ^ 2 + b * dist y z ^ 2 - a*b*dist x y ^ 2 := by
  simp only [dist_eq_norm,norm_sub_sq_real]
  simp only [← real_inner_self_eq_norm_sq,inner_add_left,
    inner_add_right,inner_smul_left,inner_smul_right,RCLike.conj_to_real,real_inner_comm y x]
  rw [show b = 1-a by linarith]
  ring

private lemma gap_mix (x y z : Pair) {a b : ℝ} (h : a+b=1) :
    gap (a • x + b • y) z = a * gap x z + b * gap y z - a*b*gap x y := by
  simp only [gap,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,variance _ _ _ h]
  ring

private lemma extend_diff {S : Set Pair} {x y : Pair} {c : ℝ}
    (h : ∀ r ∈ S, gap r x - gap r y = c) :
    ∀ r ∈ convexHull ℝ S, gap r x - gap r y = c := by
  apply convexHull_min (t := {r | gap r x - gap r y = c}) h
  intro u hu v hv a b _ _ hab
  change gap u x - gap u y = c at hu
  change gap v x - gap v y = c at hv
  change gap _ x - gap _ y = c
  rw [gap_mix _ _ _ hab,gap_mix _ _ _ hab]
  linear_combination a * hu + b * hv + c * hab

private lemma gap_hull {S : Set Pair} {w : Pair} (hw : w ∈ S)
    (h : ∀ x ∈ S, ∀ y ∈ S, gap x y = 0) :
    ∀ x ∈ convexHull ℝ S, ∀ y ∈ convexHull ℝ S, gap x y = 0 := by
  have step : ∀ x ∈ convexHull ℝ S, ∀ y ∈ S, gap y x = 0 := by
    intro x hx
    have he : ∀ y ∈ S, gap y x - gap y w = gap x w := by
      intro y hy
      rw [gap_symm y x,h y hy w hw,sub_zero]
      exact sub_eq_zero.mp (extend_diff (S := S) (x := y) (y := w)
        (fun z hz => by rw [h z hz y hy,h z hz w hw,sub_zero]) x hx)
    have eq := extend_diff he x hx
    rw [gap_self] at eq
    intro y hy
    linarith [he y hy,h y hy w hw]
  intro x hx y hy
  have e := extend_diff (S := S) (x := x) (y := y) (c := 0)
    (fun z hz => by rw [step x hx z hz,step y hy z hz,sub_zero]) x hx
  simpa using e

private lemma gap_nonneg {S : Set Pair} {z : Pair}
    (rig : ∀ x ∈ convexHull ℝ S, ∀ y ∈ convexHull ℝ S, gap x y = 0)
    (h : ∀ x ∈ S, 0 ≤ gap x z) :
    ∀ x ∈ convexHull ℝ S, 0 ≤ gap x z := by
  have sub : convexHull ℝ S ⊆ {x | x ∈ convexHull ℝ S ∧ 0 ≤ gap x z} := by
    refine convexHull_min (fun x hx => ⟨subset_convexHull ℝ S hx,h x hx⟩) ?_
    rintro x ⟨hx,ex⟩ y ⟨hy,ey⟩ a b ha hb hab
    refine ⟨convex_convexHull ℝ S hx hy ha hb hab,?_⟩
    rw [gap_mix _ _ _ hab,rig x hx y hy,mul_zero,sub_zero]
    exact add_nonneg (mul_nonneg ha ex) (mul_nonneg hb ey)
  exact fun _ hx => (sub hx).2

private lemma beyond {s : Set Point2} {x : Point2} (hx : x ∈ interior s) (r : Point2) :
    ∃ y ∈ s, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+b=1 ∧ a • r + b • y = x := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let t := ε / (1 + ‖x-r‖)
  have ht : 0 < t := by unfold t; positivity
  refine ⟨x + t • (x-r),he ?_,t/(1+t),1/(1+t),by positivity,by positivity,?_,?_⟩
  · rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le]
    have : t * (1 + ‖x-r‖) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  · field_simp; ring
  · have h : (1+t) ≠ 0 := by positivity
    apply (smul_right_injective _ h)
    dsimp only
    rw [smul_add (1+t),smul_smul (1+t),smul_smul (1+t),mul_div_cancel₀ _ h,mul_div_cancel₀ _ h]
    module

private structure Panel (R : Set Pair) (F : Finset Point3) where
  T : Set Pair
  sub : T ⊆ R
  dom : Prod.fst '' T = (F : Set Point3)
  rigid : ∀ x ∈ convexHull ℝ T, ∀ y ∈ convexHull ℝ T, gap x y = 0

variable {R : Set Pair} {F G : Finset Point3}

private lemma panel3 {x y z : Point2}
    (hx : (X,x) ∈ R) (hy : (Y,y) ∈ R) (hz : (Z,z) ∈ R)
    (hxy : dist x y = dist X Y) (hxz : dist x z = dist X Z)
    (hyz : dist y z = dist Y Z) : Nonempty (Panel R {X,Y,Z}) := by
  let T : Set Pair := {(X,x),(Y,y),(Z,z)}
  refine ⟨T,by simp [T,Set.insert_subset_iff,hx,hy,hz],by simp [T,Set.image_insert_eq],?_⟩
  apply gap_hull (w := (X,x)) (by simp [T])
  rintro _ (rfl|rfl|rfl) _ (rfl|rfl|rfl) <;>
    simp [gap,dist_comm y x,dist_comm z x,dist_comm z y,dist_comm Y X,dist_comm Z X,
      dist_comm Z Y,hxy,hxz,hyz]

private lemma Panel.lift (L : Panel R F) :
    ∃ f : Point3 → Point2, (∀ x ∈ convexHull ℝ (F : Set Point3), (x,f x) ∈ convexHull ℝ L.T) ∧
      (∀ x ∈ F, (x,f x) ∈ L.T) ∧ IsometryOn f (convexHull ℝ (F : Set Point3)) := by
  classical
  have sub : convexHull ℝ (F : Set Point3) ⊆ {x | ∃ y, (x,y) ∈ convexHull ℝ L.T} := by
    refine convexHull_min ?_ ?_
    · rw [← L.dom]
      rintro _ ⟨⟨x,y⟩,hx,rfl⟩
      exact ⟨y,subset_convexHull ℝ L.T hx⟩
    · rintro x ⟨u,hu⟩ y ⟨v,hv⟩ a b ha hb hab
      exact ⟨a • u + b • v,convex_convexHull ℝ L.T hu hv ha hb hab⟩
  have ex : ∀ x, ∃ y, x ∈ convexHull ℝ (F : Set Point3) → (x,y) ∈ convexHull ℝ L.T := by
    intro x
    by_cases hx : x ∈ convexHull ℝ (F : Set Point3)
    · obtain ⟨y,hy⟩ := sub hx; exact ⟨y,fun _ => hy⟩
    · exact ⟨0,fun h => False.elim (hx h)⟩
  choose f hf using ex
  refine ⟨f,hf,?_,?_⟩
  · intro x hx
    have hm : x ∈ Prod.fst '' L.T := L.dom.symm ▸ (show x ∈ (F : Set Point3) from hx)
    obtain ⟨⟨u,v⟩,hu,he⟩ := hm
    change u = x at he
    subst u
    have e := L.rigid _ (hf x (subset_convexHull ℝ _ hx)) _ (subset_convexHull ℝ _ hu)
    have : f x = v := by simpa [gap] using e
    rwa [this]
  · intro x hx y hy
    have he := L.rigid _ (hf x hx) _ (hf y hy)
    change dist (f x) (f y) ^ 2 - dist x y ^ 2 = 0 at he
    nlinarith [dist_nonneg (x := f x) (y := f y),dist_nonneg (x := x) (y := y)]

private lemma Panel.image (L : Panel R F) {f : Point3 → Point2}
    (hf : ∀ x ∈ F, (x,f x) ∈ L.T) :
    convexHull ℝ (F.image f : Set Point2) ⊆ {y | ∃ x, (x,y) ∈ convexHull ℝ L.T} := by
  rw [Finset.coe_image]
  refine convexHull_min ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,subset_convexHull ℝ L.T (hf x hx)⟩
  · rintro x ⟨u,hu⟩ y ⟨v,hv⟩ a b ha hb hab
    exact ⟨a • u + b • v,convex_convexHull ℝ L.T hu hv ha hb hab⟩

private lemma Panel.bound (L : Panel R F) {n : Point3} {c : ℝ}
    (h : ∀ x ∈ F, ⟪n,x⟫ ≤ c) : ∀ p ∈ convexHull ℝ L.T, ⟪n,p.1⟫ ≤ c := by
  apply convexHull_min (t := {p : Pair | ⟪n,p.1⟫ ≤ c})
  · intro p hp
    exact h _ (show p.1 ∈ (F : Set Point3) by rw [← L.dom]; exact ⟨p,hp,rfl⟩)
  · intro p hp q hq a b ha hb hab
    change ⟪n,p.1⟫ ≤ c at hp
    change ⟪n,q.1⟫ ≤ c at hq
    change ⟪n,a • p.1 + b • q.1⟫ ≤ c
    rw [inner_add_right,inner_smul_right,inner_smul_right]
    nlinarith [mul_le_mul_of_nonneg_left hp ha,mul_le_mul_of_nonneg_left hq hb,
      congrArg (fun t => t*c) hab]

private lemma separate (h : Five P) (hr : ∀ x ∈ R, ∀ y ∈ R, 0 ≤ gap x y)
    (L : Panel R F) (M : Panel R G) {f g : Point3 → Point2}
    (hf : ∀ x ∈ F, (x,f x) ∈ L.T) (hg : ∀ x ∈ G, (x,g x) ∈ M.T)
    (hF : F ∈ facets P) (hG : G ∈ facets P) (hne : F ≠ G) :
    Disjoint (interior (convexHull ℝ (F.image f : Set Point2)))
      (interior (convexHull ℝ (G.image g : Set Point2))) := by
  classical
  have hs := (Finset.mem_filter.mp hF).2.1
  have hnsub : ¬ F ⊆ G := fun he => hne (Finset.eq_of_subset_of_card_le he
    (by rw [h.tri F hF,h.tri G hG]))
  obtain ⟨r,hrf,hrg⟩ := Finset.not_subset.mp hnsub
  obtain ⟨_,n,_,c,hl,he,_⟩ := (Finset.mem_filter.mp hG).2
  have hlt : ⟪n,r⟫ < c := lt_of_le_of_ne (hl r (hs hrf)) fun eq =>
    hrg (by rw [he]; exact Finset.mem_filter.mpr ⟨hs hrf,eq⟩)
  rw [Set.disjoint_left]
  intro p hp hq
  obtain ⟨y,hy,a,b,ha,hb,hab,ep⟩ := beyond hp (f r)
  obtain ⟨Y,hY⟩ := L.image hf hy
  obtain ⟨Q,hQ⟩ := M.image hg (interior_subset hq)
  have hyc : ⟪n,Y⟫ ≤ c := L.bound (fun x hx => hl x (hs hx)) _ hY
  have hqc : c ≤ ⟪n,Q⟫ := by
    have e := M.bound (n := -n) (c := -c) (by
      rw [he]
      intro x hx
      simp [(Finset.mem_filter.mp hx).2]) _ hQ
    simpa using e
  have hp' : (a • r + b • Y,p) ∈ convexHull ℝ L.T := by
    rw [← ep]
    exact convex_convexHull ℝ L.T (subset_convexHull ℝ L.T (hf r hrf)) hY ha.le hb.le hab
  have hx := gap_nonneg (z := (Q,p)) L.rigid (by
    intro x hx
    rw [gap_symm]
    exact gap_nonneg M.rigid (fun y hy' => hr y (M.sub hy') x (L.sub hx)) _ hQ) _ hp'
  have heq : a • r + b • Y = Q := by simpa [gap] using hx
  rw [← heq,inner_add_right,inner_smul_right,inner_smul_right] at hqc
  nlinarith [mul_lt_mul_of_pos_left hlt ha,mul_le_mul_of_nonneg_left hyc hb.le,
    congrArg (fun t => t*c) hab]

private lemma assemble (s : Shape P U V A B C)
    (hr : ∀ x ∈ R, ∀ y ∈ R, 0 ≤ gap x y)
    (hu : ∀ x : Point3, x ≠ C → ∀ y z : Point2, (x,y) ∈ R → (x,z) ∈ R → y = z)
    (h : ∀ F ∈ facets P, Nonempty (Panel R F)) : HasNonoverlappingEdgeUnfolding P := by
  classical
  let L : ∀ F, F ∈ facets P → Panel R F := fun F hf => Classical.choice (h F hf)
  let f := fun F => if hf : F ∈ facets P then Classical.choose (L F hf).lift else fun _ => 0
  have spec : ∀ F (hf : F ∈ facets P), (∀ x ∈ F, (x,f F x) ∈ (L F hf).T) ∧
      IsometryOn (f F) (convexHull ℝ (F : Set Point3)) := by
    intro F hf
    simp only [f,dif_pos hf]
    exact (Classical.choose_spec (L F hf).lift).2
  refine ⟨cuts P C,s.tree,⟨f,fun F hf => (spec F hf).2,?_,?_⟩⟩
  · intro F hF G hG e he hedge _ hcut x hx
    have hfg := Finset.mem_inter.mp (Finset.mem_powerset.mp he hx)
    apply hu x _ _ _ ((L F hF).sub ((spec F hF).1 _ hfg.1))
      ((L G hG).sub ((spec G hG).1 _ hfg.2))
    intro heq
    subst x
    apply hcut
    obtain ⟨i,j,hij,eq⟩ := Finset.card_eq_two.mp hedge.1
    have sub : e ⊆ P.vertices := fun y hy => (Finset.mem_filter.mp hF).2.1
      (Finset.mem_inter.mp (Finset.mem_powerset.mp he hy)).1
    rw [eq] at sub hx ⊢
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm,sub (by simp)⟩,rfl⟩
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hij,sub (by simp)⟩,Finset.pair_comm _ _⟩
  · intro F hF G hG ne
    exact separate s.toFive hr (L F hF) (L G hG) (spec F hF).1 (spec G hG).1 hF hG ne

/-! Gram–Schmidt placement on the side opposite the previously placed vertex. -/

private lemma opposite {e w : Point2} (he : ‖e‖ = 1) (hw : ⟪e,w⟫ = 0) :
    ∃ n : Point2, ‖n‖ = 1 ∧ ⟪e,n⟫ = 0 ∧ ⟪n,w⟫ = -‖w‖ := by
  by_cases h : w = 0
  · subst w
    let n : Point2 := WithLp.toLp 2 ![-e 1,e 0]
    have hn : ‖n‖ ^ 2 = ‖e‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq,n,Fin.sum_univ_two,add_comm]
    refine ⟨n,by nlinarith [norm_nonneg n],?_,by simp⟩
    simp [n,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two]
    ring
  · have hn := norm_ne_zero_iff.mpr h
    refine ⟨-(‖w‖⁻¹ • w),by simp [norm_smul,hn],by simp [inner_smul_right,hw],?_⟩
    rw [inner_neg_left,inner_smul_left,RCLike.conj_to_real,real_inner_self_eq_norm_sq]
    field_simp

private lemma residual {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} (he : ‖e‖ = 1) (x : E) :
    ⟪e,x - ⟪e,x⟫ • e⟫ = 0 ∧ ‖x - ⟪e,x⟫ • e‖ ^ 2 = ‖x‖ ^ 2 - ⟪e,x⟫ ^ 2 := by
  simp only [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he,
    norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_comm x e]
  constructor
  · ring
  · rw [mul_one,sq_abs]; ring

private lemma swing {E W : Point3} {e w : Point2} (hE : ‖E‖ = 1) (he : ‖e‖ = 1)
    (hw : ‖w‖ = ‖W‖) (hp : ⟪e,w⟫ = ⟪E,W⟫) (Z : Point3) :
    ∃ z : Point2, ‖z‖ = ‖Z‖ ∧ ⟪e,z⟫ = ⟪E,Z⟫ ∧ ⟪z,w⟫ ≤ ⟪Z,W⟫ := by
  let u := w - ⟪e,w⟫ • e
  let T := W - ⟪E,W⟫ • E
  let S := Z - ⟪E,Z⟫ • E
  obtain ⟨n,hn,hen,hnu⟩ := opposite he (residual he w).1
  have hu : ‖u‖ = ‖T‖ := by
    have hs : ‖u‖ ^ 2 = ‖T‖ ^ 2 := by
      unfold u T; rw [(residual he w).2,(residual hE W).2,hp,hw]
    nlinarith [norm_nonneg u,norm_nonneg T]
  have hnw : ⟪n,w⟫ = -‖T‖ := by
    rw [inner_sub_right,inner_smul_right,real_inner_comm e n,hen,mul_zero,sub_zero] at hnu
    exact hnu.trans (congrArg Neg.neg hu)
  let z := ⟪E,Z⟫ • e + ‖S‖ • n
  refine ⟨z,?_,?_,?_⟩
  · have hs : ‖z‖ ^ 2 = ‖Z‖ ^ 2 := by
      have hS : ‖S‖ ^ 2 = ‖Z‖ ^ 2 - ⟪E,Z⟫ ^ 2 := (residual hE Z).2
      rw [← real_inner_self_eq_norm_sq]
      simp only [z,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
        RCLike.conj_to_real,real_inner_self_eq_norm_sq,he,hn,hen,real_inner_comm e n]
      linarith
    nlinarith [norm_nonneg z,norm_nonneg Z]
  · simp [z,inner_add_right,inner_smul_right,hen,he]
  · have hst : ⟪S,T⟫ = ⟪Z,W⟫ - ⟪E,Z⟫ * ⟪E,W⟫ := by
      unfold S T
      simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
        RCLike.conj_to_real,real_inner_self_eq_norm_sq,hE,real_inner_comm Z E]
      ring
    simp only [z,inner_add_left,inner_smul_left,RCLike.conj_to_real,hp,hnw]
    linarith [neg_le_of_abs_le (abs_real_inner_le_norm S T)]

private lemma dots {a b w : Point2}
    (hb : dist a b = dist A B) (hw : dist a w = dist A W) (hd : dist b w = dist B W) :
    ⟪b-a,w-a⟫ = ⟪B-A,W-A⟫ := by
  rw [dist_comm,dist_eq_norm,dist_comm A B,dist_eq_norm] at hb
  rw [dist_comm,dist_eq_norm,dist_comm A W,dist_eq_norm] at hw
  have hs := congrArg (fun t : ℝ => t^2) hd
  change dist b w ^ 2 = dist B W ^ 2 at hs
  rw [dist_eq_norm,dist_eq_norm,← sub_sub_sub_cancel_right b w a,
    ← sub_sub_sub_cancel_right B W A,norm_sub_sq_real,norm_sub_sq_real (B-A) (W-A),hb,hw] at hs
  linarith

private lemma hinge {a b w : Point2} (hne : A ≠ B)
    (hb : dist a b = dist A B) (hw : dist a w = dist A W) (hd : dist b w = dist B W)
    (Z : Point3) : ∃ z : Point2, dist a z = dist A Z ∧ dist b z = dist B Z ∧
      dist W Z ≤ dist w z := by
  have dp := dots hb hw hd
  rw [dist_comm,dist_eq_norm,dist_comm A B,dist_eq_norm] at hb
  rw [dist_comm,dist_eq_norm,dist_comm A W,dist_eq_norm] at hw
  let d := ‖B-A‖
  have hn : d ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hE : ‖d⁻¹ • (B-A)‖ = 1 := by simp [norm_smul,d,show ‖B-A‖ ≠ 0 from hn]
  have he : ‖d⁻¹ • (b-a)‖ = 1 := by rw [norm_smul,hb]; rwa [norm_smul] at hE
  obtain ⟨z,hz,hp,hq⟩ := swing hE he hw
    (by simp only [inner_smul_left,RCLike.conj_to_real,dp]) (Z-A)
  simp only [inner_smul_left,RCLike.conj_to_real] at hp
  have hp' := mul_left_cancel₀ (inv_ne_zero hn) hp
  refine ⟨a+z,?_,?_,?_⟩
  · rw [dist_comm,dist_eq_norm,add_sub_cancel_left,dist_comm A Z,dist_eq_norm,hz]
  · have h : dist b (a+z) ^ 2 = dist B Z ^ 2 := by
      rw [dist_eq_norm,dist_eq_norm,← sub_sub_sub_cancel_right B Z A,← sub_sub,
        norm_sub_sq_real,norm_sub_sq_real (B-A) (Z-A),hz,hb,hp']
    nlinarith [dist_nonneg (x := b) (y := a+z),dist_nonneg (x := B) (y := Z)]
  · have h : dist Z W ^ 2 ≤ dist (a+z) w ^ 2 := by
      rw [dist_eq_norm,dist_eq_norm,← sub_sub_sub_cancel_right Z W A,
        ← sub_sub_sub_cancel_right (a+z) w a,add_sub_cancel_left,norm_sub_sq_real,
        norm_sub_sq_real z (w-a),hz,hw]
      linarith
    rw [dist_comm W Z,dist_comm w]
    nlinarith [dist_nonneg (x := a+z) (y := w)]

private lemma variance3 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y z t : E) {a b c : ℝ} (h : a+b+c=1) :
    dist (a • x + b • y + c • z) t ^ 2 =
      a * dist x t ^ 2 + b * dist y t ^ 2 + c * dist z t ^ 2 -
      a*b*dist x y ^ 2 - a*c*dist x z ^ 2 - b*c*dist y z ^ 2 := by
  simp only [dist_eq_norm,norm_sub_sq_real]
  simp only [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,RCLike.conj_to_real,real_inner_comm y x,real_inner_comm z x,real_inner_comm z y]
  rw [show c = 1-a-b by linarith]
  ring

private lemma gap_mix3 (x y z t : Pair) {a b c : ℝ} (h : a+b+c=1) :
    gap (a • x + b • y + c • z) t =
      a * gap x t + b * gap y t + c * gap z t -
      a*b*gap x y - a*c*gap x z - b*c*gap y z := by
  simp only [gap,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,variance3 _ _ _ _ h]
  ring

/-- The remaining distance inequality follows by measuring the squared distance
between the two planar Radon combinations. Their spatial projections coincide. -/
private lemma across (s : Shape P U V A B C) {u v a b z : Point2}
    (hab : dist a b = dist A B)
    (hau : dist a u = dist A U) (hbu : dist b u = dist B U)
    (hav : dist a v = dist A V) (hbv : dist b v = dist B V)
    (huv : dist U V ≤ dist u v)
    (haz : dist a z = dist A C) (huz : dist u z = dist U C)
    (hbz : dist B C ≤ dist b z) : dist V C ≤ dist v z := by
  let m : Pair := s.p • (U,u) + s.q • (V,v)
  let k : Pair := s.a • (A,a) + s.b • (B,b) + s.c • (C,z)
  have h : 0 ≤ gap k m := by
    have e : k.1 = m.1 := s.eq.symm
    simp [gap,e]
  have eq : gap k m =
      s.c * s.q * gap (V,v) (C,z) - s.p*s.q*gap (U,u) (V,v) -
      s.b*s.c*gap (B,b) (C,z) := by
    unfold k
    rw [gap_mix3 _ _ _ _ s.sum2,gap_symm _ m,gap_symm (B,b) m,gap_symm (C,z) m]
    unfold m
    rw [gap_mix _ _ _ s.sum1,gap_mix _ _ _ s.sum1,gap_mix _ _ _ s.sum1]
    simp only [gap,dist_comm u a,dist_comm v a,dist_comm u b,dist_comm v b,
      dist_comm U A,dist_comm V A,dist_comm U B,dist_comm V B,hau,hbu,hav,hbv,haz,huz,hab]
    linear_combination -(s.p*s.q*(dist u v ^ 2 - dist U V ^ 2)) * s.sum2
  have e1 : 0 ≤ gap (U,u) (V,v) := sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg huv 2)
  have e2 : 0 ≤ gap (B,b) (C,z) := sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg hbz 2)
  have h' : 0 ≤ s.c * s.q * gap (V,v) (C,z) := by
    linarith [mul_nonneg (mul_pos s.hp s.hq).le e1,mul_nonneg (mul_pos s.hb s.hc).le e2]
  have h'' := nonneg_of_mul_nonneg_right h' (mul_pos s.hc s.hq)
  change 0 ≤ dist v z ^ 2 - dist V C ^ 2 at h''
  nlinarith [dist_nonneg (x := v) (y := z)]

private def net (A B U V C : Point3) (a b u v : Point2) : Set Pair :=
  {(A,a),(B,b),(U,u),(V,v)} ∪
    {r | r.1 = C ∧ dist A C ≤ dist a r.2 ∧ dist B C ≤ dist b r.2 ∧
      dist U C ≤ dist u r.2 ∧ dist V C ≤ dist v r.2}

private lemma Shape.distinct (s : Shape P U V A B C) :
    A ≠ B ∧ A ≠ U ∧ A ≠ V ∧ B ≠ U ∧ B ≠ V ∧ U ≠ V := by
  have hv := s.verts
  have hAB := s.toFive.ne (by
        rw [hv]; ext
        simp only [Finset.mem_insert, Finset.mem_singleton, or_left_comm] : P.vertices = {A,B,U,V,C})
  have hAU := s.toFive.ne (by
        rw [hv]; ext
        simp only [Finset.mem_insert, Finset.mem_singleton, or_left_comm] : P.vertices = {A,U,B,V,C})
  have hAV := s.toFive.ne (by
        rw [hv]; ext
        simp only [Finset.mem_insert, Finset.mem_singleton, or_left_comm] : P.vertices = {A,V,U,B,C})
  have hBU := s.toFive.ne (by
        rw [hv]; ext
        simp only [Finset.mem_insert, Finset.mem_singleton, or_left_comm] : P.vertices = {B,U,V,A,C})
  have hBV := s.toFive.ne (by
        rw [hv]; ext
        simp only [Finset.mem_insert, Finset.mem_singleton, or_left_comm] : P.vertices = {B,V,U,A,C})
  have hUV := s.toFive.ne hv
  exact ⟨hAB,hAU,hAV,hBU,hBV,hUV⟩

private lemma unique_net (s : Shape P U V A B C) (a b u v : Point2)
    (x : Point3) (hne : x ≠ C) (y z : Point2)
    (hy : (x,y) ∈ net A B U V C a b u v)
    (hz : (x,z) ∈ net A B U V C a b u v) : y = z := by
  obtain ⟨hAB,hAU,hAV,hBU,hBV,hUV⟩ := s.distinct
  simp only [net,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,
    Set.mem_ofPred_eq,Prod.mk.injEq,hne,false_and,or_false] at hy hz
  grind

private lemma gap_of_dist {x y : Pair} (h : dist x.1 y.1 ≤ dist x.2 y.2) :
    0 ≤ gap x y := sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg h 2)

private lemma net_expands {a b u v : Point2}
    (hab : dist a b = dist A B)
    (hau : dist a u = dist A U) (hbu : dist b u = dist B U)
    (hav : dist a v = dist A V) (hbv : dist b v = dist B V)
    (huv : dist U V ≤ dist u v) (C : Point3) :
    ∀ x ∈ net A B U V C a b u v, ∀ y ∈ net A B U V C a b u v, 0 ≤ gap x y := by
  have aux : ∀ x ∈ ({(A,a),(B,b),(U,u),(V,v)} : Set Pair),
      ∀ y ∈ net A B U V C a b u v, 0 ≤ gap x y := by
    intro x hx y hy
    apply gap_of_dist
    rcases hy with hy|⟨e,h1,h2,h3,h4⟩
    · rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
        simp [dist_comm b a,dist_comm u a,dist_comm v a,dist_comm u b,dist_comm v b,
          dist_comm v u,dist_comm B A,dist_comm U A,dist_comm V A,dist_comm U B,
          dist_comm V B,dist_comm V U,hab,hau,hbu,hav,hbv,huv]
    · rw [e]
      rcases hx with rfl|rfl|rfl|rfl <;> assumption
  intro x hx y hy
  rcases hx with h|h
  · exact aux x h y hy
  rcases hy with h'|h'
  · rw [gap_symm]; exact aux y h' x (Or.inr h)
  · apply gap_of_dist
    rw [h.1,h'.1,dist_self]
    exact dist_nonneg

set_option maxHeartbeats 800000 in
private lemma unfold_shape (s : Shape P U V A B C) : HasNonoverlappingEdgeUnfolding P := by
  obtain ⟨hAB,hAU,hAV,hBU,hBV,_⟩ := s.distinct
  let a : Point2 := 0
  let e : Point2 := WithLp.toLp 2 ![1,0]
  let b := dist A B • e
  have he : ‖e‖ = 1 := by
    have h : ‖e‖ ^ 2 = 1 := by simp [EuclideanSpace.norm_sq_eq,e,Fin.sum_univ_two]
    nlinarith [norm_nonneg e]
  have hab : dist a b = dist A B := by simp [a,b,norm_smul,he]
  obtain ⟨u,hau,hbu,_⟩ := hinge (w := a) (W := A) hAB hab (by simp)
    (by rw [dist_comm,dist_comm B A,hab]) U
  obtain ⟨v,hav,hbv,huv⟩ := hinge hAB hab hau hbu V
  obtain ⟨i,hai,hui,hbi⟩ := hinge hAU hau hab (by rw [dist_comm,dist_comm U B,hbu]) C
  obtain ⟨j,hbj,huj,haj⟩ := hinge hBU hbu
    (w := a) (W := A) (by rw [dist_comm,dist_comm B A,hab])
    (by rw [dist_comm,dist_comm U A,hau]) C
  obtain ⟨k,hak,hvk,hbk⟩ := hinge hAV hav hab
    (by rw [dist_comm,dist_comm V B,hbv]) C
  obtain ⟨l,hbl,hvl,hal⟩ := hinge hBV hbv
    (w := a) (W := A) (by rw [dist_comm,dist_comm B A,hab])
    (by rw [dist_comm,dist_comm V A,hav]) C
  have hba : dist b a = dist B A := by rw [dist_comm,dist_comm B A,hab]
  have hvu : dist V U ≤ dist v u := by rw [dist_comm,dist_comm v u]; exact huv
  let R := net A B U V C a b u v
  have ma : (A,a) ∈ R := Or.inl (by simp)
  have mb : (B,b) ∈ R := Or.inl (by simp)
  have mu : (U,u) ∈ R := Or.inl (by simp)
  have mv : (V,v) ∈ R := Or.inl (by simp)
  have mi : (C,i) ∈ R := Or.inr ⟨rfl,hai.ge,hbi,hui.ge,
    across s hab hau hbu hav hbv huv hai hui hbi⟩
  have mj : (C,j) ∈ R := Or.inr ⟨rfl,haj,hbj.ge,huj.ge,
    across s.swap hba hbu hau hbv hav huv hbj huj haj⟩
  have mk : (C,k) ∈ R := Or.inr ⟨rfl,hak.ge,hbk,
    across s.flip hab hav hbv hau hbu hvu hak hvk hbk,hvk.ge⟩
  have ml : (C,l) ∈ R := Or.inr ⟨rfl,hal,hbl.ge,
    across s.flip.swap hba hbv hav hbu hau hvu hbl hvl hal,hvl.ge⟩
  apply assemble s (net_expands hab hau hbu hav hbv huv C) (unique_net s a b u v)
  intro F hf
  have hua : dist u a = dist U A := by rw [dist_comm,dist_comm U A,hau]
  have hub : dist u b = dist U B := by rw [dist_comm,dist_comm U B,hbu]
  have hva : dist v a = dist V A := by rw [dist_comm,dist_comm V A,hav]
  have hvb : dist v b = dist V B := by rw [dist_comm,dist_comm V B,hbv]
  rcases s.classify hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact panel3 mu ma mb hua hub hab
  · exact panel3 mu mb mj hub huj hbj
  · exact panel3 mu mi ma hui hua (by rw [dist_comm,dist_comm C A,hai])
  · exact panel3 mv ma mb hva hvb hab
  · exact panel3 mv mb ml hvb hvl hbl
  · exact panel3 mv mk ma hvk hva (by rw [dist_comm,dist_comm C A,hak])

end Bipyramid

open Bipyramid

theorem OMA.solution : OMA.R_opg_edge_unfolding_convex_polyhedra_R1_H1_R1.H1 := by
  intro P hc _ ht
  obtain ⟨U,V,A,B,C,⟨s⟩⟩ := shape_exists (P := P) ⟨hc,ht⟩
  exact unfold_shape s
