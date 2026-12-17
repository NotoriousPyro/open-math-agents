import OMAStatements.S_mo_220215

-- Problem: mo-220215
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Set Filter
open scoped Topology

namespace Mo220215

open OMA.S_mo_220215

variable {X Y : Space → Space}

def height (b : FlowBox X Y) (x : Space) : ℝ := (b.chart x).2

theorem chart_analytic (b : FlowBox X Y) {x : Space} (hx : x ∈ b.chart.source) :
    AnalyticAt ℝ b.chart x :=
  (b.smooth.contDiffAt (b.chart.open_source.mem_nhds hx)).analyticAt

theorem inv_analytic (b : FlowBox X Y) {c : BoxCoords} (hc : c ∈ b.chart.target) :
    AnalyticAt ℝ b.chart.symm c :=
  (b.smoothInverse.contDiffAt (b.chart.open_target.mem_nhds hc)).analyticAt

theorem height_analytic (b : FlowBox X Y) {x : Space} (hx : x ∈ b.chart.source) :
    AnalyticAt ℝ (height b) x :=
  (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ).analyticAt (b.chart x) |>.comp (chart_analytic b hx)

theorem chart_fderiv_left (b : FlowBox X Y) {x : Space} (hx : x ∈ b.chart.source) :
    (fderiv ℝ b.chart.symm (b.chart x)).comp (fderiv ℝ b.chart x) =
      ContinuousLinearMap.id ℝ Space := by
  have hb := (chart_analytic b hx).differentiableAt.hasFDerivAt
  have hi := (inv_analytic b (b.chart.map_source hx)).differentiableAt.hasFDerivAt
  have he : (b.chart.symm ∘ b.chart) =ᶠ[𝓝 x] id :=
    Filter.mem_of_superset (b.chart.open_source.mem_nhds hx) fun _ hy => b.chart.left_inv hy
  exact ((hi.comp x hb).congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id x)

theorem chart_fderiv_right (b : FlowBox X Y) {x : Space} (hx : x ∈ b.chart.source) :
    (fderiv ℝ b.chart x).comp (fderiv ℝ b.chart.symm (b.chart x)) =
      ContinuousLinearMap.id ℝ BoxCoords := by
  have hb := (chart_analytic b hx).differentiableAt.hasFDerivAt
  have hx' := b.chart.map_source hx
  have hi := (inv_analytic b hx').differentiableAt.hasFDerivAt
  have he : (b.chart ∘ b.chart.symm) =ᶠ[𝓝 (b.chart x)] id :=
    Filter.mem_of_superset (b.chart.open_target.mem_nhds hx') fun _ hy => b.chart.right_inv hy
  rw [← b.chart.left_inv hx] at hb
  have h := ((hb.comp (b.chart x) hi).congr_of_eventuallyEq he.symm).unique
    (hasFDerivAt_id (b.chart x))
  rwa [b.chart.left_inv hx] at h

theorem height_fderiv_ker (b : FlowBox X Y) {x : Space} (hx : x ∈ b.chart.source) :
    (fderiv ℝ (height b) x).ker = tangentPlane X Y x := by
  have hmap := b.horizontal x hx
  rw [fderivWithin_of_isOpen b.chart.open_source hx] at hmap
  have hb := (chart_analytic b hx).differentiableAt.hasFDerivAt
  have hh : fderiv ℝ (height b) x =
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ).comp (fderiv ℝ b.chart x) :=
    hb.snd.fderiv
  have hi := chart_fderiv_left b hx
  ext v
  rw [LinearMap.mem_ker, hh]
  change (fderiv ℝ b.chart x v).2 = 0 ↔ v ∈ tangentPlane X Y x
  have hm : (fderiv ℝ b.chart x v).2 = 0 ↔
      fderiv ℝ b.chart x v ∈ (tangentPlane X Y x).map (fderiv ℝ b.chart x).toLinearMap := by
    rw [hmap]
    rfl
  rw [hm]
  constructor
  · rintro ⟨w, hw, hwv⟩
    have he := congrArg (fderiv ℝ b.chart.symm (b.chart x)) hwv
    change ((fderiv ℝ b.chart.symm (b.chart x)).comp (fderiv ℝ b.chart x)) w =
        ((fderiv ℝ b.chart.symm (b.chart x)).comp (fderiv ℝ b.chart x)) v at he
    simp only [hi, ContinuousLinearMap.id_apply] at he
    exact he ▸ hw
  · intro hv
    exact ⟨v, hv, rfl⟩

end Mo220215

open Set Filter Function
open scoped Topology

namespace Mo220215

-- The interval continuation argument follows Jekel, On two theorems of A.
-- Haefliger concerning foliations, Topology 15 (1976), 267–271.
-- DOI: 10.1016/0040-9383(76)90043-4.
structure Branch where
  dom : Set ℝ
  toFun : ℝ → ℝ
  open_dom : IsOpen dom
  conn : IsPreconnected dom
  inhabited_dom : dom.Nonempty
  analytic : AnalyticOnNhd ℝ toFun dom
  regular : ∀ x ∈ dom, deriv toFun x ≠ 0

namespace Branch

instance : CoeFun Branch (fun _ => ℝ → ℝ) := ⟨Branch.toFun⟩

protected def Ext (a b : Branch) : Prop := a.dom ⊆ b.dom ∧ EqOn a b a.dom

protected theorem Ext.trans {a b c : Branch} (hab : a.Ext b) (hbc : b.Ext c) : a.Ext c :=
  ⟨hab.1.trans hbc.1, fun x hx => (hab.2 hx).trans (hbc.2 (hab.1 hx))⟩

protected theorem Ext.refl (a : Branch) : a.Ext a := ⟨Subset.rfl, fun _ _ => rfl⟩

protected theorem Ext.eventuallyEq {a b : Branch} (h : a.Ext b) {x : ℝ} (hx : x ∈ a.dom) :
    a =ᶠ[𝓝 x] b := Filter.Eventually.mono (a.open_dom.mem_nhds hx) fun _ ht => h.2 ht

theorem agree {a b : Branch} {x : ℝ} (ha : x ∈ a.dom) (hb : x ∈ b.dom)
    (h : a =ᶠ[𝓝 x] b) : EqOn a b (a.dom ∩ b.dom) :=
  (a.analytic.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (b.analytic.mono inter_subset_right)
    (isPreconnected_iff_ordConnected.2
      ((isPreconnected_iff_ordConnected.1 a.conn).inter (isPreconnected_iff_ordConnected.1 b.conn)))
    ⟨ha,hb⟩ h

theorem injOn (a : Branch) : InjOn a a.dom := by
  have aux : ∀ {x y : ℝ}, x ∈ a.dom → y ∈ a.dom → x < y → a x ≠ a y := by
    intro x y hx hy hxy he
    have hsub := (isPreconnected_iff_ordConnected.1 a.conn).out hx hy
    obtain ⟨z, hz, hdz⟩ := exists_deriv_eq_zero hxy (a.analytic.continuousOn.mono hsub) he
    exact a.regular z (hsub (Ioo_subset_Icc_self hz)) hdz
  intro x hx y hy he
  rcases lt_trichotomy x y with h | h | h
  · exact (aux hx hy h he).elim
  · exact h
  · exact (aux hy hx h he.symm).elim

noncomputable def union {ι : Type*} (a : ι → Branch) {x : ℝ} (hx : ∀ i, x ∈ (a i).dom)
    (hn : Nonempty ι) (ha : ∀ i j, EqOn (a i) (a j) ((a i).dom ∩ (a j).dom)) : Branch := by
  classical
  let f : ℝ → ℝ := fun y => if h : ∃ i, y ∈ (a i).dom then a h.choose y else 0
  have eq (i) : EqOn f (a i) (a i).dom := by
    intro y hy
    have h : ∃ j, y ∈ (a j).dom := ⟨i,hy⟩
    exact (dif_pos h).trans (ha _ _ ⟨h.choose_spec, hy⟩)
  have ev (i) (y) (hy : y ∈ (a i).dom) : a i =ᶠ[𝓝 y] f :=
    Filter.Eventually.mono ((a i).open_dom.mem_nhds hy) fun _ hz => (eq i hz).symm
  refine ⟨⋃ i, (a i).dom, f, isOpen_iUnion (fun i => (a i).open_dom),
    isPreconnected_iUnion ⟨x, mem_iInter.2 hx⟩ (fun i => (a i).conn), ?_, ?_, ?_⟩
  · exact ⟨x, mem_iUnion.2 ⟨Classical.choice hn, hx _⟩⟩
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact ((a i).analytic y hi).congr (ev i y hi)
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    rw [← (ev i y hi).deriv_eq]
    exact (a i).regular y hi

protected theorem ext_union {ι : Type*} (a : ι → Branch) {x : ℝ} (hx : ∀ i, x ∈ (a i).dom)
    (hn : Nonempty ι) (ha : ∀ i j, EqOn (a i) (a j) ((a i).dom ∩ (a j).dom)) (i : ι) :
    (a i).Ext (union a hx hn ha) := by
  classical
  refine ⟨fun y hy => mem_iUnion.2 ⟨i,hy⟩, ?_⟩
  intro y hy
  have h : ∃ j, y ∈ (a j).dom := ⟨i,hy⟩
  change a i y = (if g : ∃ j, y ∈ (a j).dom then a g.choose y else 0)
  rw [dif_pos h]
  exact ha _ _ ⟨hy, h.choose_spec⟩

theorem exists_glue {a b : Branch} {x : ℝ} (ha : x ∈ a.dom) (hb : x ∈ b.dom)
    (he : a =ᶠ[𝓝 x] b) : ∃ c : Branch, a.Ext c ∧ b.Ext c := by
  let u : Bool → Branch := fun j => if j then a else b
  have hu : ∀ j, x ∈ (u j).dom := by intro j; cases j <;> simpa [u]
  have huv : ∀ i j, EqOn (u i) (u j) ((u i).dom ∩ (u j).dom) := by
    intro i j
    cases i <;> cases j
    · exact fun _ _ => rfl
    · exact agree hb ha he.symm
    · exact agree ha hb he
    · exact fun _ _ => rfl
  exact ⟨union u hu ⟨true⟩ huv, Branch.ext_union u hu _ huv true, Branch.ext_union u hu _ huv false⟩

noncomputable def inv (a : Branch) : Branch := by
  let g := invFunOn a a.dom
  have hleft := a.injOn.leftInvOn_invFunOn
  have hlocal (x : ℝ) (hx : x ∈ a.dom) : ∀ᶠ y in 𝓝 x, g (a y) = y :=
    Filter.Eventually.mono (a.open_dom.mem_nhds hx) fun _ hy => hleft hy
  refine ⟨a '' a.dom, g, ?_, a.conn.image _ a.analytic.continuousOn,
    a.inhabited_dom.image _, ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x,hx,rfl⟩
    rw [← (a.analytic x hx).hasStrictDerivAt.map_nhds_eq (a.regular x hx), Filter.mem_map]
    exact Filter.mem_of_superset (a.open_dom.mem_nhds hx) fun z hz => ⟨z,hz,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    have h := (a.analytic x hx).hasStrictDerivAt
    have hr := a.regular x hx
    apply ((a.analytic x hx).analyticAt_localInverse hr).congr
    rw [← h.map_nhds_eq hr]
    exact Filter.mem_map.2 (h.eventually_left_inverse hr |>.mp ((hlocal x hx).mono fun y he hy => hy.trans he.symm))
  · rintro _ ⟨x,hx,rfl⟩
    have hr := a.regular x hx
    rw [((a.analytic x hx).hasStrictDerivAt.to_local_left_inverse hr (hlocal x hx)).hasDerivAt.deriv]
    exact inv_ne_zero hr

theorem inv_apply {a : Branch} {x : ℝ} (hx : x ∈ a.dom) : a.inv (a x) = x :=
  a.injOn.leftInvOn_invFunOn hx

theorem inv_mem {a : Branch} {y : ℝ} (hy : y ∈ a.inv.dom) : a.inv y ∈ a.dom :=
  (invFunOn_pos hy).1

theorem apply_inv {a : Branch} {y : ℝ} (hy : y ∈ a.inv.dom) : a (a.inv y) = y :=
  (invFunOn_pos hy).2

theorem mem_inv {a : Branch} {x : ℝ} (hx : x ∈ a.dom) : a x ∈ a.inv.dom := ⟨x, hx, rfl⟩

noncomputable def comp (a b : Branch) {t : ℝ} (ha : t ∈ a.dom) (hb : a t ∈ b.dom) : Branch := by
  refine ⟨a.dom ∩ a ⁻¹' b.dom, b ∘ a, ?_, ?_, ⟨t, ha, hb⟩, ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    exact inter_mem (a.open_dom.mem_nhds hx.1)
      ((a.analytic x hx.1).continuousAt.preimage_mem_nhds (b.open_dom.mem_nhds hx.2))
  · have hset : a.dom ∩ a ⁻¹' b.dom = a.inv '' (a.inv.dom ∩ b.dom) := by
      ext x
      constructor
      · intro hx
        exact ⟨a x, ⟨mem_inv hx.1,hx.2⟩, inv_apply hx.1⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨inv_mem hy.1, by change a (a.inv y) ∈ b.dom; rw [apply_inv hy.1]; exact hy.2⟩
    rw [hset]
    refine (isPreconnected_iff_ordConnected.2
      ((isPreconnected_iff_ordConnected.1 a.inv.conn).inter
        (isPreconnected_iff_ordConnected.1 b.conn))).image _
      (a.inv.analytic.continuousOn.mono inter_subset_left)
  · intro x hx
    exact (b.analytic (a x) hx.2).comp (a.analytic x hx.1)
  · intro x hx
    rw [((b.analytic (a x) hx.2).differentiableAt.hasDerivAt.comp x
      (a.analytic x hx.1).differentiableAt.hasDerivAt).deriv]
    exact mul_ne_zero (b.regular _ hx.2) (a.regular _ hx.1)

structure Max where
  val : Branch
  maximal : ∀ b : Branch, val.Ext b → b.Ext val
  zero_off : ∀ x ∉ val.dom, val x = 0

namespace Max

private theorem eq_val {a b : Branch} (h₁ : a.dom = b.dom) (h₂ : a.toFun = b.toFun) : a = b := by
  cases a
  cases b
  cases h₁
  cases h₂
  rfl

protected theorem ext {a b : Max} (ab : a.val.Ext b.val) (ba : b.val.Ext a.val) : a = b := by
  have hs : a.val.dom = b.val.dom := Subset.antisymm ab.1 ba.1
  have hf : a.val.toFun = b.val.toFun := by
    funext x
    by_cases h : x ∈ a.val.dom
    · exact ab.2 h
    · exact (a.zero_off x h).trans (b.zero_off x (hs ▸ h)).symm
  have h := eq_val hs hf
  cases a
  cases b
  cases h
  rfl

theorem eq_of_germ {a b : Max} {x : ℝ} (ha : x ∈ a.val.dom) (hb : x ∈ b.val.dom)
    (h : a.val =ᶠ[𝓝 x] b.val) : a = b := by
  obtain ⟨c, hc, hd⟩ := exists_glue ha hb h
  exact Max.ext (hc.trans (b.maximal c hd)) (hd.trans (a.maximal c hc))

end Max

noncomputable def completion (a : Branch) : {m : Max // a.Ext m.val} := by
  classical
  let A := {b : Branch // a.Ext b}
  let x := a.inhabited_dom.choose
  have hx := a.inhabited_dom.choose_spec
  let ha : ∀ i : A, x ∈ i.val.dom := fun i => i.2.1 hx
  let H : ∀ i j : A, EqOn i.val j.val (i.val.dom ∩ j.val.dom) := fun i j =>
    agree (ha i) (ha j) ((i.2.eventuallyEq hx).symm.trans (j.2.eventuallyEq hx))
  let hn : Nonempty A := ⟨⟨a, Branch.Ext.refl a⟩⟩
  let m := union Subtype.val ha hn H
  have incl (i : A) : i.val.Ext m := Branch.ext_union Subtype.val ha hn H i
  refine ⟨⟨m, fun b hab => incl ⟨b, (incl ⟨a,Branch.Ext.refl a⟩).trans hab⟩, by
    intro y hy
    change (if g : ∃ i : A, y ∈ i.val.dom then g.choose.val y else 0) = 0
    exact dif_neg (fun hh => hy (mem_iUnion.2 hh))⟩, incl ⟨a, Branch.Ext.refl a⟩⟩

noncomputable def extend (a : Branch) : Max := (completion a).val

theorem le_extend (a : Branch) : a.Ext a.extend.val := (completion a).2

end Branch
abbrev IntervalMap := Branch.Max

namespace IntervalMap

instance : CoeFun IntervalMap (fun _ => ℝ → ℝ) := ⟨fun a => a.val⟩

abbrev dom (a : IntervalMap) : Set ℝ := a.val.dom

noncomputable def rev (a : IntervalMap) : IntervalMap := a.val.inv.extend

theorem rev_mem {a : IntervalMap} {x : ℝ} (hx : x ∈ a.dom) : a x ∈ a.rev.dom :=
  a.val.inv.le_extend.1 (Branch.mem_inv hx)

theorem rev_apply {a : IntervalMap} {x : ℝ} (hx : x ∈ a.dom) : a.rev (a x) = x :=
  (a.val.inv.le_extend.2 (Branch.mem_inv hx)).symm.trans (Branch.inv_apply hx)

theorem rev_eventually {a : IntervalMap} {x : ℝ} (hx : x ∈ a.dom) :
    ∀ᶠ y in 𝓝 (a x), a (a.rev y) = y := by
  filter_upwards [a.val.inv.open_dom.mem_nhds (Branch.mem_inv hx)] with y hy
  change a (a.val.inv.extend.val y) = y
  rw [← a.val.inv.le_extend.2 hy]
  exact Branch.apply_inv hy

theorem rev_rev (a : IntervalMap) : a.rev.rev = a := by
  obtain ⟨x,hx⟩ := a.val.inhabited_dom
  have hh := rev_mem (rev_mem hx)
  rw [rev_apply hx] at hh
  apply Branch.Max.eq_of_germ hh hx
  filter_upwards [a.val.open_dom.mem_nhds hx] with y hy
  have H := rev_apply (rev_mem hy)
  rwa [rev_apply hy] at H

noncomputable def unit : IntervalMap := ⟨
  ⟨univ, id, isOpen_univ, isPreconnected_univ, univ_nonempty,
    fun x _ => analyticAt_id, fun x _ => by simp⟩,
  fun b hb => ⟨subset_univ _, fun x hx => (hb.2 (mem_univ x)).symm⟩,
  fun x hx => (hx (mem_univ x)).elim⟩

def LinkAt (a b c : IntervalMap) (x : ℝ) : Prop :=
  x ∈ a.dom ∧ a x ∈ b.dom ∧ x ∈ c.dom ∧ (b ∘ a) =ᶠ[𝓝 x] c

def Link (a b c : IntervalMap) : Prop := ∃ x, LinkAt a b c x

theorem comp_linkAt (a b : IntervalMap) {x : ℝ} (hx : x ∈ a.dom) (hy : a x ∈ b.dom) :
    LinkAt a b (a.val.comp b.val hx hy).extend x :=
  ⟨hx,hy, (a.val.comp b.val hx hy).le_extend.1 ⟨hx,hy⟩,
    (a.val.comp b.val hx hy).le_extend.eventuallyEq ⟨hx,hy⟩⟩

theorem Link.at_point {a b c : IntervalMap} (H : Link a b c)
    {x : ℝ} (hx : x ∈ a.dom) (hy : a x ∈ b.dom) : LinkAt a b c x := by
  obtain ⟨z,hz,hbz,hcz,he⟩ := H
  let d := (a.val.comp b.val hx hy)
  have hzd : z ∈ d.dom := ⟨hz,hbz⟩
  have eq : c = d.extend := Branch.Max.eq_of_germ hcz (d.le_extend.1 hzd)
    (he.symm.trans (d.le_extend.eventuallyEq hzd))
  rw [eq]
  exact comp_linkAt a b hx hy

theorem LinkAt.rotate_left {a b c : IntervalMap} {x : ℝ} (H : LinkAt a b c x) :
    LinkAt a.rev c b (a x) := by
  obtain ⟨hx,hy,hz,he⟩ := H
  refine ⟨rev_mem hx, ?_, hy, ?_⟩
  · rwa [rev_apply hx]
  · have hc := (a.rev.val.analytic _ (rev_mem hx)).continuousAt
    change Tendsto (⇑a.rev) (𝓝 (a x)) (𝓝 (a.rev (a x))) at hc
    rw [rev_apply hx] at hc
    filter_upwards [he.comp_tendsto hc, rev_eventually hx] with y hy' hi
    exact hy'.symm.trans (congrArg b hi)

theorem Link.rotate_left {a b c : IntervalMap} (H : Link a b c) : Link a.rev c b :=
  ⟨_, H.choose_spec.rotate_left⟩

theorem LinkAt.rotate_right {a b c : IntervalMap} {x : ℝ} (H : LinkAt a b c x) :
    LinkAt c b.rev a x := by
  obtain ⟨hx,hy,hz,he⟩ := H
  refine ⟨hz, ?_, hx, ?_⟩
  · rw [← he.eq_of_nhds]
    exact rev_mem hy
  · filter_upwards [he, (a.val.analytic _ hx).continuousAt.eventually
      (show ∀ᶠ y in 𝓝 (a x), y ∈ b.dom from b.val.open_dom.mem_nhds hy)] with y hey hby
    exact (congrArg b.rev hey).symm.trans (rev_apply hby)

theorem Link.rotate_right {a b c : IntervalMap} (H : Link a b c) : Link c b.rev a :=
  ⟨_, H.choose_spec.rotate_right⟩

theorem Link.unique {a b c d : IntervalMap} (H : Link a b c) (J : Link a b d) : c = d := by
  obtain ⟨x,hx,hy,hc,he⟩ := H
  obtain ⟨_,_,hd,he'⟩ := J.at_point hx hy
  exact Branch.Max.eq_of_germ hc hd (he.symm.trans he')

theorem Link.at_meet {a b c : IntervalMap} (H : Link a b c)
    {x : ℝ} (ha : x ∈ a.dom) (hc : x ∈ c.dom) : LinkAt a b c x := by
  have h := (H.rotate_left.at_point (rev_mem ha) (by rwa [rev_apply ha])).rotate_left
  rwa [rev_rev, rev_apply ha] at h

theorem Link.meet {a b c : IntervalMap} (H : Link a b c) : (a.dom ∩ c.dom).Nonempty :=
  ⟨H.choose,H.choose_spec.1,H.choose_spec.2.2.1⟩

theorem exists_link {a c : IntervalMap} (h : (a.dom ∩ c.dom).Nonempty) : ∃ b, Link a b c := by
  obtain ⟨x,hx,hc⟩ := h
  have hcx : a.rev (a x) ∈ c.dom := by rwa [rev_apply hx]
  let d := (a.rev.val.comp c.val (rev_mem hx) hcx).extend
  have hh : LinkAt a.rev c d (a x) := comp_linkAt a.rev c (rev_mem hx) hcx
  have hh := hh.rotate_left
  rw [rev_rev, rev_apply hx] at hh
  exact ⟨d,x,hh⟩

theorem link_unit_left (a : IntervalMap) : Link unit a a := by
  obtain ⟨x,hx⟩ := a.val.inhabited_dom
  exact ⟨x, trivial, hx, hx, EventuallyEq.rfl⟩

theorem link_unit_right (a : IntervalMap) : Link a unit a := by
  obtain ⟨x,hx⟩ := a.val.inhabited_dom
  exact ⟨x, hx, trivial, hx, EventuallyEq.rfl⟩

theorem link_right_rev (a : IntervalMap) : Link a a.rev unit :=
  (link_unit_left a).rotate_right

theorem link_left_rev (a : IntervalMap) : Link a.rev a unit := by
  simpa only [rev_rev] using link_right_rev a.rev

theorem Link.chord {a b c u v w : IntervalMap} {x : ℝ}
    (ha : x ∈ a.dom) (hb : x ∈ b.dom) (hc : x ∈ c.dom)
    (hu : Link a u b) (hv : Link b v c) (hw : Link a w c) : Link u v w := by
  obtain ⟨_,hu₁,_,hu₂⟩ := hu.at_meet ha hb
  obtain ⟨_,hv₁,_,hv₂⟩ := hv.at_meet hb hc
  obtain ⟨_,hw₁,_,hw₂⟩ := hw.at_meet ha hc
  have ha' := (a.val.analytic x ha).hasStrictDerivAt.map_nhds_eq (a.val.regular x ha)
  refine ⟨a x, hu₁, ?_, hw₁, ?_⟩
  · change u (a x) ∈ v.dom
    rw [show u (a x) = b x from hu₂.eq_of_nhds]
    exact hv₁
  · rw [← ha']
    refine Filter.mem_map.2 ?_
    filter_upwards [hu₂,hv₂,hw₂] with y hy₁ hy₂ hy₃
    change v (u (a y)) = w (a y)
    rw [show u (a y) = b y from hy₁, show v (b y) = c y from hy₂]
    exact hy₃.symm

end IntervalMap
end Mo220215
namespace Mo220215.IntervalMap

-- Evaluation allows any parenthesization whose consecutive products exist.
inductive Eval : List IntervalMap → IntervalMap → Prop
  | nil : Eval [] unit
  | atom (a : IntervalMap) : Eval [a] a
  | join {w v : List IntervalMap} {a b c : IntervalMap} :
      Eval w a → Eval v b → Link a b c → Eval (w ++ v) c

theorem Link.middle_unique {a b c d : IntervalMap} (h : Link a b c) (h' : Link a d c) : b = d :=
  h.rotate_left.unique h'.rotate_left

-- Each fan vertex is a map from a common transverse coordinate. The edges
-- between vertices evaluate consecutive blocks of the original word.
inductive Fan : IntervalMap → IntervalMap → List IntervalMap → List IntervalMap → Prop
  | nil (a : IntervalMap) : Fan a a [] []
  | cons {a b c e : IntervalMap} {u v ns : List IntervalMap} :
      Link a e b → Eval u e → Fan b c v ns → Fan a c (u ++ v) (b :: ns)

theorem Fan.append {a b c : IntervalMap} {u v us vs : List IntervalMap}
    (h : Fan a b u us) (h' : Fan b c v vs) : Fan a c (u ++ v) (us ++ vs) := by
  induction h with
  | nil => exact h'
  | cons ha ev tail ih => simpa only [List.append_assoc, List.cons_append] using Fan.cons ha ev (ih h')

theorem Fan.split {a c : IntervalMap} {w ns : List IntervalMap} (h : Fan a c w ns) :
    ∀ l m r, ns = l ++ m :: r →
      ∃ u v, w = u ++ v ∧ Fan a m u (l ++ [m]) ∧ Fan m c v r := by
  induction h with
  | nil => simp
  | @cons a b c e w v ns he ev hf ih =>
    intro l m r hh
    cases l with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj hh
      exact ⟨w,v,rfl,by simpa using Fan.cons he ev (Fan.nil b),hf⟩
    | cons j l =>
      obtain ⟨rfl,ht⟩ := List.cons.inj hh
      obtain ⟨u',v',eq,h₁,h₂⟩ := ih l m r ht
      exact ⟨w ++ u',v',by simp only [eq,List.append_assoc],Fan.cons he ev h₁,h₂⟩

private theorem split_dropLast {α : Type*} {m : α} {l : List α} (h : m ∈ l.dropLast) :
    ∃ u v, l = u ++ m :: v ∧ v ≠ [] := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hxs : xs = []
    · simp [hxs] at h
    rw [List.dropLast_cons_of_ne_nil hxs, List.mem_cons] at h
    rcases h with rfl|h
    · exact ⟨[],xs,rfl,hxs⟩
    · obtain ⟨u,v,eq,hv⟩ := ih h
      exact ⟨x :: u,v,by simp only [eq, List.cons_append],hv⟩

private def innerUnion (a : IntervalMap) (ns : List IntervalMap) : Set ℝ :=
  ⋃ v ∈ a :: ns.dropLast, v.dom

private theorem subset_innerUnion (a : IntervalMap) (ns : List IntervalMap) :
    a.dom ⊆ innerUnion a ns := fun _ hx => mem_iUnion₂.2 ⟨a, List.mem_cons_self, hx⟩

private theorem innerUnion_nil (a : IntervalMap) : innerUnion a [] = a.dom := by
  ext x
  simp [innerUnion]

private theorem innerUnion_cons {a b : IntervalMap} {ns : List IntervalMap} (h : ns ≠ []) :
    innerUnion a (b :: ns) = a.dom ∪ innerUnion b ns := by
  ext x
  simp only [innerUnion, List.dropLast_cons_of_ne_nil h, Set.mem_iUnion₂, List.mem_cons, Set.mem_union]
  constructor
  · rintro ⟨v, rfl|hv, hx⟩
    · exact Or.inl hx
    · exact Or.inr ⟨v,hv,hx⟩
  · rintro (hx|⟨v,hv,hx⟩)
    · exact ⟨a,Or.inl rfl,hx⟩
    · exact ⟨v,Or.inr hv,hx⟩

private theorem Fan.inner {a b : IntervalMap} {w ns : List IntervalMap} (h : Fan a b w ns) :
    IsPreconnected (innerUnion a ns) ∧ (innerUnion a ns ∩ b.dom).Nonempty := by
  induction h with
  | nil a => simpa [innerUnion_nil] using And.intro a.val.conn a.val.inhabited_dom
  | @cons a b c e u v ns hL ev path ih =>
    by_cases hn : ns = []
    · subst ns
      cases path
      exact ⟨by simpa [innerUnion] using a.val.conn, by simpa [innerUnion] using hL.meet⟩
    · rw [innerUnion_cons hn]
      obtain ⟨x,hxa,hxb⟩ := hL.meet
      exact ⟨a.val.conn.union x hxa (subset_innerUnion b ns hxb) ih.1,
        ih.2.mono (inter_subset_inter_left _ subset_union_right)⟩

private theorem triple_interval {A B C : Set ℝ}
    (hA : IsPreconnected A) (hB : IsPreconnected B) (hC : IsPreconnected C)
    (hAB : (A ∩ B).Nonempty) (hBC : (B ∩ C).Nonempty) (hAC : (A ∩ C).Nonempty) :
    ∃ x, x ∈ A ∧ x ∈ B ∧ x ∈ C := by
  obtain ⟨x,hxA,hxB⟩ := hAB
  obtain ⟨y,hyB,hyC⟩ := hBC
  obtain ⟨z,hzA,hzC⟩ := hAC
  let m := max (min x y) (min (max x y) z)
  have hm₁ : m ∈ uIcc x z := by simp only [mem_uIcc, m]; grind
  have hm₂ : m ∈ uIcc x y := by simp only [mem_uIcc, m]; grind
  have hm₃ : m ∈ uIcc y z := by simp only [mem_uIcc, m]; grind
  exact ⟨m, (isPreconnected_iff_ordConnected.1 hA).uIcc_subset hxA hzA hm₁,
    (isPreconnected_iff_ordConnected.1 hB).uIcc_subset hxB hyB hm₂,
    (isPreconnected_iff_ordConnected.1 hC).uIcc_subset hyC hzC hm₃⟩

theorem Fan.evaluate {a c e : IntervalMap} {w ns : List IntervalMap}
    (h : Fan a c w ns) (he : Link a e c) : Eval w e := by
  cases h with
  | nil a =>
    have eq := he.middle_unique (link_unit_right a)
    exact eq ▸ Eval.nil
  | @cons a b c d u v ts ht ev tail =>
    by_cases hts : ts = []
    · subst ts
      cases tail
      have eq := ht.middle_unique he
      simpa only [List.append_nil, ← eq] using ev
    · obtain ⟨x, hxa, hxb⟩ := ht.meet
      obtain ⟨y, hya, hyU, hyc⟩ := triple_interval a.val.conn tail.inner.1 c.val.conn
        ⟨x, hxa, subset_innerUnion b ts hxb⟩ tail.inner.2 he.meet
      obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hyU
      rw [← List.dropLast_cons_of_ne_nil hts] at hj
      obtain ⟨l,r,hl,hr⟩ := split_dropLast hj
      obtain ⟨p,q,eq,ha,hb⟩ := (Fan.cons ht ev tail).split l j r hl
      obtain ⟨e₁,H₁⟩ := exists_link ⟨y,hya,hyj⟩
      obtain ⟨e₂,H₂⟩ := exists_link ⟨y,hyj,hyc⟩
      rw [eq]
      have hlen : ts.length + 1 = l.length + (r.length + 1) := by simpa using congrArg List.length hl
      have hrl : 0 < r.length := List.length_pos_iff.mpr hr
      exact Eval.join (ha.evaluate H₁) (hb.evaluate H₂) (Link.chord hya hyj hyc H₁ H₂ he)
termination_by ns.length
decreasing_by
  all_goals simp_wf; simp_all only [List.length_cons, List.length_append, List.length_singleton]; omega

end Mo220215.IntervalMap

namespace Mo220215.IntervalMap

private theorem Eval.eq_nil {w : List IntervalMap} {a : IntervalMap} (h : Eval w a)
    (hw : w = []) : a = unit := by
  induction h with
  | nil => rfl
  | atom => simp at hw
  | join hu hv he ih ih' =>
    obtain ⟨hu₀,hv₀⟩ := List.append_eq_nil_iff.mp hw
    rw [ih hu₀, ih' hv₀] at he
    exact he.unique (link_unit_left unit)

private theorem Eval.eq_atom {w : List IntervalMap} {a b : IntervalMap} (h : Eval w a)
    (hw : w = [b]) : a = b := by
  induction h with
  | nil => simp at hw
  | atom c => simpa using hw
  | join hu hv he ih ih' =>
    rcases List.append_eq_singleton_iff.mp hw with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [hu.eq_nil h₁, ih' h₂] at he
      exact he.unique (link_unit_left b)
    · rw [ih h₁, hv.eq_nil h₂] at he
      exact he.unique (link_unit_right b)

private theorem Eval.leftFan {w : List IntervalMap} {a : IntervalMap} (h : Eval w a) :
    ∀ u k, w = u ++ [k] → ∃ ns, Fan a.rev k.rev u ns := by
  induction h with
  | nil => simp
  | atom a =>
    intro u k he
    obtain ⟨rfl, hk⟩ : u = [] ∧ k = a := by simpa [List.append_eq_singleton_iff] using he.symm
    subst k
    exact ⟨[], Fan.nil _⟩
  | @join l r a b c hl hr ht il ir =>
    intro u k he
    by_cases h₀ : r = []
    · have hb := hr.eq_nil h₀
      rw [hb] at ht
      have hc := ht.unique (link_unit_right a)
      rw [hc]
      exact il u k (by simpa [h₀] using he)
    · obtain ⟨v,h₁,h₂⟩ : ∃ v, u = l ++ v ∧ r = v ++ [k] := by
        rcases List.append_eq_append_iff.mp he with h | ⟨d,hd,ha⟩
        · exact h
        · rcases List.append_eq_singleton_iff.mp ha.symm with ⟨rfl,h⟩ | ⟨-,rfl⟩
          · exact ⟨[], by simpa using hd.symm, h⟩
          · exact False.elim (h₀ rfl)
      obtain ⟨ns,hn⟩ := ir v k h₂
      exact ⟨b.rev :: ns, h₁ ▸ Fan.cons ht.rotate_right.rotate_left hl hn⟩

private theorem Eval.rightFan {w : List IntervalMap} {a : IntervalMap} (h : Eval w a) :
    ∀ v k, w = k :: v → ∃ ns, Fan k a v ns := by
  induction h with
  | nil => simp
  | atom a =>
    intro u k he
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    exact ⟨[],Fan.nil _⟩
  | @join l r a b c hl hr ht il ir =>
    intro v k he
    rcases List.cons_eq_append_iff.mp he.symm with ⟨h₁,h₂⟩ | ⟨u,hu,hv⟩
    · rw [hl.eq_nil h₁] at ht
      rw [ht.unique (link_unit_left b)]
      exact ir v k h₂
    · obtain ⟨ns,hn⟩ := il u k hu
      exact ⟨ns ++ [c], hv ▸ hn.append (by simpa using Fan.cons ht hr (Fan.nil c))⟩

private theorem split_pair {α : Type*} {l r u v : List α} {a b : α}
    (h : l ++ r = u ++ a :: b :: v) :
    (∃ t, u = l ++ t ∧ r = t ++ a :: b :: v) ∨
    (l = u ++ [a] ∧ r = b :: v) ∨
    (∃ t, l = u ++ a :: b :: t ∧ v = t ++ r) := by
  rcases List.append_eq_append_iff.mp h with h₁ | ⟨w,hl,hr⟩
  · exact Or.inl h₁
  · cases w with
    | nil => exact Or.inl ⟨[], by simpa using hl.symm, hr.symm⟩
    | cons x s =>
      have H : a :: b :: v = x :: (s ++ r) := hr
      obtain ⟨hx, hrTail⟩ := List.cons.inj H
      subst x
      cases s with
      | nil => exact Or.inr (Or.inl ⟨hl,(show b :: v = r from hrTail).symm⟩)
      | cons y t =>
        have hq : b :: v = y :: (t ++ r) := hrTail
        obtain ⟨hy,hv⟩ := List.cons.inj hq
        subst y
        exact Or.inr (Or.inr ⟨t,hl,hv⟩)

private theorem Eval.contract {w : List IntervalMap} {c : IntervalMap} (h : Eval w c) :
    ∀ u v a b d, w = u ++ a :: b :: v → Link a b d → Eval (u ++ d :: v) c := by
  induction h with
  | nil => simp
  | atom c =>
    intro u v a b d he hd
    have hh := congrArg List.length he
    simp at hh
    omega
  | @join l r s t c hl hr ht il ir =>
    intro u v a b d he hd
    rcases split_pair he with ⟨u',rfl,hr'⟩ | ⟨hl',hr'⟩ | ⟨v',hl',rfl⟩
    · simpa only [List.append_assoc] using Eval.join hl (ir u' v a b d hr' hd) ht
    · obtain ⟨ns,H⟩ := hl.leftFan u a hl'
      obtain ⟨ms,J⟩ := hr.rightFan v b hr'
      exact (H.append (Fan.cons hd.rotate_left (Eval.atom d) J)).evaluate ht.rotate_left
    · simpa only [List.append_assoc, List.cons_append] using
        Eval.join (il u v' a b d hl' hd) hr ht

private theorem Eval.replace {w : List IntervalMap} {c : IntervalMap} (h : Eval w c)
    {r' : List IntervalMap} {a : IntervalMap} (hr' : Eval r' a) :
    ∀ u v, w = u ++ a :: v → Eval (u ++ r' ++ v) c := by
  induction h with
  | nil => simp
  | atom c =>
    intro u v he
    obtain ⟨rfl,h⟩ : u = [] ∧ a :: v = [c] := by
      simpa [List.append_eq_singleton_iff] using he.symm
    obtain ⟨rfl,rfl⟩ := List.cons.inj h
    simpa using hr'
  | @join l r a' b' c hl hr ht il ir =>
    intro u v he
    rcases List.append_eq_append_iff.mp he with ⟨t,rfl,hr⟩ | ⟨t,hl',he⟩
    · simpa only [List.append_assoc] using Eval.join hl (ir t v hr) ht
    · cases t with
      | nil =>
        have hl' : l = u := by simpa using hl'
        have hr'': r = a :: v := he.symm
        rw [← hl']
        simpa using Eval.join hl (ir [] v hr'') ht
      | cons b t =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj he
        change Eval (u ++ r' ++ (t ++ r)) c
        simpa only [List.append_assoc] using Eval.join (il u t hl') hr ht

private theorem Eval.insert_unit {w : List IntervalMap} {c : IntervalMap} (h : Eval w c) :
    ∀ u v, w = u ++ v → Eval (u ++ unit :: v) c := by
  induction h with
  | nil =>
    intro u v h
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp h.symm
    exact Eval.atom unit
  | atom c =>
    intro u v he
    rcases List.append_eq_singleton_iff.mp he.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · change Eval ([unit] ++ [c]) c
      exact Eval.join (Eval.atom unit) (Eval.atom c) (link_unit_left c)
    · change Eval ([c] ++ [unit]) c
      exact Eval.join (Eval.atom c) (Eval.atom unit) (link_unit_right c)
  | @join l r a b c hl hr ht il ir =>
    intro u v he
    rcases List.append_eq_append_iff.mp he with ⟨t,rfl,hr'⟩ | ⟨t,hl',rfl⟩
    · simpa only [List.append_assoc] using Eval.join hl (ir t v hr') ht
    · simpa only [List.append_assoc, List.cons_append] using Eval.join (il u t hl') hr ht

end Mo220215.IntervalMap

namespace Mo220215.IntervalMap

-- Contextual evaluation defines a monoid congruence, and singleton words
-- with their reverse maps provide units in the quotient.
private def contexts : Con (FreeMonoid IntervalMap) where
  r w w' := ∀ (u v : List IntervalMap) c,
    Eval (u ++ w.toList ++ v) c ↔ Eval (u ++ w'.toList ++ v) c
  iseqv := ⟨fun _ _ _ _ => Iff.rfl, fun h u v c => (h u v c).symm,
    fun h j u v c => (h u v c).trans (j u v c)⟩
  mul' := by
    intro w w' t t' hw ht u v c
    have h₁ := hw u (t.toList ++ v) c
    have h₂ := ht (u ++ w'.toList) v c
    simp only [FreeMonoid.toList_mul, List.append_assoc] at h₁ h₂ ⊢
    exact h₁.trans h₂

private abbrev wordMonoid := contexts.Quotient

private def gen (a : IntervalMap) : wordMonoid := contexts.mk' (FreeMonoid.of a)

private theorem gen_link {a b c : IntervalMap} (h : Link a b c) : gen a * gen b = gen c := by
  apply Quotient.sound
  intro u v q
  change Eval (u ++ [a,b] ++ v) q ↔ Eval (u ++ [c] ++ v) q
  simp only [List.append_assoc]
  change Eval (u ++ a :: b :: v) q ↔ Eval (u ++ c :: v) q
  exact ⟨fun ev => ev.contract u v a b c rfl h,
    fun ev => by
      have h' : Eval [a,b] c := Eval.join (Eval.atom a) (Eval.atom b) h
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using ev.replace h' u v rfl⟩

private theorem gen_unit : gen unit = 1 := by
  apply Quotient.sound
  intro u v q
  change Eval (u ++ [unit] ++ v) q ↔ Eval (u ++ [] ++ v) q
  simp only [List.append_assoc, List.nil_append]
  change Eval (u ++ unit :: v) q ↔ Eval (u ++ v) q
  exact ⟨fun h => by simpa only [List.append_nil] using h.replace Eval.nil u v rfl,
    fun h => h.insert_unit u v rfl⟩

abbrev Label := Units wordMonoid

noncomputable def label (a : IntervalMap) : Label where
  val := gen a
  inv := gen a.rev
  val_inv := (gen_link (link_right_rev a)).trans gen_unit
  inv_val := (gen_link (link_left_rev a)).trans gen_unit

theorem label_link {a b c : IntervalMap} (h : Link a b c) : a.label * b.label = c.label :=
  Units.ext (gen_link h)

theorem label_unit : unit.label = 1 := Units.ext gen_unit

theorem label_injective : Injective label := by
  intro a b h
  have hv : gen a = gen b := congrArg Units.val h
  have hc := Quotient.exact hv
  have ha : Eval [a] a := Eval.atom a
  exact Eval.eq_atom ((hc [] [] a).1 ha) rfl

end Mo220215.IntervalMap
namespace Mo220215

open OMA.S_mo_220215
open IntervalMap

variable {X Y : Space → Space}

private theorem height_derivative (b : FlowBox X Y) {x : Space} (hx : x ∈ b.chart.source) :
    fderiv ℝ (height b) x =
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ).comp (fderiv ℝ b.chart x) :=
  (chart_analytic b hx).differentiableAt.hasFDerivAt.snd.fderiv

private theorem height_inverse_derivative (b : FlowBox X Y) {z : BoxCoords}
    (hz : z ∈ b.chart.target) (w : BoxCoords) :
    fderiv ℝ (height b) (b.chart.symm z) (fderiv ℝ b.chart.symm z w) = w.2 := by
  have hsource := b.chart.map_target hz
  have h := chart_fderiv_right b hsource
  rw [b.chart.right_inv hz] at h
  have hw := DFunLike.congr_fun h w
  rw [height_derivative b hsource]
  exact congrArg Prod.snd hw

private theorem height_section (b : FlowBox X Y) {x : Space} (hx : x ∈ b.chart.source) :
    ∃ σ : ℝ → Space, ContinuousAt σ (height b x) ∧ σ (height b x) = x ∧
      height b ∘ σ =ᶠ[𝓝 (height b x)] id := by
  let z := b.chart x
  have hz : z ∈ b.chart.target := b.chart.map_source hx
  let k : ℝ → BoxCoords := fun t => (z.1,t)
  have hk : k (height b x) = z := rfl
  have hcont : ContinuousAt k (height b x) := by fun_prop
  have hi : ContinuousAt b.chart.symm (k (height b x)) := by
    rw [hk]
    exact (inv_analytic b hz).continuousAt
  refine ⟨b.chart.symm ∘ k, hi.comp hcont, b.chart.left_inv hx, ?_⟩
  have ht : k ⁻¹' b.chart.target ∈ 𝓝 (height b x) :=
    hcont.preimage_mem_nhds (b.chart.open_target.mem_nhds (hk ▸ hz))
  filter_upwards [ht] with t ht
  change (b.chart (b.chart.symm (k t))).2 = t
  rw [b.chart.right_inv ht]

theorem eventually_height (b : FlowBox X Y) {x : Space} (hx : x ∈ b.chart.source)
    {P : ℝ → Prop} (h : ∀ᶠ y in 𝓝 x, P (height b y)) : ∀ᶠ t in 𝓝 (height b x), P t := by
  obtain ⟨σ, hσ, heq, hs⟩ := height_section b hx
  have ht : Tendsto σ (𝓝 (height b x)) (𝓝 x) := by
    change Tendsto σ (𝓝 (height b x)) (𝓝 (σ (height b x))) at hσ
    rwa [heq] at hσ
  filter_upwards [ht.eventually h, hs] with t ht hs
  change height b (σ t) = t at hs
  exact hs ▸ ht

def IsTransition (b c : FlowBox X Y) (x : Space) (m : IntervalMap) : Prop :=
  height b x ∈ m.dom ∧ m ∘ height b =ᶠ[𝓝 x] height c

private theorem exists_transition (b c : FlowBox X Y) {x : Space}
    (hx : x ∈ b.chart.source) (hy : x ∈ c.chart.source) : ∃ m, IsTransition b c x m := by
  let z := b.chart x
  have hz : z ∈ b.chart.target := b.chart.map_source hx
  let G : BoxCoords → ℝ := height c ∘ b.chart.symm
  have hN : b.chart.target ∩ b.chart.symm ⁻¹' c.chart.source ∈ 𝓝 z := by
    refine inter_mem (b.chart.open_target.mem_nhds hz) ?_
    exact (inv_analytic b hz).continuousAt.preimage_mem_nhds
      (c.chart.open_source.mem_nhds (by simpa only [z, b.chart.left_inv hx] using hy))
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.1 hN
  let U := Metric.ball z.1 r
  let V := Metric.ball z.2 r
  have hprod : U ×ˢ V ⊆ b.chart.target ∩ b.chart.symm ⁻¹' c.chart.source := by
    have eq : U ×ˢ V = Metric.ball z r := by
      ext p
      simp [U, V, Metric.mem_ball, Prod.dist_eq]
    rw [eq]
    exact hball
  have ha (y : BoxCoords) (h : y ∈ U ×ˢ V) : AnalyticAt ℝ G y :=
    (height_analytic c (hprod h).2).comp (inv_analytic b (hprod h).1)
  have hk (y : BoxCoords) (h : y ∈ U ×ˢ V) (w : BoxCoords) : fderiv ℝ G y w = 0 ↔ w.2 = 0 := by
    have hb := (hprod h).1
    have hc := (hprod h).2
    rw [((height_analytic c hc).differentiableAt.hasFDerivAt.comp y
      (inv_analytic b hb).differentiableAt.hasFDerivAt).fderiv]
    change fderiv ℝ (height c) (b.chart.symm y) (fderiv ℝ b.chart.symm y w) = 0 ↔ w.2 = 0
    let u := fderiv ℝ b.chart.symm y w
    have h₁ : fderiv ℝ (height c) (b.chart.symm y) u = 0 ↔ u ∈ tangentPlane X Y (b.chart.symm y) := by
      rw [← height_fderiv_ker c hc]
      exact LinearMap.mem_ker.symm
    have h₂ : u ∈ tangentPlane X Y (b.chart.symm y) ↔
        fderiv ℝ (height b) (b.chart.symm y) u = 0 := by
      rw [← height_fderiv_ker b (b.chart.map_target hb)]
      exact LinearMap.mem_ker
    exact h₁.trans (h₂.trans (by rw [show fderiv ℝ (height b) (b.chart.symm y) u = w.2 from
      height_inverse_derivative b hb w]))
  have hzU : z.1 ∈ U := Metric.mem_ball_self hr
  have hzV : z.2 ∈ V := Metric.mem_ball_self hr
  let f : ℝ → ℝ := fun y => G (z.1,y)
  have hs (y : ℝ) : AnalyticAt ℝ (fun t : ℝ => (z.1,t)) y := analyticAt_const.prod analyticAt_id
  let piece : Branch := ⟨V, f, Metric.isOpen_ball, (convex_ball _ _).isPreconnected,
    ⟨_,hzV⟩, fun y h => (ha (z.1,y) ⟨hzU,h⟩).comp (hs y), by
      intro y h
      have hd : HasDerivAt (fun t : ℝ => (z.1,t)) (0,1) y :=
        (hasDerivAt_const y z.1).prodMk (hasDerivAt_id y)
      have hf := (ha (z.1,y) ⟨hzU,h⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt y hd
      change deriv f y ≠ 0
      have hf' : deriv f y = fderiv ℝ G (z.1,y) (0,1) := hf.deriv
      rw [hf']
      exact mt ((hk (z.1,y) ⟨hzU,h⟩ (0,1)).1) one_ne_zero⟩
  have hfactor (u : Fin 2 → ℝ) (t : ℝ) (h : u ∈ U) (ht : t ∈ V) :
      G (u,t) = f t := by
    let g : (Fin 2 → ℝ) → ℝ := fun u => G (u,t)
    have hd (v : Fin 2 → ℝ) (hv : v ∈ U) : HasFDerivAt (𝕜 := ℝ) g 0 v := by
      have hinc : HasFDerivAt (fun v : Fin 2 → ℝ => (v,t))
          (ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) 0) v :=
        (hasFDerivAt_id v).prodMk (hasFDerivAt_const t v)
      have hgal := (ha (v,t) ⟨hv,ht⟩).differentiableAt.hasFDerivAt.comp v hinc
      have hzero : (fderiv ℝ G (v,t)).comp
          (ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) 0) = 0 := by
        apply ContinuousLinearMap.ext
        intro q
        change fderiv ℝ G (v,t) (q,0) = 0
        exact (hk (v,t) ⟨hv,ht⟩ (q,0)).2 rfl
      rw [hzero] at hgal
      exact hgal
    exact (convex_ball z.1 r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := g)
      (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt)
      (fun v hv => by rw [fderivWithin_of_isOpen Metric.isOpen_ball hv, (hd v hv).fderiv]) h hzU
  refine ⟨piece.extend, piece.le_extend.1 hzV, ?_⟩
  have hchart := (chart_analytic b hx).continuousAt.preimage_mem_nhds
    ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds (show z ∈ U ×ˢ V from ⟨hzU,hzV⟩))
  filter_upwards [hchart, b.chart.open_source.mem_nhds hx] with y hys hy'
  change b.chart y ∈ U ×ˢ V at hys
  have H := hfactor (b.chart y).1 (b.chart y).2 hys.1 hys.2
  change height c (b.chart.symm (b.chart y)) = f (height b y) at H
  rw [b.chart.left_inv hy'] at H
  exact (piece.le_extend.2 hys.2).symm.trans H.symm

end Mo220215
namespace Mo220215

open OMA.S_mo_220215 IntervalMap

variable {X Y : Space → Space}

private theorem IsTransition.unique {b c : FlowBox X Y} {x : Space} {m n : IntervalMap}
    (hx : x ∈ b.chart.source) (hm : IsTransition b c x m) (hn : IsTransition b c x n) : m = n :=
  Branch.Max.eq_of_germ hm.1 hn.1 (eventually_height b hx (hm.2.trans hn.2.symm))

noncomputable def transition (b c : FlowBox X Y) (x : Space) : IntervalMap := by
  classical
  exact if h : x ∈ b.chart.source ∩ c.chart.source then (exists_transition b c h.1 h.2).choose else unit

theorem transition_spec (b c : FlowBox X Y) {x : Space} (hx : x ∈ b.chart.source)
    (hy : x ∈ c.chart.source) : IsTransition b c x (transition b c x) := by
  unfold transition
  rw [dif_pos (show x ∈ b.chart.source ∩ c.chart.source from ⟨hx,hy⟩)]
  exact (exists_transition b c hx hy).choose_spec

private theorem transition_self (b : FlowBox X Y) {x : Space} (hx : x ∈ b.chart.source) :
    transition b b x = unit :=
  (transition_spec b b hx hx).unique hx ⟨trivial, EventuallyEq.rfl⟩

private theorem transition_locallyConstant (b c : FlowBox X Y) {x : Space}
    (hx : x ∈ b.chart.source) (hy : x ∈ c.chart.source) :
    ∀ᶠ y in 𝓝 x, transition b c y = transition b c x := by
  have h := transition_spec b c hx hy
  have hm := (transition b c x).val.open_dom.mem_nhds h.1
  filter_upwards [b.chart.open_source.mem_nhds hx, c.chart.open_source.mem_nhds hy,
    (height_analytic b hx).continuousAt.preimage_mem_nhds hm,
    Filter.Eventually.eventually_nhds h.2] with y hby hcy hdy hey
  exact (transition_spec b c hby hcy).unique hby ⟨hdy,hey⟩

private theorem transition_link (a b c : FlowBox X Y) {x : Space}
    (ha : x ∈ a.chart.source) (hb : x ∈ b.chart.source) (hc : x ∈ c.chart.source) :
    Link (transition a b x) (transition b c x) (transition a c x) := by
  have hab := transition_spec a b ha hb
  have hbc := transition_spec b c hb hc
  have hac := transition_spec a c ha hc
  refine ⟨height a x, hab.1, ?_, hac.1, eventually_height a ha ?_⟩
  · rw [show transition a b x (height a x) = height b x from hab.2.eq_of_nhds]
    exact hbc.1
  · filter_upwards [hab.2,hbc.2,hac.2] with y hy₁ hy₂ hy₃
    exact (congrArg (transition b c x) hy₁).trans (hy₂.trans hy₃.symm)

private theorem chart_source_preconnected (b : FlowBox X Y) : IsPreconnected b.chart.source := by
  have ht : IsPreconnected b.chart.target := by
    obtain ⟨U,hU,V,hV,he⟩ := b.productTarget
    rw [he]
    exact hU.isPreconnected.prod hV.isPreconnected
  have eq : b.chart.symm '' b.chart.target = b.chart.source := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact b.chart.map_target hz
    · intro hx
      exact ⟨b.chart x,b.chart.map_source hx,b.chart.left_inv hx⟩
  rw [← eq]
  exact ht.image _ b.chart.continuousOn_symm

local instance : TopologicalSpace Label := ⊥
local instance : DiscreteTopology Label := ⟨rfl⟩

-- The labels of the height changes define a bundle with discrete fiber.
private noncomputable def atlasCore (cover : ∀ x, ∃ b : FlowBox X Y, x ∈ b.chart.source) :
    FiberBundleCore (FlowBox X Y) Space Label where
  baseSet b := b.chart.source
  isOpen_baseSet b := b.chart.open_source
  indexAt x := (cover x).choose
  mem_baseSet_at x := (cover x).choose_spec
  coordChange a b x z := z * (transition a b x).label
  coordChange_self a x hx z := by rw [transition_self a hx, label_unit, mul_one]
  continuousOn_coordChange := by
    intro a b p hp
    apply ContinuousAt.continuousWithinAt
    have H := transition_locallyConstant a b hp.1.1 hp.1.2
    have hc : Continuous fun p' : Space × Label => p'.2 * (transition a b p.1).label :=
      (continuous_of_discreteTopology : Continuous fun g : Label => g * (transition a b p.1).label).comp
        continuous_snd
    apply hc.continuousAt.congr
    filter_upwards [continuousAt_fst.eventually H] with q hq
    rw [hq]
  coordChange_comp a b c x hx z := by
    rw [mul_assoc, label_link (transition_link a b c hx.1.1 hx.1.2 hx.2)]

private theorem gauge_exists (cover : ∀ x, ∃ b : FlowBox X Y, x ∈ b.chart.source) :
    ∃ g : FlowBox X Y → Label, ∀ (b c : FlowBox X Y) (x : Space),
      x ∈ b.chart.source → x ∈ c.chart.source → g b * (transition b c x).label = g c := by
  classical
  let Z := atlasCore cover
  have cov : IsCoveringMap Z.proj := IsFiberBundle.isCoveringMap fun x =>
    ⟨Z.localTrivAt x, Z.mem_baseSet_at x⟩
  obtain ⟨s, ⟨_, hs⟩, _⟩ := cov.existsUnique_continuousMap_lifts (ContinuousMap.id Space)
    (0 : Space) (⟨0,(1 : Label)⟩ : Z.TotalSpace) rfl
  have hproj (x : Space) : (s x).1 = x := congrFun hs x
  let k (b : FlowBox X Y) (x : Space) : Label := (Z.localTriv b (s x)).2
  have hk (b : FlowBox X Y) : ContinuousOn (k b) b.chart.source := by
    apply ((Z.localTriv b).continuousOn.comp s.continuous.continuousOn ?_).snd
    intro x hx
    change (s x).1 ∈ b.chart.source
    rwa [hproj]
  let g (b : FlowBox X Y) : Label := if h : b.chart.source.Nonempty then k b h.choose else 1
  have hg (b : FlowBox X Y) {x : Space} (hx : x ∈ b.chart.source) : g b = k b x := by
    have h : b.chart.source.Nonempty := ⟨x,hx⟩
    rw [show g b = k b h.choose from dif_pos h]
    exact (chart_source_preconnected b).constant (hk b) h.choose_spec hx
  refine ⟨g, fun b c x hb hc => ?_⟩
  rw [hg b hb, hg c hc]
  have he : (s x).1 ∈ Z.baseSet (Z.indexAt (s x).1) ∩ Z.baseSet b ∩ Z.baseSet c :=
    ⟨⟨Z.mem_baseSet_at _, by change (s x).1 ∈ b.chart.source; rwa [hproj]⟩,
      by change (s x).1 ∈ c.chart.source; rwa [hproj]⟩
  have h := Z.coordChange_comp (Z.indexAt (s x).1) b c (s x).1 he (s x).2
  change k b x * (transition b c (s x).1).label = k c x at h
  rwa [hproj] at h

end Mo220215

namespace Mo220215

open OMA.S_mo_220215 IntervalMap

variable {X Y : Space → Space}

private def Travels (g : FlowBox X Y → Label) (x y : Space) : Prop :=
  ∀ (b c : FlowBox X Y), x ∈ b.chart.source → y ∈ c.chart.source →
    ∃ m : IntervalMap, g b * m.label = g c ∧ height b x ∈ m.dom ∧ m (height b x) = height c y

private theorem compose_travels {a b c : Label} {m n : IntervalMap} {x y z : ℝ}
    (hm : a * m.label = b ∧ x ∈ m.dom ∧ m x = y)
    (hn : b * n.label = c ∧ y ∈ n.dom ∧ n y = z) :
    ∃ k : IntervalMap, a * k.label = c ∧ x ∈ k.dom ∧ k x = z := by
  obtain ⟨h₁,hx,rfl⟩ := hm
  obtain ⟨h₂,hy,he⟩ := hn
  have h := comp_linkAt m n hx hy
  refine ⟨_, ?_, h.2.2.1, h.2.2.2.eq_of_nhds.symm.trans he⟩
  rw [← label_link ⟨x,h⟩, ← mul_assoc, h₁, h₂]

private theorem travels_symm {g : FlowBox X Y → Label} {x y : Space} (h : Travels g x y) :
    Travels g y x := by
  intro b c hb hc
  obtain ⟨m,hm,hx,he⟩ := h c b hc hb
  refine ⟨m.rev, ?_, he ▸ rev_mem hx, ?_⟩
  · rw [← hm, mul_assoc, label_link (link_right_rev m), label_unit, mul_one]
  · rw [← he, rev_apply hx]

-- A global section makes the labels telescope along every plaque chain.
private theorem eq_height_of_leaf_chain
    (cover : ∀ x, ∃ b : FlowBox X Y, x ∈ b.chart.source) :
    ∀ (a : FlowBox X Y) {x y : Space}, x ∈ a.chart.source → y ∈ a.chart.source →
      Relation.EqvGen (fun x y => ∃ box : FlowBox X Y, SamePlaque box x y) x y →
      height a x = height a y := by
  obtain ⟨g,hg⟩ := gauge_exists cover
  have at_point (b c : FlowBox X Y) {x : Space} (hb : x ∈ b.chart.source)
      (hc : x ∈ c.chart.source) :
      g b * (transition b c x).label = g c ∧ height b x ∈ (transition b c x).dom ∧
        transition b c x (height b x) = height c x :=
    ⟨hg b c x hb hc, (transition_spec b c hb hc).1, (transition_spec b c hb hc).2.eq_of_nhds⟩
  have travel {x y : Space}
      (h : Relation.EqvGen (fun x y => ∃ box : FlowBox X Y, SamePlaque box x y) x y) :
      Travels g x y := by
    induction h with
    | rel x y h =>
      obtain ⟨d,hdx,hdy,he⟩ := h
      intro b c hb hc
      have h₁ := at_point b d hb hdx
      have h₂ := at_point d c hdy hc
      change height d x = height d y at he
      rw [← he] at h₂
      exact compose_travels h₁ h₂
    | refl x =>
      intro b c hb hc
      exact ⟨transition b c x, at_point b c hb hc⟩
    | symm _ _ _ ih => exact travels_symm ih
    | trans x y z _ _ ih ih' =>
      intro b c hb hc
      obtain ⟨d,hd⟩ := cover y
      obtain ⟨m,hm⟩ := ih b d hb hd
      obtain ⟨n,hn⟩ := ih' d c hd hc
      exact compose_travels hm hn
  intro b x y hx hy h
  obtain ⟨m,hm,_,he⟩ := travel h b b hx hy
  have hlabel : m.label = 1 := mul_left_cancel (hm.trans (mul_one (g b)).symm)
  have hm' : m = unit := label_injective (hlabel.trans label_unit.symm)
  subst m
  exact he

private theorem no_holonomy_of_cover (cover : ∀ x, ∃ b : FlowBox X Y, x ∈ b.chart.source)
    (p : Space) : ¬ HasNontrivialHolonomy X Y p := by
  rintro ⟨v,n,boxes,points,h,hv,_,hh,hh₀,hevent,hne⟩
  obtain ⟨b,hb⟩ := cover p
  let A : ℝ → Space := fun s => p + s • v
  have ha : A 0 = p := by simp [A]
  have ha' : AnalyticAt ℝ A 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hd : HasDerivAt A v 0 := by
    simpa only [A, one_smul, id_eq] using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)
  have hf : AnalyticAt ℝ (height b ∘ A) 0 :=
    ((show AnalyticAt ℝ (height b) (A 0) by rw [ha]; exact height_analytic b hb)).comp ha'
  have hd' := (height_analytic b hb).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd ha.symm
  have hn : deriv (height b ∘ A) 0 ≠ 0 := by
    rw [hd'.deriv]
    intro h0
    apply hv
    rw [← height_fderiv_ker b hb]
    exact LinearMap.mem_ker.2 h0
  have haMem : ∀ᶠ s in 𝓝 (0 : ℝ), A s ∈ b.chart.source :=
    ha'.continuousAt.eventually (b.chart.open_source.mem_nhds (ha.symm ▸ hb))
  have hTo : Tendsto h (𝓝 0) (𝓝 0) := by
    change Tendsto h (𝓝 0) (𝓝 (h 0)) at hh
    rwa [hh₀] at hh
  let g := hf.hasStrictDerivAt.localInverse _ _ _ hn
  have hinv : ∀ᶠ s in 𝓝 (0 : ℝ), g ((height b ∘ A) s) = s :=
    hf.hasStrictDerivAt.eventually_left_inverse hn
  apply hne
  filter_upwards [hevent, haMem, hTo.eventually haMem, hinv, hTo.eventually hinv] with s hs hsa hha hi hj
  have H : ∀ i : Fin (n + 1),
      Relation.EqvGen (fun x y => ∃ box : FlowBox X Y, SamePlaque box x y) (points 0 s) (points i s) :=
    Fin.induction (.refl _) (fun i ih => .trans _ _ _ ih (.rel _ _ ⟨boxes i,hs.2.2 i⟩))
  have H' := H (Fin.last n)
  rw [hs.1,hs.2.1] at H'
  have E := eq_height_of_leaf_chain cover b hsa hha H'
  exact hj.symm.trans ((congrArg g E).symm.trans hi)

end Mo220215

theorem OMA.solution : type_of% @OMA.S_mo_220215.main := by
  intro P Q X Y hIndependent cover
  refine Set.finite_empty.subset ?_
  rintro L ⟨_, p, _, h⟩
  exact (Mo220215.no_holonomy_of_cover cover p h).elim
