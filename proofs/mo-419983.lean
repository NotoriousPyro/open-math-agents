import OMAStatements.S_mo_419983
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.Finite.Sum

/- A counterexample using the branches of the binary tree and their levels.
The binary label function records the first disagreement on a pair of
branches. For each fixed label, the neighborhoods of any two neighbors
coincide. A choice of orientation for each such bipartite component gives
an injection of the paths into the power set of the levels in EVERY model
of the complete theory. In the base model the inequality is strict against
the levels themselves, by Cantor.

A tuple of parameters can be replaced by its table of labels: two tuples
with the same table in the base model are conjugate by a level-fixing
automorphism. Transfer the resulting formula invariance to other models,
then quantify out the tuple with the prescribed table. This proves stable
embeddedness even for arbitrary formulas with quantifiers. -/

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open scoped FirstOrder Cardinal
open OMA.S_mo_419983
namespace Tree419
universe u
noncomputable section

inductive Node : Type u where
  | level (n : ℕ)
  | path (x : ℕ → Bool)
open Node

inductive Op : ℕ → Type u where
  | lab : Op 2
  | num (k : ℕ) : Op 0

inductive Pr : ℕ → Type u where
  | path : Pr 1
  | level : Pr 1

def L : Language.{u,u} := ⟨Op, Pr⟩
def P : L.{u}.Relations 1 := Pr.path
def Q : L.{u}.Relations 1 := Pr.level
def D : L.{u}.Functions 2 := Op.lab
def C (n : ℕ) : L.{u}.Functions 0 := Op.num n
abbrev Branch := ℕ → Bool

open Classical in
def first (x y : Branch) : ℕ :=
  if h : ∃ k, x k ≠ y k then Nat.find h + 1 else 0

theorem first_iff {x y : Branch} {n : ℕ} :
    first x y = n + 1 ↔ x n ≠ y n ∧ ∀ j < n, x j = y j := by
  classical
  unfold first
  split
  next h => simp [Nat.find_eq_iff]
  next h => simp only [not_exists, not_not] at h; simp [h]

theorem first_zero {x y : Branch} : first x y = 0 ↔ x = y := by
  classical
  unfold first
  split
  next h => have : x ≠ y := by rintro rfl; simp at h
            simp [this]
  next h => simp only [not_exists, not_not] at h; simp [funext h]

theorem first_comm (x y : Branch) : first x y = first y x := by
  cases h : first y x with
  | zero => exact first_zero.mpr (first_zero.mp h).symm
  | succ k =>
    obtain ⟨hn,ha⟩ := first_iff.mp h
    exact first_iff.mpr ⟨Ne.symm hn, fun i hi => (ha i hi).symm⟩

def label : Node.{u} → Node.{u} → Node.{u}
  | level i, level _ => level (i+1)
  | path x, path y => level (first x y)
  | _, _ => level 0

def isPath : Node.{u} → Prop
  | path _ => True
  | level _ => False
def isLevel : Node.{u} → Prop
  | path _ => False
  | level _ => True

instance : L.{u}.Structure Node.{u} where
  funMap := fun {n} op v => by
    change Op n at op
    cases op with
    | lab => exact label (v 0) (v 1)
    | num k => exact level k
  RelMap := fun {n} r v => by
    change Pr n at r
    cases r with
    | path => exact isPath (v 0)
    | level => exact isLevel (v 0)

abbrev T : L.{u}.Theory := L.completeTheory Node.{u}

abbrev Paths (M : Type u) [L.{u}.Structure M] := extension (L := L.{u}) (M := M) P
abbrev Levels (M : Type u) [L.{u}.Structure M] := extension (L := L.{u}) (M := M) Q

theorem larger : ¬ #(Paths Node.{u}) ≤ #(Levels Node.{u}) := by
  let bit (s : Set (Levels Node.{u})) : Branch := fun n =>
    @decide (⟨level n, by trivial⟩ ∈ s) (Classical.propDecidable _)
  let f : Set (Levels Node.{u}) → Paths Node.{u} := fun s => ⟨path (bit s), by trivial⟩
  have hf : Function.Injective f := by
    intro s t h
    have hh : bit s = bit t := Node.path.inj (congrArg Subtype.val h)
    ext x
    rcases x with ⟨n|y,hx⟩
    · simpa [bit] using (congrFun hh n)
    · exact False.elim hx
  have h := Cardinal.mk_le_of_injective hf
  rw [Cardinal.mk_set] at h
  exact not_le.mpr ((Cardinal.cantor _).trans_le h)

theorem reduce (hb : BoundedOver T.{u} P Q)
    (hs : ∀ (M : Type u) [L.{u}.Structure M] [M ⊨ T.{u}],
      Infinite (Levels M) ∧ StablyEmbedded (L := L.{u}) (Levels M)) :
    ¬ (type_of% @OMA.S_mo_419983.main.{u}) := by
  intro h
  exact larger (h L T P Q hb hs Node)


open Term
variable {M : Type u} [L.{u}.Structure M]
def d (x y : M) : M := funMap D ![x,y]
def point (M : Type u) [L.{u}.Structure M] (n : ℕ) : M :=
  funMap (C n) Fin.elim0

theorem on_levels {α : Type*} (v : α → M) (t : L.{u}.Term α) :
    (Q.formula₁ t).Realize v ↔ t.realize v ∈ Levels M := by
  rw [Formula.realize_rel₁]
  change RelMap Q _ ↔ RelMap Q _
  exact iff_of_eq (congrArg (RelMap Q) (funext fun i => by simp [Matrix.cons_val_fin_one]))
theorem on_paths {α : Type*} (v : α → M) (t : L.{u}.Term α) :
    (P.formula₁ t).Realize v ↔ t.realize v ∈ Paths M := by
  rw [Formula.realize_rel₁]
  change RelMap P _ ↔ RelMap P _
  exact iff_of_eq (congrArg (RelMap P) (funext fun i => by simp [Matrix.cons_val_fin_one]))

variable [M ⊨ T.{u}]
theorem transfer {α : Type*} [Finite α] (φ : L.{u}.Formula α)
    (h : ∀ x : α → Node.{u}, φ.Realize x) (y : α → M) : φ.Realize y := by
  let ψ : L.{u}.Sentence := Formula.iAlls α (φ.relabel (Sum.inr : α → Empty ⊕ α))
  have hs : Node.{u} ⊨ ψ := by
    change Formula.Realize ψ _
    simp only [ψ, Formula.realize_iAlls, Formula.realize_relabel]
    exact fun _ => h _
  have hx : M ⊨ ψ := (realize_iff_of_model_completeTheory Node.{u} M ψ).mpr hs
  change Formula.Realize ψ _ at hx
  simp only [ψ, Formula.realize_iAlls, Formula.realize_relabel] at hx
  exact hx y

theorem inf_levels (M : Type u) [L.{u}.Structure M] [M ⊨ T.{u}] :
    Infinite (Levels M) := by
  let c (n : ℕ) : L.{u}.Term Empty := Term.func (C n) Fin.elim0
  have hc (X : Type u) [L.{u}.Structure X] (n : ℕ) (v : Empty → X) :
      (c n).realize v = point X n := by
    simp only [c,Term.realize_func,point]
    exact congrArg (funMap (C n)) (Subsingleton.elim _ _)
  have f (i : ℕ) : point M i ∈ Levels M := by
    have := transfer (M := M) (Q.formula₁ (c i)) (by
      intro v; rw [on_levels,hc]; trivial) Empty.elim
    rwa [on_levels,hc] at this
  refine Infinite.of_injective (fun i => (⟨point M i, f i⟩ : Levels M)) ?_
  intro i j h
  by_contra hij
  have hx := transfer (M := M) ((c i).equal (c j)).not (by
    intro v
    rw [Formula.realize_not, Formula.realize_equal,hc,hc]
    change level i ≠ (level j : Node.{u})
    exact fun e => hij (Node.level.inj e)) Empty.elim
  rw [Formula.realize_not, Formula.realize_equal,hc,hc] at hx
  exact hx (congrArg Subtype.val h)


theorem square {x y z w : Branch} (h : first x y = first x z)
    (hw : first y w = first x y) : first z w = first x y := by
  cases hxy : first x y with
  | zero =>
    have : x = y := first_zero.mp hxy
    have : x = z := first_zero.mp (h.symm.trans hxy)
    subst y z; exact hw.trans hxy
  | succ n =>
    obtain ⟨a,b⟩ := first_iff.mp hxy
    obtain ⟨c,e⟩ := first_iff.mp (h.symm.trans hxy)
    obtain ⟨f,g⟩ := first_iff.mp (hw.trans hxy)
    have hm : ∀ i j k : Bool, i ≠ j → i ≠ k → j = k := by decide
    refine first_iff.mpr ⟨by rwa [← hm _ _ _ a c], fun j hj => ?_⟩
    exact (e j hj).symm.trans ((b j hj).trans (g j hj))

def lab {α : Type*} (i j : α) : L.{u}.Term α := D.apply₂ (var i) (var j)
omit [M ⊨ T] in
theorem realize_lab {α : Type*} (v : α → M) (i j : α) :
    (lab i j).realize v = d (v i) (v j) := by
  simp only [lab,Term.realize_functions_apply₂,Term.realize_var,d]

theorem d_level (x y : M) : d x y ∈ Levels M := by
  have hh := transfer (M := M) (Q.formula₁ (lab (0 : Fin 2) 1)) (by
    intro v; rw [on_levels, realize_lab]
    change label (v 0) (v 1) ∈ Levels Node
    cases v 0 <;> cases v 1 <;> trivial) ![x,y]
  rw [on_levels,realize_lab] at hh
  exact hh

def laws (x y z w : M) : Prop :=
  d x y = d y x ∧ (d x x = d x y → x = y) ∧
  (d x y = d x z → d y w = d x y → d z w = d x y)

theorem path_exists {x : Node.{u}} (h : x ∈ Paths Node.{u}) : ∃ a, x = path a := by
  cases x with
  | level _ => exact False.elim h
  | path _ => exact ⟨_,rfl⟩

theorem path_laws (x y z w : Paths M) : laws x.val y.val z.val w.val := by
  let p (i : Fin 4) := P.{u}.formula₁ (var i)
  let r (i j : Fin 4) := lab.{u} i j
  let φ : L.{u}.Formula (Fin 4) :=
    (p 0).imp ((p 1).imp ((p 2).imp ((p 3).imp (
      ((r 0 1).equal (r 1 0)) ⊓
      ((((r 0 0).equal (r 0 1)).imp ((var 0).equal (var 1))) ⊓
      (((r 0 1).equal (r 0 2)).imp (((r 1 3).equal (r 0 1)).imp
       ((r 2 3).equal (r 0 1)))))))))
  have H (X : Type u) [L.{u}.Structure X] (v : Fin 4 → X) :
      φ.Realize v ↔ (v 0 ∈ Paths X → v 1 ∈ Paths X → v 2 ∈ Paths X → v 3 ∈ Paths X →
        laws (v 0) (v 1) (v 2) (v 3)) := by
    simp only [φ,p,r,laws,Formula.realize_imp,Formula.realize_inf,Formula.realize_equal,
      on_paths,realize_lab,Term.realize_var]
  have h := transfer (M := M) φ (by
    intro v; rw [H]
    intro a b c e
    obtain ⟨x,hx⟩ := path_exists a
    obtain ⟨y,hy⟩ := path_exists b
    obtain ⟨z,hz⟩ := path_exists c
    obtain ⟨w,hw⟩ := path_exists e
    rw [hx,hy,hz,hw]
    change level (first x y) = (level (first y x) : Node.{u}) ∧
      (level (first x x) = (level (first x y) : Node.{u}) → path x = (path y : Node.{u})) ∧
      (level (first x y) = (level (first x z) : Node.{u}) →
      level (first y w) = (level (first x y) : Node.{u}) →
      level (first z w) = (level (first x y) : Node.{u}))
    simp only [Node.level.injEq, Node.path.injEq]
    exact ⟨first_comm _ _,fun h => first_zero.mp (h.symm.trans (first_zero.mpr rfl)),square⟩)
    ![x.val,y.val,z.val,w.val]
  exact (H M _).mp h x.property y.property z.property w.property


theorem color_bound {A B : Type u} (r : A → A → B) (hs : ∀ a b, r a b = r b a)
    (he : ∀ a b, r a a = r a b → a = b)
    (hr : ∀ a b c e, r a b = r a c → r b e = r a b → r c e = r a b) :
    #A ≤ 2 ^ #B := by
  let N (k : B) (x : A) : Set A := {y | r x y = k}
  let code (x : A) : Set B := {k | ∃ y, r x y = k ∧ WellOrderingRel (N k x) (N k y)}
  have key (k : B) (x y : A) (h : r x y = k) :
      k ∈ code x ↔ WellOrderingRel (N k x) (N k y) := by
    refine ⟨?_,fun a => ⟨y,h,a⟩⟩
    rintro ⟨z,hz,hz'⟩
    have hh : N k z = N k y := by
      ext w
      exact ⟨fun a => (hr x z y w (hz.trans h.symm) (a.trans hz.symm)).trans hz,
        fun a => (hr x y z w (h.trans hz.symm) (a.trans h.symm)).trans h⟩
    rwa [hh] at hz'
  have fi : Function.Injective code := by
    intro x y heq
    let k := r x y
    have h : r y x = k := hs y x
    have iff' := (key k x y rfl).symm.trans ((Set.ext_iff.mp heq k).trans (key k y x h))
    rcases trichotomous_of WellOrderingRel (N k x) (N k y) with l | e | g
    · exact False.elim (asymm_of WellOrderingRel l (iff'.mp l))
    · exact he x y ((Set.ext_iff.mp e x).mpr h)
    · exact False.elim (asymm_of WellOrderingRel g (iff'.mpr g))
  have h := Cardinal.mk_le_of_injective fi
  rwa [Cardinal.mk_set] at h

theorem bounded : BoundedOver T.{u} P Q := by
  intro κ
  refine ⟨2 ^ κ, ?_⟩
  intro X _ _ h
  let r (x y : Paths X) : Levels X := ⟨d x.val y.val,d_level _ _⟩
  refine le_trans (color_bound r ?_ ?_ ?_) (Cardinal.power_le_power_left (by simp) h)
  · intro a b; exact Subtype.ext (path_laws a b a b).1
  · intro a b hab; exact Subtype.ext ((path_laws a b a b).2.1 (congrArg Subtype.val hab))
  · intro a b c e hab hbe
    exact Subtype.ext ((path_laws a b c e).2.2 (congrArg Subtype.val hab) (congrArg Subtype.val hbe))


def pre (x y : Branch) (n : ℕ) := ∀ j < n, x j = y j

theorem pre_iff (x y : Branch) (n : ℕ) : pre x y n ↔ first x y = 0 ∨ n < first x y := by
  cases h : first x y with
  | zero => simp [first_zero.mp h,pre]
  | succ k =>
    obtain ⟨a,b⟩ := first_iff.mp h
    constructor
    · intro e; exact Or.inr (Nat.lt_succ_iff.mpr (le_of_not_gt fun h => a (e k h)))
    · rintro (h|h)
      · contradiction
      · exact fun j hj => b j (lt_of_lt_of_le hj (Nat.le_of_lt_succ h))

theorem pre_succ (x y : Branch) (n : ℕ) :
    pre x y (n+1) ↔ pre x y n ∧ x n = y n := by
  exact ⟨fun h => ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h n (Nat.lt_succ_self n)⟩,
    fun ⟨a,b⟩ j hj => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim (a j)
      (fun e => by rw [e,b])⟩

theorem first_eq_of_pre {x y z w : Branch} (h : ∀ n, pre x y n ↔ pre z w n) :
    first x y = first z w := by
  cases e : first z w with
  | zero =>
    apply first_zero.mpr; funext j
    exact (h (j+1)).mpr (by simp [pre,first_zero.mp e]) j (Nat.lt_succ_self j)
  | succ k =>
    obtain ⟨a,b⟩ := first_iff.mp e
    have h' := (h k).mpr b
    exact first_iff.mpr ⟨fun hh => a (((h (k+1)).mp ((pre_succ ..).mpr ⟨h',hh⟩)) k
      (Nat.lt_succ_self k)), h'⟩

variable {ι : Type*}
def matchTable (a b : ι → Branch) := ∀ i j, first (a i) (a j) = first (b i) (b j)
def flip (a b : ι → Branch) (x : Branch) (k : ℕ) :=
  ∃ i, pre (a i) x k ∧ a i k ≠ b i k

open Classical in
def perm (a b : ι → Branch) (x : Branch) : Branch := fun k =>
  if flip a b x k then !(x k) else x k

theorem pre_all {a b : ι → Branch} (h : matchTable a b) (i j : ι) (k : ℕ) :
    pre (a i) (a j) k ↔ pre (b i) (b j) k := by
  rw [pre_iff,pre_iff,h i j]

theorem perm_image {a b : ι → Branch} (h : matchTable a b) (i : ι) :
    perm a b (a i) = b i := by
  funext k
  unfold perm
  split
  next hf =>
    obtain ⟨j,hji,hne⟩ := hf
    have he : a j k = a i k ↔ b j k = b i k := by
      have hh := pre_all h j i (k+1)
      simpa only [pre_succ,hji,(pre_all h j i k).mp hji,true_and] using hh
    have z : ∀ x y v w : Bool, x ≠ v → (x = y ↔ v = w) → (!y) = w := by decide
    exact z _ _ _ _ hne he
  next hf =>
    by_contra h'
    exact hf ⟨i,fun _ _ => rfl,h'⟩

theorem perm_pre (a b : ι → Branch) (x y : Branch) (k : ℕ) :
    pre (perm a b x) (perm a b y) k ↔ pre x y k := by
  induction k with
  | zero => simp [pre]
  | succ k ih =>
    rw [pre_succ,pre_succ,ih]
    refine and_congr_right fun h => ?_
    have hf : flip a b x k ↔ flip a b y k := by
      unfold flip pre
      exact exists_congr fun i => and_congr_left fun _ =>
        forall_congr' fun j => forall_congr' fun hj => by rw [h j hj]
    by_cases hz : flip a b y k <;> simp [perm,hf,hz]

theorem perm_inv {a b : ι → Branch} (h : matchTable a b) (x : Branch) :
    perm b a (perm a b x) = x := by
  funext k
  have hf : flip b a (perm a b x) k ↔ flip a b x k := by
    refine exists_congr fun i => and_congr ?_ ne_comm
    rw [← perm_image h i,perm_pre]
  unfold perm
  split
  next hz =>
    have hv := hf.mp hz
    simp [hv]
  next hz =>
    have hv := mt hf.mpr hz
    simp [hv]

def branchEquiv {a b : ι → Branch} (h : matchTable a b) : Branch ≃ Branch where
  toFun := perm a b
  invFun := perm b a
  left_inv := perm_inv h
  right_inv := perm_inv (a := b) (b := a) (fun i j => (h i j).symm)


def act (e : Branch ≃ Branch) : Node.{u} → Node.{u}
  | level i => level i
  | path x => path (e x)

def aut (e : Branch ≃ Branch) (hf : ∀ x y, first (e x) (e y) = first x y) :
    Node.{u} ≃[L.{u}] Node.{u} where
  toFun := act e
  invFun := act e.symm
  left_inv := by rintro (i|x) <;> simp [act]
  right_inv := by rintro (i|x) <;> simp [act]
  map_fun' := by
    intro n f v
    change Op n at f
    cases f with
    | num k => rfl
    | lab =>
      change act e (label (v 0) (v 1)) = label (act e (v 0)) (act e (v 1))
      cases v 0 <;> cases v 1 <;> simp [act,label,hf]
  map_rel' := by
    intro n r v
    change Pr n at r
    cases r with
    | path => change isPath (act e (v 0)) ↔ isPath (v 0); cases v 0 <;> rfl
    | level => change isLevel (act e (v 0)) ↔ isLevel (v 0); cases v 0 <;> rfl

def tbl (a b : ι → M) := ∀ i j, d (a i) (a j) = d (b i) (b j)

theorem orbit (a b : ι → Node.{u}) (h : tbl a b) :
    ∃ e : Node.{u} ≃[L.{u}] Node.{u}, (∀ i, e (a i) = b i) ∧
      ∀ z ∈ Levels Node.{u}, e z = z := by
  let I := {t : ι × Branch × Branch // a t.1 = path t.2.1 ∧ b t.1 = path t.2.2}
  let l (t : I) := t.val.2.1
  let r (t : I) := t.val.2.2
  have hh : matchTable l r := by
    intro s t
    have H := h s.val.1 t.val.1
    rw [s.property.1,t.property.1,s.property.2,t.property.2] at H
    exact Node.level.inj H
  let e := branchEquiv hh
  have hf (x y : Branch) : first (e x) (e y) = first x y :=
    first_eq_of_pre (perm_pre l r x y)
  refine ⟨aut e hf,?_,?_⟩
  · intro i
    change act e (a i) = b i
    have H : label (a i) (a i) = label (b i) (b i) := h i i
    cases ha : a i with
    | level k =>
      cases hb : b i with
      | level j => simpa [ha,hb,label,act] using H
      | path y =>
        have z : first y y = 0 := first_zero.mpr rfl
        simp [ha,hb,label,z] at H
    | path x =>
      cases hb : b i with
      | level j =>
        have z : first x x = 0 := first_zero.mpr rfl
        simp [ha,hb,label,z] at H
      | path y =>
        let t : I := ⟨(i,x,y),ha,hb⟩
        exact congrArg Node.path (show e x = y from perm_image hh t)
  · rintro (i|x) hz
    · rfl
    · exact False.elim hz


theorem real_orbit {α : Type*} (φ : L.{u}.Formula (ι ⊕ α))
    (a b : ι → Node.{u}) (x : α → Node.{u}) (h : tbl a b)
    (hx : ∀ i, x i ∈ Levels Node.{u}) :
    φ.Realize (Sum.elim a x) ↔ φ.Realize (Sum.elim b x) := by
  obtain ⟨e,he,hf⟩ := orbit a b h
  have eq : e ∘ Sum.elim a x = Sum.elim b x := by
    funext j
    cases j with
    | inl i => exact he i
    | inr i => exact hf _ (hx i)
  rw [← eq,StrongHomClass.realize_formula]

theorem invariant {α : Type*} [Finite ι] [Finite α]
    (φ : L.{u}.Formula (ι ⊕ α)) (a b : ι → M) (x : α → M)
    (h : tbl a b) (hx : ∀ i, x i ∈ Levels M) :
    φ.Realize (Sum.elim a x) ↔ φ.Realize (Sum.elim b x) := by
  let V := ι ⊕ ι ⊕ α
  let A : ι → V := Sum.inl
  let B : ι → V := fun i => Sum.inr (Sum.inl i)
  let X : α → V := fun i => Sum.inr (Sum.inr i)
  let ψ : L.{u}.Formula V :=
    (Formula.iInf fun i => Formula.iInf fun j =>
      (lab (A i) (A j)).equal (lab (B i) (B j))).imp
    ((Formula.iInf fun i => Q.formula₁ (var (X i))).imp
      ((φ.relabel (Sum.elim A X)).iff (φ.relabel (Sum.elim B X))))
  have desc (Y : Type u) [L.{u}.Structure Y] (v : V → Y) :
      ψ.Realize v ↔ (tbl (v ∘ A) (v ∘ B) → (∀ i, v (X i) ∈ Levels Y) →
      (φ.Realize (Sum.elim (v ∘ A) (v ∘ X)) ↔ φ.Realize (Sum.elim (v ∘ B) (v ∘ X)))) := by
    simp only [ψ,Formula.realize_imp,Formula.realize_iInf,Formula.realize_equal,
      Formula.realize_iff,on_levels,realize_lab,Term.realize_var,Formula.realize_relabel,
      Sum.comp_elim,tbl,Function.comp_apply]
  have hh := transfer (M := M) ψ (by
    intro v; rw [desc]
    exact real_orbit φ (v ∘ A) (v ∘ B) (v ∘ X)) (Sum.elim a (Sum.elim b x))
  exact (desc M _).mp hh h hx


theorem trace {α : Type*} [Finite ι] [Finite α]
    (φ : L.{u}.Formula (ι ⊕ α)) (a : ι → M) :
    (Levels M).Definable L.{u} {x | φ.Realize (Sum.elim a x) ∧ ∀ i, x i ∈ Levels M} := by
  let V := (Levels M ⊕ α) ⊕ ι
  let A : ι → V := Sum.inr
  let X : α → V := fun i => Sum.inl (Sum.inr i)
  let Y : ι → ι → V := fun i j => Sum.inl (Sum.inl ⟨d (a i) (a j), d_level _ _⟩)
  let ψ : L.{u}.Formula V :=
    (Formula.iInf fun i => Formula.iInf fun j =>
      (var (Y i j)).equal (lab (A i) (A j))) ⊓
    ((Formula.iInf fun i => Q.formula₁ (var (X i))) ⊓
      φ.relabel (Sum.elim A X))
  rw [Set.definable_iff_exists_formula_sum]
  refine ⟨Formula.iExs ι ψ, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq,Formula.realize_iExs,ψ,Formula.realize_inf,Formula.realize_iInf,
    Formula.realize_equal,on_levels,realize_lab,Term.realize_var,Formula.realize_relabel,
    Sum.comp_elim]
  change (_ ∧ _) ↔ ∃ b : ι → M, tbl a b ∧ (∀ i, x i ∈ Levels M) ∧ φ.Realize (Sum.elim b x)
  constructor
  · exact fun ⟨h,hx⟩ => ⟨a, fun _ _ => rfl,hx,h⟩
  · rintro ⟨b,h,hx,hb⟩
    exact ⟨(invariant φ a b x h hx).mpr hb,hx⟩

theorem stable (M : Type u) [L.{u}.Structure M] [M ⊨ T.{u}] :
    StablyEmbedded (L := L.{u}) (Levels M) := by
  intro n S h
  obtain ⟨t,_,ht⟩ := Set.definable_iff_finitely_definable.mp h
  obtain ⟨φ,rfl⟩ := Set.definable_iff_exists_formula_sum.mp ht
  exact trace φ Subtype.val

end
end Tree419

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419983.main) := by
  exact Tree419.reduce Tree419.bounded (fun M _ _ => ⟨Tree419.inf_levels M, Tree419.stable M⟩)
