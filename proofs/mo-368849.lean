import OMAStatements.S_mo_368849

/-!
# A nonreduced formally étale algebra over the rationals

MathOverflow 368849, https://mathoverflow.net/questions/368849
Credit: @bdilouya

At each stage take a rectangular array with one more row than column.
Impose the equality of the products along any row and column after deleting
their common cell. A matching invariant shows that this leaves the original
square-zero element distinct from the absorbing element. For a square-zero
lifting problem, sum the lifted row products and subtract the column products.
The deleted-cell identities make the result independent of all choices.
It is multiplicative, and the uniquely determined restrictions glue along
the sequence. Finally pass to the ordinary monoid algebra over the rationals.
-/

namespace GridProof

def Short (M : Type) [CommMonoidWithZero M] (L : ℕ) : Prop :=
  ∀ {α : Type} (s : Finset α) (f : α → M), (∏ i ∈ s, f i) ≠ 0 →
    (∀ i ∈ s, f i ≠ 1) → s.card ≤ L

def cell {M : Type} [CommMonoidWithZero M] {n : ℕ}
    (i : Fin (n+1)) (j : Fin n) (x : M) : Fin (n+1) → Fin n → M :=
  fun a b => if a = i ∧ b = j then x else 1

structure Stage where
  M : Type
  inst : CommMonoidWithZero M
  L : ℕ
  hs : Short M L

instance (S : Stage) : CommMonoidWithZero S.M := S.inst

structure Next (S : Stage) where
  T : Stage
  n : ℕ
  d : S.M →* T.M
  e : Fin (n+1) → Fin n → S.M →* T.M
  row : ∀ x i, (∏ j, e i j x) = d x
  col : ∀ x j, (∏ i, e i j x) = d x
  deleted : ∀ x i j, (∏ b ∈ Finset.univ.erase j, e i b x) = ∏ a ∈ Finset.univ.erase i, e a j x
  d_zero : d 0 = 0
  d_ne : ∀ x, x ≠ 0 → d x ≠ 0

end GridProof

namespace GridProof

private inductive SeedM where
  | zero | one | eps

private def seedMul : SeedM → SeedM → SeedM
  | .one, y => y
  | x, .one => x
  | _, _ => .zero

private instance : CommMonoidWithZero SeedM where
  mul := seedMul
  one := .one
  zero := .zero
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl

private theorem seedMulZero {a b : SeedM} (ha : a ≠ 1) (hb : b ≠ 1) : a * b = 0 := by
  cases a <;> cases b <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim

private theorem seedShort : Short SeedM 1 := by
  classical
  intro α s f hprod hunit
  refine Finset.card_le_one.mpr ?_
  intro a ha b hb
  by_contra h
  have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨Ne.symm h, hb⟩
  apply hprod
  rw [← Finset.mul_prod_erase _ _ ha, ← Finset.mul_prod_erase _ _ hb',
    ← mul_assoc, seedMulZero (hunit a ha) (hunit b hb), zero_mul]

theorem seed : ∃ S : Stage, ∃ x : S.M, x ≠ 0 ∧ x * x = 0 := by
  refine ⟨⟨SeedM, inferInstance, 1, seedShort⟩, SeedM.eps, ?_, rfl⟩
  change SeedM.eps ≠ SeedM.zero
  exact nofun

end GridProof

namespace GridProof

open Finset

variable {M : Type} [CommMonoidWithZero M] {n : ℕ}

/-- All products indexed by full column matchings are nonzero. -/
def Good (A : Fin (n+1) → Fin n → M) : Prop :=
  ∀ f : Fin n → Fin (n+1), Function.Injective f → (∏ b, A (f b) b) ≠ 0

private lemma rowVal (s : Finset (Fin n)) (i a : Fin (n+1)) (x : M) (b : Fin n) :
    (∏ c ∈ s, cell i c x) a b = if a = i ∧ b ∈ s then x else 1 := by
  by_cases h : a = i
  · simp [prod_apply, cell, h, prod_ite_eq]
  · simp [prod_apply, cell, h]

private lemma colVal (s : Finset (Fin (n+1))) (j : Fin n) (x : M)
    (a : Fin (n+1)) (b : Fin n) :
    (∏ c ∈ s, cell c j x) a b = if a ∈ s ∧ b = j then x else 1 := by
  by_cases h : b = j
  · simp [prod_apply, cell, h, prod_ite_eq]
  · simp [prod_apply, cell, h]

private lemma matchRow (A : Fin (n+1) → Fin n → M) (i : Fin (n+1))
    (s : Finset (Fin n)) (x : M) (f : Fin n → Fin (n+1)) (hf : Function.Injective f)
    (b : Fin n) (hb : f b = i) :
    (∏ c, (A * ∏ d ∈ s, cell i d x) (f c) c) =
    (∏ c, A (f c) c) * (if b ∈ s then x else 1) := by
  simp_rw [Pi.mul_apply, rowVal]
  rw [prod_mul_distrib]
  congr 1
  rw [prod_eq_single_of_mem b (mem_univ b)]
  · simp [hb]
  · intro a _ ha
    simp [show f a ≠ i by rw [← hb]; exact hf.ne ha]

private lemma matchCol (A : Fin (n+1) → Fin n → M) (i : Fin (n+1))
    (j : Fin n) (x : M) (f : Fin n → Fin (n+1)) :
    (∏ c, (A * ∏ d ∈ univ.erase i, cell d j x) (f c) c) =
    (∏ c, A (f c) c) * (if f j = i then 1 else x) := by
  simp_rw [Pi.mul_apply, colVal]
  rw [prod_mul_distrib]
  congr 1
  rw [prod_eq_single_of_mem j (mem_univ j)]
  · simp
  · intro a _ ha
    simp [ha]

private lemma matchMiss (A : Fin (n+1) → Fin n → M) (i : Fin (n+1))
    (s : Finset (Fin n)) (x : M) (f : Fin n → Fin (n+1)) (hf : ∀ b, f b ≠ i) :
    (∏ c, (A * ∏ d ∈ s, cell i d x) (f c) c) = ∏ c, A (f c) c := by
  apply prod_congr rfl
  intro c _
  rw [Pi.mul_apply, Pi.mul_apply, rowVal, if_neg (fun h => hf c h.1), mul_one]

private lemma matchHit (A : Fin (n+1) → Fin n → M) (i : Fin (n+1))
    (j : Fin n) (x : M) (f : Fin n → Fin (n+1)) (hf : Function.Injective f)
    (b : Fin n) (hb : f b = i) :
    (∏ c, (A * ∏ d ∈ univ.erase j, cell i d x) (f c) c) =
      ∏ c, (A * ∏ d ∈ univ.erase i, cell d j x) (f c) c := by
  rw [matchRow A i _ x f hf b hb, matchCol]
  simp [← hb, hf.eq_iff, eq_comm]

private lemma matchSpare {L : ℕ} (hs : Short M L) (hn : 3*L+3 ≤ n)
    (u : Fin n → M) (j : Fin n) (h : (∏ c, u c) ≠ 0) :
    ∃ b : Fin n, b ≠ j ∧ u b = 1 := by
  by_contra! hall
  have hne : (∏ c ∈ univ.erase j, u c) ≠ 0 := by
    intro hc
    apply h
    rw [← mul_prod_erase _ _ (mem_univ j), hc, mul_zero]
  have hc := hs _ _ hne (fun c hc => hall c (mem_erase.mp hc).1)
  rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin] at hc
  omega

private lemma matchReplace (A : Fin (n+1) → Fin n → M) (i : Fin (n+1))
    (f : Fin n → Fin (n+1)) (hf : Function.Injective f) (hi : ∀ b, f b ≠ i)
    (b : Fin n) (hb : A (f b) b = 1) :
    ∃ g : Fin n → Fin (n+1), Function.Injective g ∧ g b = i ∧
      (∏ c, A (g c) c) = A i b * (∏ c, A (f c) c) := by
  let g : Fin n → Fin (n+1) := fun c => if c = b then i else f c
  have hg : Function.Injective g := by
    intro c d h
    by_cases hc : c = b <;> by_cases hd : d = b <;>
      simp [g, hc, hd, hi, Ne.symm (hi d), hf.eq_iff] at h ⊢
    exact h
  refine ⟨g, hg, by simp [g], ?_⟩
  rw [← mul_prod_erase _ (fun c => A (g c) c) (mem_univ b),
      ← mul_prod_erase _ (fun c => A (f c) c) (mem_univ b), hb, one_mul]
  rw [show g b = i by simp [g]]
  congr 1
  apply prod_congr rfl
  intro c hc
  simp [g, (mem_erase.mp hc).1]

/-- Replacing an incomplete row by an incomplete column preserves the
nonvanishing of every matching product. -/
theorem good_omit {n L : ℕ} (hs : Short M L) (hn : 3*L+3 ≤ n)
    (A : Fin (n+1) → Fin n → M) (i : Fin (n+1)) (j : Fin n) (x : M) :
    Good (A * ∏ b ∈ univ.erase j, cell i b x) ↔
    Good (A * ∏ a ∈ univ.erase i, cell a j x) := by
  constructor
  · intro h f hf
    by_cases hi : ∃ b, f b = i
    · obtain ⟨b, hb⟩ := hi
      rw [← matchHit A i j x f hf b hb]
      exact h f hf
    · push Not at hi
      rw [matchCol, if_neg (hi j)]
      have hh := h f hf
      rw [matchMiss A i _ x f hi] at hh
      obtain ⟨b, hbj, hb⟩ := matchSpare hs hn (fun c => A (f c) c) j hh
      obtain ⟨g, hg, hgi, he⟩ := matchReplace A i f hf hi b hb
      have h' := h g hg
      rw [matchRow A i _ x g hg b hgi, he, if_pos (mem_erase.mpr ⟨hbj, mem_univ b⟩),
        mul_assoc] at h'
      exact fun hz => h' (by rw [hz, mul_zero])
  · intro h f hf
    by_cases hi : ∃ b, f b = i
    · obtain ⟨b, hb⟩ := hi
      rw [matchHit A i j x f hf b hb]
      exact h f hf
    · push Not at hi
      rw [matchMiss A i _ x f hi]
      have hh := h f hf
      rw [matchCol, if_neg (hi j)] at hh
      exact fun hz => hh (by rw [hz, zero_mul])

theorem good_row {n : ℕ} (i : Fin (n+1)) {x : M} (hx : x ≠ 0) :
    Good (∏ j, cell (n := n) i j x) := by
  intro f hf
  by_cases hi : ∃ b, f b = i
  · obtain ⟨b, hb⟩ := hi
    simpa using (matchRow (1 : Fin (n+1) → Fin n → M) i univ x f hf b hb).trans_ne
      (by simpa using hx)
  · push Not at hi
    let _ : Nontrivial M := ⟨⟨x, 0, hx⟩⟩
    simp [rowVal, hi]

theorem not_good {n : ℕ} {A : Fin (n+1) → Fin n → M} {i : Fin (n+1)} {j : Fin n}
    (h : A i j = 0) : ¬ Good A := by
  intro ha
  let f : Fin n → Fin (n+1) := fun c => Equiv.swap j.castSucc i c.castSucc
  have hf : Function.Injective f :=
    (Equiv.swap j.castSucc i).injective.comp (Fin.castSucc_injective n)
  apply ha f hf
  exact prod_eq_zero (mem_univ j) (by simpa [f] using h)

end GridProof

namespace GridProof

/-- Every nonidentity factor spends at least one nonidentity entry.
Each cell accounts for at most L factors, since a zero cell kills the product. -/
private theorem shortImage
    {M T I J : Type} [CommMonoidWithZero M] [CommMonoidWithZero T]
    [Fintype I] [Fintype J] {L : ℕ} (hs : Short M L)
    (q : (I → J → M) →* T) (surj : Function.Surjective q)
    (kill : ∀ A i j, A i j = 0 → q A = 0) :
    Short T (Fintype.card (I × J) * L) := by
  classical
  intro α s f hne hunit
  choose A hA using fun a => surj (f a)
  have hprod : q (∏ a ∈ s, A a) ≠ 0 := by
    rw [map_prod]
    simpa only [hA] using hne
  let hits (z : I × J) := s.filter fun a => A a z.1 z.2 ≠ 1
  have hbound (z : I × J) : (hits z).card ≤ L := by
    refine hs (hits z) (fun a => A a z.1 z.2) ?_ ?_
    · intro hz
      apply hprod
      apply kill _ z.1 z.2
      rw [Finset.prod_apply, Finset.prod_apply]
      rw [← Finset.prod_filter_of_ne (p := fun a => A a z.1 z.2 ≠ 1)]
      · exact hz
      · exact fun _ _ h => h
    · exact fun _ h => (Finset.mem_filter.mp h).2
  have hcover : s ⊆ Finset.univ.biUnion hits := by
    intro a ha
    by_contra h
    apply hunit a ha
    rw [← hA a]
    have h1 : A a = 1 := by
      funext i j
      by_contra hij
      exact h (Finset.mem_biUnion.mpr ⟨(i,j), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨ha,hij⟩⟩)
    rw [h1, map_one]
  calc
    s.card ≤ (Finset.univ.biUnion hits).card := Finset.card_le_card hcover
    _ ≤ ∑ z, (hits z).card := Finset.card_biUnion_le
    _ ≤ ∑ _z : I × J, L := Finset.sum_le_sum fun z _ => hbound z
    _ = _ := by simp

/-- Two grids are identified when they pass exactly the same tests after
multiplication by every possible context. -/
private def testCong {M : Type} [CommMonoid M] (P : M → Prop) : Con M where
  r A B := ∀ C, P (C * A) ↔ P (C * B)
  iseqv := {
    refl := fun _ _ => Iff.rfl
    symm := fun h _ => (h _).symm
    trans := fun h k _ => (h _).trans (k _)
  }
  mul' := by
    intro w x y z h k c
    calc
      P (c * (w * y)) ↔ P (c * y * w) := by rw [mul_comm w y, mul_assoc]
      _ ↔ P (c * y * x) := h _
      _ ↔ P (c * x * y) := by rw [mul_right_comm]
      _ ↔ P (c * x * z) := k _
      _ ↔ P (c * (x * z)) := by rw [mul_assoc]

private abbrev quotientZero {M : Type} [CommMonoidWithZero M] (c : Con M) :
    CommMonoidWithZero c.Quotient where
  __ := c.commMonoid
  zero := c.mk' 0
  zero_mul := by
    intro t
    obtain ⟨a, rfl⟩ := c.mk'_surjective t
    change c.mk' 0 * c.mk' a = c.mk' 0
    rw [← map_mul, zero_mul]
  mul_zero := by
    intro t
    obtain ⟨a, rfl⟩ := c.mk'_surjective t
    change c.mk' a * c.mk' 0 = c.mk' 0
    rw [← map_mul, mul_zero]

private def cellMap {M : Type} [CommMonoidWithZero M] {n : ℕ} (i : Fin (n+1)) (j : Fin n) :
    M →* (Fin (n+1) → Fin n → M) where
  toFun := cell i j
  map_one' := by ext; simp [cell]
  map_mul' := by
    intro x y
    ext a b
    by_cases h : a = i ∧ b = j <;> simp [cell, h]

/-- Adjoin a rectangular grid of copies of S. The deleted row and column
identities hold in the quotient by the matching tests. Restoring the omitted
cell makes every full row and column give the same transition map. -/
noncomputable def successor (S : Stage) : Next S := by
  let n := 3 * S.L + 3
  let i0 : Fin (n+1) := 0
  let j0 : Fin n := ⟨0, by unfold n; omega⟩
  let P : (Fin (n+1) → Fin n → S.M) → Prop := Good
  let c := testCong P
  letI : CommMonoidWithZero c.Quotient := quotientZero c
  let q := c.mk'
  have kill : ∀ (A : Fin (n+1) → Fin n → S.M) i j, A i j = 0 → q A = 0 := by
    intro A i j h
    change c.mk' A = c.mk' 0
    apply c.eq.mpr
    intro C
    exact iff_of_false (not_good (A := C * A) (i := i) (j := j) (by simp [h]))
      (not_good (A := C * 0) (i := i) (j := j) (by simp))
  let e : Fin (n+1) → Fin n → S.M →* c.Quotient :=
    fun i j => q.comp (cellMap i j)
  have hdel : ∀ x i j, (∏ b ∈ Finset.univ.erase j, e i b x) =
      ∏ a ∈ Finset.univ.erase i, e a j x := by
    intro x i j
    change (∏ b ∈ Finset.univ.erase j, q (cell i b x)) =
      ∏ a ∈ Finset.univ.erase i, q (cell a j x)
    rw [← map_prod, ← map_prod]
    apply c.eq.mpr
    intro C
    exact good_omit S.hs (le_refl n) C i j x
  have hrc (x : S.M) (i : Fin (n+1)) (j : Fin n) :
      (∏ b, e i b x) = ∏ a, e a j x := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
        ← Finset.prod_erase_mul Finset.univ (fun a => e a j x) (Finset.mem_univ i),
        hdel]
  let d : S.M →* c.Quotient := {
    toFun := fun x => ∏ j, e i0 j x
    map_one' := by simp
    map_mul' := by intro x y; simp only [map_mul, Finset.prod_mul_distrib]
  }
  have hd (x : S.M) : d x = q (∏ j, cell i0 j x) := by
    rw [map_prod]
    rfl
  refine ⟨⟨c.Quotient, inferInstance, _, shortImage S.hs q c.mk'_surjective kill⟩,
    n, d, e, ?_, ?_, hdel, ?_, ?_⟩
  · intro x i
    exact (hrc x i j0).trans (hrc x i0 j0).symm
  · intro x j
    exact (hrc x i0 j).symm
  · change d 0 = 0
    rw [hd]
    apply kill _ i0 j0
    rw [Finset.prod_apply, Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [cell])
  · intro x hx
    change d x ≠ 0
    rw [hd]
    intro he
    have hp : Good (∏ j, cell i0 j x) ↔ Good (0 : Fin (n+1) → Fin n → S.M) := by
      have hs := (c.eq (a := ∏ j, cell i0 j x) (b := 0)).mp he
      have h := hs 1
      simpa only [one_mul] using h
    exact not_good (A := (0 : Fin (n+1) → Fin n → S.M)) (i := i0) (j := j0) rfl
      (hp.mp (good_row i0 hx))

end GridProof

namespace GridProof

open Finset

variable {B : Type*} [CommRing B]

private lemma sq_cancel {I : Ideal B} (hI : I ^ 2 = ⊥) {a b c d : B}
    (hab : Ideal.Quotient.mk I a = Ideal.Quotient.mk I b)
    (hcd : Ideal.Quotient.mk I c = Ideal.Quotient.mk I d) :
    (a - b) * (c - d) = 0 := by
  have h := Ideal.mul_mem_mul (Ideal.Quotient.eq.mp hab) (Ideal.Quotient.eq.mp hcd)
  rwa [← pow_two, hI, Ideal.mem_bot] at h

/-- The exact first-order expansion when second-order contributions vanish. -/
private lemma sq_prod {I : Ideal B} (hI : I ^ 2 = ⊥)
    {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → B)
    (h : ∀ i, Ideal.Quotient.mk I (f i) = Ideal.Quotient.mk I (g i)) :
    (∏ i ∈ s, f i) - (∏ i ∈ s, g i) =
      ∑ i ∈ s, (f i - g i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hprod : Ideal.Quotient.mk I (∏ i ∈ s, f i) =
        Ideal.Quotient.mk I (∏ i ∈ s, g i) := by
      simp only [map_prod, h]
    rw [prod_insert ha, prod_insert ha, sum_insert ha, erase_insert ha]
    calc
      _ = (f a - g a) * (∏ i ∈ s, f i) +
          f a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) := by
        linear_combination -sq_cancel hI (h a) hprod
      _ = _ := by
        rw [ih, mul_sum]
        congr 1
        refine sum_congr rfl fun i hi => ?_
        have hia : i ≠ a := ne_of_mem_of_not_mem hi ha
        rw [erase_insert_of_ne hia.symm, prod_insert (by simp [ha])]
        ring

private def gridEval {n : ℕ} (x : Fin (n + 1) → Fin n → B) : B :=
  (∑ i, ∏ j, x i j) - ∑ j, ∏ i, x i j

private lemma gridEval_indep {I : Ideal B} (hI : I ^ 2 = ⊥)
    {n : ℕ} {x y : Fin (n + 1) → Fin n → B}
    (h : ∀ i j, Ideal.Quotient.mk I (x i j) = Ideal.Quotient.mk I (y i j))
    (ho : ∀ i j, Ideal.Quotient.mk I (∏ b ∈ univ.erase j, x i b) =
      Ideal.Quotient.mk I (∏ a ∈ univ.erase i, x a j)) :
    gridEval x = gridEval y := by
  unfold gridEval
  rw [sub_eq_sub_iff_sub_eq_sub]
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  simp_rw [fun i => sq_prod hI univ (x i) (y i) (h i),
    fun j => sq_prod hI univ (fun i => x i j) (fun i => y i j) (fun i => h i j)]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  exact sub_eq_zero.mp (by rw [← mul_sub]; exact sq_cancel hI (h i j) (ho i j))

private lemma gridEval_map {I : Ideal B}
    {n : ℕ} {x : Fin (n + 1) → Fin n → B} {u : B ⧸ I}
    (hr : ∀ i, Ideal.Quotient.mk I (∏ j, x i j) = u)
    (hc : ∀ j, Ideal.Quotient.mk I (∏ i, x i j) = u) :
    Ideal.Quotient.mk I (gridEval x) = u := by
  simp only [gridEval, map_sub, map_sum, hr, hc, sum_const, card_fin, succ_nsmul]
  abel

private lemma gridEval_mul {I : Ideal B} (hI : I ^ 2 = ⊥)
    {n : ℕ} {x y : Fin (n + 1) → Fin n → B} {u v : B ⧸ I}
    (hr : ∀ i, Ideal.Quotient.mk I (∏ j, x i j) = u)
    (hc : ∀ j, Ideal.Quotient.mk I (∏ i, x i j) = u)
    (hr' : ∀ i, Ideal.Quotient.mk I (∏ j, y i j) = v)
    (hc' : ∀ j, Ideal.Quotient.mk I (∏ i, y i j) = v) :
    gridEval (fun i j => x i j * y i j) = gridEval x * gridEval y := by
  have hm (a b : B) (ha : Ideal.Quotient.mk I a = u)
      (hb : Ideal.Quotient.mk I b = v) :
      a * b = a * gridEval y + gridEval x * b - gridEval x * gridEval y := by
    linear_combination sq_cancel hI (ha.trans (gridEval_map hr hc).symm)
      (hb.trans (gridEval_map hr' hc').symm)
  rw [gridEval]
  simp_rw [prod_mul_distrib, fun i => hm _ _ (hr i) (hr' i),
    fun j => hm _ _ (hc j) (hc' j)]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_fin,
    ← sum_mul, ← mul_sum, succ_nsmul]
  unfold gridEval
  ring

/-- A grid of multiplicative maps gives a canonical lift through a square-zero ideal.
The sum of row products minus the sum of column products is independent of the
chosen lifts of the individual entries. -/
theorem gridLift {M P : Type} [CommMonoid M] [CommMonoid P] {n : ℕ}
    (d : M →* P) (e : Fin (n + 1) → Fin n → M →* P)
    (row : ∀ x i, (∏ j, e i j x) = d x)
    (col : ∀ x j, (∏ i, e i j x) = d x)
    (deleted : ∀ x i j, (∏ b ∈ Finset.univ.erase j, e i b x) =
      ∏ a ∈ Finset.univ.erase i, e a j x)
    {R : Type*} [CommRing R] (I : Ideal R) (hI : I ^ 2 = ⊥) (h : P →* R ⧸ I) :
    ∃ f : M →* R, (∀ x, Ideal.Quotient.mk I (f x) = h (d x)) ∧
      ∀ g : P →* R, (∀ x, Ideal.Quotient.mk I (g x) = h x) → ∀ x, g (d x) = f x := by
  choose z hz using fun p => Ideal.Quotient.mk_surjective (I := I) (h p)
  let t (x : M) (i : Fin (n + 1)) (j : Fin n) := z (e i j x)
  have tr (x : M) (i : Fin (n + 1)) :
      Ideal.Quotient.mk I (∏ j, t x i j) = h (d x) := by
    simp only [map_prod, t, hz]
    rw [← map_prod, row]
  have tc (x : M) (j : Fin n) :
      Ideal.Quotient.mk I (∏ i, t x i j) = h (d x) := by
    simp only [map_prod, t, hz]
    rw [← map_prod, col]
  have ind (x : M) (y : Fin (n + 1) → Fin n → R)
      (hy : ∀ i j, Ideal.Quotient.mk I (y i j) = h (e i j x)) :
      gridEval (t x) = gridEval y := by
    apply gridEval_indep hI
    · exact fun i j => (hz _).trans (hy i j).symm
    · intro i j
      simp only [map_prod, t, hz]
      rw [← map_prod, ← map_prod, deleted]
  let f : M →* R := {
    toFun := fun x => gridEval (t x)
    map_one' := by
      rw [ind 1 (fun _ _ => 1) (by simp)]
      simp [gridEval]
    map_mul' := by
      intro a b
      rw [ind (a * b) (fun i j => t a i j * t b i j) (by simp [t, hz])]
      exact gridEval_mul hI (tr a) (tc a) (tr b) (tc b) }
  refine ⟨f, fun x => gridEval_map (tr x) (tc x), ?_⟩
  intro g hg x
  change g (d x) = gridEval (t x)
  rw [ind x (fun i j => g (e i j x)) (fun _ _ => hg _)]
  simp only [gridEval, ← map_prod, row, col, sum_const, card_fin, succ_nsmul]
  abel

end GridProof

namespace GridProof
noncomputable section

/- Iterate the grid extension. Keep the operation abstract while proving
compatibility, so no particular grid ever has to be expanded. -/
variable (step : ∀ S : Stage, Next S) (S : Stage)

def tower : ℕ → Stage
  | 0 => S
  | i + 1 => (step (tower i)).T

abbrev Obj (i : ℕ) := (tower step S i).M

def up (i : ℕ) : Obj step S i →* Obj step S (i + 1) :=
  (step (tower step S i)).d

def transit (i j : ℕ) (h : i ≤ j) : Obj step S i →* Obj step S j :=
  Nat.leRec (motive := fun k _ => Obj step S i →* Obj step S k)
    (MonoidHom.id _) (fun {k} _ g => (up step S k).comp g) h

lemma transit_self (i : ℕ) (x : Obj step S i) : transit step S i i le_rfl x = x := by
  unfold transit
  rw [Nat.leRec_self]
  rfl

lemma transit_succ (i j : ℕ) (h : i ≤ j) (x : Obj step S i) :
    transit step S i (j + 1) (Nat.le_succ_of_le h) x =
      up step S j (transit step S i j h x) := by
  unfold transit
  rw [Nat.leRec_succ _ _ h]
  rfl

instance gridSystem : DirectedSystem (Obj step S) (transit step S · · ·) where
  map_self := fun {_} x => transit_self step S _ x
  map_map := by
    intro k j i hij hjk x
    induction k, hjk using Nat.le_induction with
    | base => rw [transit_self]
    | succ k hk ih =>
      rw [transit_succ step S j k hk, transit_succ step S i k (hij.trans hk), ih]

abbrev Limit := DirectLimit (Obj step S) (transit step S)

def into (i : ℕ) : Obj step S i →* Limit step S where
  toFun x := ⟦⟨i, x⟩⟧
  map_one' := (DirectLimit.one_def i).symm
  map_mul' x y := (DirectLimit.mul_def i x y).symm

theorem into_up (i : ℕ) (x : Obj step S i) :
    into step S (i+1) (up step S i x) = into step S i x := by
  have h := DirectLimit.mk_apply (f := transit step S) i (i+1) x (Nat.le_succ i)
  rw [transit_succ step S i i le_rfl, transit_self] at h
  exact h

lemma transit_zero (i j : ℕ) (h : i ≤ j) (x : Obj step S i) :
    transit step S i j h x = 0 ↔ x = 0 := by
  induction j, h using Nat.le_induction with
  | base => rw [transit_self]
  | succ j hj ih =>
    rw [transit_succ step S i j hj, ← ih]
    exact ⟨fun he => by
      by_contra hn
      exact (step (tower step S j)).d_ne _ hn he,
      fun he => by rw [he]; exact (step (tower step S j)).d_zero⟩

theorem into_ne (i : ℕ) (x : Obj step S i) (hx : x ≠ 0) :
    into step S i x ≠ into step S i 0 := by
  intro he
  obtain ⟨j, hj, hj', h⟩ := Quotient.exact he
  exact hx ((transit_zero step S i j hj x).mp
    (h.trans ((transit_zero step S i j hj' 0).mpr rfl)))

/-- Every multiplicative lift defined one stage further has the same
restriction. The lifted value on the current stage always exists. -/
lemma one_stage (B : Type) [CommRing B] (I : Ideal B) (hI : I ^ 2 = ⊥)
    (p : Limit step S →* B ⧸ I) (i : ℕ) :
    ∃ f : Obj step S i →* B,
      (∀ x, Ideal.Quotient.mk I (f x) = p (into step S i x)) ∧
      ∀ g : Obj step S (i+1) →* B,
        (∀ y, Ideal.Quotient.mk I (g y) = p (into step S (i+1) y)) →
        ∀ x, g (up step S i x) = f x := by
  let t := step (tower step S i)
  obtain ⟨f, hf, huniq⟩ := gridLift t.d t.e t.row t.col t.deleted I hI
    (p.comp (into step S (i+1)))
  refine ⟨f, ?_, huniq⟩
  intro x
  exact (hf x).trans (congrArg p (into_up step S i x))

/-- The canonical stage lifts glue. For uniqueness, any global lift
already restricts to a lift one stage further. -/
theorem lift_limit (B : Type) [CommRing B] (I : Ideal B) (hI : I ^ 2 = ⊥)
    (p : Limit step S →* B ⧸ I) :
    ∃! g : Limit step S →* B, ∀ x, Ideal.Quotient.mk I (g x) = p x := by
  choose f hf hu using one_stage step S B I hI p
  have adj (i) (x) : f (i+1) (up step S i x) = f i x :=
    hu i (f (i+1)) (hf (i+1)) x
  have compat (i j : ℕ) (h : i ≤ j) (x : Obj step S i) :
      f i x = f j (transit step S i j h x) := by
    induction j, h using Nat.le_induction with
    | base => rw [transit_self]
    | succ j hj ih => rw [transit_succ step S i j hj, adj, ih]
  let g : Limit step S →* B :=
    { toFun := DirectLimit.lift (transit step S) (fun i => f i) compat
      map_one' := DirectLimit.lift_one f compat
      map_mul' := DirectLimit.lift_mul f compat }
  refine ⟨g, ?_, ?_⟩
  · intro x
    obtain ⟨i, y, rfl⟩ := DirectLimit.exists_eq_mk (transit step S) x
    exact hf i y
  · intro a ha
    apply MonoidHom.ext
    intro x
    obtain ⟨i, y, rfl⟩ := DirectLimit.exists_eq_mk (transit step S) x
    change a (into step S i y) = f i y
    rw [← into_up step S i y]
    exact hu i (a.comp (into step S (i+1))) (fun z => ha _) y

end
end GridProof

namespace GridProof

/-- The difference of two distinct basis elements is a nonzero square-zero element. -/
theorem bad (D : Type) [CommMonoid D] (x z : D) (hxx : x * x = z) (hxz : x * z = z)
    (hzz : z * z = z) (hne : x ≠ z) : ¬ IsReduced (MonoidAlgebra ℚ D) := by
  intro hred
  have hn : IsNilpotent (MonoidAlgebra.of ℚ D x - MonoidAlgebra.of ℚ D z) := by
    refine ⟨2, ?_⟩
    rw [pow_two, sub_mul, mul_sub, mul_sub, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      hxx, hxz, mul_comm z x, hxz, hzz]
    simp
  exact hne (MonoidAlgebra.of_injective (sub_eq_zero.mp hn.eq_zero))

/-- Transfer the unique lifting property along the universal property of the monoid algebra. -/
theorem etale (D : Type) [CommMonoid D]
    (h : ∀ (B : Type) [CommRing B] (I : Ideal B), I ^ 2 = ⊥ →
      ∀ p : D →* B ⧸ I, ∃! g : D →* B, ∀ x, Ideal.Quotient.mk I (g x) = p x) :
    Algebra.FormallyEtale ℚ (MonoidAlgebra ℚ D) := by
  refine Algebra.FormallyEtale.iff_comp_bijective.mpr fun B _ _ I hI => ?_
  constructor
  · intro f g hfg
    apply (MonoidAlgebra.lift ℚ B D).symm.injective
    exact (h B I hI ((MonoidAlgebra.lift ℚ (B ⧸ I) D).symm
      ((Ideal.Quotient.mkₐ ℚ I).comp f))).unique (fun _ => rfl)
        (fun x => DFunLike.congr_fun hfg.symm (MonoidAlgebra.of ℚ D x))
  · intro f
    obtain ⟨g, hg, _⟩ := h B I hI ((MonoidAlgebra.lift ℚ (B ⧸ I) D).symm f)
    refine ⟨MonoidAlgebra.lift ℚ B D g, (MonoidAlgebra.lift ℚ (B ⧸ I) D).symm.injective ?_⟩
    apply MonoidHom.ext
    intro x
    change Ideal.Quotient.mk I (MonoidAlgebra.lift ℚ B D g (MonoidAlgebra.of ℚ D x)) = _
    rw [MonoidAlgebra.lift_of]
    exact hg x

end GridProof

namespace GridProof

/-- Every nilpotent is already in an étale subalgebra, where it vanishes. -/
private theorem reducedUnion (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    (h : OMA.S_mo_368849.IsIndEtale k A) : IsReduced A := by
  classical
  constructor
  intro x hx
  obtain ⟨B, hB, het⟩ := h {x}
  have := Algebra.FormallyUnramified.isReduced_of_field k B
  let y : B := ⟨x, hB (by simp)⟩
  have hy : IsNilpotent y := by
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, Subtype.ext (by change x ^ n = 0; exact hn)⟩
  exact congrArg B.val (IsReduced.eq_zero y hy)

universe u v

/-- Transport the counterexample to arbitrary, independent universe levels. -/
theorem bridge (D : Type) [CommMonoid D]
    (hf : Algebra.FormallyEtale ℚ (MonoidAlgebra ℚ D))
    (hb : ¬ IsReduced (MonoidAlgebra ℚ D)) :
    ¬ (type_of% @OMA.S_mo_368849.main.{u,v}) := by
  intro h
  let A := ULift.{v} (MonoidAlgebra ℚ D)
  let k := ULift.{u} ℚ
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ k).injective
  let : Algebra k A := ULift.algebra' ℚ A
  have : IsScalarTower ℚ k A :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.FormallyEtale ℚ A :=
    Algebra.FormallyEtale.of_equiv
      (ULift.algEquiv.symm : MonoidAlgebra ℚ D ≃ₐ[ℚ] A)
  have : Algebra.FormallyEtale ℚ k :=
    Algebra.FormallyEtale.of_equiv (ULift.algEquiv.symm : ℚ ≃ₐ[ℚ] k)
  have hae : Algebra.FormallyEtale k A :=
    Algebra.FormallyEtale.of_restrictScalars (R := ℚ)
  have : IsReduced A := reducedUnion k A (h k A hae)
  let e : MonoidAlgebra ℚ D ≃+* A := ULift.ringEquiv.symm
  exact hb (isReduced_of_injective e e.injective)

end GridProof

namespace GridProof

/-- The two images stay distinct even after all the grid enlargements.
Their difference in the ordinary monoid algebra is square-zero. -/
theorem exampleOverQ (step : ∀ S : Stage, Next S) (S : Stage) (x : S.M)
    (hne : x ≠ 0) (hsq : x * x = 0) :
    ¬ IsReduced (MonoidAlgebra ℚ (Limit step S)) := by
  let j : S.M →* Limit step S := into step S 0
  apply bad _ (j x) (j 0)
  · rw [← map_mul, hsq]
  · rw [← map_mul, mul_zero]
  · rw [← map_mul, mul_zero]
  · exact into_ne step S 0 x hne

end GridProof

open GridProof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368849.main) := by
  obtain ⟨S, x, hne, hsq⟩ := seed
  exact bridge (Limit successor S) (etale _ (lift_limit successor S))
    (exampleOverQ successor S x hne hsq)
