import OMAStatements.S_oeis_a241968
import Mathlib
set_option maxHeartbeats 320000000 in
section
set_option maxRecDepth 24000 in
section

open Finset

namespace ResidueLayers

abbrev V (w : ℕ) := Fin w

def maskOf : {w : ℕ} → (V w → Bool) → BitVec w
  | 0, _ => 0
  | w+1, p => BitVec.concat (maskOf (fun i : Fin w => p i.succ)) (p 0)

def member {w : ℕ} (s : BitVec w) (i : V w) : Bool := s.getLsbD i.val

theorem maskOf_member {w : ℕ} (p : V w → Bool) (i : V w) :
    member (maskOf p) i = p i := by
  induction w with
  | zero => exact Fin.elim0 i
  | succ w ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [maskOf, member]
    · simpa [maskOf, member] using ih (fun j => p j.succ) j

theorem mask_ext {w : ℕ} {s t : BitVec w} (h : ∀ i : V w, member s i = member t i) : s = t := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simpa [member, BitVec.getLsbD_eq_getElem, hi] using h ⟨i,hi⟩

def subset {w : ℕ} (s t : BitVec w) : Prop := s &&& t = s
instance {w : ℕ} (s t : BitVec w) : Decidable (subset s t) := inferInstanceAs (Decidable (_ = _))

theorem subset_iff {w : ℕ} (s t : BitVec w) :
    subset s t ↔ ∀ i : V w, member s i = true → member t i = true := by
  constructor
  · intro h i hi
    have he := congrArg (fun a => member a i) h
    simp only [member, BitVec.getLsbD_and] at he
    simp only [member] at hi ⊢
    simpa [hi] using he
  · intro h
    apply mask_ext
    intro i
    have he := h i
    simp only [member, BitVec.getLsbD_and] at *
    cases hs : s.getLsbD i.val <;> simp_all

def ideal {w : ℕ} (E : V w → V w → Prop) (s : BitVec w) : Prop :=
  ∀ u v : V w, E u v → member s v = true → member s u = true

instance {w : ℕ} (E : V w → V w → Prop) [DecidableRel E] (s : BitVec w) :
    Decidable (ideal E s) :=
  inferInstanceAs (Decidable (∀ u v : V w, E u v → member s v = true → member s u = true))

variable {w : ℕ} (E : V w → V w → Prop) (z : V w)

def HistOK (k : ℕ) (s : BitVec w) (r : V w → Fin (k+2)) : Prop :=
  (∀ i, member s i = true ↔ (r i).val ≤ k) ∧ r z = 0 ∧
    ∀ i j, E i j → r i ≤ r j

abbrev Hist (k : ℕ) (s : BitVec w) := {r : V w → Fin (k+2) // HistOK E z k s r}

noncomputable instance histFintype (k : ℕ) (s : BitVec w) : Fintype (Hist E z k s) := by
  classical
  infer_instance

private def trunc (k : ℕ) (r : V w → Fin (k+3)) : V w → Fin (k+2) :=
  fun i => ⟨min (r i).val (k+1), by omega⟩

private def below (k : ℕ) (r : V w → Fin (k+3)) : BitVec w :=
  maskOf (fun i => decide ((r i).val ≤ k))

private theorem below_member (k : ℕ) (r : V w → Fin (k+3)) (i : V w) :
    member (below k r) i = true ↔ (r i).val ≤ k := by
  simp [below, maskOf_member]

private def descend (k : ℕ) (s : BitVec w) (r : Hist E z (k+1) s) :
    Σ t : {t : BitVec w // subset t s ∧ ideal E t}, Hist E z k t.val := by
  have ht : subset (below k r.val) s := by
    apply (subset_iff _ _).2
    intro i hi
    exact (r.property.1 i).2 (by have := (below_member k r.val i).1 hi; omega)
  have hideal : ideal E (below k r.val) := by
    intro i j hE hj
    apply (below_member k r.val i).2
    have hnat : (r.val i).val ≤ (r.val j).val := r.property.2.2 i j hE
    exact hnat.trans ((below_member k r.val j).1 hj)
  refine ⟨⟨below k r.val, ht, hideal⟩, ⟨trunc k r.val, ?_⟩⟩
  refine ⟨fun i => ?_, ?_, fun i j h => ?_⟩
  · rw [below_member]
    change (r.val i).val ≤ k ↔ min (r.val i).val (k+1) ≤ k
    omega
  · apply Fin.ext
    simp [trunc, r.property.2.1]
  · change min (r.val i).val (k+1) ≤ min (r.val j).val (k+1)
    exact min_le_min (show (r.val i).val ≤ (r.val j).val from r.property.2.2 i j h) le_rfl

private def raised (k : ℕ) (s t : BitVec w) (r : V w → Fin (k+2)) (i : V w) : Fin (k+3) :=
  if member t i then ⟨(r i).val, by have := (r i).isLt; omega⟩
  else if member s i then ⟨k+1, by omega⟩ else ⟨k+2, by omega⟩

private def ascend (k : ℕ) (s : BitVec w) (hs : ideal E s)
    (x : Σ t : {t : BitVec w // subset t s ∧ ideal E t}, Hist E z k t.val) :
    Hist E z (k+1) s := by
  let t := x.1.val
  have hts : subset t s := x.1.property.1
  have ht : ideal E t := x.1.property.2
  let r := x.2.val
  have hm : ∀ i, member t i = true ↔ (r i).val ≤ k := x.2.property.1
  have hz : r z = 0 := x.2.property.2.1
  have hE : ∀ i j, E i j → r i ≤ r j := x.2.property.2.2
  have sub := (subset_iff t s).mp hts
  refine ⟨raised k s t r, ?_, ?_, ?_⟩
  · intro i
    by_cases hti : member t i = true
    · simp [raised, hti, sub i hti, (Nat.le_succ_of_le ((hm i).mp hti))]
    · by_cases hsi : member s i = true <;> simp [raised, hti, hsi]
  · have htz := (hm z).2 (by simp [hz])
    apply Fin.ext
    simp [raised, htz, hz]
  · intro i j h
    by_cases htj : member t j = true
    · have hti := ht i j h htj
      change (raised k s t r i).val ≤ (raised k s t r j).val
      simpa only [raised, htj, hti, ↓reduceIte] using (show (r i).val ≤ (r j).val from hE i j h)
    · by_cases hsj : member s j = true
      · have hsi := hs i j h hsj
        by_cases hti : member t i = true
        · have hi := (hm i).mp hti
          change (raised k s t r i).val ≤ (raised k s t r j).val
          simpa only [raised, hti, htj, hsj, Bool.false_eq_true, ↓reduceIte] using Nat.le_succ_of_le hi
        · simp [raised, hti, htj, hsi, hsj]
      · have hi := (raised k s t r i).isLt
        change (raised k s t r i).val ≤ (raised k s t r j).val
        simp only [raised, htj, hsj, Bool.false_eq_true, ↓reduceIte]
        omega

noncomputable def histEquiv (k : ℕ) (s : BitVec w) (hs : ideal E s) :
    Hist E z (k+1) s ≃ Σ t : {t : BitVec w // subset t s ∧ ideal E t}, Hist E z k t.val where
  toFun := descend E z k s
  invFun := ascend E z k s hs
  left_inv x := by
    obtain ⟨r, hr⟩ := x
    apply Subtype.ext
    funext i
    apply Fin.ext
    change (raised k s (below k r) (trunc k r) i).val = (r i).val
    by_cases hti : member (below k r) i = true
    · simp [raised, hti, trunc, min_eq_left ((below_member k r i).mp hti |> Nat.le_succ_of_le)]
    · have hi : ¬ (r i).val ≤ k := mt (below_member k r i).mpr hti
      by_cases hsi : member s i = true
      · have hi' := (hr.1 i).mp hsi
        simp [raised, hti, hsi]
        omega
      · have hi' := mt (hr.1 i).mpr hsi
        have hu := (r i).isLt
        simp [raised, hti, hsi]
        omega
  right_inv x := by
    obtain ⟨⟨t,hts,ht⟩,r,hm,hz,hE⟩ := x
    have hmask : below k (raised k s t r) = t := by
      apply mask_ext
      intro i
      by_cases hti : member t i = true
      · have hr := (hm i).mp hti
        simp [below, maskOf_member, raised, hti, hr]
      · cases hs : member s i <;> simp [below, maskOf_member, raised, hti, hs]
    have hsub : (descend E z k s (ascend E z k s hs ⟨⟨t,hts,ht⟩,⟨r,hm,hz,hE⟩⟩)).1 =
        ⟨t,hts,ht⟩ := Subtype.ext hmask
    apply Sigma.ext hsub
    apply (Subtype.heq_iff_coe_eq (fun x => by rw [hsub])).2
    funext i
    apply Fin.ext
    change (trunc k (raised k s t r) i).val = (r i).val
    by_cases hti : member t i = true
    · have hr := (hm i).mp hti
      simp [trunc, raised, hti, min_eq_left (Nat.le_succ_of_le hr)]
    · have hr : ¬ (r i).val ≤ k := mt (hm i).mpr hti
      have hri := (r i).isLt
      cases hs : member s i <;> simp [trunc, raised, hti, hs] <;> omega

private def initial (s : BitVec w) (i : V w) : Fin 2 := if member s i then 0 else 1

private theorem initial_zero (s : BitVec w) (i : V w) :
    (initial s i).val = 0 ↔ member s i = true := by
  cases h : member s i <;> simp [initial, h]

theorem hist_zero (s : BitVec w) (hs : ideal E s) :
    Fintype.card (Hist E z 0 s) = if member s z then 1 else 0 := by
  by_cases hz : member s z = true
  · let key : Hist E z 0 s := ⟨initial s, by
      refine ⟨fun i => ?_, ?_, fun i j h => ?_⟩
      · simpa using (initial_zero s i).symm
      · apply Fin.ext; exact (initial_zero s z).2 hz
      · by_cases hj : member s j = true
        · have hi := hs i j h hj
          simp [initial, hi, hj]
        · simp [initial, hj]; omega⟩
    have equal (r : Hist E z 0 s) : r = key := by
      apply Subtype.ext
      funext i
      apply Fin.ext
      have h := r.property.1 i
      have hn := (r.val i).isLt
      by_cases hi : member s i = true
      · have h' := h.mp hi
        simp [key, initial, hi]
        omega
      · have h' := mt h.mpr hi
        simp [key, initial, hi]
        omega
    let iso : Hist E z 0 s ≃ Unit :=
      {toFun := fun _ => (), invFun := fun _ => key, left_inv := fun r => (equal r).symm,
       right_inv := fun _ => rfl}
    rw [Fintype.card_congr iso]
    simp [hz]
  · have he : IsEmpty (Hist E z 0 s) := ⟨fun r => hz ((r.property.1 z).2 (by
       have h := r.property.2.1
       rw [h]
       decide))⟩
    simp [hz]

def ideals [DecidableRel E] : List (BitVec w) :=
  ((List.finRange (2^w)).map BitVec.ofFin).filter (fun s => decide (ideal E s))

theorem mem_ideals [DecidableRel E] (s : BitVec w) : s ∈ ideals E ↔ ideal E s := by
  simp only [ideals, List.mem_filter, decide_eq_true_eq, List.mem_map, List.mem_finRange, true_and]
  constructor
  · exact And.right
  · intro h
    exact ⟨⟨s.toFin, by simp⟩,h⟩

theorem ideals_nodup [DecidableRel E] : (ideals E).Nodup := by
  unfold ideals
  apply List.Nodup.filter
  apply List.Nodup.map
  · intro i j h
    exact congrArg BitVec.toFin h
  · exact List.nodup_finRange _

def tables (xs : List (BitVec w)) (z : V w) : ℕ → List (BitVec w × ℕ)
  | 0 => xs.map fun s => (s, if member s z then 1 else 0)
  | k+1 =>
    let prev := tables xs z k
    xs.map fun s => (s, (prev.map (fun p => if subset p.1 s then p.2 else 0)).sum)

private theorem hist_step [DecidableRel E] (k : ℕ) (s : BitVec w) (hs : ideal E s) :
    Fintype.card (Hist E z (k+1) s) =
      ((ideals E).map (fun t => if subset t s then Fintype.card (Hist E z k t) else 0)).sum := by
  classical
  let good := {t : BitVec w // subset t s ∧ ideal E t}
  rw [Fintype.card_congr (histEquiv E z k s hs), Fintype.card_sigma]
  rw [← List.sum_toFinset _ (ideals_nodup E)]
  rw [← sum_filter]
  let u := ((ideals E).toFinset.filter (fun t => subset t s))
  have hu : ∀ t, t ∈ u ↔ subset t s ∧ ideal E t := by
    intro t
    simp [u, mem_ideals, and_comm]
  exact (sum_subtype u hu (fun t => Fintype.card (Hist E z k t))).symm

private theorem tables_sound [DecidableRel E] (k : ℕ) :
    tables (ideals E) z k = (ideals E).map (fun s => (s,Fintype.card (Hist E z k s))) := by
  induction k with
  | zero =>
    unfold tables
    apply List.map_congr_left
    intro s hm
    rw [hist_zero E z s ((mem_ideals E s).mp hm)]
  | succ k ih =>
    unfold tables
    rw [ih]
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro s hm
    rw [hist_step E z k s ((mem_ideals E s).mp hm)]

def total [DecidableRel E] (z : V w) (k : ℕ) : ℕ :=
  ((tables (ideals E) z k).lookup (BitVec.allOnes w)).getD 0

private theorem lookup_values {α β : Type} [DecidableEq α] (xs : List α) (f : α → β) (x : α)
    (h : x ∈ xs) : (xs.map (fun a => (a,f a))).lookup x = some (f x) := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases he : x = a
    · subst a
      simp
    · have hm : x ∈ xs := (List.mem_cons.mp h).resolve_left he
      have hb : (x == a) = false := beq_eq_false_iff_ne.mpr he
      simp [List.lookup, hb, ih hm]

theorem total_sound [DecidableRel E] (k : ℕ) :
    total E z k = Fintype.card (Hist E z k (BitVec.allOnes w)) := by
  unfold total
  rw [tables_sound, lookup_values]
  · rfl
  · apply (mem_ideals E _).mpr
    intro u v _ _
    simp [member, u.isLt]

noncomputable instance labelFintype (k : ℕ) :
    Fintype ({r : V w → Fin (k+1) // r z = 0 ∧ ∀ i j, E i j → r i ≤ r j}) := by
  classical
  infer_instance

noncomputable def fullEquiv (k : ℕ) : Hist E z k (BitVec.allOnes w) ≃
    {r : V w → Fin (k+1) // r z = 0 ∧ ∀ i j, E i j → r i ≤ r j} := by
  have on (i : V w) : member (BitVec.allOnes w) i = true := by
    simp [member, i.isLt]
  refine ⟨fun r => ⟨fun i => ⟨(r.val i).val, by
      have ht := (r.property.1 i).mp (on i); omega⟩, ?_, ?_⟩,
    fun r => ⟨fun i => (r.val i).castSucc, ?_, ?_, ?_⟩, ?_, ?_⟩
  · apply Fin.ext
    change (r.val z).val = 0
    exact congrArg Fin.val r.property.2.1
  · intro i j h
    exact r.property.2.2 i j h
  · intro i
    have hi := Nat.le_of_lt_succ (r.val i).isLt
    simp [on i,hi]
  · apply Fin.ext
    change (r.val z).val = 0
    exact congrArg Fin.val r.property.1
  · intro i j h
    exact r.property.2 i j h
  · intro r; apply Subtype.ext; rfl
  · intro r; apply Subtype.ext; rfl

theorem total_labels [DecidableRel E] (k : ℕ) : total E z k =
    Fintype.card ({r : V w → Fin (k+1) // r z = 0 ∧ ∀ i j, E i j → r i ≤ r j}) := by
  rw [total_sound E z k, Fintype.card_congr (fullEquiv E z k)]

def edgeList (E : V w → V w → Prop) [DecidableRel E] : List (V w × V w) :=
  ((List.finRange w).flatMap (fun u => (List.finRange w).map (fun v => (u,v)))).filter
    (fun p => decide (E p.1 p.2))

theorem edgeList_mem (E : V w → V w → Prop) [DecidableRel E] (u v : V w) :
    (u,v) ∈ edgeList E ↔ E u v := by
  simp [edgeList]

def fastIdeals (edges : List (V w × V w)) : List (BitVec w) :=
  ((List.finRange (2^w)).map BitVec.ofFin).filter
    (fun s => edges.all (fun p => !member s p.2 || member s p.1))

theorem fastIdeals_eq [DecidableRel E] : fastIdeals (edgeList E) = ideals E := by
  apply List.filter_congr
  intro s _
  have h : (edgeList E).all (fun p => !member s p.2 || member s p.1) = true ↔ ideal E s := by
    simp only [List.all_eq_true, Bool.or_eq_true]
    constructor
    · intro h u v hv hs
      exact (h (u,v) ((edgeList_mem E u v).2 hv)).resolve_left (by simp [hs])
    · rintro h ⟨u,v⟩ hv
      by_cases hs : member s v = true
      · exact Or.inr (h u v ((edgeList_mem E u v).1 hv) hs)
      · exact Or.inl (by simp [Bool.eq_false_iff.mpr hs])
  exact Bool.eq_iff_iff.mpr (h.trans (by simp))

private def history (xs : List (BitVec w)) (z : V w) : ℕ → List (List (BitVec w × ℕ))
  | 0 => [tables xs z 0]
  | k+1 =>
    let prev := history xs z k
    (xs.map fun s => (s, (prev.head!.map (fun p => if subset p.1 s then p.2 else 0)).sum)) :: prev

private theorem history_eq (xs : List (BitVec w)) (z : V w) (k : ℕ) :
    history xs z k = (List.range (k+1)).reverse.map (tables xs z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have head : ((List.range (k+1)).reverse.map (tables xs z)).head! = tables xs z k := by
      rw [List.range_succ, List.reverse_append]
      rfl
    rw [history, ih, head, List.range_succ (n := k+1), List.reverse_append]
    rfl

def fastTotals (edges : List (V w × V w)) (z : V w) (k : ℕ) : List ℕ :=
  (history (fastIdeals edges) z k).reverse.map (fun row => (row.lookup (BitVec.allOnes w)).getD 0)

theorem fastTotals_eq [DecidableRel E] (k : ℕ) :
    fastTotals (edgeList E) z k = (List.range (k+1)).map (total E z) := by
  simp [fastTotals, history_eq, fastIdeals_eq, total, List.map_reverse, List.map_map, Function.comp_def]

end ResidueLayers

abbrev ArrayN (m n : ℕ) := Fin m → Fin (n+1)
def valAt {m n : ℕ} (x : ArrayN m n) (i : ℕ) : ℕ := if h : i < m then x ⟨i,h⟩ else 0

def preSum {m n : ℕ} (x : ArrayN m n) (i : Fin (m+1)) : ℕ :=
  ∑ j ∈ range i.val, valAt x j

def PrefixN (m n : ℕ) := {p : Fin (m+1) → ℕ // p 0 = 0 ∧ ∀ i : Fin m, p i.castSucc ≤ p i.succ ∧ p i.succ ≤ p i.castSucc+n}

theorem prefix_zero {m n : ℕ} (x : ArrayN m n) : preSum x 0 = 0 := by simp [preSum]

theorem prefix_step {m n : ℕ} (x : ArrayN m n) (i : Fin m) :
    preSum x i.succ = preSum x i.castSucc + (x i : ℕ) := by
  simp [preSum, Finset.sum_range_succ, valAt, i.isLt]

def toPrefix {m n : ℕ} (x : ArrayN m n) : PrefixN m n := by
  refine ⟨preSum x, prefix_zero x, ?_⟩
  intro i
  rw [prefix_step]
  have := (x i).isLt
  omega

def fromPrefix {m n : ℕ} (p : PrefixN m n) : ArrayN m n := fun i =>
  ⟨p.1 i.succ - p.1 i.castSucc, by have := p.2.2 i; omega⟩

theorem from_to {m n : ℕ} (x : ArrayN m n) : fromPrefix (toPrefix x) = x := by
  funext i; apply Fin.ext
  change preSum x i.succ - preSum x i.castSucc = (x i : ℕ)
  rw [prefix_step]
  omega

theorem to_from {m n : ℕ} (p : PrefixN m n) : toPrefix (fromPrefix p) = p := by
  apply Subtype.ext
  funext i
  have h : ∀ k, (hk : k ≤ m) → preSum (fromPrefix p) ⟨k, by omega⟩ = p.1 ⟨k, by omega⟩ := by
    intro k hk
    induction k with
    | zero => simpa [prefix_zero] using p.2.1.symm
    | succ k ih =>
      have hk' : k < m := by omega
      have ih' := ih (by omega)
      have hs := prefix_step (fromPrefix p) (⟨k,hk'⟩ : Fin m)
      have ht := (p.2.2 ⟨k,hk'⟩).1
      simp only [fromPrefix] at hs
      dsimp at hs
      simp only [Fin.succ_mk, Fin.castSucc_mk] at hs ht
      omega
  exact h i.val (by have := i.isLt; omega)

def prefixEquiv (m n : ℕ) : ArrayN m n ≃ PrefixN m n where
  toFun := toPrefix
  invFun := fromPrefix
  left_inv := from_to
  right_inv := to_from

def qVal (b : Fin 256) (i : ℕ) : ℕ := ∑ j ∈ range i, if b.val.testBit j then 1 else 0

def qGood (b : Fin 256) : Prop := ∀ i < 5, qVal b (i+4) ≤ qVal b i + 2

def residueEdge (b : Fin 256) (i j : Fin 9) : Prop :=
  (∃ k < 8, i.val = k ∧ j.val = k+1 ∧ b.val.testBit k = false) ∨
  (∃ k < 8, i.val = k+1 ∧ j.val = k ∧ b.val.testBit k = true) ∨
  (∃ k < 5, i.val = k+4 ∧ j.val = k ∧ qVal b (k+4) = qVal b k+2)

instance (b : Fin 256) : Decidable (qGood b) := by unfold qGood; infer_instance
instance (b : Fin 256) (i j : Fin 9) : Decidable (residueEdge b i j) := by unfold residueEdge; infer_instance

theorem qVal_zero (b : Fin 256) : qVal b 0 = 0 := by simp [qVal]
theorem qVal_step (b : Fin 256) (i : ℕ) : qVal b (i+1) = qVal b i + if b.val.testBit i then 1 else 0 := by
  unfold qVal
  rw [Finset.sum_range_succ]

def bitsOfPrefix (n : ℕ) (p : PrefixN 8 n) : Fin 256 :=
  (BitVec.ofFnLE (fun i : Fin 8 => decide (p.1 i.castSucc / n < p.1 i.succ / n))).toFin

theorem bitsOfPrefix_bit (n : ℕ) (p : PrefixN 8 n) (i : Fin 8) :
    (bitsOfPrefix n p).val.testBit i.val = decide (p.1 i.castSucc / n < p.1 i.succ / n) := by
  exact BitVec.getLsb_ofFnLE _ i

theorem quot_step (n : ℕ) (hn : 0 < n) (p : PrefixN 8 n) (i : Fin 8) :
    p.1 i.castSucc / n ≤ p.1 i.succ / n ∧ p.1 i.succ / n ≤ p.1 i.castSucc / n + 1 := by
  constructor
  · exact Nat.div_le_div_right (p.2.2 i).1
  · have h := Nat.div_le_div_right (c := n) (p.2.2 i).2
    have he : p.1 i.castSucc + n = p.1 i.castSucc + 1*n := by omega
    rw [he, Nat.add_mul_div_right _ _ hn] at h
    exact h

theorem qVal_prefix (n : ℕ) (hn : 0 < n) (p : PrefixN 8 n) (i : Fin 9) :
    qVal (bitsOfPrefix n p) i.val = p.1 i / n := by
  have h : ∀ k, (hk : k ≤ 8) → qVal (bitsOfPrefix n p) k = p.1 ⟨k, by omega⟩ / n := by
    intro k hk
    induction k with
    | zero => simp [qVal_zero, p.2.1]
    | succ k ih =>
      have hk8 : k < 8 := by omega
      have hi := ih (by omega)
      have hs := quot_step n hn p ⟨k,hk8⟩
      have hb := bitsOfPrefix_bit n p ⟨k,hk8⟩
      rw [qVal_step, hb, hi]
      simp only [Fin.succ_mk, Fin.castSucc_mk] at hs hb ⊢
      split_ifs with hh <;> simp only [decide_eq_true_eq] at hh <;> omega
  exact h i.val (by have := i.isLt; omega)

def windowPrefix (n : ℕ) (p : PrefixN 8 n) : Prop :=
  ∀ k, (hk : k < 5) → p.1 ⟨k+4, by omega⟩ ≤ p.1 ⟨k, by omega⟩ + 2*n

def residueOf (n : ℕ) (hn : 0 < n) (p : PrefixN 8 n) : Fin 9 → Fin n :=
  fun i => ⟨p.1 i % n, Nat.mod_lt _ hn⟩

theorem prefix_qGood (n : ℕ) (hn : 0 < n) (p : PrefixN 8 n) (hp : windowPrefix n p) :
    qGood (bitsOfPrefix n p) := by
  intro k hk
  rw [qVal_prefix n hn p ⟨k+4, by omega⟩, qVal_prefix n hn p ⟨k, by omega⟩]
  have h := Nat.div_le_div_right (c := n) (hp k hk)
  rw [Nat.add_mul_div_right _ 2 hn] at h
  exact h

theorem le_div_mod_lex (a b n : ℕ) :
    a ≤ b ↔ a/n < b/n ∨ (a/n = b/n ∧ a%n ≤ b%n) := by
  constructor
  · intro hab
    have hdiv := Nat.div_le_div_right (c := n) hab
    rcases lt_or_eq_of_le hdiv with h | h
    · exact Or.inl h
    · right; refine ⟨h, ?_⟩
      have ha := Nat.mod_add_div a n
      have hb := Nat.mod_add_div b n
      rw [h] at ha
      omega
  · rintro (h | ⟨h, hm⟩)
    · exact (Nat.lt_of_div_lt_div h).le
    · have ha := Nat.mod_add_div a n
      have hb := Nat.mod_add_div b n
      rw [h] at ha
      omega

theorem le_add_mul_lex (a b k n : ℕ) (hn : 0 < n) :
    a ≤ b+k*n ↔ a/n < b/n+k ∨ (a/n = b/n+k ∧ a%n ≤ b%n) := by
  rw [le_div_mod_lex, Nat.add_mul_div_right _ _ hn, Nat.add_mul_mod_self_right]

theorem prefix_residueEdge (n : ℕ) (hn : 0 < n) (p : PrefixN 8 n) (hp : windowPrefix n p) :
    ∀ i j, residueEdge (bitsOfPrefix n p) i j → residueOf n hn p i ≤ residueOf n hn p j := by
  intro i j he
  rcases he with ⟨k,hk,hi,hj,hbit⟩ | ⟨k,hk,hi,hj,hbit⟩ | ⟨k,hk,hi,hj,hq⟩
  · have hi' : i = (⟨k, by omega⟩ : Fin 9) := Fin.ext hi
    have hj' : j = (⟨k+1, by omega⟩ : Fin 9) := Fin.ext hj
    simp only [hi', hj']
    change p.1 ⟨k, by omega⟩ % n ≤ p.1 ⟨k+1, by omega⟩ % n
    have hs := quot_step n hn p (⟨k,hk⟩ : Fin 8)
    have hb := bitsOfPrefix_bit n p (⟨k,hk⟩ : Fin 8)
    rw [hbit] at hb
    have hb' : ¬ p.1 (⟨k,hk⟩ : Fin 8).castSucc / n < p.1 (⟨k,hk⟩ : Fin 8).succ / n := by
      intro hc
      simp at hb
      simp only [Fin.succ_mk, Fin.castSucc_mk] at hc
      omega
    have hle := (p.2.2 (⟨k,hk⟩ : Fin 8)).1
    simp only [Fin.succ_mk, Fin.castSucc_mk] at hs hb' hle
    have hh := (le_div_mod_lex _ _ n).1 hle
    omega
  · have hi' : i = (⟨k+1, by omega⟩ : Fin 9) := Fin.ext hi
    have hj' : j = (⟨k, by omega⟩ : Fin 9) := Fin.ext hj
    simp only [hi', hj']
    change p.1 ⟨k+1, by omega⟩ % n ≤ p.1 ⟨k, by omega⟩ % n
    have hs := quot_step n hn p (⟨k,hk⟩ : Fin 8)
    have hb := bitsOfPrefix_bit n p (⟨k,hk⟩ : Fin 8)
    rw [hbit] at hb
    have hb' : p.1 (⟨k,hk⟩ : Fin 8).castSucc / n < p.1 (⟨k,hk⟩ : Fin 8).succ / n := by
      exact of_decide_eq_true hb.symm
    have hle := (p.2.2 (⟨k,hk⟩ : Fin 8)).2
    simp only [Fin.succ_mk, Fin.castSucc_mk] at hs hb' hle
    have heq : p.1 ⟨k+1, by omega⟩ / n = p.1 ⟨k, by omega⟩ / n + 1 := by omega
    have hh := (le_add_mul_lex _ _ 1 n hn).1 (by simpa using hle)
    omega
  · have hi' : i = (⟨k+4, by omega⟩ : Fin 9) := Fin.ext hi
    have hj' : j = (⟨k, by omega⟩ : Fin 9) := Fin.ext hj
    simp only [hi', hj']
    change p.1 ⟨k+4, by omega⟩ % n ≤ p.1 ⟨k, by omega⟩ % n
    rw [qVal_prefix n hn p ⟨k+4, by omega⟩, qVal_prefix n hn p ⟨k, by omega⟩] at hq
    have hh := (le_add_mul_lex _ _ 2 n hn).1 (hp k hk)
    omega

abbrev Labels (b : Fin 256) (n : ℕ) :=
  {r : Fin 9 → Fin n // (r 0 : ℕ) = 0 ∧ ∀ i j, residueEdge b i j → r i ≤ r j}

abbrev Parts (n : ℕ) := Σ b : Fin 256, {r : Labels b n // qGood b}

def partsValue (n : ℕ) (b : Fin 256) (r : Fin 9 → Fin n) (i : Fin 9) : ℕ :=
  qVal b i.val * n + r i

theorem partsValue_div (n : ℕ) (hn : 0 < n) (b : Fin 256) (r : Fin 9 → Fin n) (i : Fin 9) :
    partsValue n b r i / n = qVal b i.val := by
  unfold partsValue
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt (r i).isLt]
  omega

theorem partsValue_mod (n : ℕ) (b : Fin 256) (r : Fin 9 → Fin n) (i : Fin 9) :
    partsValue n b r i % n = r i := by
  unfold partsValue
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (r i).isLt]

def parts_prefix (n : ℕ) (hn : 0 < n) (b : Fin 256) (r : Labels b n) :
    PrefixN 8 n := by
  refine ⟨partsValue n b r.1, ?_, ?_⟩
  · simp [partsValue, qVal_zero, r.2.1]
  · intro i
    have hs := qVal_step b i.val
    have hs' : qVal b i.succ.val = qVal b i.castSucc.val + if b.val.testBit i.val then 1 else 0 := by simpa using hs
    have h0 : partsValue n b r.1 i.castSucc / n = qVal b i.castSucc.val := partsValue_div n hn b r.1 _
    have h1 : partsValue n b r.1 i.succ / n = qVal b i.succ.val := partsValue_div n hn b r.1 _
    constructor
    · apply (le_div_mod_lex _ _ n).2
      rw [h0, h1, hs']
      cases hb : b.val.testBit i.val with
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, lt_self_iff_false, false_or, true_and]
        rw [partsValue_mod, partsValue_mod]
        exact r.2.2 _ _ (Or.inl ⟨i.val,i.isLt,rfl,rfl,hb⟩)
      | true => simp
    · have hh : partsValue n b r.1 i.succ ≤ partsValue n b r.1 i.castSucc + 1*n := by
        apply (le_add_mul_lex _ _ 1 n hn).2
        rw [h0, h1, hs']
        cases hb : b.val.testBit i.val with
        | false => simp
        | true =>
          simp only [hb, Bool.true_eq_false, ↓reduceIte, lt_self_iff_false, false_or, true_and]
          rw [partsValue_mod, partsValue_mod]
          exact r.2.2 _ _ (Or.inr (Or.inl ⟨i.val,i.isLt,rfl,rfl,hb⟩))
      simpa using hh

theorem parts_window (n : ℕ) (hn : 0 < n) (b : Fin 256) (r : Labels b n) (hg : qGood b) :
    windowPrefix n (parts_prefix n hn b r) := by
  intro k hk
  change partsValue n b r.1 ⟨k+4, by omega⟩ ≤ partsValue n b r.1 ⟨k, by omega⟩ + 2*n
  apply (le_add_mul_lex _ _ 2 n hn).2
  rw [partsValue_div n hn, partsValue_div n hn]
  have hq := hg k hk
  rcases lt_or_eq_of_le hq with h | h
  · exact Or.inl h
  · right
    refine ⟨h, ?_⟩
    rw [partsValue_mod, partsValue_mod]
    exact r.2.2 _ _ (Or.inr (Or.inr ⟨k,hk,rfl,rfl,h⟩))

def partsToGoodPrefix (n : ℕ) (hn : 0 < n) (z : Parts n) : {p : PrefixN 8 n // windowPrefix n p} :=
  ⟨parts_prefix n hn z.1 z.2.1, parts_window n hn z.1 z.2.1 z.2.2⟩

def goodPrefixToParts (n : ℕ) (hn : 0 < n) (z : {p : PrefixN 8 n // windowPrefix n p}) : Parts n :=
  ⟨bitsOfPrefix n z.1, ⟨⟨residueOf n hn z.1, by
    constructor
    · simp [residueOf, z.1.2.1]
    · exact prefix_residueEdge n hn z.1 z.2⟩, prefix_qGood n hn z.1 z.2⟩⟩

theorem goodPrefix_roundtrip (n : ℕ) (hn : 0 < n) (z : {p : PrefixN 8 n // windowPrefix n p}) :
    partsToGoodPrefix n hn (goodPrefixToParts n hn z) = z := by
  apply Subtype.ext; apply Subtype.ext; funext i
  change qVal (bitsOfPrefix n z.1) i.val * n + z.1.1 i % n = z.1.1 i
  rw [qVal_prefix n hn z.1 i]
  simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div (z.1.1 i) n

theorem parts_bits_roundtrip (n : ℕ) (hn : 0 < n) (b : Fin 256) (r : Labels b n) :
    bitsOfPrefix n (parts_prefix n hn b r) = b := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 8
  · have h := bitsOfPrefix_bit n (parts_prefix n hn b r) (⟨k,hk⟩ : Fin 8)
    change (bitsOfPrefix n (parts_prefix n hn b r)).val.testBit k =
      decide (partsValue n b r.1 (⟨k,hk⟩ : Fin 8).castSucc / n <
        partsValue n b r.1 (⟨k,hk⟩ : Fin 8).succ / n) at h
    rw [partsValue_div n hn, partsValue_div n hn] at h
    simp only [Fin.succ_mk, Fin.castSucc_mk] at h
    simp only [qVal_step] at h
    cases hb : b.val.testBit k <;> simp [hb] at h ⊢ <;> exact h
  · have hp : 2^8 ≤ 2^k := Nat.pow_le_pow_right (by omega) (by omega)
    have ha : (bitsOfPrefix n (parts_prefix n hn b r)).val < 2^k := lt_of_lt_of_le (bitsOfPrefix n (parts_prefix n hn b r)).isLt hp
    have hb : b.val < 2^k := lt_of_lt_of_le b.isLt hp
    rw [Nat.testBit_eq_false_of_lt ha, Nat.testBit_eq_false_of_lt hb]

theorem labels_heq {n : ℕ} {a b : Fin 256} (h : a = b)
    (x : {r : Labels a n // qGood a}) (y : {r : Labels b n // qGood b})
    (hval : x.1.1 = y.1.1) : x ≍ y := by
  subst b
  apply heq_of_eq
  apply Subtype.ext
  apply Subtype.ext
  exact hval

theorem parts_roundtrip (n : ℕ) (hn : 0 < n) (z : Parts n) :
    goodPrefixToParts n hn (partsToGoodPrefix n hn z) = z := by
  rcases z with ⟨b,r,hg⟩
  have hb := parts_bits_roundtrip n hn b r
  apply Sigma.ext hb
  apply labels_heq hb
  funext i
  apply Fin.ext
  exact partsValue_mod n b r.1 i

def partsEquiv (n : ℕ) (hn : 0 < n) : {p : PrefixN 8 n // windowPrefix n p} ≃ Parts n where
  toFun := goodPrefixToParts n hn
  invFun := partsToGoodPrefix n hn
  left_inv := goodPrefix_roundtrip n hn
  right_inv := parts_roundtrip n hn

namespace WindowPartCounts

private noncomputable def fiber_equiv (b : Fin 256) (n : ℕ) (h : qGood b) :
    {r : Labels b (n+1) // qGood b} ≃
      {r : Fin 9 → Fin (n+1) // r 0 = 0 ∧ ∀ i j, residueEdge b i j → r i ≤ r j} where
  toFun r := ⟨r.val.val, Fin.ext r.val.property.1, r.val.property.2⟩
  invFun r := ⟨⟨r.val,congrArg Fin.val r.property.1,r.property.2⟩,h⟩
  left_inv r := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv r := by apply Subtype.ext; rfl

theorem fiber (b : Fin 256) (n : ℕ) :
    Fintype.card {r : Labels b (n+1) // qGood b} =
      if qGood b then Fintype.card
        {r : Fin 9 → Fin (n+1) // r 0 = 0 ∧ ∀ i j, residueEdge b i j → r i ≤ r j}
      else 0 := by
  by_cases h : qGood b
  · rw [if_pos h]
    exact Fintype.card_congr (fiber_equiv b n h)
  · rw [if_neg h]
    letI : IsEmpty {r : Labels b (n+1) // qGood b} := ⟨fun r => h r.property⟩
    exact Fintype.card_of_isEmpty

theorem part_count (n : ℕ) :
    Fintype.card (Parts (n+1)) =
      ∑ b : Fin 256, if qGood b then
        Fintype.card {r : Fin 9 → Fin (n+1) // r 0 = 0 ∧ ∀ i j, residueEdge b i j → r i ≤ r j}
      else 0 := by
  rw [Fintype.card_sigma]
  apply sum_congr rfl
  intro b _
  exact fiber b n

end WindowPartCounts

namespace OMA.S_oeis_a241968

private theorem window_sum {n : ℕ} (x : ArrayN 8 n) (k : ℕ) (hk : k < 5) :
    preSum x ⟨k+4, by omega⟩ =
      preSum x ⟨k, by omega⟩ + ∑ t ∈ range 4, get x (k+t) := by
  unfold preSum
  simp only
  rw [sum_range_add]
  rfl

theorem good_window {n : ℕ} (x : ArrayN 8 n) :
    good x = true ↔ windowPrefix n (toPrefix x) := by
  simp only [good, decide_eq_true_eq]
  constructor
  · intro h k hk
    change preSum x ⟨k+4, by omega⟩ ≤ preSum x ⟨k, by omega⟩ + 2*n
    rw [window_sum x k hk]
    have hh := h k hk
    omega
  · intro h k hk
    have hh := h k hk
    change preSum x ⟨k+4, by omega⟩ ≤ preSum x ⟨k, by omega⟩ + 2*n at hh
    rw [window_sum x k hk] at hh
    omega

abbrev ArrayGood (n : ℕ) := {x : ArrayN 8 n // good x = true}

noncomputable def goodArrayEquiv (n : ℕ) :
    ArrayGood n ≃ {p : PrefixN 8 n // windowPrefix n p} :=
  Equiv.subtypeEquiv (prefixEquiv 8 n) (fun x => good_window x)

theorem card_arrays (n : ℕ) : a n = (Fintype.card (ArrayGood n) : ℤ) := by
  unfold a ArrayGood
  rw [Fintype.card_subtype]

end OMA.S_oeis_a241968

section pat
variable {L : ℕ} (P : (Fin L → ℕ) → Prop)

def ordEq (y z : Fin L → ℕ) : Prop := ∀ i j, (y i < y j ↔ z i < z j) ∧ (y i = y j ↔ z i = z j)

def PF {m : ℕ} (x : Fin L → Fin m) : Prop := P (fun i => (x i : ℕ))

def embS {N : ℕ} (S : Finset (Fin N)) {k : ℕ} (hS : S.card = k) (j : Fin k) : Fin N :=
  ((orderIsoOfFin S hS) j).1

def rkS {N : ℕ} (S : Finset (Fin N)) {k : ℕ} (hS : S.card = k) (v : Fin N) (hv : v ∈ S) : Fin k :=
  (orderIsoOfFin S hS).symm ⟨v, hv⟩

theorem embS_mem {N : ℕ} (S : Finset (Fin N)) {k : ℕ} (hS : S.card = k) (j : Fin k) : embS S hS j ∈ S :=
  ((orderIsoOfFin S hS) j).2

theorem embS_lt {N : ℕ} (S : Finset (Fin N)) {k : ℕ} (hS : S.card = k) (j j' : Fin k) :
    embS S hS j < embS S hS j' ↔ j < j' := by
  unfold embS
  have := (orderIsoOfFin S hS).lt_iff_lt (x := j) (y := j')
  rw [← this]; rfl

theorem embS_inj {N : ℕ} (S : Finset (Fin N)) {k : ℕ} (hS : S.card = k) (j j' : Fin k) :
    embS S hS j = embS S hS j' ↔ j = j' := by
  unfold embS
  constructor
  · intro h
    exact (orderIsoOfFin S hS).injective (Subtype.ext h)
  · intro h; rw [h]

theorem embS_rkS {N : ℕ} (S : Finset (Fin N)) {k : ℕ} (hS : S.card = k) (v : Fin N) (hv : v ∈ S) :
    embS S hS (rkS S hS v hv) = v := by
  unfold embS rkS
  simp

theorem rkS_embS {N : ℕ} (S : Finset (Fin N)) {k : ℕ} (hS : S.card = k) (j : Fin k) :
    rkS S hS (embS S hS j) (embS_mem S hS j) = j := by
  unfold embS rkS
  exact (orderIsoOfFin S hS).symm_apply_apply j

theorem rkS_congr {N : ℕ} (S : Finset (Fin N)) {k : ℕ} (hS : S.card = k) {v w : Fin N} (h : v = w)
    (hv : v ∈ S) (hw : w ∈ S) : rkS S hS v hv = rkS S hS w hw := by
  subst h; rfl

theorem rkS_set {N : ℕ} {S S' : Finset (Fin N)} {k : ℕ} (hS : S.card = k) (hS' : S'.card = k) (h : S' = S)
    (v : Fin N) (hv : v ∈ S') (hv' : v ∈ S) : rkS S' hS' v hv = rkS S hS v hv' := by
  subst h; rfl

theorem ordEq_emb {N k : ℕ} (S : Finset (Fin N)) (hS : S.card = k) (y : Fin L → Fin k) :
    ordEq (fun i => (embS S hS (y i) : ℕ)) (fun i => (y i : ℕ)) := by
  intro i j
  constructor
  · exact embS_lt S hS (y i) (y j)
  · constructor
    · intro h
      have := (embS_inj S hS (y i) (y j)).1 (Fin.ext h)
      show (y i : ℕ) = (y j : ℕ)
      rw [this]
    · intro h
      have := Fin.ext h
      show (embS S hS (y i) : ℕ) = (embS S hS (y j) : ℕ)
      rw [this]

def pat_equiv (hP : ∀ y z, ordEq y z → (P y ↔ P z)) (n k : ℕ) :
    {x : Fin L → Fin (n+1) // PF P x ∧ (univ.image x).card = k} ≃
      {S : Finset (Fin (n+1)) // S.card = k} × {y : Fin L → Fin k // Function.Surjective y ∧ PF P y} where
  toFun x :=
    ⟨⟨univ.image x.1, x.2.2⟩,
      ⟨fun i => rkS _ x.2.2 (x.1 i) (mem_image_of_mem _ (mem_univ _)),
        by
          have hx : ∀ i, embS _ x.2.2 (rkS _ x.2.2 (x.1 i) (mem_image_of_mem _ (mem_univ _))) = x.1 i :=
            fun i => embS_rkS _ _ _ _
          constructor
          · intro j
            obtain ⟨i, _, hi⟩ := mem_image.1 (embS_mem (univ.image x.1) x.2.2 j)
            refine ⟨i, ?_⟩
            exact (rkS_congr _ _ hi _ (embS_mem _ _ _)).trans (rkS_embS _ _ _)
          · have := x.2.1
            unfold PF at this ⊢
            refine (hP _ _ ?_).1 this
            have := ordEq_emb (L := L) (univ.image x.1) x.2.2
              (fun i => rkS _ x.2.2 (x.1 i) (mem_image_of_mem _ (mem_univ _)))
            simp only [hx] at this
            intro i j
            exact (this i j)⟩⟩
  invFun p := ⟨fun i => embS p.1.1 p.1.2 (p.2.1 i), by
      have hy : ordEq (fun i => (embS p.1.1 p.1.2 (p.2.1 i) : ℕ)) (fun i => (p.2.1 i : ℕ)) :=
        ordEq_emb _ _ _
      refine ⟨(hP _ _ hy).2 p.2.2.2, ?_⟩
      have : univ.image (fun i => embS p.1.1 p.1.2 (p.2.1 i)) = p.1.1 := by
        ext v
        simp only [mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact embS_mem _ _ _
        · intro hv
          obtain ⟨i, hi⟩ := p.2.2.1 (rkS _ p.1.2 v hv)
          exact ⟨i, by rw [hi]; exact embS_rkS _ _ _ _⟩
      rw [this]; exact p.1.2⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    exact embS_rkS _ _ _ _
  right_inv p := by
    have hS : univ.image (fun i => embS p.1.1 p.1.2 (p.2.1 i)) = p.1.1 := by
      ext v
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact embS_mem _ _ _
      · intro hv
        obtain ⟨i, hi⟩ := p.2.2.1 (rkS _ p.1.2 v hv)
        exact ⟨i, by rw [hi]; exact embS_rkS _ _ _ _⟩
    refine Prod.ext (Subtype.ext hS) (Subtype.ext (funext fun i => ?_))
    show rkS (image (fun i => embS p.1.1 p.1.2 (p.2.1 i)) univ) _ _ _ = p.2.1 i
    exact (rkS_set (S := p.1.1) (S' := image (fun i => embS p.1.1 p.1.2 (p.2.1 i)) univ)
      p.1.2 _ hS _ _ (embS_mem _ _ _)).trans (rkS_embS p.1.1 p.1.2 (p.2.1 i))

open Classical in
theorem count_pat (hP : ∀ y z, ordEq y z → (P y ↔ P z)) (n : ℕ) :
    (univ.filter (fun x : Fin L → Fin (n+1) => PF P x)).card =
      ∑ k ∈ range (L+1), (n+1).choose k *
        (univ.filter (fun y : Fin L → Fin k => Function.Surjective y ∧ PF P y)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun x : Fin L → Fin (n+1) => (univ.image x).card)
    (t := range (L+1))]
  · apply sum_congr rfl
    intro k _
    have h1 : ((univ.filter (fun x : Fin L → Fin (n+1) => PF P x)).filter
        (fun x => (univ.image x).card = k)).card =
        Fintype.card {x : Fin L → Fin (n+1) // PF P x ∧ (univ.image x).card = k} := by
      rw [filter_filter, Fintype.card_subtype]
    rw [h1, Fintype.card_congr (pat_equiv P hP n k), Fintype.card_prod, Fintype.card_subtype,
      Fintype.card_subtype]
    congr 1
    have : (univ.filter (fun S : Finset (Fin (n+1)) => S.card = k)) =
        powersetCard k (univ : Finset (Fin (n+1))) := by
      ext S; simp [mem_powersetCard]
    rw [this, card_powersetCard]
    simp
  · intro x _
    simp only [coe_range, Set.mem_Iio]
    have := card_image_le (s := (univ : Finset (Fin L))) (f := x)
    simp at this
    omega
end pat

variable {L : ℕ} (i0 : Fin L) (P : (Fin L → ℕ) → Prop)
variable (hP : ∀ f : Fin L → ℕ, P (fun i => f i + 1) ↔ P f)

abbrev MinAssignments (n : ℕ) := {x : Fin L → Fin n // P (fun i => (x i : ℕ)) ∧ ∀ i, x i0 ≤ x i}
abbrev PosAssignments (n : ℕ) := {x : Fin L → Fin (n+1) // P (fun i => (x i : ℕ)) ∧ (∀ i, x i0 ≤ x i) ∧ x i0 ≠ 0}

def shiftEquiv (n : ℕ) : MinAssignments i0 P n ≃ PosAssignments i0 P n where
  toFun x := ⟨fun i => ⟨x.1 i + 1, by have := (x.1 i).isLt; omega⟩,
    (hP _).2 x.2.1, by intro i; have := x.2.2 i; change (x.1 i0 : ℕ) ≤ x.1 i at this; change (x.1 i0 : ℕ)+1 ≤ (x.1 i : ℕ)+1; omega,
    by intro h; have hh := congrArg Fin.val h; simp at hh⟩
  invFun x := by
    have hpos (i : Fin L) : 0 < (x.1 i : ℕ) := by
      have h0 : 0 < (x.1 i0 : ℕ) := by
        have hne : (x.1 i0 : ℕ) ≠ 0 := by intro h; apply x.2.2.2; exact Fin.ext h
        omega
      have hle := x.2.2.1 i
      change (x.1 i0 : ℕ) ≤ x.1 i at hle
      omega
    refine ⟨(fun i => ⟨(x.1 i : ℕ)-1, by have := (x.1 i).isLt; have := hpos i; omega⟩), ?_, ?_⟩
    · apply (hP _).1
      have he : (fun i => ((x.1 i : ℕ)-1)+1) = (fun i => (x.1 i : ℕ)) := by
        funext i; have := hpos i; omega
      rw [he]
      exact x.2.1
    · intro i
      change (x.1 i0 : ℕ)-1 ≤ (x.1 i : ℕ)-1
      have h := x.2.2.1 i
      change (x.1 i0 : ℕ) ≤ x.1 i at h
      omega
  left_inv x := by
    apply Subtype.ext; funext i; apply Fin.ext; simp
  right_inv x := by
    apply Subtype.ext; funext i; apply Fin.ext
    have h : 0 < (x.1 i : ℕ) := by
      have h0 : (x.1 i0 : ℕ) ≠ 0 := by intro he; apply x.2.2.2; exact Fin.ext he
      have hle := x.2.2.1 i
      change (x.1 i0 : ℕ) ≤ x.1 i at hle
      omega
    simp only
    omega

abbrev ZeroAssignments (n : ℕ) := {x : Fin L → Fin (n+1) // P (fun i => (x i : ℕ)) ∧ (∀ i, x i0 ≤ x i) ∧ x i0 = 0}

noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

include hP in
theorem fixed_zero_card (n : ℕ) :
    Fintype.card (ZeroAssignments i0 P n) + Fintype.card (MinAssignments i0 P n) =
      Fintype.card (MinAssignments i0 P (n+1)) := by
  have he := Fintype.card_congr (shiftEquiv i0 P hP n)
  rw [he]
  let S := (univ : Finset (Fin L → Fin (n+1))).filter (fun x => P (fun i => (x i : ℕ)) ∧ ∀ i, x i0 ≤ x i)
  have hc := card_filter_add_card_filter_not (s := S) (fun x => x i0 = 0)
  simpa [S, ZeroAssignments, PosAssignments, MinAssignments, Fintype.card_subtype, filter_filter, and_assoc] using hc

def minPred (i0 : Fin L) (P : (Fin L → ℕ) → Prop) (f : Fin L → ℕ) : Prop := P f ∧ ∀ i, f i0 ≤ f i

theorem minPred_order (hOrder : ∀ y z, ordEq y z → (P y ↔ P z)) :
    ∀ y z, ordEq y z → (minPred i0 P y ↔ minPred i0 P z) := by
  intro y z h
  have hh : (∀ i, y i0 ≤ y i) ↔ (∀ i, z i0 ≤ z i) := by
    simp only [← not_lt]
    exact forall_congr' (fun i => not_congr (h i i0).1)
  simp only [minPred, hOrder y z h, hh]

theorem count_min (hOrder : ∀ y z, ordEq y z → (P y ↔ P z)) (n : ℕ) :
    Fintype.card (MinAssignments i0 P (n+1)) =
      ∑ k ∈ range (L+1), (n+1).choose k *
        (univ.filter (fun y : Fin L → Fin k => Function.Surjective y ∧ PF (minPred i0 P) y)).card := by
  have h := count_pat (minPred i0 P) (minPred_order i0 P hOrder) n
  simpa [MinAssignments, minPred, PF, Fintype.card_subtype] using h

noncomputable def patWeights (i0 : Fin L) (P : (Fin L → ℕ) → Prop) (k : ℕ) : ℕ :=
  (univ.filter (fun y : Fin L → Fin k => Function.Surjective y ∧ PF (minPred i0 P) y)).card

theorem weights_zero : patWeights i0 P 0 = 0 := by
  classical
  have : IsEmpty (Fin L → Fin 0) := ⟨fun f => Fin.elim0 (f i0)⟩
  simp [patWeights]

theorem min_any (hOrder : ∀ y z, ordEq y z → (P y ↔ P z)) (n : ℕ) :
    Fintype.card (MinAssignments i0 P n) =
      ∑ k ∈ range (L+1), n.choose k * patWeights i0 P k := by
  classical
  cases n with
  | zero =>
    have : IsEmpty (Fin L → Fin 0) := ⟨fun f => Fin.elim0 (f i0)⟩
    have hempty : IsEmpty (MinAssignments i0 P 0) := ⟨fun f => Fin.elim0 (f.1 i0)⟩
    have hc : Fintype.card (MinAssignments i0 P 0) = 0 := Fintype.card_eq_zero
    rw [hc]
    symm
    apply sum_eq_zero
    intro k hk
    cases k with
    | zero => simp [weights_zero]
    | succ k => simp
  | succ n => exact count_min i0 P hOrder n

theorem fixed_newton (hShift : ∀ f : Fin L → ℕ, P (fun i => f i + 1) ↔ P f) (hOrder : ∀ y z, ordEq y z → (P y ↔ P z)) (n : ℕ) :
    Fintype.card (ZeroAssignments i0 P n) =
      ∑ k ∈ range L, n.choose k * patWeights i0 P (k+1) := by
  classical
  have hc := fixed_zero_card i0 P hShift n
  rw [min_any i0 P hOrder n, min_any i0 P hOrder (n+1)] at hc
  rw [sum_range_succ', sum_range_succ'] at hc
  simp only [weights_zero, Nat.mul_zero, zero_add] at hc
  have hsum : (∑ k ∈ range L, (n+1).choose (k+1) * patWeights i0 P (k+1)) =
      (∑ k ∈ range L, n.choose (k+1) * patWeights i0 P (k+1)) +
      ∑ k ∈ range L, n.choose k * patWeights i0 P (k+1) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    rw [Nat.choose_succ_succ]
    ring
  rw [hsum] at hc
  omega

def orderPred (E : Fin L → Fin L → Prop) (f : Fin L → ℕ) : Prop :=
  ∀ i j, E i j → f i ≤ f j

noncomputable def weights (i0 : Fin L) (E : Fin L → Fin L → Prop) (k : ℕ) : ℕ :=
  patWeights i0 (orderPred E) (k+1)

theorem order_shift (E : Fin L → Fin L → Prop) (f : Fin L → ℕ) :
    orderPred E (fun i => f i + 1) ↔ orderPred E f := by
  simp only [orderPred, Nat.add_le_add_iff_right]

theorem order_invariant (E : Fin L → Fin L → Prop) :
    ∀ y z, ordEq y z → (orderPred E y ↔ orderPred E z) := by
  intro y z h
  unfold orderPred
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro _
  rw [← not_lt, ← not_lt]
  exact not_congr (h j i).1

open Classical in
theorem fixed_zero_choose (i0 : Fin L) (E : Fin L → Fin L → Prop) (n : ℕ) :
    Fintype.card {r : Fin L → Fin (n+1) // r i0 = 0 ∧ ∀ i j, E i j → r i ≤ r j} =
      ∑ k ∈ range L, weights i0 E k * n.choose k := by
  have he : {r : Fin L → Fin (n+1) // r i0 = 0 ∧ ∀ i j, E i j → r i ≤ r j} ≃
      ZeroAssignments i0 (orderPred E) n := by
    apply Equiv.subtypeEquivRight
    intro r
    constructor
    · rintro ⟨hz, hp⟩
      refine ⟨?_, ?_, hz⟩
      · exact hp
      · intro i; rw [hz]; exact Fin.zero_le _
    · rintro ⟨hp, _, hz⟩
      exact ⟨hz, hp⟩
  rw [Fintype.card_congr he, fixed_newton i0 (orderPred E) (order_shift E) (order_invariant E) n]
  apply sum_congr rfl
  intro k _
  simp [weights, Nat.mul_comm]

namespace NewtonValues

theorem values_of_samples (d : ℕ) (A values : ℕ → ℕ)
    (hpoly : ∃ b : ℕ → ℕ, ∀ n, A (n+1) = ∑ k ∈ range d, b k * n.choose k)
    (hsample : ∀ n < d, A (n+1) = ∑ k ∈ range d, values k * n.choose k) :
    ∀ n, A (n+1) = ∑ k ∈ range d, values k * n.choose k := by
  obtain ⟨b, hb⟩ := hpoly
  have heq : ∀ k < d, b k = values k := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have h := (hb k).symm.trans (hsample k hk)
      have hleft : ∑ j ∈ range d, b j * k.choose j = ∑ j ∈ range (k+1), b j * k.choose j := by
        symm
        apply sum_subset (range_mono (by omega))
        intro j hj hnot
        have hjk : k < j := by simp only [mem_range] at hnot; omega
        simp [Nat.choose_eq_zero_of_lt hjk]
      have hright : ∑ j ∈ range d, values j * k.choose j = ∑ j ∈ range (k+1), values j * k.choose j := by
        symm
        apply sum_subset (range_mono (by omega))
        intro j hj hnot
        have hjk : k < j := by simp only [mem_range] at hnot; omega
        simp [Nat.choose_eq_zero_of_lt hjk]
      rw [hleft, hright, Finset.sum_range_succ, Finset.sum_range_succ] at h
      have hprev : ∑ j ∈ range k, b j * k.choose j = ∑ j ∈ range k, values j * k.choose j := by
        apply sum_congr rfl
        intro j hj
        have hjk : j < k := mem_range.mp hj
        have hjd : j < d := by omega
        rw [ih j hjk hjd]
      simp only [Nat.choose_self, mul_one] at h
      omega
  intro n
  rw [hb n]
  apply sum_congr rfl
  intro k hk
  rw [heq k (mem_range.mp hk)]
end NewtonValues

open Finset

namespace WindowCountModel

theorem aggregate {Q : Type} [Fintype Q] (d : ℕ) (allow : Q → Prop)
    [DecidablePred allow] (f : Q → ℕ → ℕ) (w : Q → ℕ → ℕ)
    (hf : ∀ q n, f q n = ∑ k ∈ range d, w q k * n.choose k) (n : ℕ) :
    (∑ q, if allow q then f q n else 0) =
      ∑ k ∈ range d, (∑ q, if allow q then w q k else 0) * n.choose k := by
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [hf q n]
  by_cases hq : allow q <;> simp [hq]

end WindowCountModel

open PowerSeries Finset

namespace WindowArithmetic
noncomputable def geo : PowerSeries ℚ := PowerSeries.mk 1

theorem geo_cancel : geo * (1 - X) = 1 := PowerSeries.mk_one_mul_one_sub_eq_one ℚ

theorem choose_series (k : ℕ) :
    PowerSeries.mk (fun n : ℕ => (n.choose k : ℚ)) = X^k * geo^(k+1) := by
  rw [geo, PowerSeries.mk_one_pow_eq_mk_choose_add]
  ext n
  rw [mul_comm, PowerSeries.coeff_mul_X_pow']
  simp only [PowerSeries.coeff_mk]
  by_cases h : k ≤ n
  · simp only [if_pos h]
    congr 2
    omega
  · simp only [if_neg h]
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    norm_num

theorem geo_cancel_pow (k : ℕ) (hk : k ≤ 8) :
    geo^(k+1) * (1-X)^9 = (1-X)^(8-k) := by
  calc
    _ = (geo*(1-X))^(k+1) * (1-X)^(8-k) := by
      rw [mul_pow, mul_assoc, ← pow_add]
      rw [show k + 1 + (8-k) = 9 by omega]
    _ = _ := by rw [geo_cancel, one_pow, one_mul]

def w (v : List ℕ) (k : ℕ) : ℚ := (v.getD k 0 : ℚ)
noncomputable def B (v : List ℕ) (n : ℕ) : ℚ :=
  ∑ k ∈ range 9, w v k * ((n.choose k : ℕ) : ℚ)

noncomputable def num (v : List ℕ) : PowerSeries ℚ :=
  X * ∑ k ∈ range 9, C (w v k) * X^k * (1-X)^(8-k)

theorem gf (a : ℕ → ℤ) (v : List ℕ)
    (h : ∀ n, 1 ≤ n → (a n : ℚ) = B v (n-1)) :
    PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * (1-X)^9 = num v := by
  have hseries : PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) =
      X * ∑ k ∈ range 9, C (w v k) * PowerSeries.mk (fun n => (n.choose k : ℚ)) := by
    ext n
    cases n with
    | zero => simp
    | succ n =>
      simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, Nat.succ_lt_succ_iff,
        not_lt_zero', if_false, Nat.add_sub_cancel, map_sum, PowerSeries.coeff_C_mul]
      rw [h (n+1) (by omega)]
      simp [B]
  rw [hseries]
  simp_rw [choose_series]
  unfold num
  rw [mul_assoc, sum_mul]
  congr 1
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ 8 := by have := mem_range.mp hk; omega
  calc
    (C (w v k) * (X ^ k * geo ^ (k+1))) * (1-X)^9 =
        C (w v k) * X^k * (geo^(k+1)*(1-X)^9) := by ring
    _ = _ := by rw [geo_cancel_pow k hkn]

def cc (j : ℕ) : ℚ := ([1,-9,36,-84,126,-126,84,-36,9,-1] : List ℚ).getD j 0

theorem recurrence (a : ℕ → ℤ) (N : PowerSeries ℚ)
    (hg : PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * (1-X)^9 = N)
    (hp : ∀ n, 10 ≤ n → coeff n N = 0) (n : ℕ) (hn : 10 ≤ n) :
    (a n : ℚ) = 9*a (n-1)-36*a (n-2)+84*a (n-3)-126*a (n-4)+126*a (n-5)-84*a (n-6)+36*a (n-7)-9*a (n-8)+a (n-9) := by
  let b : ℕ → ℚ := fun n => if n < 1 then 0 else (a n : ℚ)
  have hD : (1-X : PowerSeries ℚ)^9 = ∑ j ∈ range 10, C (cc j) * X^j := by
    simp [Finset.sum_range_succ, cc, map_ofNat PowerSeries.C, map_neg]; ring
  have he := congrArg (coeff n) hg
  change coeff n (PowerSeries.mk b * (1-X)^9) = coeff n N at he
  rw [hD, mul_sum, map_sum] at he
  have ht : ∀ j ∈ range 10, coeff n (PowerSeries.mk b * (C (cc j) * X^j)) =
      cc j * (if j ≤ n then b (n-j) else 0) := by
    intro j _
    rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
    simp
  rw [sum_congr rfl ht, hp n hn] at he
  simp only [Finset.sum_range_succ, sum_range_zero, cc, b, List.getD] at he
  have hsub : ∀ j ≤ 9, ¬ n-j < 1 := by intro j hj; omega
  simp only [if_pos (by omega : 0 ≤ n), if_pos (by omega : 1 ≤ n), if_pos (by omega : 2 ≤ n),
    if_pos (by omega : 3 ≤ n), if_pos (by omega : 4 ≤ n), if_pos (by omega : 5 ≤ n),
    if_pos (by omega : 6 ≤ n), if_pos (by omega : 7 ≤ n), if_pos (by omega : 8 ≤ n),
    if_pos (by omega : 9 ≤ n), if_neg (hsub 0 (by omega)), if_neg (hsub 1 (by omega)),
    if_neg (hsub 2 (by omega)), if_neg (hsub 3 (by omega)), if_neg (hsub 4 (by omega)),
    if_neg (hsub 5 (by omega)), if_neg (hsub 6 (by omega)), if_neg (hsub 7 (by omega)),
    if_neg (hsub 8 (by omega)), if_neg (hsub 9 (by omega))] at he
  norm_num only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.sub_zero,
      zero_mul, zero_add, add_zero, one_mul, neg_mul] at he
  linarith

theorem poly_coeff_zero (p : ℕ → ℚ) (N : PowerSeries ℚ)
    (hN : N = ∑ j ∈ range 10, C (p j) * X^j) :
    ∀ n, 10 ≤ n → coeff n N = 0 := by
  intro n hn
  rw [hN, map_sum]
  apply sum_eq_zero
  intro j hj
  have hne : n ≠ j := by have := mem_range.mp hj; omega
  simp [coeff_C_mul, coeff_X_pow, hne]
end WindowArithmetic

namespace OMA.S_oeis_a241968
open PowerSeries Finset

theorem conditional (h : ∀ n, 1 ≤ n → (a n : ℚ) =
    ∑ k ∈ range 9, (([97,1798,12956,47678,100822,128065,96781,40182,7068] : List ℕ).getD k 0 : ℚ) * ((n-1).choose k : ℚ)) :
    (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * ((1 - X) ^ 9 : PowerSeries ℚ) =
      X * (97 + 1022 * X + 3086 * X ^ 2 + 2268 * X ^ 3 + 632 * X ^ 4 - 65 * X ^ 5 + 36 * X ^ 6 - 9 * X ^ 7 + X ^ 8)) ∧
    (∀ n : ℕ, 10 ≤ n → (a n : ℚ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) - 126 * a (n - 4) + 126 * a (n - 5) - 84 * a (n - 6) + 36 * a (n - 7) - 9 * a (n - 8) + a (n - 9)) := by
  let v : List ℕ := [97,1798,12956,47678,100822,128065,96781,40182,7068]
  have hf : ∀ n, 1 ≤ n → (a n : ℚ) = WindowArithmetic.B v (n-1) := by
    intro n hn
    simpa [WindowArithmetic.B, WindowArithmetic.w, v] using h n hn
  have hnum : WindowArithmetic.num v = X * (97 + 1022 * X + 3086 * X ^ 2 + 2268 * X ^ 3 + 632 * X ^ 4 - 65 * X ^ 5 + 36 * X ^ 6 - 9 * X ^ 7 + X ^ 8) := by
    simp [WindowArithmetic.num, WindowArithmetic.w, v, Finset.sum_range_succ, map_ofNat PowerSeries.C, map_neg]
    ring
  have hg := (WindowArithmetic.gf a v hf).trans hnum
  refine ⟨hg, ?_⟩
  apply WindowArithmetic.recurrence a _ hg
  apply WindowArithmetic.poly_coeff_zero (fun j => ([0,97,1022,3086,2268,632,-65,36,-9,1] : List ℚ).getD j 0)
  simp [Finset.sum_range_succ, map_ofNat PowerSeries.C, map_neg]
  ring
end OMA.S_oeis_a241968

namespace WindowGlue
open Finset

abbrev labels (b : Fin 256) (n : ℕ) :=
  {r : Fin 9 → Fin (n+1) // r 0 = 0 ∧ ∀ i j, residueEdge b i j → r i ≤ r j}
noncomputable def counts (n : ℕ) : ℕ := ∑ b : Fin 256, if qGood b then Fintype.card (labels b n) else 0
noncomputable def coefficients (k : ℕ) : ℕ := ∑ b : Fin 256, if qGood b then weights (L := 9) 0 (residueEdge b) k else 0

theorem counts_newton (n : ℕ) : counts n = ∑ k ∈ range 9, coefficients k * n.choose k := by
  unfold counts coefficients
  exact WindowCountModel.aggregate 9 qGood (fun b n => Fintype.card (labels b n))
    (fun b k => weights (L := 9) 0 (residueEdge b) k)
    (fun b n => fixed_zero_choose (L := 9) 0 (residueEdge b) n) n

def target (k : ℕ) : ℕ := ([97,1798,12956,47678,100822,128065,96781,40182,7068] : List ℕ).getD k 0
def observations (n : ℕ) : ℕ := ([97,1895,16649,92037,376559,1247602,3536286,8889273,20314789] : List ℕ).getD n 0

theorem counts_target (hsample : ∀ n < 9, counts n = observations n) (n : ℕ) :
    counts n = ∑ k ∈ range 9, target k * n.choose k := by
  have hp : ∃ b : ℕ → ℕ, ∀ n, (fun m => counts (m-1)) (n+1) = ∑ k ∈ range 9, b k * n.choose k := by
    exact ⟨coefficients, fun n => by simpa using counts_newton n⟩
  have hv : ∀ n < 9, (fun m => counts (m-1)) (n+1) = ∑ k ∈ range 9, target k * n.choose k := by
    intro n hn
    simp only [Nat.add_sub_cancel]
    rw [hsample n hn]
    have sample : ∀ k : Fin 9, observations k.val =
        ∑ i ∈ range 9, target i * k.val.choose i := by decide +kernel
    exact sample ⟨n, hn⟩
  have hn := NewtonValues.values_of_samples 9 (fun m => counts (m-1)) target hp hv n
  simpa using hn
end WindowGlue

namespace OMA.S_oeis_a241968
open PowerSeries Finset

theorem integration
    (hbridge : ∀ n, a (n+1) = (WindowGlue.counts n : ℤ))
    (hsample : ∀ n < 9, WindowGlue.counts n = WindowGlue.observations n) :
    (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * ((1 - X) ^ 9 : PowerSeries ℚ) =
      X * (97 + 1022 * X + 3086 * X ^ 2 + 2268 * X ^ 3 + 632 * X ^ 4 - 65 * X ^ 5 + 36 * X ^ 6 - 9 * X ^ 7 + X ^ 8)) ∧
    (∀ n : ℕ, 10 ≤ n → (a n : ℚ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) - 126 * a (n - 4) + 126 * a (n - 5) - 84 * a (n - 6) + 36 * a (n - 7) - 9 * a (n - 8) + a (n - 9)) := by
  apply conditional
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  rw [hbridge m]
  have hcount := WindowGlue.counts_target hsample m
  have hcast := congrArg (fun x : ℕ => (x : ℚ)) hcount
  simpa only [WindowGlue.target, Nat.cast_sum, Nat.cast_mul, Int.cast_natCast, Nat.add_sub_cancel] using hcast
end OMA.S_oeis_a241968

namespace OMA.S_oeis_a241968

private theorem original_count (n : ℕ) : a (n+1) = (WindowGlue.counts n : ℤ) := by
  have hc := Fintype.card_congr ((goodArrayEquiv (n+1)).trans (partsEquiv (n+1) (by omega)))
  rw [card_arrays, hc, WindowPartCounts.part_count]
  rfl

end OMA.S_oeis_a241968

open Finset

namespace ResidueSamples

def rowSum (d : ℕ) : List (List ℕ) → List ℕ
  | [] => List.replicate d 0
  | r :: rs => List.zipWith (· + ·) r (rowSum d rs)

theorem rowSum_length (d : ℕ) (r : List (List ℕ)) (h : ∀ row ∈ r, row.length = d) :
    (rowSum d r).length = d := by
  induction r with
  | nil => simp [rowSum]
  | cons row rows ih =>
    have hr := h row (by simp)
    have ht := ih (fun r hm => h r (by simp [hm]))
    simp [rowSum, hr, ht]

theorem rowSum_apply (d : ℕ) (r : List (List ℕ)) (h : ∀ row ∈ r, row.length = d)
    (k : ℕ) (hk : k < d) :
    (rowSum d r)[k]! = (r.map (fun row => row[k]!)).sum := by
  induction r with
  | nil => simp [rowSum, List.getElem!_eq_getElem?_getD, hk]
  | cons row rows ih =>
    have hr := h row (by simp)
    have hrows := fun r hm => h r (List.mem_cons_of_mem row hm)
    have ht := rowSum_length d rows hrows
    have hzip : k < (rowSum d (row :: rows)).length := by
      rw [rowSum_length d _ h]; exact hk
    have htr : k < (rowSum d rows).length := by omega
    have hro : k < row.length := by omega
    simp only [List.map_cons, List.sum_cons, ← ih hrows]
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hzip,
      List.getElem?_eq_getElem hro, List.getElem?_eq_getElem htr, Option.getD_some]
    exact List.getElem_zipWith (h := hzip)

def block (rows : ℕ → List ℕ) (d start len : ℕ) : List ℕ :=
  rowSum d ((List.range len).map (fun i => rows (start+i)))

theorem block_apply (rows : ℕ → List ℕ) (d start len : ℕ)
    (h : ∀ i, (rows i).length = d) (k : ℕ) (hk : k < d) :
    (block rows d start len)[k]! = ∑ i ∈ range len, (rows (start+i))[k]! := by
  unfold block
  rw [rowSum_apply _ _ (by simpa using fun i (_ : i ∈ List.range len) => h (start+i)) k hk]
  simpa [List.map_map, Function.comp_def, List.toFinset_range] using
    (List.sum_toFinset (fun i => (rows (start+i))[k]!) (l := List.range len) List.nodup_range).symm

theorem join (f : ℕ → ℕ) (start len : ℕ) {a b c : ℕ}
    (h₁ : (∑ i ∈ range start, f i) = a)
    (h₂ : (∑ i ∈ range len, f (start+i)) = b) (hab : a+b = c) :
    (∑ i ∈ range (start+len), f i) = c := by
  rw [sum_range_add, h₁]
  simpa [Nat.add_comm] using congrArg (a+·) h₂ |>.trans hab

end ResidueSamples

namespace MultiWindowSamples
open Finset ResidueLayers ResidueSamples

def sampleRow (i : ℕ) : List ℕ :=
  let b : Fin 256 := Fin.ofNat 256 i
  if qGood b then fastTotals (edgeList (residueEdge b)) 0 8 else List.replicate 9 0

private theorem rowLength (i : ℕ) : (sampleRow i).length = 9 := by
  unfold sampleRow
  dsimp
  split
  · rw [fastTotals_eq]
    simp
  · simp

private theorem rowLookup (b : Fin 256) (k : Fin 9) :
    (sampleRow b.val)[k.val]! =
      if qGood b then Fintype.card ({r : Fin 9 → Fin (k.val+1) //
        r 0 = 0 ∧ ∀ i j, residueEdge b i j → r i ≤ r j}) else 0 := by
  have hb : Fin.ofNat 256 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  simp only [sampleRow, hb]
  by_cases h : qGood b
  · rw [if_pos h, if_pos h, fastTotals_eq, ← total_labels (residueEdge b) 0]
    simp [k.isLt]
  · rw [if_neg h, if_neg h]
    fin_cases k <;> rfl

private theorem chunk0 : block sampleRow 9 0 8 = [7, 81, 482, 2012, 6681, 18861, 47127, 107019, 224994] := by
  decide +kernel

private theorem chunk8 : block sampleRow 9 8 8 = [4, 82, 646, 3167, 11615, 34959, 91119, 212817, 455829] := by
  decide +kernel

private theorem chunk16 : block sampleRow 9 16 8 = [6, 117, 1060, 5988, 24827, 82930, 236268, 595860, 1364616] := by
  decide +kernel

private theorem chunk24 : block sampleRow 9 24 8 = [2, 34, 268, 1382, 5396, 17291, 47799, 117831, 265089] := by
  decide +kernel

private theorem chunk32 : block sampleRow 9 32 8 = [7, 151, 1373, 7793, 32586, 109916, 316200, 804696, 1858131] := by
  decide +kernel

private theorem chunk40 : block sampleRow 9 40 8 = [3, 74, 689, 3906, 16230, 54388, 155574, 394068, 906477] := by
  decide +kernel

private theorem chunk48 : block sampleRow 9 48 8 = [4, 68, 578, 3071, 12112, 38884, 107320, 263770, 591361] := by
  decide +kernel

private theorem chunk56 : block sampleRow 9 56 8 = [0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

private theorem chunk64 : block sampleRow 9 64 8 = [7, 152, 1328, 7225, 29158, 95609, 268929, 672171, 1529550] := by
  decide +kernel

private theorem chunk72 : block sampleRow 9 72 8 = [4, 117, 1167, 6767, 28190, 93880, 265872, 665844, 1513974] := by
  decide +kernel

private theorem chunk80 : block sampleRow 9 80 8 = [6, 126, 1289, 7847, 34178, 118242, 345884, 890519, 2073675] := by
  decide +kernel

private theorem chunk88 : block sampleRow 9 88 8 = [0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

private theorem chunk96 : block sampleRow 9 96 8 = [7, 110, 914, 4932, 19861, 64994, 182346, 454398, 1030689] := by
  decide +kernel

private theorem chunk104 : block sampleRow 9 104 8 = [0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

private theorem chunk112 : block sampleRow 9 112 8 = [0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

private theorem chunk120 : block sampleRow 9 120 8 = [0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

private theorem chunk128 : block sampleRow 9 128 8 = [7, 123, 926, 4523, 16833, 51839, 138729, 333027, 732996] := by
  decide +kernel

private theorem chunk136 : block sampleRow 9 136 8 = [4, 113, 1062, 5843, 23281, 74647, 204609, 498039, 1104411] := by
  decide +kernel

private theorem chunk144 : block sampleRow 9 144 8 = [6, 135, 1408, 8724, 38544, 134855, 398025, 1032201, 2417943] := by
  decide +kernel

private theorem chunk152 : block sampleRow 9 152 8 = [2, 30, 241, 1285, 5157, 16870, 47364, 118152, 268290] := by
  decide +kernel

private theorem chunk160 : block sampleRow 9 160 8 = [7, 142, 1348, 8009, 34702, 120226, 352974, 912636, 2134143] := by
  decide +kernel

private theorem chunk168 : block sampleRow 9 168 8 = [3, 54, 441, 2361, 9559, 31653, 90063, 227667, 523512] := by
  decide +kernel

private theorem chunk176 : block sampleRow 9 176 8 = [0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

private theorem chunk184 : block sampleRow 9 184 8 = [0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

private theorem chunk192 : block sampleRow 9 192 8 = [7, 114, 882, 4522, 17651, 56670, 157086, 388374, 876249] := by
  decide +kernel

private theorem chunk200 : block sampleRow 9 200 8 = [4, 72, 547, 2680, 9998, 30888, 82998, 200184, 442860] := by
  decide +kernel

private theorem chunk208 : block sampleRow 9 208 8 = [0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

private theorem chunk216 : block sampleRow 9 216 8 = [0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

private theorem chunk224 : block sampleRow 9 224 8 = [0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

private theorem chunk232 : block sampleRow 9 232 8 = [0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

private theorem chunk240 : block sampleRow 9 240 8 = [0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

private theorem chunk248 : block sampleRow 9 248 8 = [0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

private def observations : List ℕ := [97, 1895, 16649, 92037, 376559, 1247602, 3536286, 8889273, 20314789]

theorem sample_total (k : Fin 9) :
    (∑ b : Fin 256, if qGood b then Fintype.card ({r : Fin 9 → Fin (k.val+1) //
        r 0 = 0 ∧ ∀ i j, residueEdge b i j → r i ≤ r j}) else 0) = observations[k.val]! := by
  classical
  simp_rw [← rowLookup]
  rw [Fin.sum_univ_eq_sum_range (fun i => (sampleRow i)[k.val]!) 256]
  let f := fun i => (sampleRow i)[k.val]!
  change (∑ i ∈ range 256, f i) = observations[k.val]!
  have prefix0 : (∑ i ∈ range 0, f i) = 0 := by simp
  have h0 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk0
  rw [block_apply sampleRow 9 0 8 rowLength k.val k.isLt] at h0
  have prefix8 : (∑ i ∈ range 8, f i) = ([7, 81, 482, 2012, 6681, 18861, 47127, 107019, 224994] : List ℕ)[k.val]! :=
    join f 0 8 prefix0 h0 (by fin_cases k <;> rfl)
  have h8 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk8
  rw [block_apply sampleRow 9 8 8 rowLength k.val k.isLt] at h8
  have prefix16 : (∑ i ∈ range 16, f i) = ([11, 163, 1128, 5179, 18296, 53820, 138246, 319836, 680823] : List ℕ)[k.val]! :=
    join f 8 8 prefix8 h8 (by fin_cases k <;> rfl)
  have h16 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk16
  rw [block_apply sampleRow 9 16 8 rowLength k.val k.isLt] at h16
  have prefix24 : (∑ i ∈ range 24, f i) = ([17, 280, 2188, 11167, 43123, 136750, 374514, 915696, 2045439] : List ℕ)[k.val]! :=
    join f 16 8 prefix16 h16 (by fin_cases k <;> rfl)
  have h24 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk24
  rw [block_apply sampleRow 9 24 8 rowLength k.val k.isLt] at h24
  have prefix32 : (∑ i ∈ range 32, f i) = ([19, 314, 2456, 12549, 48519, 154041, 422313, 1033527, 2310528] : List ℕ)[k.val]! :=
    join f 24 8 prefix24 h24 (by fin_cases k <;> rfl)
  have h32 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk32
  rw [block_apply sampleRow 9 32 8 rowLength k.val k.isLt] at h32
  have prefix40 : (∑ i ∈ range 40, f i) = ([26, 465, 3829, 20342, 81105, 263957, 738513, 1838223, 4168659] : List ℕ)[k.val]! :=
    join f 32 8 prefix32 h32 (by fin_cases k <;> rfl)
  have h40 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk40
  rw [block_apply sampleRow 9 40 8 rowLength k.val k.isLt] at h40
  have prefix48 : (∑ i ∈ range 48, f i) = ([29, 539, 4518, 24248, 97335, 318345, 894087, 2232291, 5075136] : List ℕ)[k.val]! :=
    join f 40 8 prefix40 h40 (by fin_cases k <;> rfl)
  have h48 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk48
  rw [block_apply sampleRow 9 48 8 rowLength k.val k.isLt] at h48
  have prefix56 : (∑ i ∈ range 56, f i) = ([33, 607, 5096, 27319, 109447, 357229, 1001407, 2496061, 5666497] : List ℕ)[k.val]! :=
    join f 48 8 prefix48 h48 (by fin_cases k <;> rfl)
  have h56 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk56
  rw [block_apply sampleRow 9 56 8 rowLength k.val k.isLt] at h56
  have prefix64 : (∑ i ∈ range 64, f i) = ([33, 607, 5096, 27319, 109447, 357229, 1001407, 2496061, 5666497] : List ℕ)[k.val]! :=
    join f 56 8 prefix56 h56 (by fin_cases k <;> rfl)
  have h64 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk64
  rw [block_apply sampleRow 9 64 8 rowLength k.val k.isLt] at h64
  have prefix72 : (∑ i ∈ range 72, f i) = ([40, 759, 6424, 34544, 138605, 452838, 1270336, 3168232, 7196047] : List ℕ)[k.val]! :=
    join f 64 8 prefix64 h64 (by fin_cases k <;> rfl)
  have h72 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk72
  rw [block_apply sampleRow 9 72 8 rowLength k.val k.isLt] at h72
  have prefix80 : (∑ i ∈ range 80, f i) = ([44, 876, 7591, 41311, 166795, 546718, 1536208, 3834076, 8710021] : List ℕ)[k.val]! :=
    join f 72 8 prefix72 h72 (by fin_cases k <;> rfl)
  have h80 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk80
  rw [block_apply sampleRow 9 80 8 rowLength k.val k.isLt] at h80
  have prefix88 : (∑ i ∈ range 88, f i) = ([50, 1002, 8880, 49158, 200973, 664960, 1882092, 4724595, 10783696] : List ℕ)[k.val]! :=
    join f 80 8 prefix80 h80 (by fin_cases k <;> rfl)
  have h88 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk88
  rw [block_apply sampleRow 9 88 8 rowLength k.val k.isLt] at h88
  have prefix96 : (∑ i ∈ range 96, f i) = ([50, 1002, 8880, 49158, 200973, 664960, 1882092, 4724595, 10783696] : List ℕ)[k.val]! :=
    join f 88 8 prefix88 h88 (by fin_cases k <;> rfl)
  have h96 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk96
  rw [block_apply sampleRow 9 96 8 rowLength k.val k.isLt] at h96
  have prefix104 : (∑ i ∈ range 104, f i) = ([57, 1112, 9794, 54090, 220834, 729954, 2064438, 5178993, 11814385] : List ℕ)[k.val]! :=
    join f 96 8 prefix96 h96 (by fin_cases k <;> rfl)
  have h104 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk104
  rw [block_apply sampleRow 9 104 8 rowLength k.val k.isLt] at h104
  have prefix112 : (∑ i ∈ range 112, f i) = ([57, 1112, 9794, 54090, 220834, 729954, 2064438, 5178993, 11814385] : List ℕ)[k.val]! :=
    join f 104 8 prefix104 h104 (by fin_cases k <;> rfl)
  have h112 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk112
  rw [block_apply sampleRow 9 112 8 rowLength k.val k.isLt] at h112
  have prefix120 : (∑ i ∈ range 120, f i) = ([57, 1112, 9794, 54090, 220834, 729954, 2064438, 5178993, 11814385] : List ℕ)[k.val]! :=
    join f 112 8 prefix112 h112 (by fin_cases k <;> rfl)
  have h120 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk120
  rw [block_apply sampleRow 9 120 8 rowLength k.val k.isLt] at h120
  have prefix128 : (∑ i ∈ range 128, f i) = ([57, 1112, 9794, 54090, 220834, 729954, 2064438, 5178993, 11814385] : List ℕ)[k.val]! :=
    join f 120 8 prefix120 h120 (by fin_cases k <;> rfl)
  have h128 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk128
  rw [block_apply sampleRow 9 128 8 rowLength k.val k.isLt] at h128
  have prefix136 : (∑ i ∈ range 136, f i) = ([64, 1235, 10720, 58613, 237667, 781793, 2203167, 5512020, 12547381] : List ℕ)[k.val]! :=
    join f 128 8 prefix128 h128 (by fin_cases k <;> rfl)
  have h136 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk136
  rw [block_apply sampleRow 9 136 8 rowLength k.val k.isLt] at h136
  have prefix144 : (∑ i ∈ range 144, f i) = ([68, 1348, 11782, 64456, 260948, 856440, 2407776, 6010059, 13651792] : List ℕ)[k.val]! :=
    join f 136 8 prefix136 h136 (by fin_cases k <;> rfl)
  have h144 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk144
  rw [block_apply sampleRow 9 144 8 rowLength k.val k.isLt] at h144
  have prefix152 : (∑ i ∈ range 152, f i) = ([74, 1483, 13190, 73180, 299492, 991295, 2805801, 7042260, 16069735] : List ℕ)[k.val]! :=
    join f 144 8 prefix144 h144 (by fin_cases k <;> rfl)
  have h152 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk152
  rw [block_apply sampleRow 9 152 8 rowLength k.val k.isLt] at h152
  have prefix160 : (∑ i ∈ range 160, f i) = ([76, 1513, 13431, 74465, 304649, 1008165, 2853165, 7160412, 16338025] : List ℕ)[k.val]! :=
    join f 152 8 prefix152 h152 (by fin_cases k <;> rfl)
  have h160 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk160
  rw [block_apply sampleRow 9 160 8 rowLength k.val k.isLt] at h160
  have prefix168 : (∑ i ∈ range 168, f i) = ([83, 1655, 14779, 82474, 339351, 1128391, 3206139, 8073048, 18472168] : List ℕ)[k.val]! :=
    join f 160 8 prefix160 h160 (by fin_cases k <;> rfl)
  have h168 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk168
  rw [block_apply sampleRow 9 168 8 rowLength k.val k.isLt] at h168
  have prefix176 : (∑ i ∈ range 176, f i) = ([86, 1709, 15220, 84835, 348910, 1160044, 3296202, 8300715, 18995680] : List ℕ)[k.val]! :=
    join f 168 8 prefix168 h168 (by fin_cases k <;> rfl)
  have h176 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk176
  rw [block_apply sampleRow 9 176 8 rowLength k.val k.isLt] at h176
  have prefix184 : (∑ i ∈ range 184, f i) = ([86, 1709, 15220, 84835, 348910, 1160044, 3296202, 8300715, 18995680] : List ℕ)[k.val]! :=
    join f 176 8 prefix176 h176 (by fin_cases k <;> rfl)
  have h184 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk184
  rw [block_apply sampleRow 9 184 8 rowLength k.val k.isLt] at h184
  have prefix192 : (∑ i ∈ range 192, f i) = ([86, 1709, 15220, 84835, 348910, 1160044, 3296202, 8300715, 18995680] : List ℕ)[k.val]! :=
    join f 184 8 prefix184 h184 (by fin_cases k <;> rfl)
  have h192 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk192
  rw [block_apply sampleRow 9 192 8 rowLength k.val k.isLt] at h192
  have prefix200 : (∑ i ∈ range 200, f i) = ([93, 1823, 16102, 89357, 366561, 1216714, 3453288, 8689089, 19871929] : List ℕ)[k.val]! :=
    join f 192 8 prefix192 h192 (by fin_cases k <;> rfl)
  have h200 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk200
  rw [block_apply sampleRow 9 200 8 rowLength k.val k.isLt] at h200
  have prefix208 : (∑ i ∈ range 208, f i) = ([97, 1895, 16649, 92037, 376559, 1247602, 3536286, 8889273, 20314789] : List ℕ)[k.val]! :=
    join f 200 8 prefix200 h200 (by fin_cases k <;> rfl)
  have h208 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk208
  rw [block_apply sampleRow 9 208 8 rowLength k.val k.isLt] at h208
  have prefix216 : (∑ i ∈ range 216, f i) = ([97, 1895, 16649, 92037, 376559, 1247602, 3536286, 8889273, 20314789] : List ℕ)[k.val]! :=
    join f 208 8 prefix208 h208 (by fin_cases k <;> rfl)
  have h216 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk216
  rw [block_apply sampleRow 9 216 8 rowLength k.val k.isLt] at h216
  have prefix224 : (∑ i ∈ range 224, f i) = ([97, 1895, 16649, 92037, 376559, 1247602, 3536286, 8889273, 20314789] : List ℕ)[k.val]! :=
    join f 216 8 prefix216 h216 (by fin_cases k <;> rfl)
  have h224 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk224
  rw [block_apply sampleRow 9 224 8 rowLength k.val k.isLt] at h224
  have prefix232 : (∑ i ∈ range 232, f i) = ([97, 1895, 16649, 92037, 376559, 1247602, 3536286, 8889273, 20314789] : List ℕ)[k.val]! :=
    join f 224 8 prefix224 h224 (by fin_cases k <;> rfl)
  have h232 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk232
  rw [block_apply sampleRow 9 232 8 rowLength k.val k.isLt] at h232
  have prefix240 : (∑ i ∈ range 240, f i) = ([97, 1895, 16649, 92037, 376559, 1247602, 3536286, 8889273, 20314789] : List ℕ)[k.val]! :=
    join f 232 8 prefix232 h232 (by fin_cases k <;> rfl)
  have h240 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk240
  rw [block_apply sampleRow 9 240 8 rowLength k.val k.isLt] at h240
  have prefix248 : (∑ i ∈ range 248, f i) = ([97, 1895, 16649, 92037, 376559, 1247602, 3536286, 8889273, 20314789] : List ℕ)[k.val]! :=
    join f 240 8 prefix240 h240 (by fin_cases k <;> rfl)
  have h248 := congrArg (fun xs : List ℕ => xs[k.val]!) chunk248
  rw [block_apply sampleRow 9 248 8 rowLength k.val k.isLt] at h248
  have prefix256 : (∑ i ∈ range 256, f i) = ([97, 1895, 16649, 92037, 376559, 1247602, 3536286, 8889273, 20314789] : List ℕ)[k.val]! :=
    join f 248 8 prefix248 h248 (by fin_cases k <;> rfl)
  exact prefix256

end MultiWindowSamples

namespace OMA.S_oeis_a241968

private theorem all_samples (n : ℕ) (hn : n < 9) :
    WindowGlue.counts n = WindowGlue.observations n := by
  have h := MultiWindowSamples.sample_total ⟨n,hn⟩
  have hzero : (default : ℕ) = 0 := rfl
  simpa only [WindowGlue.counts, WindowGlue.labels, WindowGlue.observations, MultiWindowSamples.observations,
    List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, hzero] using h

end OMA.S_oeis_a241968

open OMA.S_oeis_a241968 in
theorem OMA.solution : type_of% @OMA.S_oeis_a241968.main := by
  exact integration original_count all_samples