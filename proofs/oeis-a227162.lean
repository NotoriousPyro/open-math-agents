import OMAStatements.S_oeis_a227162

/-!
Proof for A227162 via a flag-reduced subset automaton and certified DAG generating functions.
Big-endian row codes r < 16 match LexLE with <=; column-equality flags g < 8 allow flag-monotonicity
subsumption, reducing the reachable subset DFA to 67 non-empty states forming a DAG with at most
one self-loop per state. Post-order DFS computes G(S) * (1 - X)^k = P(S), certified in the kernel.
-/

namespace OMA.S_oeis_a227162

open PowerSeries Finset

abbrev Row := Fin 4 → Fin 2
abbrev Ltr := Fin 3 → Fin 2
abbrev Entry := List (ℕ × ℕ) × ℕ × List ℤ

theorem lex_cons {m : ℕ} (x y : Fin (m + 1) → Fin 2) :
    LexLE x y ↔ x 0 ≤ y 0 ∧ (x 0 = y 0 → LexLE (Fin.tail x) (Fin.tail y)) := by
  unfold LexLE; rw [Fin.forall_fin_succ]
  refine ⟨fun ⟨h0, hs⟩ => ⟨h0 fun i h => absurd h (Fin.not_lt_zero i), fun he p hp => hs p fun i h => ?_⟩,
    fun ⟨h0, ht⟩ => ⟨fun _ => h0, fun p hp => ht (hp 0 (Fin.succ_pos p)) p fun i h => hp i.succ (Fin.succ_lt_succ_iff.mpr h)⟩⟩
  cases i using Fin.cases with
  | zero => exact he
  | succ i' => exact hp i' (Fin.succ_lt_succ_iff.mp h)

def decR (r : ℕ) : Row := fun j => ⟨r / 2 ^ (3 - j.val) % 2, Nat.mod_lt _ (by decide)⟩
def decG (g : ℕ) : Fin 3 → Bool := fun j => decide (g / 2 ^ j.val % 2 = 1)
def decB (c : ℕ) : Ltr := fun j => ⟨c / 2 ^ j.val % 2, Nat.mod_lt _ (by decide)⟩
def encR (r : Row) : ℕ := 8 * (r 0).val + 4 * (r 1).val + 2 * (r 2).val + (r 3).val
def encB (b : Ltr) : ℕ := (b 0).val + 2 * (b 1).val + 4 * (b 2).val

def ltrN (r s : ℕ) : ℕ :=
  (if r / 8 % 2 + r / 4 % 2 + s / 8 % 2 + s / 4 % 2 ≤ 1 then 1 else 0) +
  (if r / 4 % 2 + r / 2 % 2 + s / 4 % 2 + s / 2 % 2 ≤ 1 then 2 else 0) +
  (if r / 2 % 2 + r % 2 + s / 2 % 2 + s % 2 ≤ 1 then 4 else 0)

def colOK (g s : ℕ) : Bool :=
  (g % 2 == 0 || s / 8 % 2 ≤ s / 4 % 2) &&
  (g / 2 % 2 == 0 || s / 4 % 2 ≤ s / 2 % 2) &&
  (g / 4 % 2 == 0 || s / 2 % 2 ≤ s % 2)

def ng (g s : ℕ) : ℕ :=
  (if g % 2 == 1 && s / 8 % 2 == s / 4 % 2 then 1 else 0) +
  (if g / 2 % 2 == 1 && s / 4 % 2 == s / 2 % 2 then 2 else 0) +
  (if g / 4 % 2 == 1 && s / 2 % 2 == s % 2 then 4 else 0)

def subFlag (g1 g2 : ℕ) : Bool :=
  (g1 % 2 ≤ g2 % 2) && (g1 / 2 % 2 ≤ g2 / 2 % 2) && (g1 / 4 % 2 ≤ g2 / 4 % 2)

theorem row_eta (r : Row) : r = ![r 0, r 1, r 2, r 3] := by funext j; fin_cases j <;> rfl

theorem encR_ok (r : Row) : encR r < 16 ∧ decR (encR r) = r := by
  have h : ∀ a0 a1 a2 a3 : Fin 2, encR ![a0, a1, a2, a3] < 16 ∧
      ∀ j : Fin 4, decR (encR ![a0, a1, a2, a3]) j = ![a0, a1, a2, a3] j := by decide
  rw [row_eta r]; exact ⟨(h _ _ _ _).1, funext (h _ _ _ _).2⟩

theorem encB_ok (b : Ltr) : encB b < 8 ∧ decB (encB b) = b := by
  have h : ∀ a0 a1 a2 : Fin 2, encB ![a0, a1, a2] < 8 ∧
      ∀ j : Fin 3, decB (encB ![a0, a1, a2]) j = ![a0, a1, a2] j := by decide
  have hb : b = ![b 0, b 1, b 2] := by funext j; fin_cases j <;> rfl
  rw [hb]; exact ⟨(h _ _ _).1, funext (h _ _ _).2⟩

theorem encB_decB : ∀ c < 8, encB (decB c) = c := by decide
theorem lex_decR : ∀ r < 16, ∀ s < 16, LexLE (decR r) (decR s) ↔ r ≤ s := by decide
theorem ltr_decR : ∀ r < 16, ∀ s < 16, ∀ j : Fin 3,
    (if blk (decR r j.castSucc) (decR r j.succ) (decR s j.castSucc) (decR s j.succ) then (1 : Fin 2) else 0) =
      decB (ltrN r s) j := by decide
theorem colOK_iff : ∀ g < 8, ∀ s < 16,
    (∀ j : Fin 3, decG g j = true → decR s j.castSucc ≤ decR s j.succ) ↔ colOK g s = true := by decide
theorem ng_decG : ∀ g < 8, ∀ s < 16, ∀ j : Fin 3,
    (decG g j && decide (decR s j.castSucc = decR s j.succ)) = decG (ng g s) j := by decide
theorem ltrN_lt : ∀ r < 16, ∀ s < 16, ltrN r s < 8 := by decide

theorem subFlag_trans {g1 g2 g3 : ℕ} (h1 : subFlag g1 g2 = true) (h2 : subFlag g2 g3 = true) :
    subFlag g1 g3 = true := by
  simp only [subFlag, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢; omega

def Acc (m r g : ℕ) (B : Fin m → Ltr) : Prop :=
  ∃ A : Fin (m + 1) → Row, A 0 = decR r ∧
    (∀ i : Fin m, LexLE (A i.castSucc) (A i.succ)) ∧
    (∀ j : Fin 3, decG g j = true →
      LexLE (fun i : Fin m => A i.succ j.castSucc) (fun i => A i.succ j.succ)) ∧
    ind A = B

theorem acc_mono {m r g1 g2 : ℕ} {B : Fin m → Ltr} (h : subFlag g1 g2 = true)
    (ha : Acc m r g2 B) : Acc m r g1 B := by
  rcases ha with ⟨A, h0, hr, hc, hi⟩
  refine ⟨A, h0, hr, fun j hj => hc j ?_, hi⟩
  simp only [subFlag, Bool.and_eq_true, decide_eq_true_eq] at h
  fin_cases j <;> simp only [decG, decide_eq_true_eq] at hj ⊢ <;> omega

theorem acc_succ (m r g : ℕ) (hr16 : r < 16) (hg8 : g < 8) (b : Ltr) (B : Fin m → Ltr) :
    Acc (m + 1) r g (Fin.cons b B) ↔
      ∃ s < 16, r ≤ s ∧ colOK g s = true ∧ ltrN r s = encB b ∧ Acc m s (ng g s) B := by
  constructor
  · rintro ⟨A, h0, hr, hc, hi⟩
    set s := encR (A (Fin.succ 0))
    have ⟨hs16, hsEq⟩ := encR_ok (A (Fin.succ 0))
    refine ⟨s, hs16, (lex_decR r hr16 s hs16).1 (by have := hr 0; rwa [Fin.castSucc_zero, h0, ← hsEq] at this),
      (colOK_iff g hg8 s hs16).1 fun j hj => hsEq.symm ▸ ((lex_cons _ _).1 (hc j hj)).1,
      ?_, Fin.tail A, hsEq.symm, fun i => hr i.succ, fun j hj => ?_, funext fun i => ?_⟩
    · have h1 := congrFun hi 0; rw [Fin.cons_zero] at h1
      have h2 : decB (ltrN r s) = b := funext fun j => by rw [← ltr_decR r hr16 s hs16 j, ← h1, ← h0, hsEq]; rfl
      rw [← h2, encB_decB _ (ltrN_lt r hr16 s hs16)]
    · have h1 := ng_decG g hg8 s hs16 j; rw [hj] at h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      exact ((lex_cons _ _).1 (hc j h1.1)).2 (hsEq ▸ h1.2)
    · have h1 := congrFun hi i.succ; rw [Fin.cons_succ] at h1; rw [← h1]; rfl
  · rintro ⟨s, hs16, hrs, hcol, hltr, A', h0, hr, hc, hi⟩
    refine ⟨Fin.cons (decR r) A', rfl, fun i => ?_, fun j hj => ?_, funext fun i => ?_⟩
    · cases i using Fin.cases with
      | zero => show LexLE (decR r) (A' 0); rw [h0]; exact (lex_decR r hr16 s hs16).2 hrs
      | succ i => exact hr i
    · rw [lex_cons]
      refine ⟨by show A' 0 j.castSucc ≤ A' 0 j.succ; rw [h0]; exact (colOK_iff g hg8 s hs16).2 hcol j hj,
        fun he => hc j ?_⟩
      rw [← ng_decG g hg8 s hs16 j]; simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hj, by have he' : A' 0 j.castSucc = A' 0 j.succ := he; rwa [h0] at he'⟩
    · cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]; funext j
        show (if blk (decR r j.castSucc) (decR r j.succ) (A' 0 j.castSucc) (A' 0 j.succ) then (1 : Fin 2) else 0) = b j
        rw [h0, ltr_decR r hr16 s hs16 j, hltr, (encB_ok b).2]
      | succ i => rw [Fin.cons_succ, ← hi]; rfl

def insertOrd (u : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [u]
  | v :: t => if u.1 < v.1 || (u.1 == v.1 && u.2 < v.2) then u :: v :: t else v :: insertOrd u t

theorem mem_insertOrd (u w : ℕ × ℕ) (L : List (ℕ × ℕ)) : w ∈ insertOrd u L ↔ w = u ∨ w ∈ L := by
  induction L with
  | nil => simp [insertOrd]
  | cons v t ih => simp only [insertOrd]; split_ifs <;> simp [ih, or_left_comm]

def insMin (u : ℕ × ℕ) (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if L.any (fun v => v.1 == u.1 && subFlag v.2 u.2) then L
  else insertOrd u (L.filter (fun v => !(v.1 == u.1 && subFlag u.2 v.2)))

def reduceFlag (L : List (ℕ × ℕ)) : List (ℕ × ℕ) := L.foldr insMin []

theorem mem_reduceFlag {w : ℕ × ℕ} {L : List (ℕ × ℕ)} (hw : w ∈ reduceFlag L) : w ∈ L := by
  induction L with
  | nil => simp [reduceFlag] at hw
  | cons u t ih =>
    unfold reduceFlag at hw; simp only [List.foldr_cons, insMin] at hw
    split_ifs at hw
    · exact List.mem_cons_of_mem _ (ih hw)
    · rcases (mem_insertOrd u w _).1 hw with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih (List.mem_filter.1 h).1)

theorem sub_insMin (u : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    ∀ w ∈ u :: L, ∃ v ∈ insMin u L, v.1 = w.1 ∧ subFlag v.2 w.2 = true := by
  intro w hw; unfold insMin; split_ifs with h
  · rcases List.mem_cons.1 hw with rfl | hw'
    · rcases List.any_eq_true.1 h with ⟨v, hv, hv1⟩; simp at hv1; exact ⟨v, hv, hv1⟩
    · exact ⟨w, hw', rfl, by simp [subFlag]⟩
  · rcases List.mem_cons.1 hw with rfl | hw'
    · exact ⟨w, (mem_insertOrd _ _ _).2 (Or.inl rfl), rfl, by simp [subFlag]⟩
    · by_cases hs : w.1 == u.1 && subFlag u.2 w.2
      · simp at hs; exact ⟨u, (mem_insertOrd _ _ _).2 (Or.inl rfl), hs.1.symm, hs.2⟩
      · exact ⟨w, (mem_insertOrd _ _ _).2 (Or.inr (List.mem_filter.2 ⟨hw', by simp [hs]⟩)), rfl, by simp [subFlag]⟩

theorem sub_reduceFlag (L : List (ℕ × ℕ)) :
    ∀ w ∈ L, ∃ v ∈ reduceFlag L, v.1 = w.1 ∧ subFlag v.2 w.2 = true := by
  induction L with
  | nil => intro _ h; cases h
  | cons u t ih =>
    intro w hw; rcases List.mem_cons.1 hw with rfl | hw'
    · exact sub_insMin w (reduceFlag t) w List.mem_cons_self
    · rcases ih w hw' with ⟨v, hv, hv1, hv2⟩
      rcases sub_insMin u (reduceFlag t) v (List.mem_cons_of_mem _ hv) with ⟨v', hv', hv'1, hv'2⟩
      exact ⟨v', hv', hv'1.trans hv1, subFlag_trans hv'2 hv2⟩

def rawStep (S : List (ℕ × ℕ)) (c : ℕ) : List (ℕ × ℕ) :=
  S.flatMap fun u => (List.range 16).filterMap fun s =>
    if u.1 ≤ s && colOK u.2 s && ltrN u.1 s == c then some (s, ng u.2 s) else none

def step (S : List (ℕ × ℕ)) (c : ℕ) : List (ℕ × ℕ) := reduceFlag (rawStep S c)

theorem mem_rawStep {S : List (ℕ × ℕ)} {c : ℕ} {v : ℕ × ℕ} :
    v ∈ rawStep S c ↔
      ∃ u ∈ S, ∃ s < 16, u.1 ≤ s ∧ colOK u.2 s = true ∧ ltrN u.1 s = c ∧ v = (s, ng u.2 s) := by
  simp only [rawStep, List.mem_flatMap, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨u, hu, s, hs, h⟩; split_ifs at h with hc; simp at h hc
    exact ⟨u, hu, s, hs, hc.1.1, hc.1.2, hc.2, h.symm⟩
  · rintro ⟨u, hu, s, hs, h1, h2, h3, rfl⟩; exact ⟨u, hu, s, hs, by simp [h1, h2, h3]⟩

open Classical in
noncomputable def W (m : ℕ) (S : List (ℕ × ℕ)) : ℕ :=
  (univ.filter fun B : Fin m → Ltr => ∃ u ∈ S, Acc m u.1 u.2 B).card

theorem W_zero {S : List (ℕ × ℕ)} (hne : S ≠ []) : W 0 S = 1 := by
  classical
  unfold W; rw [Finset.card_filter, Fintype.sum_unique]
  rcases List.exists_mem_of_ne_nil S hne with ⟨⟨r, g⟩, hu⟩
  rw [if_pos ⟨(r, g), hu, fun _ => decR r, rfl, fun i => i.elim0, fun _ _ p => p.elim0, funext fun i => i.elim0⟩]

theorem W_succ (m : ℕ) (S : List (ℕ × ℕ)) (hS : ∀ u ∈ S, u.1 < 16 ∧ u.2 < 8) :
    W (m + 1) S = ∑ c : Fin 8, W m (step S c.val) := by
  classical
  unfold W
  rw [Finset.card_filter, ← (Fin.consEquiv fun _ => Ltr).sum_comp, Fintype.sum_prod_type]
  let eL : Ltr ≃ Fin 8 := ⟨fun b => ⟨encB b, (encB_ok b).1⟩, fun c => decB c.val,
    fun b => (encB_ok b).2, fun c => Fin.ext (encB_decB c.val c.isLt)⟩
  rw [← eL.sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_; rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun B _ => ?_
  have heq : (∃ u ∈ S, Acc (m + 1) u.1 u.2 (Fin.cons b B)) ↔
      ∃ v ∈ step S (encB b), Acc m v.1 v.2 B := by
    constructor
    · rintro ⟨u, hu, ha⟩
      rcases (acc_succ m u.1 u.2 (hS u hu).1 (hS u hu).2 b B).1 ha with ⟨s, hs16, hrs, hcol, hltr, ha'⟩
      rcases sub_reduceFlag _ _ (mem_rawStep.2 ⟨u, hu, s, hs16, hrs, hcol, hltr, rfl⟩) with ⟨v, hv, hv1, hv2⟩
      exact ⟨v, hv, hv1 ▸ acc_mono hv2 ha'⟩
    · rintro ⟨v, hv, ha⟩
      rcases mem_rawStep.1 (mem_reduceFlag hv) with ⟨u, hu, s, hs16, hrs, hcol, hltr, rfl⟩
      exact ⟨u, hu, (acc_succ m u.1 u.2 (hS u hu).1 (hS u hu).2 b B).2 ⟨s, hs16, hrs, hcol, hltr, ha⟩⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (heq.1 h1) h2
  · exact absurd (heq.2 h2) h1
  · rfl

noncomputable def G (S : List (ℕ × ℕ)) : ℤ⟦X⟧ := PowerSeries.mk fun m => (W m S : ℤ)

theorem G_eq (S : List (ℕ × ℕ)) (hne : S ≠ []) (hS : ∀ u ∈ S, u.1 < 16 ∧ u.2 < 8) :
    G S = 1 + X * (((List.range 8).map (step S)).map G).sum := by
  have h8 : (∑ c : Fin 8, G (step S c.val)) = (((List.range 8).map (step S)).map G).sum := by
    simp [Fin.sum_univ_eight, List.range_succ]; ring
  rw [← h8]; ext n
  rw [map_add, ← map_one C, coeff_C, mul_comm X, ← pow_one X, coeff_mul_X_pow']
  cases n with
  | zero => simp [G, W_zero hne]
  | succ m => simp [G, W_succ m S hS]

theorem list_sum_split [BEq α] [LawfulBEq α] (a : α) (f : α → ℤ⟦X⟧) (L : List α) :
    (L.map f).sum = (L.count a : ℤ⟦X⟧) * f a + ((L.filter (fun x => x != a)).map f).sum := by
  induction L with
  | nil => simp
  | cons x t ih =>
    cases h : (x == a)
    · simp [List.count_cons, h, bne, ih]; ring
    · obtain rfl := beq_iff_eq.1 h; simp [bne, ih]; ring

noncomputable def ofList : List ℤ → ℤ⟦X⟧
  | [] => 0
  | a :: t => C a + X * ofList t

theorem coeff_ofList_zero (L : List ℤ) : ∀ n, L.length ≤ n → coeff n (ofList L) = 0 := by
  induction L with
  | nil => intro _ _; simp [ofList]
  | cons a t ih =>
    intro n hn; cases n with
    | zero => simp at hn
    | succ m =>
      simp only [ofList, map_add, coeff_C, Nat.succ_ne_zero, ↓reduceIte, zero_add]
      rw [mul_comm X, ← pow_one X, coeff_mul_X_pow']
      simp only [Nat.one_le_iff_ne_zero, Nat.add_sub_cancel]
      exact ih m (Nat.le_of_succ_le_succ hn)

def pAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: pAdd p q

theorem ofList_pAdd (p q : List ℤ) : ofList (pAdd p q) = ofList p + ofList q := by
  induction p generalizing q with
  | nil => simp [pAdd, ofList]
  | cons a p ih => cases q with | nil => simp [pAdd, ofList] | cons b q => simp [pAdd, ofList, ih]; ring

def pMul1mXAux (prev : ℤ) : List ℤ → List ℤ
  | [] => if prev == 0 then [] else [-prev]
  | a :: t => (a - prev) :: pMul1mXAux a t

theorem ofList_pMul1mXAux (prev : ℤ) (p : List ℤ) :
    ofList (pMul1mXAux prev p) = ofList p - C prev - X * ofList p := by
  induction p generalizing prev with
  | nil =>
    simp only [pMul1mXAux]
    split_ifs with h
    · simp [beq_iff_eq.1 h, ofList]
    · simp [ofList]
  | cons a t ih => simp only [pMul1mXAux, ofList, ih, map_sub]; ring

def pMul1mXPow : ℕ → List ℤ → List ℤ
  | 0, p => p
  | d + 1, p => pMul1mXAux 0 (pMul1mXPow d p)

theorem ofList_pMul1mXPow (d : ℕ) (p : List ℤ) :
    ofList (pMul1mXPow d p) = (1 - X) ^ d * ofList p := by
  induction d with
  | zero => simp [pMul1mXPow]
  | succ d ih => simp only [pMul1mXPow, ofList_pMul1mXAux, map_zero, sub_zero, ih, pow_succ]; ring

def evalKids (tl : List Entry) (d : ℕ) : List (List (ℕ × ℕ)) → Option (List ℤ)
  | [] => some []
  | M :: ms =>
    match evalKids tl d ms with
    | none => none
    | some rest =>
      if M.isEmpty then some rest
      else match tl.find? (fun e => e.1 == M) with
        | none => none
        | some (_, k', P') => if k' ≤ d then some (pAdd (pMul1mXPow (d - k') P') rest) else none

theorem evalKids_sound (tl : List Entry)
    (htl : ∀ e ∈ tl, G e.1 * (1 - X) ^ e.2.1 = ofList e.2.2)
    (d : ℕ) (ms : List (List (ℕ × ℕ))) (Q : List ℤ) (h : evalKids tl d ms = some Q) :
    (ms.map G).sum * (1 - X) ^ d = ofList Q := by
  induction ms generalizing Q with
  | nil => simp only [evalKids, Option.some.injEq] at h; subst h; simp [ofList]
  | cons M ms ih =>
    dsimp only [evalKids] at h
    split at h
    · cases h
    · rename_i rest hrest
      have ihr := ih rest hrest
      split at h
      · rename_i hM; simp only [Option.some.injEq] at h; subst h
        have hGn : G [] = 0 := by ext n; simp [G, W]
        simp [List.isEmpty_iff.1 hM, hGn, ihr]
      · split at h
        · cases h
        · rename_i M' k' P' hf
          split at h
          · rename_i hk; simp only [Option.some.injEq] at h; subst h
            have heq : M' = M := by simpa using List.find?_some hf
            have hG := htl (M', k', P') (List.mem_of_find?_eq_some hf); simp only [heq] at hG
            have hpow : (1 - X : ℤ⟦X⟧) ^ d = (1 - X) ^ k' * (1 - X) ^ (d - k') := by
              rw [← pow_add, Nat.add_sub_of_le hk]
            simp only [List.map_cons, List.sum_cons, add_mul, ofList_pAdd, ofList_pMul1mXPow, ihr]
            rw [hpow, ← mul_assoc, hG]; ring
          · cases h

def validTable : List Entry → Bool
  | [] => true
  | (S, k, P) :: tl =>
    validTable tl && !S.isEmpty && S.all (fun u => u.1 < 16 && u.2 < 8) &&
    let nexts := (List.range 8).map (step S)
    let sl := nexts.count S
    sl ≤ 1 && sl ≤ k &&
    match evalKids tl (k - sl) (nexts.filter (· != S)) with
    | some Q => P == pAdd (pMul1mXPow (k - sl) [1]) (0 :: Q)
    | none => false

theorem validTable_sound (tbl : List Entry) (h : validTable tbl = true) :
    ∀ e ∈ tbl, G e.1 * (1 - X) ^ e.2.1 = ofList e.2.2 := by
  induction tbl with
  | nil => intro _ h; cases h
  | cons head tl ih =>
    rcases head with ⟨S, k, P⟩; dsimp only [validTable] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨htl, hne⟩, hS⟩, ⟨hsl1, hslk⟩, hmatch⟩
    have ihtl := ih htl
    intro e he; rcases List.mem_cons.1 he with rfl | he'
    · set nexts := (List.range 8).map (step S)
      cases hev : evalKids tl (k - nexts.count S) (nexts.filter (· != S)) with
      | none => rw [hev] at hmatch; cases hmatch
      | some Q =>
        rw [hev] at hmatch
        have hGe := G_eq S (fun h0 => by simp [h0] at hne) hS
        have hkid := evalKids_sound tl ihtl (k - nexts.count S) (nexts.filter (· != S)) Q hev
        rw [beq_iff_eq.1 hmatch, ofList_pAdd, ofList_pMul1mXPow]
        simp only [ofList, map_zero, map_one, zero_add, mul_zero, add_zero]; rw [← hkid]
        have hbase : (1 - (nexts.count S : ℤ⟦X⟧) * X) * G S =
            1 + X * ((nexts.filter (· != S)).map G).sum := by
          change G S = 1 + X * (nexts.map G).sum at hGe
          rw [list_sum_split S G nexts] at hGe; linear_combination hGe
        rcases (by omega : nexts.count S = 0 ∨ nexts.count S = 1) with h0 | h1
        · rw [h0] at hbase ⊢; simp at hbase ⊢; rw [hbase]; ring
        · rw [h1] at hbase ⊢
          have hk : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk, pow_succ]
          simp only [Nat.cast_one, one_mul] at hbase
          linear_combination (1 - X) ^ (k - 1) * hbase
    · exact ihtl e he'

def dfs : ℕ → List (ℕ × ℕ) → List Entry → List Entry
  | 0, _, acc => acc
  | fuel + 1, S, acc =>
    if S.isEmpty || acc.any (fun e => e.1 == S) then acc
    else
      let nexts := (List.range 8).map (step S)
      let acc' := nexts.foldl (fun a M => if M == S then a else dfs fuel M a) acc
      let kids := nexts.filter (· != S)
      let kMax := kids.foldl (fun km M =>
        match acc'.find? (fun e => e.1 == M) with
        | some (_, k', _) => if km < k' then k' else km
        | none => km) 0
      let P := match evalKids acc' kMax kids with
        | some Q => pAdd (pMul1mXPow kMax [1]) (0 :: Q)
        | none => []
      (S, kMax + nexts.count S, P) :: acc'

def S0 : List (ℕ × ℕ) := [(0, 7), (1, 3), (3, 5), (7, 6), (15, 7)]
def P0 : List ℤ := [1, -6, 23, -58, 113, -154, 154, -88, -25, 113, -112, 55, -13, 1, 0]
def N0 : List ℤ := [0, 4, -22, 62, -97, 98, -56, 32, -70, 123, -113, 55, -13, 1]

def checkTbl : List Entry → Bool
  | (S, k, P) :: tl => S == S0 && k == 10 && P == P0 && validTable ((S, k, P) :: tl)
  | [] => false

theorem checkTbl_sound (tbl : List Entry) (h : checkTbl tbl = true) :
    G S0 * (1 - X) ^ 10 = ofList P0 := by
  cases tbl with
  | nil => simp [checkTbl] at h
  | cons hd tl =>
    rcases hd with ⟨S, k, P⟩
    simp only [checkTbl, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hv⟩
    exact validTable_sound _ hv (S0, 10, P0) List.mem_cons_self

theorem checkAll_ok : checkTbl (dfs 20 S0 []) = true := by decide +kernel

theorem S0_decG : ∀ v ∈ S0, ∀ j : Fin 3, decG v.2 j = decide (decR v.1 j.castSucc = decR v.1 j.succ) := by
  decide

theorem S0_mem (r : Row) : (∀ j : Fin 3, r j.castSucc ≤ r j.succ) ↔ ∃ u ∈ S0, decR u.1 = r := by
  have h : ∀ a0 a1 a2 a3 : Fin 2,
      (∀ j : Fin 3, (![a0, a1, a2, a3] : Row) j.castSucc ≤ ![a0, a1, a2, a3] j.succ) ↔
        ∃ u ∈ S0, ∀ j : Fin 4, decR u.1 j = ![a0, a1, a2, a3] j := by decide
  rw [row_eta r]; simpa [funext_iff] using h (r 0) (r 1) (r 2) (r 3)

theorem a_W (n : ℕ) : a n = W n S0 := by
  classical
  unfold a W; congr 1; ext B
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨A, hs, rfl⟩
    rcases (S0_mem (A 0)).1 (fun j => ((lex_cons _ _).1 (hs.2 j)).1) with ⟨u, hu, hur⟩
    refine ⟨u, hu, A, hur.symm, hs.1, fun j hj => ?_, rfl⟩
    rw [S0_decG u hu j, hur, decide_eq_true_eq] at hj
    exact ((lex_cons _ _).1 (hs.2 j)).2 hj
  · rintro ⟨u, hu, A, h0, hr, hc, hi⟩
    refine ⟨A, ⟨hr, fun j => (lex_cons _ _).2 ⟨(S0_mem (A 0)).2 ⟨u, hu, h0.symm⟩ j, fun he => hc j ?_⟩⟩, hi⟩
    rw [S0_decG u hu j, ← h0, decide_eq_true_eq]; exact he

theorem A_mul : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (1 - X) ^ 10 = ofList N0 := by
  have hA : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) = G S0 - 1 := by
    ext n; rw [map_sub, ← map_one C, coeff_C, coeff_mk]
    cases n <;> simp [G, W_zero (by decide : S0 ≠ []), a_W]
  rw [hA, sub_mul, one_mul, checkTbl_sound _ checkAll_ok]
  simp only [P0, N0, ofList, map_zero, map_neg, map_ofNat, map_one]; ring

theorem gf :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (1 - X) ^ 10 =
      X * (4 - 22 * X + 62 * X ^ 2 - 97 * X ^ 3 + 98 * X ^ 4 - 56 * X ^ 5 + 32 * X ^ 6 - 70 * X ^ 7 + 123 * X ^ 8 - 113 * X ^ 9 + 55 * X ^ 10 - 13 * X ^ 11 + X ^ 12) := by
  rw [A_mul]; simp only [N0, ofList, map_zero, map_neg, map_ofNat, map_one]; ring

theorem recurrence (n : ℕ) (hn : 13 < n) :
    (a n : ℤ) = 10 * a (n - 1) - 45 * a (n - 2) + 120 * a (n - 3) - 210 * a (n - 4) +
      252 * a (n - 5) - 210 * a (n - 6) + 120 * a (n - 7) - 45 * a (n - 8) +
      10 * a (n - 9) - a (n - 10) := by
  set A : ℤ⟦X⟧ := PowerSeries.mk (fun k => if k = 0 then (0 : ℤ) else a k) with hA
  have h2 : A * (1 - X) ^ 10 =
      A - C 10 * (A * X ^ 1) + C 45 * (A * X ^ 2) - C 120 * (A * X ^ 3) +
      C 210 * (A * X ^ 4) - C 252 * (A * X ^ 5) + C 210 * (A * X ^ 6) -
      C 120 * (A * X ^ 7) + C 45 * (A * X ^ 8) - C 10 * (A * X ^ 9) + A * X ^ 10 := by
    simp only [map_ofNat]; ring
  have h3 := congrArg (coeff n) (h2.symm.trans A_mul)
  rw [coeff_ofList_zero N0 n (by simp [N0]; omega)] at h3
  have hk : ∀ k ≤ 10, coeff n (A * X ^ k) = (a (n - k) : ℤ) := fun k hk => by
    rw [coeff_mul_X_pow', if_pos (by omega), hA, coeff_mk, if_neg (by omega)]
  have h0 : coeff n A = (a n : ℤ) := by rw [hA, coeff_mk, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, h0, hk 1 (by decide), hk 2 (by decide), hk 3 (by decide),
    hk 4 (by decide), hk 5 (by decide), hk 6 (by decide), hk 7 (by decide), hk 8 (by decide),
    hk 9 (by decide), hk 10 (by decide)] at h3
  linarith

end OMA.S_oeis_a227162

theorem OMA.solution : type_of% @OMA.S_oeis_a227162.main :=
  ⟨OMA.S_oeis_a227162.gf, OMA.S_oeis_a227162.recurrence⟩
