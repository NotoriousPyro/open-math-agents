import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H3_R1_H3_R1_H3_R1

/-! A collision certificate for nine positive integers with largest elements 159 and 156.
The rank argument and truncated search build on equity-private's PR #122563,
with earlier rank and mask proofs by alanglinais7. The regenerated certificate
checks the exact-gap cutoffs 1, 20, 38, 65, 92, 116 and 131 for the two largest
elements. This suffices for every third-largest element in this step. -/

namespace OMA.SumDistinct9Fast

open Finset

structure Holds (p : Prop) : Type where
  out : p

def rank (A : Finset ℕ) (t : ℤ) : ℕ :=
  ∑ S ∈ A.powerset, if ((S.sum id : ℕ) : ℤ) ≤ t then 1 else 0

theorem rank_insert {a : ℕ} {A : Finset ℕ} (ha : a ∉ A) (t : ℤ) :
    rank (insert a A) t = rank A t + rank A (t - a) := by
  unfold rank
  rw [sum_powerset_insert ha]
  congr 1
  refine sum_congr rfl fun s hs ↦ ?_
  rw [sum_insert (fun hh => ha (mem_powerset.mp hs hh)), id_eq, Nat.cast_add]
  change (if (a : ℤ) + ↑(s.sum id : ℕ) ≤ t then _ else _) =
    (if ↑(s.sum id : ℕ) ≤ t - ↑a then _ else _)
  split_ifs <;> omega

theorem rank_mono (A : Finset ℕ) {s t : ℤ} (h : s ≤ t) : rank A s ≤ rank A t := by
  unfold rank
  apply sum_le_sum
  intro S _
  split_ifs <;> omega

theorem rank_le (A : Finset ℕ) (t : ℤ) : rank A t ≤ 2 ^ A.card := by
  unfold rank
  calc
    _ ≤ ∑ _S ∈ A.powerset, 1 := sum_le_sum fun S _ => by split_ifs <;> omega
    _ = _ := by simp

def sums (A : Finset ℕ) := A.powerset.image (fun S => ((S.sum id : ℕ) : ℤ))

theorem rank_count {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N) (t : ℤ) :
    rank A t = ((sums A).filter (· ≤ t)).card := by
  have inj : Set.InjOn (fun S : Finset ℕ => ((S.sum id : ℕ) : ℤ)) (A.powerset : Set _) := by
    intro S hs T ht he
    change ((S.sum id : ℕ) : ℤ) = ((T.sum id : ℕ) : ℤ) at he
    exact congrArg Subtype.val (@h.2 ⟨S, hs⟩ ⟨T, ht⟩ (Int.ofNat_inj.mp he))
  rw [card_filter]
  unfold rank sums
  rw [sum_image inj]

theorem window {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (t : ℤ) (w : ℕ) : rank A (t+w) ≤ rank A t + w := by
  rw [rank_count h, rank_count h]
  let B := sums A
  have hs : B.filter (· ≤ t+w) ⊆ B.filter (· ≤ t) ∪ Ioc t (t+w) := by
    intro x hx
    obtain ⟨hx, hhi⟩ := mem_filter.mp hx
    by_cases hl : x ≤ t
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,hhi⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  simpa [B] using hh

theorem sumDistinct_subset {A B : Finset ℕ} {N M : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (hBA : B ⊆ A) (hBM : ∀ x ∈ B, x ≤ M) : Erdos1.IsSumDistinctSet B M := by
  refine ⟨fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (h.1 (hBA hx))).1, hBM x hx⟩, ?_⟩
  rintro ⟨S, hS⟩ ⟨T, hT⟩ he
  have e := @h.2 ⟨S, mem_powerset.mpr ((mem_powerset.mp hS).trans hBA)⟩
    ⟨T, mem_powerset.mpr ((mem_powerset.mp hT).trans hBA)⟩ he
  have hST : S = T := congrArg Subtype.val e
  exact Subtype.ext hST

theorem exists_rank {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    {m : ℕ} (hm : m ≤ 2 ^ A.card) : ∃ t : ℤ, rank A t = m := by
  have htotal : rank A (A.sum id : ℕ) = 2 ^ A.card := by
    unfold rank
    have he (s : Finset ℕ) (hs : s ∈ A.powerset) : ((s.sum id : ℕ) : ℤ) ≤ (A.sum id : ℕ) := by
      exact_mod_cast sum_le_sum_of_subset (mem_powerset.mp hs)
    rw [sum_congr rfl (fun s hs => if_pos (he s hs))]
    simp
  have hex : ∃ n : ℕ, m ≤ rank A ((n:ℤ)-1) :=
    ⟨A.sum id+1, by simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, htotal] using hm⟩
  let n := Nat.find hex
  have hn : m ≤ rank A ((n:ℤ)-1) := Nat.find_spec hex
  refine ⟨(n:ℤ)-1, le_antisymm ?_ hn⟩
  cases heq : n with
  | zero =>
    unfold rank
    rw [sum_eq_zero (fun S _ => if_neg (by omega : ¬ ((S.sum id : ℕ) : ℤ) ≤ (0:ℕ)-1))]
    omega
  | succ k =>
    have hlt : ¬ m ≤ rank A ((k:ℤ)-1) := Nat.find_min hex (by change k < n; omega)
    have hw := window h ((k:ℤ)-1) 1
    simp only [Nat.cast_one, sub_add_cancel] at hw
    simpa [heq] using (show rank A (k:ℤ) ≤ m by omega)

def row : ℕ → ℕ
  | 0 => 0x400
  | 1 => 0x200800
  | 2 => 0x40100400c00
  | 3 => 0x8020080200701c0601000
  | 4 => 0x10040100401003c0f03c0e0380d02c0b0280801400
  | 5 => 0x2008020080200801f07c1f07c1e0781e0741d0701a0681a06419060160581504c100400f0340a01800
  | 6 => 0x401004010040100400fc3f0fc3f0fc3e0f83e0f83d0f43d0f03c0ec390e4390e4380e0380dc370d8340d0340cc330c8300c02f0b42a0a82a0a4290a0260982508c200801f0741a05816054130400c01c00
  | 7 => 0x802008020080200802007f1fc7f1fc7f1fc7e1f87e1f87e1f47d1f47d1f07c1f07b1ec7a1e0781e0781e0771dc771dc761d8761d4751d0721c8721c8711c4711c0701bc6d1b46d1b06c1ac691a4681986318c6318c6218862184611805e1785e1745d1705a1685915c541505414c53148501404f1344a1284911c44100401003f0fc3e0f03c0ec390d8360d4330c02c0b02b0a4260881d0741c0681704c0e02000
  | 8 => 0x100401004010040100401003fcff3fcff3fcff3fcfe3f8fe3f8fe3f8fd3f4fd3f4fd3f0fc3f0fc3ecfb3ecfa3e8f93dcf73dcf73dcf73d8f63d8f63d8f53d4f53d4f43d0f43ccf33c8f03c0f03c0f03bcef3bcef3b8ee3b8ed3b4ec3a8ea3a8ea3a4e93a4e83a0e7394e5394e4390e3384e1380de36cdb36cdb36cda368da368d9364d9360d835cd5354d5354d4350d434cd3348d0340d033ccf338cc330cb324c6318c6318c5314c5310c430cc1304c1300c02fcbd2f4bc2e8b72dcb72d8b62d4b32ccb22c0ad2b4ac2a8a728ca328ca3288a2288a1284a02789e2789d2749c2689a26497250942509324c922409023c8d2288a2248721080200801fc7f1f87c1f07b1e4761d8751cc701b06c1ac69198621745d1745c1705b164591605614c53148501344912448118430fc3a0e8390dc340c02b094250902207c1b0581002400
  | _ => 0

def expand (n m : ℕ) := ((row n) >>> (10*m)) % 1024

def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && every p n

theorem every_spec {p : ℕ → Bool} {n : ℕ} (h : every p n = true)
    {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hh : p n = true ∧ every p n = true := by simpa only [every, Bool.and_eq_true] using h
    by_cases he : i=n
    · simpa [he] using hh.1
    · exact ih hh.2 (by omega)

theorem every_intro {p : ℕ → Bool} {n : ℕ} (h : ∀ i, i < n → p i = true) :
    every p n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [every,Bool.and_eq_true]
    exact ⟨h n (Nat.lt_succ_self n),ih fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

def everyFrom (p : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => p (lo+n) && everyFrom p lo n

theorem every_zero (p : ℕ → Bool) : every p 0 = true := rfl

theorem every_append {p : ℕ → Bool} {a n : ℕ} (c : ℕ) (h1 : every p a = true)
    (h2 : everyFrom p a n = true) (hc : a+n = c) : every p c = true := by
  subst hc
  induction n with
  | zero => exact h1
  | succ n ih =>
    have hh : p (a+n) = true ∧ everyFrom p a n = true := by
      simpa only [everyFrom,Bool.and_eq_true] using h2
    change every p (a+n+1) = true
    simp only [every,Bool.and_eq_true]
    exact ⟨hh.1,ih hh.2⟩

def rowCheck (n : ℕ) : Bool :=
  every (fun i => every (fun j => decide
    (expand (n+1) (i+j) ≤ expand n i + max i (expand n j))) (i+1)) (2^n+1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem rowsChecked : every rowCheck 8 = true := by decide +kernel

theorem step_table (n : Fin 8) (i j : Fin (2^n.val+1)) (h : j ≤ i) :
    expand (n.val+1) (i.val+j.val) ≤ expand n.val i.val + max i.val (expand n.val j.val) := by
  have hx := every_spec rowsChecked n.isLt
  exact of_decide_eq_true (every_spec (every_spec (p := fun i => _) (show
    every _ (2^n.val+1) = true from hx) i.isLt) (Nat.lt_succ_of_le h))

theorem growth (A : Finset ℕ) (w : ℕ) (hw : ∀ x ∈ A, x ≤ w)
    (h8 : A.card ≤ 8) (t : ℤ) : expand A.card (rank A t) ≤ rank A (t+w) := by
  induction A using Finset.induction_on generalizing t with
  | empty =>
    simp only [rank, powerset_empty, sum_singleton, sum_empty, Nat.cast_zero, card_empty]
    split_ifs <;> first | decide | omega
  | @insert a A ha ih =>
    have hb : ∀ x ∈ A, x ≤ w := fun x hx => hw _ (mem_insert_of_mem hx)
    have haw := hw _ (mem_insert_self a A)
    rw [card_insert_of_notMem ha] at h8 ⊢
    rw [rank_insert ha, rank_insert ha]
    let i := rank A t
    let j := rank A (t-a)
    have ji : j ≤ i := rank_mono A (by omega)
    have hi := rank_le A t
    have hj := rank_le A (t-a)
    have hh := step_table ⟨A.card,by omega⟩ ⟨i, Nat.lt_succ_of_le hi⟩
      ⟨j,Nat.lt_succ_of_le hj⟩ ji
    have hb0 := ih hb (by omega) t
    have hb1 := ih hb (by omega) (t-a)
    have hs := rank_mono A (show t ≤ t + w - a by omega)
    have he : t - a + w = t + w - a := by ring
    rw [he] at hb1
    exact hh.trans (Nat.add_le_add hb0 (max_le hs hb1))

def minFrom (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 512
  | n+1 => min (f (lo+n)) (minFrom f lo n)

theorem minFrom_le (f : ℕ → ℕ) (lo n a : ℕ) (hlo : lo ≤ a) (hi : a < lo+n) :
    minFrom f lo n ≤ f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : a = lo+n
    · rw [h]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih (by omega))

theorem minFrom_mono (f g : ℕ → ℕ) (h : ∀ x, f x ≤ g x) (a l : ℕ) :
    minFrom f a l ≤ minFrom g a l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih => exact min_le_min (h _) ih

def bell (n m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m-j
    let lo := expand n i-i
    let other := max (i-j) (expand n j-j)
    if lo+other ≤ b then minFrom (fun d => f i d + f j (b-d)) lo (b-other+1-lo)
    else 512) (m-2^n) (m/2+1-(m-2^n))

theorem bell_mono (n m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g m b) :
    bell n m b f ≤ bell n m b g := by
  unfold bell
  apply minFrom_mono; intro j; dsimp only; split_ifs
  · exact minFrom_mono _ _ (fun d => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

def bellExact (n m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m - j
    if expand n j ≤ i ∧ expand n i - i + (i - j) ≤ b then
      f i (b - (i - j)) + f j (i - j)
    else 512) (m - 2^n) (m/2 + 1 - (m - 2^n))

theorem bellExact_mono (n m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g m b) :
    bellExact n m b f ≤ bellExact n m b g := by
  unfold bellExact
  apply minFrom_mono; intro j; dsimp only; split_ifs
  · exact Nat.add_le_add (h _ _) (h _ _)
  · exact le_rfl

def bellGap (g m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m - j
    let dlo := expand 8 i - i
    let elo := max (i - j - g) (expand 8 j - j)
    let ehi := min (i - j) (b - dlo)
    if expand 8 j ≤ i ∧ dlo ≤ b ∧ elo ≤ ehi then
      minFrom (fun e => f i (b - e) + f j e) elo (ehi + 1 - elo)
    else 512) (m - 256) (m/2 + 1 - (m - 256))

theorem bellGap_mono (g m b : ℕ) {f g' : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g' m b) :
    bellGap g m b f ≤ bellGap g m b g' := by
  unfold bellGap
  apply minFrom_mono; intro j; dsimp only; split_ifs
  · exact minFrom_mono _ _ (fun e => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

def bellExactMax8 (m N : ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m - j
    if expand 8 j ≤ i ∧ expand 8 i - i + (i - j) ≤ N then
      (expand 8 i - i) + (expand 8 j - j)
    else 512) (m - 256) (m/2 + 1 - (m - 256))

theorem bellExactMax8_sound {A : Finset ℕ} {N M : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (hc : A.card = 9) (hNA : N ∈ A) (hM : ∀ x ∈ A.erase N, x ≤ M) (hMN : M ≤ N)
    (m : ℕ) (hm : m ≤ 512) : bellExactMax8 m N ≤ M := by
  obtain ⟨t, ht⟩ := exists_rank h (m := m) (by rw [hc]; exact hm)
  let U := A.erase N
  have hNU : N ∉ U := notMem_erase _ _
  have hUeq : insert N U = A := insert_erase hNA
  have hUcard : U.card = 8 := by rw [card_erase_of_mem hNA, hc]
  have hUleN : ∀ x ∈ U, x ≤ N := fun x hx => (hM x hx).trans hMN
  let i := rank U t
  let j := rank U (t - N)
  have hji : j ≤ i := rank_mono U (by omega)
  have hi : i ≤ 256 := by simpa [hUcard] using rank_le U t
  have hij : i + j = m := by rw [← ht, ← hUeq, rank_insert hNU]
  have hgiN : i ≤ rank U (t + N) := rank_mono U (by omega)
  have hgN0 : expand 8 i ≤ rank U (t + N) := by simpa [hUcard] using growth U N hUleN (by omega) t
  have hgN1 : expand 8 j ≤ i := by
    have h1 := growth U N hUleN (by omega) (t - N)
    have he : t - (N : ℤ) + (N : ℤ) = t := by ring
    rw [he, hUcard] at h1
    exact h1
  have hwinN : rank A (t + N) ≤ m + N := by rw [← ht]; exact window h t N
  rw [← hUeq, rank_insert hNU] at hwinN
  have heN : t + (N : ℤ) - (N : ℤ) = t := by ring
  rw [heN] at hwinN
  change rank U (t + N) + i ≤ m + N at hwinN
  have hgiM : i ≤ rank U (t + M) := rank_mono U (by omega)
  have hgjM : j ≤ rank U (t - N + M) := rank_mono U (by omega)
  have hgM0 : expand 8 i ≤ rank U (t + M) := by simpa [hUcard] using growth U M hM (by omega) t
  have hgM1 : expand 8 j ≤ rank U (t - N + M) := by simpa [hUcard] using growth U M hM (by omega) (t - N)
  have hwinM : rank A (t + M) ≤ m + M := by rw [← ht]; exact window h t M
  rw [← hUeq, rank_insert hNU] at hwinM
  have hshM : t + (M : ℤ) - (N : ℤ) = t - (N : ℤ) + (M : ℤ) := by ring
  rw [hshM] at hwinM
  change rank U (t + M) + rank U (t - N + M) ≤ m + M at hwinM
  unfold bellExactMax8
  refine (minFrom_le _ _ _ j (by omega) (by omega)).trans ?_
  dsimp only
  have hsub : m - j = i := by omega
  rw [hsub, if_pos ⟨hgN1, by omega⟩]
  omega

def envelope (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, m, _ => expand r m - m
  | k+1, m, b => bell (r + k) m b (envelope r k)

theorem envelope_sound (P B : Finset ℕ) (hd : Disjoint P B)
    (r w M : ℕ) (hr : B.card = r) (hw : ∀ x ∈ B, x ≤ w) (hwM : w ≤ M)
    (hP : ∀ x ∈ P, x ≤ M) (hsize : (P ∪ B).card ≤ 8) (t : ℤ) (b : ℕ)
    (hwin : rank (P ∪ B) (t+M) ≤ rank (P ∪ B) t + b) :
    envelope r P.card (rank (P ∪ B) t) b + rank (P ∪ B) t ≤ rank (P ∪ B) (t+w) := by
  induction P using Finset.induction_on generalizing b t with
  | empty =>
    simp only [empty_union, card_empty, envelope] at *
    have hh := growth B w hw (by omega) t
    rw [hr] at hh
    have hg := rank_mono B (show t ≤ t+w by omega)
    omega
  | @insert a P ha ih =>
    let U := P ∪ B
    have haB : a ∉ B := fun hx => disjoint_left.mp hd (mem_insert_self _ _) hx
    have haU : a ∉ U := fun hx => (mem_union.mp hx).elim ha haB
    have hdis : Disjoint P B := hd.mono_left (subset_insert _ _)
    have hcard : U.card = r + P.card := by rw [card_union_of_disjoint hdis, hr, Nat.add_comm]
    have hsmall : U.card ≤ 8 := by
      rw [insert_union, card_insert_of_notMem haU] at hsize; omega
    have hU : ∀ x ∈ U, x ≤ M := fun x hx =>
      (mem_union.mp hx).elim (fun h => hP _ (mem_insert_of_mem h)) (fun h => (hw _ h).trans hwM)
    have haM := hP _ (mem_insert_self _ _)
    let i := rank U t
    let j := rank U (t - a)
    let d := rank U (t + M) - i
    have hji : j ≤ i := rank_mono U (by omega)
    have hi := rank_le U t
    rw [hcard] at hi
    have h0 := growth U M hU hsmall t
    have h1 := growth U M hU hsmall (t - a)
    rw [hcard] at h0 h1
    have g0 := rank_mono U (show t ≤ t + M by omega)
    have g1 := rank_mono U (show t ≤ t + M - a by omega)
    have eqShift (z : ℕ) : t - a + z = t + z - a := by ring
    rw [eqShift] at h1
    rw [insert_union, rank_insert haU, rank_insert haU] at hwin
    change rank U (t + M) + rank U (t + M - a) ≤ i + j + b at hwin
    change expand (r + P.card) i ≤ rank U (t + M) at h0
    change expand (r + P.card) j ≤ rank U (t + M - a) at h1
    change i ≤ rank U (t + M) at g0
    change i ≤ rank U (t + M - a) at g1
    let L := expand (r + P.card) i - i
    let K := max (i - j) (expand (r + P.card) j - j)
    have hdlo : L ≤ d := by dsimp [L, d]; omega
    have hdhi : d + K ≤ b := by dsimp [d, K]; omega
    have e0 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (by omega) t d (by
      change rank U (t + M) ≤ i + d; dsimp [d]; omega)
    have e1 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (by omega) (t - a) (b - d) (by
      rw [eqShift]; change rank U (t + M - a) ≤ j + (b - d); dsimp [d]; omega)
    rw [eqShift] at e1
    rw [insert_union, rank_insert haU, rank_insert haU, card_insert_of_notMem ha]
    change bell (r + P.card) (i + j) b (envelope r P.card) + (i + j) ≤ rank U (t + w) + rank U (t + w - a)
    unfold bell
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ j (by omega) (by omega)) _) ?_
    dsimp only
    rw [Nat.add_sub_cancel]
    change (if L + K ≤ b then minFrom _ L (b - K + 1 - L) else 512) + (i + j) ≤ _
    rw [if_pos (by omega)]
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ d hdlo (by omega)) _) ?_
    change envelope r P.card i d + i ≤ rank U (t + w) at e0
    change envelope r P.card j (b - d) + j ≤ rank U (t + w - a) at e1
    omega

def envExact8 (r m b : ℕ) : ℕ :=
  bellExact 7 m b (envelope r (7 - r))

theorem envExact8_sound {U B : Finset ℕ} {r w M : ℕ}
    (hMU : M ∈ U) (hU : ∀ x ∈ U, x ≤ M) (hUcard : U.card = 8)
    (hBU : B ⊆ U.erase M) (hr : B.card = r)
    (hw : ∀ x ∈ B, x ≤ w) (hwM : w ≤ M) (t : ℤ) (b : ℕ)
    (hwin : rank U (t + M) ≤ rank U t + b) :
    envExact8 r (rank U t) b + rank U t ≤ rank U (t + w) := by
  let V := U.erase M
  have hMV : M ∉ V := notMem_erase _ _
  have hUeq : insert M V = U := insert_erase hMU
  have hVcard : V.card = 7 := by rw [card_erase_of_mem hMU, hUcard]
  have hVle : ∀ x ∈ V, x ≤ M := fun x hx => hU x (mem_of_mem_erase hx)
  let P := V \ B
  have hdis : Disjoint P B := disjoint_sdiff_self_left
  have hPB : P ∪ B = V := sdiff_union_of_subset hBU
  have hPcard : P.card = 7 - r := by rw [card_sdiff_of_subset hBU, hVcard, hr]
  have hPle : ∀ x ∈ P, x ≤ M := fun x hx => hVle x (mem_sdiff.mp hx).1
  let i := rank V t
  let j := rank V (t - M)
  have hji : j ≤ i := rank_mono V (by omega)
  have hi : i ≤ 128 := by simpa [hVcard] using rank_le V t
  have hgi : i ≤ rank V (t + M) := rank_mono V (by omega)
  have hg0 : expand 7 i ≤ rank V (t + M) := by simpa [hVcard] using growth V M hVle (by omega) t
  have hg1 : expand 7 j ≤ i := by
    have h1 := growth V M hVle (by omega) (t - M)
    have he : t - (M : ℤ) + (M : ℤ) = t := by ring
    rw [he, hVcard] at h1
    exact h1
  rw [← hUeq, rank_insert hMV, rank_insert hMV] at hwin ⊢
  have he2 : t + (M : ℤ) - (M : ℤ) = t := by ring
  rw [he2] at hwin
  change rank V (t + M) + i ≤ i + j + b at hwin
  have e0 := envelope_sound P B hdis r w M hr hw hwM hPle (by rw [hPB, hVcard]; omega)
    t (b - (i - j)) (by rw [hPB]; change rank V (t + M) ≤ i + (b - (i - j)); omega)
  have hshM : t - (M : ℤ) + (M : ℤ) = t := by ring
  have e1 := envelope_sound P B hdis r w M hr hw hwM hPle (by rw [hPB, hVcard]; omega)
    (t - M) (i - j) (by rw [hPB, hshM]; change i ≤ j + (i - j); omega)
  rw [hPB, hPcard] at e0 e1
  have hshw : t - (M : ℤ) + (w : ℤ) = t + (w : ℤ) - (M : ℤ) := by ring
  rw [hshw] at e1
  change envelope r (7 - r) i (b - (i - j)) + i ≤ rank V (t + w) at e0
  change envelope r (7 - r) j (i - j) + j ≤ rank V (t + w - M) at e1
  change bellExact 7 (i + j) b (envelope r (7 - r)) + (i + j) ≤ rank V (t + w) + rank V (t + w - M)
  unfold bellExact
  refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ j (by omega) (by omega)) _) ?_
  dsimp only
  rw [Nat.add_sub_cancel]
  rw [if_pos ⟨hg1, by omega⟩]
  omega

theorem gap_bound_on_subset {A B : Finset ℕ} {N M r m : ℕ}
    (h : Erdos1.IsSumDistinctSet A N) (hc : A.card = 9)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M) (hMN : M ≤ N)
    (hB : B ⊆ (A.erase N).erase M) (hne : B.Nonempty) (hr : B.card = r)
    (hm : m ≤ 512) :
    bellGap (N - M) m M (envExact8 r) ≤ B.max' hne := by
  obtain ⟨t, ht⟩ := exists_rank h (m := m) (by rw [hc]; exact hm)
  let U := A.erase N
  have hNU : N ∉ U := notMem_erase _ _
  have hUeq : insert N U = A := insert_erase hNA
  have hUcard : U.card = 8 := by rw [card_erase_of_mem hNA, hc]
  have hUsd : Erdos1.IsSumDistinctSet U M := sumDistinct_subset h (erase_subset _ _) hMle
  let w := B.max' hne
  have hw : ∀ x ∈ B, x ≤ w := fun x hx => le_max' B x hx
  have hwM : w ≤ M := hMle w (mem_of_mem_erase (hB (max'_mem B hne)))
  let i := rank U t
  let j := rank U (t - N)
  have hji : j ≤ i := rank_mono U (by omega)
  have hi : i ≤ 256 := by simpa [hUcard] using rank_le U t
  have hij : i + j = m := by rw [← ht, ← hUeq, rank_insert hNU]
  have hgi : i ≤ rank U (t + M) := rank_mono U (by omega)
  have hg0 : expand 8 i ≤ rank U (t + M) := by simpa [hUcard] using growth U M hMle (by omega) t
  have hg1 : expand 8 j ≤ rank U (t - N + M) := by simpa [hUcard] using growth U M hMle (by omega) (t - N)
  have hmono : rank U (t - N + M) ≤ i := rank_mono U (by omega)
  have hwinG : i ≤ rank U (t - N + M) + (N - M) := by
    have hw' := window hUsd (t - N + M) (N - M)
    have hadd : t - (N : ℤ) + (M : ℤ) + ((N - M : ℕ) : ℤ) = t := by omega
    rwa [hadd] at hw'
  have hwinA : rank A (t + M) ≤ m + M := by rw [← ht]; exact window h t M
  rw [← hUeq, rank_insert hNU] at hwinA
  have hsh : t + (M : ℤ) - (N : ℤ) = t - (N : ℤ) + (M : ℤ) := by ring
  rw [hsh] at hwinA
  change rank U (t + M) + rank U (t - N + M) ≤ m + M at hwinA
  let e := rank U (t - N + M) - j
  have hje : j ≤ rank U (t - N + M) := rank_mono U (by omega)
  have helo : max (i - j - (N - M)) (expand 8 j - j) ≤ e := by dsimp [e]; omega
  have hehi : e ≤ min (i - j) (M - (expand 8 i - i)) := by dsimp [e]; omega
  have e0 := envExact8_sound hMA hMle hUcard hB hr hw hwM t (M - e) (by
    change rank U (t + M) ≤ i + (M - e); dsimp [e]; omega)
  have e1 := envExact8_sound hMA hMle hUcard hB hr hw hwM (t - N) e (by
    change rank U (t - N + M) ≤ j + e; dsimp [e]; omega)
  have hshw : t - (N : ℤ) + (w : ℤ) = t + (w : ℤ) - (N : ℤ) := by ring
  rw [hshw] at e1
  change envExact8 r i (M - e) + i ≤ rank U (t + w) at e0
  change envExact8 r j e + j ≤ rank U (t + w - N) at e1
  have hwinW : rank A (t + w) ≤ m + w := by rw [← ht]; exact window h t w
  rw [← hUeq, rank_insert hNU] at hwinW
  change rank U (t + w) + rank U (t + w - N) ≤ m + w at hwinW
  have hstep : bellGap (N - M) m M (envExact8 r) ≤ envExact8 r i (M - e) + envExact8 r j e := by
    unfold bellGap
    refine (minFrom_le _ _ _ j (by omega) (by omega)).trans ?_
    dsimp only
    have hsub : m - j = i := by omega
    rw [hsub, if_pos ⟨hg1.trans hmono, by omega, helo.trans hehi⟩]
    exact minFrom_le _ _ _ e helo (by omega)
  omega

-- ==================== CERTIFIED STAGE TABLES ====================

def digit (x i : ℕ) := (x >>> (8*i)) % 256

def stageRow (s : ℕ × ℕ × ℕ × ℕ) (m : ℕ) : ℕ :=
  if m < s.1 then 0 else (s.2.2.2 >>> (s.2.2.1*(m-s.1))) % (1 <<< s.2.2.1)

def lookup (s : ℕ × ℕ × ℕ × ℕ) (m b : ℕ) : ℕ :=
  let v := stageRow s m
  let lo := digit v 0
  if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0

def rowOK (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (m : ℕ) : Bool :=
  let v := stageRow s m
  every (fun j =>
    let z := digit v (2+j)
    if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)

def verifyStage (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  every (rowOK s f) s.2.1

theorem verifyStage_of_rows (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (n : ℕ)
    (hn : s.2.1 = n) (h : every (rowOK s f) n = true) : verifyStage s f = true := by
  subst hn; exact h

theorem lookup_le {s : ℕ × ℕ × ℕ × ℕ} {f : ℕ → ℕ → ℕ}
    (h : verifyStage s f = true) (m b : ℕ) : lookup s m b ≤ f m b := by
  let v := stageRow s m
  let lo := digit v 0
  unfold lookup
  change (if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0) ≤ _
  split_ifs with hb
  · have row := every_spec h hb.1
    change every (fun j => if digit v (2+j) == 0 then true else
      decide (digit v (2+j) ≤ f m (lo+j))) (digit v 1) = true at row
    have cell := every_spec row (i := b - lo) (by omega)
    by_cases hz : digit v (2+(b-lo)) = 0
    · rw [hz]; omega
    · simp only [beq_iff_eq, if_neg hz, decide_eq_true_eq] at cell
      rwa [show lo + (b - lo) = b by omega] at cell
  · omega

def certified (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, m, _ => expand r m - m
  | k+1, m, b => lookup (st r (k+1)) m b

theorem certified_le_envelope (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) :
    ∀ k, (∀ j, j < k → verifyStage (st r (j+1)) (fun m b => bell (r+j) m b (certified st r j)) = true) →
    ∀ m b, certified st r k m b ≤ envelope r k m b := by
  intro k
  induction k with
  | zero => intro _ m b; exact le_rfl
  | succ k ih =>
    intro hv m b
    have hk := hv k (Nat.lt_succ_self k)
    have hprev := ih (fun j hj => hv j (Nat.lt_succ_of_lt hj))
    exact (lookup_le hk m b).trans (bell_mono (r + k) m b hprev)

theorem certified_exact8_le (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ)
    (hinner : ∀ j, j < 7 - r → verifyStage (st r (j+1)) (fun m b => bell (r+j) m b (certified st r j)) = true)
    (hexact : verifyStage (st r (8 - r)) (fun m b => bellExact 7 m b (certified st r (7 - r))) = true)
    (m b : ℕ) :
    lookup (st r (8 - r)) m b ≤ envExact8 r m b := by
  exact (lookup_le hexact m b).trans (bellExact_mono 7 m b (certified_le_envelope st r (7 - r) hinner))

-- ==================== V9 TRUNCATED SEARCH ENGINE (160 / 320 / 480) ====================

def FZ (c : Nat) : Nat := Nat.sub (Nat.sub (Nat.pow 2 (2*c+1)) 1) (Nat.pow 2 c)
def F0 : Nat := FZ 1450
def maskPow (w : Nat) : Nat := Nat.sub (Nat.pow 2 w) 1
def MASK482 : Nat := maskPow 482
def MASK802 : Nat := maskPow 802
theorem MASK482_eq : MASK482 = maskPow 482 := rfl
theorem MASK802_eq : MASK802 = maskPow 802 := rfl
def fcommon (F p : Nat) : Nat := Nat.land (Nat.land F (Nat.mul F p)) (Nat.div F p)
def fopts (l p F : Nat) : Nat := Nat.land (Nat.shiftRight F 1450) (Nat.sub p l)

noncomputable def pickK (q : Nat → Bool → Bool) (fuel bits : Nat) (k : Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool)
    (fun bits => Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) bits)
    (fun _ ih bits => Nat.rec (motive := fun _ => Bool) k
        (fun m _ => q (Nat.sub bits (Nat.land bits m)) (ih (Nat.land bits m))) bits) fuel bits

noncomputable def k2V9 (l1 cand2 W2 : Nat) (k : Bool) : Bool :=
  pickK (fun q2 k' =>
    Nat.rec (motive := fun _ => Bool) k' (fun _ _ => true)
      (Nat.land (Nat.shiftRight (fcommon W2 q2) 160) (Nat.sub q2 l1)))
    160 cand2 k

noncomputable def k3V9 (l1 l2 l3 p W3 : Nat) (k : Bool) : Bool :=
  let U3 := Nat.land (Nat.shiftRight W3 160) MASK482
  let b1 := Nat.land (Nat.shiftRight U3 160) (Nat.sub p l1)
  Nat.rec (motive := fun _ => Bool) k
    (fun m1 _ =>
      let b2 := Nat.land b1 m1
      Nat.rec (motive := fun _ => Bool) k
        (fun m2 _ =>
          pickK (fun q3 k' =>
            let ok1 := Nat.land (Nat.shiftRight (fcommon U3 q3) 160) (Nat.sub q3 l1)
            Nat.rec (motive := fun _ => Bool) k'
              (fun mo _ =>
                let cand2 := Nat.land (Nat.land ok1 mo) (Nat.sub q3 l2)
                Nat.rec (motive := fun _ => Bool) k'
                  (fun _ _ => k2V9 l1 cand2 (Nat.land (Nat.shiftRight (fcommon W3 q3) 160) MASK482) k')
                  cand2)
              ok1)
            160 (Nat.land (Nat.land b2 m2) (Nat.sub p l3)) k)
        b2)
    b1

noncomputable def k4V9 (l1 l2 l3 l4 p F : Nat) (k : Bool) : Bool :=
  pickK (fun q4 k' => k3V9 l1 l2 l3 q4 (Nat.land (Nat.shiftRight (fcommon F q4) 1130) MASK802) k')
    160 (fopts l4 p F) k

noncomputable def levelK (nxt : Nat → Nat → Bool → Bool) (l p F : Nat) (k : Bool) : Bool :=
  pickK (fun q k' => nxt q (fcommon F q) k') 160 (fopts l p F) k

noncomputable def k5V9 (l1 l2 l3 l4 l5 : Nat) := levelK (k4V9 l1 l2 l3 l4) l5
noncomputable def k6V9 (l1 l2 l3 l4 l5 l6 : Nat) := levelK (k5V9 l1 l2 l3 l4 l5) l6
noncomputable def k7V9 (l1 l2 l3 l4 l5 l6 l7 : Nat) := levelK (k6V9 l1 l2 l3 l4 l5 l6) l7

theorem pickK_succ_succ (q : Nat → Bool → Bool) (n m : Nat) (k : Bool) :
    pickK q (n+1) (m+1) k = q ((m+1) - ((m+1) &&& m)) (pickK q n ((m+1) &&& m) k) := rfl

theorem low_bit (b : ℕ) : ∀ i, (b+1).testBit i = true →
    ((b+1) &&& b).testBit i = true ∨ (b+1) - ((b+1) &&& b) = 2^i := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro i hi
    rcases Nat.even_or_odd' b with ⟨h, hb | hb⟩
    · have e : (b+1) &&& b = b := by
        apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j => rw [Nat.testBit_succ, Nat.testBit_succ, show (b+1)/2 = b/2 by omega]; simp
      rw [e]
      cases i with
      | zero => right; simp
      | succ i => left; rw [Nat.testBit_succ] at hi ⊢; rwa [show (b+1)/2 = b/2 by omega] at hi
    · have e : (b+1) &&& b = 2 * ((h+1) &&& h) := by
        apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
            show (b+1)/2 = h+1 by omega, show b/2 = h by omega,
            show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega, Nat.testBit_and]
      rw [e]
      cases i with
      | zero => simp [Nat.testBit_zero] at hi; omega
      | succ i =>
        rw [Nat.testBit_succ, show (b+1)/2 = h+1 by omega] at hi
        rcases ih h (by omega) i hi with h1 | h1
        · left; rw [Nat.testBit_succ, show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega]; exact h1
        · right; rw [pow_succ]; omega

theorem clear_lsb_gt (b : ℕ) : ∀ i j, i < j → (b+1).testBit i = true → (b+1).testBit j = true →
    ((b+1) &&& b).testBit j = true := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro i j hij hi hj
    rcases Nat.even_or_odd' b with ⟨h, hb | hb⟩
    · have e : (b+1) &&& b = b := by
        apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
        cases k with
        | zero => simp [Nat.testBit_zero]; omega
        | succ k => rw [Nat.testBit_succ, Nat.testBit_succ, show (b+1)/2 = b/2 by omega]; simp
      rw [e]
      cases j with
      | zero => omega
      | succ j => rw [Nat.testBit_succ] at hj ⊢; rwa [show (b+1)/2 = b/2 by omega] at hj
    · have e : (b+1) &&& b = 2 * ((h+1) &&& h) := by
        apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
        cases k with
        | zero => simp [Nat.testBit_zero]; omega
        | succ k =>
          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
            show (b+1)/2 = h+1 by omega, show b/2 = h by omega,
            show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega, Nat.testBit_and]
      rw [e]
      cases i with
      | zero => simp [Nat.testBit_zero] at hi; omega
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          rw [Nat.testBit_succ, show (b+1)/2 = h+1 by omega] at hi hj
          rw [Nat.testBit_succ, show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega]
          exact ih h (by omega) i j (by omega) hi hj

theorem pickK_true {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) :
    ∀ fuel bits, pickK q fuel bits true = true := by
  intro fuel
  induction fuel with
  | zero => intro bits; cases bits <;> rfl
  | succ n ih =>
    intro bits; cases bits with
    | zero => rfl
    | succ m => rw [pickK_succ_succ, ih]; exact hq _

theorem pickK_complete {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) {i : ℕ}
    (hi : ∀ k, q (2^i) k = true) :
    ∀ fuel bits k, bits.testBit i = true → pickK q fuel bits k = true := by
  intro fuel
  induction fuel with
  | zero => intro bits k hb; cases bits with | zero => simp at hb | succ m => rfl
  | succ n ih =>
    intro bits k hb
    cases bits with
    | zero => simp at hb
    | succ m =>
      rw [pickK_succ_succ]
      rcases low_bit m i hb with h | h
      · rw [ih _ k h]; exact hq _
      · rw [h]; exact hi _

def FreeSoundAt (c lo hi : ℕ) (P : Finset ℕ) (F : ℕ) : Prop :=
  ∀ n, c - lo ≤ n → n ≤ c + hi → F.testBit n = false →
    ∃ S ⊆ P, ∃ T ⊆ P, n + T.sum id = c + S.sum id

theorem FZ_bit (c n : ℕ) (hn : n ≤ 2*c) (hb : (FZ c).testBit n = false) : n = c := by
  have hx : 0 < 2^c := Nat.two_pow_pos c
  have e1 : (2:ℕ)^(2*c+1) = 2^(c+1) * 2^c := by rw [← pow_add]; congr 1; omega
  have e2 : (2:ℕ)^(c+1) = 2 * 2^c := by rw [pow_succ, mul_comm]
  have e : FZ c = 2^(c+1) * (2^c-1) + (2^c-1) := by
    change 2^(2*c+1) - 1 - 2^c = _
    rw [e1, Nat.mul_sub, mul_one]
    have h3 : 2^(c+1) ≤ 2^(c+1) * 2^c := Nat.le_mul_of_pos_right _ hx
    generalize 2^(c+1) * 2^c = y at *
    generalize (2:ℕ)^(c+1) = z at *
    generalize (2:ℕ)^c = x at *
    omega
  have hlt : 2^c-1 < 2^(c+1) := by
    generalize (2:ℕ)^(c+1) = z at *; generalize (2:ℕ)^c = x at *; omega
  rw [e, Nat.testBit_two_pow_mul_add _ hlt] at hb
  split_ifs at hb with h <;> simp only [Nat.testBit_two_pow_sub_one, decide_eq_false_iff_not] at hb <;> omega

theorem free_empty : FreeSoundAt 1450 1450 1450 ∅ F0 := by
  intro n _ hn hb
  have h := FZ_bit 1450 n (by omega) hb
  refine ⟨∅, Subset.rfl, ∅, Subset.rfl, ?_⟩
  simp only [sum_empty, Nat.add_zero]; omega

theorem fcommon_bit (F a n : ℕ) : (fcommon F (2^a)).testBit n =
    (F.testBit n && (decide (a ≤ n) && F.testBit (n-a)) && F.testBit (a+n)) := by
  have e : fcommon F (2^a) = F &&& (F <<< a) &&& (F >>> a) := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; rfl
  rw [e]
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, ge_iff_le]

theorem free_insert_at {c lo hi a : ℕ} {P : Finset ℕ} {F : ℕ}
    (h : FreeSoundAt c lo hi P F) (ha : a ∉ P) (hlo : a ≤ lo) (hhi : a ≤ hi) (hc : lo ≤ c) :
    FreeSoundAt c (lo - a) (hi - a) (insert a P) (fcommon F (2^a)) := by
  intro n h1 h2 hb
  rw [fcommon_bit] at hb
  have hle : a ≤ n := by omega
  simp only [hle, decide_true, Bool.true_and, Bool.and_eq_false_iff] at hb
  rcases hb with (hb | hb) | hb
  · obtain ⟨S, hS, T, hT, he⟩ := h n (by omega) (by omega) hb
    exact ⟨S, hS.trans (subset_insert _ _), T, hT.trans (subset_insert _ _), he⟩
  · obtain ⟨S, hS, T, hT, he⟩ := h (n - a) (by omega) (by omega) hb
    refine ⟨insert a S, insert_subset_insert _ hS, T, hT.trans (subset_insert _ _), ?_⟩
    have hs' : (insert a S).sum id = a + S.sum id := sum_insert (fun hx => ha (hS hx))
    rw [hs']; omega
  · obtain ⟨S, hS, T, hT, he⟩ := h (a + n) (by omega) (by omega) hb
    refine ⟨S, hS.trans (subset_insert _ _), insert a T, insert_subset_insert _ hT, ?_⟩
    have hs' : (insert a T).sum id = a + T.sum id := sum_insert (fun hx => ha (hT hx))
    rw [hs']; omega

theorem free_crop {c lo hi c' lo' hi' shift w mask : ℕ} {P : Finset ℕ} {F : ℕ}
    (h : FreeSoundAt c lo hi P F) (hsh : c' + shift = c) (hlo' : lo' ≤ lo) (hhi' : hi' ≤ hi)
    (hlo_c : lo' ≤ c') (hw : c' + hi' < w) (hm : mask = maskPow w) :
    FreeSoundAt c' lo' hi' P (Nat.land (Nat.shiftRight F shift) mask) := by
  subst hm
  intro n h1 h2 hb
  have hmask : (2^w - 1).testBit n = true := by
    rw [Nat.testBit_two_pow_sub_one]; simp; omega
  have hbit : (Nat.land (Nat.shiftRight F shift) (maskPow w)).testBit n =
      F.testBit (shift + n) := by
    change ((F >>> shift) &&& (2^w - 1)).testBit n = _
    rw [Nat.testBit_and, Nat.testBit_shiftRight, hmask, Bool.and_true]
  rw [hbit] at hb
  obtain ⟨S, hS, T, hT, he⟩ := h (shift + n) (by omega) (by omega) hb
  exact ⟨S, hS, T, hT, by omega⟩

theorem opts_bit_at {c lo hi F x : ℕ} (h1 : lo ≤ x) (h2 : x < hi)
    (hf : F.testBit (c + x) = true) :
    (Nat.land (Nat.shiftRight F c) (Nat.sub (Nat.pow 2 hi) (Nat.pow 2 lo))).testBit x = true := by
  change ((F >>> c) &&& (2^hi - 2^lo)).testBit x = true
  have e2 : 2^hi - 2^lo = 2^lo * (2^(hi - lo) - 1) := by
    rw [Nat.mul_sub, mul_one, ← pow_add]; congr 2; omega
  rw [e2, Nat.testBit_and, Nat.testBit_shiftRight, hf, Nat.testBit_two_pow_mul]
  simp only [Nat.testBit_two_pow_sub_one, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem free_allowed_at {A P : Finset ℕ} {N c lo hi F x : ℕ}
    (h : Erdos1.IsSumDistinctSet A N) (hP : P ⊆ A) (hF : FreeSoundAt c lo hi P F)
    (hxP : x ∉ P) (hxA : x ∈ A) (hxhi : x ≤ hi) :
    F.testBit (c + x) = true := by
  by_contra hb
  obtain ⟨S, hS, T, hT, he⟩ := hF (c + x) (by omega) (by omega) (by simpa using hb)
  have hT' : insert x T ⊆ A := insert_subset_iff.mpr ⟨hxA, hT.trans hP⟩
  have hSum : S.sum id = (insert x T).sum id := by
    have hs' : (insert x T).sum id = x + T.sum id := sum_insert (fun hx => hxP (hT hx))
    rw [hs']; omega
  have eqST := congrArg Subtype.val (@h.2 ⟨S, mem_powerset.mpr (hS.trans hP)⟩
    ⟨insert x T, mem_powerset.mpr hT'⟩ hSum)
  change S = insert x T at eqST
  exact hxP (hS (eqST.symm ▸ mem_insert_self x T))

def Ctx (A : Finset ℕ) (N M : ℕ) (bd : ℕ → ℕ) : Prop :=
  Erdos1.IsSumDistinctSet A N ∧ A.card = 9 ∧ N ≤ 160 ∧ M < N ∧
    ∀ (B : Finset ℕ), B ⊆ (A.erase N).erase M → ∀ hne : B.Nonempty, B.card ≤ 7 → bd B.card ≤ B.max' hne

def St (A : Finset ℕ) (N M j hi F : ℕ) : Prop :=
  ∃ B P : Finset ℕ, B.card = j ∧ P.card = 9 - j ∧ B ⊆ (A.erase N).erase M ∧ P ⊆ A ∧ Disjoint B P ∧
    FreeSoundAt 1450 (1450 - (9 - j) * 160) (1450 - (9 - j) * 160) P F ∧
    hi ≤ 160 ∧ ∀ x ∈ B, x < hi

theorem st_step {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) {j hi F : ℕ}
    (hj : j + 1 ≤ 7) (h : St A N M (j + 1) hi F) :
    ∃ a, bd (j + 1) ≤ a ∧ a < hi ∧ F.testBit (1450 + a) = true ∧
      St A N M j a (fcommon F (Nat.pow 2 a)) := by
  obtain ⟨B, P, hcard, hPcard, hBA, hPA, hdis, hF, hhi160, hlt⟩ := h
  have hne : B.Nonempty := card_pos.mp (by omega)
  let a := B.max' hne
  have haB : a ∈ B := max'_mem B hne
  have haP : a ∉ P := disjoint_left.mp hdis haB
  have haA : a ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA haB))
  have halt : a < hi := hlt a haB
  have habd : bd (j + 1) ≤ a := by
    have := c.2.2.2.2 B hBA hne (by omega); rwa [hcard] at this
  have hbit : F.testBit (1450 + a) = true :=
    free_allowed_at c.1 hPA hF haP haA (by omega)
  have hF' : FreeSoundAt 1450 (1450 - (9 - j) * 160) (1450 - (9 - j) * 160) (insert a P) (fcommon F (2^a)) := by
    have h0 := free_insert_at hF haP (by omega) (by omega) (by omega)
    intro n h1 h2 hb
    exact h0 n (by omega) (by omega) hb
  refine ⟨a, habd, halt, hbit, B.erase a, insert a P, ?_, ?_, (erase_subset _ _).trans hBA,
    insert_subset_iff.mpr ⟨haA, hPA⟩, ?_, hF', by omega, ?_⟩
  · rw [card_erase_of_mem haB, hcard]; rfl
  · rw [card_insert_of_notMem haP, hPcard]; omega
  · refine disjoint_left.mpr fun x hx hp => (mem_insert.mp hp).elim (mem_erase.mp hx).1
      (disjoint_left.mp hdis (mem_of_mem_erase hx))
  · intro x hx; exact lt_of_le_of_ne (le_max' B x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

theorem k2V9_mono (l1 cand2 W2 : ℕ) : k2V9 l1 cand2 W2 true = true := by
  unfold k2V9
  exact pickK_true (fun q => by cases Nat.land (Nat.shiftRight (fcommon W2 q) 160) (Nat.sub q l1) <;> rfl) _ _

theorem k2V9_complete {A B P : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    {hi W2 cand2 : ℕ} (hhi : hi ≤ 160) (hcard : B.card = 2)
    (hBA : B ⊆ (A.erase N).erase M) (hPA : P ⊆ A) (hdis : Disjoint B P)
    (hF : FreeSoundAt 160 160 320 P W2) (hlt : ∀ x ∈ B, x < hi)
    (hne : B.Nonempty) (hcand : cand2.testBit (B.max' hne) = true) (k : Bool) :
    k2V9 (Nat.pow 2 (bd 1)) cand2 W2 k = true := by
  let a2 := B.max' hne
  have ha2B : a2 ∈ B := max'_mem B hne
  have ha2P : a2 ∉ P := disjoint_left.mp hdis ha2B
  have ha2A : a2 ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA ha2B))
  have ha2lt : a2 < hi := hlt a2 ha2B
  let B1 := B.erase a2
  have hB1card : B1.card = 1 := by rw [card_erase_of_mem ha2B, hcard]
  have hB1ne : B1.Nonempty := card_pos.mp (by omega)
  let a1 := B1.max' hB1ne
  have ha1B1 : a1 ∈ B1 := max'_mem B1 hB1ne
  have ha1B : a1 ∈ B := mem_of_mem_erase ha1B1
  have ha1lt : a1 < a2 := lt_of_le_of_ne (le_max' B a1 ha1B) (mem_erase.mp ha1B1).1
  have ha1bd : bd 1 ≤ a1 := by
    have := c.2.2.2.2 B1 ((erase_subset _ _).trans hBA) hB1ne (by omega); rwa [hB1card] at this
  have ha1P' : a1 ∉ insert a2 P := by
    intro hm; rcases mem_insert.mp hm with h | hp
    · omega
    · exact disjoint_left.mp hdis ha1B hp
  have ha1A : a1 ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA ha1B))
  have hF' : FreeSoundAt 160 (160 - a2) (320 - a2) (insert a2 P) (fcommon W2 (2^a2)) :=
    free_insert_at hF ha2P (by omega) (by omega) (by omega)
  have hbit : (fcommon W2 (2^a2)).testBit (160 + a1) = true :=
    free_allowed_at c.1 (insert_subset_iff.mpr ⟨ha2A, hPA⟩) hF' ha1P' ha1A (by omega)
  have hopts : (Nat.land (Nat.shiftRight (fcommon W2 (Nat.pow 2 a2)) 160) (Nat.sub (Nat.pow 2 a2) (Nat.pow 2 (bd 1)))).testBit a1 = true :=
    opts_bit_at ha1bd ha1lt hbit
  unfold k2V9
  refine pickK_complete (fun q => by cases Nat.land (Nat.shiftRight (fcommon W2 q) 160) (Nat.sub q (Nat.pow 2 (bd 1))) <;> rfl) ?_ _ _ _ hcand
  intro k'
  cases he : Nat.land (Nat.shiftRight (fcommon W2 (Nat.pow 2 a2)) 160) (Nat.sub (Nat.pow 2 a2) (Nat.pow 2 (bd 1))) with
  | zero => rw [he] at hopts; simp at hopts
  | succ m => rfl

theorem k3V9_mono (l1 l2 l3 p W3 : ℕ) : k3V9 l1 l2 l3 p W3 true = true := by
  unfold k3V9
  let U3 := Nat.land (Nat.shiftRight W3 160) MASK482
  let b1 := Nat.land (Nat.shiftRight U3 160) (Nat.sub p l1)
  change Nat.rec (motive := fun _ => Bool) true (fun m1 _ =>
    Nat.rec (motive := fun _ => Bool) true (fun m2 _ =>
      pickK (fun q3 k' =>
        let ok1 := Nat.land (Nat.shiftRight (fcommon U3 q3) 160) (Nat.sub q3 l1)
        Nat.rec (motive := fun _ => Bool) k' (fun mo _ =>
          Nat.rec (motive := fun _ => Bool) k'
            (fun _ _ => k2V9 l1 (Nat.land (Nat.land ok1 mo) (Nat.sub q3 l2)) (Nat.land (Nat.shiftRight (fcommon W3 q3) 160) MASK482) k')
            (Nat.land (Nat.land ok1 mo) (Nat.sub q3 l2))) ok1)
        160 (Nat.land (Nat.land (Nat.land b1 m1) m2) (Nat.sub p l3)) true)
      (Nat.land b1 m1)) b1 = true
  cases hb1 : b1 with
  | zero => rfl
  | succ m1 =>
    dsimp only
    cases hb2 : Nat.land (m1 + 1) m1 with
    | zero => rfl
    | succ m2 =>
      dsimp only
      refine pickK_true (fun q3 => ?_) _ _
      cases hok1 : Nat.land (Nat.shiftRight (fcommon U3 q3) 160) (Nat.sub q3 l1) with
      | zero => rfl
      | succ mo =>
        dsimp only
        cases hcand2 : Nat.land (Nat.land (mo + 1) mo) (Nat.sub q3 l2) with
        | zero => rfl
        | succ mc => exact k2V9_mono _ _ _

theorem k3V9_complete {A B P : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    {hi W3 : ℕ} (hhi : hi ≤ 160) (hcard : B.card = 3)
    (hBA : B ⊆ (A.erase N).erase M) (hPA : P ⊆ A) (hdis : Disjoint B P)
    (hF : FreeSoundAt 320 320 480 P W3) (hlt : ∀ x ∈ B, x < hi) (k : Bool) :
    k3V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 hi) W3 k = true := by
  have hne : B.Nonempty := card_pos.mp (by omega)
  let a3 := B.max' hne
  have ha3B : a3 ∈ B := max'_mem B hne
  have ha3P : a3 ∉ P := disjoint_left.mp hdis ha3B
  have ha3A : a3 ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA ha3B))
  have ha3lt : a3 < hi := hlt a3 ha3B
  have ha3bd : bd 3 ≤ a3 := by
    have := c.2.2.2.2 B hBA hne (by omega); rwa [hcard] at this
  let B2 := B.erase a3
  have hB2card : B2.card = 2 := by rw [card_erase_of_mem ha3B, hcard]
  have hB2ne : B2.Nonempty := card_pos.mp (by omega)
  let a2 := B2.max' hB2ne
  have ha2B2 : a2 ∈ B2 := max'_mem B2 hB2ne
  have ha2B : a2 ∈ B := mem_of_mem_erase ha2B2
  have ha2lt : a2 < a3 := lt_of_le_of_ne (le_max' B a2 ha2B) (mem_erase.mp ha2B2).1
  have ha2bd : bd 2 ≤ a2 := by
    have := c.2.2.2.2 B2 ((erase_subset _ _).trans hBA) hB2ne (by omega); rwa [hB2card] at this
  let B1 := B2.erase a2
  have hB1card : B1.card = 1 := by rw [card_erase_of_mem ha2B2, hB2card]
  have hB1ne : B1.Nonempty := card_pos.mp (by omega)
  let a1 := B1.max' hB1ne
  have ha1B1 : a1 ∈ B1 := max'_mem B1 hB1ne
  have ha1B2 : a1 ∈ B2 := mem_of_mem_erase ha1B1
  have ha1B : a1 ∈ B := mem_of_mem_erase ha1B2
  have ha1lt : a1 < a2 := lt_of_le_of_ne (le_max' B2 a1 ha1B2) (mem_erase.mp ha1B1).1
  have ha1bd : bd 1 ≤ a1 := by
    have := c.2.2.2.2 B1 ((erase_subset _ _).trans ((erase_subset _ _).trans hBA)) hB1ne (by omega)
    rwa [hB1card] at this
  let U3 := Nat.land (Nat.shiftRight W3 160) MASK482
  have hU3 : FreeSoundAt 160 160 320 P U3 :=
    free_crop hF (by omega) (by omega) (by omega) (by omega) (by omega) MASK482_eq
  have hb1_a1 : (Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1)))).testBit a1 = true :=
    opts_bit_at ha1bd (by omega) (free_allowed_at c.1 hPA hU3 (disjoint_left.mp hdis ha1B) (mem_of_mem_erase (mem_of_mem_erase (hBA ha1B))) (by omega))
  have hb1_a2 : (Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1)))).testBit a2 = true :=
    opts_bit_at (by omega) (by omega) (free_allowed_at c.1 hPA hU3 (disjoint_left.mp hdis ha2B) (mem_of_mem_erase (mem_of_mem_erase (hBA ha2B))) (by omega))
  have hb1_a3 : (Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1)))).testBit a3 = true :=
    opts_bit_at (by omega) ha3lt (free_allowed_at c.1 hPA hU3 ha3P ha3A (by omega))
  unfold k3V9; dsimp only
  change Nat.rec (motive := fun _ => Bool) k _ (Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1)))) = true
  cases hb1eq : Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1))) with
  | zero => rw [hb1eq] at hb1_a1; simp at hb1_a1
  | succ m1 =>
    dsimp only
    rw [hb1eq] at hb1_a1 hb1_a2 hb1_a3
    have hb2_a2 : (Nat.land (m1 + 1) m1).testBit a2 = true := clear_lsb_gt m1 a1 a2 ha1lt hb1_a1 hb1_a2
    have hb2_a3 : (Nat.land (m1 + 1) m1).testBit a3 = true := clear_lsb_gt m1 a1 a3 (by omega) hb1_a1 hb1_a3
    cases hb2eq : Nat.land (m1 + 1) m1 with
    | zero => rw [hb2eq] at hb2_a2; simp at hb2_a2
    | succ m2 =>
      dsimp only
      rw [hb2eq] at hb2_a2 hb2_a3
      have hb3_a3 : ((m2 + 1) &&& m2).testBit a3 = true := clear_lsb_gt m2 a2 a3 ha2lt hb2_a2 hb2_a3
      have hmask3 : (2^hi - 2^(bd 3)).testBit a3 = true := by
        have e2 : 2^hi - 2^(bd 3) = 2^(bd 3) * (2^(hi - bd 3) - 1) := by
          rw [Nat.mul_sub, mul_one, ← pow_add]; congr 2; omega
        rw [e2, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]; simp; omega
      have hcand3 : (Nat.land (Nat.land (m2 + 1) m2) (Nat.sub (2^hi) (2^(bd 3)))).testBit a3 = true := by
        change (((m2 + 1) &&& m2) &&& (2^hi - 2^(bd 3))).testBit a3 = true
        rw [Nat.testBit_and, hb3_a3, hmask3]; rfl
      refine pickK_complete (fun q3 => ?_) ?_ _ _ _ hcand3
      · cases hok1 : Nat.land (Nat.shiftRight (fcommon U3 q3) 160) (Nat.sub q3 (Nat.pow 2 (bd 1))) with
        | zero => rfl
        | succ mo =>
          dsimp only
          cases hcand2 : Nat.land (Nat.land (mo + 1) mo) (Nat.sub q3 (Nat.pow 2 (bd 2))) with
          | zero => rfl
          | succ _ => exact k2V9_mono _ _ _
      · intro k'
        have hU3' : FreeSoundAt 160 (160 - a3) (320 - a3) (insert a3 P) (fcommon U3 (2^a3)) :=
          free_insert_at hU3 ha3P (by omega) (by omega) (by omega)
        have hPA' : insert a3 P ⊆ A := insert_subset_iff.mpr ⟨ha3A, hPA⟩
        have hok1_a1 : (Nat.land (Nat.shiftRight (fcommon U3 (2^a3)) 160) (Nat.sub (2^a3) (2^(bd 1)))).testBit a1 = true :=
          opts_bit_at ha1bd (by omega) (free_allowed_at c.1 hPA' hU3' (by intro hm; rcases mem_insert.mp hm with h | hp; omega; exact disjoint_left.mp hdis ha1B hp) (mem_of_mem_erase (mem_of_mem_erase (hBA ha1B))) (by omega))
        have hok1_a2 : (Nat.land (Nat.shiftRight (fcommon U3 (2^a3)) 160) (Nat.sub (2^a3) (2^(bd 1)))).testBit a2 = true :=
          opts_bit_at (by omega) ha2lt (free_allowed_at c.1 hPA' hU3' (by intro hm; rcases mem_insert.mp hm with h | hp; omega; exact disjoint_left.mp hdis ha2B hp) (mem_of_mem_erase (mem_of_mem_erase (hBA ha2B))) (by omega))
        cases hok1eq : Nat.land (Nat.shiftRight (fcommon U3 (2^a3)) 160) (Nat.sub (2^a3) (2^(bd 1))) with
        | zero => rw [hok1eq] at hok1_a1; simp at hok1_a1
        | succ mo =>
          dsimp only
          rw [hok1eq] at hok1_a1 hok1_a2
          have hok2_a2 : ((mo + 1) &&& mo).testBit a2 = true := clear_lsb_gt mo a1 a2 ha1lt hok1_a1 hok1_a2
          have hmask2 : (2^a3 - 2^(bd 2)).testBit a2 = true := by
            have e2 : 2^a3 - 2^(bd 2) = 2^(bd 2) * (2^(a3 - bd 2) - 1) := by
              rw [Nat.mul_sub, mul_one, ← pow_add]; congr 2; omega
            rw [e2, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]; simp; omega
          have hcand2_a2 : (Nat.land (Nat.land (mo + 1) mo) (Nat.sub (2^a3) (2^(bd 2)))).testBit a2 = true := by
            change (((mo + 1) &&& mo) &&& (2^a3 - 2^(bd 2))).testBit a2 = true
            rw [Nat.testBit_and, hok2_a2, hmask2]; rfl
          cases hcand2eq : Nat.land (Nat.land (mo + 1) mo) (Nat.sub (2^a3) (2^(bd 2))) with
          | zero => rw [hcand2eq] at hcand2_a2; simp at hcand2_a2
          | succ mc =>
            dsimp only
            rw [← hcand2eq]
            have hW3' : FreeSoundAt 320 (320 - a3) (480 - a3) (insert a3 P) (fcommon W3 (2^a3)) :=
              free_insert_at hF ha3P (by omega) (by omega) (by omega)
            have hW2 : FreeSoundAt 160 160 320 (insert a3 P) (Nat.land (Nat.shiftRight (fcommon W3 (2^a3)) 160) MASK482) :=
              free_crop hW3' (by omega) (by omega) (by omega) (by omega) (by omega) MASK482_eq
            refine k2V9_complete c (hi := a3) (by omega) hB2card ((erase_subset _ _).trans hBA) hPA' ?_ hW2 ?_ hB2ne hcand2_a2 k'
            · refine disjoint_left.mpr fun x hx hp => (mem_insert.mp hp).elim (mem_erase.mp hx).1
                (disjoint_left.mp hdis (mem_of_mem_erase hx))
            · intro x hx; exact lt_of_le_of_ne (le_max' B x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

def Complete (A : Finset ℕ) (N M j : ℕ) (nxt : Nat → Nat → Bool → Bool) : Prop :=
  ∀ hi F, St A N M j hi F → ∀ k, nxt (Nat.pow 2 hi) F k = true

def Mono (nxt : Nat → Nat → Bool → Bool) : Prop := ∀ p F, nxt p F true = true

theorem k4V9_mono (l1 l2 l3 l4 : ℕ) : Mono (k4V9 l1 l2 l3 l4) :=
  fun _ _ => pickK_true (fun _ => k3V9_mono _ _ _ _ _) _ _

theorem k4V9_complete {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) :
    Complete A N M 4 (k4V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4))) := by
  intro hi F h k
  obtain ⟨a, h1, h2, hf, B, P, hBcard, _, hBA, hPA, hdis, hF, ha160, hlt⟩ := st_step c (by decide) h
  unfold k4V9
  refine pickK_complete (fun _ => k3V9_mono _ _ _ _ _) ?_ _ _ _ (opts_bit_at h1 h2 hf)
  intro k'
  have hW3 : FreeSoundAt 320 320 480 P (Nat.land (Nat.shiftRight (fcommon F (2^a)) 1130) MASK802) :=
    free_crop hF (by omega) (by omega) (by omega) (by omega) (by omega) MASK802_eq
  exact k3V9_complete c ha160 hBcard hBA hPA hdis hW3 hlt k'

theorem level_mono {nxt : Nat → Nat → Bool → Bool} (hm : Mono nxt) (l : ℕ) :
    Mono (levelK nxt l) := fun _ F => pickK_true (fun q => hm q (fcommon F q)) _ _

theorem range_true {A : Finset ℕ} {N M j : ℕ} {nxt : Nat → Nat → Bool → Bool}
    (hc : Complete A N M j nxt) (hm : Mono nxt) {lo hi a F : ℕ} (h1 : lo ≤ a) (h2 : a < hi)
    (hf : F.testBit (1450 + a) = true) (hst : St A N M j a (fcommon F (Nat.pow 2 a))) (k : Bool) :
    levelK nxt (Nat.pow 2 lo) (Nat.pow 2 hi) F k = true :=
  pickK_complete (q := fun q k' => nxt q (fcommon F q) k') (fun q => hm q (fcommon F q))
    (fun k' => hc a _ hst k') _ _ _ (opts_bit_at h1 h2 hf)

theorem level_complete {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) {j : ℕ}
    (hj : j + 1 ≤ 7) {nxt : Nat → Nat → Bool → Bool} (hc : Complete A N M j nxt) (hm : Mono nxt) :
    Complete A N M (j + 1) (levelK nxt (Nat.pow 2 (bd (j + 1)))) := by
  intro hi F h k
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c hj h
  exact range_true hc hm h1 h2 hf hst k

theorem k5V9_mono (l1 l2 l3 l4 l5 : ℕ) : Mono (k5V9 l1 l2 l3 l4 l5) := level_mono (k4V9_mono _ _ _ _) l5
theorem k6V9_mono (l1 l2 l3 l4 l5 l6 : ℕ) : Mono (k6V9 l1 l2 l3 l4 l5 l6) := level_mono (k5V9_mono _ _ _ _ _) l6
theorem k7V9_mono (l1 l2 l3 l4 l5 l6 l7 : ℕ) : Mono (k7V9 l1 l2 l3 l4 l5 l6 l7) := level_mono (k6V9_mono _ _ _ _ _ _) l7

theorem k5V9_complete {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) :
    Complete A N M 5 (k5V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5))) :=
  level_complete c (by decide) (k4V9_complete c) (k4V9_mono _ _ _ _)

theorem k6V9_complete {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) :
    Complete A N M 6 (k6V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6))) :=
  level_complete c (by decide) (k5V9_complete c) (k5V9_mono _ _ _ _ _)

theorem k7V9_complete {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) :
    Complete A N M 7 (k7V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6)) (Nat.pow 2 (bd 7))) :=
  level_complete c (by decide) (k6V9_complete c) (k6V9_mono _ _ _ _ _ _)

theorem st_start_NM {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M) :
    St A N M 7 M (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 M)) := by
  have hN160 : N ≤ 160 := c.2.2.1
  have hMNlt : M < N := c.2.2.2.1
  let B := (A.erase N).erase M
  let P : Finset ℕ := insert M {N}
  have hMN : M ≠ N := (mem_erase.mp hMA).1
  have hMnot : M ∉ ({N} : Finset ℕ) := by simp [hMN]
  have hF1 : FreeSoundAt 1450 (1450 - N) (1450 - N) {N} (fcommon F0 (2^N)) := by
    simpa using free_insert_at free_empty (notMem_empty N) (by omega) (by omega) (by omega)
  have hF2 : FreeSoundAt 1450 (1450 - 2 * 160) (1450 - 2 * 160) P (fcommon (fcommon F0 (2^N)) (2^M)) := by
    have h0 := free_insert_at hF1 hMnot (by omega) (by omega) (by omega)
    intro n h1 h2 hb
    exact h0 n (by omega) (by omega) hb
  refine ⟨B, P, ?_, ?_, Subset.rfl, ?_, ?_, hF2, by omega, ?_⟩
  · rw [card_erase_of_mem hMA, card_erase_of_mem hNA, c.2.1]
  · rw [card_insert_of_notMem hMnot, card_singleton]
  · exact insert_subset_iff.mpr ⟨mem_of_mem_erase hMA, singleton_subset_iff.mpr hNA⟩
  · refine disjoint_left.mpr fun x hx hp => ?_
    rcases mem_insert.mp hp with rfl | hN
    · exact (mem_erase.mp hx).1 rfl
    · rw [mem_singleton] at hN; subst hN; exact (mem_erase.mp (mem_of_mem_erase hx)).1 rfl
  · intro x hx
    exact lt_of_le_of_ne (hMle x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

/-- Build Ctx A N M bd from verified exact8 table and per-r cuts for fixed (N, M)! -/
theorem mk_ctx {A : Finset ℕ} {N M : ℕ} {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bd : ℕ → ℕ}
    (h : Erdos1.IsSumDistinctSet A N) (hc : A.card = 9) (hN160 : N ≤ 160)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M) (hMN : M < N)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hex8 : ∀ r, 1 ≤ r → r ≤ 7 → ∀ m b, lookup (st r (8 - r)) m b ≤ envExact8 r m b)
    (hbd : ∀ r, 1 ≤ r → r ≤ 7 → bd r ≤ bellGap (N - M) (cut r) M (lookup (st r (8 - r)))) :
    Ctx A N M bd := by
  refine ⟨h, hc, hN160, hMN, ?_⟩
  intro B hB hne hB7
  have hr1 : 1 ≤ B.card := card_pos.mpr hne
  have h1 := hbd B.card hr1 hB7
  have h2 := bellGap_mono (N - M) (cut B.card) M (hex8 B.card hr1 hB7)
  have h3 := gap_bound_on_subset h hc hNA hMA hMle (by omega) hB hne rfl (hcut B.card hr1 hB7)
  exact h1.trans (h2.trans h3)

/-- Turn a search refutation for fixed N, M into a collision theorem for A! -/
theorem slice_refute {A : Finset ℕ} {N M : ℕ} {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bd : ℕ → ℕ}
    (hA : A ⊆ Icc 1 N) (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M)
    (hc : A.card = 9) (hN160 : N ≤ 160) (hMN : M < N)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hex8 : ∀ r, 1 ≤ r → r ≤ 7 → ∀ m b, lookup (st r (8 - r)) m b ≤ envExact8 r m b)
    (hbd : ∀ r, 1 ≤ r → r ≤ 7 → bd r ≤ bellGap (N - M) (cut r) M (lookup (st r (8 - r))))
    (hrej : Ctx A N M bd → ¬ St A N M 7 M (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 M))) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hsd : Erdos1.IsSumDistinctSet A N := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  have c := mk_ctx hsd hc hN160 hNA hMA hMle hMN hcut hex8 hbd
  exact hrej c (st_start_NM c hNA hMA hMle)

/-- General R-lemma for disposing of a range [lo, hi) at level j (j = 4, 5, 6)! -/
theorem R_range {A : Finset ℕ} {N M j : ℕ} {nxt : Nat → Nat → Bool → Bool}
    (hc : Complete A N M j nxt) (hm : Mono nxt) {lo hi a F : ℕ}
    (hch : levelK nxt (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450 + a) = true)
    (hst : St A N M j a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true hc hm h1 h2 hf hst false))

/-- General R-lemma for disposing of a range [lo, hi) at level 3 (inside k4V9)! -/
theorem R3_range {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) {lo hi a F : ℕ}
    (hch : k4V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450 + a) = true)
    (hst : St A N M 3 a (fcommon F (Nat.pow 2 a))) : False := by
  obtain ⟨B, P, hBcard, _, hBA, hPA, hdis, hF, ha160, hlt⟩ := hst
  have ht : k4V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 lo) (Nat.pow 2 hi) F false = true := by
    unfold k4V9
    refine pickK_complete (fun _ => k3V9_mono _ _ _ _ _) ?_ _ _ _ (opts_bit_at h1 h2 hf)
    intro k'
    have hW3 : FreeSoundAt 320 320 480 P (Nat.land (Nat.shiftRight (fcommon F (2^a)) 1130) MASK802) :=
      free_crop hF (by omega) (by omega) (by omega) (by omega) (by omega) MASK802_eq
    exact k3V9_complete c ha160 hBcard hBA hPA hdis hW3 hlt k'
  exact Bool.false_ne_true (hch.symm.trans ht)

theorem rowOK_lt {s : ℕ × ℕ × ℕ × ℕ} {f : ℕ → ℕ → ℕ} {m : ℕ} (hm : m < s.1) :
    rowOK s f m = true := by
  unfold rowOK stageRow
  rw [if_pos hm]; rfl

theorem every_lt_start (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) :
    every (rowOK s f) s.1 = true :=
  every_intro fun _ hi => rowOK_lt hi

theorem erase_le_pred {A : Finset ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N) :
    ∀ y ∈ A.erase N, y ≤ N - 1 := fun y hy => by
  have h1 := (mem_Icc.mp (hA (mem_of_mem_erase hy))).2
  have h2 := (mem_erase.mp hy).1
  omega

theorem by_max2 {A : Finset ℕ} {N lo hi : ℕ}
    (hA : A ⊆ Icc 1 N) (hNA : N ∈ A) (hc : A.card = 9)
    (hlo : lo ≤ bellExactMax8 178 N ∨ ∃ y ∈ A.erase N, lo ≤ y)
    (hhi : ∀ y ∈ A.erase N, y ≤ hi)
    (hcase : ∀ M, lo ≤ M → M < hi + 1 → M < N → M ∈ A.erase N → (∀ y ∈ A.erase N, y ≤ M) →
      ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hsd : Erdos1.IsSumDistinctSet A N := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  have hne : (A.erase N).Nonempty := card_pos.mp (by rw [card_erase_of_mem hNA, hc]; omega)
  let M := (A.erase N).max' hne
  have hMA : M ∈ A.erase N := max'_mem _ hne
  have hMle : ∀ y ∈ A.erase N, y ≤ M := fun y hy => le_max' _ y hy
  have hMN : M < N := lt_of_le_of_ne (mem_Icc.mp (hA (mem_of_mem_erase hMA))).2 (mem_erase.mp hMA).1
  have hMhi : M ≤ hi := hhi M hMA
  have hMlo : lo ≤ M := by
    rcases hlo with hbell | ⟨y, hy, hylo⟩
    · exact hbell.trans (bellExactMax8_sound hsd hc hNA hMle (by omega) 178 (by omega))
    · exact hylo.trans (hMle y hy)
  exact hno (hcase M hMlo (by omega) hMN hMA hMle)

theorem split_range {P : ℕ → Prop} {lo mid hi : ℕ}
    (h1 : ∀ a, lo ≤ a → a < mid → P a) (h2 : ∀ a, mid ≤ a → a < hi → P a) :
    ∀ a, lo ≤ a → a < hi → P a := fun a hlo hhi =>
  if h : a < mid then h1 a hlo h else h2 a (Nat.le_of_not_lt h) hhi

theorem single_M {P : ℕ → Prop} {k : ℕ} (hk : P k) :
    ∀ M, k ≤ M → M < k + 1 → P M := fun M h1 h2 => by
  have heq : M = k := Nat.le_antisymm (Nat.lt_succ_iff.mp h2) h1
  subst heq; exact hk

theorem empty_range {P : ℕ → Prop} {lo hi : ℕ} (h : hi ≤ lo) :
    ∀ a, lo ≤ a → a < hi → P a := fun _ h1 h2 => False.elim (by omega)

theorem R_range_all {A : Finset ℕ} {N M j : ℕ} {nxt : Nat → Nat → Bool → Bool}
    (hc : Complete A N M j nxt) (hm : Mono nxt) {lo hi F : ℕ}
    (hch : levelK nxt (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false) :
    ∀ a, lo ≤ a → a < hi → F.testBit (1450 + a) = true →
      St A N M j a (fcommon F (Nat.pow 2 a)) → False :=
  fun _ h1 h2 hf hst => R_range hc hm hch h1 h2 hf hst

theorem R3_range_all {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) {lo hi F : ℕ}
    (hch : k4V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false) :
    ∀ a, lo ≤ a → a < hi → F.testBit (1450 + a) = true →
      St A N M 3 a (fcommon F (Nat.pow 2 a)) → False :=
  fun _ h1 h2 hf hst => R3_range c hch h1 h2 hf hst

theorem single_step {A : Finset ℕ} {N M j k F : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    (hj : j + 1 ≤ 7)
    (hsub : ∀ a, bd (j + 1) ≤ a → a < k → (fcommon F (Nat.pow 2 k)).testBit (1450 + a) = true →
      St A N M j a (fcommon (fcommon F (Nat.pow 2 k)) (Nat.pow 2 a)) → False) :
    ∀ a, k ≤ a → a < k + 1 → F.testBit (1450 + a) = true →
      St A N M (j + 1) a (fcommon F (Nat.pow 2 a)) → False := by
  intro a h1 h2 _ hst
  have heq : a = k := Nat.le_antisymm (Nat.lt_succ_iff.mp h2) h1
  subst heq
  obtain ⟨b, hb1, hb2, hbf, hbst⟩ := st_step c hj hst
  exact hsub b hb1 hb2 hbf hbst

theorem start_range {A : Finset ℕ} {N M hi7 F : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    (hsub : ∀ a, bd 7 ≤ a → a < hi7 → F.testBit (1450 + a) = true →
      St A N M 6 a (fcommon F (Nat.pow 2 a)) → False) :
    ¬ St A N M 7 hi7 F := by
  intro hst
  obtain ⟨a, ha1, ha2, haf, hast⟩ := st_step c (by decide) hst
  exact hsub a ha1 ha2 haf hast

theorem st_start_NM_hi {A : Finset ℕ} {N M hi7 : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hhi : hi7 ≤ 160)
    (hBle : ∀ x ∈ (A.erase N).erase M, x < hi7) :
    St A N M 7 hi7 (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 M)) := by
  have hN160 : N ≤ 160 := c.2.2.1
  have hMNlt : M < N := c.2.2.2.1
  let B := (A.erase N).erase M
  let P : Finset ℕ := insert M {N}
  have hMN : M ≠ N := (mem_erase.mp hMA).1
  have hMnot : M ∉ ({N} : Finset ℕ) := by simp [hMN]
  have hF1 : FreeSoundAt 1450 (1450 - N) (1450 - N) {N} (fcommon F0 (2^N)) := by
    simpa using free_insert_at free_empty (notMem_empty N) (by omega) (by omega) (by omega)
  have hF2 : FreeSoundAt 1450 (1450 - 2 * 160) (1450 - 2 * 160) P (fcommon (fcommon F0 (2^N)) (2^M)) := by
    have h0 := free_insert_at hF1 hMnot (by omega) (by omega) (by omega)
    intro n h1 h2 hb
    exact h0 n (by omega) (by omega) hb
  refine ⟨B, P, ?_, ?_, Subset.rfl, ?_, ?_, hF2, hhi, hBle⟩
  · rw [card_erase_of_mem hMA, card_erase_of_mem hNA, c.2.1]
  · rw [card_insert_of_notMem hMnot, card_singleton]
  · exact insert_subset_iff.mpr ⟨mem_of_mem_erase hMA, singleton_subset_iff.mpr hNA⟩
  · refine disjoint_left.mpr fun x hx hp => ?_
    rcases mem_insert.mp hp with rfl | hN
    · exact (mem_erase.mp hx).1 rfl
    · rw [mem_singleton] at hN; subst hN; exact (mem_erase.mp (mem_of_mem_erase hx)).1 rfl

theorem slice_refute_hi {A : Finset ℕ} {N M hi7 : ℕ} {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bd : ℕ → ℕ}
    (hA : A ⊆ Icc 1 N) (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M)
    (hc : A.card = 9) (hN160 : N ≤ 160) (hMN : M < N) (hhi7 : hi7 ≤ 160)
    (hBle : ∀ x ∈ (A.erase N).erase M, x < hi7)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hex8 : ∀ r, 1 ≤ r → r ≤ 7 → ∀ m b, lookup (st r (8 - r)) m b ≤ envExact8 r m b)
    (hbd : ∀ r, 1 ≤ r → r ≤ 7 → bd r ≤ bellGap (N - M) (cut r) M (lookup (st r (8 - r))))
    (hrej : Ctx A N M bd → ¬ St A N M 7 hi7 (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 M))) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hsd : Erdos1.IsSumDistinctSet A N := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  have c := mk_ctx hsd hc hN160 hNA hMA hMle hMN hcut hex8 hbd
  exact hrej c (st_start_NM_hi c hNA hMA hhi7 hBle)

theorem start_range_lo {A : Finset ℕ} {N M lo7 hi7 F : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hlo : ∃ y ∈ (A.erase N).erase M, lo7 ≤ y)
    (hsub : ∀ a, max lo7 (bd 7) ≤ a → a < hi7 → F.testBit (1450 + a) = true →
      St A N M 6 a (fcommon F (Nat.pow 2 a)) → False) :
    ¬ St A N M 7 hi7 F := by
  intro h
  obtain ⟨B, P, hcard, hPcard, hBA, hPA, hdis, hF, hhi160, hlt⟩ := h
  have hBcard : ((A.erase N).erase M).card = 7 := by
    rw [card_erase_of_mem hMA, card_erase_of_mem hNA, c.2.1]
  have hBeq : B = (A.erase N).erase M := eq_of_subset_of_card_le hBA (by omega)
  obtain ⟨y, hy, hylo⟩ := hlo
  have hne : B.Nonempty := card_pos.mp (by omega)
  let a := B.max' hne
  have haB : a ∈ B := max'_mem B hne
  have haP : a ∉ P := disjoint_left.mp hdis haB
  have haA : a ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA haB))
  have halt : a < hi7 := hlt a haB
  have halo : lo7 ≤ a := hylo.trans (le_max' B y (hBeq ▸ hy))
  have habd : bd 7 ≤ a := by
    have := c.2.2.2.2 B hBA hne (by omega); rwa [hcard] at this
  have hbit : F.testBit (1450 + a) = true :=
    free_allowed_at c.1 hPA hF haP haA (by omega)
  have hF' : FreeSoundAt 1450 (1450 - 3 * 160) (1450 - 3 * 160) (insert a P) (fcommon F (2^a)) := by
    have h0 := free_insert_at hF haP (by omega) (by omega) (by omega)
    intro n h1 h2 hb; exact h0 n (by omega) (by omega) hb
  refine hsub a (max_le halo habd) halt hbit ⟨B.erase a, insert a P, ?_, ?_, (erase_subset _ _).trans hBA,
    insert_subset_iff.mpr ⟨haA, hPA⟩, ?_, hF', by omega, ?_⟩
  · rw [card_erase_of_mem haB, hcard]
  · rw [card_insert_of_notMem haP, hPcard]
  · refine disjoint_left.mpr fun x hx hp => (mem_insert.mp hp).elim (mem_erase.mp hx).1
      (disjoint_left.mp hdis (mem_of_mem_erase hx))
  · intro x hx; exact lt_of_le_of_ne (le_max' B x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

end OMA.SumDistinct9Fast

namespace OMA.SumDistinct9Fast
open Finset

-- ==================== CERTIFIED DOUBLE-EXACT TABLES ====================

def st_1_1 : ℕ × ℕ × ℕ × ℕ := (1, 2, 1208, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019502)

def st_1_2 : ℕ × ℕ × ℕ × ℕ := (1, 2, 1208, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019503)

def st_1_3 : ℕ × ℕ × ℕ × ℕ := (1, 2, 1208, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019504)

def st_1_4 : ℕ × ℕ × ℕ × ℕ := (1, 2, 1208, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019505)

def st_1_5 : ℕ × ℕ × ℕ × ℕ := (1, 2, 1208, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019506)

def st_1_6 : ℕ × ℕ × ℕ × ℕ := (1, 2, 32, 0x101029a)

def st_1_7 : ℕ × ℕ × ℕ × ℕ := (1, 2, 32, 0x101029b)

def st_2_1 : ℕ × ℕ × ℕ × ℕ := (1, 8, 88, 0x10101010401000000020202020202060200000202020202020207030000000000000000030103000000010101010101060400020202020202020208040202020202020202020903)

def st_2_2 : ℕ × ℕ × ℕ × ℕ := (1, 16, 88, 0x10101030100000000000001020203020000000000000202020303000000000000000000000000000000000101010404040000000001010202020505000000000000020203030600000000000000030402060000000001010101040507000002020202020204070702020202020202020509060000000000000000030107000000010101010101060700020102020202020208060202020202020202020904)

def st_2_3 : ℕ × ℕ × ℕ × ℕ := (1, 32, 96, 0x1010100000000000000000002010200000000000000000002010300000000000000000000000000000000000000000001010500000000000000000205020500000000000000000203020600000000000000000004010700000000000001010104040800000000000102020206050800000000000002020306040900000000000000000303020a00000000000000010306030a00000000000000020204030b00000000000002010202040b00000000000000000409020a00000000000001010407040b00000000000002020205040c00000000000202030303050c00000000000000030303030d00000000000001010304040d00000000000102020506050c00000000000001020306040d00000000000000030306030d00000001010101030406070c020202020202030404070a0a00020201020202020203090b00000000000000000003010b00000000010101010101060a000000000202020202020608000000010202020202020705)

def st_2_4 : ℕ × ℕ × ℕ × ℕ := (1, 58, 104, 0x201060000000000000000000004010700000000000000000001050208000000000000000000020502090000000000000000000203020a0000000000000000000407020a0000000000000000000407020b0000000000000000000104020c0000000000000000000205020d0000000000000000020307030d0000000000000000000306020e0000000000000000000001010f0000000000000000000002010f0000000000000000000000000000000000000000000001050210000000000000000205080c040f000000000000000203070a0410000000000000000003070a031100000000000000000103070312000000000000000001030503120000000000000000000106021300000000000000000002040214000000000000000001040703140000000000000000000206021500000000000000000205090315000000000000000407080c0414000000000000010405070c051500000000000202020505090616000000000002030303070c0616000000000000030303050905170000000000000003030507041700000000000001030506070516000000000000000003050503170000000000000003030305041700000000000000030306060416000000000003040405070c0614000000000000000103050a04150000000000000000000407021600000000000000010305070416000000000000000002040503170000000000000003030305041700000000000003030304040516000000000000000000030302170000000000000000000303021700000000000000000003040216000000000000030303050805140000000000000003030408041500000000000000000305080315000000000000010205050805140000000000030303050508061201010101030404050506090b0f00020000000202030304040a10000000000000000002020303100000000000000000000003010f0000000000000000000101020d0000000000000000000102020a00000000000000020202020406)

def st_2_5 : ℕ × ℕ × ℕ × ℕ := (8, 90, 64, 0x2011d000000000207021e00000005090c031e00000205080c041f000203070a07051f0000000001030222000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d140228000000000d140229000000080d11032a0000080a0e0c042a000407080c11052b0305070a0a0e062b000204050808052d00000000030302310000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070a021c000005050504041b000000030301031d)

def st_2_6 : ℕ × ℕ × ℕ × ℕ := (45, 130, 48, 0x1414024814141414044810141414044a0c0d1114044c070a0b0f044e0205050804500000030302520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011111403480c0f0f12044905090a0d044b00030708034d00000004014f)

def st_3_1 : ℕ × ℕ × ℕ × ℕ := (1, 16, 144, 0x1010201000000000000000000000000000102020302000000000000000000000000010203030403000000000000000000000000020203030404000000000000000000000002030404040504000000000000000000000204040404050605000000000000000000030303030303050706000000000000000000000000000004060206000000000000010101010101010101040a07000000000000010101010102020202050a07020202020202020202030303030306061006000000000000000000010102030303030707000000000000000000020203030404040707000000000000000002030404040404040806000000000001030303030303030303030b04)

def st_3_2 : ℕ × ℕ × ℕ × ℕ := (1, 32, 144, 0x1010100000000000000000000000000000202020200000000000000000000000000020303030300000000000000000000000002020203040400000000000000000000000001020404040500000000000000000000000104040405050500000000000000000000000101030306050600000000000000000000000000000006010700000000000000000000000000000105020800000000000000000000000001010208040800000000000000000000000000030306030900000000000000000000000000010404030a00000000000000000000000000030306030a00000000000000000000000000020305030b00000000000000000000000003030507040b00000000000000000000020405050a0a060a00000000000000000000010204050707060b00000000000000000001020205050708070c00000000000000000002030306060809070c00000000000000000002020203030709070d00000000000000000002030404040709070d0000000000000002040404040404080a090c00000000000000030303030303030507090d00000000000000000000000000040406030d000000000100000000010101010405070c0c000000010000000102020202050506080d0a02010000000000000103020202020506100b00000000000000000001010203030303070b00000000000000000002020303040404070a000000000000000002030404040404040808000000000001030303030303030303030b05)

def st_3_3 : ℕ × ℕ × ℕ × ℕ := (1, 62, 112, 0x101030000000000000000000000020104000000000000000000000204020500000000000000000000020402060000000000000000000303060306000000000000000000000006010700000000000000000000010702080000000000000000000001060209000000000000000000000203020a000000000000000000000305020a000000000000000000000106020b000000000000000000000104020c000000000000000000000004010d000000000000000000000307020d000000000000000000000407020e000000000000000000000406020f000000000000000000010609030f000000000000000000000607021000000000000000000005070c0310000000000000010406090c0f060f000000000000000305090b0c05100000000000000000050a0a0d041100000000000000010507070d0512000000000000050507080c0f061200000000000303060608090f071300000000020202030307090d081400000000010203040407090c081400000000000104040404040a071500000000000000010303070c05150000000000000000060a0c0f041400000000000000010506090b051500000000000000010205050a051600000000000000020203070b051600000000000000010202050805170000000000000001050305070517000000000000000105050a0c05160000000000000000050506070417000000000000000202050508051700000000000002030506070a06160000000005030506090a0d110814000000000201050507090b0f081500000000000005050508090b061600000000000201050708090a071600000000000005030606090b0617000000000005030506070b0c071700000000000505060a0a0c0d0716000000000000050607070a0d0617000000000005050606070b0d0717000000020205050608080b0d0916010101020307070808080b0d0c140000020304040407070708090a150000020404030304040506070a150003020201010102020406060b140000000000000203030506080612000000000104030405060809080f00000000000000000404050604100000000000000000020204040410000000000000000001010203040f000000000000000001020304040d000000000002020402040404070a000000000000000001030302040a)

def st_3_4 : ℕ × ℕ × ℕ × ℕ := (11, 100, 80, 0x60e10031500000000060b0f11041600000001070b0c120517000000050a0a0d1305180000000505070d12051900010406070c0a0a0719000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000141c0228000000000000161c0229000000000010161a032a0000000010141615042a0000000b0e100f13052b00000b0b0e0f1418062b060a090b0d111416082b0000000607070a0c052f000000000503050504320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e11022100000a0c0c0c0f09061e000008090b0b0903061f0000040506080803062100000002020402030523)

def st_3_5 : ℕ × ℕ × ℕ × ℕ := (57, 150, 48, 0x2601422326262604411d2326260443171b212604451515171d04470e101315044906090d0f044b00010408034d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026014d1e222526044c17191d20044e111316180450090f1111045200050b0f0354000003090256000000030158)

def st_4_1 : ℕ × ℕ × ℕ × ℕ := (1, 32, 200, 0x10101000000000000000000000000000000000000000000010202020000000000000000000000000000000000000000000103020300000000000000000000000000000000000000000104040304000000000000000000000000000000000000000004040403050000000000000000000000000000000000020203040505060500000000000000000000000000000000000102020606060606000000000000000000000000000000000000030606060705070000000000000000000000000000000000010505050707060800000000000000000000000000000000030305070708080708000000000000000000000000000000010204050606080908090000000000000000000000000000000003040506070709070a000000000000000000000000000000030305060708080a080a0000000000000000000000000000000102040506070909080b0000000000000000000000000000000003040406070a09070b000000000000000000000000000000000005070a09090a060a000000000000000000000000000000010101060909090a080b0000000000000000000000000000000102020207090909080c000000000000000000000000000000020203030809090a080c000000000000000000000000000000010303040408080a080d000000000000000000000000000000010304040404090b080d00000000000000000000000000000303040505050a0c0c090c0000000000000000000000000000010203050606060a0a090d000000000000000000000000000000020406060606060b080d0000000000000000000000020202050705070707070b0b0c0c000000000000000000030303070707070707070709090a0e0a00000000000000000000020305060606060606060606060d0b00000000000000000305050707070707070707070707070f0b0000000404040404040405050506060505050505050507140a0000020404040405050404040404040405060404040606150802020404040202020202020202020304020304040404041705)

def st_4_2 : ℕ × ℕ × ℕ × ℕ := (1, 58, 184, 0x3060206000000000000000000000000000000000000010607030700000000000000000000000000000000000002060803080000000000000000000000000000000000000607080309000000000000000000000000000000000004060609040a00000000000000000000000000000003040607090a060a000000000000000000000000000000000505060709050b000000000000000000000000000000010205060709060c00000000000000000000000000000000030204060a050d000000000000000000000000000000000000070b0d030d00000000000000000000000000000000000006080c030e00000000000000000000000000000000000102090d040f000000000000000000000000000000000002080d0d040f000000000000000000000000000000000003040c0d04100000000000000000000000000000000003040a0d0d051000000000000000000000000000000004060d0d0d0f060f00000000000000000000000000000004060c0d0d0f06100000000000000000000000000000000406080d0d0e0611000000000000000000000000000000000607080d0e05120000000000000000000000000000000107080d0d1006120000000000000000000000000000000000040809100413000000000000000000000000000000000004070a0f04140000000000000000000000000000000005060b0b1205140000000000000000000000000000000005060b0c11051500000000000000000000000000000000060c0c0d130515000000000000000000000000000003090b0d0f12140714000000000000000000000000000304090b0c0d10120815000000000000000000000000000005070a0d0d0e0e07160000000000000000000000000505070a0c0c0e0f1409160000000000000000000000040507080b0c0d0d0f100a1700000000000000000004040404090b0b0d0d0e0f100c170000000000000202020205050a0b0c0c0e0e0f11110f16000000000000000002020605060a0a0b0d0d0e0f100d1700000000000000000306060606060b0a0b0e0d0e100d170000000000000005040304070407070b0b0c0f0f110e1600000000010203050404050708080a0d0d0d1010121114000000000000000003050406050606090c0b0e0d100d1500000000000000000005030505040706090c0d0d0f0c1600000000000000000000030505040608090c0c0e0e0b160000000000000000000000000305040305090b0d0d0917000000000000000000000000000406050409090b0e08170000000000000000000000000004060509090c0d0f0816000000000000000000000000000005040406090b0d071700000000000000000000000000000406050607090c07170000000000000000000000000002050507070a0c0c0816000000000000000000000004020505070a0a0b0c0e0a14000000000000000000000000030304030609080b0b09150000000000000000000000030301020405070a0a0e0a150000000000000000000000020303050405070a0a0b0a1400000000000000000000010305040506060b0b0f0f0b120000000000020202050405070707070b0b0b0c0d0d100f0000000000000003020207070707070707070909090e100000000000000000020305060605050505050505050d100000000000000305050704050404040404040404040f0f000404040404040404040404040404040404040404140d020404040404040404040404040404040404040606150a0000000000000000000001010102020202020404040b06)

def st_4_3 : ℕ × ℕ × ℕ × ℕ := (3, 87, 80, 0x17011f000000000011151b031f0000071315161c1e061e0005121314171a1c071f030b1112141517180820000001060c0d13120624000000000107080d0427000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c012b0000000000001818022b0000001314141a1f052a0000000f13151a1b052b000d111315161a1b072b0e0f111314141617082c000a0b0f12121414072f000006090b0b10050632000002090507060406340000000000000002013600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f130d0319000b0b080e0f10090716000306070b0b0b0907180000000204070705051b0000000002050304041d0000000000000304022000000000000004040222)

def st_4_4 : ℕ × ℕ × ℕ × ℕ := (38, 124, 48, 0x38014a00003134024b2b2d2f30044b2628292b044d2627292a044f202627290451171b1c2304530000171802550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000292a02461e25262a0446181a1b21044817181a1b044a1618191b044c11121416044e00000d100250000000090152)

def st_5_1 : ℕ × ℕ × ℕ × ℕ := (1, 62, 208, 0x301030000000000000000000000000000000000000000000000040104000000000000000000000000000000000000000000000003010500000000000000000000000000000000000000000000020502060000000000000000000000000000000000000000000606060306000000000000000000000000000000000000000004060707040700000000000000000000000000000000000000000507080804080000000000000000000000000000000000000000010708080409000000000000000000000000000000000000000002070909040a000000000000000000000000000000000000000207090a0a050a000000000000000000000000000000000000000308090a0b050b000000000000000000000000000000000000000506090a0c050c000000000000000000000000000000000000000306090a0c050d000000000000000000000000000000000000030607090c0c060d000000000000000000000000000000000000000003060709040e00000000000000000000000000000000000000000005080e030f000000000000000000000000000000000000000003060d0e040f0000000000000000000000000000000000000000000e0e0e03100000000000000000000000000000000000000004080e0e0e05100000000000000000000000000000000000040e0e0e0e0f0f070f0000000000000000000000000000000000000e0e0e0e10100610000000000000000000000000000000000004040e0e0f10110711000000000000000000000000000000000004040e0e0f111107120000000000000000000000000000000004040e0e0f12121208120000000000000000000000000000000004040e0e101212130813000000000000000000000000000000000004080e111111130714000000000000000000000000000000000104090f1212121408140000000000000000000000000000000106060e10121213130915000000000000000000000000000003040e0f0f11111114140a15000000000000000000000000040a0d0f0f0f0f11111414140c1400000000000000000000000000060b0e0e0e0e0e131515150b150000000000000000000000000002060c0c0c1011111414150b1600000000000000000000000000000707070f1111121414160a1600000000000000000000000000040404040d1011111112150b170000000000000000000000000000000304070f1111121316091700000000000000000000000000000103060f1011121416160a160000000000000000000000000000000003070f101414141408170000000000000000000000000000000004070a1114141414081700000000000000000000000000030304050b1111111515150b160000000000000000000000030305080f10121212141414140d140000000000000000000000000006070710091111141415150b150000000000000000000001010102050707070711111212150e160000000000000000000000000000060606060808110b14140a16000000000000000000000000000004040405060709090c150a170000000000000000000000000000010103040607080912130a1700000000000000000000000000000000040607080a12131508160000000000000000000000000000000101040508090c1012091700000000000000000000000000000001020406080b0b0d1209170000000000000000000000000000000105090a0a0c10151509160000000000000000000000010205080a0a0c0d11121414140d14000000000000000000000000010708080a0a0b0d0d1111110c15000000000000000000000000030608090a0b0c0c0c0c0c120c150000000000000000000004000d0d0b0a0c0c0c0c0c0d0d120e140000000000000001000d06090a0b0b0b0b090909090e0e0c11120000000000050909090a090909090909090909090a0c0f0f130f000000000005050708080806050705050505050505090a0a1310000000000001080a0b0604040404060606060606060b0b081310000000040a03050101040104030303050505050607070708150f010503000301010000000001010105030303030305050308180d0000000000000000000101040404040404040404040508080f0a0000000000000000000000000000000000000000050505050409)

def st_5_2 : ℕ × ℕ × ℕ × ℕ := (6, 98, 88, 0x17011700000000000000141702180000000000001518180319000000000f1218181905190000000e111717171a061a00000003080e15181a061b000001050e14171819071c0000030b111415171a071d00000000000004040e03220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002729022a000000000000202422032b00000000001f1f2125042b00001d1e1e20242828072a121c1e1e1f1f252528092a00000f1a1b1b1d1d18072e00000a1016191b1b180730000000050b110d1a18063200000000000b0c0a18043400000000000008090103360000000000000007030239000000000000000004013b000000000000000001013d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c1c021e000000000000001919021f000000000000141413031f0000000011110c0f17051e00000000040c0a0a0c05200000000000050707070422000000000000090704032400000000000005040403260000000000000000010128)

def st_5_3 : ℕ × ℕ × ℕ × ℕ := (52, 140, 48, 0x3a40024737393d4304473336373804492c2c3536044b23292933044d1e202424044f181b1b2104510000001801530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004401493b414144044838383c3e044a29333339044c26273030044e242526290450191f2325045200001c220254)

def st_6_1 : ℕ × ℕ × ℕ × ℕ := (3, 93, 80, 0x1b011b000000000000191b021c0000000011161c1c041c0000000b141a1c1d051d00000c1319191b1d061e0b1016171c1c1c1e081e00070e1518191c1d07210000060e1617191c0624000000060f151517052700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029012a00000028282828280528000000292929292905290000272929292929062a222427272828282a082a0000222424242426062e000021232323232306300000191e21212424063200000000001c1e220334000000000000161402360000000000000014013900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b1b021e0000001515111115051c0000140e0e100d14061d0000000e0d0c0c0c051f0000000d0c0b0c0b0521000000000b0b070b042300000000000b070603250000000000000806022700000000000000070129)

def st_6_2 : ℕ × ℕ × ℕ × ℕ := (47, 133, 48, 0x454547034844444446044940414445044b3e3f4144044d373d3d3f044f2f31363704510000003001530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004401493d3e434504483537373d044a30333536044c2f303334044e2e3030300450002d2f2f0352)

def st_7_1 : ℕ × ℕ × ℕ × ℕ := (52, 142, 48, 0x4601460000454502474345464604473f3f444604493c3c3c3f044b3c3c3c3c044d3d3d3d3d044f003b3b3b035100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000484848034946464646044a47474747044c44474747044e3d3f444404503d3d3e40045200003e3e02540000003d0156)
def stTable : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 1, 1 => st_1_1
  | 1, 2 => st_1_2
  | 1, 3 => st_1_3
  | 1, 4 => st_1_4
  | 1, 5 => st_1_5
  | 1, 6 => st_1_6
  | 1, 7 => st_1_7
  | 2, 1 => st_2_1
  | 2, 2 => st_2_2
  | 2, 3 => st_2_3
  | 2, 4 => st_2_4
  | 2, 5 => st_2_5
  | 2, 6 => st_2_6
  | 3, 1 => st_3_1
  | 3, 2 => st_3_2
  | 3, 3 => st_3_3
  | 3, 4 => st_3_4
  | 3, 5 => st_3_5
  | 4, 1 => st_4_1
  | 4, 2 => st_4_2
  | 4, 3 => st_4_3
  | 4, 4 => st_4_4
  | 5, 1 => st_5_1
  | 5, 2 => st_5_2
  | 5, 3 => st_5_3
  | 6, 1 => st_6_1
  | 6, 2 => st_6_2
  | 7, 1 => st_7_1
  | _, _ => (0, 0, 8, 0)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_1_1_1 : Holds (everyFrom (rowOK st_1_1 (fun m b => bell 1 m b (certified stTable 1 0))) 1 1 = true) := ⟨by decide +kernel⟩

theorem vst_1_1 : verifyStage (stTable 1 1) (fun m b => bell 1 m b (certified stTable 1 0)) = true := by
  refine verifyStage_of_rows st_1_1 (fun m b => bell 1 m b (certified stTable 1 0)) 2 rfl ?_
  have h1 := every_lt_start st_1_1 (fun m b => bell 1 m b (certified stTable 1 0))
  have h2 : every (rowOK st_1_1 (fun m b => bell 1 m b (certified stTable 1 0))) 2 = true := every_append 2 h1 v_1_1_1.out rfl
  exact h2

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_1_2_1 : Holds (everyFrom (rowOK st_1_2 (fun m b => bell 2 m b (certified stTable 1 1))) 1 1 = true) := ⟨by decide +kernel⟩

theorem vst_1_2 : verifyStage (stTable 1 2) (fun m b => bell 2 m b (certified stTable 1 1)) = true := by
  refine verifyStage_of_rows st_1_2 (fun m b => bell 2 m b (certified stTable 1 1)) 2 rfl ?_
  have h1 := every_lt_start st_1_2 (fun m b => bell 2 m b (certified stTable 1 1))
  have h2 : every (rowOK st_1_2 (fun m b => bell 2 m b (certified stTable 1 1))) 2 = true := every_append 2 h1 v_1_2_1.out rfl
  exact h2

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_1_3_1 : Holds (everyFrom (rowOK st_1_3 (fun m b => bell 3 m b (certified stTable 1 2))) 1 1 = true) := ⟨by decide +kernel⟩

theorem vst_1_3 : verifyStage (stTable 1 3) (fun m b => bell 3 m b (certified stTable 1 2)) = true := by
  refine verifyStage_of_rows st_1_3 (fun m b => bell 3 m b (certified stTable 1 2)) 2 rfl ?_
  have h1 := every_lt_start st_1_3 (fun m b => bell 3 m b (certified stTable 1 2))
  have h2 : every (rowOK st_1_3 (fun m b => bell 3 m b (certified stTable 1 2))) 2 = true := every_append 2 h1 v_1_3_1.out rfl
  exact h2

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_1_4_1 : Holds (everyFrom (rowOK st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))) 1 1 = true) := ⟨by decide +kernel⟩

theorem vst_1_4 : verifyStage (stTable 1 4) (fun m b => bell 4 m b (certified stTable 1 3)) = true := by
  refine verifyStage_of_rows st_1_4 (fun m b => bell 4 m b (certified stTable 1 3)) 2 rfl ?_
  have h1 := every_lt_start st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))
  have h2 : every (rowOK st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))) 2 = true := every_append 2 h1 v_1_4_1.out rfl
  exact h2

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_1_5_1 : Holds (everyFrom (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 1 1 = true) := ⟨by decide +kernel⟩

theorem vst_1_5 : verifyStage (stTable 1 5) (fun m b => bell 5 m b (certified stTable 1 4)) = true := by
  refine verifyStage_of_rows st_1_5 (fun m b => bell 5 m b (certified stTable 1 4)) 2 rfl ?_
  have h1 := every_lt_start st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))
  have h2 : every (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 2 = true := every_append 2 h1 v_1_5_1.out rfl
  exact h2

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_1_6_1 : Holds (everyFrom (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 1 1 = true) := ⟨by decide +kernel⟩

theorem vst_1_6 : verifyStage (stTable 1 6) (fun m b => bell 6 m b (certified stTable 1 5)) = true := by
  refine verifyStage_of_rows st_1_6 (fun m b => bell 6 m b (certified stTable 1 5)) 2 rfl ?_
  have h1 := every_lt_start st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))
  have h2 : every (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 2 = true := every_append 2 h1 v_1_6_1.out rfl
  exact h2

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_1_7_1 : Holds (everyFrom (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 1 1 = true) := ⟨by decide +kernel⟩

theorem vst_1_7 : verifyStage (stTable 1 7) (fun m b => bellExact 7 m b (certified stTable 1 6)) = true := by
  refine verifyStage_of_rows st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6)) 2 rfl ?_
  have h1 := every_lt_start st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))
  have h2 : every (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 2 = true := every_append 2 h1 v_1_7_1.out rfl
  exact h2

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_1_1 : Holds (everyFrom (rowOK st_2_1 (fun m b => bell 2 m b (certified stTable 2 0))) 1 7 = true) := ⟨by decide +kernel⟩

theorem vst_2_1 : verifyStage (stTable 2 1) (fun m b => bell 2 m b (certified stTable 2 0)) = true := by
  refine verifyStage_of_rows st_2_1 (fun m b => bell 2 m b (certified stTable 2 0)) 8 rfl ?_
  have h1 := every_lt_start st_2_1 (fun m b => bell 2 m b (certified stTable 2 0))
  have h8 : every (rowOK st_2_1 (fun m b => bell 2 m b (certified stTable 2 0))) 8 = true := every_append 8 h1 v_2_1_1.out rfl
  exact h8

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_2_1 : Holds (everyFrom (rowOK st_2_2 (fun m b => bell 3 m b (certified stTable 2 1))) 1 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_2_9 : Holds (everyFrom (rowOK st_2_2 (fun m b => bell 3 m b (certified stTable 2 1))) 9 7 = true) := ⟨by decide +kernel⟩

theorem vst_2_2 : verifyStage (stTable 2 2) (fun m b => bell 3 m b (certified stTable 2 1)) = true := by
  refine verifyStage_of_rows st_2_2 (fun m b => bell 3 m b (certified stTable 2 1)) 16 rfl ?_
  have h1 := every_lt_start st_2_2 (fun m b => bell 3 m b (certified stTable 2 1))
  have h9 : every (rowOK st_2_2 (fun m b => bell 3 m b (certified stTable 2 1))) 9 = true := every_append 9 h1 v_2_2_1.out rfl
  have h16 : every (rowOK st_2_2 (fun m b => bell 3 m b (certified stTable 2 1))) 16 = true := every_append 16 h9 v_2_2_9.out rfl
  exact h16

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_3_1 : Holds (everyFrom (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 1 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_3_9 : Holds (everyFrom (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 9 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_3_17 : Holds (everyFrom (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 17 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_3_25 : Holds (everyFrom (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 25 7 = true) := ⟨by decide +kernel⟩

theorem vst_2_3 : verifyStage (stTable 2 3) (fun m b => bell 4 m b (certified stTable 2 2)) = true := by
  refine verifyStage_of_rows st_2_3 (fun m b => bell 4 m b (certified stTable 2 2)) 32 rfl ?_
  have h1 := every_lt_start st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))
  have h9 : every (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 9 = true := every_append 9 h1 v_2_3_1.out rfl
  have h17 : every (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 17 = true := every_append 17 h9 v_2_3_9.out rfl
  have h25 : every (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 25 = true := every_append 25 h17 v_2_3_17.out rfl
  have h32 : every (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 32 = true := every_append 32 h25 v_2_3_25.out rfl
  exact h32

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_4_1 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 1 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_4_9 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 9 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_4_17 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 17 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_4_25 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 25 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_4_33 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 33 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_4_41 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 41 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_4_49 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 49 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_4_57 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 57 1 = true) := ⟨by decide +kernel⟩

theorem vst_2_4 : verifyStage (stTable 2 4) (fun m b => bell 5 m b (certified stTable 2 3)) = true := by
  refine verifyStage_of_rows st_2_4 (fun m b => bell 5 m b (certified stTable 2 3)) 58 rfl ?_
  have h1 := every_lt_start st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))
  have h9 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 9 = true := every_append 9 h1 v_2_4_1.out rfl
  have h17 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 17 = true := every_append 17 h9 v_2_4_9.out rfl
  have h25 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 25 = true := every_append 25 h17 v_2_4_17.out rfl
  have h33 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 33 = true := every_append 33 h25 v_2_4_25.out rfl
  have h41 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 41 = true := every_append 41 h33 v_2_4_33.out rfl
  have h49 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 49 = true := every_append 49 h41 v_2_4_41.out rfl
  have h57 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 57 = true := every_append 57 h49 v_2_4_49.out rfl
  have h58 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 58 = true := every_append 58 h57 v_2_4_57.out rfl
  exact h58

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_5_8 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 8 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_5_16 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 16 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_5_24 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 24 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_5_32 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 32 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_5_40 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 40 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_5_48 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 48 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_5_56 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 56 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_5_64 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 64 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_5_72 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 72 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_5_80 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 80 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_5_88 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 88 2 = true) := ⟨by decide +kernel⟩

theorem vst_2_5 : verifyStage (stTable 2 5) (fun m b => bell 6 m b (certified stTable 2 4)) = true := by
  refine verifyStage_of_rows st_2_5 (fun m b => bell 6 m b (certified stTable 2 4)) 90 rfl ?_
  have h8 := every_lt_start st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))
  have h16 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 16 = true := every_append 16 h8 v_2_5_8.out rfl
  have h24 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 24 = true := every_append 24 h16 v_2_5_16.out rfl
  have h32 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 32 = true := every_append 32 h24 v_2_5_24.out rfl
  have h40 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 40 = true := every_append 40 h32 v_2_5_32.out rfl
  have h48 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 48 = true := every_append 48 h40 v_2_5_40.out rfl
  have h56 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 56 = true := every_append 56 h48 v_2_5_48.out rfl
  have h64 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 64 = true := every_append 64 h56 v_2_5_56.out rfl
  have h72 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 72 = true := every_append 72 h64 v_2_5_64.out rfl
  have h80 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 80 = true := every_append 80 h72 v_2_5_72.out rfl
  have h88 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 88 = true := every_append 88 h80 v_2_5_80.out rfl
  have h90 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 90 = true := every_append 90 h88 v_2_5_88.out rfl
  exact h90

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_6_45 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 45 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_6_53 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 53 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_6_61 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 61 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_6_69 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 69 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_6_77 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 77 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_6_85 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 85 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_6_93 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 93 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_6_101 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 101 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_6_109 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 109 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_6_117 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 117 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_6_125 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 125 5 = true) := ⟨by decide +kernel⟩

theorem vst_2_6 : verifyStage (stTable 2 6) (fun m b => bellExact 7 m b (certified stTable 2 5)) = true := by
  refine verifyStage_of_rows st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5)) 130 rfl ?_
  have h45 := every_lt_start st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))
  have h53 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 53 = true := every_append 53 h45 v_2_6_45.out rfl
  have h61 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 61 = true := every_append 61 h53 v_2_6_53.out rfl
  have h69 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 69 = true := every_append 69 h61 v_2_6_61.out rfl
  have h77 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 77 = true := every_append 77 h69 v_2_6_69.out rfl
  have h85 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 85 = true := every_append 85 h77 v_2_6_77.out rfl
  have h93 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 93 = true := every_append 93 h85 v_2_6_85.out rfl
  have h101 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 101 = true := every_append 101 h93 v_2_6_93.out rfl
  have h109 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 109 = true := every_append 109 h101 v_2_6_101.out rfl
  have h117 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 117 = true := every_append 117 h109 v_2_6_109.out rfl
  have h125 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 125 = true := every_append 125 h117 v_2_6_117.out rfl
  have h130 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 130 = true := every_append 130 h125 v_2_6_125.out rfl
  exact h130

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_1_1 : Holds (everyFrom (rowOK st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))) 1 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_1_9 : Holds (everyFrom (rowOK st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))) 9 7 = true) := ⟨by decide +kernel⟩

theorem vst_3_1 : verifyStage (stTable 3 1) (fun m b => bell 3 m b (certified stTable 3 0)) = true := by
  refine verifyStage_of_rows st_3_1 (fun m b => bell 3 m b (certified stTable 3 0)) 16 rfl ?_
  have h1 := every_lt_start st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))
  have h9 : every (rowOK st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))) 9 = true := every_append 9 h1 v_3_1_1.out rfl
  have h16 : every (rowOK st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))) 16 = true := every_append 16 h9 v_3_1_9.out rfl
  exact h16

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_2_1 : Holds (everyFrom (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 1 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_2_9 : Holds (everyFrom (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 9 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_2_17 : Holds (everyFrom (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 17 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_2_25 : Holds (everyFrom (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 25 7 = true) := ⟨by decide +kernel⟩

theorem vst_3_2 : verifyStage (stTable 3 2) (fun m b => bell 4 m b (certified stTable 3 1)) = true := by
  refine verifyStage_of_rows st_3_2 (fun m b => bell 4 m b (certified stTable 3 1)) 32 rfl ?_
  have h1 := every_lt_start st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))
  have h9 : every (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 9 = true := every_append 9 h1 v_3_2_1.out rfl
  have h17 : every (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 17 = true := every_append 17 h9 v_3_2_9.out rfl
  have h25 : every (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 25 = true := every_append 25 h17 v_3_2_17.out rfl
  have h32 : every (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 32 = true := every_append 32 h25 v_3_2_25.out rfl
  exact h32

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_3_1 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 1 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_3_9 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 9 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_3_17 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 17 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_3_25 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 25 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_3_33 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 33 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_3_41 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 41 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_3_49 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 49 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_3_57 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 57 5 = true) := ⟨by decide +kernel⟩

theorem vst_3_3 : verifyStage (stTable 3 3) (fun m b => bell 5 m b (certified stTable 3 2)) = true := by
  refine verifyStage_of_rows st_3_3 (fun m b => bell 5 m b (certified stTable 3 2)) 62 rfl ?_
  have h1 := every_lt_start st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))
  have h9 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 9 = true := every_append 9 h1 v_3_3_1.out rfl
  have h17 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 17 = true := every_append 17 h9 v_3_3_9.out rfl
  have h25 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 25 = true := every_append 25 h17 v_3_3_17.out rfl
  have h33 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 33 = true := every_append 33 h25 v_3_3_25.out rfl
  have h41 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 41 = true := every_append 41 h33 v_3_3_33.out rfl
  have h49 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 49 = true := every_append 49 h41 v_3_3_41.out rfl
  have h57 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 57 = true := every_append 57 h49 v_3_3_49.out rfl
  have h62 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 62 = true := every_append 62 h57 v_3_3_57.out rfl
  exact h62

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_4_11 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 11 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_4_19 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 19 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_4_27 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 27 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_4_35 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 35 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_4_43 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 43 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_4_51 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 51 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_4_59 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 59 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_4_67 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 67 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_4_75 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 75 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_4_83 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 83 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_4_91 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 91 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_4_99 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 99 1 = true) := ⟨by decide +kernel⟩

theorem vst_3_4 : verifyStage (stTable 3 4) (fun m b => bell 6 m b (certified stTable 3 3)) = true := by
  refine verifyStage_of_rows st_3_4 (fun m b => bell 6 m b (certified stTable 3 3)) 100 rfl ?_
  have h11 := every_lt_start st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))
  have h19 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 19 = true := every_append 19 h11 v_3_4_11.out rfl
  have h27 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 27 = true := every_append 27 h19 v_3_4_19.out rfl
  have h35 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 35 = true := every_append 35 h27 v_3_4_27.out rfl
  have h43 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 43 = true := every_append 43 h35 v_3_4_35.out rfl
  have h51 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 51 = true := every_append 51 h43 v_3_4_43.out rfl
  have h59 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 59 = true := every_append 59 h51 v_3_4_51.out rfl
  have h67 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 67 = true := every_append 67 h59 v_3_4_59.out rfl
  have h75 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 75 = true := every_append 75 h67 v_3_4_67.out rfl
  have h83 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 83 = true := every_append 83 h75 v_3_4_75.out rfl
  have h91 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 91 = true := every_append 91 h83 v_3_4_83.out rfl
  have h99 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 99 = true := every_append 99 h91 v_3_4_91.out rfl
  have h100 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 100 = true := every_append 100 h99 v_3_4_99.out rfl
  exact h100

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_5_57 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 57 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_5_65 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 65 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_5_73 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 73 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_5_81 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 81 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_5_89 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 89 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_5_97 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 97 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_5_105 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 105 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_5_113 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 113 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_5_121 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 121 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_5_129 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 129 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_5_137 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 137 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_5_145 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 145 5 = true) := ⟨by decide +kernel⟩

theorem vst_3_5 : verifyStage (stTable 3 5) (fun m b => bellExact 7 m b (certified stTable 3 4)) = true := by
  refine verifyStage_of_rows st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4)) 150 rfl ?_
  have h57 := every_lt_start st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))
  have h65 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 65 = true := every_append 65 h57 v_3_5_57.out rfl
  have h73 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 73 = true := every_append 73 h65 v_3_5_65.out rfl
  have h81 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 81 = true := every_append 81 h73 v_3_5_73.out rfl
  have h89 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 89 = true := every_append 89 h81 v_3_5_81.out rfl
  have h97 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 97 = true := every_append 97 h89 v_3_5_89.out rfl
  have h105 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 105 = true := every_append 105 h97 v_3_5_97.out rfl
  have h113 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 113 = true := every_append 113 h105 v_3_5_105.out rfl
  have h121 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 121 = true := every_append 121 h113 v_3_5_113.out rfl
  have h129 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 129 = true := every_append 129 h121 v_3_5_121.out rfl
  have h137 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 137 = true := every_append 137 h129 v_3_5_129.out rfl
  have h145 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 145 = true := every_append 145 h137 v_3_5_137.out rfl
  have h150 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 150 = true := every_append 150 h145 v_3_5_145.out rfl
  exact h150

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_1_1 : Holds (everyFrom (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 1 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_1_9 : Holds (everyFrom (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 9 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_1_17 : Holds (everyFrom (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 17 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_1_25 : Holds (everyFrom (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 25 7 = true) := ⟨by decide +kernel⟩

theorem vst_4_1 : verifyStage (stTable 4 1) (fun m b => bell 4 m b (certified stTable 4 0)) = true := by
  refine verifyStage_of_rows st_4_1 (fun m b => bell 4 m b (certified stTable 4 0)) 32 rfl ?_
  have h1 := every_lt_start st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))
  have h9 : every (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 9 = true := every_append 9 h1 v_4_1_1.out rfl
  have h17 : every (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 17 = true := every_append 17 h9 v_4_1_9.out rfl
  have h25 : every (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 25 = true := every_append 25 h17 v_4_1_17.out rfl
  have h32 : every (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 32 = true := every_append 32 h25 v_4_1_25.out rfl
  exact h32

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_2_1 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 1 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_2_9 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 9 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_2_17 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 17 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_2_25 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 25 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_2_33 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 33 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_2_41 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 41 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_2_49 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 49 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_2_57 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 57 1 = true) := ⟨by decide +kernel⟩

theorem vst_4_2 : verifyStage (stTable 4 2) (fun m b => bell 5 m b (certified stTable 4 1)) = true := by
  refine verifyStage_of_rows st_4_2 (fun m b => bell 5 m b (certified stTable 4 1)) 58 rfl ?_
  have h1 := every_lt_start st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))
  have h9 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 9 = true := every_append 9 h1 v_4_2_1.out rfl
  have h17 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 17 = true := every_append 17 h9 v_4_2_9.out rfl
  have h25 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 25 = true := every_append 25 h17 v_4_2_17.out rfl
  have h33 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 33 = true := every_append 33 h25 v_4_2_25.out rfl
  have h41 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 41 = true := every_append 41 h33 v_4_2_33.out rfl
  have h49 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 49 = true := every_append 49 h41 v_4_2_41.out rfl
  have h57 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 57 = true := every_append 57 h49 v_4_2_49.out rfl
  have h58 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 58 = true := every_append 58 h57 v_4_2_57.out rfl
  exact h58

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_3_3 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 3 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_3_11 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 11 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_3_19 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 19 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_3_27 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 27 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_3_35 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 35 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_3_43 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 43 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_3_51 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 51 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_3_59 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 59 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_3_67 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 67 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_3_75 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 75 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_3_83 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 83 4 = true) := ⟨by decide +kernel⟩

theorem vst_4_3 : verifyStage (stTable 4 3) (fun m b => bell 6 m b (certified stTable 4 2)) = true := by
  refine verifyStage_of_rows st_4_3 (fun m b => bell 6 m b (certified stTable 4 2)) 87 rfl ?_
  have h3 := every_lt_start st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))
  have h11 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 11 = true := every_append 11 h3 v_4_3_3.out rfl
  have h19 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 19 = true := every_append 19 h11 v_4_3_11.out rfl
  have h27 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 27 = true := every_append 27 h19 v_4_3_19.out rfl
  have h35 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 35 = true := every_append 35 h27 v_4_3_27.out rfl
  have h43 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 43 = true := every_append 43 h35 v_4_3_35.out rfl
  have h51 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 51 = true := every_append 51 h43 v_4_3_43.out rfl
  have h59 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 59 = true := every_append 59 h51 v_4_3_51.out rfl
  have h67 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 67 = true := every_append 67 h59 v_4_3_59.out rfl
  have h75 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 75 = true := every_append 75 h67 v_4_3_67.out rfl
  have h83 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 83 = true := every_append 83 h75 v_4_3_75.out rfl
  have h87 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 87 = true := every_append 87 h83 v_4_3_83.out rfl
  exact h87

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_4_38 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 38 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_4_46 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 46 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_4_54 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 54 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_4_62 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 62 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_4_70 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 70 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_4_78 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 78 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_4_86 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 86 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_4_94 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 94 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_4_102 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 102 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_4_110 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 110 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_4_118 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 118 6 = true) := ⟨by decide +kernel⟩

theorem vst_4_4 : verifyStage (stTable 4 4) (fun m b => bellExact 7 m b (certified stTable 4 3)) = true := by
  refine verifyStage_of_rows st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3)) 124 rfl ?_
  have h38 := every_lt_start st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))
  have h46 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 46 = true := every_append 46 h38 v_4_4_38.out rfl
  have h54 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 54 = true := every_append 54 h46 v_4_4_46.out rfl
  have h62 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 62 = true := every_append 62 h54 v_4_4_54.out rfl
  have h70 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 70 = true := every_append 70 h62 v_4_4_62.out rfl
  have h78 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 78 = true := every_append 78 h70 v_4_4_70.out rfl
  have h86 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 86 = true := every_append 86 h78 v_4_4_78.out rfl
  have h94 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 94 = true := every_append 94 h86 v_4_4_86.out rfl
  have h102 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 102 = true := every_append 102 h94 v_4_4_94.out rfl
  have h110 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 110 = true := every_append 110 h102 v_4_4_102.out rfl
  have h118 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 118 = true := every_append 118 h110 v_4_4_110.out rfl
  have h124 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 124 = true := every_append 124 h118 v_4_4_118.out rfl
  exact h124

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_1_1 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 1 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_1_9 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 9 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_1_17 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 17 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_1_25 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 25 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_1_33 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 33 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_1_41 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 41 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_1_49 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 49 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_1_57 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 57 5 = true) := ⟨by decide +kernel⟩

theorem vst_5_1 : verifyStage (stTable 5 1) (fun m b => bell 5 m b (certified stTable 5 0)) = true := by
  refine verifyStage_of_rows st_5_1 (fun m b => bell 5 m b (certified stTable 5 0)) 62 rfl ?_
  have h1 := every_lt_start st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))
  have h9 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 9 = true := every_append 9 h1 v_5_1_1.out rfl
  have h17 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 17 = true := every_append 17 h9 v_5_1_9.out rfl
  have h25 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 25 = true := every_append 25 h17 v_5_1_17.out rfl
  have h33 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 33 = true := every_append 33 h25 v_5_1_25.out rfl
  have h41 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 41 = true := every_append 41 h33 v_5_1_33.out rfl
  have h49 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 49 = true := every_append 49 h41 v_5_1_41.out rfl
  have h57 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 57 = true := every_append 57 h49 v_5_1_49.out rfl
  have h62 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 62 = true := every_append 62 h57 v_5_1_57.out rfl
  exact h62

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_2_6 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 6 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_2_14 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 14 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_2_22 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 22 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_2_30 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 30 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_2_38 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 38 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_2_46 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 46 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_2_54 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 54 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_2_62 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 62 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_2_70 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 70 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_2_78 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 78 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_2_86 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 86 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_2_94 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 94 4 = true) := ⟨by decide +kernel⟩

theorem vst_5_2 : verifyStage (stTable 5 2) (fun m b => bell 6 m b (certified stTable 5 1)) = true := by
  refine verifyStage_of_rows st_5_2 (fun m b => bell 6 m b (certified stTable 5 1)) 98 rfl ?_
  have h6 := every_lt_start st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))
  have h14 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 14 = true := every_append 14 h6 v_5_2_6.out rfl
  have h22 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 22 = true := every_append 22 h14 v_5_2_14.out rfl
  have h30 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 30 = true := every_append 30 h22 v_5_2_22.out rfl
  have h38 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 38 = true := every_append 38 h30 v_5_2_30.out rfl
  have h46 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 46 = true := every_append 46 h38 v_5_2_38.out rfl
  have h54 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 54 = true := every_append 54 h46 v_5_2_46.out rfl
  have h62 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 62 = true := every_append 62 h54 v_5_2_54.out rfl
  have h70 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 70 = true := every_append 70 h62 v_5_2_62.out rfl
  have h78 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 78 = true := every_append 78 h70 v_5_2_70.out rfl
  have h86 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 86 = true := every_append 86 h78 v_5_2_78.out rfl
  have h94 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 94 = true := every_append 94 h86 v_5_2_86.out rfl
  have h98 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 98 = true := every_append 98 h94 v_5_2_94.out rfl
  exact h98

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_3_52 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 52 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_3_60 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 60 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_3_68 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 68 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_3_76 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 76 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_3_84 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 84 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_3_92 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 92 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_3_100 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 100 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_3_108 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 108 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_3_116 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 116 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_3_124 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 124 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_3_132 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 132 8 = true) := ⟨by decide +kernel⟩

theorem vst_5_3 : verifyStage (stTable 5 3) (fun m b => bellExact 7 m b (certified stTable 5 2)) = true := by
  refine verifyStage_of_rows st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2)) 140 rfl ?_
  have h52 := every_lt_start st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))
  have h60 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 60 = true := every_append 60 h52 v_5_3_52.out rfl
  have h68 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 68 = true := every_append 68 h60 v_5_3_60.out rfl
  have h76 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 76 = true := every_append 76 h68 v_5_3_68.out rfl
  have h84 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 84 = true := every_append 84 h76 v_5_3_76.out rfl
  have h92 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 92 = true := every_append 92 h84 v_5_3_84.out rfl
  have h100 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 100 = true := every_append 100 h92 v_5_3_92.out rfl
  have h108 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 108 = true := every_append 108 h100 v_5_3_100.out rfl
  have h116 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 116 = true := every_append 116 h108 v_5_3_108.out rfl
  have h124 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 124 = true := every_append 124 h116 v_5_3_116.out rfl
  have h132 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 132 = true := every_append 132 h124 v_5_3_124.out rfl
  have h140 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 140 = true := every_append 140 h132 v_5_3_132.out rfl
  exact h140

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_1_3 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 3 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_1_11 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 11 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_1_19 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 19 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_1_27 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 27 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_1_35 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 35 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_1_43 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 43 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_1_51 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 51 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_1_59 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 59 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_1_67 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 67 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_1_75 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 75 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_1_83 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 83 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_1_91 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 91 2 = true) := ⟨by decide +kernel⟩

theorem vst_6_1 : verifyStage (stTable 6 1) (fun m b => bell 6 m b (certified stTable 6 0)) = true := by
  refine verifyStage_of_rows st_6_1 (fun m b => bell 6 m b (certified stTable 6 0)) 93 rfl ?_
  have h3 := every_lt_start st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))
  have h11 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 11 = true := every_append 11 h3 v_6_1_3.out rfl
  have h19 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 19 = true := every_append 19 h11 v_6_1_11.out rfl
  have h27 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 27 = true := every_append 27 h19 v_6_1_19.out rfl
  have h35 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 35 = true := every_append 35 h27 v_6_1_27.out rfl
  have h43 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 43 = true := every_append 43 h35 v_6_1_35.out rfl
  have h51 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 51 = true := every_append 51 h43 v_6_1_43.out rfl
  have h59 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 59 = true := every_append 59 h51 v_6_1_51.out rfl
  have h67 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 67 = true := every_append 67 h59 v_6_1_59.out rfl
  have h75 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 75 = true := every_append 75 h67 v_6_1_67.out rfl
  have h83 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 83 = true := every_append 83 h75 v_6_1_75.out rfl
  have h91 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 91 = true := every_append 91 h83 v_6_1_83.out rfl
  have h93 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 93 = true := every_append 93 h91 v_6_1_91.out rfl
  exact h93

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_2_47 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 47 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_2_55 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 55 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_2_63 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 63 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_2_71 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 71 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_2_79 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 79 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_2_87 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 87 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_2_95 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 95 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_2_103 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 103 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_2_111 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 111 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_2_119 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 119 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_2_127 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 127 6 = true) := ⟨by decide +kernel⟩

theorem vst_6_2 : verifyStage (stTable 6 2) (fun m b => bellExact 7 m b (certified stTable 6 1)) = true := by
  refine verifyStage_of_rows st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1)) 133 rfl ?_
  have h47 := every_lt_start st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))
  have h55 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 55 = true := every_append 55 h47 v_6_2_47.out rfl
  have h63 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 63 = true := every_append 63 h55 v_6_2_55.out rfl
  have h71 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 71 = true := every_append 71 h63 v_6_2_63.out rfl
  have h79 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 79 = true := every_append 79 h71 v_6_2_71.out rfl
  have h87 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 87 = true := every_append 87 h79 v_6_2_79.out rfl
  have h95 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 95 = true := every_append 95 h87 v_6_2_87.out rfl
  have h103 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 103 = true := every_append 103 h95 v_6_2_95.out rfl
  have h111 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 111 = true := every_append 111 h103 v_6_2_103.out rfl
  have h119 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 119 = true := every_append 119 h111 v_6_2_111.out rfl
  have h127 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 127 = true := every_append 127 h119 v_6_2_119.out rfl
  have h133 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 133 = true := every_append 133 h127 v_6_2_127.out rfl
  exact h133

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_7_1_52 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 52 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_7_1_60 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 60 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_7_1_68 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 68 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_7_1_76 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 76 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_7_1_84 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 84 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_7_1_92 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 92 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_7_1_100 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 100 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_7_1_108 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 108 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_7_1_116 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 116 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_7_1_124 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 124 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_7_1_132 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 132 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_7_1_140 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 140 2 = true) := ⟨by decide +kernel⟩

theorem vst_7_1 : verifyStage (stTable 7 1) (fun m b => bellExact 7 m b (certified stTable 7 0)) = true := by
  refine verifyStage_of_rows st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0)) 142 rfl ?_
  have h52 := every_lt_start st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))
  have h60 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 60 = true := every_append 60 h52 v_7_1_52.out rfl
  have h68 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 68 = true := every_append 68 h60 v_7_1_60.out rfl
  have h76 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 76 = true := every_append 76 h68 v_7_1_68.out rfl
  have h84 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 84 = true := every_append 84 h76 v_7_1_76.out rfl
  have h92 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 92 = true := every_append 92 h84 v_7_1_84.out rfl
  have h100 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 100 = true := every_append 100 h92 v_7_1_92.out rfl
  have h108 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 108 = true := every_append 108 h100 v_7_1_100.out rfl
  have h116 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 116 = true := every_append 116 h108 v_7_1_108.out rfl
  have h124 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 124 = true := every_append 124 h116 v_7_1_116.out rfl
  have h132 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 132 = true := every_append 132 h124 v_7_1_124.out rfl
  have h140 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 140 = true := every_append 140 h132 v_7_1_132.out rfl
  have h142 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 142 = true := every_append 142 h140 v_7_1_140.out rfl
  exact h142

theorem hex8_all : ∀ r, 1 ≤ r → r ≤ 7 → ∀ m b, lookup (stTable r (8 - r)) m b ≤ envExact8 r m b := by
  intro r hr1 hr7
  have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine certified_exact8_le stTable 1 (fun j hj => ?_) vst_1_7
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact vst_1_1
    · exact vst_1_2
    · exact vst_1_3
    · exact vst_1_4
    · exact vst_1_5
    · exact vst_1_6
  · refine certified_exact8_le stTable 2 (fun j hj => ?_) vst_2_6
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases hj' with rfl | rfl | rfl | rfl | rfl
    · exact vst_2_1
    · exact vst_2_2
    · exact vst_2_3
    · exact vst_2_4
    · exact vst_2_5
  · refine certified_exact8_le stTable 3 (fun j hj => ?_) vst_3_5
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj' with rfl | rfl | rfl | rfl
    · exact vst_3_1
    · exact vst_3_2
    · exact vst_3_3
    · exact vst_3_4
  · refine certified_exact8_le stTable 4 (fun j hj => ?_) vst_4_4
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj' with rfl | rfl | rfl
    · exact vst_4_1
    · exact vst_4_2
    · exact vst_4_3
  · refine certified_exact8_le stTable 5 (fun j hj => ?_) vst_5_3
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · exact vst_5_1
    · exact vst_5_2
  · refine certified_exact8_le stTable 6 (fun j hj => ?_) vst_6_2
    have hj' : j = 0 := by omega
    rcases hj' with rfl
    · exact vst_6_1
  · refine certified_exact8_le stTable 7 (fun j hj => ?_) vst_7_1
    omega

def cut_156 : ℕ → ℕ
  | 1 => 1
  | 2 => 172
  | 3 => 205
  | 4 => 161
  | 5 => 191
  | 6 => 179
  | 7 => 193
  | _ => 0
def bd_156 : ℕ → ℕ
  | 1 => 1
  | 2 => 20
  | 3 => 38
  | 4 => 65
  | 5 => 92
  | 6 => 116
  | 7 => 131
  | _ => 0
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def hbd_156_chk : Holds (1 ≤ bellGap 3 1 156 (lookup st_1_7) ∧ 20 ≤ bellGap 3 172 156 (lookup st_2_6) ∧ 38 ≤ bellGap 3 205 156 (lookup st_3_5) ∧ 65 ≤ bellGap 3 161 156 (lookup st_4_4) ∧ 92 ≤ bellGap 3 191 156 (lookup st_5_3) ∧ 116 ≤ bellGap 3 179 156 (lookup st_6_2) ∧ 131 ≤ bellGap 3 193 156 (lookup st_7_1)) := ⟨by decide +kernel⟩
theorem hcut_156 : ∀ r, 1 ≤ r → r ≤ 7 → cut_156 r ≤ 512 := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem hbd_156 : ∀ r, 1 ≤ r → r ≤ 7 → bd_156 r ≤ bellGap (159 - 156) (cut_156 r) 156 (lookup (stTable r (8 - r))) := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := hbd_156_chk.out
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1'
  · exact h2'
  · exact h3'
  · exact h4'
  · exact h5'
  · exact h6'
  · exact h7'

def f156 : Nat := fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 156)

noncomputable def k5_156 := k5V9 (Nat.pow 2 1) (Nat.pow 2 20) (Nat.pow 2 38) (Nat.pow 2 65) (Nat.pow 2 92)

def f156_131 : Nat := fcommon f156 (Nat.pow 2 131)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_131_116 : Holds (levelK k5_156 (Nat.pow 2 116) (Nat.pow 2 125) f156_131 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_131_125 : Holds (levelK k5_156 (Nat.pow 2 125) (Nat.pow 2 131) f156_131 false = false) := ⟨by decide +kernel⟩

theorem range156_131 {A : Finset ℕ} (c : Ctx A 159 156 bd_156) : ∀ a, 116 ≤ a → a < 131 → f156_131.testBit (1450+a) = true → St A 159 156 5 a (fcommon f156_131 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_131_116.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_131_125.out))

def f156_132 : Nat := fcommon f156 (Nat.pow 2 132)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_132_116 : Holds (levelK k5_156 (Nat.pow 2 116) (Nat.pow 2 125) f156_132 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_132_125 : Holds (levelK k5_156 (Nat.pow 2 125) (Nat.pow 2 132) f156_132 false = false) := ⟨by decide +kernel⟩

theorem range156_132 {A : Finset ℕ} (c : Ctx A 159 156 bd_156) : ∀ a, 116 ≤ a → a < 132 → f156_132.testBit (1450+a) = true → St A 159 156 5 a (fcommon f156_132 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_132_116.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_132_125.out))

def f156_133 : Nat := fcommon f156 (Nat.pow 2 133)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_133_116 : Holds (levelK k5_156 (Nat.pow 2 116) (Nat.pow 2 125) f156_133 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_133_125 : Holds (levelK k5_156 (Nat.pow 2 125) (Nat.pow 2 130) f156_133 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_133_130 : Holds (levelK k5_156 (Nat.pow 2 130) (Nat.pow 2 133) f156_133 false = false) := ⟨by decide +kernel⟩

theorem range156_133 {A : Finset ℕ} (c : Ctx A 159 156 bd_156) : ∀ a, 116 ≤ a → a < 133 → f156_133.testBit (1450+a) = true → St A 159 156 5 a (fcommon f156_133 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_133_116.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_133_125.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_133_130.out)))

def f156_134 : Nat := fcommon f156 (Nat.pow 2 134)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_134_116 : Holds (levelK k5_156 (Nat.pow 2 116) (Nat.pow 2 124) f156_134 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_134_124 : Holds (levelK k5_156 (Nat.pow 2 124) (Nat.pow 2 129) f156_134 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_134_129 : Holds (levelK k5_156 (Nat.pow 2 129) (Nat.pow 2 134) f156_134 false = false) := ⟨by decide +kernel⟩

theorem range156_134 {A : Finset ℕ} (c : Ctx A 159 156 bd_156) : ∀ a, 116 ≤ a → a < 134 → f156_134.testBit (1450+a) = true → St A 159 156 5 a (fcommon f156_134 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_134_116.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_134_124.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_134_129.out)))

def f156_135 : Nat := fcommon f156 (Nat.pow 2 135)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_135_116 : Holds (levelK k5_156 (Nat.pow 2 116) (Nat.pow 2 125) f156_135 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_135_125 : Holds (levelK k5_156 (Nat.pow 2 125) (Nat.pow 2 131) f156_135 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_135_131 : Holds (levelK k5_156 (Nat.pow 2 131) (Nat.pow 2 135) f156_135 false = false) := ⟨by decide +kernel⟩

theorem range156_135 {A : Finset ℕ} (c : Ctx A 159 156 bd_156) : ∀ a, 116 ≤ a → a < 135 → f156_135.testBit (1450+a) = true → St A 159 156 5 a (fcommon f156_135 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_135_116.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_135_125.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_135_131.out)))

def f156_136 : Nat := fcommon f156 (Nat.pow 2 136)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_136_116 : Holds (levelK k5_156 (Nat.pow 2 116) (Nat.pow 2 124) f156_136 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_136_124 : Holds (levelK k5_156 (Nat.pow 2 124) (Nat.pow 2 130) f156_136 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_136_130 : Holds (levelK k5_156 (Nat.pow 2 130) (Nat.pow 2 135) f156_136 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_136_135 : Holds (levelK k5_156 (Nat.pow 2 135) (Nat.pow 2 136) f156_136 false = false) := ⟨by decide +kernel⟩

theorem range156_136 {A : Finset ℕ} (c : Ctx A 159 156 bd_156) : ∀ a, 116 ≤ a → a < 136 → f156_136.testBit (1450+a) = true → St A 159 156 5 a (fcommon f156_136 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_136_116.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_136_124.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_136_130.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_136_135.out)))

def f156_137 : Nat := fcommon f156 (Nat.pow 2 137)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_137_116 : Holds (levelK k5_156 (Nat.pow 2 116) (Nat.pow 2 124) f156_137 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_137_124 : Holds (levelK k5_156 (Nat.pow 2 124) (Nat.pow 2 130) f156_137 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_137_130 : Holds (levelK k5_156 (Nat.pow 2 130) (Nat.pow 2 134) f156_137 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_137_134 : Holds (levelK k5_156 (Nat.pow 2 134) (Nat.pow 2 137) f156_137 false = false) := ⟨by decide +kernel⟩

theorem range156_137 {A : Finset ℕ} (c : Ctx A 159 156 bd_156) : ∀ a, 116 ≤ a → a < 137 → f156_137.testBit (1450+a) = true → St A 159 156 5 a (fcommon f156_137 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_137_116.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_137_124.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_137_130.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_137_134.out)))

def f156_138 : Nat := fcommon f156 (Nat.pow 2 138)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_138_116 : Holds (levelK k5_156 (Nat.pow 2 116) (Nat.pow 2 124) f156_138 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_138_124 : Holds (levelK k5_156 (Nat.pow 2 124) (Nat.pow 2 130) f156_138 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_138_130 : Holds (levelK k5_156 (Nat.pow 2 130) (Nat.pow 2 134) f156_138 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_138_134 : Holds (levelK k5_156 (Nat.pow 2 134) (Nat.pow 2 138) f156_138 false = false) := ⟨by decide +kernel⟩

theorem range156_138 {A : Finset ℕ} (c : Ctx A 159 156 bd_156) : ∀ a, 116 ≤ a → a < 138 → f156_138.testBit (1450+a) = true → St A 159 156 5 a (fcommon f156_138 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_138_116.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_138_124.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_138_130.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_138_134.out)))

def f156_139 : Nat := fcommon f156 (Nat.pow 2 139)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_139_116 : Holds (levelK k5_156 (Nat.pow 2 116) (Nat.pow 2 124) f156_139 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_139_124 : Holds (levelK k5_156 (Nat.pow 2 124) (Nat.pow 2 130) f156_139 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_139_130 : Holds (levelK k5_156 (Nat.pow 2 130) (Nat.pow 2 134) f156_139 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_139_134 : Holds (levelK k5_156 (Nat.pow 2 134) (Nat.pow 2 139) f156_139 false = false) := ⟨by decide +kernel⟩

theorem range156_139 {A : Finset ℕ} (c : Ctx A 159 156 bd_156) : ∀ a, 116 ≤ a → a < 139 → f156_139.testBit (1450+a) = true → St A 159 156 5 a (fcommon f156_139 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_139_116.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_139_124.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_139_130.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_139_134.out)))

def f156_140 : Nat := fcommon f156 (Nat.pow 2 140)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_140_116 : Holds (levelK k5_156 (Nat.pow 2 116) (Nat.pow 2 124) f156_140 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_140_124 : Holds (levelK k5_156 (Nat.pow 2 124) (Nat.pow 2 129) f156_140 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_140_129 : Holds (levelK k5_156 (Nat.pow 2 129) (Nat.pow 2 134) f156_140 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_140_134 : Holds (levelK k5_156 (Nat.pow 2 134) (Nat.pow 2 137) f156_140 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_140_137 : Holds (levelK k5_156 (Nat.pow 2 137) (Nat.pow 2 140) f156_140 false = false) := ⟨by decide +kernel⟩

theorem range156_140 {A : Finset ℕ} (c : Ctx A 159 156 bd_156) : ∀ a, 116 ≤ a → a < 140 → f156_140.testBit (1450+a) = true → St A 159 156 5 a (fcommon f156_140 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_140_116.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_140_124.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_140_129.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_140_134.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_140_137.out))))

def f156_141 : Nat := fcommon f156 (Nat.pow 2 141)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_141_116 : Holds (levelK k5_156 (Nat.pow 2 116) (Nat.pow 2 125) f156_141 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_141_125 : Holds (levelK k5_156 (Nat.pow 2 125) (Nat.pow 2 130) f156_141 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_141_130 : Holds (levelK k5_156 (Nat.pow 2 130) (Nat.pow 2 135) f156_141 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_141_135 : Holds (levelK k5_156 (Nat.pow 2 135) (Nat.pow 2 140) f156_141 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_141_140 : Holds (levelK k5_156 (Nat.pow 2 140) (Nat.pow 2 141) f156_141 false = false) := ⟨by decide +kernel⟩

theorem range156_141 {A : Finset ℕ} (c : Ctx A 159 156 bd_156) : ∀ a, 116 ≤ a → a < 141 → f156_141.testBit (1450+a) = true → St A 159 156 5 a (fcommon f156_141 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_141_116.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_141_125.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_141_130.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_141_135.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_141_140.out))))

def f156_142 : Nat := fcommon f156 (Nat.pow 2 142)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_142_116 : Holds (levelK k5_156 (Nat.pow 2 116) (Nat.pow 2 125) f156_142 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_142_125 : Holds (levelK k5_156 (Nat.pow 2 125) (Nat.pow 2 129) f156_142 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_142_129 : Holds (levelK k5_156 (Nat.pow 2 129) (Nat.pow 2 133) f156_142 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_142_133 : Holds (levelK k5_156 (Nat.pow 2 133) (Nat.pow 2 137) f156_142 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_142_137 : Holds (levelK k5_156 (Nat.pow 2 137) (Nat.pow 2 141) f156_142 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_142_141 : Holds (levelK k5_156 (Nat.pow 2 141) (Nat.pow 2 142) f156_142 false = false) := ⟨by decide +kernel⟩

theorem range156_142 {A : Finset ℕ} (c : Ctx A 159 156 bd_156) : ∀ a, 116 ≤ a → a < 142 → f156_142.testBit (1450+a) = true → St A 159 156 5 a (fcommon f156_142 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_142_116.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_142_125.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_142_129.out))) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_142_133.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_142_137.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_142_141.out))))

def f156_143 : Nat := fcommon f156 (Nat.pow 2 143)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_143_116 : Holds (levelK k5_156 (Nat.pow 2 116) (Nat.pow 2 125) f156_143 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_143_125 : Holds (levelK k5_156 (Nat.pow 2 125) (Nat.pow 2 130) f156_143 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_143_130 : Holds (levelK k5_156 (Nat.pow 2 130) (Nat.pow 2 134) f156_143 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_143_134 : Holds (levelK k5_156 (Nat.pow 2 134) (Nat.pow 2 138) f156_143 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_143_138 : Holds (levelK k5_156 (Nat.pow 2 138) (Nat.pow 2 142) f156_143 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_143_142 : Holds (levelK k5_156 (Nat.pow 2 142) (Nat.pow 2 143) f156_143 false = false) := ⟨by decide +kernel⟩

theorem range156_143 {A : Finset ℕ} (c : Ctx A 159 156 bd_156) : ∀ a, 116 ≤ a → a < 143 → f156_143.testBit (1450+a) = true → St A 159 156 5 a (fcommon f156_143 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_143_116.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_143_125.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_143_130.out))) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_143_134.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_143_138.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_143_142.out))))

def f156_144 : Nat := fcommon f156 (Nat.pow 2 144)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_144_116 : Holds (levelK k5_156 (Nat.pow 2 116) (Nat.pow 2 125) f156_144 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_144_125 : Holds (levelK k5_156 (Nat.pow 2 125) (Nat.pow 2 130) f156_144 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_144_130 : Holds (levelK k5_156 (Nat.pow 2 130) (Nat.pow 2 134) f156_144 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_144_134 : Holds (levelK k5_156 (Nat.pow 2 134) (Nat.pow 2 138) f156_144 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_144_138 : Holds (levelK k5_156 (Nat.pow 2 138) (Nat.pow 2 141) f156_144 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_144_141 : Holds (levelK k5_156 (Nat.pow 2 141) (Nat.pow 2 144) f156_144 false = false) := ⟨by decide +kernel⟩

theorem range156_144 {A : Finset ℕ} (c : Ctx A 159 156 bd_156) : ∀ a, 116 ≤ a → a < 144 → f156_144.testBit (1450+a) = true → St A 159 156 5 a (fcommon f156_144 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_144_116.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_144_125.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_144_130.out))) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_144_134.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_144_138.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_144_141.out))))

def f156_145 : Nat := fcommon f156 (Nat.pow 2 145)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_145_116 : Holds (levelK k5_156 (Nat.pow 2 116) (Nat.pow 2 125) f156_145 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_145_125 : Holds (levelK k5_156 (Nat.pow 2 125) (Nat.pow 2 131) f156_145 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_145_131 : Holds (levelK k5_156 (Nat.pow 2 131) (Nat.pow 2 135) f156_145 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_145_135 : Holds (levelK k5_156 (Nat.pow 2 135) (Nat.pow 2 138) f156_145 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_145_138 : Holds (levelK k5_156 (Nat.pow 2 138) (Nat.pow 2 141) f156_145 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_145_141 : Holds (levelK k5_156 (Nat.pow 2 141) (Nat.pow 2 145) f156_145 false = false) := ⟨by decide +kernel⟩

theorem range156_145 {A : Finset ℕ} (c : Ctx A 159 156 bd_156) : ∀ a, 116 ≤ a → a < 145 → f156_145.testBit (1450+a) = true → St A 159 156 5 a (fcommon f156_145 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_145_116.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_145_125.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_145_131.out))) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_145_135.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_145_138.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_145_141.out))))

def f156_146 : Nat := fcommon f156 (Nat.pow 2 146)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_146_116 : Holds (levelK k5_156 (Nat.pow 2 116) (Nat.pow 2 125) f156_146 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_146_125 : Holds (levelK k5_156 (Nat.pow 2 125) (Nat.pow 2 131) f156_146 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_146_131 : Holds (levelK k5_156 (Nat.pow 2 131) (Nat.pow 2 135) f156_146 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_146_135 : Holds (levelK k5_156 (Nat.pow 2 135) (Nat.pow 2 138) f156_146 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_146_138 : Holds (levelK k5_156 (Nat.pow 2 138) (Nat.pow 2 141) f156_146 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_146_141 : Holds (levelK k5_156 (Nat.pow 2 141) (Nat.pow 2 145) f156_146 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_146_145 : Holds (levelK k5_156 (Nat.pow 2 145) (Nat.pow 2 146) f156_146 false = false) := ⟨by decide +kernel⟩

theorem range156_146 {A : Finset ℕ} (c : Ctx A 159 156 bd_156) : ∀ a, 116 ≤ a → a < 146 → f156_146.testBit (1450+a) = true → St A 159 156 5 a (fcommon f156_146 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_146_116.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_146_125.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_146_131.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_146_135.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_146_138.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_146_141.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_146_145.out))))

def f156_147 : Nat := fcommon f156 (Nat.pow 2 147)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_147_116 : Holds (levelK k5_156 (Nat.pow 2 116) (Nat.pow 2 125) f156_147 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_147_125 : Holds (levelK k5_156 (Nat.pow 2 125) (Nat.pow 2 131) f156_147 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_147_131 : Holds (levelK k5_156 (Nat.pow 2 131) (Nat.pow 2 135) f156_147 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_147_135 : Holds (levelK k5_156 (Nat.pow 2 135) (Nat.pow 2 138) f156_147 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_147_138 : Holds (levelK k5_156 (Nat.pow 2 138) (Nat.pow 2 141) f156_147 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_147_141 : Holds (levelK k5_156 (Nat.pow 2 141) (Nat.pow 2 144) f156_147 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_147_144 : Holds (levelK k5_156 (Nat.pow 2 144) (Nat.pow 2 147) f156_147 false = false) := ⟨by decide +kernel⟩

theorem range156_147 {A : Finset ℕ} (c : Ctx A 159 156 bd_156) : ∀ a, 116 ≤ a → a < 147 → f156_147.testBit (1450+a) = true → St A 159 156 5 a (fcommon f156_147 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_147_116.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_147_125.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_147_131.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_147_135.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_147_138.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_147_141.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_147_144.out))))

def f156_148 : Nat := fcommon f156 (Nat.pow 2 148)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_148_116 : Holds (levelK k5_156 (Nat.pow 2 116) (Nat.pow 2 124) f156_148 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_148_124 : Holds (levelK k5_156 (Nat.pow 2 124) (Nat.pow 2 130) f156_148 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_148_130 : Holds (levelK k5_156 (Nat.pow 2 130) (Nat.pow 2 135) f156_148 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_148_135 : Holds (levelK k5_156 (Nat.pow 2 135) (Nat.pow 2 138) f156_148 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_148_138 : Holds (levelK k5_156 (Nat.pow 2 138) (Nat.pow 2 141) f156_148 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_148_141 : Holds (levelK k5_156 (Nat.pow 2 141) (Nat.pow 2 144) f156_148 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_148_144 : Holds (levelK k5_156 (Nat.pow 2 144) (Nat.pow 2 148) f156_148 false = false) := ⟨by decide +kernel⟩

theorem range156_148 {A : Finset ℕ} (c : Ctx A 159 156 bd_156) : ∀ a, 116 ≤ a → a < 148 → f156_148.testBit (1450+a) = true → St A 159 156 5 a (fcommon f156_148 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_148_116.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_148_124.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_148_130.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_148_135.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_148_138.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_148_141.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_148_144.out))))

def f156_149 : Nat := fcommon f156 (Nat.pow 2 149)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_149_116 : Holds (levelK k5_156 (Nat.pow 2 116) (Nat.pow 2 125) f156_149 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_149_125 : Holds (levelK k5_156 (Nat.pow 2 125) (Nat.pow 2 131) f156_149 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_149_131 : Holds (levelK k5_156 (Nat.pow 2 131) (Nat.pow 2 135) f156_149 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_149_135 : Holds (levelK k5_156 (Nat.pow 2 135) (Nat.pow 2 139) f156_149 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_149_139 : Holds (levelK k5_156 (Nat.pow 2 139) (Nat.pow 2 141) f156_149 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_149_141 : Holds (levelK k5_156 (Nat.pow 2 141) (Nat.pow 2 143) f156_149 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_149_143 : Holds (levelK k5_156 (Nat.pow 2 143) (Nat.pow 2 146) f156_149 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_149_146 : Holds (levelK k5_156 (Nat.pow 2 146) (Nat.pow 2 149) f156_149 false = false) := ⟨by decide +kernel⟩

theorem range156_149 {A : Finset ℕ} (c : Ctx A 159 156 bd_156) : ∀ a, 116 ≤ a → a < 149 → f156_149.testBit (1450+a) = true → St A 159 156 5 a (fcommon f156_149 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_149_116.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_149_125.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_149_131.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_149_135.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_149_139.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_149_141.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_149_143.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_149_146.out))))

def f156_150 : Nat := fcommon f156 (Nat.pow 2 150)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_150_116 : Holds (levelK k5_156 (Nat.pow 2 116) (Nat.pow 2 125) f156_150 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_150_125 : Holds (levelK k5_156 (Nat.pow 2 125) (Nat.pow 2 131) f156_150 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_150_131 : Holds (levelK k5_156 (Nat.pow 2 131) (Nat.pow 2 136) f156_150 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_150_136 : Holds (levelK k5_156 (Nat.pow 2 136) (Nat.pow 2 140) f156_150 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_150_140 : Holds (levelK k5_156 (Nat.pow 2 140) (Nat.pow 2 143) f156_150 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_150_143 : Holds (levelK k5_156 (Nat.pow 2 143) (Nat.pow 2 145) f156_150 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_150_145 : Holds (levelK k5_156 (Nat.pow 2 145) (Nat.pow 2 149) f156_150 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_150_149 : Holds (levelK k5_156 (Nat.pow 2 149) (Nat.pow 2 150) f156_150 false = false) := ⟨by decide +kernel⟩

theorem range156_150 {A : Finset ℕ} (c : Ctx A 159 156 bd_156) : ∀ a, 116 ≤ a → a < 150 → f156_150.testBit (1450+a) = true → St A 159 156 5 a (fcommon f156_150 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_150_116.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_150_125.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_150_131.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_150_136.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_150_140.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_150_143.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_150_145.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_150_149.out))))

def f156_151 : Nat := fcommon f156 (Nat.pow 2 151)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_151_116 : Holds (levelK k5_156 (Nat.pow 2 116) (Nat.pow 2 125) f156_151 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_151_125 : Holds (levelK k5_156 (Nat.pow 2 125) (Nat.pow 2 131) f156_151 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_151_131 : Holds (levelK k5_156 (Nat.pow 2 131) (Nat.pow 2 135) f156_151 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_151_135 : Holds (levelK k5_156 (Nat.pow 2 135) (Nat.pow 2 139) f156_151 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_151_139 : Holds (levelK k5_156 (Nat.pow 2 139) (Nat.pow 2 142) f156_151 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_151_142 : Holds (levelK k5_156 (Nat.pow 2 142) (Nat.pow 2 144) f156_151 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_151_144 : Holds (levelK k5_156 (Nat.pow 2 144) (Nat.pow 2 146) f156_151 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_151_146 : Holds (levelK k5_156 (Nat.pow 2 146) (Nat.pow 2 148) f156_151 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_151_148 : Holds (levelK k5_156 (Nat.pow 2 148) (Nat.pow 2 151) f156_151 false = false) := ⟨by decide +kernel⟩

theorem range156_151 {A : Finset ℕ} (c : Ctx A 159 156 bd_156) : ∀ a, 116 ≤ a → a < 151 → f156_151.testBit (1450+a) = true → St A 159 156 5 a (fcommon f156_151 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_151_116.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_151_125.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_151_131.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_151_135.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_151_139.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_151_142.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_151_144.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_151_146.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_151_148.out)))))

def f156_152 : Nat := fcommon f156 (Nat.pow 2 152)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_152_116 : Holds (levelK k5_156 (Nat.pow 2 116) (Nat.pow 2 124) f156_152 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_152_124 : Holds (levelK k5_156 (Nat.pow 2 124) (Nat.pow 2 130) f156_152 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_152_130 : Holds (levelK k5_156 (Nat.pow 2 130) (Nat.pow 2 134) f156_152 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_152_134 : Holds (levelK k5_156 (Nat.pow 2 134) (Nat.pow 2 138) f156_152 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_152_138 : Holds (levelK k5_156 (Nat.pow 2 138) (Nat.pow 2 141) f156_152 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_152_141 : Holds (levelK k5_156 (Nat.pow 2 141) (Nat.pow 2 144) f156_152 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_152_144 : Holds (levelK k5_156 (Nat.pow 2 144) (Nat.pow 2 146) f156_152 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_152_146 : Holds (levelK k5_156 (Nat.pow 2 146) (Nat.pow 2 148) f156_152 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_152_148 : Holds (levelK k5_156 (Nat.pow 2 148) (Nat.pow 2 149) f156_152 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_152_149 : Holds (levelK k5_156 (Nat.pow 2 149) (Nat.pow 2 152) f156_152 false = false) := ⟨by decide +kernel⟩

theorem range156_152 {A : Finset ℕ} (c : Ctx A 159 156 bd_156) : ∀ a, 116 ≤ a → a < 152 → f156_152.testBit (1450+a) = true → St A 159 156 5 a (fcommon f156_152 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_152_116.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_152_124.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_152_130.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_152_134.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_152_138.out)))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_152_141.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_152_144.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_152_146.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_152_148.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_152_149.out)))))

def f156_153 : Nat := fcommon f156 (Nat.pow 2 153)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_153_116 : Holds (levelK k5_156 (Nat.pow 2 116) (Nat.pow 2 121) f156_153 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_153_121 : Holds (levelK k5_156 (Nat.pow 2 121) (Nat.pow 2 125) f156_153 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_153_125 : Holds (levelK k5_156 (Nat.pow 2 125) (Nat.pow 2 129) f156_153 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_153_129 : Holds (levelK k5_156 (Nat.pow 2 129) (Nat.pow 2 132) f156_153 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_153_132 : Holds (levelK k5_156 (Nat.pow 2 132) (Nat.pow 2 135) f156_153 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_153_135 : Holds (levelK k5_156 (Nat.pow 2 135) (Nat.pow 2 137) f156_153 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_153_137 : Holds (levelK k5_156 (Nat.pow 2 137) (Nat.pow 2 139) f156_153 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_153_139 : Holds (levelK k5_156 (Nat.pow 2 139) (Nat.pow 2 141) f156_153 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_153_141 : Holds (levelK k5_156 (Nat.pow 2 141) (Nat.pow 2 143) f156_153 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_153_143 : Holds (levelK k5_156 (Nat.pow 2 143) (Nat.pow 2 145) f156_153 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_153_145 : Holds (levelK k5_156 (Nat.pow 2 145) (Nat.pow 2 147) f156_153 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_153_147 : Holds (levelK k5_156 (Nat.pow 2 147) (Nat.pow 2 148) f156_153 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_153_148 : Holds (levelK k5_156 (Nat.pow 2 148) (Nat.pow 2 149) f156_153 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_153_149 : Holds (levelK k5_156 (Nat.pow 2 149) (Nat.pow 2 150) f156_153 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_153_150 : Holds (levelK k5_156 (Nat.pow 2 150) (Nat.pow 2 152) f156_153 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_153_152 : Holds (levelK k5_156 (Nat.pow 2 152) (Nat.pow 2 153) f156_153 false = false) := ⟨by decide +kernel⟩

theorem range156_153 {A : Finset ℕ} (c : Ctx A 159 156 bd_156) : ∀ a, 116 ≤ a → a < 153 → f156_153.testBit (1450+a) = true → St A 159 156 5 a (fcommon f156_153 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_153_116.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_153_121.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_153_125.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_153_129.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_153_132.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_153_135.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_153_137.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_153_139.out)))) (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_153_141.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_153_143.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_153_145.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_153_147.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_153_148.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_153_149.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_153_150.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_153_152.out)))))

def f156_154 : Nat := fcommon f156 (Nat.pow 2 154)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_154_116 : Holds (levelK k5_156 (Nat.pow 2 116) (Nat.pow 2 124) f156_154 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_154_124 : Holds (levelK k5_156 (Nat.pow 2 124) (Nat.pow 2 129) f156_154 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_154_129 : Holds (levelK k5_156 (Nat.pow 2 129) (Nat.pow 2 134) f156_154 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_154_134 : Holds (levelK k5_156 (Nat.pow 2 134) (Nat.pow 2 138) f156_154 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_154_138 : Holds (levelK k5_156 (Nat.pow 2 138) (Nat.pow 2 141) f156_154 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_154_141 : Holds (levelK k5_156 (Nat.pow 2 141) (Nat.pow 2 144) f156_154 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_154_144 : Holds (levelK k5_156 (Nat.pow 2 144) (Nat.pow 2 147) f156_154 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_154_147 : Holds (levelK k5_156 (Nat.pow 2 147) (Nat.pow 2 149) f156_154 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_154_149 : Holds (levelK k5_156 (Nat.pow 2 149) (Nat.pow 2 150) f156_154 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_154_150 : Holds (levelK k5_156 (Nat.pow 2 150) (Nat.pow 2 153) f156_154 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_154_153 : Holds (levelK k5_156 (Nat.pow 2 153) (Nat.pow 2 154) f156_154 false = false) := ⟨by decide +kernel⟩

theorem range156_154 {A : Finset ℕ} (c : Ctx A 159 156 bd_156) : ∀ a, 116 ≤ a → a < 154 → f156_154.testBit (1450+a) = true → St A 159 156 5 a (fcommon f156_154 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_154_116.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_154_124.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_154_129.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_154_134.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_154_138.out)))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_154_141.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_154_144.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_154_147.out))) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_154_149.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_154_150.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_154_153.out)))))

def f156_155 : Nat := fcommon f156 (Nat.pow 2 155)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_155_116 : Holds (levelK k5_156 (Nat.pow 2 116) (Nat.pow 2 125) f156_155 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_155_125 : Holds (levelK k5_156 (Nat.pow 2 125) (Nat.pow 2 130) f156_155 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_155_130 : Holds (levelK k5_156 (Nat.pow 2 130) (Nat.pow 2 134) f156_155 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_155_134 : Holds (levelK k5_156 (Nat.pow 2 134) (Nat.pow 2 138) f156_155 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_155_138 : Holds (levelK k5_156 (Nat.pow 2 138) (Nat.pow 2 141) f156_155 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_155_141 : Holds (levelK k5_156 (Nat.pow 2 141) (Nat.pow 2 144) f156_155 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_155_144 : Holds (levelK k5_156 (Nat.pow 2 144) (Nat.pow 2 147) f156_155 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_155_147 : Holds (levelK k5_156 (Nat.pow 2 147) (Nat.pow 2 149) f156_155 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_155_149 : Holds (levelK k5_156 (Nat.pow 2 149) (Nat.pow 2 151) f156_155 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_155_151 : Holds (levelK k5_156 (Nat.pow 2 151) (Nat.pow 2 152) f156_155 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_155_152 : Holds (levelK k5_156 (Nat.pow 2 152) (Nat.pow 2 154) f156_155 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def chk156_155_154 : Holds (levelK k5_156 (Nat.pow 2 154) (Nat.pow 2 155) f156_155 false = false) := ⟨by decide +kernel⟩

theorem range156_155 {A : Finset ℕ} (c : Ctx A 159 156 bd_156) : ∀ a, 116 ≤ a → a < 155 → f156_155.testBit (1450+a) = true → St A 159 156 5 a (fcommon f156_155 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_155_116.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_155_125.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_155_130.out))) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_155_134.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_155_138.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_155_141.out)))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_155_144.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_155_147.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_155_149.out))) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_155_151.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_155_152.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) chk156_155_154.out)))))

theorem close156 {A : Finset ℕ} (c : Ctx A 159 156 bd_156) : ¬ St A 159 156 7 156 f156 :=
  start_range c (split_range (split_range (split_range (split_range (single_step c (by decide) (range156_131 c)) (split_range (single_step c (by decide) (range156_132 c)) (single_step c (by decide) (range156_133 c)))) (split_range (single_step c (by decide) (range156_134 c)) (split_range (single_step c (by decide) (range156_135 c)) (single_step c (by decide) (range156_136 c))))) (split_range (split_range (single_step c (by decide) (range156_137 c)) (split_range (single_step c (by decide) (range156_138 c)) (single_step c (by decide) (range156_139 c)))) (split_range (single_step c (by decide) (range156_140 c)) (split_range (single_step c (by decide) (range156_141 c)) (single_step c (by decide) (range156_142 c)))))) (split_range (split_range (split_range (single_step c (by decide) (range156_143 c)) (split_range (single_step c (by decide) (range156_144 c)) (single_step c (by decide) (range156_145 c)))) (split_range (single_step c (by decide) (range156_146 c)) (split_range (single_step c (by decide) (range156_147 c)) (single_step c (by decide) (range156_148 c))))) (split_range (split_range (single_step c (by decide) (range156_149 c)) (split_range (single_step c (by decide) (range156_150 c)) (single_step c (by decide) (range156_151 c)))) (split_range (split_range (single_step c (by decide) (range156_152 c)) (single_step c (by decide) (range156_153 c))) (split_range (single_step c (by decide) (range156_154 c)) (single_step c (by decide) (range156_155 c)))))))

theorem solve_M_156 {A : Finset ℕ} (hA : A ⊆ Icc 1 159) (hNA : 159 ∈ A)
    (hMA : 156 ∈ A.erase 159) (hMle : ∀ x ∈ A.erase 159, x ≤ 156) (hc : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_refute (st := stTable) (cut := cut_156) (bd := bd_156)
    hA hNA hMA hMle hc (by decide) (by decide) hcut_156 hex8_all hbd_156 close156

end OMA.SumDistinct9Fast

open Finset in
theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro a b C ha1 ha2 hb1 hb2 _ hcard hsub _ _ _ _
  obtain rfl : a = 159 := by omega
  obtain rfl : b = 156 := by omega
  have hlo (x : ℕ) (hx : x ∈ C) := (mem_Ico.mp (hsub hx)).1
  have hhi (x : ℕ) (hx : x ∈ C) := (mem_Ico.mp (hsub hx)).2
  have hsubA : insert 159 (insert 156 C) ⊆ Icc 1 159 := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · decide
    rcases mem_insert.mp hx with rfl | hx
    · decide
    exact mem_Icc.mpr ⟨hlo _ hx, by have := hhi _ hx; omega⟩
  have hN : 159 ∉ insert 156 C := by
    intro hn
    rcases mem_insert.mp hn with e | hx
    · omega
    · have := hhi _ hx
      omega
  have hM : 156 ∉ C := fun hx => (Nat.lt_irrefl _ (hhi _ hx))
  have hmax : ∀ x ∈ (insert 159 (insert 156 C)).erase 159, x ≤ 156 := by
    intro x hx
    rcases mem_erase.mp hx with ⟨hne,hx⟩
    rcases mem_insert.mp hx with he|hx
    · exact (hne he).elim
    rcases mem_insert.mp hx with rfl | hx
    · exact le_rfl
    · exact (hhi _ hx).le
  apply OMA.SumDistinct9Fast.solve_M_156 hsubA (mem_insert_self _ _)
    (mem_erase.mpr ⟨by decide, mem_insert_of_mem (mem_insert_self _ _)⟩) hmax
  simp only [card_insert_of_notMem hN, card_insert_of_notMem hM, hcard]
