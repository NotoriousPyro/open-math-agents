import OMAReductions.R_oeis_a121571_R1_H1_R1_H2_R1
import Mathlib
set_option maxRecDepth 100000 in
section

namespace OMA.A121571H2G4

open Finset

def ent : List (ℕ × ℕ) :=
  [(335381132641, 8102084853972), (328385156401, 7766703721331), (318097128001, 7438318564930), (304758098401, 7120221436929),
   (298248146641, 6815463338528), (288679469521, 6517215191887), (279342903841, 6228535722366), (267248675521, 5949192818525),
   (252688187761, 5681944143004), (241474942801, 5429255955243), (227988105361, 5187781012442), (217611987121, 4959792907081),
   (210065472241, 4742180919960), (205144679041, 4532115447719), (190899960241, 4326970768678), (188599986961, 4136070808437),
   (181824635281, 3947470821476), (175233494881, 3765646186195), (170940075601, 3590412691314), (168823196161, 3419472615713),
   (158532181921, 3250649419552), (146812351921, 3092117237631), (144924114721, 2945304885710), (141202341361, 2800380770989),
   (135754665601, 2659178429628), (130466162401, 2523423764027), (128738157601, 2392957601626), (123657019201, 2264219444025),
   (118727795761, 2140562424824), (110841719041, 2021834629063), (106302733681, 1910992910022), (104821185121, 1804690176341),
   (100469346961, 1699868991220), (96254442001, 1599399644259), (89526025681, 1503145202258), (85662167761, 1413619176577),
   (74818113841, 1327957008816), (73680216481, 1253138894975), (67122964561, 1179458678494), (64013554081, 1112335713933),
   (62001498001, 1048322159852), (58120048561, 986320661851), (56249134561, 928200613290), (52643172481, 871951478729),
   (47562811921, 819308306248), (45954068161, 771745494327), (45165175441, 725791426166), (43617904801, 680626250725),
   (40642963201, 637008345924), (38513670001, 596365382723), (37141383841, 557851712722), (35152125121, 520710328881),
   (34507149121, 485558203760), (31414372081, 451051054639), (30821664721, 419636682558), (27982932961, 388815017837),
   (25856961601, 360832084876), (24840596881, 334975123275), (22898045041, 310134526394), (21517662721, 287236481353),
   (20632736881, 265718818632), (19356878641, 245086081751), (18141126721, 225729203110), (16610312161, 207588076389),
   (15527402881, 190977764228), (14835483601, 175450361347), (14498327281, 160614877746), (12897917761, 146116550465),
   (12003612721, 133218632704), (10098039121, 121215019983), (9597924961, 111116980862), (9354951841, 101519055901),
   (8882874001, 92164104060), (7370050801, 83281230059), (6414247921, 75911179258), (6234839521, 69496931337),
   (5887339441, 63262091816), (5393580481, 57374752375), (5236114321, 51981171894), (4784350561, 46745057573),
   (4362470401, 41960707012), (3969126001, 37598236611), (3373402561, 33629110610), (3262808641, 30255708049),
   (2947295521, 26992899408), (2750058481, 24045603887), (2655237841, 21295545406), (2472973441, 18640307565),
   (1982119441, 16167334124), (1568239201, 14185214683), (1506138481, 12616975482), (1387488001, 11110837001),
   (1330863361, 9723349000), (1073283121, 8392485639), (1026625681, 7319202518), (895745041, 6292576837),
   (777796321, 5396831796), (705911761, 4619035475), (607573201, 3913123714), (519885601, 3305550513),
   (492884401, 2785664912), (373301041, 2292780511), (352275361, 1919479470), (294499921, 1567204109),
   (260144641, 1272704188), (163047361, 1012559547), (141158161, 849512186), (131079601, 708354025),
   (112550881, 577274424), (104060401, 464723543), (88529281, 360663142), (62742241, 272133861),
   (47458321, 209391620), (38950081, 161933299), (28398241, 122983218), (25411681, 94584977),
   (20151121, 69173296), (13845841, 49022175), (12117361, 35176334), (7890481, 23058973),
   (4879681, 15168492), (3418801, 10288811), (2825761, 6870010), (1874161, 4044249),
   (923521, 2170088), (707281, 1246567), (279841, 539286), (130321, 259445),
   (83521, 129124), (28561, 45603), (14641, 17042), (2401, 2401)]

def vals : List ℕ := ent.map Prod.fst

noncomputable def csum (l : List (ℕ × ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ _ => x.2) l

noncomputable def mem1 (t : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => cond (Nat.beq x.1 t) true (cond (Nat.blt x.1 t) false ih)) l

/-- Is there a `k`-element subset of the first coordinates of `l` with sum `t`? `d` is `l.drop k`. -/
def filt (t : ℕ) : Bool :=
  Nat.beq (((523 : ℕ) >>> (t % 13)) % 2) 1 && Nat.beq (((73747 : ℕ) >>> (t % 17)) % 2) 1 &&
    Nat.beq (((59834499 : ℕ) >>> (t % 29)) % 2) 1

noncomputable def force (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (m + 1)) n

theorem force_eq (n : ℕ) (f : ℕ → Bool) : force n f = f n := by cases n <;> rfl

noncomputable def go (l : List (ℕ × ℕ)) : List (ℕ × ℕ) → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => List (ℕ × ℕ) → ℕ → ℕ → Bool)
    (fun _ k t => Nat.beq k 0 && Nat.beq t 0)
    (fun x r ih d k t =>
      List.rec (motive := fun _ => Bool)
        (cond (Nat.beq k 0) (Nat.beq t 0)
          (cond (Nat.blt (x.2 - 0) t) false
            (cond (Nat.beq k 1) (cond (filt t) (mem1 t (x :: r)) false)
              ((Nat.ble x.1 t && force (t - x.1) (fun t' => force (k - 1) (fun k' => ih [] k' t'))) ||
                ih [] k t))))
        (fun dh dt _ =>
          cond (Nat.beq k 0) (Nat.beq t 0)
            (cond (Nat.blt (x.2 - dh.2) t) false
              (cond (Nat.beq k 1) (cond (filt t) (mem1 t (x :: r)) false)
                ((Nat.ble x.1 t && force (t - x.1) (fun t' => force (k - 1) (fun k' => ih (dh :: dt) k' t'))) ||
                  ih dt k t)))) d) l

theorem csum_cons (x : ℕ × ℕ) (r : List (ℕ × ℕ)) : csum (x :: r) = x.2 := rfl

theorem mem1_cons (t : ℕ) (x : ℕ × ℕ) (r : List (ℕ × ℕ)) :
    mem1 t (x :: r) = cond (Nat.beq x.1 t) true (cond (Nat.blt x.1 t) false (mem1 t r)) := rfl

theorem go_cons (x : ℕ × ℕ) (r d : List (ℕ × ℕ)) (k t : ℕ) : go (x :: r) d k t =
    cond (Nat.beq k 0) (Nat.beq t 0)
      (cond (Nat.blt (x.2 - csum d) t) false
        (cond (Nat.beq k 1) (cond (filt t) (mem1 t (x :: r)) false)
          ((Nat.ble x.1 t && go r d (k - 1) (t - x.1)) || go r d.tail k t))) := by
  have e : go (x :: r) d k t = cond (Nat.beq k 0) (Nat.beq t 0)
      (cond (Nat.blt (x.2 - csum d) t) false
        (cond (Nat.beq k 1) (cond (filt t) (mem1 t (x :: r)) false)
          ((Nat.ble x.1 t && force (t - x.1) (fun t' => force (k - 1) (fun k' => go r d k' t'))) ||
            go r d.tail k t))) := by
    cases d <;> rfl
  rw [e, force_eq, force_eq]

theorem mem1_sound : ∀ (l : List (ℕ × ℕ)), (l.map Prod.fst).Pairwise (· > ·) →
    ∀ t, t ∈ l.map Prod.fst → mem1 t l = true := by
  intro l
  induction l with
  | nil => intro _ t ht; simp at ht
  | cons x r ih =>
    intro hpw t ht
    rw [List.map_cons, List.pairwise_cons] at hpw
    rw [mem1_cons]
    by_cases hx : x.1 = t
    · have h0 : Nat.beq x.1 t = true := by rw [Nat.beq_eq]; exact hx
      rw [h0]; rfl
    · have htr : t ∈ r.map Prod.fst := by
        rw [List.map_cons, List.mem_cons] at ht
        rcases ht with h | h
        · exact absurd h.symm hx
        · exact h
      have hlt : t < x.1 := hpw.1 t htr
      have h1 : Nat.beq x.1 t = false := by
        rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega
      have h2 : Nat.blt x.1 t = false := by
        rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega
      rw [h1, h2]
      exact ih hpw.2 t htr

theorem take_succ_sum_le (w : List ℕ) (a c : ℕ) (hw : ∀ b ∈ w, b ≤ a) :
    (w.take (c + 1)).sum ≤ a + (w.take c).sum := by
  rw [List.take_add_one, List.sum_append]
  have : (w[c]?.toList).sum ≤ a := by
    cases h : w[c]? with
    | none => simp
    | some b =>
      simp only [Option.toList_some, List.sum_cons, List.sum_nil, add_zero]
      exact hw b (List.mem_of_getElem? h)
  omega

theorem topk : ∀ (v : List ℕ), v.Pairwise (· > ·) → ∀ S : Finset ℕ, S ⊆ v.toFinset →
    S.sum id ≤ (v.take S.card).sum := by
  intro v
  induction v with
  | nil =>
    intro _ S hS
    have : S = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]; intro hx; simpa using hS hx
    subst this; simp
  | cons a w ih =>
    intro hpw S hS
    rw [List.pairwise_cons] at hpw
    by_cases ha : a ∈ S
    · have hsub : S.erase a ⊆ w.toFinset := by
        intro x hx
        obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
        have := hS hx
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at this
        rcases this with h | h
        · exact absurd h hne
        · exact List.mem_toFinset.mpr h
      have hc : S.card = (S.erase a).card + 1 := (Finset.card_erase_add_one ha).symm
      have hs : S.sum id = a + (S.erase a).sum id := by
        rw [← Finset.add_sum_erase S id ha]; rfl
      rw [hs, hc, List.take_succ_cons, List.sum_cons]
      have := ih hpw.2 (S.erase a) hsub
      omega
    · have hsub : S ⊆ w.toFinset := by
        intro x hx
        have := hS hx
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at this
        rcases this with h | h
        · exact absurd (h ▸ hx) ha
        · exact List.mem_toFinset.mpr h
      have h1 := ih hpw.2 S hsub
      rcases Nat.eq_zero_or_pos S.card with h0 | hpos
      · rw [h0] at h1 ⊢; simpa using h1
      · obtain ⟨c, hc⟩ : ∃ c, S.card = c + 1 := ⟨S.card - 1, by omega⟩
        rw [hc] at h1 ⊢
        rw [List.take_succ_cons, List.sum_cons]
        have := take_succ_sum_le w a c (fun b hb => le_of_lt (hpw.1 b hb))
        omega

theorem sound : ∀ (l : List (ℕ × ℕ)), (l.map Prod.fst).Pairwise (· > ·) →
    (∀ j, csum (l.drop j) = ((l.drop j).map Prod.fst).sum) →
    (∀ v ∈ l.map Prod.fst, filt v = true) →
    ∀ S : Finset ℕ, S ⊆ (l.map Prod.fst).toFinset →
      go l (l.drop S.card) S.card (S.sum id) = true := by
  intro l
  induction l with
  | nil =>
    intro _ _ _ S hS
    have : S = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]; intro hx; simpa using hS hx
    subst this; rfl
  | cons x r ih =>
    intro hpw hc hf S hS
    have hpw' := hpw
    rw [List.map_cons, List.pairwise_cons] at hpw'
    have hcr : ∀ j, csum (r.drop j) = ((r.drop j).map Prod.fst).sum := fun j => hc (j + 1)
    rw [go_cons]
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [Finset.card_eq_zero.mp h0]; rfl
    have hk0 : Nat.beq S.card 0 = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega
    rw [hk0, cond_false]
    -- the bound
    have hb : S.sum id ≤ x.2 - csum ((x :: r).drop S.card) := by
      have e0 := hc 0
      have ek := hc S.card
      simp only [List.drop_zero, csum_cons] at e0
      rw [ek, e0, List.map_drop, ← List.sum_take_add_sum_drop ((x :: r).map Prod.fst) S.card]
      have := topk _ hpw S hS
      omega
    have hblt : Nat.blt (x.2 - csum ((x :: r).drop S.card)) (S.sum id) = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega
    rw [hblt, cond_false]
    by_cases hk1 : S.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hk1
      rw [show Nat.beq ({a} : Finset ℕ).card 1 = true by simp, cond_true]
      simp only [Finset.sum_singleton, id]
      have ha := List.mem_toFinset.mp (hS (Finset.mem_singleton_self a))
      rw [hf a ha, cond_true]
      exact mem1_sound (x :: r) hpw a ha
    have hk1' : Nat.beq S.card 1 = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega
    rw [hk1', cond_false]
    obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := ⟨S.card - 1, by omega⟩
    by_cases hx : x.1 ∈ S
    · have hsub : S.erase x.1 ⊆ (r.map Prod.fst).toFinset := by
        intro y hy
        obtain ⟨hne, hy⟩ := Finset.mem_erase.mp hy
        have := hS hy
        simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert] at this
        rcases this with h | h
        · exact absurd h hne
        · exact h
      have hce : (S.erase x.1).card = k := by rw [Finset.card_erase_of_mem hx, hk]; rfl
      have hs : S.sum id = x.1 + (S.erase x.1).sum id := by
        rw [← Finset.add_sum_erase S id hx]; rfl
      have hfr : ∀ v ∈ r.map Prod.fst, filt v = true := fun v hv => hf v (by simp only [List.map_cons, List.mem_cons]; exact Or.inr hv)
      have hrec := ih hpw'.2 hcr hfr (S.erase x.1) hsub
      rw [hce] at hrec
      have hble : Nat.ble x.1 (S.sum id) = true := by rw [Nat.ble_eq]; omega
      rw [hble, Bool.true_and, hk, show k + 1 - 1 = k from rfl, List.drop_succ_cons,
        show S.sum id - x.1 = (S.erase x.1).sum id by omega, hrec, Bool.true_or]
    · have hsub : S ⊆ (r.map Prod.fst).toFinset := by
        intro y hy
        have := hS hy
        simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert] at this
        rcases this with h | h
        · exact absurd (h ▸ hy) hx
        · exact h
      have hfr : ∀ v ∈ r.map Prod.fst, filt v = true := fun v hv => hf v (by simp only [List.map_cons, List.mem_cons]; exact Or.inr hv)
      have hrec := ih hpw'.2 hcr hfr S hsub
      rw [hk] at hrec ⊢
      rw [List.drop_succ_cons, List.tail_drop, hrec, Bool.or_true]

theorem step (x : ℕ × ℕ) (r d : List (ℕ × ℕ)) (k t : ℕ) (hk : 2 ≤ k)
    (h1 : Nat.ble x.1 t = true → go r d (k - 1) (t - x.1) = false)
    (h2 : go r d.tail k t = false) : go (x :: r) d k t = false := by
  rw [go_cons]
  have hk0 : Nat.beq k 0 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega
  have hk1 : Nat.beq k 1 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega
  rw [hk0, hk1, h2]
  cases hb : Nat.ble x.1 t
  · simp
  · simp [h1 hb]

theorem g5 : go (ent.drop 57) (ent.drop 62) 5 29876723285 = false := by decide +kernel

theorem g6 : go (ent.drop 57) (ent.drop 63) 6 55733684886 = false := by decide +kernel

theorem g4 : go (ent.drop 56) (ent.drop 62) 6 55733684886 = false := by
  rw [show ent.drop 56 = (25856961601, 360832084876) :: ent.drop 57 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g5) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g6)

theorem g8 : go (ent.drop 57) (ent.drop 63) 6 57859656246 = false := by decide +kernel

theorem g10 : go (ent.drop 58) (ent.drop 64) 6 58876020966 = false := by decide +kernel

theorem g11 : go (ent.drop 58) (ent.drop 65) 7 83716617847 = false := by decide +kernel

theorem g9 : go (ent.drop 57) (ent.drop 64) 7 83716617847 = false := by
  rw [show ent.drop 57 = (24840596881, 334975123275) :: ent.drop 58 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g10) (by rw [show (ent.drop 64).tail = ent.drop 65 from rfl]; exact g11)

theorem g7 : go (ent.drop 56) (ent.drop 63) 7 83716617847 = false := by
  rw [show ent.drop 56 = (25856961601, 360832084876) :: ent.drop 57 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g8) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g9)

theorem g3 : go (ent.drop 55) (ent.drop 62) 7 83716617847 = false := by
  rw [show ent.drop 55 = (27982932961, 388815017837) :: ent.drop 56 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g4) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g7)

theorem g14 : go (ent.drop 57) (ent.drop 63) 6 60698388006 = false := by decide +kernel

theorem g16 : go (ent.drop 58) (ent.drop 64) 6 61714752726 = false := by decide +kernel

theorem g17 : go (ent.drop 58) (ent.drop 65) 7 86555349607 = false := by decide +kernel

theorem g15 : go (ent.drop 57) (ent.drop 64) 7 86555349607 = false := by
  rw [show ent.drop 57 = (24840596881, 334975123275) :: ent.drop 58 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g16) (by rw [show (ent.drop 64).tail = ent.drop 65 from rfl]; exact g17)

theorem g13 : go (ent.drop 56) (ent.drop 63) 7 86555349607 = false := by
  rw [show ent.drop 56 = (25856961601, 360832084876) :: ent.drop 57 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g14) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g15)

theorem g19 : go (ent.drop 57) (ent.drop 64) 7 88681320967 = false := by decide +kernel

theorem g20 : go (ent.drop 57) (ent.drop 65) 8 114538282568 = false := by decide +kernel

theorem g18 : go (ent.drop 56) (ent.drop 64) 8 114538282568 = false := by
  rw [show ent.drop 56 = (25856961601, 360832084876) :: ent.drop 57 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g19) (by rw [show (ent.drop 64).tail = ent.drop 65 from rfl]; exact g20)

theorem g12 : go (ent.drop 55) (ent.drop 63) 8 114538282568 = false := by
  rw [show ent.drop 55 = (27982932961, 388815017837) :: ent.drop 56 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g13) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g18)

theorem g2 : go (ent.drop 54) (ent.drop 62) 8 114538282568 = false := by
  rw [show ent.drop 54 = (30821664721, 419636682558) :: ent.drop 55 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g3) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g12)

theorem g24 : go (ent.drop 57) (ent.drop 63) 6 61291095366 = false := by decide +kernel

theorem g25 : go (ent.drop 57) (ent.drop 64) 7 87148056967 = false := by decide +kernel

theorem g23 : go (ent.drop 56) (ent.drop 63) 7 87148056967 = false := by
  rw [show ent.drop 56 = (25856961601, 360832084876) :: ent.drop 57 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g24) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g25)

theorem g27 : go (ent.drop 57) (ent.drop 64) 7 89274028327 = false := by decide +kernel

theorem g28 : go (ent.drop 57) (ent.drop 65) 8 115130989928 = false := by decide +kernel

theorem g26 : go (ent.drop 56) (ent.drop 64) 8 115130989928 = false := by
  rw [show ent.drop 56 = (25856961601, 360832084876) :: ent.drop 57 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g27) (by rw [show (ent.drop 64).tail = ent.drop 65 from rfl]; exact g28)

theorem g22 : go (ent.drop 55) (ent.drop 63) 8 115130989928 = false := by
  rw [show ent.drop 55 = (27982932961, 388815017837) :: ent.drop 56 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g23) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g26)

theorem g30 : go (ent.drop 56) (ent.drop 64) 8 117969721688 = false := by decide +kernel

theorem g31 : go (ent.drop 56) (ent.drop 65) 9 145952654649 = false := by decide +kernel

theorem g29 : go (ent.drop 55) (ent.drop 64) 9 145952654649 = false := by
  rw [show ent.drop 55 = (27982932961, 388815017837) :: ent.drop 56 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g30) (by rw [show (ent.drop 64).tail = ent.drop 65 from rfl]; exact g31)

theorem g21 : go (ent.drop 54) (ent.drop 63) 9 145952654649 = false := by
  rw [show ent.drop 54 = (30821664721, 419636682558) :: ent.drop 55 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g22) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g29)

theorem g1 : go (ent.drop 53) (ent.drop 62) 9 145952654649 = false := by
  rw [show ent.drop 53 = (31414372081, 451051054639) :: ent.drop 54 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g2) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g21)

theorem g36 : go (ent.drop 57) (ent.drop 63) 6 64383872406 = false := by decide +kernel

theorem g37 : go (ent.drop 57) (ent.drop 64) 7 90240834007 = false := by decide +kernel

theorem g35 : go (ent.drop 56) (ent.drop 63) 7 90240834007 = false := by
  rw [show ent.drop 56 = (25856961601, 360832084876) :: ent.drop 57 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g36) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g37)

theorem g38 : go (ent.drop 56) (ent.drop 64) 8 118223766968 = false := by decide +kernel

theorem g34 : go (ent.drop 55) (ent.drop 63) 8 118223766968 = false := by
  rw [show ent.drop 55 = (27982932961, 388815017837) :: ent.drop 56 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g35) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g38)

theorem g39 : go (ent.drop 55) (ent.drop 64) 9 149045431689 = false := by decide +kernel

theorem g33 : go (ent.drop 54) (ent.drop 63) 9 149045431689 = false := by
  rw [show ent.drop 54 = (30821664721, 419636682558) :: ent.drop 55 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g34) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g39)

theorem g40 : go (ent.drop 54) (ent.drop 64) 10 180459803770 = false := by decide +kernel

theorem g32 : go (ent.drop 53) (ent.drop 63) 10 180459803770 = false := by
  rw [show ent.drop 53 = (31414372081, 451051054639) :: ent.drop 54 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g33) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g40)

theorem g0 : go (ent.drop 52) (ent.drop 62) 10 180459803770 = false := by
  rw [show ent.drop 52 = (34507149121, 485558203760) :: ent.drop 53 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g1) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g32)

theorem g45 : go (ent.drop 57) (ent.drop 62) 5 29231747285 = false := by decide +kernel

theorem g46 : go (ent.drop 57) (ent.drop 63) 6 55088708886 = false := by decide +kernel

theorem g44 : go (ent.drop 56) (ent.drop 62) 6 55088708886 = false := by
  rw [show ent.drop 56 = (25856961601, 360832084876) :: ent.drop 57 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g45) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g46)

theorem g48 : go (ent.drop 57) (ent.drop 63) 6 57214680246 = false := by decide +kernel

theorem g50 : go (ent.drop 58) (ent.drop 64) 6 58231044966 = false := by decide +kernel

theorem g51 : go (ent.drop 58) (ent.drop 65) 7 83071641847 = false := by decide +kernel

theorem g49 : go (ent.drop 57) (ent.drop 64) 7 83071641847 = false := by
  rw [show ent.drop 57 = (24840596881, 334975123275) :: ent.drop 58 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g50) (by rw [show (ent.drop 64).tail = ent.drop 65 from rfl]; exact g51)

theorem g47 : go (ent.drop 56) (ent.drop 63) 7 83071641847 = false := by
  rw [show ent.drop 56 = (25856961601, 360832084876) :: ent.drop 57 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g48) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g49)

theorem g43 : go (ent.drop 55) (ent.drop 62) 7 83071641847 = false := by
  rw [show ent.drop 55 = (27982932961, 388815017837) :: ent.drop 56 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g44) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g47)

theorem g54 : go (ent.drop 57) (ent.drop 63) 6 60053412006 = false := by decide +kernel

theorem g56 : go (ent.drop 58) (ent.drop 64) 6 61069776726 = false := by decide +kernel

theorem g57 : go (ent.drop 58) (ent.drop 65) 7 85910373607 = false := by decide +kernel

theorem g55 : go (ent.drop 57) (ent.drop 64) 7 85910373607 = false := by
  rw [show ent.drop 57 = (24840596881, 334975123275) :: ent.drop 58 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g56) (by rw [show (ent.drop 64).tail = ent.drop 65 from rfl]; exact g57)

theorem g53 : go (ent.drop 56) (ent.drop 63) 7 85910373607 = false := by
  rw [show ent.drop 56 = (25856961601, 360832084876) :: ent.drop 57 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g54) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g55)

theorem g59 : go (ent.drop 57) (ent.drop 64) 7 88036344967 = false := by decide +kernel

theorem g60 : go (ent.drop 57) (ent.drop 65) 8 113893306568 = false := by decide +kernel

theorem g58 : go (ent.drop 56) (ent.drop 64) 8 113893306568 = false := by
  rw [show ent.drop 56 = (25856961601, 360832084876) :: ent.drop 57 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g59) (by rw [show (ent.drop 64).tail = ent.drop 65 from rfl]; exact g60)

theorem g52 : go (ent.drop 55) (ent.drop 63) 8 113893306568 = false := by
  rw [show ent.drop 55 = (27982932961, 388815017837) :: ent.drop 56 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g53) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g58)

theorem g42 : go (ent.drop 54) (ent.drop 62) 8 113893306568 = false := by
  rw [show ent.drop 54 = (30821664721, 419636682558) :: ent.drop 55 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g43) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g52)

theorem g64 : go (ent.drop 57) (ent.drop 63) 6 60646119366 = false := by decide +kernel

theorem g66 : go (ent.drop 58) (ent.drop 64) 6 61662484086 = false := by decide +kernel

theorem g67 : go (ent.drop 58) (ent.drop 65) 7 86503080967 = false := by decide +kernel

theorem g65 : go (ent.drop 57) (ent.drop 64) 7 86503080967 = false := by
  rw [show ent.drop 57 = (24840596881, 334975123275) :: ent.drop 58 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g66) (by rw [show (ent.drop 64).tail = ent.drop 65 from rfl]; exact g67)

theorem g63 : go (ent.drop 56) (ent.drop 63) 7 86503080967 = false := by
  rw [show ent.drop 56 = (25856961601, 360832084876) :: ent.drop 57 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g64) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g65)

theorem g69 : go (ent.drop 57) (ent.drop 64) 7 88629052327 = false := by decide +kernel

theorem g70 : go (ent.drop 57) (ent.drop 65) 8 114486013928 = false := by decide +kernel

theorem g68 : go (ent.drop 56) (ent.drop 64) 8 114486013928 = false := by
  rw [show ent.drop 56 = (25856961601, 360832084876) :: ent.drop 57 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g69) (by rw [show (ent.drop 64).tail = ent.drop 65 from rfl]; exact g70)

theorem g62 : go (ent.drop 55) (ent.drop 63) 8 114486013928 = false := by
  rw [show ent.drop 55 = (27982932961, 388815017837) :: ent.drop 56 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g63) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g68)

theorem g72 : go (ent.drop 56) (ent.drop 64) 8 117324745688 = false := by decide +kernel

theorem g73 : go (ent.drop 56) (ent.drop 65) 9 145307678649 = false := by decide +kernel

theorem g71 : go (ent.drop 55) (ent.drop 64) 9 145307678649 = false := by
  rw [show ent.drop 55 = (27982932961, 388815017837) :: ent.drop 56 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g72) (by rw [show (ent.drop 64).tail = ent.drop 65 from rfl]; exact g73)

theorem g61 : go (ent.drop 54) (ent.drop 63) 9 145307678649 = false := by
  rw [show ent.drop 54 = (30821664721, 419636682558) :: ent.drop 55 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g62) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g71)

theorem g41 : go (ent.drop 53) (ent.drop 62) 9 145307678649 = false := by
  rw [show ent.drop 53 = (31414372081, 451051054639) :: ent.drop 54 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g42) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g61)

theorem g77 : go (ent.drop 57) (ent.drop 62) 5 26138970245 = false := by decide +kernel

theorem g79 : go (ent.drop 58) (ent.drop 63) 5 27155334965 = false := by decide +kernel

theorem g80 : go (ent.drop 58) (ent.drop 64) 6 51995931846 = false := by decide +kernel

theorem g78 : go (ent.drop 57) (ent.drop 63) 6 51995931846 = false := by
  rw [show ent.drop 57 = (24840596881, 334975123275) :: ent.drop 58 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g79) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g80)

theorem g76 : go (ent.drop 56) (ent.drop 62) 6 51995931846 = false := by
  rw [show ent.drop 56 = (25856961601, 360832084876) :: ent.drop 57 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g77) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g78)

theorem g82 : go (ent.drop 57) (ent.drop 63) 6 54121903206 = false := by decide +kernel

theorem g84 : go (ent.drop 58) (ent.drop 64) 6 55138267926 = false := by decide +kernel

theorem g86 : go (ent.drop 59) (ent.drop 65) 6 57080819766 = false := by decide +kernel

theorem g87 : go (ent.drop 59) (ent.drop 66) 7 79978864807 = false := by decide +kernel

theorem g85 : go (ent.drop 58) (ent.drop 65) 7 79978864807 = false := by
  rw [show ent.drop 58 = (22898045041, 310134526394) :: ent.drop 59 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g86) (by rw [show (ent.drop 65).tail = ent.drop 66 from rfl]; exact g87)

theorem g83 : go (ent.drop 57) (ent.drop 64) 7 79978864807 = false := by
  rw [show ent.drop 57 = (24840596881, 334975123275) :: ent.drop 58 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g84) (by rw [show (ent.drop 64).tail = ent.drop 65 from rfl]; exact g85)

theorem g81 : go (ent.drop 56) (ent.drop 63) 7 79978864807 = false := by
  rw [show ent.drop 56 = (25856961601, 360832084876) :: ent.drop 57 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g82) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g83)

theorem g75 : go (ent.drop 55) (ent.drop 62) 7 79978864807 = false := by
  rw [show ent.drop 55 = (27982932961, 388815017837) :: ent.drop 56 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g76) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g81)

theorem g90 : go (ent.drop 57) (ent.drop 63) 6 56960634966 = false := by decide +kernel

theorem g92 : go (ent.drop 58) (ent.drop 64) 6 57976999686 = false := by decide +kernel

theorem g93 : go (ent.drop 58) (ent.drop 65) 7 82817596567 = false := by decide +kernel

theorem g91 : go (ent.drop 57) (ent.drop 64) 7 82817596567 = false := by
  rw [show ent.drop 57 = (24840596881, 334975123275) :: ent.drop 58 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g92) (by rw [show (ent.drop 64).tail = ent.drop 65 from rfl]; exact g93)

theorem g89 : go (ent.drop 56) (ent.drop 63) 7 82817596567 = false := by
  rw [show ent.drop 56 = (25856961601, 360832084876) :: ent.drop 57 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g90) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g91)

theorem g96 : go (ent.drop 58) (ent.drop 64) 6 60102971046 = false := by decide +kernel

theorem g97 : go (ent.drop 58) (ent.drop 65) 7 84943567927 = false := by decide +kernel

theorem g95 : go (ent.drop 57) (ent.drop 64) 7 84943567927 = false := by
  rw [show ent.drop 57 = (24840596881, 334975123275) :: ent.drop 58 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g96) (by rw [show (ent.drop 64).tail = ent.drop 65 from rfl]; exact g97)

theorem g98 : go (ent.drop 57) (ent.drop 65) 8 110800529528 = false := by decide +kernel

theorem g94 : go (ent.drop 56) (ent.drop 64) 8 110800529528 = false := by
  rw [show ent.drop 56 = (25856961601, 360832084876) :: ent.drop 57 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g95) (by rw [show (ent.drop 64).tail = ent.drop 65 from rfl]; exact g98)

theorem g88 : go (ent.drop 55) (ent.drop 63) 8 110800529528 = false := by
  rw [show ent.drop 55 = (27982932961, 388815017837) :: ent.drop 56 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g89) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g94)

theorem g74 : go (ent.drop 54) (ent.drop 62) 8 110800529528 = false := by
  rw [show ent.drop 54 = (30821664721, 419636682558) :: ent.drop 55 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g75) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g88)

theorem g101 : go (ent.drop 57) (ent.drop 62) 5 25546262885 = false := by decide +kernel

theorem g103 : go (ent.drop 58) (ent.drop 63) 5 26562627605 = false := by decide +kernel

theorem g104 : go (ent.drop 58) (ent.drop 64) 6 51403224486 = false := by decide +kernel

theorem g102 : go (ent.drop 57) (ent.drop 63) 6 51403224486 = false := by
  rw [show ent.drop 57 = (24840596881, 334975123275) :: ent.drop 58 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g103) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g104)

theorem g100 : go (ent.drop 56) (ent.drop 62) 6 51403224486 = false := by
  rw [show ent.drop 56 = (25856961601, 360832084876) :: ent.drop 57 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g101) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g102)

theorem g106 : go (ent.drop 57) (ent.drop 63) 6 53529195846 = false := by decide +kernel

theorem g108 : go (ent.drop 58) (ent.drop 64) 6 54545560566 = false := by decide +kernel

theorem g110 : go (ent.drop 59) (ent.drop 65) 6 56488112406 = false := by decide +kernel

theorem g111 : go (ent.drop 59) (ent.drop 66) 7 79386157447 = false := by decide +kernel

theorem g109 : go (ent.drop 58) (ent.drop 65) 7 79386157447 = false := by
  rw [show ent.drop 58 = (22898045041, 310134526394) :: ent.drop 59 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g110) (by rw [show (ent.drop 65).tail = ent.drop 66 from rfl]; exact g111)

theorem g107 : go (ent.drop 57) (ent.drop 64) 7 79386157447 = false := by
  rw [show ent.drop 57 = (24840596881, 334975123275) :: ent.drop 58 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g108) (by rw [show (ent.drop 64).tail = ent.drop 65 from rfl]; exact g109)

theorem g105 : go (ent.drop 56) (ent.drop 63) 7 79386157447 = false := by
  rw [show ent.drop 56 = (25856961601, 360832084876) :: ent.drop 57 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g106) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g107)

theorem g99 : go (ent.drop 55) (ent.drop 62) 7 79386157447 = false := by
  rw [show ent.drop 55 = (27982932961, 388815017837) :: ent.drop 56 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g100) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g105)

theorem g113 : go (ent.drop 57) (ent.drop 62) 5 22707531125 = false := by decide +kernel

theorem g115 : go (ent.drop 58) (ent.drop 63) 5 23723895845 = false := by decide +kernel

theorem g117 : go (ent.drop 59) (ent.drop 64) 5 25666447685 = false := by decide +kernel

theorem g118 : go (ent.drop 59) (ent.drop 65) 6 48564492726 = false := by decide +kernel

theorem g116 : go (ent.drop 58) (ent.drop 64) 6 48564492726 = false := by
  rw [show ent.drop 58 = (22898045041, 310134526394) :: ent.drop 59 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g117) (by rw [show (ent.drop 64).tail = ent.drop 65 from rfl]; exact g118)

theorem g114 : go (ent.drop 57) (ent.drop 63) 6 48564492726 = false := by
  rw [show ent.drop 57 = (24840596881, 334975123275) :: ent.drop 58 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g115) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g116)

theorem g112 : go (ent.drop 56) (ent.drop 62) 6 48564492726 = false := by
  rw [show ent.drop 56 = (25856961601, 360832084876) :: ent.drop 57 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g113) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g114)

theorem g119 : go (ent.drop 57) (ent.drop 62) 5 20581559765 = false := by decide +kernel

theorem g120 : go (ent.drop 58) (ent.drop 62) 4 0 = false := by decide +kernel

theorem g121 : go (ent.drop 59) (ent.drop 62) 3 0 = false := by decide +kernel

theorem g122 : go (ent.drop 60) (ent.drop 62) 2 0 = false := by decide +kernel

theorem g123 : go (ent.drop 61) (ent.drop 62) 1 0 = false := by decide +kernel

theorem pw : vals.Pairwise (· > ·) := by decide +kernel

theorem hcs : ∀ j, csum (ent.drop j) = ((ent.drop j).map Prod.fst).sum := by
  have h : ∀ j < 133, csum (ent.drop j) = ((ent.drop j).map Prod.fst).sum := by decide +kernel
  intro j
  rcases Nat.lt_or_ge j 133 with hj | hj
  · exact h j hj
  · rw [List.drop_eq_nil_of_le (by rw [show ent.length = 132 from rfl]; omega)]; rfl

theorem hfil : ∀ v ∈ vals, filt v = true := by decide +kernel

theorem len_vals : vals.length = 132 := by decide +kernel

theorem pow_mem : ∀ x < 764, 7 ≤ x → x ^ 4 ∉ vals →
    ∃ d ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23], d < x ∧ x % d = 0 := by
  decide +kernel

theorem card_F : vals.toFinset.card = 132 := by decide +kernel

theorem sum_F : vals.toFinset.sum id = 8102084853972 := by
  rw [List.sum_toFinset _ (List.Pairwise.nodup (r := (· > ·)) pw)]
  decide +kernel

theorem branch (j : ℕ) (hj : j < 132) (W : Finset ℕ) (hWF : W ⊆ vals.toFinset) (hc : W.card = 61)
    (hpre : ∀ i < j, vals.getD i 0 ∈ W) (hnot : vals.getD j 0 ∉ W) :
    go (ent.drop (j + 1)) (ent.drop 62) (61 - j) (W.sum id - (vals.take j).sum) = true := by
  have hnd : vals.Nodup := List.Pairwise.nodup (r := (· > ·)) pw
  have hP : (vals.take j).toFinset ⊆ W := by
    intro x hx
    rw [List.mem_toFinset, List.mem_iff_getElem] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [List.length_take] at hi
    have := hpre i (by omega)
    rwa [List.getElem_take, ← List.getD_eq_getElem (d := 0)]
  have hPc : (vals.take j).toFinset.card = j := by
    rw [List.toFinset_card_of_nodup ((List.take_sublist _ _).nodup hnd), List.length_take, len_vals]
    omega
  have hj61 : j ≤ 61 := by have := Finset.card_le_card hP; omega
  have hPs : (vals.take j).toFinset.sum id = (vals.take j).sum := by
    rw [List.sum_toFinset _ ((List.take_sublist _ _).nodup hnd)]; simp
  have hsub : W \ (vals.take j).toFinset ⊆ ((ent.drop (j + 1)).map Prod.fst).toFinset := by
    intro x hx
    obtain ⟨hxW, hxP⟩ := Finset.mem_sdiff.mp hx
    have hxv := List.mem_toFinset.mp (hWF hxW)
    rw [List.mem_toFinset, List.map_drop]
    rw [← List.take_append_drop j vals, List.mem_append] at hxv
    rcases hxv with h | h
    · exact absurd (List.mem_toFinset.mpr h) hxP
    · rw [List.drop_eq_getElem_cons (by rw [len_vals]; omega), List.mem_cons] at h
      rcases h with h | h
      · exfalso; apply hnot; rw [List.getD_eq_getElem (hn := by rw [len_vals]; omega)]; rwa [← h]
      · exact h
  have hpw' : ((ent.drop (j + 1)).map Prod.fst).Pairwise (· > ·) := by
    rw [List.map_drop]; exact pw.sublist (List.drop_sublist _ _)
  have hcs' : ∀ i, csum ((ent.drop (j + 1)).drop i) = (((ent.drop (j + 1)).drop i).map Prod.fst).sum := by
    intro i; rw [List.drop_drop]; exact hcs _
  have hf' : ∀ v ∈ (ent.drop (j + 1)).map Prod.fst, filt v = true := by
    intro v hv; rw [List.map_drop] at hv; exact hfil v (List.mem_of_mem_drop hv)
  have h := sound (ent.drop (j + 1)) hpw' hcs' hf' _ hsub
  have hc' : (W \ (vals.take j).toFinset).card = 61 - j := by
    rw [Finset.card_sdiff_of_subset hP, hc, hPc]
  have hs' : (W \ (vals.take j).toFinset).sum id = W.sum id - (vals.take j).sum := by
    have h2 : (W \ (vals.take j).toFinset).sum id + (vals.take j).toFinset.sum id = W.sum id :=
      Finset.sum_sdiff hP
    rw [hPs] at h2; omega
  rw [hc', hs', List.drop_drop, show j + 1 + (61 - j) = 62 by omega] at h
  exact h

theorem group (W : Finset ℕ) (hWF : W ⊆ vals.toFinset) (hc : W.card = 61) (hs : W.sum id = 7761834328861)
    (a b : ℕ) (hb : b ≤ 132) (hpre : ∀ i < a, vals.getD i 0 ∈ W)
    (hex : ∃ i, a ≤ i ∧ i < b ∧ vals.getD i 0 ∉ W)
    (hfalse : ∀ j, a ≤ j → j < b → go (ent.drop (j + 1)) (ent.drop 62) (61 - j)
      (7761834328861 - (vals.take j).sum) = false) : False := by
  classical
  have hex' : ∃ i, vals.getD i 0 ∉ W := by obtain ⟨i, -, -, h⟩ := hex; exact ⟨i, h⟩
  obtain ⟨i1, ha1, hb1, hn1⟩ := hex
  have hle : Nat.find hex' ≤ i1 := Nat.find_min' hex' hn1
  have hge : a ≤ Nat.find hex' := by
    by_contra h; push_neg at h; exact Nat.find_spec hex' (hpre _ h)
  have hmin : ∀ i < Nat.find hex', vals.getD i 0 ∈ W := by
    intro i hi; by_contra h; exact Nat.find_min hex' hi h
  have h1 := branch (Nat.find hex') (by omega) W hWF hc hmin (Nat.find_spec hex')
  rw [hs, hfalse _ hge (by omega)] at h1
  exact absurd h1 (by decide)

theorem big : ∀ i < 51, 438^4 < vals.getD i 0 := by decide +kernel

end OMA.A121571H2G4

open OMA.A121571H2G4 in
theorem OMA.solution : OMA.R_oeis_a121571_R1_H1_R1_H2_R1.H4 := by
  intro S hcard hS hsum
  have hinj : Set.InjOn (fun p : ℕ => p ^ 4) S := fun a _ b _ h =>
    Nat.pow_left_injective (by norm_num : (4 : ℕ) ≠ 0) h
  have hUc : (S.image (fun p : ℕ => p ^ 4)).card = 71 := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  have hUs : (S.image (fun p : ℕ => p ^ 4)).sum id = 340250525111 := by
    rw [Finset.sum_image hinj]; exact hsum
  have hUF : S.image (fun p : ℕ => p ^ 4) ⊆ vals.toFinset := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hp, h7, hU⟩ := hS x hx
    rw [List.mem_toFinset]
    by_contra hn
    obtain ⟨d, hd, hdx, hmod⟩ := pow_mem x (by omega) h7 hn
    have hd2 : 2 ≤ d := by simp at hd; omega
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  have hWc : (vals.toFinset \ S.image (fun p : ℕ => p ^ 4)).card = 61 := by
    rw [Finset.card_sdiff_of_subset hUF, hUc, card_F]
  have hWs : (vals.toFinset \ S.image (fun p : ℕ => p ^ 4)).sum id = 7761834328861 := by
    have h : (vals.toFinset \ S.image (fun p : ℕ => p ^ 4)).sum id +
        (S.image (fun p : ℕ => p ^ 4)).sum id = vals.toFinset.sum id :=
      Finset.sum_sdiff hUF
    rw [sum_F, hUs] at h
    omega
  have hmemF : ∀ i < 132, vals.getD i 0 ∈ vals.toFinset := by
    intro i hi
    rw [List.mem_toFinset, List.getD_eq_getElem (hn := by rw [len_vals]; omega)]
    exact List.getElem_mem _
  have hpre : ∀ i < 51, vals.getD i 0 ∈ vals.toFinset \ S.image (fun p : ℕ => p ^ 4) := by
    intro i hi
    rw [Finset.mem_sdiff]
    refine ⟨hmemF i (by omega), ?_⟩
    intro hU
    obtain ⟨p, hp, hpv⟩ := Finset.mem_image.mp hU
    have h1 := big i hi
    have h2 : p ^ 4 ≤ 438 ^ 4 := Nat.pow_le_pow_left (hS p hp).2.2 4
    have hpv' : p ^ 4 = vals.getD i 0 := hpv
    omega

  have hex : ∃ i, 51 ≤ i ∧ i < 61 ∧ vals.getD i 0 ∉ vals.toFinset \ S.image (fun p : ℕ => p ^ 4) := by
    by_contra h
    push_neg at h
    have hsub : (vals.take 61).toFinset ⊆ vals.toFinset \ S.image (fun p : ℕ => p ^ 4) := by
      intro x hx
      rw [List.mem_toFinset, List.mem_iff_getElem] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [List.length_take, len_vals] at hi
      rw [List.getElem_take, ← List.getD_eq_getElem (d := 0)]
      rcases Nat.lt_or_ge i 51 with h1 | h1
      · exact hpre i h1
      · exact h i h1 (by omega)
    have hnd := (List.take_sublist 61 vals).nodup (List.Pairwise.nodup (r := (· > ·)) pw)
    have hcard : (vals.take 61).toFinset.card = 61 := by
      rw [List.toFinset_card_of_nodup hnd, List.length_take, len_vals]; rfl
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hWc, hcard])
    have hsum61 : (vals.take 61).toFinset.sum id = 7856998772221 := by
      rw [List.sum_toFinset _ hnd]; decide +kernel
    rw [← heq, hsum61] at hWs
    exact absurd hWs (by norm_num)

  refine group _ Finset.sdiff_subset hWc hWs 51 61 (by norm_num) hpre hex ?_
  intro j hj1 hj2
  interval_cases j
  · rw [show (vals.take 51).sum = 7581374525091 from by decide +kernel]; exact g0
  · rw [show (vals.take 52).sum = 7616526650212 from by decide +kernel]; exact g41
  · rw [show (vals.take 53).sum = 7651033799333 from by decide +kernel]; exact g74
  · rw [show (vals.take 54).sum = 7682448171414 from by decide +kernel]; exact g99
  · rw [show (vals.take 55).sum = 7713269836135 from by decide +kernel]; exact g112
  · rw [show (vals.take 56).sum = 7741252769096 from by decide +kernel]; exact g119
  · rw [show (vals.take 57).sum = 7767109730697 from by decide +kernel]; exact g120
  · rw [show (vals.take 58).sum = 7791950327578 from by decide +kernel]; exact g121
  · rw [show (vals.take 59).sum = 7814848372619 from by decide +kernel]; exact g122
  · rw [show (vals.take 60).sum = 7836366035340 from by decide +kernel]; exact g123
