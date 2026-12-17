import OMAStatements.S_oeis_a272882

/-!
Balanced-ternary characterization of the Cantor-number discriminator.

Every positive half-difference `d = (cantorNumber i - cantorNumber j) / 2`
has a unique balanced ternary expansion, whose `+1` digits give the minimal
index `minIdx d` at which `d` occurs. The smallest and second-smallest
positive integers with `minIdx d ≥ n` are `F n` and `G n`, which determine
`discriminator n`. Evaluating `F` along binary shifts `a * n + b` then
reduces all nine Haque-Shallit recurrences to linear arithmetic in
`F n` and `F (n + 1)`.
-/

namespace OMA.CantorDiscriminator

open OMA.S_oeis_a272882

private lemma cantor_step (n b : ℕ) (hb : b < 2) :
    cantorNumber (2 * n + b) = 3 * cantorNumber n + 2 * b := by
  rcases eq_or_ne n 0 with rfl | hn
  · interval_cases b <;> decide
  have hlog : Nat.log 2 (2 * n + b) = Nat.log 2 n + 1 := by
    interval_cases b
    · exact Nat.log_two_bit (b := false) hn
    · exact Nat.log_two_bit (b := true) hn
  unfold cantorNumber
  rw [hlog, Finset.sum_range_succ']
  simp only [pow_zero, Nat.div_one, mul_one, show (2 * n + b) % 2 = b by omega, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : (2 * n + b) / 2 ^ (i + 1) = n / 2 ^ i := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul]; congr 1; omega
  rw [hd, pow_succ]; ring

private lemma cantor_split (i : ℕ) :
    cantorNumber i = 3 * cantorNumber (i / 2) + 2 * (i % 2) := by
  conv_lhs => rw [show i = 2 * (i / 2) + i % 2 by omega]
  exact cantor_step _ _ (by omega)

private lemma cantor_even (n : ℕ) : 2 ∣ cantorNumber n :=
  Finset.dvd_sum fun _ _ => dvd_mul_of_dvd_left (dvd_mul_right 2 _) _

private lemma cantor_mono : StrictMono cantorNumber := by
  intro i j hij
  induction j using Nat.strong_induction_on generalizing i with
  | h j ih =>
    have hi := cantor_split i
    have hj := cantor_split j
    rcases lt_or_eq_of_le (show i / 2 ≤ j / 2 by omega) with h | h
    · have := ih (j / 2) (by omega) h; omega
    · rw [h] at hi; omega

private def minIdx (d : ℕ) : ℕ :=
  if d = 0 then 0 else 2 * minIdx ((d + 1) / 3) + if d % 3 = 1 then 1 else 0
termination_by d
decreasing_by omega

private lemma minIdx_zero : minIdx 0 = 0 := by rw [minIdx]; simp
private lemma minIdx_one : minIdx 1 = 1 := by rw [minIdx]; simp [minIdx_zero]

private lemma minIdx_pos {d : ℕ} (hd : 0 < d) : 0 < minIdx d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rw [minIdx]; simp only [show d ≠ 0 by omega, ↓reduceIte]
    split_ifs with h
    · omega
    · have := ih ((d + 1) / 3) (by omega) (by omega); omega

private lemma minIdx_le_of_eq (d i j : ℕ)
    (h : cantorNumber i = cantorNumber j + 2 * d) : minIdx d ≤ i := by
  induction d using Nat.strong_induction_on generalizing i j with
  | h d ih =>
    rw [minIdx]
    by_cases hd : d = 0
    · simp [hd]
    · simp only [hd, ↓reduceIte]
      have hi := cantor_split i
      have hj := cantor_split j
      have hq := ih ((d + 1) / 3) (by omega) (i / 2) (j / 2) (by omega)
      split_ifs <;> omega

private lemma exists_diff_minIdx (d : ℕ) :
    ∃ j ≤ minIdx d, cantorNumber (minIdx d) = cantorNumber j + 2 * d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rw [minIdx]
    by_cases hd : d = 0
    · exact ⟨0, by simp [hd], by simp [hd]⟩
    · simp only [hd, ↓reduceIte]
      obtain ⟨j, hj, heq⟩ := ih ((d + 1) / 3) (by omega)
      split_ifs with h1
      · refine ⟨2 * j, by omega, ?_⟩
        rw [cantor_step _ 1 (by decide), show 2 * j = 2 * j + 0 by omega,
          cantor_step _ 0 (by decide)]; omega
      · by_cases h2 : d % 3 = 2
        · have hjlt : j < minIdx ((d + 1) / 3) :=
            lt_of_le_of_ne hj fun h => by rw [h] at heq; omega
          refine ⟨2 * j + 1, by omega, ?_⟩
          rw [cantor_step _ 0 (by decide), cantor_step _ 1 (by decide)]; omega
        · refine ⟨2 * j, by omega, ?_⟩
          rw [cantor_step _ 0 (by decide), show 2 * j = 2 * j + 0 by omega,
            cantor_step _ 0 (by decide)]; omega

private def F (n : ℕ) : ℕ :=
  if n < 2 then n else 3 * F (n / 2) + (if n % 2 = 0 then 0 else 2) - 1
termination_by n
decreasing_by omega

private lemma F_zero : F 0 = 0 := by rw [F]; simp
private lemma F_one : F 1 = 1 := by rw [F]; simp

private lemma F_pos {n : ℕ} (hn : 0 < n) : 0 < F n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [F]
    by_cases h : n < 2
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]
      have := ih (n / 2) (by omega) (by omega)
      split_ifs <;> omega

private lemma F_step {n b : ℕ} (hn : 0 < n) (hb : b < 2) :
    F (2 * n + b) + 1 = 3 * F n + 2 * b := by
  rw [F]
  have h1 : ¬ 2 * n + b < 2 := by omega
  have h2 : (2 * n + b) / 2 = n := by omega
  have h3 : (2 * n + b) % 2 = b := by omega
  have hpos := F_pos hn
  simp only [h1, ↓reduceIte, h2, h3]
  interval_cases b <;> (simp; try omega)

private lemma F_two : F 2 = 2 := by
  have h := F_step (n := 1) (b := 0) (by decide) (by decide)
  simp only [F_one, Nat.mul_one, Nat.add_zero] at h; omega

private lemma F_succ_props (n : ℕ) :
    (F (n + 1) = F n + 1 ∨ (F n + 2 ≤ F (n + 1) ∧ F (n + 1) % 2 = F n % 2)) ∧
      F (n + 1) ≤ 2 * F n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 2
    · interval_cases n <;> simp [F_zero, F_one, F_two]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm : 0 < m := by omega
      have hpos := F_pos hm
      have h0 := F_step (b := 0) hm (by decide)
      have h1 := F_step (b := 1) hm (by decide)
      rw [add_zero] at h0; omega
    · have hm : 0 < m := by omega
      have h1 := F_step (b := 1) hm (by decide)
      have h2 := F_step (b := 0) (n := m + 1) (by omega) (by decide)
      rw [show 2 * (m + 1) + 0 = 2 * m + 1 + 1 by omega] at h2
      rcases ih m (by omega) with ⟨h | ⟨h, hp⟩, hle⟩ <;> omega

private lemma F_mono : StrictMono F :=
  strictMono_nat_of_lt_succ fun n => by rcases (F_succ_props n).1 with h | ⟨h, _⟩ <;> omega

private lemma cantor_lt_quad {n : ℕ} (hn : 0 < n) : cantorNumber n + 2 ≤ 4 * F n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst h1; rw [F_one]; decide
    have hh : 0 < n / 2 := by omega
    have hih := ih (n / 2) (by omega) hh
    have hc := cantor_split n
    have hf := F_step (b := n % 2) hh (by omega)
    rw [show 2 * (n / 2) + n % 2 = n by omega] at hf
    omega

private lemma minIdx_F (n : ℕ) : minIdx (F n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 2
    · interval_cases n <;> simp [F_zero, F_one, minIdx_zero, minIdx_one]
    have hh : 0 < n / 2 := by omega
    have hpos := F_pos hh
    have hf := F_step (b := n % 2) hh (by omega)
    rw [show 2 * (n / 2) + n % 2 = n by omega] at hf
    rw [minIdx]
    have hne : F n ≠ 0 := by omega
    have hq : (F n + 1) / 3 = F (n / 2) := by omega
    simp only [hne, ↓reduceIte, hq, ih (n / 2) (by omega)]
    split_ifs <;> omega

private lemma F_minIdx_le (d : ℕ) : F (minIdx d) ≤ d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d < 2
    · interval_cases d <;> simp [F_zero, F_one, minIdx_zero, minIdx_one]
    have hm := minIdx_pos (show 0 < (d + 1) / 3 by omega)
    have hih := ih ((d + 1) / 3) (by omega)
    rw [minIdx]; simp only [show d ≠ 0 by omega, ↓reduceIte]
    have hf := F_step (b := if d % 3 = 1 then 1 else 0) hm (by split_ifs <;> decide)
    split_ifs at hf ⊢ <;> omega

private def G (n : ℕ) : ℕ :=
  if F (n + 1) = F n + 1 then F (n + 1) else F (n + 1) - 1

private lemma G_even {m : ℕ} (hm : 0 < m) : G (2 * m) = 3 * F m := by
  have h0 := F_step (b := 0) hm (by decide)
  have h1 := F_step (b := 1) hm (by decide)
  rw [add_zero] at h0
  simp only [G]; split_ifs <;> omega

private lemma G_odd_le {m : ℕ} (hm : 0 < m) : G (2 * m + 1) ≤ 3 * G m + 1 := by
  have h1 := F_step (b := 1) hm (by decide)
  have h2 := F_step (b := 0) (n := m + 1) (by omega) (by decide)
  have hpos := F_pos hm
  rw [show 2 * (m + 1) + 0 = 2 * m + 1 + 1 by omega] at h2
  simp only [G]; split_ifs <;> omega

private lemma minIdx_G_ge (n : ℕ) : n ≤ minIdx (G n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    unfold G
    split_ifs with h
    · rw [minIdx_F]; omega
    · by_cases hn : n < 2
      · interval_cases n <;> simp [F_zero, F_one, F_two] at h
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm : 0 < m := by omega
        have hpos := F_pos hm
        have h1 := F_step (b := 1) hm (by decide)
        rw [minIdx]
        have hne : F (2 * m + 1) - 1 ≠ 0 := by omega
        have hq : (F (2 * m + 1) - 1 + 1) / 3 = F m := by omega
        simp only [hne, ↓reduceIte, hq, minIdx_F]
        split_ifs <;> omega
      · have hm : 0 < m := by omega
        have hpos := F_pos hm
        have h1 := F_step (b := 1) hm (by decide)
        have h2 := F_step (b := 0) (n := m + 1) (by omega) (by decide)
        rw [show 2 * (m + 1) + 0 = 2 * m + 1 + 1 by omega] at h2
        have hih := ih m (by omega)
        have hne' : F (m + 1) ≠ F m + 1 := by omega
        simp only [G, hne', ↓reduceIte] at hih
        rw [minIdx]
        have hne : F (2 * m + 1 + 1) - 1 ≠ 0 := by omega
        have hq : (F (2 * m + 1 + 1) - 1 + 1) / 3 = F (m + 1) - 1 := by omega
        have hmod : (F (2 * m + 1 + 1) - 1) % 3 = 1 := by omega
        simp only [hne, ↓reduceIte, hq, hmod]; omega

private lemma G_le_of_minIdx_ge {n d : ℕ} (hF : F n < d) (hmin : n ≤ minIdx d) : G n ≤ d := by
  rcases eq_or_lt_of_le hmin with rfl | hlt
  · induction d using Nat.strong_induction_on with
    | h d ih =>
      by_cases hd : d < 2
      · interval_cases d <;> simp [minIdx_zero, minIdx_one, F_zero, F_one] at hF
      have hm := minIdx_pos (show 0 < (d + 1) / 3 by omega)
      have hF' := F_minIdx_le ((d + 1) / 3)
      rw [minIdx] at hF ⊢
      simp only [show d ≠ 0 by omega, ↓reduceIte] at hF ⊢
      split_ifs at hF ⊢ with h1
      · have hf := F_step (b := 1) hm (by decide)
        have hG := ih ((d + 1) / 3) (by omega) (by omega)
        have hodd := G_odd_le hm
        omega
      · have hGe := G_even hm
        have hf := F_step (b := 0) hm (by decide)
        simp only [add_zero] at hF hf ⊢
        omega
  · have hle : F (n + 1) ≤ d := (F_mono.monotone hlt).trans (F_minIdx_le d)
    simp only [G]; split_ifs <;> omega

private lemma discriminator_formula (n : ℕ) (hn : 0 < n) :
    discriminator n = ((if F n % 2 = 1 then F n else G n : ℕ) : ℤ) := by
  let t : ℕ := if F n % 2 = 1 then F n else G n
  have hFpos := F_pos hn
  have ⟨hgap, hFsucc⟩ := F_succ_props n
  have htF : F n ≤ t := by dsimp [t, G]; split_ifs <;> omega
  have ht2F : t ≤ 2 * F n := by dsimp [t, G]; split_ifs <;> omega
  have htodd : t % 2 = 1 := by dsimp [t, G]; split_ifs <;> omega
  have hmint : n ≤ minIdx t := by
    dsimp [t]; split_ifs
    · rw [minIdx_F]
    · exact minIdx_G_ge n
  let S := {m : ℕ | 0 < m ∧ Function.Injective (fun i : Fin n => cantorNumber i % m)}
  have htmem : t ∈ S := by
    refine ⟨by omega, fun i j hij => ?_⟩
    by_contra hne
    have key (a b : Fin n) (hab : b.val < a.val)
        (hmod : cantorNumber a % t = cantorNumber b % t) : False := by
      have hlt := cantor_mono hab
      obtain ⟨ca, hca⟩ := cantor_even a
      obtain ⟨cb, hcb⟩ := cantor_even b
      let d := ca - cb
      have hdiff : cantorNumber a = cantorNumber b + 2 * d := by omega
      have hdiv : t ∣ 2 * d := by
        have := (Nat.modEq_iff_dvd' hlt.le).mp hmod.symm
        rwa [show cantorNumber a - cantorNumber b = 2 * d by omega] at this
      have hcap : d < 2 * t := by
        have := cantor_lt_quad hn
        have := cantor_mono a.isLt
        omega
      have hdt : d = t := by
        obtain ⟨k, hk⟩ := hdiv
        have hk0 : 0 < k := by nlinarith
        have hk4 : k < 4 := by nlinarith
        interval_cases k <;> omega
      have := minIdx_le_of_eq t a b (hdt ▸ hdiff)
      omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact key j i h hij.symm
    · exact key i j h hij
  have hleast (q : ℕ) (hq : q ∈ S) : t ≤ q := by
    by_contra! hqt
    have hit (d : ℕ) (hd0 : 0 < d) (hmin : minIdx d < n) (hdvd : q ∣ 2 * d) : False := by
      obtain ⟨j, hj, heq⟩ := exists_diff_minIdx d
      have hjlt : j < minIdx d := lt_of_le_of_ne hj fun h => by rw [h] at heq; omega
      have hmod : cantorNumber (minIdx d) % q = cantorNumber j % q := by
        obtain ⟨k, hk⟩ := hdvd
        rw [heq, hk, Nat.add_mul_mod_self_left]
      have : minIdx d = j :=
        congrArg Fin.val (hq.2 (a₁ := ⟨minIdx d, hmin⟩) (a₂ := ⟨j, hjlt.trans hmin⟩) hmod)
      omega
    have hqpos := hq.1
    by_cases hqodd : q % 2 = 1
    · refine hit q hqpos ?_ (dvd_mul_left q 2)
      by_contra! hge
      have hFle : F n ≤ q := (F_mono.monotone hge).trans (F_minIdx_le q)
      by_cases hp : F n % 2 = 1
      · simp only [t, hp, ↓reduceIte] at hqt; omega
      · have := G_le_of_minIdx_ge (by omega) hge
        simp only [t, hp, ↓reduceIte] at hqt; omega
    · refine hit (q / 2) (by omega) ?_ (by rw [show 2 * (q / 2) = q by omega])
      by_contra! hge
      have hFle : F n ≤ q / 2 := (F_mono.monotone hge).trans (F_minIdx_le (q / 2))
      omega
  exact congrArg Nat.cast (le_antisymm (Nat.sInf_le htmem) (hleast _ (Nat.sInf_mem ⟨_, htmem⟩)))

private lemma D_eq {a : ℕ} (ha : 0 < a) :
    discriminator a = if (F a : ℤ) % 2 = 1 then (F a : ℤ)
      else if (F (a + 1) : ℤ) = (F a : ℤ) + 1 then (F (a + 1) : ℤ) else (F (a + 1) : ℤ) - 1 := by
  have := F_pos (show 0 < a + 1 by omega)
  rw [discriminator_formula a ha]
  simp only [G]; split_ifs <;> omega

private lemma F_lin {a b n : ℕ} (ha : 0 < a) (he : a % 2 = 0) (hn : 0 < n) :
    (F (a * n + b) : ℤ) = 3 * F (a / 2 * n + b / 2) + if b % 2 = 0 then -1 else 1 := by
  have ha2 : 2 * (a / 2) = a := by omega
  have hpos : 0 < a / 2 * n + b / 2 := Nat.add_pos_left (Nat.mul_pos (by omega) hn) _
  have h := F_step (n := a / 2 * n + b / 2) (b := b % 2) hpos (by omega)
  rw [show 2 * (a / 2 * n + b / 2) + b % 2 = a * n + b by nlinarith [Nat.div_add_mod b 2]] at h
  split_ifs <;> omega

private lemma F_lin_even {a b n : ℕ} (ha : 0 < a) (he : a % 2 = 0) (hb : b % 2 = 0) (hn : 0 < n) :
    (F (a * n + b) : ℤ) = 3 * F (a / 2 * n + b / 2) - 1 := by
  simpa [hb, sub_eq_add_neg] using F_lin ha he hn (b := b)

private lemma F_lin_odd {a b n : ℕ} (ha : 0 < a) (he : a % 2 = 0) (hb : b % 2 = 1) (hn : 0 < n) :
    (F (a * n + b) : ℤ) = 3 * F (a / 2 * n + b / 2) + 1 := by
  simpa [hb] using F_lin ha he hn (b := b)

private lemma F_mul {a n : ℕ} (ha : 0 < a) (he : a % 2 = 0) (hn : 0 < n) :
    (F (a * n) : ℤ) = 3 * F (a / 2 * n) - 1 := by
  simpa using F_lin_even ha he (b := 0) (by decide) hn

theorem recurrences : type_of% @OMA.S_oeis_a272882.main := by
  intro n hn
  dsimp only
  simp (disch := omega) only [D_eq]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  simp (disch := omega) only [F_lin_even, F_lin_odd, F_mul,
    Nat.reduceDiv, Nat.one_mul, Nat.add_zero]
  clear hn
  by_cases hp : (F n : ℤ) % 2 = 1 <;> by_cases hg : (F (n + 1) : ℤ) = (F n : ℤ) + 1
  all_goals
    simp (disch := omega) only [if_pos, if_neg]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

end OMA.CantorDiscriminator

theorem OMA.solution : type_of% @OMA.S_oeis_a272882.main :=
  OMA.CantorDiscriminator.recurrences
