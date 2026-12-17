import OMAStatements.S_mo_378236

namespace OMA_P_mo_378236

open Equiv OMA.S_mo_378236

/-! ### Section 1: Basic properties of `cyclesOfLength`, `profileOfSize`, `cycleTotal` -/

private lemma cyclesOfLength_conj {n : ℕ} (σ g : Perm (Fin n)) (d : ℕ) :
    cyclesOfLength (σ * g * σ⁻¹) d = cyclesOfLength g d := by
  unfold cyclesOfLength
  split_ifs
  · simp
  · simp

private lemma cyclesOfLength_inv {n : ℕ} (g : Perm (Fin n)) (d : ℕ) :
    cyclesOfLength g⁻¹ d = cyclesOfLength g d := by
  unfold cyclesOfLength
  split_ifs <;> simp

private lemma cyclesOfLength_eq_zero_of_gt {n : ℕ} (g : Perm (Fin n)) {d : ℕ} (hd : n < d) :
    cyclesOfLength g d = 0 := by
  unfold cyclesOfLength
  split_ifs with h1
  · subst h1
    have : n = 0 := by omega
    subst this
    simp
  · rw [Multiset.count_eq_zero]
    intro hmem
    have hle := (g.le_card_support_of_mem_cycleType hmem).trans
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
    omega

private lemma sum_fin_count_multiset {n : ℕ} (s : Multiset ℕ)
    (h2 : ∀ d ∈ s, 2 ≤ d) (hn : ∀ d ∈ s, d ≤ n) :
    ∑ i : Fin n, (if i.val = 0 then 0 else (i.val + 1) * s.count (i.val + 1)) = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha2 : 2 ≤ a := h2 a (Multiset.mem_cons_self a s)
    have han : a ≤ n := hn a (Multiset.mem_cons_self a s)
    have ih' := ih (fun d hd => h2 d (Multiset.mem_cons_of_mem hd))
      (fun d hd => hn d (Multiset.mem_cons_of_mem hd))
    rw [Multiset.sum_cons, ← ih']
    let i₀ : Fin n := ⟨a - 1, by omega⟩
    have hi₀_ne : i₀.val ≠ 0 := by dsimp [i₀]; omega
    have hi₀_val : i₀.val + 1 = a := by dsimp [i₀]; omega
    have hstep : ∀ i : Fin n,
        (if i.val = 0 then 0 else (i.val + 1) * (a ::ₘ s).count (i.val + 1)) =
        (if i.val = 0 then 0 else (i.val + 1) * s.count (i.val + 1)) +
        (if i = i₀ then a else 0) := by
      intro i
      by_cases hi0 : i.val = 0
      · have hne : i ≠ i₀ := fun h => hi₀_ne (h ▸ hi0)
        simp [hi0, hne]
      · rw [if_neg hi0, if_neg hi0, Multiset.count_cons]
        by_cases heq : i = i₀
        · subst heq
          simp [hi₀_val, mul_add]
        · have hne : a ≠ i.val + 1 := by
            intro h
            apply heq
            ext
            dsimp [i₀]
            omega
          simp [heq, hne.symm]
    simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    omega

private lemma profileOfSize_of_cyclesOfLength {n : ℕ} {g : Perm (Fin n)} {a : Fin n → ℕ}
    (h : ∀ i : Fin n, cyclesOfLength g (i.val + 1) = a i) :
    profileOfSize a := by
  unfold profileOfSize
  cases n with
  | zero => simp
  | succ m =>
    have hrew : ∀ i : Fin (m + 1),
        (i.val + 1) * a i =
        (if i.val = 0 then (m + 1) - g.support.card else 0) +
        (if i.val = 0 then 0 else (i.val + 1) * g.cycleType.count (i.val + 1)) := by
      intro i
      rw [← h i]
      unfold cyclesOfLength
      by_cases hi0 : i.val = 0
      · simp [hi0]
      · simp [hi0]
    simp_rw [hrew, Finset.sum_add_distrib]
    have hfirst : ∑ i : Fin (m + 1), (if i.val = 0 then (m + 1) - g.support.card else 0) =
        (m + 1) - g.support.card := by
      have h0 : ∀ i : Fin (m + 1), (i.val = 0) ↔ (i = 0) := fun i =>
        ⟨fun h => Fin.ext h, fun h => by subst h; rfl⟩
      simp only [h0, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsecond : ∑ i : Fin (m + 1),
        (if i.val = 0 then 0 else (i.val + 1) * g.cycleType.count (i.val + 1)) =
        g.cycleType.sum :=
      sum_fin_count_multiset g.cycleType
        (fun d hd => g.two_le_of_mem_cycleType hd)
        (fun d hd => (g.le_card_support_of_mem_cycleType hd).trans
          ((Finset.card_le_univ _).trans_eq (Fintype.card_fin (m + 1))))
    rw [hfirst, hsecond, g.sum_cycleType]
    have hle : g.support.card ≤ m + 1 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin (m + 1))
    omega

private lemma jointCount_eq_zero_of_not_compat {n : ℕ} {a b : Fin n → ℕ}
    (h : ¬ (profileOfSize a ∧ profileOfSize b ∧ cycleTotal a + cycleTotal b = n + 1)) :
    jointCount a b = 0 := by
  have : IsEmpty {g : Perm (Fin n) //
      (∀ i : Fin n, cyclesOfLength g (i.val + 1) = a i) ∧
      (∀ i : Fin n, cyclesOfLength ((finRotate n)⁻¹ * g) (i.val + 1) = b i) ∧
      cycleTotal a + cycleTotal b = n + 1} := by
    refine ⟨fun ⟨g, hga, hgb, htot⟩ => h ?_⟩
    exact ⟨profileOfSize_of_cyclesOfLength hga, profileOfSize_of_cyclesOfLength hgb, htot⟩
  simp [jointCount]

private lemma jointCount_comm {n : ℕ} (a b : Fin n → ℕ) :
    jointCount a b = jointCount b a := by
  unfold jointCount
  apply Nat.card_congr
  refine
    { toFun := fun ⟨g, hga, hgb, htot⟩ =>
        ⟨finRotate n * g⁻¹, ?_, ?_, by omega⟩
      invFun := fun ⟨g, hgb, hga, htot⟩ =>
        ⟨g⁻¹ * finRotate n, ?_, ?_, by omega⟩
      left_inv := fun ⟨g, hga, hgb, htot⟩ => by
        ext1
        change (finRotate n * g⁻¹)⁻¹ * finRotate n = g
        group
      right_inv := fun ⟨g, hgb, hga, htot⟩ => by
        ext1
        change finRotate n * (g⁻¹ * finRotate n)⁻¹ = g
        group }
  · intro i
    have heq : finRotate n * g⁻¹ =
        finRotate n * ((finRotate n)⁻¹ * g)⁻¹ * (finRotate n)⁻¹ := by group
    rw [heq, cyclesOfLength_conj, cyclesOfLength_inv, hgb i]
  · intro i
    have heq : (finRotate n)⁻¹ * (finRotate n * g⁻¹) = g⁻¹ := by group
    rw [heq, cyclesOfLength_inv, hga i]
  · intro i
    have heq : g⁻¹ * finRotate n = ((finRotate n)⁻¹ * g)⁻¹ := by group
    rw [heq, cyclesOfLength_inv, hga i]
  · intro i
    have heq : (finRotate n)⁻¹ * (g⁻¹ * finRotate n) =
        (finRotate n)⁻¹ * g⁻¹ * ((finRotate n)⁻¹)⁻¹ := by group
    rw [heq, cyclesOfLength_conj, cyclesOfLength_inv, hgb i]

/-! ### Section 2: `cycleLen` and rotational double counting -/

private noncomputable def cycleLen {n : ℕ} (f : Perm (Fin n)) (x : Fin n) : ℕ :=
  if f x = x then 1 else (f.cycleOf x).support.card

private lemma cycleLen_pos {n : ℕ} (f : Perm (Fin n)) (x : Fin n) : 1 ≤ cycleLen f x := by
  unfold cycleLen
  split_ifs with h
  · exact le_rfl
  · have h2 := (Equiv.Perm.isCycle_cycleOf f h).two_le_card_support
    omega

private lemma cycleLen_le {n : ℕ} (f : Perm (Fin n)) (x : Fin n) : cycleLen f x ≤ n := by
  unfold cycleLen
  split_ifs with h
  · exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero (fun hn => by subst hn; exact Fin.elim0 x))
  · exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

private lemma cycleLen_eq_one_iff {n : ℕ} (f : Perm (Fin n)) (x : Fin n) :
    cycleLen f x = 1 ↔ f x = x := by
  unfold cycleLen
  split_ifs with h
  · simp [h]
  · have h2 := (Equiv.Perm.isCycle_cycleOf f h).two_le_card_support
    constructor <;> intro hc <;> omega

private lemma cycleOf_conj {n : ℕ} (σ f : Perm (Fin n)) (x : Fin n) :
    (σ * f * σ⁻¹).cycleOf (σ x) = σ * f.cycleOf x * σ⁻¹ := by
  by_cases hx : f x = x
  · have hx' : (σ * f * σ⁻¹) (σ x) = σ x := by simp [hx]
    rw [(Equiv.Perm.cycleOf_eq_one_iff _).2 hx', (Equiv.Perm.cycleOf_eq_one_iff _).2 hx]
    group
  · have hmem : f.cycleOf x ∈ f.cycleFactorsFinset :=
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.2 (Equiv.Perm.mem_support.2 hx)
    have hconj_mem : σ * f.cycleOf x * σ⁻¹ ∈ (σ * f * σ⁻¹).cycleFactorsFinset :=
      (Equiv.Perm.mem_cycleFactorsFinset_conj f σ (f.cycleOf x)).2 hmem
    have hx_supp : σ x ∈ (σ * f.cycleOf x * σ⁻¹).support := by
      rw [Equiv.Perm.mem_support]
      simp [hx]
    exact (Equiv.Perm.cycle_is_cycleOf hx_supp hconj_mem).symm

private lemma cycleLen_conj {n : ℕ} (σ f : Perm (Fin n)) (x : Fin n) :
    cycleLen (σ * f * σ⁻¹) (σ x) = cycleLen f x := by
  unfold cycleLen
  have hiff : (σ * f * σ⁻¹) (σ x) = σ x ↔ f x = x := by simp
  by_cases hx : f x = x
  · rw [if_pos (hiff.2 hx), if_pos hx]
  · rw [if_neg (mt hiff.1 hx), if_neg hx, cycleOf_conj, Equiv.Perm.card_support_conj]

private lemma card_filter_cycleLen_eq {n : ℕ} (f : Perm (Fin n)) {d : ℕ} (hd : 1 ≤ d) :
    (Finset.univ.filter (fun x : Fin n => cycleLen f x = d)).card = d * cyclesOfLength f d := by
  classical
  by_cases hd1 : d = 1
  · subst hd1
    have hset : Finset.univ.filter (fun x : Fin n => cycleLen f x = 1) = f.supportᶜ := by
      ext x
      simp [cycleLen_eq_one_iff]
    rw [hset, Finset.card_compl, Fintype.card_fin]
    simp [cyclesOfLength]
  · have hd2 : 2 ≤ d := by omega
    unfold cyclesOfLength
    rw [if_neg hd1]
    set S := Finset.univ.filter (fun x : Fin n => cycleLen f x = d)
    set C := f.cycleFactorsFinset.filter (fun c => c.support.card = d)
    have hmaps : ∀ x ∈ S, f.cycleOf x ∈ C := by
      intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hne : f x ≠ x := by
        intro heq
        rw [(cycleLen_eq_one_iff f x).2 heq] at hx
        omega
      have hcard : (f.cycleOf x).support.card = d := by
        simpa [cycleLen, hne] using hx
      simp only [C, Finset.mem_filter, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff,
        Equiv.Perm.mem_support]
      exact ⟨hne, hcard⟩
    have hfib : ∀ c ∈ C, S.filter (fun x => f.cycleOf x = c) = c.support := by
      intro c hc
      simp only [C, Finset.mem_filter] at hc
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxd, rfl⟩
        have hne : f x ≠ x := by
          intro heq
          rw [(cycleLen_eq_one_iff f x).2 heq] at hxd
          omega
        exact Equiv.Perm.mem_support.2 (by simpa using hne)
      · intro hx
        have hceq : c = f.cycleOf x := Equiv.Perm.cycle_is_cycleOf hx hc.1
        have hne : f x ≠ x :=
          Equiv.Perm.mem_support.1 (Equiv.Perm.mem_cycleFactorsFinset_support_le hc.1 hx)
        refine ⟨?_, hceq.symm⟩
        rw [cycleLen, if_neg hne, ← hceq, hc.2]
    have hsum : S.card = ∑ c ∈ C, (S.filter (fun x => f.cycleOf x = c)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    rw [hsum]
    have hsum2 : ∑ c ∈ C, (S.filter (fun x => f.cycleOf x = c)).card = ∑ c ∈ C, d := by
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [hfib c hc]
      exact (Finset.mem_filter.1 hc).2
    rw [hsum2, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    rw [Equiv.Perm.CycleType.count_def]
    rw [Fintype.card_subtype]
    have hattach : (Finset.univ.filter (fun c : f.cycleFactorsFinset => c.1.support.card = d)).card =
        C.card := by
      refine Finset.card_bij (fun c _ => c.1) ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        exact Finset.mem_filter.2 ⟨c.2, hc⟩
      · intro c₁ _ c₂ _ h
        exact Subtype.ext h
      · intro c hc
        simp only [C, Finset.mem_filter] at hc
        exact ⟨⟨c, hc.1⟩, by simp [hc.2], rfl⟩
    exact hattach.symm

private noncomputable def validFinset {n : ℕ} (a b : Fin n → ℕ) : Finset (Perm (Fin n)) := by
  classical
  exact Finset.univ.filter (fun g : Perm (Fin n) =>
    (∀ i : Fin n, cyclesOfLength g (i.val + 1) = a i) ∧
    (∀ i : Fin n, cyclesOfLength ((finRotate n)⁻¹ * g) (i.val + 1) = b i))

private lemma jointCount_eq_card_validFinset {n : ℕ} {a b : Fin n → ℕ}
    (htot : cycleTotal a + cycleTotal b = n + 1) :
    jointCount a b = (validFinset a b).card := by
  classical
  unfold jointCount validFinset
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext g
  simp [htot]

private lemma mem_validFinset_conj_finRotate {n : ℕ} {a b : Fin n → ℕ} {g : Perm (Fin n)} :
    finRotate n * g * (finRotate n)⁻¹ ∈ validFinset a b ↔ g ∈ validFinset a b := by
  classical
  simp only [validFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 : ∀ d, cyclesOfLength (finRotate n * g * (finRotate n)⁻¹) d = cyclesOfLength g d :=
    fun d => cyclesOfLength_conj (finRotate n) g d
  have h2 : ∀ d, cyclesOfLength ((finRotate n)⁻¹ * (finRotate n * g * (finRotate n)⁻¹)) d =
      cyclesOfLength ((finRotate n)⁻¹ * g) d := by
    intro d
    have heq : (finRotate n)⁻¹ * (finRotate n * g * (finRotate n)⁻¹) =
        finRotate n * ((finRotate n)⁻¹ * g) * (finRotate n)⁻¹ := by group
    rw [heq, cyclesOfLength_conj]
  simp [h1, h2]

private lemma finRotate_pow_apply_zero {n : ℕ} (x : Fin n) :
    ((finRotate n) ^ x.val) ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt⟩ = x := by
  have hne : NeZero n := NeZero.of_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)
  have h1 : ((finRotate n) ^ x.val : Perm (Fin n)) ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt⟩ =
      ((finRotate n)^[x.val]) 0 := by
    rw [Equiv.Perm.coe_pow]
    rfl
  rw [h1, ← finCycle_eq_finRotate_iterate]
  simp [finCycle]

private lemma rot_double_count {n : ℕ} (a b : Fin n → ℕ) (P : Perm (Fin n) → Fin n → Prop)
    [∀ g x, Decidable (P g x)]
    (hrot : ∀ g x, P (finRotate n * g * (finRotate n)⁻¹) (finRotate n x) ↔ P g x)
    {K : ℕ} (hcard : ∀ g ∈ validFinset a b, (Finset.univ.filter (fun x => P g x)).card = K)
    (x₀ : Fin n) :
    n * ((validFinset a b).filter (fun g => P g x₀)).card = K * (validFinset a b).card := by
  classical
  have hstep : ∀ x : Fin n,
      ((validFinset a b).filter (fun g => P g (finRotate n x))).card =
      ((validFinset a b).filter (fun g => P g x)).card := by
    intro x
    refine Finset.card_bij (fun g _ => (finRotate n)⁻¹ * g * finRotate n) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter] at hg ⊢
      have hg' : finRotate n * ((finRotate n)⁻¹ * g * finRotate n) * (finRotate n)⁻¹ = g := by
        group
      constructor
      · rw [← mem_validFinset_conj_finRotate, hg']
        exact hg.1
      · rw [← hrot ((finRotate n)⁻¹ * g * finRotate n) x, hg']
        exact hg.2
    · intro g₁ _ g₂ _ h
      have := congrArg (fun u => finRotate n * u * (finRotate n)⁻¹) h
      simpa [mul_assoc] using this
    · intro g hg
      simp only [Finset.mem_filter] at hg
      refine ⟨finRotate n * g * (finRotate n)⁻¹, ?_, by group⟩
      simp only [Finset.mem_filter]
      exact ⟨mem_validFinset_conj_finRotate.2 hg.1, (hrot g x).2 hg.2⟩
  have hpow : ∀ (t : ℕ) (x : Fin n),
      ((validFinset a b).filter (fun g => P g (((finRotate n) ^ t) x))).card =
      ((validFinset a b).filter (fun g => P g x)).card := by
    intro t
    induction t with
    | zero => intro x; simp
    | succ t ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
  have hconst : ∀ x : Fin n,
      ((validFinset a b).filter (fun g => P g x)).card =
      ((validFinset a b).filter (fun g => P g x₀)).card := by
    intro x
    let z0 : Fin n := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt⟩
    have hx := hpow x.val z0
    rw [finRotate_pow_apply_zero x] at hx
    have hx0 := hpow x₀.val z0
    rw [finRotate_pow_apply_zero x₀] at hx0
    exact hx.trans hx0.symm
  have h1 : ∑ g ∈ validFinset a b, ∑ x : Fin n, (if P g x then (1 : ℕ) else 0) =
      K * (validFinset a b).card := by
    have hinner : ∀ g ∈ validFinset a b,
        ∑ x : Fin n, (if P g x then (1 : ℕ) else 0) = K := by
      intro g hg
      rw [Finset.sum_boole, Nat.cast_id, hcard g hg]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ x : Fin n, ∑ g ∈ validFinset a b, (if P g x then (1 : ℕ) else 0) =
      n * ((validFinset a b).filter (fun g => P g x₀)).card := by
    have hinner : ∀ x : Fin n,
        ∑ g ∈ validFinset a b, (if P g x then (1 : ℕ) else 0) =
        ((validFinset a b).filter (fun g => P g x₀)).card := by
      intro x
      rw [Finset.sum_boole, Nat.cast_id, hconst x]
    rw [Finset.sum_congr rfl (fun x _ => hinner x), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  rw [← h2, Finset.sum_comm, h1]

/-! ### Section 3: Extension `extPerm` and the cycle-merging lemma -/

private def castSuccEquiv (r : ℕ) : Fin (r + 1) ≃ {x : Fin (r + 2) // x ≠ Fin.last (r + 1)} where
  toFun i := ⟨i.castSucc, Fin.castSucc_ne_last i⟩
  invFun x := x.1.castPred x.2
  left_inv _ := Fin.castPred_castSucc
  right_inv x := Subtype.ext (Fin.castSucc_castPred x.1 x.2)

private noncomputable def extPerm {r : ℕ} (g : Perm (Fin (r + 1))) : Perm (Fin (r + 2)) :=
  g.extendDomain (castSuccEquiv r)

private lemma extPerm_castSucc {r : ℕ} (g : Perm (Fin (r + 1))) (i : Fin (r + 1)) :
    extPerm g i.castSucc = (g i).castSucc := by
  have h := Equiv.Perm.extendDomain_apply_image g (castSuccEquiv r) i
  simpa [extPerm, castSuccEquiv] using h

private lemma extPerm_last {r : ℕ} (g : Perm (Fin (r + 1))) :
    extPerm g (Fin.last (r + 1)) = Fin.last (r + 1) := by
  apply Equiv.Perm.extendDomain_apply_not_subtype
  simp

private lemma extPerm_injective {r : ℕ} : Function.Injective (@extPerm r) := by
  intro g₁ g₂ h
  ext i
  have hi := congrArg (fun f : Perm (Fin (r + 2)) => f i.castSucc) h
  rw [extPerm_castSucc, extPerm_castSucc] at hi
  exact congrArg Fin.val (Fin.castSucc_injective (r + 1) hi)

private lemma extPerm_surj_fixed {r : ℕ} {g : Perm (Fin (r + 2))}
    (hg : g (Fin.last (r + 1)) = Fin.last (r + 1)) :
    ∃ g' : Perm (Fin (r + 1)), extPerm g' = g := by
  have hne : ∀ i : Fin (r + 1), g i.castSucc ≠ Fin.last (r + 1) := fun i h =>
    Fin.castSucc_ne_last i (g.injective (h.trans hg.symm))
  have hg_inv : g⁻¹ (Fin.last (r + 1)) = Fin.last (r + 1) :=
    g.injective (by simp [hg])
  have hne_inv : ∀ i : Fin (r + 1), g⁻¹ i.castSucc ≠ Fin.last (r + 1) := fun i h =>
    Fin.castSucc_ne_last i (g⁻¹.injective (h.trans hg_inv.symm))
  let g' : Perm (Fin (r + 1)) :=
    { toFun := fun i => (g i.castSucc).castPred (hne i)
      invFun := fun i => (g⁻¹ i.castSucc).castPred (hne_inv i)
      left_inv := fun i => by
        apply Fin.castSucc_injective
        simp [Fin.castSucc_castPred]
      right_inv := fun i => by
        apply Fin.castSucc_injective
        simp [Fin.castSucc_castPred] }
  refine ⟨g', ?_⟩
  ext x
  refine Fin.lastCases ?_ (fun i => ?_) x
  · rw [extPerm_last, hg]
  · rw [extPerm_castSucc]
    simp [g', Fin.castSucc_castPred]

private lemma extPerm_card_support {r : ℕ} (g : Perm (Fin (r + 1))) :
    (extPerm g).support.card = g.support.card :=
  Equiv.Perm.card_support_extend_domain (castSuccEquiv r)

private lemma extPerm_cycleType {r : ℕ} (g : Perm (Fin (r + 1))) :
    (extPerm g).cycleType = g.cycleType :=
  Equiv.Perm.cycleType_extendDomain (castSuccEquiv r)

private lemma cyclesOfLength_extPerm {r : ℕ} (g : Perm (Fin (r + 1))) (d : ℕ) :
    cyclesOfLength (extPerm g) d =
      if d = 1 then cyclesOfLength g 1 + 1 else cyclesOfLength g d := by
  by_cases h1 : d = 1
  · subst h1
    simp only [cyclesOfLength, ↓reduceIte, extPerm_card_support]
    have hle : g.support.card ≤ r + 1 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin (r + 1))
    omega
  · simp [cyclesOfLength, h1, extPerm_cycleType]

private lemma inv_finRotate_mul_extPerm {r : ℕ} (g' : Perm (Fin (r + 1))) :
    (finRotate (r + 2))⁻¹ * extPerm g' =
      swap (Fin.last r).castSucc (Fin.last (r + 1)) * extPerm ((finRotate (r + 1))⁻¹ * g') := by
  ext x
  refine Fin.lastCases ?_ (fun i => ?_) x
  · rw [Equiv.Perm.mul_apply, extPerm_last, Equiv.Perm.mul_apply, extPerm_last, swap_apply_right]
    change ((finRotate (r + 2)).symm (Fin.last (r + 1))).val = ((Fin.last r).castSucc).val
    rw [finRotate_symm_apply]
    have hne : Fin.last (r + 1) ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      simp at this
    rw [Fin.val_sub_one_of_ne_zero hne]
    simp
  · rw [Equiv.Perm.mul_apply, extPerm_castSucc, Equiv.Perm.mul_apply, extPerm_castSucc,
      Equiv.Perm.mul_apply]
    set y : Fin (r + 1) := g' i
    by_cases hy0 : y = 0
    · rw [hy0]
      have h1 : (finRotate (r + 2))⁻¹ (0 : Fin (r + 1)).castSucc = Fin.last (r + 1) := by
        change (finRotate (r + 2)).symm (0 : Fin (r + 2)) = Fin.last (r + 1)
        rw [finRotate_symm_apply]
        ext
        simp
      have h2 : (finRotate (r + 1))⁻¹ (0 : Fin (r + 1)) = Fin.last r := by
        change (finRotate (r + 1)).symm (0 : Fin (r + 1)) = Fin.last r
        rw [finRotate_symm_apply]
        ext
        simp
      rw [h1, h2, swap_apply_left]
    · have hy0' : y.castSucc ≠ (0 : Fin (r + 2)) := by
        intro h
        apply hy0
        ext
        simpa using congrArg Fin.val h
      have hne_last : (finRotate (r + 1))⁻¹ y ≠ Fin.last r := by
        intro h
        apply hy0
        have h0 : (finRotate (r + 1))⁻¹ (0 : Fin (r + 1)) = Fin.last r := by
          change (finRotate (r + 1)).symm (0 : Fin (r + 1)) = Fin.last r
          rw [finRotate_symm_apply]
          ext
          simp
        exact (finRotate (r + 1))⁻¹.injective (h.trans h0.symm)
      have hne1 : ((finRotate (r + 1))⁻¹ y).castSucc ≠ (Fin.last r).castSucc :=
        fun h => hne_last (Fin.castSucc_injective _ h)
      have hne2 : ((finRotate (r + 1))⁻¹ y).castSucc ≠ Fin.last (r + 1) :=
        Fin.castSucc_ne_last _
      rw [swap_apply_of_ne_of_ne hne1 hne2]
      change ((finRotate (r + 2)).symm y.castSucc).val = (((finRotate (r + 1)).symm y).castSucc).val
      rw [finRotate_symm_apply, finRotate_symm_apply, Fin.val_castSucc,
        Fin.val_sub_one_of_ne_zero hy0', Fin.val_sub_one_of_ne_zero hy0, Fin.val_castSucc]

private lemma swap_mul_cycle_support {α : Type*} [Fintype α] [DecidableEq α]
    {c : Perm α} {z x : α} (hz : z ∈ c.support) (hcx : c x = x) :
    (swap z x * c).support = insert x c.support := by
  have hxz : x ≠ z := fun h => by
    subst h
    exact (Equiv.Perm.mem_support.1 hz) hcx
  ext y
  simp only [Equiv.Perm.mem_support, Finset.mem_insert, Equiv.Perm.mul_apply]
  by_cases hyx : y = x
  · subst hyx
    simp [hcx, hxz.symm]
  · by_cases hyc : c y = y
    · have hyz : y ≠ z := fun h => by
        subst h
        exact (Equiv.Perm.mem_support.1 hz) hyc
      simp [hyx, hyc, swap_apply_of_ne_of_ne hyz hyx]
    · have hcyx : c y ≠ x := fun h => hyx (c.injective (h.trans hcx.symm))
      by_cases hcyz : c y = z
      · have hyz : z ≠ y := hcyz ▸ hyc
        simp [hyx, hcyz, Ne.symm hyx, hyz]
      · simp [hyx, hyc, swap_apply_of_ne_of_ne hcyz hcyx]

private lemma isCycle_swap_mul_cycle {α : Type*} [Fintype α] [DecidableEq α]
    {c : Perm α} {z x : α} (hc : c.IsCycle) (hz : z ∈ c.support) (hcx : c x = x) :
    (swap z x * c).IsCycle := by
  have hxz : x ≠ z := fun h => by
    subst h
    exact (Equiv.Perm.mem_support.1 hz) hcx
  have hcz : c z ≠ z := Equiv.Perm.mem_support.1 hz
  have hcyc_eq : c.cycleOf z = c := hc.cycleOf_eq hcz
  set c' : Perm α := swap z x * c
  have hpow : ∀ t : ℕ, t < c.support.card → (c' ^ t) z = (c ^ t) z := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.lt_of_succ_lt ht)]
      have hc_step : c ((c ^ t) z) = (c ^ (t + 1)) z := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      change swap z x (c ((c ^ t) z)) = (c ^ (t + 1)) z
      rw [hc_step]
      have hne_x : (c ^ (t + 1)) z ≠ x := by
        intro heq
        have hmem : (c ^ (t + 1)) z ∈ c.support :=
          Equiv.Perm.pow_apply_mem_support.2 hz
        rw [heq, Equiv.Perm.mem_support] at hmem
        exact hmem hcx
      have hne_z : (c ^ (t + 1)) z ≠ z := by
        intro heq
        have hiff := Equiv.Perm.zpow_eq_zpow_on_iff c (m := ((t + 1 : ℕ) : ℤ)) (n := (0 : ℤ)) hcz
        rw [hcyc_eq, zpow_natCast, zpow_zero, Equiv.Perm.one_apply] at hiff
        have hmod : ((t + 1 : ℕ) : ℤ) % (c.support.card : ℤ) = 0 := by
          simpa using hiff.1 heq
        have hpos : (0 : ℤ) < ((t + 1 : ℕ) : ℤ) := by omega
        have hlt : ((t + 1 : ℕ) : ℤ) < (c.support.card : ℤ) := by omega
        rw [Int.emod_eq_of_lt (le_of_lt hpos) hlt] at hmod
        omega
      exact swap_apply_of_ne_of_ne hne_z hne_x
  refine ⟨x, ?_, ?_⟩
  · change swap z x (c x) ≠ x
    rw [hcx, swap_apply_right]
    exact hxz.symm
  · intro y hy
    have hysupp : y ∈ insert x c.support := by
      rw [← swap_mul_cycle_support hz hcx]
      exact Equiv.Perm.mem_support.2 hy
    rcases Finset.mem_insert.1 hysupp with rfl | hyc
    · exact ⟨0, by simp⟩
    · have hsame : c.SameCycle z y := hc.sameCycle hcz (Equiv.Perm.mem_support.1 hyc)
      obtain ⟨t, ht, htz⟩ := hsame.exists_pow_eq_of_mem_support hz
      rw [hcyc_eq] at ht
      refine ⟨((t + 1 : ℕ) : ℤ), ?_⟩
      rw [zpow_natCast, pow_succ, Equiv.Perm.mul_apply]
      have hc'x : c' x = z := by
        change swap z x (c x) = z
        rw [hcx, swap_apply_right]
      rw [hc'x, hpow t ht, htz]

private lemma extPerm_cycleOf {r : ℕ} (h' : Perm (Fin (r + 1))) (z : Fin (r + 1))
    (hz : h' z ≠ z) :
    (extPerm h').cycleOf z.castSucc = extPerm (h'.cycleOf z) := by
  have hcyc : (h'.cycleOf z).IsCycle := Equiv.Perm.isCycle_cycleOf h' hz
  have hmem : extPerm (h'.cycleOf z) ∈ (extPerm h').cycleFactorsFinset := by
    rw [Equiv.Perm.mem_cycleFactorsFinset_iff]
    refine ⟨hcyc.extendDomain (castSuccEquiv r), fun a => Fin.lastCases ?_ (fun i => ?_) a⟩
    · intro ha
      exfalso
      rw [Equiv.Perm.mem_support, extPerm_last] at ha
      exact ha rfl
    · intro ha
      rw [extPerm_castSucc, extPerm_castSucc]
      congr 1
      have hi : i ∈ (h'.cycleOf z).support := by
        rw [Equiv.Perm.mem_support, extPerm_castSucc] at ha
        exact Equiv.Perm.mem_support.2 (fun heq => ha (by rw [heq]))
      exact (Equiv.Perm.mem_cycleFactorsFinset_iff.1
        (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.2 (Equiv.Perm.mem_support.2 hz))).2 i hi
  have hz_mem : z.castSucc ∈ (extPerm (h'.cycleOf z)).support := by
    rw [Equiv.Perm.mem_support, extPerm_castSucc]
    intro heq
    have := Fin.castSucc_injective _ heq
    rw [Equiv.Perm.cycleOf_apply_self] at this
    exact hz this
  exact (Equiv.Perm.cycle_is_cycleOf hz_mem hmem).symm

private lemma cyclesOfLength_swap_mul_extPerm {r : ℕ} (h' : Perm (Fin (r + 1)))
    (z : Fin (r + 1)) {d : ℕ} (hd : 1 ≤ d) :
    cyclesOfLength (swap z.castSucc (Fin.last (r + 1)) * extPerm h') d +
        (if d = cycleLen h' z then 1 else 0) =
      cyclesOfLength h' d + (if d = cycleLen h' z + 1 then 1 else 0) := by
  set τ : Perm (Fin (r + 2)) := extPerm h'
  set z' : Fin (r + 2) := z.castSucc
  set x : Fin (r + 2) := Fin.last (r + 1)
  have hzx : z' ≠ x := Fin.castSucc_ne_last z
  have hτx : τ x = x := extPerm_last h'
  by_cases hz : h' z = z
  · have hk : cycleLen h' z = 1 := (cycleLen_eq_one_iff h' z).2 hz
    have hτz : τ z' = z' := by simp [τ, z', extPerm_castSucc, hz]
    have hdisj : Equiv.Perm.Disjoint (swap z' x) τ := by
      intro y
      by_cases hyz : y = z'
      · exact Or.inr (hyz ▸ hτz)
      · by_cases hyx : y = x
        · exact Or.inr (hyx ▸ hτx)
        · exact Or.inl (swap_apply_of_ne_of_ne hyz hyx)
    have hct : (swap z' x * τ).cycleType = {2} + h'.cycleType := by
      rw [hdisj.cycleType_mul, (Equiv.Perm.isCycle_swap hzx).cycleType,
        Equiv.Perm.card_support_swap hzx, extPerm_cycleType]
    have hsupp : (swap z' x * τ).support.card = 2 + h'.support.card := by
      rw [hdisj.card_support_mul, Equiv.Perm.card_support_swap hzx, extPerm_card_support]
    have hcard_lt : h'.support.card < r + 1 := by
      have hss : h'.support ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun heq => ?_⟩
        have : z ∈ h'.support := heq ▸ Finset.mem_univ z
        exact (Equiv.Perm.mem_support.1 this) hz
      exact (Finset.card_lt_card hss).trans_eq (Fintype.card_fin (r + 1))
    rw [hk]
    by_cases h1 : d = 1
    · subst h1
      simp only [cyclesOfLength, ↓reduceIte, hsupp]
      have hne12 : (1 : ℕ) ≠ 1 + 1 := by omega
      rw [if_neg hne12]
      omega
    · simp only [cyclesOfLength, h1, ↓reduceIte, add_zero, hct, Multiset.count_add,
        Multiset.count_singleton]
      by_cases h2 : d = 2 <;> simp [h2, add_comm]
  · have hτz : τ z' ≠ z' := by
      intro heq
      apply hz
      have := extPerm_castSucc h' z
      rw [this] at heq
      exact Fin.castSucc_injective _ heq
    have hz'_supp : z' ∈ τ.support := Equiv.Perm.mem_support.2 hτz
    set c : Perm (Fin (r + 2)) := τ.cycleOf z'
    set q : Perm (Fin (r + 2)) := τ * c⁻¹
    have hc_mem : c ∈ τ.cycleFactorsFinset :=
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.2 hz'_supp
    have hc_cyc : c.IsCycle := Equiv.Perm.isCycle_cycleOf τ hτz
    have hdisj_qc : Equiv.Perm.Disjoint q c :=
      Equiv.Perm.disjoint_mul_inv_of_mem_cycleFactorsFinset hc_mem
    have hdisj_cq : Equiv.Perm.Disjoint c q := hdisj_qc.symm
    have hτ_eq : c * q = τ := by
      rw [hdisj_cq.commute.eq]
      exact inv_mul_cancel_right τ c
    have hc_supp_eq : c.support.card = cycleLen h' z := by
      rw [cycleLen, if_neg hz]
      change (τ.cycleOf z').support.card = (h'.cycleOf z).support.card
      rw [extPerm_cycleOf h' z hz, extPerm_card_support]
    have hk2 : 2 ≤ cycleLen h' z := by
      rw [← hc_supp_eq]
      exact hc_cyc.two_le_card_support
    have hcx : c x = x := by
      by_contra hne
      have hx_supp : x ∈ τ.support :=
        Equiv.Perm.mem_cycleFactorsFinset_support_le hc_mem (Equiv.Perm.mem_support.2 hne)
      exact (Equiv.Perm.mem_support.1 hx_supp) hτx
    have hqx : q x = x := by
      have hcx_inv : c⁻¹ x = x := c.injective (by simp [hcx])
      simp [q, Equiv.Perm.mul_apply, hcx_inv, hτx]
    have hz'_csupp : z' ∈ c.support := by
      rw [Equiv.Perm.mem_support, Equiv.Perm.cycleOf_apply_self]
      exact hτz
    have hqz' : q z' = z' := by
      rcases hdisj_qc z' with h1 | h2
      · exact h1
      · exact absurd h2 (Equiv.Perm.mem_support.1 hz'_csupp)
    have hdisj_swap_q : Equiv.Perm.Disjoint (swap z' x) q := by
      intro y
      by_cases hyz : y = z'
      · exact Or.inr (hyz ▸ hqz')
      · by_cases hyx : y = x
        · exact Or.inr (hyx ▸ hqx)
        · exact Or.inl (swap_apply_of_ne_of_ne hyz hyx)
    have hdisj_c'_q : Equiv.Perm.Disjoint (swap z' x * c) q :=
      hdisj_swap_q.mul_left hdisj_cq
    have hc'_cyc : (swap z' x * c).IsCycle := isCycle_swap_mul_cycle hc_cyc hz'_csupp hcx
    have hx_not_csupp : x ∉ c.support := by
      rw [Equiv.Perm.mem_support, not_not]
      exact hcx
    have hc'_supp : (swap z' x * c).support.card = cycleLen h' z + 1 := by
      rw [swap_mul_cycle_support hz'_csupp hcx, Finset.card_insert_of_notMem hx_not_csupp,
        hc_supp_eq]
    have h_eq : swap z' x * τ = (swap z' x * c) * q := by
      rw [← hτ_eq, mul_assoc]
    have hct_h : (swap z' x * τ).cycleType = {cycleLen h' z + 1} + q.cycleType := by
      rw [h_eq, hdisj_c'_q.cycleType_mul, hc'_cyc.cycleType, hc'_supp]
    have hct_h' : h'.cycleType = {cycleLen h' z} + q.cycleType := by
      have hτ_ct : τ.cycleType = h'.cycleType := extPerm_cycleType h'
      rw [← hτ_ct, ← hτ_eq, hdisj_cq.cycleType_mul, hc_cyc.cycleType, hc_supp_eq]
    have hsupp_h : (swap z' x * τ).support.card = h'.support.card + 1 := by
      have h1 : (swap z' x * τ).support.card = (cycleLen h' z + 1) + q.support.card := by
        rw [h_eq, hdisj_c'_q.card_support_mul, hc'_supp]
      have h2 : h'.support.card = cycleLen h' z + q.support.card := by
        have hτ_supp : τ.support.card = h'.support.card := extPerm_card_support h'
        rw [← hτ_supp, ← hτ_eq, hdisj_cq.card_support_mul, hc_supp_eq]
      omega
    by_cases h1 : d = 1
    · subst h1
      have hne1 : 1 ≠ cycleLen h' z := by omega
      have hne2 : 1 ≠ cycleLen h' z + 1 := by omega
      simp only [cyclesOfLength, ↓reduceIte, hne1, hne2, add_zero, hsupp_h]
      omega
    · simp only [cyclesOfLength, h1, ↓reduceIte]
      have hct_eq : (swap z' x * τ).cycleType + {cycleLen h' z} =
          h'.cycleType + {cycleLen h' z + 1} := by
        rw [hct_h, hct_h']
        abel
      have hcnt := congrArg (Multiset.count d) hct_eq
      simp only [Multiset.count_add, Multiset.count_singleton] at hcnt
      simpa [eq_comm] using hcnt

/-! ### Section 4: Profile operations, factorial identities, and main induction -/

private def decZero {r : ℕ} (a : Fin (r + 2) → ℕ) : Fin (r + 1) → ℕ :=
  fun i => if i = 0 then a 0 - 1 else a i.castSucc

private def shiftProfile {r : ℕ} (b : Fin (r + 2) → ℕ) (j : Fin (r + 1)) : Fin (r + 1) → ℕ :=
  fun i => b i.castSucc + (if i = j then 1 else 0) - (if i.castSucc = j.succ then 1 else 0)

private lemma last_eq_zero_of_pos_ne_last {r : ℕ} {a : Fin (r + 2) → ℕ}
    (ha : profileOfSize a) {k : Fin (r + 2)} (hk : k ≠ Fin.last (r + 1)) (hpos : 0 < a k) :
    a (Fin.last (r + 1)) = 0 := by
  have hle : (k.val + 1) * a k + ((Fin.last (r + 1)).val + 1) * a (Fin.last (r + 1)) ≤ r + 2 := by
    calc
      (k.val + 1) * a k + ((Fin.last (r + 1)).val + 1) * a (Fin.last (r + 1))
        = ∑ i ∈ ({k, Fin.last (r + 1)} : Finset (Fin (r + 2))), (i.val + 1) * a i :=
          (Finset.sum_pair (f := fun i : Fin (r + 2) => (i.val + 1) * a i) hk).symm
      _ ≤ ∑ i : Fin (r + 2), (i.val + 1) * a i :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = r + 2 := ha
  have h1 : 1 ≤ (k.val + 1) * a k := by nlinarith
  have h2 : ((Fin.last (r + 1)).val + 1) = r + 2 := by simp
  rw [h2] at hle
  nlinarith

private lemma last_eq_one_of_pos_last {r : ℕ} {b : Fin (r + 2) → ℕ}
    (hb : profileOfSize b) (hpos : 0 < b (Fin.last (r + 1))) :
    b (Fin.last (r + 1)) = 1 := by
  have hle : ((Fin.last (r + 1)).val + 1) * b (Fin.last (r + 1)) ≤ r + 2 := by
    calc
      ((Fin.last (r + 1)).val + 1) * b (Fin.last (r + 1))
        ≤ ∑ i : Fin (r + 2), (i.val + 1) * b i :=
          Finset.single_le_sum (f := fun i : Fin (r + 2) => (i.val + 1) * b i)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      _ = r + 2 := hb
  have h2 : ((Fin.last (r + 1)).val + 1) = r + 2 := by simp
  rw [h2] at hle
  nlinarith

private lemma two_le_cycleTotal_of_pos_zero {r : ℕ} {a : Fin (r + 2) → ℕ}
    (ha : profileOfSize a) (ha0 : 0 < a 0) :
    2 ≤ cycleTotal a := by
  by_contra hlt
  push Not at hlt
  have h0le : a 0 ≤ cycleTotal a :=
    Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
  have htot1 : cycleTotal a = 1 := by omega
  have ha0_eq : a 0 = 1 := by omega
  have hother : ∀ i : Fin (r + 2), i ≠ 0 → a i = 0 := by
    intro i hi
    have hle : a 0 + a i ≤ cycleTotal a := by
      have := Finset.sum_le_sum_of_subset (f := a) (Finset.subset_univ ({0, i} : Finset _))
      rwa [Finset.sum_pair hi.symm] at this
    omega
  have hsum := ha
  unfold profileOfSize at hsum
  rw [Finset.sum_eq_single (0 : Fin (r + 2))] at hsum
  · simp [ha0_eq] at hsum
  · intro i _ hi
    simp [hother i hi]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma profileOfSize_decZero {r : ℕ} {a : Fin (r + 2) → ℕ}
    (ha : profileOfSize a) (ha0 : 0 < a 0) :
    profileOfSize (decZero a) := by
  have hlast : a (Fin.last (r + 1)) = 0 :=
    last_eq_zero_of_pos_ne_last ha (Fin.castSucc_ne_last 0) ha0
  have hsum := ha
  unfold profileOfSize at hsum ⊢
  rw [Fin.sum_univ_castSucc, hlast, mul_zero, add_zero] at hsum
  rw [Fin.sum_univ_succ] at hsum ⊢
  simp only [decZero, ↓reduceIte, Fin.val_zero, zero_add, one_mul, Fin.castSucc_zero,
    Fin.succ_ne_zero, Fin.val_castSucc] at hsum ⊢
  omega

private lemma cycleTotal_decZero {r : ℕ} {a : Fin (r + 2) → ℕ}
    (ha : profileOfSize a) (ha0 : 0 < a 0) :
    cycleTotal (decZero a) = cycleTotal a - 1 := by
  have hlast : a (Fin.last (r + 1)) = 0 :=
    last_eq_zero_of_pos_ne_last ha (Fin.castSucc_ne_last 0) ha0
  have ha_sum : cycleTotal a = a 0 + ∑ i : Fin r, a i.succ.castSucc := by
    unfold cycleTotal
    rw [Fin.sum_univ_castSucc, hlast, add_zero, Fin.sum_univ_succ, Fin.castSucc_zero]
  rw [ha_sum]
  unfold cycleTotal
  rw [Fin.sum_univ_succ]
  simp only [decZero, ↓reduceIte, Fin.succ_ne_zero]
  omega

private lemma prod_factorial_decZero {r : ℕ} {a : Fin (r + 2) → ℕ}
    (ha : profileOfSize a) (ha0 : 0 < a 0) :
    (∏ i : Fin (r + 2), (a i).factorial) = a 0 * ∏ i : Fin (r + 1), (decZero a i).factorial := by
  have hlast : a (Fin.last (r + 1)) = 0 :=
    last_eq_zero_of_pos_ne_last ha (Fin.castSucc_ne_last 0) ha0
  rw [Fin.prod_univ_castSucc, hlast, Nat.factorial_zero, mul_one,
    Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [decZero, ↓reduceIte, Fin.castSucc_zero, Fin.succ_ne_zero]
  rw [← mul_assoc, Nat.mul_factorial_pred ha0.ne']

private lemma profileOfSize_shiftProfile {r : ℕ} {b : Fin (r + 2) → ℕ} {j : Fin (r + 1)}
    (hb : profileOfSize b) (hbj : 0 < b j.succ) :
    profileOfSize (shiftProfile b j) := by
  unfold profileOfSize at hb ⊢
  by_cases hj : j.succ = Fin.last (r + 1)
  · have hlast : b (Fin.last (r + 1)) = 1 := last_eq_one_of_pos_last hb (hj ▸ hbj)
    rw [Fin.sum_univ_castSucc, hlast, mul_one] at hb
    have hval_last : (Fin.last (r + 1)).val = r + 1 := rfl
    have hval_j : j.val = r := by
      have := congrArg Fin.val hj
      simp at this
      omega
    have hterm : ∀ i : Fin (r + 1),
        (i.val + 1) * shiftProfile b j i =
        (i.val + 1) * b i.castSucc + (if i = j then j.val + 1 else 0) := by
      intro i
      unfold shiftProfile
      have hne : i.castSucc ≠ j.succ := hj ▸ Fin.castSucc_ne_last i
      rw [if_neg hne, Nat.sub_zero]
      by_cases hij : i = j
      · subst hij; simp [mul_add]
      · simp [hij]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [Fin.val_castSucc] at hb
    omega
  · have hlast : b (Fin.last (r + 1)) = 0 := last_eq_zero_of_pos_ne_last hb hj hbj
    rw [Fin.sum_univ_castSucc, hlast, mul_zero, add_zero] at hb
    let j' : Fin (r + 1) := j.succ.castPred hj
    have hj'_cast : j'.castSucc = j.succ := Fin.castSucc_castPred j.succ hj
    have hj'_val : j'.val = j.val + 1 := by
      have := congrArg Fin.val hj'_cast
      simpa using this
    have hj_ne_j' : j ≠ j' := by
      intro h
      have := congrArg Fin.val h
      omega
    have hterm : ∀ i : Fin (r + 1),
        (i.val + 1) * shiftProfile b j i + (if i = j' then j.val + 2 else 0) =
        (i.val + 1) * b i.castSucc + (if i = j then j.val + 1 else 0) := by
      intro i
      unfold shiftProfile
      by_cases hij : i = j
      · subst hij
        have hne1 : i.castSucc ≠ i.succ := by
          intro h
          have := congrArg Fin.val h
          simp at this
        simp only [↓reduceIte, hne1, hj_ne_j', Nat.sub_zero, add_zero, mul_add, mul_one]
      · by_cases hij' : i = j'
        · subst hij'
          simp only [hij, hj'_cast, ↓reduceIte, add_zero]
          have hsub : b j.succ - 1 + 1 = b j.succ := by omega
          calc
            (j'.val + 1) * (b j.succ - 1) + (j.val + 2)
              = (j'.val + 1) * (b j.succ - 1 + 1) := by rw [hj'_val]; ring
            _ = (j'.val + 1) * b j.succ := by rw [hsub]
        · have hne : i.castSucc ≠ j.succ := by
            intro h
            apply hij'
            exact Fin.castSucc_injective _ (h.trans hj'_cast.symm)
          simp [hij, hij', hne]
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hterm i)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    simp only [Fin.val_castSucc] at hb
    omega

private lemma cycleTotal_shiftProfile {r : ℕ} {b : Fin (r + 2) → ℕ} {j : Fin (r + 1)}
    (hb : profileOfSize b) (hbj : 0 < b j.succ) :
    cycleTotal (shiftProfile b j) = cycleTotal b := by
  have hb_sum : cycleTotal b = (∑ i : Fin (r + 1), b i.castSucc) + b (Fin.last (r + 1)) :=
    Fin.sum_univ_castSucc b
  rw [hb_sum]
  unfold cycleTotal
  by_cases hj : j.succ = Fin.last (r + 1)
  · have hlast : b (Fin.last (r + 1)) = 1 := last_eq_one_of_pos_last hb (hj ▸ hbj)
    rw [hlast]
    have hterm : ∀ i : Fin (r + 1),
        shiftProfile b j i = b i.castSucc + (if i = j then 1 else 0) := by
      intro i
      unfold shiftProfile
      have hne : i.castSucc ≠ j.succ := hj ▸ Fin.castSucc_ne_last i
      rw [if_neg hne, Nat.sub_zero]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · have hlast : b (Fin.last (r + 1)) = 0 := last_eq_zero_of_pos_ne_last hb hj hbj
    rw [hlast, add_zero]
    let j' : Fin (r + 1) := j.succ.castPred hj
    have hj'_cast : j'.castSucc = j.succ := Fin.castSucc_castPred j.succ hj
    have hj_ne_j' : j ≠ j' := by
      intro h
      have h1 := congrArg Fin.val hj'_cast
      have h2 := congrArg Fin.val h
      simp at h1
      omega
    have hterm : ∀ i : Fin (r + 1),
        shiftProfile b j i + (if i = j' then 1 else 0) =
        b i.castSucc + (if i = j then 1 else 0) := by
      intro i
      unfold shiftProfile
      by_cases hij : i = j
      · subst hij
        have hne1 : i.castSucc ≠ i.succ := by
          intro h; have := congrArg Fin.val h; simp at this
        simp [hne1, hj_ne_j']
      · by_cases hij' : i = j'
        · subst hij'
          have hbj' : 0 < b j'.castSucc := hj'_cast ▸ hbj
          simp only [hij, hj'_cast, ↓reduceIte, add_zero]
          omega
        · have hne : i.castSucc ≠ j.succ := fun h =>
            hij' (Fin.castSucc_injective _ (h.trans hj'_cast.symm))
          simp [hij, hij', hne]
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hterm i)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    omega

private lemma prod_factorial_shiftProfile {r : ℕ} {b : Fin (r + 2) → ℕ} {j : Fin (r + 1)}
    (hb : profileOfSize b) (hbj : 0 < b j.succ) :
    shiftProfile b j j * (∏ i : Fin (r + 2), (b i).factorial) =
      b j.succ * (∏ i : Fin (r + 1), (shiftProfile b j i).factorial) := by
  have hj_val : shiftProfile b j j = b j.castSucc + 1 := by
    unfold shiftProfile
    have hne : j.castSucc ≠ j.succ := by
      intro h; have := congrArg Fin.val h; simp at this
    simp [hne]
  by_cases hj : j.succ = Fin.last (r + 1)
  · have hlast : b (Fin.last (r + 1)) = 1 := last_eq_one_of_pos_last hb (hj ▸ hbj)
    rw [Fin.prod_univ_castSucc, hlast, Nat.factorial_one, mul_one, hj, hlast, one_mul]
    rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin (r + 1) => (b i.castSucc).factorial)
      (Finset.mem_univ j)]
    rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin (r + 1) => (shiftProfile b j i).factorial)
      (Finset.mem_univ j)]
    rw [← mul_assoc, hj_val, ← Nat.factorial_succ]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hij : i ≠ j := (Finset.mem_erase.1 hi).1
    have hne : i.castSucc ≠ j.succ := hj ▸ Fin.castSucc_ne_last i
    simp [shiftProfile, hij, hne]
  · have hlast : b (Fin.last (r + 1)) = 0 := last_eq_zero_of_pos_ne_last hb hj hbj
    rw [Fin.prod_univ_castSucc, hlast, Nat.factorial_zero, mul_one]
    let j' : Fin (r + 1) := j.succ.castPred hj
    have hj'_cast : j'.castSucc = j.succ := Fin.castSucc_castPred j.succ hj
    have hj_ne_j' : j ≠ j' := by
      intro h
      have h1 := congrArg Fin.val hj'_cast
      have h2 := congrArg Fin.val h
      simp at h1
      omega
    have hj'_mem : j' ∈ Finset.univ.erase j := Finset.mem_erase.2 ⟨hj_ne_j'.symm, Finset.mem_univ j'⟩
    have hprod_b : ∏ i : Fin (r + 1), (b i.castSucc).factorial =
        (b j.castSucc).factorial * ((b j'.castSucc).factorial *
          ∏ i ∈ (Finset.univ.erase j).erase j', (b i.castSucc).factorial) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ _ hj'_mem]
    have hprod_b' : ∏ i : Fin (r + 1), (shiftProfile b j i).factorial =
        (shiftProfile b j j).factorial * ((shiftProfile b j j').factorial *
          ∏ i ∈ (Finset.univ.erase j).erase j', (shiftProfile b j i).factorial) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ _ hj'_mem]
    have hrest : ∏ i ∈ (Finset.univ.erase j).erase j', (shiftProfile b j i).factorial =
        ∏ i ∈ (Finset.univ.erase j).erase j', (b i.castSucc).factorial := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hij' : i ≠ j' := (Finset.mem_erase.1 hi).1
      have hij : i ≠ j := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
      have hne : i.castSucc ≠ j.succ := fun h =>
        hij' (Fin.castSucc_injective _ (h.trans hj'_cast.symm))
      simp [shiftProfile, hij, hne]
    have hj'_val : shiftProfile b j j' = b j.succ - 1 := by
      unfold shiftProfile
      rw [if_neg hj_ne_j'.symm, if_pos hj'_cast, add_zero, hj'_cast]
    rw [hprod_b, hprod_b', hrest, hj_val, hj'_val, hj'_cast]
    have hfac1 : (b j.castSucc + 1).factorial = (b j.castSucc + 1) * (b j.castSucc).factorial :=
      Nat.factorial_succ _
    have hfac2 : (b j.succ).factorial = b j.succ * (b j.succ - 1).factorial :=
      (Nat.mul_factorial_pred hbj.ne').symm
    rw [hfac1, hfac2]
    ring

private lemma sum_weighted_succ_eq {r : ℕ} {a b : Fin (r + 2) → ℕ}
    (hb : profileOfSize b) (htot : cycleTotal a + cycleTotal b = r + 3) :
    ∑ j : Fin (r + 1), (j.val + 1) * b j.succ = cycleTotal a - 1 := by
  have h1 := hb
  unfold profileOfSize at h1
  rw [Fin.sum_univ_succ] at h1
  have h2 : cycleTotal b = b 0 + ∑ j : Fin (r + 1), b j.succ := by
    unfold cycleTotal
    rw [Fin.sum_univ_succ]
  have h3 : ∑ j : Fin (r + 1), (j.succ.val + 1) * b j.succ =
      (∑ j : Fin (r + 1), (j.val + 1) * b j.succ) + ∑ j : Fin (r + 1), b j.succ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.val_succ]
    ring
  simp only [Fin.val_zero, zero_add, one_mul] at h1
  omega

private lemma fixed_last_card_eq_sum {r : ℕ} {a b : Fin (r + 2) → ℕ}
    (ha : profileOfSize a) (hb : profileOfSize b) (ha0 : 0 < a 0) :
    ((validFinset a b).filter (fun g => g (Fin.last (r + 1)) = Fin.last (r + 1))).card =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => 0 < b j.succ),
        ((validFinset (decZero a) (shiftProfile b j)).filter (fun g' =>
          cycleLen ((finRotate (r + 1))⁻¹ * g') (Fin.last r) = j.val + 1)).card := by
  classical
  set S_fixed := (validFinset a b).filter (fun g => g (Fin.last (r + 1)) = Fin.last (r + 1))
  set J := Finset.univ.filter (fun j : Fin (r + 1) => 0 < b j.succ)
  let T : Fin (r + 1) → Finset (Perm (Fin (r + 1))) := fun j =>
    (validFinset (decZero a) (shiftProfile b j)).filter (fun g' =>
      cycleLen ((finRotate (r + 1))⁻¹ * g') (Fin.last r) = j.val + 1)
  have hcard_eq : S_fixed.card = (J.biUnion T).card := by
    refine Finset.card_bij (fun g hg => (extPerm_surj_fixed (Finset.mem_filter.1 hg).2).choose)
      ?_ ?_ ?_
    · intro g hg
      set g' := (extPerm_surj_fixed (Finset.mem_filter.1 hg).2).choose
      have hg' : extPerm g' = g := (extPerm_surj_fixed (Finset.mem_filter.1 hg).2).choose_spec
      have hvalid : g ∈ validFinset a b := (Finset.mem_filter.1 hg).1
      simp only [validFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hvalid
      set h' : Perm (Fin (r + 1)) := (finRotate (r + 1))⁻¹ * g'
      set k := cycleLen h' (Fin.last r)
      have hk1 : 1 ≤ k := cycleLen_pos h' (Fin.last r)
      have hkr : k ≤ r + 1 := cycleLen_le h' (Fin.last r)
      let j : Fin (r + 1) := ⟨k - 1, by omega⟩
      have hjk : j.val + 1 = k := by dsimp [j]; omega
      have hmerge : ∀ d : ℕ, 1 ≤ d →
          cyclesOfLength ((finRotate (r + 2))⁻¹ * g) d + (if d = k then 1 else 0) =
            cyclesOfLength h' d + (if d = k + 1 then 1 else 0) := by
        intro d hd
        rw [← hg', inv_finRotate_mul_extPerm g']
        exact cyclesOfLength_swap_mul_extPerm h' (Fin.last r) hd
      have hbj : 0 < b j.succ := by
        have hstep := hmerge (j.succ.val + 1) (by omega)
        rw [hvalid.2 j.succ] at hstep
        have heq1 : j.succ.val + 1 ≠ k := by simp [Fin.val_succ]; omega
        have heq2 : j.succ.val + 1 = k + 1 := by simp [Fin.val_succ]; omega
        rw [if_neg heq1, if_pos heq2] at hstep
        omega
      rw [Finset.mem_biUnion]
      refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hbj⟩, ?_⟩
      simp only [T, validFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_⟩, hjk.symm⟩
      · intro i
        have hi := hvalid.1 i.castSucc
        rw [← hg', cyclesOfLength_extPerm] at hi
        unfold decZero
        by_cases hi0 : i = 0
        · subst hi0
          simp only [Fin.castSucc_zero, Fin.val_zero, zero_add, ↓reduceIte] at hi ⊢
          omega
        · have hne : i.val + 1 ≠ 1 := fun h => hi0 (Fin.ext (by rw [Fin.val_zero]; omega))
          simp only [Fin.val_castSucc, hne, ↓reduceIte, hi0] at hi ⊢
          exact hi
      · intro i
        change cyclesOfLength h' (i.val + 1) = shiftProfile b j i
        have hstep := hmerge (i.val + 1) (by omega)
        have hi := hvalid.2 i.castSucc
        simp only [Fin.val_castSucc] at hi
        rw [hi] at hstep
        have hiff1 : i.val + 1 = k ↔ i = j := by
          constructor
          · intro h; ext; omega
          · intro h; subst h; exact hjk
        have hiff2 : i.val + 1 = k + 1 ↔ i.castSucc = j.succ := by
          constructor
          · intro h; ext; simp [Fin.val_succ]; omega
          · intro h; have := congrArg Fin.val h; simp [Fin.val_succ] at this; omega
        simp only [hiff1, hiff2] at hstep
        unfold shiftProfile
        by_cases h1 : i = j
        · rw [h1] at hstep ⊢
          have h2 : j.castSucc ≠ j.succ := by
            intro h; have := congrArg Fin.val h; simp at this
          simp only [↓reduceIte, h2, Nat.sub_zero, add_zero] at hstep ⊢
          omega
        · by_cases h2 : i.castSucc = j.succ
          · rw [h2] at hstep ⊢
            simp only [h1, ↓reduceIte, add_zero] at hstep ⊢
            omega
          · simp only [h1, h2, ↓reduceIte, add_zero, Nat.sub_zero] at hstep ⊢
            omega
    · intro g₁ hg₁ g₂ hg₂ heq
      have h1 := (extPerm_surj_fixed (Finset.mem_filter.1 hg₁).2).choose_spec
      have h2 := (extPerm_surj_fixed (Finset.mem_filter.1 hg₂).2).choose_spec
      rw [← h1, ← h2, heq]
    · intro g' hg'
      rw [Finset.mem_biUnion] at hg'
      obtain ⟨j, hjJ, hg'T⟩ := hg'
      have hbj : 0 < b j.succ := (Finset.mem_filter.1 hjJ).2
      simp only [T, validFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hg'T
      obtain ⟨⟨hga', hgb'⟩, hlen⟩ := hg'T
      set h' : Perm (Fin (r + 1)) := (finRotate (r + 1))⁻¹ * g'
      have hg_mem : extPerm g' ∈ S_fixed := by
        simp only [S_fixed, validFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨?_, ?_⟩, extPerm_last g'⟩
        · intro i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · rw [cyclesOfLength_extPerm]
            have hne1 : (Fin.last (r + 1)).val + 1 ≠ 1 := by simp
            rw [if_neg hne1, cyclesOfLength_eq_zero_of_gt g' (by simp)]
            exact (last_eq_zero_of_pos_ne_last ha (Fin.castSucc_ne_last 0) ha0).symm
          · rw [cyclesOfLength_extPerm]
            have hi' := hga' i'
            unfold decZero at hi'
            by_cases hi0 : i' = 0
            · subst hi0
              simp only [Fin.castSucc_zero, Fin.val_zero, zero_add, ↓reduceIte] at hi' ⊢
              omega
            · have hne : i'.val + 1 ≠ 1 := fun h => hi0 (Fin.ext (by rw [Fin.val_zero]; omega))
              simp only [Fin.val_castSucc, hne, ↓reduceIte, hi0] at hi' ⊢
              exact hi'
        · intro i
          have hmerge : ∀ d : ℕ, 1 ≤ d →
              cyclesOfLength ((finRotate (r + 2))⁻¹ * extPerm g') d +
                (if d = j.val + 1 then 1 else 0) =
              cyclesOfLength h' d + (if d = j.val + 2 then 1 else 0) := by
            intro d hd
            have hm := cyclesOfLength_swap_mul_extPerm h' (Fin.last r) hd
            rw [hlen] at hm
            simpa [h', inv_finRotate_mul_extPerm] using hm
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · have hstep := hmerge (r + 2) (by omega)
            have hzero : cyclesOfLength h' (r + 2) = 0 :=
              cyclesOfLength_eq_zero_of_gt h' (by omega)
            have hne1 : r + 2 ≠ j.val + 1 := by omega
            simp only [Fin.val_last, hzero, hne1, ↓reduceIte, add_zero, zero_add] at hstep ⊢
            by_cases hjlast : j.succ = Fin.last (r + 1)
            · have hval : r + 2 = j.val + 2 := by
                have := congrArg Fin.val hjlast
                simp at this
                omega
              rw [if_pos hval] at hstep
              rw [hstep, last_eq_one_of_pos_last hb (hjlast ▸ hbj)]
            · have hval : r + 2 ≠ j.val + 2 := by
                intro h
                apply hjlast
                ext
                simp
                omega
              rw [if_neg hval] at hstep
              rw [hstep, last_eq_zero_of_pos_ne_last hb hjlast hbj]
          · have hstep := hmerge (i'.val + 1) (by omega)
            rw [hgb' i'] at hstep
            have hiff1 : i'.val + 1 = j.val + 1 ↔ i' = j := by
              constructor
              · intro h; ext; omega
              · intro h; subst h; rfl
            have hiff2 : i'.val + 1 = j.val + 2 ↔ i'.castSucc = j.succ := by
              constructor
              · intro h; ext; simp [Fin.val_succ]; omega
              · intro h; have := congrArg Fin.val h; simp [Fin.val_succ] at this; omega
            simp only [Fin.val_castSucc, hiff1, hiff2] at hstep ⊢
            unfold shiftProfile at hstep
            by_cases hcas : i'.castSucc = j.succ
            · have hne : i' ≠ j := by
                intro h; subst h
                have := congrArg Fin.val hcas; simp at this
              have hbpos : 0 < b j.succ := hbj
              simp only [hne, hcas, ↓reduceIte, add_zero] at hstep ⊢
              omega
            · simp only [hcas, ↓reduceIte, Nat.sub_zero, add_zero] at hstep
              omega
      refine ⟨extPerm g', hg_mem, ?_⟩
      exact extPerm_injective (extPerm_surj_fixed (Finset.mem_filter.1 hg_mem).2).choose_spec
  rw [hcard_eq, Finset.card_biUnion]
  intro j₁ _ j₂ _ hne
  change Disjoint (T j₁) (T j₂)
  rw [Finset.disjoint_left]
  intro g' h1 h2
  have hl1 := (Finset.mem_filter.1 h1).2
  have hl2 := (Finset.mem_filter.1 h2).2
  apply hne
  ext
  omega

private lemma exists_pos_zero {n : ℕ} (hn : 0 < n) {a b : Fin n → ℕ}
    (ha : profileOfSize a) (hb : profileOfSize b) (htot : cycleTotal a + cycleTotal b = n + 1) :
    0 < a ⟨0, hn⟩ ∨ 0 < b ⟨0, hn⟩ := by
  have hbound : ∀ c : Fin n → ℕ, profileOfSize c → 2 * cycleTotal c ≤ n + c ⟨0, hn⟩ := by
    intro c hc
    have hsum : ∑ i : Fin n, 2 * c i ≤
        ∑ i : Fin n, ((i.val + 1) * c i + if i = ⟨0, hn⟩ then c i else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i = ⟨0, hn⟩
      · subst hi; simp; omega
      · have hpos : 1 ≤ i.val := by
          have : i.val ≠ 0 := fun h => hi (Fin.ext h)
          omega
        rw [if_neg hi, add_zero]
        nlinarith
    calc
      2 * cycleTotal c = ∑ i : Fin n, 2 * c i := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin n, ((i.val + 1) * c i + if i = ⟨0, hn⟩ then c i else 0) := hsum
      _ = (∑ i : Fin n, (i.val + 1) * c i) + c ⟨0, hn⟩ := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      _ = n + c ⟨0, hn⟩ := by rw [hc]
  have hba := hbound a ha
  have hbb := hbound b hb
  omega

private lemma main_formula_aux : ∀ (n : ℕ), 0 < n → ∀ (a b : Fin n → ℕ),
    profileOfSize a → profileOfSize b → cycleTotal a + cycleTotal b = n + 1 →
      jointCount a b * (∏ i : Fin n, (a i).factorial * (b i).factorial) =
        n * (cycleTotal a - 1).factorial * (cycleTotal b - 1).factorial := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro _ a b ha hb htot
    cases m with
    | zero =>
      have ha0 : a 0 = 1 := by
        unfold profileOfSize at ha
        simpa using ha
      have hb0 : b 0 = 1 := by
        unfold profileOfSize at hb
        simpa using hb
      have hcard : jointCount a b = 1 := by
        rw [jointCount_eq_card_validFinset htot]
        have hval : validFinset a b = {1} := by
          ext g
          simp only [validFinset, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          have hg1 : g = 1 := by
            ext x
            have hx1 : (g x).val = 0 := by omega
            have hx2 : ((1 : Perm (Fin 1)) x).val = 0 := by omega
            exact hx1.trans hx2.symm
          subst hg1
          simp [cyclesOfLength, ha0, hb0]
        rw [hval, Finset.card_singleton]
      have hta : cycleTotal a = 1 := by unfold cycleTotal; simpa using ha0
      have htb : cycleTotal b = 1 := by unfold cycleTotal; simpa using hb0
      simp [hcard, ha0, hb0, hta, htb]
    | succ r =>
      have hstep : ∀ (a b : Fin (r + 2) → ℕ),
          profileOfSize a → profileOfSize b → cycleTotal a + cycleTotal b = r + 3 →
          0 < a 0 →
          jointCount a b * (∏ i : Fin (r + 2), (a i).factorial * (b i).factorial) =
            (r + 2) * (cycleTotal a - 1).factorial * (cycleTotal b - 1).factorial := by
        intro a b ha hb htot ha0
        rw [Finset.prod_mul_distrib, ← mul_assoc]
        set Pa := ∏ i : Fin (r + 2), (a i).factorial
        set Pb := ∏ i : Fin (r + 2), (b i).factorial
        set Pa' := ∏ i : Fin (r + 1), (decZero a i).factorial
        have hPa : Pa = a 0 * Pa' := prod_factorial_decZero ha ha0
        have hrot_top : (r + 2) *
            ((validFinset a b).filter (fun g => g (Fin.last (r + 1)) = Fin.last (r + 1))).card =
            a 0 * jointCount a b := by
          rw [jointCount_eq_card_validFinset htot]
          refine rot_double_count a b (fun g x => g x = x) (fun g x => by simp) ?_
            (Fin.last (r + 1))
          intro g hg
          simp only [validFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hg
          have h1 := card_filter_cycleLen_eq g (d := 1) le_rfl
          have hset : Finset.univ.filter (fun x : Fin (r + 2) => g x = x) =
              Finset.univ.filter (fun x : Fin (r + 2) => cycleLen g x = 1) := by
            ext x; simp [cycleLen_eq_one_iff]
          rw [hset, h1, one_mul]
          simpa using hg.1 0
        have hdecomp := fixed_last_card_eq_sum ha hb ha0
        set J := Finset.univ.filter (fun j : Fin (r + 1) => 0 < b j.succ)
        have hta2 : 2 ≤ cycleTotal a := two_le_cycleTotal_of_pos_zero ha ha0
        have hta' : cycleTotal (decZero a) = cycleTotal a - 1 := cycleTotal_decZero ha ha0
        have ha' : profileOfSize (decZero a) := profileOfSize_decZero ha ha0
        have hterm : ∀ j ∈ J,
            (r + 1) * ((validFinset (decZero a) (shiftProfile b j)).filter (fun g' =>
              cycleLen ((finRotate (r + 1))⁻¹ * g') (Fin.last r) = j.val + 1)).card * Pa' * Pb =
            (j.val + 1) * b j.succ * ((r + 1) * (cycleTotal a - 2).factorial *
              (cycleTotal b - 1).factorial) := by
          intro j hj
          have hbj : 0 < b j.succ := (Finset.mem_filter.1 hj).2
          have hb' : profileOfSize (shiftProfile b j) := profileOfSize_shiftProfile hb hbj
          have htb' : cycleTotal (shiftProfile b j) = cycleTotal b :=
            cycleTotal_shiftProfile hb hbj
          have htot' : cycleTotal (decZero a) + cycleTotal (shiftProfile b j) = r + 2 := by
            omega
          have hrot_bot : (r + 1) *
              ((validFinset (decZero a) (shiftProfile b j)).filter (fun g' =>
                cycleLen ((finRotate (r + 1))⁻¹ * g') (Fin.last r) = j.val + 1)).card =
              (j.val + 1) * shiftProfile b j j * jointCount (decZero a) (shiftProfile b j) := by
            rw [jointCount_eq_card_validFinset htot']
            refine rot_double_count (decZero a) (shiftProfile b j)
              (fun g' x => cycleLen ((finRotate (r + 1))⁻¹ * g') x = j.val + 1) ?_ ?_
              (Fin.last r)
            · intro g' x
              have heq : (finRotate (r + 1))⁻¹ *
                  (finRotate (r + 1) * g' * (finRotate (r + 1))⁻¹) =
                  finRotate (r + 1) * ((finRotate (r + 1))⁻¹ * g') * (finRotate (r + 1))⁻¹ := by
                group
              rw [heq, cycleLen_conj]
            · intro g' hg'
              simp only [validFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hg'
              rw [card_filter_cycleLen_eq _ (by omega), hg'.2 j]
          have hih := ih (Nat.succ_pos r) (decZero a) (shiftProfile b j) ha' hb' htot'
          rw [Finset.prod_mul_distrib, ← mul_assoc, hta', htb'] at hih
          have hsub : cycleTotal a - 1 - 1 = cycleTotal a - 2 := by omega
          rw [hsub] at hih
          have hPb := prod_factorial_shiftProfile hb hbj
          calc
            (r + 1) * ((validFinset (decZero a) (shiftProfile b j)).filter (fun g' =>
                cycleLen ((finRotate (r + 1))⁻¹ * g') (Fin.last r) = j.val + 1)).card * Pa' * Pb
              = (j.val + 1) * shiftProfile b j j * jointCount (decZero a) (shiftProfile b j) *
                  Pa' * Pb := by rw [hrot_bot]
            _ = (j.val + 1) * (jointCount (decZero a) (shiftProfile b j) * Pa') *
                  (shiftProfile b j j * Pb) := by ring
            _ = (j.val + 1) * (jointCount (decZero a) (shiftProfile b j) * Pa') *
                  (b j.succ * ∏ i : Fin (r + 1), (shiftProfile b j i).factorial) := by rw [hPb]
            _ = (j.val + 1) * b j.succ *
                  (jointCount (decZero a) (shiftProfile b j) * Pa' *
                    ∏ i : Fin (r + 1), (shiftProfile b j i).factorial) := by ring
            _ = (j.val + 1) * b j.succ *
                  ((r + 1) * (cycleTotal a - 2).factorial * (cycleTotal b - 1).factorial) := by
              rw [hih]
        have hsum_J : ∑ j ∈ J, (j.val + 1) * b j.succ = cycleTotal a - 1 := by
          rw [← sum_weighted_succ_eq hb htot]
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro j _ hj
          simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hj
          simp [hj]
        have hfac_a : (cycleTotal a - 1) * (cycleTotal a - 2).factorial =
            (cycleTotal a - 1).factorial := by
          have hpos : 0 < cycleTotal a - 1 := by omega
          have hsub : cycleTotal a - 1 - 1 = cycleTotal a - 2 := by omega
          rw [← hsub]
          exact Nat.mul_factorial_pred hpos.ne'
        have hmain_mul : (r + 1) * (jointCount a b * Pa * Pb) =
            (r + 1) * ((r + 2) * (cycleTotal a - 1).factorial * (cycleTotal b - 1).factorial) := by
          calc
            (r + 1) * (jointCount a b * Pa * Pb)
              = (r + 1) * (a 0 * jointCount a b) * Pa' * Pb := by rw [hPa]; ring
            _ = (r + 1) * ((r + 2) * ((validFinset a b).filter
                  (fun g => g (Fin.last (r + 1)) = Fin.last (r + 1))).card) * Pa' * Pb := by
                rw [← hrot_top]
            _ = (r + 2) * ((r + 1) * ∑ j ∈ J,
                  ((validFinset (decZero a) (shiftProfile b j)).filter (fun g' =>
                    cycleLen ((finRotate (r + 1))⁻¹ * g') (Fin.last r) = j.val + 1)).card) *
                  Pa' * Pb := by rw [hdecomp]; ring
            _ = (r + 2) * ∑ j ∈ J,
                  ((r + 1) * ((validFinset (decZero a) (shiftProfile b j)).filter (fun g' =>
                    cycleLen ((finRotate (r + 1))⁻¹ * g') (Fin.last r) = j.val + 1)).card *
                    Pa' * Pb) := by
                simp only [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ => by ring
            _ = (r + 2) * ∑ j ∈ J,
                  ((j.val + 1) * b j.succ *
                    ((r + 1) * (cycleTotal a - 2).factorial * (cycleTotal b - 1).factorial)) := by
                rw [Finset.sum_congr rfl hterm]
            _ = (r + 2) * ((∑ j ∈ J, (j.val + 1) * b j.succ) *
                  ((r + 1) * (cycleTotal a - 2).factorial * (cycleTotal b - 1).factorial)) := by
                rw [Finset.sum_mul]
            _ = (r + 2) * ((cycleTotal a - 1) *
                  ((r + 1) * (cycleTotal a - 2).factorial * (cycleTotal b - 1).factorial)) := by
                rw [hsum_J]
            _ = (r + 1) * ((r + 2) * ((cycleTotal a - 1) * (cycleTotal a - 2).factorial) *
                  (cycleTotal b - 1).factorial) := by ring
            _ = (r + 1) * ((r + 2) * (cycleTotal a - 1).factorial *
                  (cycleTotal b - 1).factorial) := by rw [hfac_a]
        exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos r) hmain_mul
      rcases exists_pos_zero (Nat.succ_pos (r + 1)) ha hb htot with ha0 | hb0
      · exact hstep a b ha hb htot ha0
      · have hsym := hstep b a hb ha (by omega) hb0
        rw [jointCount_comm b a] at hsym
        have hprod_comm : (∏ i : Fin (r + 2), (b i).factorial * (a i).factorial) =
            (∏ i : Fin (r + 2), (a i).factorial * (b i).factorial) :=
          Finset.prod_congr rfl fun i _ => mul_comm _ _
        rw [hprod_comm] at hsym
        rw [hsym]
        ring

end OMA_P_mo_378236

theorem OMA.solution : type_of% @OMA.S_mo_378236.main := by
  intro n hn a b
  exact ⟨OMA_P_mo_378236.main_formula_aux n hn a b,
    OMA_P_mo_378236.jointCount_eq_zero_of_not_compat⟩
