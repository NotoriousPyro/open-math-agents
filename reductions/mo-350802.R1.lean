import OMAStatements.S_mo_350802

/-! Averaging a fixed equipartition over all permutations. -/
namespace OMA.PartitionDensity
open Finset

/-- In a finite transitive permutation action, any k points whose every
translate meets a given family certify a lower bound for its size. -/
private theorem averaging_cover {X I G : Type*} [Fintype X] [Fintype I] [Fintype G]
    [Nonempty G] (act : G → Equiv.Perm X) (base : I → X) (v : X → ℕ) (point : X)
    (translate : ∀ x y : X, ∃ E : Equiv.Perm G, ∀ g, act g x = act (E g) y)
    (cover : ∀ g : G, ∃ i, 1 ≤ v (act g (base i))) :
    Fintype.card X ≤ Fintype.card I * ∑ x, v x := by
  classical
  let w (x : X) := ∑ g : G, v (act g x)
  have constant (x : X) : w x = w point := by
    obtain ⟨E, h⟩ := translate x point
    calc w x = ∑ g : G, v (act (E g) point) := by simp only [w, h]
         _ = w point := Equiv.sum_comp E (fun g => v (act g point))
  have local_bound (g : G) : 1 ≤ ∑ i : I, v (act g (base i)) := by
    obtain ⟨i, hi⟩ := cover g
    exact hi.trans (Finset.single_le_sum (fun j _ => Nat.zero_le (v (act g (base j))))
      (Finset.mem_univ i))
  have lower : Fintype.card G ≤ Fintype.card I * w point := calc
    Fintype.card G = ∑ _ : G, 1 := by simp
    _ ≤ ∑ g : G, ∑ i : I, v (act g (base i)) := Finset.sum_le_sum (fun g _ => local_bound g)
    _ = ∑ i : I, w (base i) := Finset.sum_comm
    _ = Fintype.card I * w point := by simp only [constant, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
  have total : Fintype.card X * w point = Fintype.card G * ∑ x, v x := calc
    Fintype.card X * w point = ∑ x : X, w x := by simp only [constant, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
    _ = ∑ g : G, ∑ x : X, v (act g x) := Finset.sum_comm
    _ = Fintype.card G * ∑ x, v x := by simp only [Equiv.sum_comp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
  have bound : Fintype.card X * Fintype.card G ≤ (Fintype.card I * ∑ x, v x) * Fintype.card G := calc
    _ ≤ Fintype.card X * (Fintype.card I * w point) := Nat.mul_le_mul_left _ lower
    _ = Fintype.card I * (Fintype.card X * w point) := by ring
    _ = _ := by rw [total]; ring
  exact Nat.le_of_mul_le_mul_right bound Fintype.card_pos

end OMA.PartitionDensity
namespace OMA.PartitionDensity
open Finset

private theorem map_between {V : Type*} [Fintype V] (s t : Finset V) (hc : s.card = t.card) :
    ∃ e : Equiv.Perm V, s.map e.toEmbedding = t := by
  classical
  let e : ↥s ≃ ↥t := Fintype.equivOfCardEq (by simpa using hc)
  refine ⟨e.extendSubtype, Finset.eq_of_subset_of_card_le ?_ (by simp [hc])⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
  exact e.extendSubtype_mem y hy

/-- A uniformly sampled set of size n belongs to a k-partition-large family
with probability at least 1/k when the ground set has k*n elements. -/
theorem equipartition_density {k n : ℕ} (hk : 0 < k)
    (A : Set (Finset (Fin (k*n)))) (hA : OMA.S_mo_350802.PartitionLarge k A) :
    (1:ℝ)/k ≤ OMA.S_mo_350802.fraction (Finset.univ.powersetCard n) (· ∈ A) := by
  classical
  let V := Fin (k*n)
  let samples : Finset (Finset V) := Finset.univ.powersetCard n
  let X := ↥samples
  let grid : Fin k × Fin n ≃ V := finProdFinEquiv
  let slot (i : Fin k) : Fin n ↪ V := ⟨fun j => grid (i,j), fun _ _ h => (Prod.mk.inj (grid.injective h)).2⟩
  let B (i : Fin k) : X := ⟨Finset.univ.map (slot i), by simp [samples, Finset.mem_powersetCard]⟩
  let act (g : Equiv.Perm V) : Equiv.Perm X :=
    g.finsetCongr.subtypeEquiv (fun S => by
      change S ∈ samples ↔ S.map g.toEmbedding ∈ samples
      simp [samples, Finset.mem_powersetCard])
  let v (S : X) : ℕ := if S.val ∈ A then 1 else 0
  have transitive (x y : X) : ∃ E : Equiv.Perm (Equiv.Perm V), ∀ g, act g x = act (E g) y := by
    have hx : x.val.card = n := (Finset.mem_powersetCard.mp x.property).2
    have hy : y.val.card = n := (Finset.mem_powersetCard.mp y.property).2
    obtain ⟨e, he⟩ := map_between y.val x.val (hy.trans hx.symm)
    refine ⟨Equiv.mulRight e, ?_⟩
    intro g
    apply Subtype.ext
    change x.val.map g.toEmbedding = y.val.map (g*e).toEmbedding
    rw [← he, Finset.map_map]
    rfl
  have covers (g : Equiv.Perm V) : ∃ i, 1 ≤ v (act g (B i)) := by
    let f (z : V) : Fin k := (grid.symm (g.symm z)).1
    obtain ⟨i, hi⟩ := hA f
    have heq : (act g (B i)).val = Finset.univ.filter (fun z => f z = i) := by
      ext z
      change z ∈ (Finset.univ.map (slot i)).map g.toEmbedding ↔ _
      constructor
      · intro h
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp h
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (grid.symm (g.symm (g (grid (i,j))))).1 = i
        simp
      · intro h
        have hi' := (Finset.mem_filter.mp h).2
        refine Finset.mem_map.mpr ⟨g.symm z, ?_, g.apply_symm_apply _⟩
        refine Finset.mem_map.mpr ⟨(grid.symm (g.symm z)).2, Finset.mem_univ _, ?_⟩
        change grid (i, _) = g.symm z
        apply grid.symm.injective
        rw [grid.symm_apply_apply]
        exact Prod.ext hi'.symm rfl
    refine ⟨i, ?_⟩
    change 1 ≤ if (act g (B i)).val ∈ A then 1 else 0
    rw [if_pos (show (act g (B i)).val ∈ A by rw [heq]; exact hi)]
  have mass : (∑ x : X, v x) = (samples.filter (· ∈ A)).card := by
    change (∑ x : ↥samples, if x.val ∈ A then 1 else 0 : ℕ) = _
    rw [Finset.univ_eq_attach, samples.sum_attach (fun s => if s ∈ A then (1:ℕ) else 0)]
    simp only [Finset.sum_boole, Nat.cast_id]
    congr 1
  let point := B ⟨0,hk⟩
  have bd := averaging_cover act B v point transitive covers
  rw [mass, Fintype.card_fin] at bd
  have size : Fintype.card X = samples.card := Fintype.card_coe _
  rw [size] at bd
  have sp : 0 < samples.card := Finset.card_pos.mpr ⟨point.val,point.property⟩
  change (1:ℝ)/k ≤ ((samples.filter (· ∈ A)).card : ℝ) / samples.card
  apply (div_le_div_iff₀ (by exact_mod_cast hk) (by exact_mod_cast sp)).mpr
  rw [one_mul, mul_comm]
  exact_mod_cast bd

end OMA.PartitionDensity



/-! Kahn–Kalai–Linial bounds give large fixed coalitions on the cube and on a
uniform slice. The proof uses the one-sided probability of crossing
under a coordinate flip or a transposition. It equals half the usual influence,
since the maps are measure-preserving involutions. -/
namespace OMA.R_mo_350802_R1
open OMA.S_mo_350802 Finset

/- Qualitative KKL bound on the Boolean cube, uniform over intermediate densities. -/
/- Qualitative KKL bound for transpositions on a fixed-density slice. -/
private theorem frac_le_one {N : ℕ} (D : Finset (Finset (Fin N))) (P : Finset (Fin N) → Prop) :
    fraction D P ≤ 1 := by
  classical
  unfold fraction
  by_cases h : D.card = 0
  · simp [h]
  · apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h : (0:ℝ)<D.card)).mpr
    exact_mod_cast card_filter_le D P

private theorem frac_mono {N : ℕ} (D : Finset (Finset (Fin N))) {P Q : Finset (Fin N) → Prop}
    (h : ∀ S, P S → Q S) : fraction D P ≤ fraction D Q := by
  classical
  unfold fraction
  gcongr
  exact h _

private theorem gain {N : ℕ} (D : Finset (Finset (Fin N))) (B E : Finset (Fin N) → Prop)
    {Q : Finset (Fin N) → Prop} (hq : ∀ S, B S → Q S) (he : ∀ S, E S → ¬ B S ∧ Q S) :
    fraction D B + fraction D E ≤ fraction D Q := by
  classical
  have dis : Disjoint (D.filter B) (D.filter E) := by
    refine disjoint_left.mpr ?_
    intro S hb hs
    exact (he S (mem_filter.mp hs).2).1 (mem_filter.mp hb).2
  have sub : D.filter B ∪ D.filter E ⊆ D.filter Q := by
    intro S hs
    rcases mem_union.mp hs with hb | he'
    · obtain ⟨hd,hb⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨hd,hq S hb⟩
    · obtain ⟨hd,hh⟩ := mem_filter.mp he'
      exact mem_filter.mpr ⟨hd,(he S hh).2⟩
  have b := card_le_card sub
  rw [card_union_of_disjoint dis] at b
  unfold fraction
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast b

/- A fixed coalition is built deterministically. Each successful step may add
at most two points, so the same induction treats flips and swaps. -/
private theorem iterate {V : Type} [Fintype V] (mass : Finset V → ℝ)
    (c δ ε : ℝ) (hc : 0 < c) (hd : 0 < δ) (N : ℕ) (hn : 8 ≤ δ * (N:ℝ))
    (start : c ≤ mass ∅) (cap : ∀ T, mass T ≤ 1)
    (step : ∀ T, c ≤ mass T → mass T < 1-ε → ∃ U : Finset V,
      U.card ≤ T.card + 2 ∧ mass T + (16/δ)/N ≤ mass U) :
    ∃ T : Finset V, (T.card : ℝ) < δ*N ∧ 1-ε ≤ mass T := by
  classical
  let q := ⌊δ*(N:ℝ)/4⌋₊
  have xnonneg : 0 ≤ δ*(N:ℝ)/4 := by positivity
  have qle : (q:ℝ) ≤ δ*N/4 := Nat.floor_le xnonneg
  have qgt : δ*N/4 < (q:ℝ)+1 := Nat.lt_floor_add_one _
  have nn : (0:ℝ)<N := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hd.le h]
  let inc := (16/δ)/(N:ℝ)
  have ipos : 0 < inc := by dsimp [inc]; positivity
  have qinc : 1 < (q:ℝ)*inc := by
    dsimp [inc]
    field_simp [hd.ne',nn.ne']
    nlinarith only [hn,qgt]
  by_contra! fail
  have reach (i : ℕ) (hi : i ≤ q) :
      ∃ T : Finset V, T.card ≤ 2*i ∧ c+i*inc ≤ mass T := by
    induction i with
    | zero => exact ⟨∅, by simp, by simpa using start⟩
    | succ i ih =>
      obtain ⟨T,ht,hm⟩ := ih (by omega)
      have htc : (T.card : ℝ) ≤ 2*(i:ℝ) := by exact_mod_cast ht
      have iq : (i:ℝ) ≤ q := by exact_mod_cast (show i≤q by omega)
      have small : (T.card : ℝ)<δ*N := by linarith
      have lower : c ≤ mass T := by nlinarith [mul_nonneg (Nat.cast_nonneg i (α:=ℝ)) ipos.le]
      obtain ⟨U,hu,hgain⟩ := step T lower (fail T small)
      refine ⟨U, by omega, ?_⟩
      push_cast
      change mass T + inc ≤ mass U at hgain
      nlinarith
  obtain ⟨T, _, hT⟩ := reach q (le_refl _)
  linarith [cap T]

private theorem agrees_extend {N : ℕ} {A : Set (Finset (Fin N))} {S S' T T' : Finset (Fin N)}
    (sub : T ⊆ T') (outside : ∀ x ∉ T', x ∈ S ↔ x ∈ S')
    (ok : (∃ V ∈ A, S' \ T = V \ T)) : (∃ V ∈ A, S \ T' = V \ T') := by
  obtain ⟨U,hu,h⟩ := ok
  refine ⟨U,hu,?_⟩
  ext x
  by_cases hx : x ∈ T'
  · simp [hx]
  · have hx' : x ∉ T := fun hT => hx (sub hT)
    have hmem := Finset.ext_iff.mp h x
    simpa [hx, outside x hx] using (show x ∈ S' ↔ x ∈ U by simpa [hx'] using hmem)

private theorem budget {δ : ℝ} (hd : 0 < δ) {N : ℕ} (h : ⌈8/δ⌉₊ ≤ N) : 8 ≤ δ*(N:ℝ) := by
  have hr : 8/δ ≤ (N:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h)
  simpa [mul_comm] using (div_le_iff₀ hd).mp hr

private theorem cube_part (kkl : (∀ c ε L : ℝ, 0 < c → 0 < ε → 0 < L →
  ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ B : Set (Finset (Fin N)),
    c ≤ fraction univ (· ∈ B) → fraction univ (· ∈ B) < 1-ε →
    ∃ i : Fin N, L/N ≤ fraction univ (fun S => S ∉ B ∧ (if i ∈ S then S.erase i else insert i S) ∈ B))) : AgreementQuestion := by
  classical
  intro c δ ε hc hd he
  obtain ⟨N₀,inf⟩ := kkl c ε (16/δ) hc he (by positivity)
  refine ⟨max N₀ ⌈8/δ⌉₊, ?_⟩
  intro N hn A hA
  let mass (T : Finset (Fin N)) := fraction univ ((fun S => ∃ V ∈ A, S \ T = V \ T))
  have emp : (fun S => ∃ V ∈ A, S \ ∅ = V \ ∅) = fun S => S ∈ A := by funext S; simp
  have start : c ≤ mass ∅ := by simpa [mass,emp] using hA
  apply iterate mass c δ ε hc hd N (budget hd ((le_max_right ..).trans hn)) start
    (fun _ => frac_le_one _ _)
  intro T low small
  let B : Set (Finset (Fin N)) := {S | (∃ V ∈ A, S \ T = V \ T)}
  obtain ⟨i,hi⟩ := inf N ((le_max_left ..).trans hn) B low small
  refine ⟨insert i T, by have := card_insert_le i T; omega, ?_⟩
  have hgain := gain univ (· ∈ B) (fun S => S ∉ B ∧ (if i ∈ S then S.erase i else insert i S) ∈ B)
    (Q:=(fun S => ∃ V ∈ A, S \ (insert i T) = V \ (insert i T)))
    (fun _ h => agrees_extend (subset_insert ..) (fun _ _ => Iff.rfl) h)
    (fun S h => ⟨h.1, agrees_extend (subset_insert ..) (fun x hx => by
      have ne : x ≠ i := fun hi => hx (hi ▸ mem_insert_self ..)
      split <;> simp [ne]) h.2⟩)
  exact (add_le_add (le_refl _) hi).trans hgain

private theorem exchange_subset {N : ℕ} (i j : Fin N) (S : Finset (Fin N)) :
    S.map (Equiv.swap i j).toEmbedding ⊆ insert i (insert j S) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  by_cases h : y = i
  · simp [h]
  by_cases h' : y = j
  · simp [h']
  simp [Equiv.swap_apply_of_ne_of_ne h h',hy]

private theorem slice_part (kkl : (∀ (k : ℕ) (c ε L : ℝ), 0 < k → 0 < c → 0 < ε → 0 < L →
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ B : Set (Finset (Fin (k*n))),
    c ≤ fraction (univ.powersetCard n) (· ∈ B) →
    fraction (univ.powersetCard n) (· ∈ B) < 1-ε →
    ∃ i j : Fin (k*n), L/(k*n:ℕ) ≤ fraction (univ.powersetCard n)
      (fun S => S ∉ B ∧ S.map (Equiv.swap i j).toEmbedding ∈ B)))
    (balanced : ∀ (k n : ℕ), 0 < k → ∀ A : Set (Finset (Fin (k*n))), PartitionLarge k A →
      (1:ℝ)/k ≤ fraction (univ.powersetCard n) (· ∈ A)) : PartitionQuestion := by
  classical
  intro k δ hk hd hhalf ε he
  have kc : (0:ℝ)<k := by exact_mod_cast hk
  have cpos : 0 < (1:ℝ)/k := by positivity
  obtain ⟨n₀, inf⟩ := kkl k (1/k) ε (16/δ) hk cpos he (by positivity)
  refine ⟨max n₀ ⌈8/δ⌉₊, ?_⟩
  intro n hn A large upward
  let D := (univ : Finset (Fin (k*n))).powersetCard n
  let mass (T : Finset (Fin (k*n))) := fraction D (fun S => S ∪ T ∈ A)
  have start : (1:ℝ)/k ≤ mass ∅ := by simpa [mass,D] using balanced k n hk A large
  have nb : n ≤ k*n := by simpa using Nat.mul_le_mul_right n hk
  obtain ⟨T,ts,good⟩ := iterate mass (1/k) δ ε cpos hd (k*n)
    (budget hd (((le_max_right ..).trans hn).trans nb)) start (fun _ => frac_le_one _ _)
    (fun T low small => by
      let B : Set (Finset (Fin (k*n))) := {S | S ∪ T ∈ A}
      obtain ⟨i,j,hij⟩ := inf n ((le_max_left ..).trans hn) B low small
      let U := insert i (insert j T)
      have tu : T ⊆ U := (subset_insert j T).trans (subset_insert i _)
      refine ⟨U, by have h1 := card_insert_le j T; have h2 := card_insert_le i (insert j T); dsimp [U]; omega, ?_⟩
      have gain' := gain D (· ∈ B) (fun S => S ∉ B ∧ S.map (Equiv.swap i j).toEmbedding ∈ B) (Q:=fun S => S ∪ U ∈ A)
        (fun S h => upward (union_subset_union_right tu) h)
        (fun S h => ⟨h.1, upward (union_subset (fun x hx => by
          rcases mem_insert.mp (exchange_subset i j S hx) with rfl | hx'
          · exact mem_union_right _ (mem_insert_self ..)
          rcases mem_insert.mp hx' with rfl | hx''
          · exact mem_union_right _ (mem_insert_of_mem (mem_insert_self ..))
          · exact mem_union_left _ hx'') (tu.trans subset_union_right)) h.2⟩)
      exact (add_le_add (le_refl _) hij).trans gain')
  let count := ⌊δ*((k*n:ℕ):ℝ)⌋₊
  have tc : T.card ≤ count := Nat.le_floor ts.le
  have hN : 0 ≤ ((k*n:ℕ):ℝ) := Nat.cast_nonneg _
  have hδ : δ ≤ 1 := by linarith
  have leN : (count:ℝ) ≤ ((k*n:ℕ):ℝ) := (Nat.floor_le (mul_nonneg hd.le hN)).trans
    (by simpa using (mul_le_mul_of_nonneg_right hδ hN))
  have cN : count ≤ (univ : Finset (Fin (k*n))).card := by simpa using (show count ≤ k*n by exact_mod_cast leN)
  obtain ⟨U,tu,_,hu⟩ := exists_subsuperset_card_eq (subset_univ T) tc cN
  exact ⟨U,hu,good.trans (frac_mono D (fun S h => upward (union_subset_union_right tu) h))⟩

/- The conventional influence of a permutation is the probability that
membership changes. The coefficient below can depend on the slice density. -/
/-- Boolean-cube KKL, expressed for the indicator of a family of subsets. -/
def H1 : Prop := ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, 0 < N →
  ∀ B : Set (Finset (Fin N)), ∃ i : Fin N,
    let μ := fraction univ (· ∈ B)
    K * (μ*(1-μ)) * Real.log N/N ≤ fraction univ (fun S => ¬ (S ∈ B ↔ (if i ∈ S then S.erase i else insert i S) ∈ B))

/-- The KKL theorem for transpositions on the uniform slice at fixed density
1/k. The constants are allowed to depend on k. -/
def H2 : Prop := ∀ k : ℕ, 0 < k → ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n →
  ∀ B : Set (Finset (Fin (k*n))), ∃ i j : Fin (k*n),
    let D := (univ : Finset (Fin (k*n))).powersetCard n
    let μ := fraction D (· ∈ B)
    K * (μ*(1-μ)) * Real.log (k*n:ℕ)/(k*n:ℕ) ≤ fraction D (fun S => ¬ (S ∈ B ↔ S.map (Equiv.swap i j).toEmbedding ∈ B))

theorem split_influence {N : ℕ} (D : Finset (Finset (Fin N)))
    (B : Set (Finset (Fin N))) (g : Finset (Fin N) → Finset (Fin N))
    (inv : Function.Involutive g) (stay : ∀ S ∈ D, g S ∈ D) :
    fraction D (fun S => ¬ (S ∈ B ↔ g S ∈ B)) = 2 * fraction D (fun S => S ∉ B ∧ g S ∈ B) := by
  classical
  let plus := D.filter (fun S => S ∉ B ∧ g S ∈ B)
  let minus := D.filter (fun S => S ∈ B ∧ g S ∉ B)
  have fwd (S) (h : S ∈ plus) : g S ∈ minus := by
    obtain ⟨hd,hb,hg⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨stay _ hd,hg,by simpa [inv S] using hb⟩
  have back (S) (h : S ∈ minus) : g S ∈ plus := by
    obtain ⟨hd,hb,hg⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨stay _ hd,hg,by simpa [inv S] using hb⟩
  have cardEq : plus.card = minus.card := card_bij (fun S _ => g S) fwd
    (fun _ _ _ _ eq => inv.injective eq) (fun S hs => ⟨g S,back S hs,inv S⟩)
  have dis : Disjoint plus minus := disjoint_left.mpr
    (fun _ hp hm => (mem_filter.mp hp).2.1 (mem_filter.mp hm).2.1)
  have eq : D.filter (fun S => ¬ (S ∈ B ↔ g S ∈ B)) = plus ∪ minus := by
    ext S
    by_cases h : S ∈ B <;> by_cases hg : g S ∈ B <;> simp [plus, minus,h,hg]
  have val (P : Finset (Fin N) → Prop) [DecidablePred P] :
      fraction D P = ((D.filter P).card:ℝ)/D.card := by
    unfold fraction
    rw [filter_congr_decidable D P (Classical.decPred P)]
  rw [val (fun S => ¬ (S ∈ B ↔ g S ∈ B)), val (fun S => S ∉ B ∧ g S ∈ B), eq,card_union_of_disjoint dis,← cardEq]
  push_cast
  ring

private theorem flip_inv {N : ℕ} (i : Fin N) : Function.Involutive (fun S : Finset (Fin N) => if i ∈ S then S.erase i else insert i S) := by
  intro S
  by_cases h : i ∈ S <;> simp [h]

private theorem exchange_inv {N : ℕ} (i j : Fin N) : Function.Involutive (fun S : Finset (Fin N) => S.map (Equiv.swap i j).toEmbedding) := by
  intro S
  ext x
  simp

private theorem log_budget {K c ε L : ℝ} (hK : 0 < K) (hc : 0 < c) (he : 0 < ε) :
    ∃ M : ℕ, ∀ N ≥ M, ∀ μ y : ℝ, c ≤ μ → μ < 1-ε →
      K*(μ*(1-μ))*Real.log N/N ≤ 2*y → L/N ≤ y := by
  have logInf := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨M, hm⟩ := Filter.eventually_atTop.mp (logInf.eventually_ge_atTop (2*L/(K*(c*ε))))
  refine ⟨max M 1, ?_⟩
  intro N hn μ y low high h
  have pos : 0 < K*(c*ε) := by positivity
  have hlog : 2*L ≤ K*(c*ε)*Real.log N := by
    simpa [mul_comm] using (div_le_iff₀ pos).mp (hm N ((le_max_left ..).trans hn))
  have npos : (1:ℝ) ≤ N := by exact_mod_cast ((le_max_right M 1).trans hn)
  have logpos := Real.log_nonneg npos
  have var : c*ε ≤ μ*(1-μ) := mul_le_mul low (by linarith) he.le (hc.le.trans low)
  have cmp : 2*L/(N:ℝ) ≤ K*(μ*(1-μ))*Real.log N/N := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact hlog.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left var hK.le) logpos)
  linarith [show 2*(L/(N:ℝ)) ≤ 2*y by simpa [mul_div_assoc] using cmp.trans h]

private theorem cube_gain (h : H1) : (∀ c ε L : ℝ, 0 < c → 0 < ε → 0 < L →
  ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ B : Set (Finset (Fin N)),
    c ≤ fraction univ (· ∈ B) → fraction univ (· ∈ B) < 1-ε →
    ∃ i : Fin N, L/N ≤ fraction univ (fun S => S ∉ B ∧ (if i ∈ S then S.erase i else insert i S) ∈ B)) := by
  classical
  intro c ε L hc he _
  obtain ⟨K,hK,n₀,coeff⟩ := h
  obtain ⟨M,hm⟩ := log_budget (L:=L) hK hc he
  refine ⟨max (max n₀ M) 1, ?_⟩
  intro N hn B low high
  obtain ⟨i,hi⟩ := coeff N (((le_max_left ..).trans (le_max_left ..)).trans hn)
    ((le_max_right ..).trans hn) B
  refine ⟨i, hm N (((le_max_right ..).trans (le_max_left ..)).trans hn) _ _ low high ?_⟩
  exact hi.trans_eq (split_influence _ _ _ (flip_inv i) (fun _ _ => mem_univ _))

private theorem slice_gain (h : H2) : (∀ (k : ℕ) (c ε L : ℝ), 0 < k → 0 < c → 0 < ε → 0 < L →
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ B : Set (Finset (Fin (k*n))),
    c ≤ fraction (univ.powersetCard n) (· ∈ B) →
    fraction (univ.powersetCard n) (· ∈ B) < 1-ε →
    ∃ i j : Fin (k*n), L/(k*n:ℕ) ≤ fraction (univ.powersetCard n)
      (fun S => S ∉ B ∧ S.map (Equiv.swap i j).toEmbedding ∈ B)) := by
  classical
  intro k c ε L hk hc he _
  obtain ⟨K,hK,n₀,coeff⟩ := h k hk
  obtain ⟨M,hm⟩ := log_budget (L:=L) hK hc he
  refine ⟨max (max n₀ M) 1, ?_⟩
  intro n hn B low high
  obtain ⟨i,j,hij⟩ := coeff n (((le_max_left ..).trans (le_max_left ..)).trans hn)
    ((le_max_right ..).trans hn) B
  have nk : n ≤ k*n := by simpa using Nat.mul_le_mul_right n hk
  refine ⟨i,j,hm (k*n) ((((le_max_right ..).trans (le_max_left ..)).trans hn).trans nk) _ _ low high ?_⟩
  apply hij.trans_eq (split_influence _ _ _ (exchange_inv i j) ?_)
  intro S hs
  simpa using hs


theorem main : H1 → H2 → type_of% @OMA.S_mo_350802.main := by
  intro cube slice
  exact ⟨slice_part (slice_gain slice) (fun _ _ => OMA.PartitionDensity.equipartition_density), cube_part (cube_gain cube)⟩

end OMA.R_mo_350802_R1
