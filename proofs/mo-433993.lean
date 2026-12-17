import OMAStatements.S_mo_433993

namespace OMA.S_mo_433993
open Finset

private lemma incidence {d k : ℕ} (hd : k<d) (hk : 0<k) :
    let L := (univ : Finset (Fin d)).powersetCard k
    let a : ℝ := (d-1).choose (k-1)
    let b : ℝ := (d-2).choose (k-1)
    (∀ i, ∑ s ∈ L, bit s i = a) ∧
    (∀ i j, ∑ s ∈ L, bit s i * bit s j = if i=j then a else a-b) ∧
    (d:ℝ)*a = (d.choose k:ℝ)*k ∧ ((d:ℝ)-1)*b = ((d:ℝ)-k)*a := by
  classical
  dsimp only
  let L := (univ : Finset (Fin d)).powersetCard k
  have hcount (T : Finset (Fin d)) (i : Fin d) (hi : i ∈ T) :
      (∑ s ∈ T.powersetCard k, bit s i) = ((T.card-1).choose (k-1) : ℝ) := by
    have h := card_filter_powersetCard_subset {i} T k
      (by simpa using hi) (by simpa using (show 1≤k by omega))
    simpa [bit, sum_boole, singleton_subset_iff] using congrArg (fun n : ℕ => (n : ℝ)) h
  have ha (i : Fin d) : ∑ s ∈ L, bit s i = ((d-1).choose (k-1) : ℝ) := by
    simpa [L] using hcount univ i (mem_univ i)
  refine ⟨ha, ?_, ?_, ?_⟩
  · intro i j
    by_cases h : i = j
    · subst j
      rw [if_pos rfl, ← ha i]
      apply sum_congr rfl
      intro s _
      by_cases hi : i ∈ s <;> simp [bit,hi]
    · have he : L.filter (fun s => j ∉ s) = (univ.erase j).powersetCard k := by
        ext s
        simp [L, subset_erase, and_comm]
      have hb := hcount (univ.erase j) i (by simp [h])
      have hsplit := sum_filter_add_sum_filter_not L (fun s => j ∈ s) (fun s => bit s i)
      rw [he] at hsplit
      rw [hb, ha] at hsplit
      rw [if_neg h]
      have hz : (∑ s ∈ L, bit s i*bit s j) = ∑ s ∈ L.filter (fun s => j ∈ s), bit s i := by
        rw [sum_filter]
        apply sum_congr rfl
        intro s hs
        by_cases hj : j ∈ s <;> simp [bit, hj]
      change (∑ s ∈ L, bit s i * bit s j) = _
      rw [hz]
      have hcard : (univ.erase j).card - 1 = d-2 := by simp [card_erase_of_mem]; omega
      rw [hcard] at hsplit
      linarith
  · have hh := Nat.add_one_mul_choose_eq (d-1) (k-1)
    rw [show d-1+1=d by omega, show k-1+1=k by omega] at hh
    exact_mod_cast hh
  · have hh := Nat.choose_mul_succ_eq (d-2) (k-1)
    rw [show d-2+1=d-1 by omega, show d-1-(k-1)=d-k by omega] at hh
    have he : ((d-1:ℕ):ℝ) = (d:ℝ)-1 := by rw [Nat.cast_sub (show 1≤d by omega),Nat.cast_one]
    have he' : ((d-k:ℕ):ℝ) = (d:ℝ)-k := Nat.cast_sub hd.le
    rw [← he, ← he',mul_comm, mul_comm ((↑(d-k : ℕ)):ℝ)]
    exact_mod_cast hh

private lemma frame {d k : ℕ} (hd : k<d) (hk : 0<k) (w : V d) (hw : ∑ i, w i=0) :
    let L := (univ : Finset (Fin d)).powersetCard k
    let f := fun s : Finset (Fin d) => ∑ i, bit s i*w i
    (∑ s ∈ L, f s)=0 ∧
      (∑ s ∈ L, (f s)^2) = ((d-2).choose (k-1):ℝ) * ∑ i, (w i)^2 := by
  classical
  let L := (univ : Finset (Fin d)).powersetCard k
  let a : ℝ := (d-1).choose (k-1)
  let b : ℝ := (d-2).choose (k-1)
  obtain ⟨hfirst,hpair,_,_⟩ := incidence hd hk
  dsimp only
  constructor
  · rw [sum_comm]
    simp_rw [← sum_mul, hfirst, ← mul_sum,hw,mul_zero]
  · have hentry (i j : Fin d) :
        (∑ s ∈ L, bit s i*w i*(bit s j*w j)) =
          (if i=j then b*(w i)^2 else 0) + (a-b)*w i*w j := by
      rw [sum_congr rfl (fun s _ => show bit s i*w i*(bit s j*w j) =
        (bit s i*bit s j)*(w i*w j) by ring), ← sum_mul]
      rw [show (∑ s ∈ L, bit s i*bit s j)=_ from hpair i j]
      by_cases hij : i=j <;> simp [hij,a,b] <;> ring
    calc
      _ = ∑ i, ∑ j, ∑ s ∈ L, bit s i*w i*(bit s j*w j) := by
        simp only [pow_two, sum_mul, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro i hi
        rw [sum_comm]
        apply sum_congr rfl
        intro j hj
        exact sum_congr rfl fun s _ => mul_comm _ _
      _ = _ := by
        simp_rw [hentry,sum_add_distrib]
        simp [← mul_sum,hw,b]

private lemma vertex_mass {d : ℕ} (s : Finset (Fin d)) : (∑ i,bit s i) = (s.card:ℝ) := by
  simp [bit]

private lemma geometry {d k : ℕ} (hd : k<d) (S : Family d) (C : V d) (hne : S.Nonempty)
    (hmem : ∀ s ∈ S, s.card=k) (hc : Center S C) :
    let μ := fun _ : Fin d => (k:ℝ)/d
    sqDist (avg S) C ≤ sqDist (avg S) μ ∧ sqDist (avg S) μ ≤ (k:ℝ)*(d-k)/d := by
  classical
  have hn : 0<(S.card:ℝ) := by exact_mod_cast hne.card_pos
  have hD : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  let μ : V d := fun _ => (k:ℝ)/d
  let R : ℝ := (k:ℝ)*(d-k)/d
  have hR (s : Finset (Fin d)) (hs : s.card=k) : sqDist (bit s) μ = R := by
    have he (i : Fin d) : (bit s i-μ i)^2=(1-2*((k:ℝ)/d))*bit s i + ((k:ℝ)/d)^2 := by
      by_cases hi : i∈s <;> simp [bit,μ,hi] <;> try ring
    simp only [sqDist,he,sum_add_distrib, ← mul_sum,vertex_mass,hs,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    dsimp [R]
    field_simp
    ring
  obtain ⟨t,henclose,hmin⟩:=hc
  have ht := hmin μ R (fun s hs => (hR s (hmem s hs)).le)
  let M := avg S
  have hmean (i : Fin d) : ∑ s ∈ S, bit s i = (S.card:ℝ)* M i := by
    dsimp [M, avg]
    field_simp
  have decomp (x : V d) :
      ∑ s ∈ S, sqDist (bit s) x = (∑ s ∈ S, sqDist (bit s) M)+(S.card:ℝ)*sqDist M x := by
    have per (s : Finset (Fin d)) (i : Fin d) :
        (bit s i - x i)^2 = (bit s i-M i)^2 + (M i - x i)^2 +
          (2*(bit s i-M i))*(M i-x i) := by ring
    have hzero (i : Fin d) : ∑ s ∈ S,2*(bit s i-M i)=0 := by
      rw [← mul_sum,sum_sub_distrib,hmean]
      simp
    simp only [sqDist,per,sum_add_distrib,sum_const,nsmul_eq_mul]
    rw [show (∑ s ∈ S, ∑ i, 2*(bit s i-M i)*(M i-x i))=0 by
      rw [sum_comm]; simp_rw [← sum_mul,hzero,zero_mul];simp]
    ring
  have hsum : ∑ s ∈ S, sqDist (bit s) C ≤ ∑ s ∈ S, sqDist (bit s) μ :=
    sum_le_sum (fun s hs => (henclose s hs).trans (ht.trans (hR s (hmem s hs)).symm.le))
  rw [decomp C,decomp μ] at hsum
  have hvar : 0 ≤ ∑ s ∈ S, sqDist (bit s) M := sum_nonneg fun s _ =>
    sum_nonneg fun i _ => sq_nonneg _
  have hu : (∑ s ∈ S, sqDist (bit s) μ) = (S.card:ℝ)*R := by
    rw [sum_congr rfl (fun s hs => hR s (hmem s hs))]
    simp
  rw [decomp μ] at hu
  exact ⟨by nlinarith, by nlinarith⟩

private lemma dense {d k : ℕ} (hkd : k<d) (hk : 0<k) {S : Family d} (hne : S.Nonempty)
    (hmem : ∀ s ∈ S, s.card=k) :
    sqDist (avg S) (fun _ => (k:ℝ)/d) ≤
      ((d.choose k:ℝ)/(S.card:ℝ)-1)*((k:ℝ)*(d-k)/((d:ℝ)*(d-1))) := by
  classical
  let n : ℝ := S.card
  let L := (univ : Finset (Fin d)).powersetCard k
  let N : ℝ := d.choose k
  let b : ℝ := (d-2).choose (k-1)
  let w : V d := fun i => avg S i - (k:ℝ)/d
  let f := fun s : Finset (Fin d) => ∑ i, bit s i*w i
  let y : ℝ := ∑ i, (w i)^2
  have hn : 0<n := by dsimp [n];exact_mod_cast hne.card_pos
  have hD : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have hD' : 0<(d:ℝ)-1 := sub_pos.2 (by exact_mod_cast (show 1<d by omega))
  have hN : 0<N := by dsimp [N];exact_mod_cast Nat.choose_pos hkd.le
  have hSL : S ⊆ L := fun s hs => mem_powersetCard.2 ⟨subset_univ _,hmem s hs⟩
  have hcL : (L.card:ℝ)=N := by simp [L,N]
  have hnN : n≤N := by rw [← hcL]; dsimp only [n]; exact_mod_cast card_le_card hSL
  have hw : ∑ i,w i=0 := by
    simp only [w,avg,sum_sub_distrib,← sum_div, sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    rw [sum_comm]
    simp_rw [vertex_mass]
    rw [sum_congr rfl (fun s hs => congrArg (fun z : ℕ => (z:ℝ)) (hmem s hs))]
    simp [n] at hn
    simp
    field_simp
    ring
  obtain ⟨hm,hv⟩:=frame hkd hk w hw
  change (∑ s ∈ L, f s) = 0 at hm
  change (∑ s ∈ L, (f s)^2) = b*y at hv
  have hf : (∑ s ∈ S, f s) = n*y := by
    dsimp only [f]
    rw [sum_comm]
    have he (i : Fin d) : (∑ s ∈ S,bit s i) = n*(w i+(k:ℝ)/d) := by
      simp only [w,sub_add_cancel,avg]
      dsimp only [n] at hn ⊢
      field_simp
    simp_rw [← sum_mul,he]
    simp_rw [show ∀ i, n*(w i+(k:ℝ)/d)*w i = n*((w i)^2) + (n*((k:ℝ)/d))*w i by intro i;ring,
      sum_add_distrib,← mul_sum, hw,mul_zero,add_zero]
    rfl
  let e (s : Finset (Fin d)) : ℝ := if s∈S then 1 else 0
  have hfilter : L.filter (· ∈ S) = S := by ext s; simp_all
  have he : ∑ s ∈ L,e s=n := by simp [e, inter_eq_right.2 hSL, n]
  have hef : ∑ s ∈ L,e s*f s = n*y := by
    rw [← hf,← hfilter]
    rw [sum_filter]
    apply sum_congr rfl
    intro s hs
    by_cases h : s∈S <;> simp [e,h]
  have hleft : (∑ s ∈ L,(e s-n/N)*f s) = n*y := by
    simp_rw [sub_mul,sum_sub_distrib,hef,← mul_sum,hm,mul_zero,sub_zero]
  have hright : (∑ s ∈ L,(e s-n/N)^2) = n - n^2/N := by
    have hh (s) : (e s-n/N)^2 = (1-2*(n/N))*e s+(n/N)^2 := by
      by_cases hs : s∈S <;> simp [e,hs] <;> try ring
    simp_rw [hh,sum_add_distrib,← mul_sum,he,sum_const,nsmul_eq_mul,hcL]
    field_simp
    ring
  have hcs := sum_mul_sq_le_sq_mul_sq L (fun s => e s-n/N) f
  rw [hleft,hright,hv] at hcs
  obtain ⟨_,_,hka,hb⟩:=incidence hkd hk
  have hcov : (d:ℝ)*((d:ℝ)-1)*b = N*k*((d:ℝ)-k) := by
    dsimp only [N,b]
    linear_combination (d:ℝ)*hb + ((d:ℝ)-k)*hka
  change y≤(N/n-1)*_
  have hpar : 0 ≤ (N/n-1)*((k:ℝ)*(d-k)/((d:ℝ)*(d-1))) := by
    apply mul_nonneg (sub_nonneg.2 ((one_le_div hn).2 hnN))
    have : (k:ℝ) ≤ d := by exact_mod_cast hkd.le
    positivity
  by_cases hy : y=0
  · simpa [hy] using hpar
  have hyp : 0<y := lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hy)
  have h1 : (n*n*y)*y ≤ ((n-n^2/N)*b)*y := by nlinarith only [hcs]
  have h2 := (mul_le_mul_iff_left₀ hyp).1 h1
  have h4 : (n*y*N) ≤ (N-n)*b := by
    have h := mul_le_mul_of_nonneg_right h2 hN.le
    field_simp at h
    exact h
  have h5 := mul_le_mul_of_nonneg_right h4 (mul_nonneg hD.le hD'.le)
  have h6 : (n*y*((d:ℝ)*((d:ℝ)-1)))*N ≤ ((N-n)*(k:ℝ)*((d:ℝ)-k))*N := by
    calc
      _ = (n*y*N)*((d:ℝ)*((d:ℝ)-1)) := by ring
      _ ≤ _ := h5
      _ = _ := by linear_combination (N-n)*hcov
  have hfini := (mul_le_mul_iff_left₀ hN).1 h6
  rw [div_sub_one, div_mul_div_comm, le_div_iff₀ (mul_pos hn (mul_pos hD hD'))]
  · nlinarith only [hfini]
  · exact hn.ne'

end OMA.S_mo_433993
open OMA.S_mo_433993
theorem OMA.solution : type_of% @OMA.S_mo_433993.main := by
  intro d k S C hkd hne hmem hc
  obtain ⟨hc1,hc2⟩ := geometry hkd S C hne hmem hc
  refine ⟨hc1.trans hc2, ?_⟩
  by_cases hk : 0<k
  · exact hc1.trans (dense hkd hk hne hmem)
  · have : k=0 := by omega
    subst k
    simpa using hc1.trans hc2
