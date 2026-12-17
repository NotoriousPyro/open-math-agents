import OMAStatements.S_mo_512328

/- Erdmann I.7.3 (MO 512328). Use the kernel of a row and the cokernel
of a column directly: a failed lift/extension would split the row/column.
The endomorphism obstruction uses the standard Fitting decomposition,
as in the existing proofs of this statement. -/
open OMA.S_mo_512328 LinearMap

variable {A : Type} [Ring A] {X Y Z : Type}
  [AddCommGroup X] [Module Aᵐᵒᵖ X]
  [AddCommGroup Y] [Module Aᵐᵒᵖ Y]
  [AddCommGroup Z] [Module Aᵐᵒᵖ Z]

private lemma arDescend512328 (u : X →ₗ[Aᵐᵒᵖ] Y) (s : Function.Surjective u)
    (v : X →ₗ[Aᵐᵒᵖ] Z) (h : ∀ x, u x = 0 → v x = 0) :
    ∃ t : Y →ₗ[Aᵐᵒᵖ] Z, ∀ x, t (u x) = v x :=
  ⟨((ker u).liftQ v (fun {x} => h x)).comp (u.quotKerEquivOfSurjective s).symm.toLinearMap,
    fun x => by simp; rfl⟩

private lemma arLift512328 (u : X →ₗ[Aᵐᵒᵖ] Y) (i : Function.Injective u)
    (v : Z →ₗ[Aᵐᵒᵖ] Y) (h : ∀ z, v z ∈ range u) :
    ∃ t : Z →ₗ[Aᵐᵒᵖ] X, ∀ z, u (t z) = v z :=
  ⟨(LinearEquiv.ofInjective u i).symm.toLinearMap.comp (v.codRestrict _ h),
    fun z => by simp⟩

private lemma arEither512328 [IsArtinian Aᵐᵒᵖ X] [IsNoetherian Aᵐᵒᵖ X]
    (e : IsIndecomposable A X) (a b : Module.End Aᵐᵒᵖ X) (h : ∀ x, a x - b x = x) :
    Function.Bijective a ∨ Function.Bijective b := by
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp a.eventually_isCompl_ker_pow_range_pow
  have c := hn (n+1) (Nat.le_succ n)
  rcases e.2 _ _ c.codisjoint.eq_top c.disjoint with k | r
  · have i : Function.Injective a := by
      intro x y l
      apply ker_eq_bot.mp k
      simp only [pow_succ, Module.End.mul_apply, l]
    exact .inl ⟨i,IsArtinian.surjective_of_injective_endomorphism a i⟩
  · have hb : b = -(1 - a) := by
      rw [neg_sub]
      ext x
      exact (eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact (sub_eq_iff_eq_add.mp (h x)).symm))
    exact .inr ((Module.End.isUnit_iff _).mp (hb ▸
      (IsNilpotent.isUnit_one_sub (show IsNilpotent a from ⟨_,range_eq_bot.mp r⟩)).neg))

theorem OMA.solution : type_of% @OMA.S_mo_512328.main := by
  intro k A _ _ _ _ _ X Y Z _ _ _ _ _ _ _ _ _ f g e ng hx hz
  have : IsArtinianRing Aᵐᵒᵖ := IsArtinianRing.of_finite k _
  have : IsNoetherianRing Aᵐᵒᵖ := isNoetherian_of_tower k (inferInstance : IsNoetherian k Aᵐᵒᵖ)
  have gf (x) : g (f x) = 0 := by rw [← mem_ker, ← e.2.2]; exact ⟨x,rfl⟩
  have pre (y) (h : g y = 0) : ∃ x, f x = y :=
    show y ∈ range f from e.2.2.symm ▸ (show y ∈ ker g from h)
  have nf : ¬ IsSplitMono f := by
    rintro ⟨r,hr⟩
    obtain ⟨s,hs⟩ := arDescend512328 g e.2.1 (LinearMap.id - f.comp r) (by
      intro y h
      obtain ⟨x,rfl⟩ := pre y h
      simp [show r (f x) = x from DFunLike.congr_fun hr x])
    apply ng
    refine ⟨s, ?_⟩
    ext z
    obtain ⟨y,rfl⟩ := e.2.1 z
    simp [hs,gf]
  constructor
  · intro ar W _ _ _ l nl
    let P := ker (g.coprod (-l))
    let i := (f.prod (0 : X →ₗ[Aᵐᵒᵖ] W)).codRestrict P (by intro x; simp [P,gf])
    let p := (fst _ _ _).comp P.subtype
    let q := (snd _ _ _).comp P.subtype
    have eq (a : P) : g (p a) - l (q a) = 0 := by
      rw [sub_eq_add_neg]; exact a.property
    by_cases hi : IsSplitMono i
    · obtain ⟨r,hr⟩ := hi
      have sur : Function.Surjective q := by
        intro w
        obtain ⟨y,hy⟩ := e.2.1 (l w)
        exact ⟨⟨(y,w),by change g y + -l w = 0; simp [hy]⟩,rfl⟩
      obtain ⟨v,hv⟩ := arDescend512328 q sur (p - f.comp r) (by
        intro a ha
        obtain ⟨x,hx⟩ := pre (p a) (by simpa [ha] using eq a)
        have ax : i x = a := Subtype.ext (Prod.ext hx ha.symm)
        rw [← ax]
        exact sub_eq_zero.mpr (congrArg f (show r (i x) = x from DFunLike.congr_fun hr x).symm))
      refine ⟨v,?_⟩
      ext w
      obtain ⟨a,rfl⟩ := sur w
      simp [hv,gf,sub_eq_zero.mp (eq a)]
    obtain ⟨t,ht⟩ := ar P i hi
    obtain ⟨d,hd⟩ := arDescend512328 g e.2.1 (inl _ Y W - P.subtype.comp t) (by
      intro y h
      obtain ⟨x,rfl⟩ := pre y h
      rw [LinearMap.sub_apply,LinearMap.comp_apply,show t (f x) = i x from DFunLike.congr_fun ht x]
      exact sub_self _)
    let a := (fst _ _ _).comp d
    let b := (snd _ _ _).comp d
    rcases arEither512328 hz (g.comp a) (l.comp b) (by
      intro z
      obtain ⟨y,rfl⟩ := e.2.1 z
      change g (d (g y)).1 - l (d (g y)).2 = g y
      rw [hd]
      change g (y - p (t y)) - l (0 - q (t y)) = g y
      simp [sub_eq_zero.mp (eq (t y))]) with j|j
    · exact (ng ⟨a.comp (LinearEquiv.ofBijective _ j).symm.toLinearMap,
        LinearMap.ext (LinearEquiv.ofBijective _ j).apply_symm_apply⟩).elim
    · exact (nl ⟨b.comp (LinearEquiv.ofBijective _ j).symm.toLinearMap,
        LinearMap.ext (LinearEquiv.ofBijective _ j).apply_symm_apply⟩).elim
  · intro ar W _ _ _ l nl
    let R := range (f.prod (-l))
    let Q := (Y × W) ⧸ R
    let p := R.mkQ.comp (inl _ Y W)
    let i := R.mkQ.comp (inr _ Y W)
    let q := R.liftQ (g.comp (fst _ _ _)) (by rintro _ ⟨x,rfl⟩; exact gf x)
    have rel (x) : p (f x) = i (l x) := by
      apply sub_eq_zero.mp
      change R.mkQ (f x,0) - R.mkQ (0,l x) = 0
      rw [← map_sub]
      exact (Submodule.Quotient.mk_eq_zero R).mpr ⟨x,by simp⟩
    by_cases hq : IsSplitEpi q
    · obtain ⟨s,hs⟩ := hq
      have inj : Function.Injective i := by
        apply ker_eq_bot.mp
        apply ker_eq_bot'.mpr
        intro w h
        obtain ⟨x,hx⟩ : (0,w) ∈ R := (Submodule.Quotient.mk_eq_zero R).mp h
        have h0 : x = 0 := e.1 ((show f x = 0 from congrArg Prod.fst hx).trans (map_zero f).symm)
        simpa [h0] using (show -l x = w from congrArg Prod.snd hx).symm
      have cover (z : Q) (h : q z = 0) : z ∈ range i := by
        obtain ⟨⟨y,w⟩,rfl⟩ := R.mkQ_surjective z
        obtain ⟨x,rfl⟩ := pre y h
        refine ⟨l x + w,?_⟩
        rw [map_add,← rel]
        change R.mkQ (f x,0) + R.mkQ (0,w) = _
        rw [← map_add]; simp
      obtain ⟨u,hu⟩ := arLift512328 i inj (p - s.comp g) (fun y => cover _ (by
        rw [LinearMap.sub_apply,map_sub]
        exact sub_eq_zero.mpr (show q (s (g y)) = g y from DFunLike.congr_fun hs (g y)).symm))
      exact ⟨u,LinearMap.ext fun x => inj (by simp [hu,gf,rel])⟩
    obtain ⟨t,ht⟩ := ar Q q hq
    obtain ⟨d,hd⟩ := arLift512328 f e.1 (fst _ Y W - t.comp R.mkQ) (by
      intro u
      rw [e.2.2,mem_ker,LinearMap.sub_apply,map_sub]
      exact sub_eq_zero.mpr (show g (t (R.mkQ u)) = q (R.mkQ u) from
        DFunLike.congr_fun ht _).symm)
    let a := d.comp (inl _ Y W)
    let b := d.comp (inr _ Y W)
    rcases arEither512328 hx (a.comp f) (b.comp l) (by
      intro x
      apply e.1
      change f (d (f x,0) - d (0,l x)) = _
      rw [map_sub,hd,hd]
      change f x - t (p (f x)) - (0 - t (i (l x))) = f x
      simp [rel]) with j|j
    · exact (nf ⟨(LinearEquiv.ofBijective _ j).symm.toLinearMap.comp a,
        LinearMap.ext (LinearEquiv.ofBijective _ j).symm_apply_apply⟩).elim
    · exact (nl ⟨(LinearEquiv.ofBijective _ j).symm.toLinearMap.comp b,
        LinearMap.ext (LinearEquiv.ofBijective _ j).symm_apply_apply⟩).elim
