import OMAStatements.S_mo_270091

/- Credit: @bigdegenenergy. -/

open TopologicalSpace Filter
open scoped BigOperators Topology ComplexOrder

namespace OMA.R_mo_270091_R1

/-- The bilateral shift model: integer translations act on product sequences,
and the coordinate vectors span a dense subspace. -/
def H1 : Prop :=
  (∃ τ : Multiplicative ℤ →* ((ℤ → ℂ) ≃L[ℂ] (ℤ → ℂ)),
    ∀ (n : Multiplicative ℤ) (f : ℤ → ℂ) (i : ℤ), τ n f i = f (i - n.toAdd)) ∧
  Dense (Submodule.span ℂ (Set.range fun i : ℤ => Pi.single i (1 : ℂ)) : Set (ℤ → ℂ))

/-- Fréchet remainder, in finite-test form: one open cylinder at the identity
must distinguish it from every other member of the commuting subgroup. -/
def H2 : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V] [SeparableSpace V],
    ¬ FiniteDimensional ℂ V → ¬ Nonempty ((ℤ → ℂ) ≃L[ℂ] V) →
    IsCompletelyMetrizableSpace V → LocallyConvexSpace ℂ V →
    ∃ (A : Subgroup (V ≃L[ℂ] V)) (v : V) (n : ℕ) (x : Fin n → V)
      (U : Set (Fin n → V)),
      (∀ S T : A, S * T = T * S) ∧
      Dense (Submodule.span ℂ (Set.range fun T : A => (T : V ≃L[ℂ] V) v) : Set V) ∧
      IsOpen U ∧ x ∈ U ∧
      ∀ T : A, (fun i => (T : V ≃L[ℂ] V) (x i)) ∈ U → T = 1

/-- Non-Fréchet remainder, using the same finite test and requiring no
metrizability or local convexity. -/
def H3 : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V] [SeparableSpace V],
    ¬ FiniteDimensional ℂ V → ¬ Nonempty ((ℤ → ℂ) ≃L[ℂ] V) →
    ¬ (IsCompletelyMetrizableSpace V ∧ LocallyConvexSpace ℂ V) →
    ∃ (A : Subgroup (V ≃L[ℂ] V)) (v : V) (n : ℕ) (x : Fin n → V)
      (U : Set (Fin n → V)),
      (∀ S T : A, S * T = T * S) ∧
      Dense (Submodule.span ℂ (Set.range fun T : A => (T : V ≃L[ℂ] V) v) : Set V) ∧
      IsOpen U ∧ x ∈ U ∧
      ∀ T : A, (fun i => (T : V ≃L[ℂ] V) (x i)) ∈ U → T = 1

/-- Truncation to a finite set of coordinates converges pointwise. -/
theorem bilateral_shift_model : H1 := by
  classical
  let shift (n : ℤ) : (ℤ → ℂ) ≃L[ℂ] (ℤ → ℂ) :=
    { toLinearEquiv :=
        { toFun := fun f i => f (i - n)
          invFun := fun f i => f (i + n)
          left_inv := by intro f; funext i; simp
          right_inv := by intro f; funext i; simp
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      continuous_toFun := continuous_pi fun i => continuous_apply (i - n)
      continuous_invFun := continuous_pi fun i => continuous_apply (i + n) }
  have hs (n : ℤ) (f : ℤ → ℂ) (i : ℤ) : shift n f i = f (i - n) := rfl
  let τ : Multiplicative ℤ →* ((ℤ → ℂ) ≃L[ℂ] (ℤ → ℂ)) :=
    { toFun := fun n => shift n.toAdd
      map_one' := by
        ext f i
        change shift 0 f i = f i
        rw [hs, sub_zero]
      map_mul' := by
        intro m n
        ext f i
        change shift (m.toAdd + n.toAdd) f i = shift m.toAdd (shift n.toAdd f) i
        simp only [hs, sub_sub] }
  refine ⟨⟨τ, fun n f i => hs n.toAdd f i⟩, ?_⟩
  intro f
  let g (s : Finset ℤ) : ℤ → ℂ := ∑ i ∈ s, f i • Pi.single i (1 : ℂ)
  have hg (s : Finset ℤ) : g s ∈ Submodule.span ℂ
      (Set.range fun i : ℤ => Pi.single i (1 : ℂ)) := by
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  have ht : Tendsto g atTop (𝓝 f) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_finset_mem_atTop j] with s hj
    change (∑ i ∈ s, f i • Pi.single i (1 : ℂ)) j = f j
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · exact fun h => (h hj).elim
  exact mem_closure_of_tendsto ht (Eventually.of_forall hg)

/-- A finite test at the identity gives a finite test at any group element, by
applying the fixed inverse to the values of the operators. No joint continuity
of composition for the strong topology is needed. -/
private theorem discrete_of_finite_test {V : Type} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] {A : Subgroup (V ≃L[ℂ] V)} {n : ℕ} {x : Fin n → V}
    {U : Set (Fin n → V)} (hU : IsOpen U) (hx : x ∈ U)
    (hsep : ∀ T : A, (fun i => (T : V ≃L[ℂ] V) (x i)) ∈ U → T = 1) :
    @DiscreteTopology A (OMA.S_mo_270091.strongTopology A) := by
  letI : TopologicalSpace A := OMA.S_mo_270091.strongTopology A
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro S
  let g : A → Fin n → V := fun T i => (S : V ≃L[ℂ] V).symm ((T : V ≃L[ℂ] V) (x i))
  have hg : Continuous g := by
    apply continuous_pi
    intro i
    exact (S : V ≃L[ℂ] V).symm.continuous.comp
      ((continuous_apply (x i)).comp continuous_induced_dom)
  have heq : g ⁻¹' U = {S} := by
    ext T
    change g T ∈ U ↔ T ∈ ({S} : Set A)
    rw [Set.mem_singleton_iff]
    constructor
    · intro h
      have h' : S⁻¹ * T = 1 := hsep (S⁻¹ * T) h
      calc
        T = S * (S⁻¹ * T) := by simp
        _ = S := by rw [h', mul_one]
    · rintro rfl
      have h : g T = x := funext fun i => (T : V ≃L[ℂ] V).symm_apply_apply (x i)
      rw [h]
      exact hx
  rw [← heq]
  exact hU.preimage hg

private theorem product_case {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (h : H1) (e : (ℤ → ℂ) ≃L[ℂ] V) :
    ∃ A : Subgroup (V ≃L[ℂ] V),
      (∀ S T : A, S * T = T * S) ∧
      @DiscreteTopology A (OMA.S_mo_270091.strongTopology A) ∧
      ∃ v : V, Dense (Submodule.span ℂ (Set.range fun T : A => (T : V ≃L[ℂ] V) v) : Set V) := by
  classical
  obtain ⟨⟨τ, hτ⟩, hd⟩ := h
  let ρ : Multiplicative ℤ →* (V ≃L[ℂ] V) :=
    { toFun := fun n => (e.symm.trans (τ n)).trans e
      map_one' := by
        ext y
        change e (τ 1 (e.symm y)) = y
        rw [τ.map_one]
        exact e.apply_symm_apply y
      map_mul' := by
        intro m n
        ext y
        change e (τ (m * n) (e.symm y)) =
          e (τ m (e.symm (e (τ n (e.symm y)))))
        rw [τ.map_mul, e.symm_apply_apply]
        rfl }
  let A := ρ.range
  let v := e (Pi.single (0 : ℤ) (1 : ℂ))
  have horb (n : Multiplicative ℤ) : ρ n v = e (Pi.single n.toAdd (1 : ℂ)) := by
    change e (τ n (e.symm (e (Pi.single (0 : ℤ) (1 : ℂ))))) = _
    rw [e.symm_apply_apply]
    apply congrArg e
    funext j
    rw [hτ]
    rw [Pi.single_apply, Pi.single_apply]
    have hh : j - n.toAdd = 0 ↔ j = n.toAdd := sub_eq_zero
    simp [hh]
  refine ⟨A, ?_, ?_, v, ?_⟩
  · intro S T
    obtain ⟨m, hm⟩ := MonoidHom.mem_range.mp S.property
    obtain ⟨n, hn⟩ := MonoidHom.mem_range.mp T.property
    apply Subtype.ext
    change (S : V ≃L[ℂ] V) * (T : V ≃L[ℂ] V) = (T : V ≃L[ℂ] V) * (S : V ≃L[ℂ] V)
    rw [← hm, ← hn, ← map_mul, ← map_mul, mul_comm m n]
  · let x : Fin 1 → V := fun _ => v
    let q : (Fin 1 → V) → ℂ := fun y => e.symm (y 0) 0
    let U : Set (Fin 1 → V) := q ⁻¹' ({0} : Set ℂ)ᶜ
    have hq : Continuous q :=
      (continuous_apply (0 : ℤ)).comp (e.symm.continuous.comp (continuous_apply (0 : Fin 1)))
    refine discrete_of_finite_test (x := x) (U := U) (isOpen_compl_singleton.preimage hq) ?_ ?_
    · change e.symm (e (Pi.single (0 : ℤ) (1 : ℂ))) 0 ≠ 0
      simp
    · intro T hT
      obtain ⟨n, hn⟩ := MonoidHom.mem_range.mp T.property
      change e.symm ((T : V ≃L[ℂ] V) v) 0 ≠ 0 at hT
      rw [← hn, horb, e.symm_apply_apply] at hT
      have hn0 : n.toAdd = 0 := by
        by_contra hz
        exact hT (Pi.single_eq_of_ne (Ne.symm hz) _)
      have hn1 : n = 1 := hn0
      apply Subtype.ext
      change (T : V ≃L[ℂ] V) = 1
      rw [← hn, hn1, map_one]
  · have hd' := (e.surjective.denseRange.dense_image e.continuous hd)
    apply hd'.mono
    rintro y ⟨z, hz, rfl⟩
    refine Submodule.span_induction (p := fun z _ => e z ∈ Submodule.span ℂ
      (Set.range fun T : A => (T : V ≃L[ℂ] V) v)) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨j, rfl⟩
      apply Submodule.subset_span
      exact ⟨⟨ρ (Multiplicative.ofAdd j), MonoidHom.mem_range.mpr ⟨_, rfl⟩⟩,
        horb (Multiplicative.ofAdd j)⟩
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro a x _ hx
      rw [map_smul]
      exact Submodule.smul_mem _ _ hx

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_270091.main := by
  classical
  intro h1 h2 h3 V _ _ _ _ _ _ _ hV
  by_cases hp : Nonempty ((ℤ → ℂ) ≃L[ℂ] V)
  · exact product_case h1 hp.some
  by_cases hf : IsCompletelyMetrizableSpace V ∧ LocallyConvexSpace ℂ V
  · obtain ⟨A, v, n, x, U, hc, hd, ho, hx, hs⟩ := h2 V hV hp hf.1 hf.2
    exact ⟨A, hc, discrete_of_finite_test ho hx hs, v, hd⟩
  · obtain ⟨A, v, n, x, U, hc, hd, ho, hx, hs⟩ := h3 V hV hp hf
    exact ⟨A, hc, discrete_of_finite_test ho hx hs, v, hd⟩

end OMA.R_mo_270091_R1
