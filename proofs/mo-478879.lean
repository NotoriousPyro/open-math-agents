import OMAStatements.S_mo_478879
import Mathlib

open scoped TensorProduct Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_478879.main := by
  intro A
  letI : Algebra (A ⊗[ℚ] A) A :=
    (Algebra.TensorProduct.lmul' (S := A) ℚ).toRingHom.toAlgebra
  refine ⟨inferInstance, ?_⟩
  intro hP
  let e : (Polynomial ℚ)[X] ≃ₐ[ℚ] (Polynomial ℚ) ⊗[ℚ] (Polynomial ℚ) := polyEquivTensor ℚ (Polynomial ℚ)
  have : IsDomain (A ⊗[ℚ] A) := Function.Injective.isDomain e.symm.toRingEquiv.toRingHom e.symm.injective
  have ht0 : e (Polynomial.C Polynomial.X - Polynomial.X) ≠ 0 := by
    intro h
    have h2 : (Polynomial.C Polynomial.X - Polynomial.X : (Polynomial ℚ)[X]) = 0 :=
      e.injective (by rw [h, map_zero])
    have := congrArg (fun p => p.coeff 0) h2
    simp at this
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := A)
    (mem_nonZeroDivisors_of_ne_zero ht0)
  have hz : (e (Polynomial.C Polynomial.X - Polynomial.X)) • (1 : A) = (e (Polynomial.C Polynomial.X - Polynomial.X)) • (0 : A) := by
    have : ∀ t : A ⊗[ℚ] A, t • (1 : A) = Algebra.TensorProduct.lmul' (S := A) ℚ t := fun t => by
      show Algebra.TensorProduct.lmul' (S := A) ℚ t * 1 = _
      simp
    rw [this, smul_zero]
    simp [e, polyEquivTensor_apply]
  exact one_ne_zero (hreg hz)
