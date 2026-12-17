import OMAStatements.S_mo_236328
import Mathlib
open Real
open Finset
open OMA.S_mo_236328 MeasureTheory
private def v {n : ℕ} (d : ℕ) (i k : Fin n) : ℝ := if k = i then d else 0
lemma constant_exp {n d : ℕ} (i : Fin n) : exponent (fun _ : Fin d => i) = v d i := by
  funext k
  by_cases h : k = i <;> simp [exponent, v, h, Ne.symm]
theorem OMA.solution : type_of% @OMA.S_mo_236328.main := by
  classical
  intro n d hn hd P hP _ hp μ hμ
  have hv (i : Fin n) : v d i ∈ P := by
    let e : Sphere n := ⟨fun k => if k = i then 1 else 0, by simp⟩
    have h := hp e
    by_contra hi
    have hz (w : Fin d → Fin n) : (if exponent w ∈ P then ∏ j, e.1 (w j) ^ 2 else 0) = 0 := by
      split_ifs with hw
      · by_cases hc : ∀ j, w j = i
        · have he : w = fun _ => i := funext hc
          exact (hi (by simpa [he, constant_exp] using hw)).elim
        · push Not at hc
          obtain ⟨j, hj⟩ := hc
          exact prod_eq_zero (mem_univ j) (by simp [e, hj])
      · rfl
    simpa [value, hz] using h
  have hall (w : Fin d → Fin n) : exponent w ∈ P := by
    have hd' : (0 : ℝ) < d := mod_cast hd
    have hm := hP.centerMass_mem (t := univ) (w := fun _ : Fin d => (1 : ℝ)) (z := fun j => v d (w j)) (by simp) (by simpa using hd') (fun j _ => hv (w j))
    convert hm using 1
    funext k
    simp [centerMass, exponent, v, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, eq_comm, sum_ite] <;> field_simp
  have he (x : Sphere n) : value d P x.1 = 1 := by
    unfold value
    simp only [if_pos (hall _)]
    have hx := sum_pow' univ (fun i => x.1 i ^ 2) d
    simpa [x.2] using congrArg sqrt hx.symm
  simp [he]
