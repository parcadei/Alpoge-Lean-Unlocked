import Mathlib
import P.CubicSplittingHeightData_M33870
import P.ExistsAevalCompatibleSpecialization_M00242

namespace Deduction_1

namespace graded_family_bound_2

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem integral_exp_exp_eq_gamma (c : ℝ) (hc : 0 < c) (β : ℂ) (hβ : 0 < β.re) :
    Integrable (fun x : ℝ ↦ ((Real.exp (-(c * Real.exp x)) : ℝ) : ℂ) * exp (β * x)) ∧
    ∫ x : ℝ, ((Real.exp (-(c * Real.exp x)) : ℝ) : ℂ) * exp (β * x) = (c : ℂ) ^ (-β) * Gamma β := by
  set g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (β - 1) * exp (-((c : ℂ) * t)) with hg
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ x : ℝ, Real.exp x • g (Real.exp x) =
      ((Real.exp (-(c * Real.exp x)) : ℝ) : ℂ) * exp (β * x) := by
    intro x
    have eva_108 : ((Real.exp x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'
    simp only [hg, Complex.real_smul]
    rw [Complex.cpow_def_of_ne_zero eva_108, ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]
    push_cast
    rw [mul_left_comm, ← mul_assoc, ← Complex.exp_add, mul_comm, mul_comm (x : ℂ)]
    congr 2
    ring
  have com_102 : ∫ t in Set.Ioi (0 : ℝ), g t = (c : ℂ) ^ (-β) * Gamma β := by
    rw [hg, Complex.integral_cpow_mul_exp_neg_mul_Ioi hβ hc]
    congr 1
    rw [Complex.cpow_neg, one_div, Complex.inv_cpow]
    rw [Complex.arg_ofReal_of_nonneg hc.le]
    exact Real.pi_ne_zero.symm
  have hint : IntegrableOn g (Set.Ioi 0) := by
    by_contra h
    rw [MeasureTheory.integral_undef h] at com_102
    have h1 : (c : ℂ) ^ (-β) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hc.ne'))
    exact mul_ne_zero h1 (Complex.Gamma_ne_zero_of_re_pos hβ) com_102.symm
  have h_loc_24996 : (fun x : ℝ ↦ ((Real.exp (-(c * Real.exp x)) : ℝ) : ℂ) * exp (β * x)) =
      fun x ↦ Real.exp x • g (Real.exp x) := funext fun x ↦ (exists_ad_nilpotent_eigenvector_of_row_pairings x).symm
  refine ⟨?_, ?_⟩
  · rw [h_loc_24996]
    exact (integrable_comp_exp g).mpr hint
  · rw [h_loc_24996, integral_comp_exp g, com_102]

end graded_family_bound_2

end Deduction_1
