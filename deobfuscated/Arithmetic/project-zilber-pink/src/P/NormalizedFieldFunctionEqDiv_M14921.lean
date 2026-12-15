import Mathlib
import P.NumberFieldNormBound_M08264

namespace Deduction_1

namespace SchemeSetting_1

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable (hFE : dirichlet_series_condition) (K : Type) [Field K] [NumberField K]

theorem differentiable_dedekind_auxiliary : Differentiable ℂ (zeta_functional_factor hFE K) := by
  unfold zeta_functional_factor
  have hd : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    have := NumberField.discr_ne_zero K
    exact_mod_cast (abs_pos.mpr (by exact_mod_cast this : (discr K : ℝ) ≠ 0)).ne'
  refine (((DedekindSeries.differentiable_column_minor_polynomial hFE K).mul ?_).mul
    (differentiable_Gammaℝ_inv.pow _)).mul (differentiable_Gammaℂ_inv.pow _)
  intro s
  exact ((differentiable_id.neg.div_const (2 : ℂ)) s).const_cpow (Or.inl hd)

theorem dedekind_auxiliary_zero : zeta_functional_factor hFE K 0 = 0 := by
  unfold zeta_functional_factor
  have h1 : Gammaℝ 0 = 0 := by simp [Gammaℝ_def, Complex.Gamma_zero]
  have h2 : Gammaℂ 0 = 0 := by simp [Gammaℂ_def, Complex.Gamma_zero]
  rw [h1, h2, inv_zero]
  have hr := card_add_two_mul_card_eq_rank K
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hr1 : nrRealPlaces K = 0
  · have rea_104 : nrComplexPlaces K ≠ 0 := by omega
    rw [zero_pow rea_104, mul_zero]
  · rw [zero_pow hr1, mul_zero, zero_mul]

theorem differentiable_dedekind_function : Differentiable ℂ (zeta_function_of_equation hFE K) := by
  unfold zeta_function_of_equation
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
    (differentiable_dedekind_auxiliary hFE K).differentiableOn

theorem normalized_field_function_eq_div {s : ℂ} (hs : s ≠ 0) : zeta_function_of_equation hFE K s = zeta_functional_factor hFE K s / s := by
  unfold zeta_function_of_equation
  rw [dslope_of_ne _ hs, slope_def_field, dedekind_auxiliary_zero, sub_zero, sub_zero]

end SchemeSetting_1

end Deduction_1
