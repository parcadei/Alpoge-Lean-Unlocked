module
public import P.PolynomialLogBound_M17103
public import P.PolynomialPrimeEstimate_M17854
public import P.IntegralPolynomialBound_M01553
public import P.FiniteEvaluationCondition_M00949
public import P.ComputableAuxiliaryBounds_M29790

@[expose] public section

namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
open Polynomial w_arith.FiniteIndexFilters.ExplicitInequalities_1

theorem integer_bounds_of_polynomial_thresholds (hF : combine_polynomial_thresholds) (hB : explicit_coefficient_threshold) (hS : polynomial_count_condition_1) {T : ℕ → ℕ → ℕ}
    (hT : uniform_table_bound T) : computable_polynomial_bounds (derived_polynomial_bound T) (integral_polynomial_bound T) := by
  intro f H k hsep hr hH hk X
  have hA := hT (3 * f.natDegree + 1) 3 (by omega)
  have h4 : 1 / (((3 : ℕ) : ℝ) + 1) = (1 / 4 : ℝ) := by norm_num
  rw [h4] at hA
  exact hF coefficient_bound_of_doubled_height polynomial_cutoff_complexity_budget hB hS f H k _ hsep hr hH hk hA X

theorem computable_integer_thresholds (hF : computable_ternary_threshold) (hM : computable_auxiliary_bounds)
    {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable (fun x : ℕ × ℕ × ℕ => recursive_parameter_bound_2 T x.1 x.2.1 x.2.2) ∧ Computable₂ (polynomial_iteration_bound T) ∧
      Computable (fun x : ℕ × ℕ × ℕ => derived_polynomial_bound T x.1 x.2.1 x.2.2) ∧ Computable (integral_polynomial_bound T) :=
  ⟨(computable_auxiliary_bounds_3 hT).1, (hM T hT).1, hF T hT, (hM T hT).2⟩

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
