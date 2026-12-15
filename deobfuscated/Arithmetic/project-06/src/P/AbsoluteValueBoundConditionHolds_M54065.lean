import P.FinsumOverFiberEqBaseAddIte_M39044
import P.PolynomialAbsoluteValueConditionHolds_M35560
import P.ValuationSumBound_M58974
import P.AbsoluteValuePolynomialConditionHolds_M13112
import P.AbsFactorialEqOne_M12013
import P.EvalAddEqSumHasseDerivatives_M62446
import P.OrderUnitMulPow_M25019
import P.EvalDerivativeCompAffine_M99352
import P.MonicAndNatDegreePred_M55912

namespace w_arith.RelativeForm_1
open Polynomial w_arith.One w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests

private theorem absolute_value_bound_of_polynomial_bound (hU : absolute_polynomial_estimate) (hT : polynomial_norm_condition_2) (hN : polynomial_absolute_value_condition_4) (hP : polynomial_abs_value_bound)
    (hC : polynomial_absolute_value_condition_1) (h₂ : polynomial_absolute_value_condition_11) (h₃ : absolute_value_polynomial_condition_4) (hS : polynomial_absolute_bound) : witt_approximation_of_absolute_value_bounds := by
  intro projective_scalar_extension hSp hB L _ _ _ w d n q N ρ g x hn hg exists_weighted_homogeneous_monic_relation hx hx0 hsym hq hdi_100 hna hwq hN1 hρ hcong
  have step := hS hC hB hU hT hN (hP hSp projective_scalar_extension hU) h₂ h₃
  have base : power_series_root_rational_exponent w q N ρ 0 := by
    intro g hg hd _ _ x hx _
    rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
    exact absurd hx one_ne_zero
  have all : ∀ m ≤ d, power_series_root_rational_exponent w q N ρ m := by
    intro m
    induction m with
    | zero => intro _; exact base
    | succ m ih => intro hm; exact step L w q m N ρ hq (by omega) hna hwq hN1 hρ (ih (by omega))
  exact all n hn g hg exists_weighted_homogeneous_monic_relation (fun s hs => hsym s hs) (fun s hs h => hcong s hs h) x hx hx0

theorem absolute_value_bound_condition_holds_2 : witt_approximation_of_absolute_value_bounds :=
  absolute_value_bound_of_polynomial_bound absolute_polynomial_bound_1 truncated_weight_sum affine_rescaling_root_and_coeff_bounds polynomial_absolute_value_bound_5 polynomial_absolute_value_condition_holds_1 prime_absolute_value_estimate_1 absolute_value_polynomial_condition_holds polynomial_abs_bound_1

end w_arith.RelativeForm_1
