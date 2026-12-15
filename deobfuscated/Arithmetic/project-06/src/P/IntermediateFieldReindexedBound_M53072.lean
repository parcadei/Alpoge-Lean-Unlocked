import P.ModelLiftingPrinciples_M15573
import P.BoundedPow_M38593
import P.BoundedOfLift_M46655
import P.BivariatePolynomialConditionHolds_M78198
import P.FieldAndLogImplications_M15212
import P.ExistsUniformTraceBound_M50865
import P.WeightEqSumMulMatrix_M14975
import P.KerCoordinateStrictMonoStep_M88414

namespace w_arith.HeightOneArithmetic
open w_arith.V w_arith.polynomial_submodule_integrality_condition w_arith.LogarithmicHeights_1

theorem intermediate_field_reindexed_bound {A : ℕ → ℕ} {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ}
    (h : NumberFieldProjectiveHeights.uniform_height_error_bound (fun _ P m f => ∀ i, height_pair_condition P m 0 (f i)) A e err) :
    field_error_estimate (fun g => e ((g + 2) ^ 6)) fun g => err ((g + 2) ^ 6) :=
  valuation_polynomial_criterion_4 AffineRatioCover.prime_of_homogeneous_gradient_zero_locus AffineRatioCover.polynomial_coordinate_condition_holds_1 AffineRatioCover.regular_differential_of_partial_deriv_condition
    (dedekind_lift_condition_holds valuation_growth_of_auxiliary_bounds.charpoly) (fun _ _ => height_pair_of_regular) A e err h

theorem intermediate_field_property : intermediate_field_generation_condition_1 := by
  have lang := number_field_intermediate_condition_4
  unfold number_field_tower_condition_1 polynomial_submodule_integrality_condition.bombieri_lang_height_condition_1 at lang
  have h := intermediate_field_reindexed_bound lang
  beta_reduce at h
  exact h

theorem intermediate_field_criterion_4 : intermediate_field_degree_condition_23 := bivariate_polynomial_condition_holds valuation_growth_of_auxiliary_bounds.exists_finsupp_finite_place_exponents _ _ number_field_polynomial_2.number_field_finset_condition_holds

end w_arith.HeightOneArithmetic
