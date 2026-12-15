import P.HeightGrowthBoundsMono_M77963
import P.TrdegOfIndependentCoordinatePolynomial_M93026

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29
open finite_scale_index finite_scale_index.IsHypersurfacePresentation K K.P
open analytic_on_complex_ball (differential_height_family_condition sum_100)

theorem admissible_growth_of_generators {F : ℕ → ℕ} (g : GradedFractionGenerators F) : admissible_growth (mem_succ_of_bounded_iteration F) := by
  intro D R b h l
  have := automorphic_norm_condition.product_coordinate_model_of_automorphic_norm box_parametrization_principle.local_height_condition_holds_3 g h.1
  have : DomainScaleBound (product_coordinate_model_of_automorphic_norm g h.1) D 0 := ⟨h⟩
  have k : (product_coordinate_model_of_automorphic_norm g h.1).arithmetic_function_family_of_intertwining 95 ≤ b := iterate_le_of_le_ninety_nine g l
  refine ⟨expression_bound_condition_mono (unary_relation_complexity_bound (product_coordinate_model_of_automorphic_norm g h.1) 95) k, expression_bound_condition_mono (unary_relation_complexity_bound (product_coordinate_model_of_automorphic_norm g h.1) 95) k, expression_bound_condition_mono (unary_relation_complexity_bound (product_coordinate_model_of_automorphic_norm g h.1) 95) k,
    expression_bound_condition_mono (unary_relation_complexity_bound (product_coordinate_model_of_automorphic_norm g h.1) 95) k, expression_bound_condition_mono (unary_relation_complexity_bound (product_coordinate_model_of_automorphic_norm g h.1) 95) k, expression_bound_condition_mono (unary_relation_complexity_bound (product_coordinate_model_of_automorphic_norm g h.1) 95) k, expression_bound_condition_mono (unary_relation_complexity_bound (product_coordinate_model_of_automorphic_norm g h.1) 95) k⟩

end PolynomialMethods.multivariate_polynomial_condition_29
