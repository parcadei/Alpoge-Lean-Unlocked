import P.ApproximateRatioBound_M66983
import P.AbsoluteValueExtensionLaws_M20118
import P.SpectralHypothesesOfExtensionLaws_M49176
import P.ArchimedeanFormsOfLaurentOrder_M70184
import P.ExistsQuarticDuplicationMatrix_M33396
import P.ArithmeticAndPolynomialImplications_M88481

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

theorem absolute_value_bound_of_polynomial_condition_1 (c : IntermediateFieldIndependence_2.Bou_101) (v : Val.EquivariantRadialContraction) (d : ideal_bound_condition_2) : local_bound_on_absolute_values → number_field_absolute_value_bound_4 :=
  have p := absolute_value_extension_laws
  have m := spectral_hypotheses_of_extension_laws p
  have k := archimedean_forms_of_laurent_order c p v v.exists_lift_of_jacobian_ne_zero m.pole
  have r := absolute_value_of_subextension_1 c p
  absolute_value_bound_of_arithmetic p (arithmetic_polynomial_result (rational_specialization_exists p m.split (homogeneous_equations_exist d)) m.frobenius_lift_approximation m.coords) k.form
    (matrix_bound_of_sum_bound p m k.form (absolute_value_condition_of_extension_laws p) (number_field_absolute_value_laws_hold p k (arithmetic_height_of_global_bound c k.eq)) (matrix_bound_of_spectral_coordinates p m (uniform_frame_bound_of_local_bounds p v k.form
      (absolute_value_normalization v m.pole (polynomial_absolute_value_normalization p v (radial_contraction_finite_bound v)) (absolute_height_coefficient_bound_holds v k.form) (absolute_height_field_bound_holds p r))
      (finite_place_frame_estimate p k.form (absolute_height_power_bound_holds v) (local_absolute_value_comparison v (radial_contraction_finite_bound v)) (absolute_value_condition_of_radial_contraction_1 v) (square_corner_bounds_of_radial_contraction v))
      (matrix_bound_of_differential_exactness v r k.form (global_absolute_value_comparison v)))) (log_bound_of_extension_laws p (number_field_place_sum_bound p)))

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
