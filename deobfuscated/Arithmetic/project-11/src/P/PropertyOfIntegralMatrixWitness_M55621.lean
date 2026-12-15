import P.HomCongruenceOfTraceNondegenerate_M06896
import P.PolynomialSizeBounds_M77030
import P.ValuationExtensionBound_M73091
import P.CoordinateMinor_M82343
import P.UniformExponentHeightCondition_M81011
import P.Tower_M26075

namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open w_arith w_arith.V w_arith.V.EffectiveForm_1

structure BihomogeneousHeightBounds : Prop where
  exists_bihomogeneous_coordinates : siegel_generator_iteration_bounds
  height : IntegralMatrixWitness w_arith.V.EffectiveForm_1.quot_of_size_height_bound
  root : IntegralMatrixWitness w_arith.V.EffectiveForm_1.Lang_1.specialized_root_height_bound
  kernel : IntegralMatrixWitness bounded_kernel_vector
  inverse : IntegralMatrixWitness integral_mv_polynomial_bound
  parameters : polynomial_estimate_of_step_and_bounded_kernel
  factor : arithmetic_polynomial_estimate_13
  generator : valuation_extension_polynomial_height_condition
  model : arithmetic_polynomial_of_siegel_step

variable (s : BihomogeneousHeightBounds) (a : ℕ)
include s

theorem property_of_integral_matrix_witness {P : (ℕ → ℕ) → Prop} (h : IntegralMatrixWitness P) (j : ℕ) : P (hom_congruence_of_trace_nondegenerate a (j + 1)) :=
  h a _ _ (siegel_generator_step_of_iterate_gap s.exists_bihomogeneous_coordinates j.succ_pos)

theorem polynomial_estimate_shift (j : ℕ) : valuation_extension_polynomial_estimate a (hom_congruence_of_trace_nondegenerate a (j + 2)) :=
  s.parameters a _ _ (siegel_generator_step_of_iterate_gap (i := 1) s.exists_bihomogeneous_coordinates (by omega)) (property_of_integral_matrix_witness s a s.kernel 0)

theorem valuation_extension_bound_three : valuation_extension_bound a (hom_congruence_of_trace_nondegenerate a 3) :=
  s.generator a _ _ (siegel_generator_step_of_iterate_gap (i := 2) s.exists_bihomogeneous_coordinates) (property_of_integral_matrix_witness s a s.height 1)
      (polynomial_estimate_shift s a 0)
    (s.factor a _ _ (siegel_generator_step_of_iterate_gap (i := 1) s.exists_bihomogeneous_coordinates) (property_of_integral_matrix_witness s a s.root 0)
        (property_of_integral_matrix_witness s a s.height 0))

theorem stable_lift_of_trace_congruence (lift : MultivariateArithmetic.exponential_integrability_inequality.section_frame_intermediate_field_condition)
    (free : ExplicitBounds_1.ParametricPolynomialPresentation.intermediate_field_polynomial_condition_57)
    (covers : ExplicitBounds_1.ParametricPolynomialPresentation.field_elimination_condition) : StableLiftFamily (hom_congruence_of_trace_nondegenerate a 4) (arithmetic_polynomial_condition_14 a) := fun _ h =>
  s.model lift free covers a _ _ (siegel_generator_step_of_le s.exists_bihomogeneous_coordinates h) (property_of_integral_matrix_witness s a s.height 2)
      (polynomial_estimate_shift s a 1)
    (valuation_extension_bound_three s a) (property_of_integral_matrix_witness s a s.inverse 2)

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
