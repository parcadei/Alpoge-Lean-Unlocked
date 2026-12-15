import P.PropertyOfIntegralMatrixWitness_M55621
import P.ValuationExtensionBound_M73091
import P.CoordinateMinor_M82343
import P.UniformExponentHeightCondition_M81011
import P.Tower_M26075
import P.SharpAbcReduction_M93555

namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open w_arith w_arith.V w_arith.V.EffectiveForm_1

theorem polynomial_cost_le_iterate (exists_bihomogeneous_coordinates : siegel_generator_iteration_bounds) (a : ℕ) {i j : ℕ} (h : i ≤ j) (b : ℕ) : hom_congruence_of_trace_nondegenerate a i b ≤
    hom_congruence_of_trace_nondegenerate a j b :=
  ((exists_bihomogeneous_coordinates a).2.2 _ (exists_bihomogeneous_coordinates a).1).1 _ _ b b (Nat.pow_le_pow_right (by norm_num) h) le_rfl

theorem stable_lift_formula_reduction (s : NumberFieldPolynomials_7.dedekind_domain_field_condition_2.MatrixChoicePrinciples) (span : PolynomialAlgebra_2.polynomial_model_condition_3)
    (bounded : bombieri_lang_height_conjecture_1) (exists_bihomogeneous_coordinates : siegel_generator_iteration_bounds)
    (aux : fraction_generator_mv_polynomial_condition) (h_loc_24002 : polynomial_substitution_condition_2) (tensor : mv_polynomial_criterion_2)
    (point : ∀ a, StableLiftFamily (hom_congruence_of_trace_nondegenerate a 4) (arithmetic_polynomial_condition_14 a))
    (formula : ∀ a, StableLiftFamily (hom_congruence_of_trace_nondegenerate a 7) (number_field_polynomial_size_condition_2 a)) {i : ℕ}
    (hi : 8 ≤ i) (a : ℕ) : arithmetic_polynomial_bound_3 a (hom_congruence_of_trace_nondegenerate a i) :=
  NumberFieldPolynomials_7.dedekind_domain_field_condition_2.matrix_choice_of_polynomial_elimination s span bounded exists_bihomogeneous_coordinates aux h_loc_24002 tensor
      (point a _ (polynomial_cost_le_iterate exists_bihomogeneous_coordinates a (by norm_num)))
    (formula a _ fun _ => le_rfl) _ (polynomial_cost_le_iterate exists_bihomogeneous_coordinates a hi)

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
