import P.EvalWeightedHomogeneousScale_M96051
import P.ExistsIntegralAdjointSeparator_M22991
import P.GaloisValuationEstimate_M59127
import P.FieldTowerPolynomialCriterion_M92493

set_option autoImplicit false
namespace BasicConstructions_4
open PolynomialMethods PolynomialMethods.J CoreConstructions
theorem eventually_uniform_galois_estimate (h : ArithmeticDifferentials.FiniteScaleHypotheses) : number_field_zeta_condition :=
  have o := padic_complex_valuation_partial_deriv h
  Q.H.eventually_uniform_galois_estimate (canonical_heights_of_paired_core_1 o) (box_approximation_of_paired_core_1 o) (approximation_of_paired_core o) (dehomogenization_coeff_of_paired_core o) (exists_bezout_on_zero_locus o) (exists_symplectic_shift_of_paired_core o) (vandermonde_norm_bound h)
theorem finite_scale_estimate (h : ArithmeticDifferentials.FiniteScaleHypotheses) : FiltrationBreakpoints :=
  have o := padic_complex_valuation_partial_deriv h
  eval_weighted_homogeneous_scale h fun F k => ArithmeticPolynomials_9.core_of_iterated_successor o (ArithmeticPolynomials_9.bounded_span_condition.field_tower_polynomial_criterion (canonical_heights_of_paired_core_1 o) (dehomogenization_coeff_of_paired_core o) (box_approximation_of_paired_core_1 o) (exists_bezout_on_zero_locus o) (ArithmeticPolynomials_9.galois_valuation_estimate o)) F (k 0 (by decide)).1.transfer_invariant_valuation_predicate.1
    (ite_102 F ▸ (k 3 (by decide)).2.1) (fou_104 F ▸ (k 4 (by decide)).2.1) (fou_104 F ▸ (k 4 (by decide)).1)
end BasicConstructions_4
