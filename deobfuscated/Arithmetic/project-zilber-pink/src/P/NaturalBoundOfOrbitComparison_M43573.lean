import P.QuarticDuplicationBound_M05338
import P.ExistsTowerGrowthBound_M21562
import P.ExistsBoundedFiltrationConstant_M73614
import P.FiniteClosureGrowth_M31371
import P.RegularFunctionFieldEstimate_M24902
import P.ExistsIntegralNormBound_M22448
import P.DifferentialBoundOfPolynomialTransfer_M06042

set_option autoImplicit false
namespace finite_scale_index.polynomial_differential_condition_15.H.X
open W PolynomialMethods PolynomialMethods.NumberFieldPolynomials_5 PolynomialMethods.polynomial_differential_condition_11
theorem natural_bound_of_orbit_comparison {R : ℕ} (definable_vector_combination : ContainsSpecialLinear_1 R) (bs' : absolute_value_hypothesis) (valuation_criterion_of_auxiliary_hypotheses : unit_valuation_locus_realization) (pr : polynomial_differentiation_condition_1.minor_vanishing_differential_condition) (exi_145 : field_range_continuous_differential_condition) (has_deriv_at_linear_exp_action : derivation_with_prescribed_basis_values) (sc : unit_ball_jacobian_sq_bound) (eval_complexity_bound : polynomial_boundedness) (tb : valued_field_descent)
    (local_orbit_comparison : matrix_growth_condition_1) (sd : differential_operator_continuity_condition) {n : ℕ} (h : n ≤ R) : ∃ c ≤ A 114 R, polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : intermediate_field_valuation_condition_73 => h n) c :=
  have definable_coordinate_bounds := F.exists_integral_growth_bound definable_vector_combination valuation_criterion_of_auxiliary_hypotheses h
  image_kernel_factorizations (j := 2) (k := 112) (ExtensionValuation_1.exists_integral_norm_bound (exi_138 definable_vector_combination) eval_complexity_bound (image_kernel_factorizations (j := 30) (k := 82) (regular_function_field_estimate (exi_138 definable_vector_combination) valuation_criterion_of_auxiliary_hypotheses has_deriv_at_linear_exp_action (polynomial_sum_range_bound h)
    (fun e l => (DifferentialMeasure_1.differential_square_sum_bound definable_vector_combination SiegelGeometry.F.siegel_zilber_pink_height_bound_1 tb (l.trans h)).imp fun _ p => ⟨p.1.trans (Nat.cast_le.2 (level_bound_mono (by decide))), p.2⟩)
    (affine_lie_morphism_of_torsion_fixed (PolynomialDifferentiation_2.polynomial_differential_norm_bound definable_vector_combination (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations (j := 0) definable_vector_combination (by decide)))) (affine_lie_morphism_of_torsion_fixed definable_coordinate_bounds) (fun e l => affine_lie_morphism_of_torsion_fixed (Y.exists_bounded_central_fixed_element definable_vector_combination tb (l.trans h)))
    (image_kernel_factorizations (j := 21) (k := 61) (differential_field_condition_11.exists_bounded_power_coefficients (exi_138 definable_vector_combination) bs' valuation_criterion_of_auxiliary_hypotheses pr exi_145 (MatrixPolynomial_1.analytic_comp_along_curve valuation_criterion_of_auxiliary_hypotheses pr sc) (polynomial_sum_range_bound h)
      (fun e l => affine_lie_morphism_of_torsion_fixed (LT.A.CompatibleLevelOperators.exists_uniform_tower_bound definable_vector_combination norm_mul_pow_bound (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations (j := 0) definable_vector_combination (by norm_num)) (l.trans h))) (affine_lie_morphism_of_torsion_fixed (K.exists_bounded_filtration_constant definable_vector_combination bs' valuation_criterion_of_auxiliary_hypotheses pr exi_145 local_orbit_comparison sd h)) (affine_lie_morphism_of_torsion_fixed definable_coordinate_bounds)
      fun e l => image_kernel_factorizations (j := 60) (k := 1) (Y.exists_logarithmic_growth_bound (exi_138 definable_vector_combination) (polynomial_sum_range_bound (l.trans h)) (NumberFieldPolynomials_5.ad (j := 0) definable_vector_combination (l.trans h) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide)))))))))
end finite_scale_index.polynomial_differential_condition_15.H.X
