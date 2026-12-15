import P.GeneratedFunctionAlgebra_M18246
import P.ScaleDominates_M69372
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
set_option autoImplicit false
namespace PolynomialMethods.ArithmeticPolynomial_4
open finite_scale_index PolynomialMethods.NumberFieldPolynomials_5

theorem admissible_forms_criterion (aut : SiegelGeometry.F.zilber_pink_height_bound_13) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (sl : fib_100.SL) (definable_vector_combination : polynomial_differential_condition_15.unit_valuation_locus_realization) (fn : galois_level_hom_compatibility) (cr : PadicLieComparison.prime_power_valuation_comparison) (galois_valuation_estimate : PadicLieComparison.substitution_valuation_extension_condition) : differential_data_point_height_bound := fun S D R a b i => by
  obtain ⟨-, -, ⟨c, l, h⟩, n⟩ := i.associated_valuation (cr D a b)
  have B := i.abs.1
  exact ⟨2 * (R * R) + 2 + c, up (ad B (j := 3) (ad B (exists_bounded_conjugate_cocharacter B (algebraic_relation_of_cofinite_specializations B (by omega)) (exists_bounded_conjugate_cocharacter B (j := 0) le_rfl le_rfl)) (algebraic_relation_of_cofinite_specializations B (by omega))) (polynomial_sum_range_bound l)),
    fun p _ v j q => PadicLieComparison.polynomial_base.exists_bounded_positive_weights aut cn sl definable_vector_combination fn galois_valuation_estimate h i.dou_100 n p v j (by omega)⟩

end PolynomialMethods.ArithmeticPolynomial_4
