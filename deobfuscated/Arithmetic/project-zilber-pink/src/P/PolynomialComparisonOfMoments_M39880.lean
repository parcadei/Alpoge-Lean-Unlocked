import P.ValuationExtensionOfLocal_M75002
import P.DifferentialLieComparisonSigma_M54767
import P.StageBoundMono_M44305

set_option autoImplicit false
namespace ArithmeticAlgebra.PolynomialMatrixFamilies_1
open differentiable_function_integral_estimate.C PolynomialMatrix_4 PolynomialMatrix_4.P

theorem polynomial_comparison_of_moments (exists_eq_of_mixed_moments : analytic_polynomial_data_condition) (scaled_ratio_mem_valuation_subring : number_field_analytic_bound_criterion) (eval_sum_smul_basis : ratio_multiplier_analytic_polynomial_condition) (adj : residue_ring_matrix_condition) (h_loc_1412 : mv_polynomial_condition_4) (finite_list_property : differentiable_chart_condition) (ch : analytic_matrix_condition_17) (uniform_points_of_dehomogenization_2 : algebraic_dependence_condition_2) (nz : vanishes_on_lifts) (coe : matrix_extension_property)
    (analytic_derivative_of_continuity : analytic_derivative_condition_21) (level_presentation_criterion : polynomial_coefficient_condition_5) (lim : paired_orbit_test_and_nontriviality) : ArithmeticAlgebra.C.polynomial_elimination_principle_2 := fun g r a M b R g_of_lefschetz_and_symmetric_operators hb hr => by
  have local_pair_relation : 65536 ≤ R := g_of_lefschetz_and_symmetric_operators.exi_138.mono hb
  obtain ⟨I, ist_101, ite_101, L, Y, z, s, h1, h2, h3, h4, h5, abv_100, h7⟩ := level_bound_of_presentation exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring eval_sum_smul_basis adj h_loc_1412 finite_list_property ch uniform_points_of_dehomogenization_2 nz coe analytic_derivative_of_continuity level_presentation_criterion lim g_of_lefschetz_and_symmetric_operators hb hr
    (B := PolynomialMethods.A 9 R) ((ArithmeticAlgebra.exponential_bound_le_ackermann (by omega) (by omega)).trans (ArithmeticAlgebra.stage_bound_mono_1 (m := 1) (by norm_num) R))
  exact ⟨I, ist_101, ite_101, L, Y, z, s, h1, PolynomialMethods.adjoint_mem_and_neg_eigenvalue.AnalyticPolynomialMaps_1.lie_word_bound_mono h2 (by norm_num), h3, h4, h5,
    fun p hp => abv_100 p ⟨hp.1, p, hp, fun i j => by simp⟩, h7⟩

end ArithmeticAlgebra.PolynomialMatrixFamilies_1
