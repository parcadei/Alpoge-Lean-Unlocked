import P.PeriodGrowthBounds_M06183
import P.GeneratedFunctionAlgebra_M06266
import P.DifferentialGeneratingSystem_M06210

set_option autoImplicit false
namespace PolynomialMethods.weight_submonoid
open finite_scale_index NumberFieldPolynomials_5
def theta_growth_condition_1 (F : ℕ → ℕ) (S : DerivationEmbeddingInvariance) : Prop := ∀ D R, HeightGrowthBounds D R → graded_family_bound F (S.C D) (F R)
def core_condition_5 : Prop := ∀ F S, GradedFractionGenerators F → ExplicitInequalities_1 F S → multivariate_polynomial_condition_29.complex_matrix_function_condition F → AnalyticCoordinates.adjoint_projector_polynomial_family_condition F → AnalyticCoordinates.prime_field_principle F S → AnalyticCoordinates.coordinate_field_condition_of_cone_coeffs F S → theta_growth_condition_1 (mem_succ_of_bounded_iteration^[3] F) S
variable {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance}
theorem cont_diff_at_transformed_operator (cont_diff_at_smul_fderiv_apply : stabilizer_lift_compatibility) (g : GradedFractionGenerators F) (i : theta_growth_condition_1 F S) : X.even_theta_root_of_unity_witnesses (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration F)) S := fun D R s => by
  obtain ⟨ζ, a, z, m, l, c, l', h⟩ := cont_diff_at_smul_fderiv_apply F g D _ _ (i D R s)
  have e : mem_succ_of_bounded_iteration F (F R) ≤ mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration F) R := ((J.graded_generators_iterate g).mono (J.le_iteration_bound g R)).trans (J.iterate_le_succ_level (J.graded_generators_iterate g) (a := 2) (b := 99) (by decide) R)
  exact ⟨ζ, exists_uniform_power_bound_1 a e, z, m, l.trans e, c, l'.trans e, h⟩
theorem matrix_descent_of_core_1 (galois_valuation_estimate : matrix_descent_1) (g : GradedFractionGenerators F) (i : theta_growth_condition_1 F S) : X.matrix_descent_1 (mem_succ_of_bounded_iteration F) S := fun D R k s f =>
  (galois_valuation_estimate F D _ _ k (i D R s) f).imp fun _ h => ⟨exists_uniform_power_bound_1 h.1 (auxiliary_value_le_iteration_bound g (by decide)), h.2⟩
end PolynomialMethods.weight_submonoid
