import P.PairEqCodeOfEquality_M90806
import P.GeneratedFunctionAlgebra_M06266
import P.ExistsUniformIntegralSpanBound_M83926
import P.MemBaseOfMemDvrLocalizations_M05972

set_option autoImplicit false
namespace PolynomialMethods.J
open finite_scale_index
variable {F : Sc} {S : DerivationEmbeddingInvariance}
def galois_level_intertwining_congruence : Prop := ∀ (S : DerivationEmbeddingInvariance) D, H.graded_family_valuation_condition (S.C D)
theorem hom_100 {D : IsHypersurfacePresentation} {R : ℕ} (s : HeightGrowthBounds D R) : NumberFieldPolynomials_5.PolynomialExpressionBound D R := ⟨s.2.1.1, fun i j k => by have := s.2.1.2 i j k; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this⟩
theorem combine_arithmetic_bounds (g : GradedFractionGenerators F) (n : ExplicitInequalities_1 F S) (a : multivariate_polynomial_condition_29.normal_level_definability_and_projection F) (b : multivariate_polynomial_condition_29.smooth_continuity_condition_2 F) (c : multivariate_polynomial_condition_29.local_valuation_condition_5 F) (d : multivariate_polynomial_condition_29.signed_level_action_growth_bounds F S) (e : PolynomialGrowth.intermediate_field_matrix_condition_8 F S) (f : PolynomialMethods.is_admissible_theta_system F S)
    (z : Z.number_field_matrix_condition_6 F S) (m : X.even_theta_root_of_unity_witnesses F S) : X.generated_function_algebra_of_height_growth (mem_succ_of_bounded_iteration F) S := fun D R s => by
  have t := height_growth_bounds_iterate g s 97
  rw [bounded_iteration_eq]
  generalize F^[97] R = Q at t
  have u := linearized_chart_bound t (id_le_prime_power_window g Q)
  have v := linearized_chart_bound u (id_le_prime_power_window g _)
  exact ⟨⟨v.1, hom_100 v, (a D _ _ u le_rfl).2.1, fun y h => ((b D _ _ u le_rfl).1 y h).2.2, _, le_rfl, c D _ _ u le_rfl⟩,
    (Nat.add_le_add_right (n.nm D 3 Q t (arithmetic_family_of_base t.1)).r 2).trans (add_two_le_growth g _), e D _ u, ⟨_, le_rfl, d D _ _ u le_rfl⟩, ⟨_, le_rfl, f D _ u⟩,
    ⟨_, le_rfl, z D _ u⟩, m D _ u⟩
theorem ht (h : H.exponential_parameter_transfer) (g : GradedFractionGenerators F) (i : X.generated_function_algebra_of_height_growth F S) : PolynomialMethods.weighted_degree_sequence_condition (mem_succ_of_bounded_iteration F) S := fun D R s => finite_scale_index.lie_matrix_subgroup.Int_100.exists_prime_polynomial_preimage (h S D _ (i D R s)) (graded_fraction_generator_bound g)
end PolynomialMethods.J
