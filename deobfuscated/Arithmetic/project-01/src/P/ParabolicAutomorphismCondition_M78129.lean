import P.ArithmeticCompatibilityOfThreeComparis_M13304
import P.CompatibleLevelOperators_M30598

set_option autoImplicit false
noncomputable section
namespace Ana_100.W
open MvPolynomial ValuedFieldExtensions_6 DynamicalSetting_1

def parabolic_automorphism_condition_1 (H : SurjectiveParabolicLieEndomorphism) : Prop := ∀ (W : BoundedLatticePairs) (K : W.F), H W K → ∃ (M b : ℕ) (θ : ProjectiveEndomorphismData ℂ M (W.d ^ b)) (B : Set (Fin (M + 1) → ℂ)) (U : Homogeneous_1 θ B)
  (c : Fin (M + 1) → W.Ω) (a : W.Ω), 0 < b ∧ A.Std U ∧ A.CompatibleLevelOperators U ∧ is_algebraic_of_mem_adjoin_1 (exists_intermediate_field_with_indep_generators c) = K ∧ ((W.s ^ b) ∘ c = a • fun i => aeval c (θ.F i)) ∧
    ∀ (e : ℕ) (P : MvPolynomial (Fin (M + 1)) ℂ), P.IsHomogeneous e → (aeval c P = 0 ↔ ∀ x ∈ B, eval x P = 0)
def bivariate_height (A : A.ConjugateIntegralOrder) : HeightAxioms := fun _ _ x => A.h x
def parabolic_automorphism_condition (H : SurjectiveParabolicLieEndomorphism) : Prop := ∀ (W : BoundedLatticePairs) (T : W.F) (τ : ℂ ≃+* ℂ), EquivariantAnalyticProjection T → ∃ (W' : BoundedLatticePairs) (e : W'.Ω →+* W.Ω), W'.d ∈ Submonoid.powers W.d ∧ Set.range e = T ∧
  (∀ c, e (algebraMap ℂ _ (τ c)) = algebraMap ℂ _ c) ∧ ∀ (K K₁ : W.F) (K' K₁' : W'.F), e '' K' = K → e '' K₁' = K₁ →
    (EquivariantAnalyticProjection K ↔ EquivariantAnalyticProjection K') ∧ total_degree_aeval_le_sq K = total_degree_aeval_le_sq K' ∧ (H W K ↔ H W' K') ∧ (EquivariantAnalyticProjection K₁ → (valuation_subring_index_condition K K₁ ↔ valuation_subring_index_condition K' K₁') ∧ (ConvexEquivariantParametrization K K₁ ↔ ConvexEquivariantParametrization K' K₁')) ∧ ∀ O, point_set_condition O →
      point_set_condition (W := W') (O.comap e) ∧ (EquivariantAnalyticProjection K → ∀ j, auxiliary_matrix_minor O K j ↔ auxiliary_matrix_minor (O.comap e) K' j) ∧ ∀ A A' : Ana_100.A.ConjugateIntegralOrder, (∀ n (x : Fin n → ℂ), A'.h (τ ∘ x) = A.h x) →
        projective_point_field_condition (bivariate_height A) O → projective_point_field_condition (W := W') (bivariate_height A') (O.comap e)
def parabolic_automorphism_condition_2 (H : SurjectiveParabolicLieEndomorphism) : Prop := (∀ A n, valuation_rank_condition H (bivariate_height A) n) → lattice_pair_of_equivariant_projection H → parabolic_automorphism_condition_1 H → A.finite_family_element

theorem top (H : SurjectiveParabolicLieEndomorphism) (exists_kernel_vector_or_bounded_multiplier : filtration_even_theta_condition) (bound_succ_of_transfer : lattice_pair_of_equivariant_projection H) (exists_ring_maps_with_nilpotent_images : valued_projection_condition H) (g : even_theta_relations_condition_5 H) (iterate_ack_six_le_ack_eight : ∀ A, differential_regularity_6 (bivariate_height A)) (hlo_149 : ∀ A, analytic_section_polynomial_bound H (bivariate_height A))
    (exists_injective_matrix_extension : ∀ A, parabolic_height_condition H (bivariate_height A)) (exists_extension_matrix_data : translated_modular_norm) (e : analytic_differential_condition_56) (germ_rigidity_of_local_constancy : polynomial_descent_of_iterate) (log_height_ratio_le : not_weighted_action_of_rational_exponent) (uniform_valued_extension_condition_holds : no_independent_triple) (u : parabolic_automorphism_condition_1 H) (exists_common_period_mod_ideal : parabolic_automorphism_condition_2 H)
    (exists_derivative_preimage_of_closed : A.embedded_height_eq_normalized_log_height) (hh : A.period_comparison_family) (commuting_span_involution_bound : A.continuous_subfield_condition_2) (t : A.polynomial_filtration_condition_2) : weierstrass_relation_1 ∧ uniform_bombieri_lang :=
  t exists_derivative_preimage_of_closed hh (exists_common_period_mod_ideal (fun A => prime_specialization_of_uniformizer H _ exists_kernel_vector_or_bounded_multiplier bound_succ_of_transfer exists_ring_maps_with_nilpotent_images g (con_101 (exists_injective_matrix_extension A) exists_extension_matrix_data e germ_rigidity_of_local_constancy log_height_ratio_le uniform_valued_extension_condition_holds) (iterate_ack_six_le_ack_eight A) (hlo_149 A)) bound_succ_of_transfer u) commuting_span_involution_bound

end Ana_100.W
