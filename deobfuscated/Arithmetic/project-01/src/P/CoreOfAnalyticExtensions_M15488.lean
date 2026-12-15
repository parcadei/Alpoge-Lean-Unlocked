import P.ParabolicAutomorphismCondition_M78129

set_option autoImplicit false
namespace Ana_100.W
def has_bounded_valuation_representation : SurjectiveParabolicLieEndomorphism := fun _ K => K = ⊥
def structural_compatibility_condition_1 : Prop := ∀ (A : Ana_100.A.ConjugateIntegralOrder) (W : BoundedLatticePairs) (O : W.V), projective_point_field_condition (bivariate_height A) O → scale_step_condition (⊥ : W.F) ⊤ → valuation_subring_index_condition (⊥ : W.F) ⊤ → IsSaturated_1 O ⊥ ⊤
theorem core_of_analytic_extensions (exists_kernel_vector_or_bounded_multiplier : filtration_even_theta_condition) (exists_injective_matrix_extension : ∀ A, parabolic_height_condition has_bounded_valuation_representation (bivariate_height A)) (exists_extension_matrix_data : translated_modular_norm) (e : analytic_differential_condition_56) (germ_rigidity_of_local_constancy : polynomial_descent_of_iterate) (log_height_ratio_le : not_weighted_action_of_rational_exponent) (uniform_valued_extension_condition_holds : no_independent_triple) : structural_compatibility_condition_1 := by
  intro A W O cont_diff_at_smul_fderiv_apply m r
  by_contra n
  obtain ⟨j, q⟩ := ((exists_kernel_vector_or_bounded_multiplier W ⊥ ⊥ m.1 m.1).2 O cont_diff_at_smul_fderiv_apply.1).1.exists
  refine con_101 (exists_injective_matrix_extension A) exists_extension_matrix_data e germ_rigidity_of_local_constancy log_height_ratio_le uniform_valued_extension_condition_holds W O ⊥ ⊥ ⊤ cont_diff_at_smul_fderiv_apply m ⟨m.1, le_rfl, rfl, fun _ h _ => h⟩ ⟨j, j, q, q, rfl⟩ (fun K k l s => ?_) r
  rcases (bot_le : ⊥ ≤ K).eq_or_lt with rfl | lt
  · exact n s
  · exact m.2.2.2 K k lt l
end Ana_100.W
