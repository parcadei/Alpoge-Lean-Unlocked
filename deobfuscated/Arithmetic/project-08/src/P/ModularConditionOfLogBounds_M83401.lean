import P.MemSupMultiplesIff_M70776

noncomputable section
namespace w_arith.E
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws

theorem modular_condition_of_log_bounds (hE : prime_residue_condition_102) (hL : prime_residue_class_condition) (hA : variable_specialization_condition) : exists_flat_ultrafilter_model := by
  intro A d c₀ M hc hM n J blo_104
  obtain ⟨h0, h1, h2, h3⟩ := hA M n J blo_104
  have m1 : n ≤ mem_sup_multiples_iff M n := le_trans (le_max_left n 10) (le_max_left _ _)
  have dot_product_singleton_words : 10 ≤ mem_sup_multiples_iff M n := le_trans (le_max_right n 10) (le_max_left _ _)
  have ad_cube_apply_eq_ad_apply : M ≤ mem_sup_multiples_iff M n := le_max_right _ _
  have number_field_polynomial_data_2 : (2 : ℝ) ≤ (mem_sup_multiples_iff M n : ℝ) := by exact_mod_cast (show 2 ≤ mem_sup_multiples_iff M n by omega)
  have core_condition_22 : c₀ ≤ (mem_sup_multiples_iff M n : ℝ) := hM.trans (by exact_mod_cast ad_cube_apply_eq_ad_apply)
  have lifts := hL d c₀ hc n 10 (mem_sup_multiples_iff M n) (auxiliary_coefficient_bound M n) (bounded_projection_weight n) 2 J le_rfl m1 dot_product_singleton_words number_field_polynomial_data_2 core_condition_22 le_rfl le_rfl h1 h2
  obtain ⟨W, hW, hb, hC, hc'⟩ := hE d c₀ n (auxiliary_coefficient_bound M n) (prime_level_bound M n) J hc (h3 c₀ hM) lifts
  refine ⟨W, hW, hc', hb, hC, ?_⟩
  show adjoint_relation_of_local_coordinates ≤ Real.log W.J
  rw [hW]
  exact h0

theorem finite_prime_estimate_of_local_bounds (h : prime_congruence_of_residue_and_bounds) (i : prime_residue_hypothesis_1) (ii : analytic_bound_of_prime_residue) (h_arg_2422 : lattice_bound_of_prime_reduction) (exists_uniform_adjoint_residual_bound : ultrafilter_prime_residue_condition) (k : ultrafilter_modular_prime_condition)
    (w : prime_residue_condition_66) (l : prime_residue_condition_3) (c : prime_reduction_condition_10) : exists_backward_orbit_with_prescribed_sizes :=
  h (i w) (ii l) (h_arg_2422 c) exists_uniform_adjoint_residual_bound k

theorem prime_sum_estimate (evr_100 : prime_residue_condition_1) (blm_100 : prime_residue_lifting) (def_100 : prime_residue_compatibility_1) (par_102 : prime_residue_separation) (auxiliary_height_bound : prime_residue_generation) (polynomial_matrix_data_1 : prime_residue_regularity) (ideal_polynomial_data : prime_residue_uniformity)
    (m1 : prime_residue_condition_83) (dot_product_singleton_words : modular_matrix_condition_13) (ad_cube_apply_eq_ad_apply : prime_residue_condition_9) (number_field_polynomial_data_2 : modular_lift_condition_2) (core_condition_22 : prime_residue_condition_44) (linear_independence_eq : prime_residue_condition_63)
    (analytic_compatibility : residue_reduction_condition) (tez_100 : prime_residue_condition_102) (twm_100 : prime_residue_class_condition) (analytic_tensor_entry : variable_specialization_condition) (analytic_at_of_local_condition : prime_congruence_of_residue_and_bounds) (l1 : prime_residue_condition_3)
    (exists_square_decomposition_of_quartic : prime_reduction_condition_10) (exi_119 : prime_residue_condition_66) (exists_affine_fourth_power_repr : ultrafilter_modular_prime_condition) (e1 : prime_residue_hypothesis_1) (e2 : analytic_bound_of_prime_residue) (spe_100 : lattice_bound_of_prime_reduction) (finite_prime_condition_of_max_valuation_diff : ultrafilter_prime_residue_condition)
    (exists_bezout_on_zero_locus : modular_approximation_condition) : prime_residue_condition_7 :=
  ⟨evr_100, blm_100, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1, ideal_polynomial_data, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, core_condition_22, linear_independence_eq, analytic_compatibility, modular_condition_of_log_bounds tez_100 twm_100 analytic_tensor_entry, finite_prime_estimate_of_local_bounds analytic_at_of_local_condition e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff exists_affine_fourth_power_repr exi_119 l1 exists_square_decomposition_of_quartic, exists_bezout_on_zero_locus⟩

end w_arith.E
