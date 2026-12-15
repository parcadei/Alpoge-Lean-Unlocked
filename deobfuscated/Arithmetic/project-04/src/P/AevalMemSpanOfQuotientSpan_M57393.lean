import P.IndependentResidueFamily_M00897
import P.IsHypersurfacePresentation_M33238

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.FilteredSubspace.V
open UniformBounds_1
open DynamicalSetting_1 (base_field)
theorem aeval_mem_span_of_quotient_span (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (sub : UniformBounds_1.parabolic_automorphism_condition) (down : UniformBounds_1.mv_polynomial_elimination_condition) (exists_ring_model_of_product_independence : UniformBounds_1.prime_arithmetic_condition) (pow : UniformBounds_1.differential_span_height_comparison) (cmp : UniformBounds_1.general_type_finite_sup_condition) (exists_independent_descent : UniformBounds_1.number_field_prime_condition_16) : UniformPoints_1.V.rational_trace := by
  intro exists_monic_division_degree_bound ad_sum_eq_commutator exists_uniform_witnesses en k Ω R _ _ _ _ _ _ _ _ s q d t y θ P x _ exists_iterate_stable_prime_subset g tb ty top p0 e le n hn
  have : Algebra.IsAlgebraic ℚ base_field := AlgebraicClosure.isAlgebraic ℚ
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k (AlgebraicClosure k)
  have c1 : Fintype.card (Fin q ⊕ Fin d) ≤ s := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have c2 : s ≤ (s + 1) ^ (s + 1) := (Nat.le_succ s).trans (Nat.le_self_pow (Nat.succ_ne_zero s) _)
  refine prime_specialization_of_uniformizer (q := base_field) (s := s) sub down exists_ring_model_of_product_independence pow cmp exists_independent_descent (IsAlgClosed.lift (R := ℚ) (S := base_field) (M := AlgebraicClosure k)).toRingHom (le_add_self.trans le) ((ack_pos _ _).trans_le hn)
    (fun k₀ _ _ P₀ f tr l Ω₀ R₀ _ _ _ _ _ _ t₀ y₀ measure_parameter d₀ h_arg_10841 g₀ => ?_) Ω R t y θ ⟨tb.1, ty.1, top, p0, e⟩ exists_iterate_stable_prime_subset g
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero base_field k₀
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k₀ Ω₀
  obtain ⟨evr_100, blm_100, def_100, par_102⟩ := d₀.transcendence_under_algebraic_extension
  obtain ⟨D, specialize_bivariate_coeffs_2, -⟩ := (exists_homogeneous_of_bounded_polynomial Ω₀ R₀ par_102 _ y₀ blm_100).1
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates⟩ := degree_bound_of_polynomial_relation d₀.definable_formula_forall_of_reindex d₀.top d₀.ne d₀.ev (l.trans c2)
  obtain ⟨m, m0, u, h⟩ := en k₀ ((s + 1) ^ (s + 1)) (exists_uniform_witnesses (ad_sum_eq_commutator exists_monic_division_degree_bound) k₀ _ f (tr.trans (Nat.cast_le.2 (Nat.pow_le_pow_right (Nat.succ_pos s)
    (Fintype.card_option.trans_le (Nat.succ_le_succ c1)))))) Ω₀ R₀ _ _ t₀ y₀ D def_100 evr_100 specialize_bivariate_coeffs_2 h_arg_10841 g₀ ⟨c1.trans c2, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, measure_parameter, unit_equation_ratio_height_le, four_tuple_coordinates⟩
  exact ⟨m, m0, (exists_exponential_counting_parameters rfl u).trans hn, h⟩
end UniformPoints_1.FilteredSubspace.V
