import P.FieldRangeLeOfRatiosGenerate_M97992
import P.ExistsResidueSpecialization_M55862

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.ModularLinearAlgebra
open Matrix finite_scale_index.L finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators
open finite_scale_index.ValuationLinearAlgebra.Q (dependent_mul)
open finite_scale_index.LT.A (B)
open finite_scale_index.fib_100 (InvolutionPreservingRepresentation pairing_condition_of_abs_det_le int_mul_vec_cast_rat centralizes_rational_vector)
open finite_scale_index.integral_matrix_polynomial_bound (root_coroot_compatibility intermediate_field_of_polynomial_hypotheses)
open finite_scale_index.Top.IntegralMatrices_2 (ker_mul_vec_eq_bot)
variable {Φ : ℕ → ℕ} {S : DerivationEmbeddingInvariance}
theorem exists_scaled_projection (f670928 : PolynomialMethods.M.idempotent_component_hom Φ) {D : IsHypersurfacePresentation} {R : ℕ} (s : PolynomialMethods.HeightGrowthBounds D R) :
    ∃ E, ind_102 D E ∧ (∀ x, weighted_integrality_condition D x ↔ E *ᵥ x = x) ∧ PolynomialMethods.M.subgroup_coefficient_ring (Φ R) fun _ v => ∀ i j, E i j ∈ v.V := by
  obtain ⟨e, contract_wedge⟩ := analytic_matrix_data.MatrixNorms.ex D
  obtain ⟨sq, complex_linear_part_basis, -⟩ := analytic_matrix_data.MatrixNorms.real_matrix_estimate_1 D e contract_wedge
  let r := Complex.ofRealHom.mapMatrix (m := Fin D.n)
  have aeval_tower_eq_eval_map : ∀ y, r e *ᵥ block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff (e *ᵥ y) := fun y => (complexify_mul_vec_1 e y).symm
  replace complex_linear_part_basis : ∀ x, r e * ad D.L ℂ x = ad D.L ℂ (r e *ᵥ x) ∧ ad D.L ℂ x * r e = ad D.L ℂ (r e *ᵥ x) := complex_linear_part_basis
  refine ⟨1 - r e, ⟨by rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, sq, sub_self, sub_zero], fun x => by
    rw [sub_mul, mul_sub, sub_mulVec, ad_sub_1, (complex_linear_part_basis x).1, (complex_linear_part_basis x).2, one_mul, mul_one, one_mulVec]; exact ⟨rfl, rfl⟩⟩, fun x => ?_,
    PolynomialMethods.M.eventually_ring_hom_mono_1 (PolynomialMethods.M.eventually_ring_hom_forall fun i => PolynomialMethods.M.eventually_ring_hom_forall fun j => PolynomialMethods.M.eventually_mem_of_is_algebraic ((f670928 D R e s contract_wedge).1 i j)) fun p v _ h i j =>
      sub_mem (one_entry_mem_subring v.V.toSubring i j) (h i j)⟩
  rw [sub_mulVec, one_mulVec, sub_eq_self]
  refine ⟨fun h => eq_zero_of_ad_eq_zero D.mem (Matrix.ext_of_mulVec_single fun i => ?_), fun h y t => by
    rw [IsHypersurfacePresentation.complex_structure_intertwine, ← contract_wedge.1 y t, ← aeval_tower_eq_eval_map, ← (complex_linear_part_basis _).2, ← mulVec_mulVec, h, mulVec_zero]⟩
  rw [← (complex_linear_part_basis x).2, ← mulVec_mulVec, show (Pi.single i 1 : complex_coordinate_condition D.n ℂ) = block_mem_lie_algebra_iff (Pi.single i 1) from
    funext fun s => by by_cases q : s = i <;> simp [block_mem_lie_algebra_iff, q], aeval_tower_eq_eval_map, zero_mulVec]
  exact Submodule.span_le (p := LinearMap.ker (((B D.L x).restrictScalars ℝ) ∘ₗ (Algebra.linearMap ℝ ℂ).compLeft (Fin D.n))).2
    (fun y t => (ad_mul_vec_eq_neg_swap _ _).trans (neg_eq_zero.2 (h y t))) (contract_wedge.2 _).1
theorem matrix_submodule_of_graded_generators (g : PolynomialMethods.GradedFractionGenerators Φ) (pc : fib_100.joint_weight_filtration) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (matrix_reduction_of_auxiliary_bounds : fib_100.differential_continuity_condition_35) (partial_derivative_relations : repeated_block_matrix) (coordinate_bound_of_growth : PolynomialMethods.M.parametrization_local_height_condition Φ) (trace_mul_nilpotent_eq_zero : PolynomialMethods.M.parametrization_local_field_condition Φ S) (f670928 : PolynomialMethods.M.idempotent_component_hom Φ)
    (adjoin_image_eq_top_of_base_change : PolynomialMethods.M.product_locus_dimension_bound_1 Φ) (sub : PolynomialMethods.M.integral_matrix_witness_of_compatibility Φ) (rc : PolynomialMethods.M.valuation_extension_condition_129 Φ S) (valued_subfield_condition_holds : PolynomialMethods.M.analytic_adjoint_reduction_condition Φ S) : PolynomialMethods.M.even_theta_relations_condition_1 (PolynomialMethods.mem_succ_of_bounded_iteration Φ) S := by
  rintro D C c 𝔱 R - definable_vector_combination
  have ch := g.exi_103 definable_vector_combination.1.1
  have nR : D.n ≤ R := definable_vector_combination.1.2.1.1
  have b := definable_vector_combination.2.1
  obtain ⟨d, d1, d0, G⟩ := adjoin_image_eq_top_of_base_change D c 𝔱 R definable_vector_combination
  obtain ⟨E, ce, kl, sum_range_double_even_odd⟩ := exists_scaled_projection f670928 definable_vector_combination.1
  choose D₁ h_arg_2064 φ z l s _ using fun U : {U // root_coroot_compatibility c 𝔱 U} => sub D c 𝔱 R definable_vector_combination U U.2
  have mk := PolynomialMethods.M.eventually_ring_hom_forall fun U => PolynomialMethods.M.eventually_ring_hom_mono_1 (coordinate_bound_of_growth.projection_sum_smul_eq_self (Φ (Φ R))) (fun p v _ h σ t =>
    (trace_mul_nilpotent_eq_zero (D₁ U) _ 3 (Φ R) (s U).1 PolynomialMethods.M.arithmetic_family_of_base (partial_derivative_relations _ _ _ (l U).one.1.1).1 (s U).2.2.1 σ (h σ t)).2.1) le_rfl
  have r := fun U => rc _ _ _ _ (l U).one.1 rfl (s U)
  have o : SurjectiveParabolicLieEndomorphism D.L (1 : transform_compatible D.n ℚ) ∧ ∀ a, centralizes_rational_vector D c a → intermediate_field_of_polynomial_hypotheses 1 *ᵥ LT.A.intermediate_field_of_polynomial_hypotheses a = LT.A.intermediate_field_of_polynomial_hypotheses a := ⟨fun x => by simp, fun a _ => by rw [transform_single_one, one_mulVec]⟩
  have a := PolynomialMethods.M.valuation_condition_and (PolynomialMethods.M.valuation_condition_and mk sum_range_double_even_odd) (PolynomialMethods.M.valuation_condition_and (PolynomialMethods.M.coprime_subgroup_coefficient_ring d0) (PolynomialMethods.M.coprime_subgroup_coefficient_ring three_pos))
  refine ⟨⟨PolynomialMethods.M.eventually_ring_hom_mono_1 (PolynomialMethods.M.valuation_condition_and (PolynomialMethods.M.valuation_condition_and a (PolynomialMethods.M.eventually_ring_hom_of_prime_condition (PolynomialMethods.M.eventually_mem_of_pos g (Φ R) D.n d0))) (PolynomialMethods.M.eventually_ring_hom_forall fun U => (r U).1))
      (fun p v hp ⟨⟨⟨⟨mk, sum_range_double_even_odd⟩, dp, _⟩, al⟩, h⟩ M scaled_different_family σ u F m => integral_projection_criterion hp b G dp m ce kl sum_range_double_even_odd o.1 o.2 (mul_pos scaled_different_family.1 d0) fun U t => ?_) (by omega),
    PolynomialMethods.M.holds_after_finite_extension_mono (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.finite_extension_of_finite_family fun U => (r U).2) (PolynomialMethods.M.weight_splitting_after_extension (Φ (Φ R)))) (PolynomialMethods.M.analytic_parametrization_of_fin_condition a))
      (fun p v hp ⟨⟨h, sp⟩, ⟨mk, sum_range_double_even_odd⟩, dp, projection_eq_of_bracket_eq_zero⟩ M j scaled_observable_family => ?_) (by omega)⟩,
    PolynomialMethods.M.holds_after_finite_extension_mono (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.finite_extension_of_finite_family fun U => valued_subfield_condition_holds _ _ _ _ (l U).one.1 rfl (s U)) (PolynomialMethods.M.analytic_parametrization_of_fin_condition a))
      (fun p v hp ⟨h, ⟨mk, _⟩, dp, _⟩ σ u π F m e => local_congruence_of_intertwining hp b G dp m ?_ fun U t => ?_) (by omega)⟩
  · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
    exact ⟨_, _, _, _, 1, _, l ⟨U, t⟩, by simp, level_action_intertwines (l _) count_le_succ_height_mul_pi matrix_reduction_of_auxiliary_bounds pc m₁ m (by simpa using ⟨scaled_different_family.1, d0⟩), h _ _ (exists_uniform_power_bound_1 hp (by
      simpa using LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 (ker_mul_vec_eq_bot (l ⟨U, t⟩).affine_lie_morphism_of_torsion_fixed.2.1))) (dependent_mul scaled_different_family al)) σ u₁ F m₁⟩
  · have M0 := mul_pos (Nat.pos_of_ne_zero (n := M) (by rintro rfl; exact hp.one_lt.ne' (by simpa using scaled_observable_family))) d0
    have is_compatible_lie_extension := mul_pos M0 (pow_pos hp.pos j)
    refine ⟨fun σ u F m => integral_projection_criterion hp b G dp m ce kl sum_range_double_even_odd o.1 o.2 M0 fun U t => ?_, fun δ ty σ u F m =>
      integral_projection_criterion hp b G dp m ce kl sum_range_double_even_odd ty.1.choose_spec.2.1.1 (fun _ => orthogonal_relation_expansion hp projection_eq_of_bracket_eq_zero b ty) M0 fun U t => ?_⟩
    · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
      exact ⟨_, _, _, _, 1, _, l ⟨U, t⟩, by simp, level_action_intertwines (l _) count_le_succ_height_mul_pi matrix_reduction_of_auxiliary_bounds pc m₁ m is_compatible_lie_extension, (h ⟨U, t⟩ _ j (scaled_observable_family.mul_left dp)).1 σ u₁ F m₁⟩
    · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inr ⟨sp, F⟩)
      obtain ⟨δ₁, t₁, e⟩ := exists_residue_specialization (l ⟨U, t⟩) ty
      exact ⟨_, _, _, _, δ₁, _, l ⟨U, t⟩, e, level_action_intertwines (l _) count_le_succ_height_mul_pi matrix_reduction_of_auxiliary_bounds pc m₁ m is_compatible_lie_extension, (h ⟨U, t⟩ _ j (scaled_observable_family.mul_left dp)).2 δ₁ t₁ σ u₁ F m₁⟩
  · have : π ≠ 0 := by
      rintro rfl
      exact hp.ne_zero (by simpa [Nat.sub_ne_zero_of_lt hp.one_lt] using e)
    rw [div_mul_div_cancel₀ this, div_self ((map_ne_zero σ).2 this)]
  · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
    exact ⟨_, _, _, _, _, l ⟨U, t⟩, level_action_intertwines (l _) count_le_succ_height_mul_pi matrix_reduction_of_auxiliary_bounds pc m₁ m hp.pos, h _ σ u₁ π F m₁ e⟩

end finite_scale_index.ValuationLinearAlgebra.ModularLinearAlgebra
