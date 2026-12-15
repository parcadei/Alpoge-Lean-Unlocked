import P.ExistsBoundedConjugateFields_M35171

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.level_subgroup
open Matrix finite_scale_index.L finite_scale_index.E.comm_ring_condition Module Filter NumberField
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100)
open E (Equ_100 complex_linear_map_of_rational conjugate_orbit_condition analytic_matrix_condition_17)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open finitary_prime_condition (PadicComplexValuation WeightedIrreducibilityBounds)
open polynomial_differentiation_condition_1 (com_124)
open A (recursive_bound_iff_norm_le norm_mul_vec_le_of_norm_le_one integral_automorphism_iff trace_span_of_paired_scalars mem_normalizer_iff_1 mem_fixed_kernel_iff norm_sub_le_of_ultrametric norm_add_le_of_ultrametric)
open B (mem_stabilizer_iff_1 exists_extension_matrix_data)
variable {l : ℕ} [Fact l.Prime] {D : IsHypersurfacePresentation} {𝔱 V : RootCorootAxioms D.n} {N d : ℕ} {z : complex_coordinate_condition D.n ℤ} {f : Polynomial ℤ}

theorem inverse_stabilizes_filtration {A : polynomial_base D.n ℚ_[l]} {W : transform_compatible D.n ℚ_[l]} (u : IsUnit W) (h : W ∈ trace_span_of_paired_scalars A) : W⁻¹ ∈ trace_span_of_paired_scalars A := fun a m => by
  have e : A.map W.mulVecLin = A := Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨b, i, rfl⟩; exact h b i)
    (integral_polynomial_hypothesis.A.finrank_map_mul_vec_of_injective_on fun b _ => eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 u).ne_zero)
  obtain ⟨b, i, rfl⟩ := e.ge m
  rwa [mulVecLin_apply, mulVec_mulVec, (small_range_measure_transfer u).2, one_mulVec]
theorem con_101 (mul_le_small_rpow : number_field_prime_condition) (transcendence_basis_specialization_step : frobenius_intertwining_matrix_criterion) (adjoin_image_eq_top_of_base_change : product_locus_dimension_bound_1) (st : algebraic_ratio_approximation) (graded_domain_degree_bound : differential_estimate_1) (valuation_property_of_number_field : padic_matrix_image_of_inf_condition) {C : D.LevelIndexedCoordinateFamily} {k K : Equ_100} {y} (R : PrimeAnalyticFamily C k y) {U t B e ω}
    (G : BoundedCentralizerWitness D y U t B) (bifiltration_and_deriv_compatibility_of_over : conjugate_orbit_condition D (map_aeval_eq_zero_of_ker_le D U)) (F : padic_presentation_condition D U e) {p p'} {v : Pad_200 p} {v' : Pad_200 p'} {σ σ' : BoundedAnalyticChart k} {E E' x x' w w' h_arg_1795 δ₀ δ' B₁ B₂ z' f' d'}
    (s : v.σ = σ) (s' : v'.σ = σ') (h : frobenius_family_compatibility C y U t v E x w 𝔱 δ₀) (h' : frobenius_family_compatibility C y U t v' E' x' w' h_arg_1795 δ') (T : Adj_100 D 𝔱 B₁ z f d)
    (T' : Adj_100 D h_arg_1795 B₂ z' f' d') (coeff_add_2 : PairedAnticommutationRelations D.L e (exists_unique_adic_variable_lift e 𝔱)) (ca' : PairedAnticommutationRelations D.L e (exists_unique_adic_variable_lift e h_arg_1795)) (eval_product_coeff_relation : exists_unique_adic_variable_lift e h_arg_1795 = exists_unique_adic_variable_lift e (h_arg_1795 ⊓ map_aeval_eq_zero_of_ker_le D U)) {h_arg_540 c₂ : ℕ}
    (exi_145 : D.subalgebra_compatibility (map_aeval_eq_zero_of_ker_le D U) h_arg_540) (ne : l ≠ p) (ne' : l ≠ p') (h_loc_3691 : ¬ l ∣ h_arg_540) (nd : ¬ l ∣ d) (exists_monic_division_degree_bound : l ^ (c₂ + 3) ∣ N) (cn : R.PeriodGrowthBounds N σ' σ)
    (mem_of_iterate_smul_relation : ∀ W, EventuallyRingHom p w W → CanonicalAnticommutationRelations c₂ (translated_coordinate_estimate l (map_aeval_eq_zero_of_ker_le D U)) ((translated_coordinate_estimate l 𝔱).map W.mulVecLin) (R.ϱ l σ)) (lv : Ari_100 p (3 * N)) (polynomial_model_element : Ari_100 p' (3 * N))
    {ν : PadicComplexValuation l} {τ : InvariantTensorStabilizer} (bounded_polynomial_projection : ν.DirectSumDecomposition τ) (conjugate_field_at : τ ∈ BoundedAnalyticChart K) (m₀ : tensor_stabilizer_condition_1 D.L e (exists_unique_adic_variable_lift e 𝔱) (exists_unique_adic_variable_lift e 𝔱) τ ω 1) :
    complex_transform_condition D.L e (com_124 (pairing_condition_of_abs_det_le (w (3 * N)).1)) ∧ complex_transform_condition D.L e (com_124 (pairing_condition_of_abs_det_le (w' (3 * N)).1))⁻¹ ∧ ∃ τ ∈ BoundedAnalyticChart K, ∃ g ∈ LieEndomorphismCompatibility D.L e,
      tensor_stabilizer_condition_1 D.L e (exists_unique_adic_variable_lift e 𝔱) (exists_unique_adic_variable_lift e h_arg_1795) τ ω ((com_124 (pairing_condition_of_abs_det_le (w' (3 * N)).1))⁻¹ * g * com_124 (pairing_condition_of_abs_det_le (w (3 * N)).1)) := by
  obtain ⟨s1, -, mul_vec_eq_zero_of_det_ne_zero⟩ := st D U y G.eventually_common_zero_condition.1.1
  obtain ⟨-, -, cm, -⟩ := mul_vec_eq_zero_of_det_ne_zero e F
  have h_loc_14838 : l ^ 2 ∣ 3 * N := ((pow_dvd_pow _ (by omega)).trans exists_monic_division_degree_bound).mul_left _
  obtain ⟨W, tez_100, twm_100, analytic_tensor_entry, -, h_le_6298⟩ := exists_column_choice_for_det_product transcendence_basis_specialization_step st adjoin_image_eq_top_of_base_change R G bifiltration_and_deriv_compatibility_of_over F s h ne ν.κ
  obtain ⟨W', -, v2, v3, le_mul_pow_succ_of_div_le, integer_height_one_prime⟩ := exists_column_choice_for_det_product transcendence_basis_specialization_step st adjoin_image_eq_top_of_base_change R G bifiltration_and_deriv_compatibility_of_over F s' h' ne' ν.κ
  obtain ⟨π, hπ⟩ := weighted_derivative_sequence s1.1.2.1 exi_145 h_loc_3691
  have coefficient_hom := small_range_measure_transfer twm_100.1.1.1
  have bounded_projection_weight : ∀ a, W *ᵥ W⁻¹ *ᵥ a = a ∧ W⁻¹ *ᵥ W *ᵥ a = a := fun a => by simp only [mulVec_mulVec, coefficient_hom, one_mulVec, and_self]
  have h_loc_5492 := inverse_stabilizes_filtration twm_100.1.1.1 analytic_tensor_entry
  have exists_simultaneous_valuation_decomposition := twm_100.exi_104.mul v2
  obtain ⟨g, g1, g2⟩ := valuation_property_of_number_field _ D.L _ ⟨_, D.mem⟩ _ π _ ((translated_coordinate_estimate _ (h_arg_1795 ⊓ map_aeval_eq_zero_of_ker_le D U)).map (W⁻¹ * W').mulVecLin) (W⁻¹ * R.ϱ _ σ * W) (W⁻¹ * R.ϱ _ σ' * W)
    c₂ (local_condition_of_not_dvd T nd) hπ
    (lift_mem_spanning_field ((sup_chart_eq_and_ad_mem st G h).2 _ ((T.ker _).1.2 (ad_mul_vec_self_1 _)))) (fun a m => by
      obtain ⟨_, ⟨i, b, j, rfl⟩, q⟩ := mem_of_iterate_smul_relation W tez_100 _ (analytic_tensor_entry a m)
      refine ⟨b, ⟨(bounded_projection_weight b).2 ▸ h_loc_5492 _ i, (kernel_generators_eq T).ge j⟩, ((bounded_projection_weight (a - b)).2 ▸ norm_mul_vec_le_of_norm_le_one (norm_and_inv_norm_le_one twm_100.1).2 _).trans ?_⟩
      rw [mulVec_sub]
      refine q.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (norm_mul_vec_le_of_norm_le_one (norm_and_inv_norm_le_one twm_100.1).1 _)) (by positivity))
      rw [mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec, (bounded_projection_weight _).1])
    ((recursive_bound_iff_norm_le (by positivity)).2 (by
      rw [← sub_mul, ← mul_sub]
      exact (galois_valuation_estimate (norm_and_inv_norm_le_one twm_100.1).1 _).trans ((padic_value_prime_zpow (norm_and_inv_norm_le_one twm_100.1).2 _).trans (((recursive_bound_iff_norm_le (norm_nonneg _)).1 (integral_polynomial_hypothesis.B.period_growth_symm cn _)).trans (padic_norm_le_of_pow_dvd exists_monic_division_degree_bound)))))
    (Submodule.map_le_iff_le_comap.2 (standard_parameter_product_le fun b m => mul_mem h_loc_5492 v3 _ (coordinate_lift_mem_extension m.2))) (by
      rintro _ ⟨a, m, rfl⟩
      refine ⟨standard_parameter_product_le (S := LinearMap.eqLocus ((W⁻¹ * R.ϱ l σ' * W).mulVecLin ∘ₗ (W⁻¹ * W').mulVecLin) (W⁻¹ * W').mulVecLin) (fun b m => ?_) m, ?_⟩
      · simp only [LinearMap.mem_eqLocus, LinearMap.comp_apply, mulVecLin_apply, ← mulVec_mulVec, (bounded_projection_weight _).1, le_mul_pow_succ_of_div_le b m.1]
      · rintro _ ⟨b, j, rfl⟩
        refine (SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion exists_simultaneous_valuation_decomposition.1.1.2 a b).symm.trans ((congrArg _ ?_).trans (mulVec_zero _))
        refine standard_parameter_product_le (S := exists_bounded_integer_kernel_generators D.L a) (fun b j => mem_fixed_kernel_iff.2 ?_) j
        rw [ad_mul_vec_eq_neg_swap, mem_fixed_kernel_iff.1 (standard_parameter_product_le (S := exists_bounded_integer_kernel_generators D.L (coordinate_lift_mul_vec b)) (fun a m => mem_fixed_kernel_iff.2 ?_) m), neg_zero]
        obtain ⟨-, _, _, _, _, _, -, i, -⟩ := h'
        rw [canonical_height_comparison, coordinate_lift_mul_vec_comm, (i.tor.2.1 a).1 m.1 b j.1]; exact funext fun _ => Rat.cast_zero) (by
      rw [A.finrank_map_mul_vec_of_injective_on fun b _ j => eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 exists_simultaneous_valuation_decomposition.1.1.1).ne_zero j, finrank_padic_extension, kernel_generators_eq T]
      refine (Submodule.finrank_mono (s := translated_coordinate_estimate l (map_aeval_eq_zero_of_ker_le D U) ⊓ translated_coordinate_estimate l 𝔱) (t := translated_coordinate_estimate l (𝔱 ⊓ map_aeval_eq_zero_of_ker_le D U)) fun a m => mem_padic_extension_iff_linear_tests.2 fun φ => ⟨mem_padic_extension_iff_linear_tests.1 m.2 φ, mem_padic_extension_iff_linear_tests.1 m.1 φ⟩).trans ?_
      have i := Submodule.finrank_sup_add_finrank_inf_eq 𝔱 (map_aeval_eq_zero_of_ker_le D U)
      have j := Submodule.finrank_sup_add_finrank_inf_eq h_arg_1795 (map_aeval_eq_zero_of_ker_le D U)
      rw [(sup_chart_eq_and_ad_mem st G h).1, graded_domain_degree_bound D _ _ _ _ _ _ _ _ _ _ T T'] at i
      rw [(sup_chart_eq_and_ad_mem st G h').1] at j
      rw [finrank_padic_extension]; omega)
  have gg : PairedRepresentationBounds D.L ν.κ e g := paired_bounds_of_ad_mem g1 (standard_parameter_product_le (S := (exists_field_of_contains_special_linear ν.κ e).toSubmodule.comap (matrix_to_derivation_polynomial D.L _)) fun b m => by
    show Commute (ν.κ.mapMatrix (ad D.L _ (coordinate_lift_mul_vec b))) e
    rw [map_matrix_ad]
    refine cm _ (mem_normalizer_iff_1.2 fun _ m' => (Submodule.span_le (p := (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U)).comap (ad D.L ℂ (ν.κ ∘ coordinate_lift_mul_vec b)).mulVecLin)).2 ?_ m')
    rintro _ ⟨a, i, rfl⟩
    show ad D.L ℂ (ν.κ ∘ coordinate_lift_mul_vec b) *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a) ∈ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U)
    rw [← triple_iterate_le_of_ack_bound (κ := ν.κ), ← map_ad_mul_vec_2]
    exact comp_mem_extended_subspace (hπ.2.2.2.2 _ (coordinate_lift_mem_extension m) _ (coordinate_lift_mem_extension i)))
  obtain ⟨x1, deformed_anticommutator⟩ := h_le_6298 _ lv
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ := integer_height_one_prime _ polynomial_model_element
  rw [← integral_polynomial_hypothesis.B.complex_linear_map_eq_complexification ν.κ, ← integral_polynomial_hypothesis.B.complex_linear_map_eq_complexification ν.κ]
  refine ⟨x1.padic_series_coeff, complex_transform_inv mixed_anticommutator_eq_scaled_delta.padic_series_coeff, τ, conjugate_field_at, _, mul_mem (mul_mem
    (mixed_anticommutator_eq_scaled_delta.split_frame_polynomial_bound mul_le_small_rpow v2 (norm_sub_rev W' _ ▸ y2 h_loc_14838)) (twm_100.split_frame_polynomial_bound mul_le_small_rpow x1 (deformed_anticommutator h_loc_14838))) ((x1.mul gg).split_frame_polynomial_bound mul_le_small_rpow x1 (by
      rw [← mul_sub_one]; exact (padic_value_prime_zpow (matrix_transform_complexity _) _).trans (A.padic_norm_sub_one_le g1))), ?_⟩
  convert paired_bounds_of_padic_decomposition bounded_polynomial_projection coeff_add_2 ca' padic_series_coeff_one m₀ (exists_simultaneous_valuation_decomposition.exi_104.mul gg) (eval_product_coeff_relation ▸ adic_lift_le_of_generators fun b m => ?_) using 1
  · rw [← map_weighted_eval_sum_iff mixed_anticommutator_eq_scaled_delta.1.1.1, mul_one, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 twm_100.1.1.1)]
    simp only [← Matrix.map_mul, mul_assoc, (small_range_measure_transfer x1.1.1.1).2, mul_one, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 x1.1.1.1),
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 mixed_anticommutator_eq_scaled_delta.1.1.1)]
  · obtain ⟨a, i, j⟩ := g2.ge ⟨_, coordinate_lift_mem_extension m, rfl⟩
    refine ⟨e *ᵥ (ν.κ ∘ a), ⟨_, comp_mem_extended_subspace ((kernel_generators_eq T).le i.2), rfl⟩, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, (exists_simultaneous_valuation_decomposition.exi_104.mul gg).padic_series_coeff.2.1, ← mulVec_mulVec, ← map_padic_mul_vec, ← mulVec_mulVec, show g *ᵥ a = _ from j,
      mulVecLin_apply, mulVec_mulVec, (small_range_measure_transfer exists_simultaneous_valuation_decomposition.1.1.1).2, one_mulVec, triple_iterate_le_of_ack_bound]
end finite_scale_index.integral_polynomial_hypothesis.level_subgroup
