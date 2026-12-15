import P.PadicComplexValuationPartialDeriv_M68534
import P.VanishingOfBaseFieldVanishing_M14600
import P.TendstoOfFlatValuationTransfer_M72224

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.level_subgroup.N
open Matrix finite_scale_index.L finite_scale_index.E.comm_ring_condition Module Filter
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100)
open E (Equ_100 complex_linear_map_of_rational conjugate_orbit_condition)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open finitary_prime_condition (PadicComplexValuation WeightedIrreducibilityBounds)
open polynomial_differentiation_condition_1 (com_124)
open A (recursive_bound_iff_norm_le norm_mul_vec_le_of_norm_le_one integral_automorphism_iff trace_span_of_paired_scalars mem_normalizer_iff_1 norm_sub_le_of_ultrametric norm_add_le_of_ultrametric)
variable {n l p : ℕ} [Fact l.Prime] {L : IntegralLieBracket n} {κ : ℚ_[l] →+* ℂ} {e g₀ ω : transform_compatible n ℂ} {g g' W : transform_compatible n ℚ_[l]} {U : RootCorootAxioms n}
  {a b : complex_coordinate_condition n ℚ_[l]} {𝔰 h_arg_5356 h_arg_9319 : polynomial_base n ℂ}
variable {D : IsHypersurfacePresentation} {𝔱 V : RootCorootAxioms D.n} {N d E : ℕ} {z t : complex_coordinate_condition D.n ℤ} {f : Polynomial ℤ} {C : D.LevelIndexedCoordinateFamily} {k : Equ_100} {y x : complex_coordinate_condition D.n ℝ}
variable {v : Pad_200 p} {w : ℕ → matrix_transformation_group D.n} {δ₀ : transform_compatible D.n ℚ} {e : transform_compatible D.n ℂ}
theorem tor (ta : root_coroot_compatibility_3) (D : IsHypersurfacePresentation) : ∃ c, ∀ {C : D.LevelIndexedCoordinateFamily} {y V t p} {v : Pad_200 p} {E x w 𝔱 δ₀}, frobenius_family_compatibility C y V t v E x w 𝔱 δ₀ →
    𝔱 ≤ map_aeval_eq_zero_of_ker_le D V ⊔ D.exists_common_valuation_denominator V ∧ ∃ N z f d, N ≤ (E + 2) ^ c ∧ Adj_100 D 𝔱 N z f d := (ta D).imp fun c h _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, k, s⟩ =>
  let ⟨N, p, q⟩ := k.reg.2
  let ⟨z, f, d, u⟩ := h _ _ _ N k.tor.1 (Submodule.ext fun b => mem_matrix_centralizer_iff.trans (k.tor.2.1 b).symm) k.reg.1 q k.tor.2.2
  ⟨s.2.1.trans (sup_le_sup_left inf_le_left _), _, z, f, d, Nat.pow_le_pow_left (by omega) _, u⟩
theorem exists_column_choice_for_det_product (transcendence_basis_specialization_step : frobenius_intertwining_matrix_criterion) (st : algebraic_ratio_approximation) (adjoin_image_eq_top_of_base_change : product_locus_dimension_bound_1) (R : PrimeAnalyticFamily C k y) {σ : BoundedAnalyticChart k} (G : BoundedCentralizerWitness D y V t N) (bifiltration_and_deriv_compatibility_of_over : conjugate_orbit_condition D (map_aeval_eq_zero_of_ker_le D V)) (F : padic_presentation_condition D V e)
    (s : v.σ = σ) (h : frobenius_family_compatibility C y V t v E x w 𝔱 δ₀) (ne : l ≠ p) (κ : ℚ_[l] →+* ℂ) : ∃ W, EventuallyRingHom p w W ∧ PairedRepresentationBounds D.L κ e W ∧
      W ∈ trace_span_of_paired_scalars (translated_coordinate_estimate l (map_aeval_eq_zero_of_ker_le D V)) ∧ (∀ a ∈ 𝔱, R.ϱ l σ *ᵥ W *ᵥ coordinate_lift_mul_vec a = W *ᵥ coordinate_lift_mul_vec a) ∧ ∀ M, Ari_100 p M → PairedRepresentationBounds D.L κ e (complex_linear_map_of_rational (pairing_condition_of_abs_det_le (w M).1)) ∧
        (l ^ 2 ∣ M → ‖W - complex_linear_map_of_rational (pairing_condition_of_abs_det_le (w M).1)‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) := by
  obtain ⟨projection_eq_of_bracket_eq_zero, r₀, γ, c, e', δ, m, k, u⟩ := h
  obtain ⟨W, tez_100, twm_100, -, -, analytic_tensor_entry⟩ := transcendence_basis_specialization_step D C _ y R σ p v r₀ γ c E e' x w 𝔱 δ₀ δ projection_eq_of_bracket_eq_zero (s ▸ m) k l ne
  have hm := fun M q => ((canonical_heights D 3).2 _ (((canonical_heights D 3).1 _).1 (k.cyclotomic_exponents_compatible M q).1).1).2.2.1
  have h1 : ∀ M, Ari_100 p M → ∀ a ∈ map_aeval_eq_zero_of_ker_le D V, pairing_condition_of_abs_det_le (w M).1 *ᵥ a ∈ map_aeval_eq_zero_of_ker_le D V := fun M q => by
    rw [← ((adjoin_image_eq_top_of_base_change D).choose_spec y V t N G bifiltration_and_deriv_compatibility_of_over).2.2.1]
    refine (Submodule.span_le (p := (D.aev_100 _).comap (pairing_condition_of_abs_det_le (w M).1).mulVecLin)).2 ?_
    rintro _ ⟨a, i, b, j, rfl⟩
    exact Submodule.subset_span ⟨_, (u.2.2.1 M q).2 a i, _, (u.2.2.1 M q).2 b j, SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (hm M q) a b⟩
  have h2 : ∀ M, Ari_100 p M → PairedRepresentationBounds D.L κ e (complex_linear_map_of_rational (pairing_condition_of_abs_det_le (w M).1)) := fun M q => ⟨integral_automorphism_iff.2 ⟨parabolic_automorphism_map (Rat.castHom ℚ_[l]) (hm M q), matrix_transform_complexity _, _,
    (map_mul (intermediate_field_of_polynomial_hypotheses ℚ_[l]) _ _).symm.trans ((congrArg _ (lift_mul_inv_and_inv_mul (w M)).1).trans (map_one _)), matrix_transform_complexity _⟩, show Commute (Matrix.map _ κ) e by
      rw [B.complex_linear_map_eq_complexification]; exact ((st D V y G.eventually_common_zero_condition.1.1).2.2 e F).2.2.2.2.2 _ (k.cyclotomic_exponents_compatible M q).1 (h1 M q)⟩
  exact ⟨W, tez_100, ⟨twm_100, mem_of_rational_bound tez_100 v.hp.1 projection_eq_of_bracket_eq_zero ne _ fun M q => (h2 M q).2⟩, mem_of_rational_bound tez_100 v.hp.1 projection_eq_of_bracket_eq_zero ne _ fun M q => rational_map_mem_trace_span (h1 M q), analytic_tensor_entry,
    fun M q => ⟨h2 M q, fun d => ((recursive_bound_iff_norm_le (norm_nonneg _)).1 (tez_100 M q)).trans (padic_norm_le_of_pow_dvd d)⟩⟩
end finite_scale_index.integral_polynomial_hypothesis.level_subgroup.N
namespace finite_scale_index.integral_polynomial_hypothesis.level_subgroup.N
open Matrix finite_scale_index.L finite_scale_index.E.comm_ring_condition Module Filter NumberField
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100)
open E (Equ_100 complex_linear_map_of_rational conjugate_orbit_condition analytic_matrix_condition_17)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open finitary_prime_condition (PadicComplexValuation WeightedIrreducibilityBounds)
open polynomial_differentiation_condition_1 (com_124)
open A (recursive_bound_iff_norm_le norm_mul_vec_le_of_norm_le_one integral_automorphism_iff trace_span_of_paired_scalars mem_normalizer_iff_1 mem_fixed_kernel_iff norm_sub_le_of_ultrametric norm_add_le_of_ultrametric)
open B (mem_stabilizer_iff_1 exists_extension_matrix_data)
variable {l : ℕ} [Fact l.Prime] {D : IsHypersurfacePresentation} {𝔱 V : RootCorootAxioms D.n} {N d : ℕ} {z : complex_coordinate_condition D.n ℤ} {f : Polynomial ℤ}
theorem sup_chart_eq_and_ad_mem {C : D.LevelIndexedCoordinateFamily} {y t p} {v : Pad_200 p} {E x w δ₀} (st : algebraic_ratio_approximation) (G : BoundedCentralizerWitness D y V t N) (h : frobenius_family_compatibility C y V t v E x w 𝔱 δ₀) :
    𝔱 ⊔ map_aeval_eq_zero_of_ker_le D V = map_aeval_eq_zero_of_ker_le D V ⊔ scaled_matrix_product_expansion D V t ∧ ∀ a ∈ 𝔱, ∀ b ∈ map_aeval_eq_zero_of_ker_le D V, ad D.L ℚ a *ᵥ b ∈ map_aeval_eq_zero_of_ker_le D V := by
  obtain ⟨-, _, _, _, _, _, -, k, u⟩ := h
  obtain ⟨s1, s2, -⟩ := st D V y G.eventually_common_zero_condition.1.1
  refine ⟨le_antisymm (sup_le u.2.1 le_sup_left) (sup_le le_sup_right (le_sup_of_le_left fun c m => (k.tor.2.1 c).2 fun a i => ?_)),
    fun a i b j => ?_⟩ <;> obtain ⟨s, p, c', q, rfl⟩ := Submodule.mem_sup.1 (u.2.1 i) <;> rw [ad_add_3, add_mulVec]
  · rw [mem_matrix_centralizer_iff.1 (s2.ge m.1) s p, G.block_perturbation_estimate.2.2 c' q c m.2, add_zero]
  · rw [ad_mul_vec_eq_neg_swap c', mem_matrix_centralizer_iff.1 (s2.ge q.1) b j, neg_zero, add_zero]; exact s1.1.2.1 s p b j

end finite_scale_index.integral_polynomial_hypothesis.level_subgroup.N
namespace finite_scale_index.integral_polynomial_hypothesis.level_subgroup.N
open Matrix finite_scale_index.L finite_scale_index.E.comm_ring_condition Module Filter NumberField
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100)
open E (Equ_100 complex_linear_map_of_rational conjugate_orbit_condition analytic_matrix_condition_17)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open finitary_prime_condition (PadicComplexValuation WeightedIrreducibilityBounds)
open polynomial_differentiation_condition_1 (com_124)
open A (recursive_bound_iff_norm_le norm_mul_vec_le_of_norm_le_one integral_automorphism_iff trace_span_of_paired_scalars mem_normalizer_iff_1 mem_fixed_kernel_iff norm_sub_le_of_ultrametric norm_add_le_of_ultrametric)
open B (mem_stabilizer_iff_1 exists_extension_matrix_data)
variable {l : ℕ} [Fact l.Prime] {D : IsHypersurfacePresentation} {𝔱 V : RootCorootAxioms D.n} {N d : ℕ} {z : complex_coordinate_condition D.n ℤ} {f : Polynomial ℤ}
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
end finite_scale_index.integral_polynomial_hypothesis.level_subgroup.N
namespace finite_scale_index.integral_polynomial_hypothesis.level_subgroup.N
open Matrix finite_scale_index.L finite_scale_index.E.comm_ring_condition Module Filter NumberField
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100)
open E (Equ_100 complex_linear_map_of_rational conjugate_orbit_condition analytic_matrix_condition_17)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open finitary_prime_condition (PadicComplexValuation WeightedIrreducibilityBounds)
open polynomial_differentiation_condition_1 (com_124)
open A (recursive_bound_iff_norm_le norm_mul_vec_le_of_norm_le_one integral_automorphism_iff trace_span_of_paired_scalars mem_normalizer_iff_1 mem_fixed_kernel_iff norm_sub_le_of_ultrametric norm_add_le_of_ultrametric)
open B (mem_stabilizer_iff_1 exists_extension_matrix_data)
variable {n l : ℕ} [Fact l.Prime] {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {k : Equ_100} {y : complex_coordinate_condition D.n ℝ} {R : PrimeAnalyticFamily C k y} {σ : BoundedAnalyticChart k}
variable (R) in
def chart_arithmetic_condition (U : RootCorootAxioms D.n) (t : complex_coordinate_condition D.n ℤ) (e : transform_compatible D.n ℂ) (K : Equ_100) (𝔰 : polynomial_base D.n ℂ) (N : ℕ) (s : BoundedAnalyticChart k) (ω : transform_compatible D.n ℂ) : Prop :=
  ∀ p (v : Pad_200 p) (σ : BoundedAnalyticChart k) E x w 𝔱 δ₀ M, v.σ = σ → s⁻¹ * σ ∈ B.K R N → frobenius_family_compatibility C y U t v E x w 𝔱 δ₀ → Ari_100 p M → N ∣ M →
    complex_transform_condition D.L e (com_124 (pairing_condition_of_abs_det_le (w M).1))⁻¹ ∧ ∃ τ ∈ BoundedAnalyticChart K, ∃ g ∈ LieEndomorphismCompatibility D.L e, tensor_stabilizer_condition_1 D.L e 𝔰 (exists_unique_adic_variable_lift e 𝔱) τ ω ((com_124 (pairing_condition_of_abs_det_le (w M).1))⁻¹ * g * 1)
theorem tendsto_of_flat_valuation_transfer (exists_ring_maps_with_nilpotent_images : finite_place_valuation_condition) (ap : polynomial_coefficient_condition_5) (h_arg_4431 : number_field_valuation_condition_11) (mul_le_small_rpow : number_field_prime_condition) (transcendence_basis_specialization_step : frobenius_intertwining_matrix_criterion) (adjoin_image_eq_top_of_base_change : product_locus_dimension_bound_1) (st : algebraic_ratio_approximation) (ta : root_coroot_compatibility_3) (sl : tagged_matrix_inverse_separation_condition) {U t B₀ e 𝔰 ω} {K K' : Equ_100}
    (rk : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ U, coordinate_lift_mul_vec x ∈ exists_simple_lie_retract l C k y) (G : BoundedCentralizerWitness D y U t B₀) (bifiltration_and_deriv_compatibility_of_over : conjugate_orbit_condition D (map_aeval_eq_zero_of_ker_le D U)) (F : padic_presentation_condition D U e) (coeff_add_2 : PairedAnticommutationRelations D.L e 𝔰)
    (m : ω ∈ iterated_twisted_derivation D.L e 𝔰) (fd : FiniteDimensional ℚ K') (transfer_of_algebraic_independent_images : K ≤ K') (eK : ∀ i j, e i j ∈ K') (extend_matrix_subspace : ∀ ν ∈ sq_le_sum_norm_pow_sq D.L e 𝔰, ∀ i, ν i ∈ K') {r : ℕ}
    (lie_representation_of_not_dvd : 0 < r) : ∃ l, l.Prime ∧ ¬ l ∣ r ∧ ∀ G₀ : Subgroup (BoundedAnalyticChart k), G₀.index ≠ 0 → ∃ j, ∃ s ∈ G₀, chart_arithmetic_condition R U t e K 𝔰 (l ^ j) s ω := by
  obtain ⟨cont_diff_at_smul_fderiv_apply, -, -, sc, weierstrass_invariants_and_torsion_mem, -⟩ := (st D U y G.eventually_common_zero_condition.1.1).2.2 e F
  obtain ⟨l, _, ν, τ, a₀, h_arg_5356, mul_mem_both, norm_le_of_mul_right_le, bounded_polynomial_projection, m₀, z₀, g₀, i₀, t₀⟩ := (exists_ring_maps_with_nilpotent_images D.n).choose_spec D.L e 𝔰 (killing_det_ne_zero D.mem) cont_diff_at_smul_fderiv_apply coeff_add_2 ω m K' r fd lie_representation_of_not_dvd eK extend_matrix_subspace
  obtain ⟨a, nonarchimedean_sum_le_one_mul, m₁, z₁⟩ : ∃ a : complex_coordinate_condition D.n ℚ_[l], ‖a‖ ≤ 1 ∧ ν.κ ∘ a ∈ h_arg_5356 ∧ ∀ b, e *ᵥ b = b → ad D.L ℂ (ν.κ ∘ a) *ᵥ b = 0 → b ∈ h_arg_5356 := by
    obtain ⟨j, hj⟩ := (aeval_map_subring (l := l) ‖a₀‖ one_pos).exists
    refine ⟨(l : ℚ_[l]) ^ j • a₀, by rw [norm_smul, norm_pow]; exact hj.le, embedding_comp_smul (κ := ν.κ) _ a₀ ▸ h_arg_5356.smul_mem _ m₀, fun b p q => z₀ b p ?_⟩
    rw [embedding_comp_smul, ad_smul_of_comm_ring, smul_mulVec] at q
    exact (smul_eq_zero.1 q).resolve_left ((map_ne_zero _).2 (pow_ne_zero _ analytic_at_of_local_condition))
  choose e' he using fun i j => norm_le_of_mul_right_le _ (eK i j)
  obtain rfl : e = (of e').map ν.κ := Matrix.ext fun i j => (he i j).symm
  generalize of e' = π at *
  obtain ⟨V, mem_range_iff_mul_vec_eq⟩ : ∃ V : polynomial_base D.n ℚ_[l], ∀ b, b ∈ V ↔ π.map ν.κ *ᵥ (ν.κ ∘ b) = ν.κ ∘ b := ⟨LinearMap.eqLocus π.mulVecLin .id, fun b => by
    rw [← map_padic_mul_vec]; exact ν.κ.injective.comp_left.eq_iff.symm⟩
  have coordinate_condition_comp : ∀ b, π *ᵥ b ∈ V := fun b => by rw [mem_range_iff_mul_vec_eq, map_padic_mul_vec, mulVec_mulVec, cont_diff_at_smul_fderiv_apply.1]
  have sV : Lie.Sub D.L V := fun a p b q => by
    rw [mem_range_iff_mul_vec_eq, Lie.exists_integral_commutator_expansion, map_ad_mul_vec_2, mulVec_mulVec, ← cont_diff_at_smul_fderiv_apply.2.2.1 _ ((mem_range_iff_mul_vec_eq a).1 p), ← mulVec_mulVec, (mem_range_iff_mul_vec_eq b).1 q]
  have A₀ := complex_transform_of_lie_endomorphism i₀
  obtain ⟨s₀, p₀, e₀⟩ := t₀.1.ge m₁
  have weighted_basis_element : a ∈ V := by rw [mem_range_iff_mul_vec_eq, ← e₀]; exact transform_preserves_fixed_vector A₀ ((coeff_add_2.1 _).1 p₀).1
  have h_mem_1524 : ∀ b ∈ V ⊓ exists_bounded_integer_kernel_generators D.L a, ν.κ ∘ b ∈ h_arg_5356 := fun b q => z₁ _ ((mem_range_iff_mul_vec_eq b).1 q.1) ((map_ad_mul_vec_2 _ _).symm.trans (com_109.2 q.2))
  obtain ⟨β, evr_100, hβ⟩ := exists_approx_of_decomposition_invariant (sV a weighted_basis_element) fun x p q => by
    have i := complex_transform_inv A₀
    have j : g₀⁻¹ *ᵥ (ν.κ ∘ a) = s₀ := by rw [← e₀, mulVecLin_apply, mulVec_mulVec, (small_range_measure_transfer A₀.1).2, one_mulVec]
    have u : ∀ x ∈ V, (ad D.L ℂ s₀ * π.map ν.κ) *ᵥ g₀⁻¹ *ᵥ (ν.κ ∘ x) = g₀⁻¹ *ᵥ (ν.κ ∘ (ad D.L ℚ_[l] a *ᵥ x)) := fun x p => by
      rw [← mulVec_mulVec, transform_preserves_fixed_vector i ((mem_range_iff_mul_vec_eq x).1 p), map_ad_mul_vec_2, map_ad_mul_vec_of_fixed i ((mem_range_iff_mul_vec_eq a).1 weighted_basis_element) ((mem_range_iff_mul_vec_eq x).1 p), j]
    have := mul_vec_eq_zero_of_square (coeff_add_2.2 s₀ p₀) (x := g₀⁻¹ *ᵥ (ν.κ ∘ x)) (by rw [u x p, u (ad D.L ℚ_[l] a *ᵥ x) (sV a weighted_basis_element x p), com_109.2 q, mulVec_zero])
    exact com_109.1 (eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 i.1).ne_zero ((u x p).symm.trans this))
  obtain ⟨x₀, homogeneous_relation_matrix, ex⟩ : a ∈ (Submodule.span ℚ_[l] {a | ∃ g, RationalMatrixFamilyBounds D.L (R.ϱ l g) a}).map π.mulVecLin := by
    letI := ν.κ.toAlgebra
    refine E7.mem_of_base_change_mem_span (B := ℂ) (adic_lift_le_of_generators (U := U) (fun b q => ?_) (weierstrass_invariants_and_torsion_mem.ge ⟨_, (mem_range_iff_mul_vec_eq a).1 weighted_basis_element⟩))
    rw [← triple_iterate_le_of_ack_bound (κ := ν.κ)]
    refine (Submodule.mem_comap (f := (π.map ν.κ).mulVecLin)).1 (comp_mem_of_mem_span _ ?_ (rk l b q))
    rintro _ ⟨o, p, u, g, c, ⟨ρ, f, mk⟩, lm, h_loc_2805, rfl⟩
    obtain ⟨z, hz⟩ := sc o p
    rw [Submodule.mem_comap, mulVecLin_apply, map_padic_mul_vec, B.complex_linear_map_eq_complexification, mulVec_mulVec, hz, smul_mulVec, ← map_padic_mul_vec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨c, Submodule.subset_span ⟨⟨ρ, mem_stabilizer_iff_1.2 f⟩,
      padic_limit_eq_of_congruent (R := R) (σ := ⟨ρ, mem_stabilizer_iff_1.2 f⟩) mk lm ▸ h_loc_2805⟩, rfl⟩, rfl⟩)
  refine ⟨l, Fact.out, mul_mem_both, fun G₀ reindex_sigma_of_admissible => ?_⟩
  have := tendsto_inv_pow_at_top_zero (l := l)
  obtain ⟨s, ms, δ, d0, hs⟩ := ap _ D.L l ⟨_, D.mem⟩ _ (R.ϱ l) G₀ (B.mem_level_three_of_related R l) reindex_sigma_of_admissible x₀ homogeneous_relation_matrix (‖(l : ℚ_[l])‖ ^ 3 / (β ^ 4 * (‖π‖ + 1))) (by positivity)
  obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := ((aeval_map_subring (l := l) 1 d0).and (eventually_ge_atTop 2)).exists
  refine ⟨j, s, ms, fun p v σ E x w 𝔱 δ₀ M sum_mul_map_sub_sum cn h lv matrix_directional_derivative => ?_⟩
  obtain ⟨W, -, twm_100, -, invariant_period_coefficient, h_le_6298⟩ := exists_column_choice_for_det_product transcendence_basis_specialization_step st adjoin_image_eq_top_of_base_change R G bifiltration_and_deriv_compatibility_of_over F sum_mul_map_sub_sum h (fun q : l = p => (Fact.out : l.Prime).ne_one ((Nat.coprime_self l).1
    (Nat.Coprime.coprime_dvd_left ((dvd_pow_self l (by omega)).trans matrix_directional_derivative) (q ▸ lv.2.2)))) ν.κ
  obtain ⟨le, _, z, f, d, -, T⟩ := (tor ta D).choose_spec h
  obtain ⟨-, ca', -⟩ := sl D U y _ 𝔱 _ z f d G.eventually_common_zero_condition.1.1 F T le
  obtain ⟨a', c, h_loc_2805, c0, h_arg_3015⟩ := hs _ (B.mem_level_three_of_related R l σ) fun i i' => ((B.period_growth_iff_inv_mul_mem.2 cn l i i').trans (padic_norm_le_of_pow_dvd dvd_rfl)).trans (by linarith)
  obtain ⟨g, g1, g2⟩ := h_arg_4431 _ D.L l ⟨_, D.mem⟩ V β a weighted_basis_element _ (coordinate_condition_comp a') sV evr_100 nonarchimedean_sum_le_one_mul (fun b q b' q' => com_109.1 (by
    obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := t₀.1.ge (h_mem_1524 b q)
    obtain ⟨u', triple_sub_one_mul_eq_zero, u4⟩ := t₀.1.ge (h_mem_1524 b' q')
    refine (map_ad_mul_vec_2 (κ := ν.κ) _ _).trans ?_
    rw [← mem_subfield_of_algebraic_sequence, ← u4]
    exact (map_ad_mul_vec_of_fixed A₀ ((coeff_add_2.1 _).1 u1).1 ((coeff_add_2.1 _).1 triple_sub_one_mul_eq_zero).1).symm.trans (by rw [((coeff_add_2.1 _).1 triple_sub_one_mul_eq_zero).2 _ u1, mulVec_zero]))) hβ (by
    rw [← ex, mulVecLin_apply, ← mulVec_sub]
    rw [lt_div_iff₀ (by positivity)] at h_arg_3015
    nlinarith [mul_le_mul_of_nonneg_left (A.padic_norm_mul_vec_le π (a' - x₀)) (by positivity : 0 ≤ β ^ 4), mul_nonneg (norm_nonneg (a' - x₀))
      (by positivity : 0 ≤ β ^ 4)])
  have exists_uniform_exponent_for_matrix_coefficients := fun g (g1 : padic_matrix_condition D.L V g) => paired_bounds_of_ad_mem (κ := ν.κ) g1 fun b q => show Commute (ν.κ.mapMatrix _) _ from
    map_matrix_ad ν.κ b ▸ cont_diff_at_smul_fderiv_apply.2.2.1 _ ((mem_range_iff_mul_vec_eq b).1 q)
  obtain ⟨x1, deformed_anticommutator⟩ := h_le_6298 M lv
  have coefficient_hom := small_range_measure_transfer twm_100.1.1.1
  rw [← B.complex_linear_map_eq_complexification ν.κ]
  refine ⟨complex_transform_inv x1.padic_series_coeff, τ, mem_stabilizer_iff_1.2 fun b q => let ⟨c, u⟩ := norm_le_of_mul_right_le b (transfer_of_algebraic_independent_images q); u ▸ bounded_polynomial_projection c, _, mul_mem (mul_mem (x1.split_frame_polynomial_bound mul_le_small_rpow twm_100 (norm_sub_rev W _ ▸
    deformed_anticommutator ((pow_dvd_pow _ deriv_eq_sub_base_value).trans matrix_directional_derivative))) ((exists_uniform_exponent_for_matrix_coefficients g g1).split_frame_polynomial_bound mul_le_small_rpow (exists_uniform_exponent_for_matrix_coefficients 1 A.padic_matrix_one) (A.padic_norm_sub_one_le g1))) i₀, ?_⟩
  convert paired_bounds_of_padic_decomposition bounded_polynomial_projection coeff_add_2 ca' A₀ t₀ (twm_100.exi_104.mul (exists_uniform_exponent_for_matrix_coefficients g g1)) (adic_lift_le_of_generators fun b q => ?_) using 1
  · rw [← map_weighted_eval_sum_iff x1.1.1.1, mul_one, inv_one, mul_one, ← mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, ← mul_assoc, ← mul_assoc,
      (small_range_measure_transfer x1.1.1.1).2, one_mul]
  obtain ⟨a'', rfl⟩ : ∃ b, a' = W *ᵥ b := ⟨W⁻¹ *ᵥ a', by rw [mulVec_mulVec, coefficient_hom.1, one_mulVec]⟩
  have u1 : a'' ∈ translated_coordinate_estimate l 𝔱 := (kernel_generators_eq T).le (mem_fixed_kernel_iff.2 (by
    have := ad_eq_zero_of_fixed h_loc_2805 (invariant_period_coefficient _ ((T.ker _).1.2 (ad_mul_vec_self_1 _)))
    rw [ad_smul_of_comm_ring, smul_mulVec, smul_eq_zero_iff_right c0, ← SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion twm_100.1.1.2] at this
    rw [ad_mul_vec_eq_neg_swap, eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 twm_100.1.1.1).ne_zero this, neg_zero]))
  have mem_subfield_of_algebraic_sequence : ∀ b, ν.κ ∘ (π *ᵥ W *ᵥ b) = W.map ν.κ *ᵥ π.map ν.κ *ᵥ (ν.κ ∘ b) := fun b => by
    rw [map_padic_mul_vec, map_padic_mul_vec, mulVec_mulVec, mulVec_mulVec, twm_100.padic_series_coeff.2.1]
  have triple_sub_one_mul_eq_zero := fun b (q : b ∈ translated_coordinate_estimate l 𝔱) => (ca'.1 _).1 ⟨_, comp_mem_extended_subspace (κ := ν.κ) q, rfl⟩
  obtain ⟨c', i, j'⟩ := g2.ge ⟨coordinate_condition_comp (W *ᵥ coordinate_lift_mul_vec b), com_109.1 ((map_ad_mul_vec_2 (κ := ν.κ) _ _).trans (by
    rw [mem_subfield_of_algebraic_sequence, mem_subfield_of_algebraic_sequence]
    exact (map_ad_mul_vec_of_fixed twm_100.padic_series_coeff (triple_sub_one_mul_eq_zero _ u1).1 (triple_sub_one_mul_eq_zero _ (coordinate_lift_mem_extension q)).1).symm.trans ((congrArg _ ((triple_sub_one_mul_eq_zero _ (coordinate_lift_mem_extension q)).2 _ ⟨_, comp_mem_extended_subspace u1, rfl⟩)).trans
      (mulVec_zero _))))⟩
  refine ⟨_, h_mem_1524 c' i, ?_⟩
  rw [mulVecLin_apply, ← map_padic_mul_vec, ← mulVec_mulVec, show g *ᵥ c' = _ from j', map_padic_mul_vec, mem_subfield_of_algebraic_sequence, mulVec_mulVec, map_weighted_eval_sum_iff twm_100.1.1.1, (small_range_measure_transfer twm_100.padic_series_coeff.1).2,
    one_mulVec, triple_iterate_le_of_ack_bound]

theorem even_theta_relation_estimate (exists_ring_maps_with_nilpotent_images : analytic_matrix_condition_17 → finite_place_valuation_condition) (ap : polynomial_coefficient_condition_5) (h_arg_4431 : number_field_valuation_condition_11) (mul_le_small_rpow : number_field_prime_condition) (differentiable_at_jacobian_det : theta_uniformization_of_tensor_stabilizers) (wf : AdmissibleHeightParameters) (transcendence_basis_specialization_step : frobenius_intertwining_matrix_criterion) (adjoin_image_eq_top_of_base_change : product_locus_dimension_bound_1) (st : algebraic_ratio_approximation) (ta : root_coroot_compatibility_3) (sl : tagged_matrix_inverse_separation_condition)
    (S : DerivationEmbeddingInvariance) : subgroup_polynomial_list_bounds_of_valuations S := by
  refine fun ch rk ty D => ⟨0, fun k y R U t B₀ integrable_fderiv_smul G e K G₀ F fd reindex_sigma_of_admissible => ?_⟩
  by_cases h : ∃ p, ∃ v : Pad_200 p, ∃ E x w 𝔱 δ₀, frobenius_family_compatibility (S.C D) y U t v E x w 𝔱 δ₀
  swap
  · exact ⟨1, 1, one_mem _, one_pos, fun p v _ E x w 𝔱 δ₀ _ _ _ q => (h ⟨p, v, E, x, w, 𝔱, δ₀, q⟩).elim⟩
  obtain ⟨_, _, _, _, _, 𝔱, _, h⟩ := h
  obtain ⟨le, _, z, f, d, -, T⟩ := (tor ta D).choose_spec h
  obtain ⟨-, coeff_add_2, -, -, upper_half_plane_twist, sF⟩ := sl D U y e 𝔱 _ z f d G.eventually_common_zero_condition.1.1 F T le
  have cont_diff_at_smul_fderiv_apply := ((st D U y G.eventually_common_zero_condition.1.1).2.2 e F).1
  obtain ⟨⟨Ω, -, def_101, local_orbit_comparison⟩, -⟩ := (wf D.n).choose_spec D.L e _ (killing_det_ne_zero D.mem) cont_diff_at_smul_fderiv_apply coeff_add_2
  haveI := (exists_bounded_conjugate_fields T).1
  have key : ∀ r > 0, ∃ P > 0, P.Coprime r ∧ ∀ G₀ : Subgroup (BoundedAnalyticChart k), G₀.index ≠ 0 → ∃ N j, N ∣ P ^ j ∧ ∃ s ∈ G₀,
      ∀ ω ∈ Ω, chart_arithmetic_condition R U t e K (exists_unique_adic_variable_lift e 𝔱) N s ω := by
    clear local_orbit_comparison
    induction Ω using Finset.cons_induction with
    | empty => exact fun r _ => ⟨1, one_pos, by simp, fun G₀ _ => ⟨1, 0, dvd_rfl, 1, one_mem _, by simp⟩⟩
    | cons ω Ω _ ih =>
      intro r tendsto_inv_pow_at_top_zero
      obtain ⟨l, lp, mul_mem_both, a⟩ := tendsto_of_flat_valuation_transfer (R := R) (exists_ring_maps_with_nilpotent_images ch) ap h_arg_4431 mul_le_small_rpow transcendence_basis_specialization_step adjoin_image_eq_top_of_base_change st ta sl (rk D y k U integrable_fderiv_smul G.eventually_common_zero_condition.1) G (ty D U y G.eventually_common_zero_condition.1).1 F coeff_add_2 (def_101 (Finset.mem_cons_self _ _))
        inferInstance (le_sup_right : K ≤ _ ⊔ K) (fun i j => le_sup_left (b := K) (upper_half_plane_twist i j)) (fun ν m i => le_sup_left (b := K) (sF ν m i)) tendsto_inv_pow_at_top_zero
      obtain ⟨P, P0, cp, b⟩ := ih (fun _ m => def_101 (Finset.mem_cons_of_mem m)) (r * l) (Nat.mul_pos tendsto_inv_pow_at_top_zero lp.pos)
      have entry_condition := Nat.mul_pos lp.pos P0
      refine ⟨l * P, entry_condition, (lp.coprime_iff_not_dvd.2 mul_mem_both).mul_left cp.coprime_mul_right_right, fun G₀ reindex_sigma_of_admissible => ?_⟩
      obtain ⟨j, g, scaled_observable_preserves_invariant_tensors, hg⟩ := a _ (Subgroup.index_inf_ne_zero reindex_sigma_of_admissible (B.congruence_index_ne_zero_and_le R entry_condition).1)
      obtain ⟨N, i, integral_exponent_matrix, s, ms, hs⟩ := b _ (Subgroup.index_inf_ne_zero reindex_sigma_of_admissible (B.congruence_index_ne_zero_and_le R (pow_pos lp.pos j)).1)
      obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 ((cp.coprime_mul_left_right.pow i j).coprime_dvd_left integral_exponent_matrix)
      have p1 := zpow_mem (pow_mem_of_dvd_pow scaled_observable_preserves_invariant_tensors.2 (Nat.pos_of_dvd_of_pos integral_exponent_matrix (pow_pos P0 i)) (integral_exponent_matrix.trans (pow_dvd_pow_of_dvd (dvd_mul_left P l) i))) u
      have p2 := zpow_mem (pow_mem_of_dvd_pow scaled_observable_preserves_invariant_tensors.2 (pow_pos lp.pos j) (pow_dvd_pow_of_dvd (dvd_mul_right l P) j)) v
      have projection_eq_of_bracket_eq_zero : g = (g ^ N) ^ u * (g ^ l ^ j) ^ v := by
        rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add, mul_comm _ u, mul_comm _ v, e, zpow_one]
      refine ⟨l ^ j * N, j + i, pow_add (l * P) j i ▸ mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_mul_right l P) j) (integral_exponent_matrix.trans
        (pow_dvd_pow_of_dvd (dvd_mul_left P l) i)), s * (g ^ N) ^ u, G₀.mul_mem ms.1 (zpow_mem (G₀.pow_mem scaled_observable_preserves_invariant_tensors.1 N) u), fun ω' m p v σ E x w 𝔱 δ₀ M q c h lv matrix_directional_derivative => ?_⟩
      generalize (g ^ N) ^ u = a₁ at *
      rcases Finset.mem_cons.1 m with rfl | m
      · refine hg p v σ E x w 𝔱 δ₀ M q ?_ h lv ((dvd_mul_right _ _).trans matrix_directional_derivative)
        rw [projection_eq_of_bracket_eq_zero]
        simpa [mul_assoc] using mul_mem (mul_mem (inv_mem p2) ((inferInstance : (B.K R _).Normal).conj_mem' _ ms.2 a₁)) (B.filtration_mono (dvd_mul_right _ _) c)
      · exact hs ω' m p v σ E x w 𝔱 δ₀ M q (by simpa [mul_assoc] using mul_mem p1 (B.filtration_mono (dvd_mul_left _ _) c)) h lv ((dvd_mul_left _ _).trans matrix_directional_derivative)
  obtain ⟨P, P0, -, a⟩ := key 1 one_pos
  obtain ⟨N, j, integral_exponent_matrix, s, ms, hs⟩ := a G₀ reindex_sigma_of_admissible
  exact ⟨N, s, ms, Nat.pos_of_dvd_of_pos integral_exponent_matrix (pow_pos P0 j), fun p v σ E x w h_arg_1795 δ₀ q n c h => fin differentiable_at_jacobian_det cont_diff_at_smul_fderiv_apply coeff_add_2 local_orbit_comparison fun ω m =>
    ⟨padic_series_coeff_one, hs ω m p v σ E x w h_arg_1795 δ₀ _ q (B.period_growth_iff_inv_mul_mem.1 c) h (arithmetic_family_of_base v.hp.1 h.1 n) (dvd_mul_left _ _)⟩⟩

end finite_scale_index.integral_polynomial_hypothesis.level_subgroup.N
