import P.EvalEqZeroOfAevalEqZeroOfIndep_M19359
import P.HeightComparisonOfBoxParametrization_M11610
import P.AdjoinGeneratorComparison_M84995

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.subfield_descent
open Matrix Complex SiegelGeometry MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ} {Γ : Subgroup (GermExpressionBound g)} {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}

def weighted_automorphy_polynomial_condition (H : WeightedAutomorphyFactor) : Prop := ∀ g n M c 𝒯, Num_100 g M c 𝒯 → ∀ (D : dist_le_of_observable_family_close g (n + 1) M (successor_subspace n)) (Γ : Subgroup (GermExpressionBound g)),
  ∀ h ∈ D.exists_valuation_comparison_family, ∃ f ∈ bounded_germ_family Γ n, ∀ p ∈ exists_etale_algebra_of_polynomials g n, f p = 0 ↔ ∃ γ ∈ extended_automorphy_subgroup H Γ n, h (exists_combined_theta_data (transform_germ_index γ p)) = 0

variable (H : WeightedAutomorphyFactor) {γ : GermExpressionBound (g + (n + 1))} {p q : height_parameters_1 g n}
include H
theorem closure_arithmetic_image {r : ℕ} (combine_algebra_blocks : ThetaMonodromyCriterion g r M 𝒯) {γ : GermExpressionBound (g + r)} (a : laurent_series_compatible γ) {Z : Set (WittCoordinateLift (g + r))} (int_109 : Z ⊆ theta_coordinate_value_pow_four_transform g r) :
    mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (arithmeticAction_1 γ.1 '' Z) = arithmeticAction_1 γ.1 '' mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) Z := by
  obtain ⟨S, nm⟩ := combine_algebra_blocks.fin
  have matrix_family_bilinear_form := fun δ h => ((combine_algebra_blocks.mem δ).1 h).1
  ext T
  constructor
  · rintro ⟨δ, h, _, ⟨z, hz, rfl⟩, rfl⟩
    have k := (nm _ (laurent_series_compatible.exi_104 a)).1 δ h
    refine ⟨_, ⟨_, k, z, hz, rfl⟩, ?_⟩
    rw [← H.siegel_arithmetic_action_mul (matrix_family_bilinear_form _ k) a (int_109 hz), ← H.siegel_arithmetic_action_mul a (matrix_family_bilinear_form δ h) (int_109 hz)]
    congr 2
    group
  · rintro ⟨_, ⟨δ, h, z, hz, rfl⟩, rfl⟩
    have k := (nm γ a).1 δ h
    refine ⟨_, k, _, ⟨z, hz, rfl⟩, ?_⟩
    rw [← H.siegel_arithmetic_action_mul a (matrix_family_bilinear_form _ k) (int_109 hz), ← H.siegel_arithmetic_action_mul (matrix_family_bilinear_form δ h) a (int_109 hz), inv_mul_cancel_right]

variable (general_position_polynomial_transform : polynomial_differential_condition_6)
include general_position_polynomial_transform
theorem zero_preserved_by_germ_transform {f : height_parameters_1 g n → ℂ} (hf : f ∈ bounded_germ_family Γ n) (a : γ ∈ extended_automorphy_subgroup H Γ n) (h : p ∈ exists_etale_algebra_of_polynomials g n) (z : f p = 0) :
    f (transform_germ_index γ p) = 0 := by
  obtain ⟨k, m, s, u, hu, rfl⟩ := hf
  obtain ⟨τ, hτ, v, y, -, rfl⟩ := exists_cone_coordinates general_position_polynomial_transform h
  obtain ⟨γ₀, b, l, x, d⟩ := exists_subgroup_matrix_decomposition H a
  rw [transform_germ_index_apply H d hτ]
  have e : ∀ α ∈ s, transform_germ_unique m (u α) (arithmeticAction_1 γ₀.1 τ) (toR (exists_derivation_over_algebraic_extension γ₀.1) *ᵥ v + fun i => (l i : ℝ)) = _ * (_ * transform_germ_unique m (u α) τ v) :=
    fun α hα => by
      obtain ⟨-, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, -⟩ := ((general_position_polynomial_transform g).2 Γ k m (u α)).1 (hu α hα)
      exact (deriv_eq_sub_base_value _ (scaled_corrections_mem_valuation_subring.matrix_action_mem_of_maps_le H.exists_square_decomposition_of_quartic γ₀ hτ) _ l).trans (congrArg _ (derivation_coordinate_eq_sum γ₀ b τ hτ v))
  simp only [transform_germ_unique] at e z ⊢
  generalize (toR (exists_derivation_over_algebraic_extension γ₀.1) *ᵥ v + fun i => (l i : ℝ)) = w at e ⊢
  have e0 : eval_product_coeff_relation (-(m * mem_of_automorphic_norm_identity (arithmeticAction_1 γ₀.1 τ) w)) ≠ 0 := exp_ne_zero _
  refine (mul_eq_zero.1 ?_).resolve_right e0
  rw [Finset.sum_mul, ← mul_zero (eval_product_coeff_relation (m * ((fun i => (l i : ℝ)) ⬝ᵥ J (Fin g) ℝ *ᵥ toR (exists_derivation_over_algebraic_extension γ₀.1) *ᵥ v : ℝ)) *
    (den γ₀.1 τ).det ^ k * eval_product_coeff_relation (-(m * mem_of_automorphic_norm_identity τ v))), ← z, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α hα => by linear_combination (∏ j, y j ^ α j) * e α hα

variable (core_condition_22 : analytic_continuity_condition_1) (combine_algebra_blocks : ThetaMonodromyCriterion g (n + 1) M 𝒯) (D : dist_le_of_observable_family_close g (n + 1) M (successor_subspace n))
include core_condition_22 combine_algebra_blocks
theorem polarized_period_transport {Y : Set (height_parameters_1 g n)} (hY : Y ⊆ exists_etale_algebra_of_polynomials g n) : up (theta_coordinate_value_pow_four_transform g (n + 1)) D.θ exists_combined_theta_data Y =
    mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g (n + 1) M) {T | ∃ p ∈ Y, ∃ t, T = exists_combined_theta_data p + conjugate_commutation_criterion g n t} := by
  ext T
  constructor
  · rintro ⟨h, p, hp, e⟩
    obtain ⟨δ, a, t, e⟩ := (exists_arithmetic_translate H core_condition_22 D (theta_data_roundtrip H general_position_polynomial_transform (hY hp)).1 h).1 e
    exact ⟨δ, a, _, ⟨p, hp, t, rfl⟩, e⟩
  · rintro ⟨δ, a, _, ⟨p, hp, t, rfl⟩, rfl⟩
    have m := (theta_data_roundtrip H general_position_polynomial_transform (hY hp)).1
    have m' := H.aeval_mem_valuation_subring_2 ((combine_algebra_blocks.mem δ).1 a).1 (mem_transform_add_conjugate H m t)
    exact ⟨m', p, hp, (exists_arithmetic_translate H core_condition_22 D m m').2 ⟨δ, a, t, rfl⟩⟩

theorem upper_image_transform_eq (a : γ ∈ extended_automorphy_subgroup H Γ n) {Y : Set (height_parameters_1 g n)} (hY : Y ⊆ exists_etale_algebra_of_polynomials g n) :
    up (theta_coordinate_value_pow_four_transform g (n + 1)) D.θ exists_combined_theta_data (transform_germ_index γ '' Y) = arithmeticAction_1 γ.1 '' up (theta_coordinate_value_pow_four_transform g (n + 1)) D.θ exists_combined_theta_data Y := by
  rw [polarized_period_transport H general_position_polynomial_transform core_condition_22 combine_algebra_blocks D hY, polarized_period_transport H general_position_polynomial_transform core_condition_22 combine_algebra_blocks D (by rintro _ ⟨p, hp, rfl⟩; exact (complex_transform_relation H general_position_polynomial_transform a (hY hp)).1),
    ← closure_arithmetic_image H combine_algebra_blocks a.1.1 (by rintro _ ⟨p, hp, t, rfl⟩; exact mem_transform_add_conjugate H (theta_data_roundtrip H general_position_polynomial_transform (hY hp)).1 t)]
  have k : ∀ p ∈ Y, ∃ u, ∀ t, exists_combined_theta_data (transform_germ_index γ p) + conjugate_commutation_criterion g n t = arithmeticAction_1 γ.1 (exists_combined_theta_data p + conjugate_commutation_criterion g n (u + t)) := fun p hp => by
    have m := (theta_data_roundtrip H general_position_polynomial_transform (hY hp)).1
    exact (complex_transform_relation H general_position_polynomial_transform a (hY hp)).2.imp fun u e t => by rw [e, ← arithmetic_action_add_translation H a.1.1 (mem_transform_add_conjugate H m u), translation_add H m]
  congr 1
  ext T
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, t, rfl⟩
    obtain ⟨u, e⟩ := k p hp
    exact ⟨_, ⟨p, hp, _, rfl⟩, (e t).symm⟩
  · rintro ⟨_, ⟨p, hp, t, rfl⟩, rfl⟩
    obtain ⟨u, e⟩ := k p hp
    exact ⟨_, ⟨p, hp, rfl⟩, t - u, by rw [e, add_sub_cancel]⟩

theorem exists_automorphy_transform (evr_100 : vector_submodule_of_matrix) (hΓ : ∀ γ₀ : GermExpressionBound g, congruent_at_prime (2 * M) γ₀.1 1 → γ₀ ∈ Γ) (hp : p ∈ exists_etale_algebra_of_polynomials g n) (hq : q ∈ exists_etale_algebra_of_polynomials g n)
    (h : HomogeneousEliminationData (D.θ (exists_combined_theta_data p)) (D.θ (exists_combined_theta_data q))) : ∃ γ ∈ extended_automorphy_subgroup H Γ n, q = transform_germ_index γ p := by
  obtain ⟨δ, a, t, e⟩ := (exists_arithmetic_translate H core_condition_22 D (theta_data_roundtrip H general_position_polynomial_transform hp).1 (theta_data_roundtrip H general_position_polynomial_transform hq).1).1 h
  obtain ⟨τ, hτ, v, y, hy, rfl⟩ := exists_cone_coordinates general_position_polynomial_transform hp
  obtain ⟨τ', hτ', v', y', hy', rfl⟩ := exists_cone_coordinates general_position_polynomial_transform hq
  obtain ⟨matrix_family_bilinear_form, pr⟩ := (combine_algebra_blocks.mem δ).1 a
  obtain ⟨γ₀, b, κ, d⟩ := H.exists_approx_of_decomposition_invariant matrix_family_bilinear_form
  rw [combined_theta_data_apply, combined_theta_data_apply, conjugate_commutation_criterion, ← H.add_block_eq_reconstruct hτ _ (symmetric_single_perturbation y _), add_assoc, ← add_smul] at e
  obtain ⟨s, -, hs⟩ := pr _ (H.pow_mul_mem_of_span_mul_le hτ (commuting_span_involution_bound n v) (symmetric_single_perturbation y (mem_of_automorphic_norm_identity τ v + t)))
  rw [← e] at hs
  obtain ⟨x, hx⟩ := (combine_algebra_blocks.off _ (H.pow_mul_mem_of_span_mul_le hτ' (commuting_span_involution_bound n v') (symmetric_single_perturbation y' (mem_of_automorphic_norm_identity τ' v')))).2 none
  obtain rfl : y' = y := funext fun j => mul_left_cancel₀ hx (by
    rw [← polynomial_specialization_at_rank_one_update H evr_100 hτ' v' hy', hs, Pi.smul_apply, Pi.smul_apply, polynomial_specialization_at_rank_one_update H evr_100 hτ v hy, smul_mul_assoc])
  rw [H.exists_lift_of_arithmetic_action hτ _ (symmetric_single_perturbation y' _) d] at e
  have auxiliary_polynomial_substitution_1 := (symmetric_single_perturbation y' (mem_of_automorphic_norm_identity τ v + t)).add (symmetric_transform (H.directional_difference_is_symmetric (exists_derivation_over_algebraic_extension γ₀.1) (nat_matrix_cast b) d.auxiliary_polynomial_substitution_1 (commuting_span_involution_bound n v)))
  have e1 := congrArg local_component_lifting e
  have e2 := congrArg elliptic_quotient_parameter e
  rw [H.local_component_lifting_recover hτ' _ (symmetric_single_perturbation y' _), H.local_component_lifting_recover (scaled_corrections_mem_valuation_subring.matrix_action_mem_of_maps_le H.exists_square_decomposition_of_quartic γ₀ hτ) _ auxiliary_polynomial_substitution_1] at e1
  rw [H.quotient_parameter_reconstruction hτ' _ (symmetric_single_perturbation y' _), H.quotient_parameter_reconstruction (scaled_corrections_mem_valuation_subring.matrix_action_mem_of_maps_le H.exists_square_decomposition_of_quartic γ₀ hτ) _ auxiliary_polynomial_substitution_1, mul_column_eq_column_mul_vec_1] at e2
  obtain ⟨γ, u, w⟩ := exists_germ_in_orbit (n := n) H (hΓ γ₀ (H.projection_eq_of_decomposition d ▸ (combine_algebra_blocks.symplectic_phase_eq δ a).1.resolve_right fun c => n.succ_ne_zero c.1))
    fun i => b i 0
  refine ⟨γ, u, ?_⟩
  rw [transform_germ_index_apply H w hτ, e1, show v' = toR (exists_derivation_over_algebraic_extension γ₀.1) *ᵥ v + fun i => (b i 0 : ℝ) from funext fun i => by
    simpa [commuting_span_involution_bound, exists_positive_trace_ratio, nat_matrix_cast] using congrFun (congrFun e2 i) 0]

omit combine_algebra_blocks in
theorem polynomial_condition_of_differential_bounds (pair_eq_code_of_equality : SiegelCoordinateHypotheses) (linear_independence_eq : analytic_continuity_condition_11) (tr : analytic_derivative_condition_23) (evr_100 : vector_submodule_of_matrix) (go : analytic_number_field_condition_1) (hb : admissible_weight) (mu' : matrix_submodule_hypothesis) (period_lattice_transform : valuation_family_scalar_condition) (al : integral_matrix_spec_and_dimension_formula)
    (symplectic_comparison_of_auxiliary_bounds : analytic_zero_locus_closedness) (analytic_reduction_of_span_bounds : orbit_image_characterization_and_dimension) (f2 : weighted_automorphy_polynomial_condition H) : height_comparison_of_box_parametrization := by
  rintro z g n Γ ⟨N, is_compatible_lie_extension, hN⟩
  obtain ⟨M₀, p₀, h⟩ := (((go g).eve_100 (mu' g)).eve_100 (al g)).eve_100 (z g)
  have exists_monic_division_degree_bound : N ∣ M₀ * N := Dvd.intro_left M₀ rfl
  obtain ⟨⟨⟨⟨c, 𝒯, G⟩, mu'⟩, al⟩, z⟩ := h _ (Nat.mul_pos p₀ is_compatible_lie_extension) (Dvd.intro N rfl)
  generalize M₀ * N = M at *
  obtain ⟨D⟩ := mu' (n + 1) (successor_subspace n) is_symm_of_mem_successor
  have combine_algebra_blocks := hb g (n + 1) M c 𝒯 G
  obtain ⟨sp, mollify_support_and_fderiv⟩ := al _ _ D
  obtain ⟨u1, 𝔥, T, v1, v2, v3, le_mul_pow_succ_of_div_le⟩ := analytic_reduction_of_span_bounds g n M c 𝒯 G D
  have cont_diff_at_smul_fderiv_apply := fun p (h : p ∈ exists_etale_algebra_of_polynomials g n) => (theta_data_roundtrip H general_position_polynomial_transform h).1
  have matrix_transform_bound_mono_1 := fun p (a : p ∈ exists_etale_algebra_of_polynomials g n) q (b : q ∈ exists_etale_algebra_of_polynomials g n) =>
    exists_automorphy_transform (Γ := Γ) H general_position_polynomial_transform core_condition_22 combine_algebra_blocks D evr_100 (fun γ₀ h => hN γ₀ (scaled_corrections_mem_valuation_subring.congruent_of_dvd (exists_monic_division_degree_bound.mul_left 2) h)) a b
  have hl : ∀ Y ⊆ exists_etale_algebra_of_polynomials g n, ∀ Y' ⊆ exists_etale_algebra_of_polynomials g n, up (theta_coordinate_value_pow_four_transform g (n + 1)) D.θ exists_combined_theta_data Y = up (theta_coordinate_value_pow_four_transform g (n + 1)) D.θ exists_combined_theta_data Y' →
      exists_bounded_galois_extension (same_subgroup_orbit Γ) Y ⊆ exists_bounded_galois_extension (same_subgroup_orbit Γ) Y' := by
    rintro Y a Y' b e q ⟨p, hp, k⟩
    obtain ⟨γ, x, rfl⟩ := (orbit_iff_exists_transform H general_position_polynomial_transform (a hp)).1 k
    obtain ⟨-, p', hp', k⟩ := e.subset ⟨cont_diff_at_smul_fderiv_apply p (a hp), p, hp, homogeneous_elimination_refl _⟩
    obtain ⟨δ, y, rfl⟩ := matrix_transform_bound_mono_1 p' (b hp') p (a hp) k
    exact ⟨p', hp', (orbit_iff_exists_transform H general_position_polynomial_transform (b hp')).2 ⟨_, mul_mem x y, (transform_germ_index_mul H general_position_polynomial_transform y x (b hp')).symm⟩⟩
  have dX : ∀ 𝔥 B v₀ L w₀, exists_limit_polynomial_system 𝔥 B v₀ L w₀ ⊆ exists_etale_algebra_of_polynomials g n := fun 𝔥 B v₀ L w₀ p ⟨a, _, w, _, e⟩ =>
    ⟨a.1, fun j => (congrFun e j).trans_ne (exp_ne_zero _)⟩
  refine fin pair_eq_code_of_equality.symplectic_shift pair_eq_code_of_equality.integral_extension_condition_13 pair_eq_code_of_equality.level_subgroup_1 pair_eq_code_of_equality.group_condition_1 tr (a := transform_germ_index) (Γ := extended_automorphy_subgroup H Γ n) (σ := exists_combined_theta_data) (θ := D.θ)
    (pair_eq_code_of_equality.siegel_finiteness _ _ _ _ _ D.model).1 (pair_eq_code_of_equality.finite_place_chordal_laws _ _ _ _ _ _ _ _ _ D.model sp).1 (fun V h => z _ _ D V h trivial) D.model.ne
    cont_diff_at_smul_fderiv_apply ⟨𝔥, T, v1, v2, v3⟩ ?_
    (fun p a => ⟨by rw [transform_germ_index, scaled_corrections_mem_valuation_subring.one_matrix_action H.exists_square_decomposition_of_quartic, (theta_data_roundtrip H general_position_polynomial_transform a).2], fun γ b => ⟨(complex_transform_relation H general_position_polynomial_transform b a).1,
      fun δ d => transform_germ_index_mul H general_position_polynomial_transform b d a⟩⟩) (fun p a q => orbit_iff_exists_transform H general_position_polynomial_transform a) (fun γ a W cl => ?_) ?_ matrix_transform_bound_mono_1
    (fun f hf => ⟨monodromy_successor_step H pair_eq_code_of_equality.siegel_coordinate_condition core_condition_22 evr_100 symplectic_comparison_of_auxiliary_bounds period_lattice_transform general_position_polynomial_transform G combine_algebra_blocks D is_compatible_lie_extension hN exists_monic_division_degree_bound hf, fun γ a p b => zero_preserved_by_germ_transform H general_position_polynomial_transform hf a b⟩) (f2 g n M c 𝒯 G D Γ)
    {Y | Y ⊆ exists_etale_algebra_of_polynomials g n ∧ D.is_subalgebra_orbit_image (up (theta_coordinate_value_pow_four_transform g (n + 1)) D.θ exists_combined_theta_data Y)} ?_ (fun S => ⟨?_, ?_⟩) fun S' s => ⟨fun h => ?_, ?_⟩
  · have := mollify_support_and_fderiv 𝔥 T v1 v2
    rw [show Module.finrank ℚ (successor_subspace n) = 1 from finrank_span_singleton fun e => by
      simpa using congrFun (congrFun e 0) 0, le_mul_pow_succ_of_div_le, ← v3] at this
    exact Nat.succ_injective this
  · have k : F.Closed_1 (theta_coordinate_value_pow_four_transform g (n + 1)) D.exists_valuation_comparison_family {T ∈ theta_coordinate_value_pow_four_transform g (n + 1) | arithmeticAction_1 γ.1 T ∈ W} :=
      closed_of_separating_functions (fun _ h => h.1) fun T t mul_le_small_rpow => by
        obtain ⟨f', x, y, w⟩ := exists_vanishing_ne_zero cl (H.aeval_mem_valuation_subring_2 a.1.1 t) fun c => mul_le_small_rpow ⟨t, c⟩
        obtain ⟨f, x', e⟩ := ((period_lattice_transform g _ M c 𝒯 G _ D).2.2 γ a.1.1).bwd f' x
        exact ⟨f, x', fun q hq => (e q _ ⟨hq.1, rfl⟩).2 (y _ hq.2), fun c => w ((e T _ ⟨t, rfl⟩).1 c)⟩
    convert exists_prime_le_of_derivative_det_not_mem cont_diff_at_smul_fderiv_apply k using 1
    refine Set.ext fun p => and_congr_right fun hp => ?_
    obtain ⟨x, t, e⟩ := complex_transform_relation H general_position_polynomial_transform a hp
    have m := H.aeval_mem_valuation_subring_2 a.1.1 (cont_diff_at_smul_fderiv_apply p hp)
    exact (mem_of_closed_of_elimination cl m (cont_diff_at_smul_fderiv_apply _ x) ((exists_arithmetic_translate H core_condition_22 D m (cont_diff_at_smul_fderiv_apply _ x)).2 ⟨1, one_mem _, t, by
      rw [scaled_corrections_mem_valuation_subring.one_matrix_action H.exists_square_decomposition_of_quartic, e, arithmetic_action_add_translation H a.1.1 (cont_diff_at_smul_fderiv_apply p hp)]⟩)).trans (and_iff_right (cont_diff_at_smul_fderiv_apply p hp)).symm
  · obtain ⟨S, nm⟩ := combine_algebra_blocks.fin
    obtain ⟨S', x, y⟩ := exists_finite_coset_representatives (Γ := extended_automorphy_subgroup H Γ n) (Γ₁ := iterated_ratio_analytic_criterion g (n + 1) M) S.finite_toSet fun γ a =>
      (nm γ a.1.1).2.imp fun _ h => ⟨h.1, h.2.2⟩
    refine ⟨S', x, fun γ a => (y γ a).imp fun γ' h => ⟨h.1, h.2.1, fun p hp => ?_⟩⟩
    obtain ⟨w, e⟩ := complex_transform_relation H general_position_polynomial_transform (mul_mem (inv_mem h.2.1) a) hp
    exact (exists_arithmetic_translate H core_condition_22 D (cont_diff_at_smul_fderiv_apply p hp) (cont_diff_at_smul_fderiv_apply _ w)).2 ⟨_, h.2.2, e⟩
  · rintro Y ⟨hY, 𝔨, T', a, b, e⟩
    refine ⟨hY, fun γ x => ⟨by rintro _ ⟨p, hp, rfl⟩; exact (complex_transform_relation H general_position_polynomial_transform x (hY hp)).1, ?_⟩⟩
    have exists_coordinate_slice_degree_lt_three := ((H.dot_product_singleton_words g _).2.2.1 γ x.1.1).1
    obtain ⟨h_loc_10035, j⟩ := period_coordinate_list.exists_local_matrix_data_1 (period_coordinate_list.is_unit_det_of_group_condition exists_coordinate_slice_degree_lt_three) 𝔨
    obtain ⟨-, shifted_commutator_sandwich_eq_zero, -, mul_106⟩ := linear_independence_eq g _ _ exists_coordinate_slice_degree_lt_three
    obtain ⟨-, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, -⟩ := (mul_106 𝔨 h_loc_10035 j).2.2 T' a.1
    refine ⟨h_loc_10035, _, ad_mul_vec_eq_inclusion_mul_ad_mul_projection a, (period_coordinate_list.lie_inclusion_iff (period_coordinate_list.is_unit_det_of_group_condition exists_coordinate_slice_degree_lt_three) (shifted_commutator_sandwich_eq_zero _) j).1 b, ?_⟩
    rw [upper_image_transform_eq H general_position_polynomial_transform core_condition_22 combine_algebra_blocks D x hY, e, ← closure_arithmetic_image H combine_algebra_blocks x.1.1 fun _ h => h.1, ← scaled_product_le_scaled_sq,
      show arithmeticAction_1 γ.1 = upper_half_plane_action (exists_derivation_over_algebraic_extension γ.1) from funext (arithmetic_action_block_formula _)]
  · rintro ⟨𝔨, B, v₀, L, w₀, a, b, e⟩
    exact ⟨exists_limit_polynomial_system 𝔨 B v₀ L w₀, ⟨dX _ _ _ _ _, ((u1 _).2 ⟨𝔨, B, v₀, L, w₀, a, b, rfl⟩).2⟩, e⟩
  · rintro ⟨Y, ⟨hY, s⟩, rfl⟩
    obtain ⟨𝔨, B, v₀, L, w₀, a, b, e⟩ := (u1 (up (theta_coordinate_value_pow_four_transform g (n + 1)) D.θ exists_combined_theta_data Y)).1
      ⟨fun _ ⟨t, p, hp, k⟩ => ⟨t, p, hY hp, k⟩, s⟩
    exact ⟨𝔨, B, v₀, L, w₀, a, b, (hl _ hY _ (dX _ _ _ _ _) e).antisymm (hl _ (dX _ _ _ _ _) _ hY e.symm)⟩
  · have e := up_preimage_eq cont_diff_at_smul_fderiv_apply (sp.sub S' h).1.1 s
    exact ⟨_, ⟨fun _ h => h.1, e.symm ▸ h⟩, e.symm⟩
  · rintro ⟨Y, h, rfl⟩
    exact h.2

end is_admissible_matrix.subfield_descent
