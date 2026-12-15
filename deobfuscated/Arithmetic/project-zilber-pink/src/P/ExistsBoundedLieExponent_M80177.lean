import P.FiniteMatrixCondition_M19929
import P.ExistsUniformGroupBound_M80440
import P.LocalComponentLifting_M33726
import P.OrthogonalTripotentDecomposition_M19053
set_option autoImplicit false
noncomputable section
section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3
open Matrix Complex SiegelGeometry Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data HasComplexityBound ArithmeticHypotheses SplitLieQuotient Inv_100 GeneratedSublattice Eqv conjugate_germ_representation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open SiegelGeometry.weighted_degree_sequence_condition.G
theorem graded_submodule_of_group (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (exists_affine_fourth_power_repr : exponential_coordinate_list) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (polynomial_matrix_data_5 : small_range_lie_subspace_laws) (determinant_bounds_of_local_subgroups : finite_place_chordal_distance_properties.finite_matrix_condition_3) (matrix_submodule_bound_combined : weighted_degree_sequence_condition.polynomial_determinant_condition_1) (exists_support_pairing : weighted_degree_sequence_condition.differential_polynomial_condition)
    (mv_polynomial_differential_property : weighted_degree_sequence_condition.differential_relation_condition) : bounded_rational_tensor_realization := by
  intro g r R₀ hF₀
  obtain ⟨κ, k₁, hκ⟩ := determinant_bounds_of_local_subgroups g 1 one_pos R₀ hF₀.exi_138 hF₀.matrix_evaluations_eq_on_domain (by
    rw [inv_one]; exact Nat.one_le_cast.2 (le_trans (by norm_num) hF₀.exi_138))
  obtain ⟨C, k₂, hC, hT⟩ := matrix_submodule_bound_combined g R₀ hF₀.exi_138 hF₀.matrix_evaluations_eq_on_domain
  obtain ⟨cF, k₃, hF⟩ := exists_support_pairing g R₀ hF₀.exi_138 hF₀.matrix_evaluations_eq_on_domain
  obtain ⟨c₂, k₄, h₂⟩ := mv_polynomial_differential_property g R₀ hF₀.exi_138 hF₀.matrix_evaluations_eq_on_domain
  obtain ⟨e, hle_110, he⟩ := PolynomialMatrix_4.exists_pow_bound C (2 * κ + 4)
  refine ⟨(e + 1) * (2 * cF + 1 + c₂), (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 13) k₁)
    have evr_100 := fun j => PolynomialMatrix_4.abs_le_iterate.measure_singleton_eq_zero (j := j) (zero_le_one.trans hC) (PolynomialMatrix_4.le_exp_bound_of_le (k := 13) k₂)
    have blm_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 13) k₃)
    have def_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 13) k₄)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 13) hF₀.exi_138 ?_)
    rw [hle_110]
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible exact blm_100 _
      | with_reducible exact def_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), ?_⟩
  clear k₁ k₂ k₃ k₄ hle_110 hF₀
  intro Γ _ ρ π 𝒯 A B ε N 𝔥 𝔮 T₀ F hA hB hN hS commuting_matrix_polynomial_relation hq h0 hm hb hact exists_computable_phase_bound hε eval2_smul_of_is_homogeneous
  have exists_spanning_field_generators : ∀ τ, SiegelGeometry.SmallRangeSequence 𝔥 τ → SiegelGeometry.lie_subspace_compatible 𝔥 τ := fun τ h => ((polynomial_matrix_data_5 g τ).2.1 𝔥 h).1
  have a0 := hq _ h0
  obtain ⟨N', hD, hN'⟩ := (hκ 𝔥 _ (exists_spanning_field_generators _ a0)).2 N (by positivity) fun x hx => Submodule.span_mono (by
    rintro y ⟨h1, z, h2, h3⟩
    exact ⟨h1, z, h3.symm, fun i j => by exact_mod_cast h2 i j⟩) (commuting_matrix_polynomial_relation hx)
  obtain ⟨v, wed_100⟩ := ((count_le_succ_height_mul_pi g 𝔥 _ (exists_spanning_field_generators _ a0)).2.2.2.1 N').1 hD
  have x1 : B ≤ B ^ (e + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have def_100 : has_normalized_inverse_data (B ^ (e + 1)) v := by
    refine normalized_inverse_mono ((hT 𝔥 _ N' v (exists_spanning_field_generators _ a0) wed_100).2.2.1 B (by linarith) hb.2.2.1)
      (le_trans ?_ ((he B hB).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))))
    have : (N' : ℝ) ≤ B ^ (2 * κ) := by
      rw [pow_mul]; exact hN'.trans (pow_le_pow_left₀ (by positivity) (by nlinarith) κ)
    rw [pow_add, ← mul_assoc]
    gcongr
  rw [pow_mul] at eval2_smul_of_is_homogeneous
  generalize B ^ (e + 1) = X at x1 def_100 eval2_smul_of_is_homogeneous
  have hX : 2 ≤ X := hB.trans x1
  obtain ⟨Φ, hΦ, h_loc_13548⟩ := hF (weighted_degree_sequence_condition.etale_solution_span_pow v)
  have hw : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, holds_for_admissible_forms.scalar_tower_polynomial_comparison (local_component_lifting T) ∈ weight_submonoid g ∧ lift_paired_indices (holds_for_admissible_forms.scalar_tower_polynomial_comparison (local_component_lifting T)) = complex_of_rooted_direction_system (local_component_lifting T) := fun T hT => by
    have e1 := (deriv_eq_sub_base_value g).1 (local_component_lifting T) hT.2
    exact ⟨by change sym _ ∈ exi_130 g; rw [e1]; exact hT.2, congrArg complex_of_rooted_direction_system e1⟩
  have key := h₂ Γ (fun _ => π) 𝒯 A X (X ^ cF * (X ^ cF * X * ε)) v F hA hX
    (fun γ hγ => ⟨normalized_inverse_mono (hS γ hγ).1 x1, normalized_inverse_mono (hS γ hγ).2 x1⟩) def_100 _ hm (normalized_inverse_mono hb.2.2.1 x1)
    (hT 𝔥 _ N' v (exists_spanning_field_generators _ a0) wed_100).1 (le_trans (le_of_eq (by ring)) eval2_smul_of_is_homogeneous) fun γ ⟨L, tez_100, twm_100⟩ => by
      obtain ⟨evr_100, blm_100⟩ := exists_computable_phase_bound γ ⟨L, tez_100.trans (by nlinarith), twm_100⟩
      rw [← hact, ← (hw _ evr_100.1).2]
      refine ((h_loc_13548 _ (hw _ evr_100.1).1).2 X _ hX (by rw [(hw _ evr_100.1).2]; exact normalized_inverse_mono evr_100.2.2.1 x1)).2 fun p q => ?_
      refine blm_100 (fun T => Φ (holds_for_admissible_forms.scalar_tower_polynomial_comparison (local_component_lifting T)) p q) _
        (fun T hT => (hΦ p q).comp (differentiable_pi.2 fun a => hT _ _))
        (fun T hT => ((h_loc_13548 _ (hw _ hT.1).1).2 X X hX (by rw [(hw _ hT.1).2]; exact normalized_inverse_mono hT.2.2.1 x1)).1
          (normalized_inverse_cast_iff.2 def_100) p q) fun T h => ?_
      rw [(h_loc_13548 _ (hw _ h.1).1).1 (by rw [(hw _ h.1).2]; exact (hT 𝔥 _ N' v (exists_spanning_field_generators _ (hq T h)) wed_100).1)]
      rfl
  intro τ hτ
  obtain ⟨-, -, d1, d2, -⟩ := (polynomial_matrix_data_5 g _).2.1 𝔥 a0
  exact (d2 _).1 ((d1 _).2 ⟨F.mem τ hτ false, a0.2.1,
    ((exists_affine_fourth_power_repr g).2.2.1 𝔥 _).1 ((hT 𝔥 _ N' v (exists_spanning_field_generators _ a0) wed_100).2.2.2.1 _ (key τ hτ))⟩)
end is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3
end
section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3
open Matrix Complex SiegelGeometry Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data HasComplexityBound ArithmeticHypotheses SplitLieQuotient Inv_100 GeneratedSublattice Eqv conjugate_germ_representation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open SiegelGeometry.weighted_degree_sequence_condition.G
theorem integer_submodule_of_finite_index (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (adm : matrix_differentiability_condition) (lie_102 : intermediate_field_condition_18) (dimension_bound_of_pointwise : bounded_commuting_projection) : arithmetic_matrix_compatibility := by
  intro g r R₀ hF₀
  obtain ⟨e₁, k₁, h₁⟩ := dimension_bound_of_pointwise g r R₀ hF₀
  obtain ⟨e₂, k₂, h₂⟩ := lie_102 (power_series_order_ideal g) (Fin r) R₀ hF₀.exi_138 (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hF₀.c (by omega) (by omega))
  obtain ⟨e₃, k₃, h₃⟩ := lie_102 (Fin r) (Fin r) R₀ hF₀.exi_138 (by
    rw [Fintype.card_fin]; exact hF₀.c (by omega) (by omega))
  obtain ⟨e₄, k₄, h₄⟩ := PolynomialMatrix_4.exists_pow_bound (Fintype.card (power_series_order_ideal g) + Fintype.card (Fin r)) 0
  refine ⟨(1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) * 21, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 11) k₁)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 11) k₂)
    have blm_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 11) k₃)
    have def_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 11 hF₀.matrix_evaluations_eq_on_domain)
    have par_102 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 11 hF₀.r)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 11) hF₀.exi_138 ?_)
    rw [k₄, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible exact blm_100 _
      | with_reducible exact def_100 _
      | with_reducible exact par_102 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), ?_⟩
  clear k₁ k₂ k₃ k₄ hF₀
  rintro B ε N q v₀ s₀ 𝔥 U L 𝔮 T₀ γ hB hN ⟨hq, h_loc_10654, hs₀, wed_100, hs, ht, hj, -, sU, witt_pullback⟩ h0 hγ ⟨⟨hT₁, -, upper_half_plane_value_1, -⟩, exists_computable_phase_bound⟩ hA hcomm hε eval2_smul_of_is_homogeneous
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := h₁ 𝔥 U _ B hB hA upper_half_plane_value_1 ht.2.2.1
  have up : ∀ k ≤ 1 + e₁ + 2 * e₂ + 2 * e₃ + e₄, B ^ k ≤ B ^ (1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) :=
    fun k hk => pow_le_pow_right₀ (by linarith) hk
  have power_growth_estimate_of_le_pow : ∀ e : ℕ, ((N : ℝ) + 2) ^ e ≤ B ^ (2 * e) := fun e => by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) e
  have x1 := up 1 (by omega)
  have deformed_anticommutator := up e₁ (by omega)
  have cubic_parameter_bound := (power_growth_estimate_of_le_pow e₂).trans (up _ (by omega))
  have delta_le_initial_mul_pow_two := (power_growth_estimate_of_le_pow e₃).trans (up _ (by omega))
  have differential_criterion_of_chordal_bounds := (h₄ B hB).trans (up _ (by omega))
  rw [pow_mul] at eval2_smul_of_is_homogeneous
  rw [pow_one] at x1
  rw [pow_zero, mul_one] at differential_criterion_of_chordal_bounds
  generalize B ^ (1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) = X at x1 deformed_anticommutator cubic_parameter_bound delta_le_initial_mul_pow_two differential_criterion_of_chordal_bounds eval2_smul_of_is_homogeneous
  have hX : 2 ≤ X := hB.trans x1
  have hg : (Fintype.card (power_series_order_ideal g) : ℝ) ≤ X := le_trans (le_add_of_nonneg_right (by positivity)) differential_criterion_of_chordal_bounds
  have hr : (Fintype.card (Fin r) : ℝ) ≤ X := le_trans (le_add_of_nonneg_left (by positivity)) differential_criterion_of_chordal_bounds
  have hg' : (g : ℝ) ≤ X := le_trans (by simp) hg
  have hqX : (q : ℝ) ≤ X := le_trans (by exact_mod_cast h_loc_10654) (hN.trans x1)
  have small : ∀ k ≤ 20, ¬ 1 ≤ X ^ k * ε := fun k hk h => by
    have a1 := mul_le_mul_of_nonneg_right ((double_pow_le_succ hX k).trans
      (pow_le_pow_right₀ (by linarith) (show k + 1 ≤ 21 by omega))) hε
    linarith
  have hc : (projective_realization_bound q s₀).IsSymm := (hs₀.map _).smul _
  have ad := adm g r _ _ 𝔥 U L 𝔮 hc ht hj
  have hfb := fun T (hT : coordinate_norm_bound_1 B T) => tensor_constraint_bound hX hg hr (P := fun j k => intermediate_field_of_polynomial_hypotheses (P j k)) (T := T)
    (fun j k a b => by
      have : ‖intermediate_field_of_polynomial_hypotheses (P j k) a b‖ = ‖P j k a b‖ := by simp [intermediate_field_of_polynomial_hypotheses, ← Rat.norm_cast_real]
      rw [this, pow_one]
      exact ((projection_eq_of_bracket_eq_zero j k).1 a b).trans deformed_anticommutator)
    (normalized_inverse_of_bounded_entries hq wed_100 (hN.trans x1)) (normalized_inverse_of_bounded_entries hq hs (hN.trans x1)) (normalized_inverse_mono hT.2.1 (by rwa [pow_one]))
  have hem := matrix_regularity_joint_observables (fun j k => intermediate_field_of_polynomial_hypotheses (P j k)) (intermediate_field_of_polynomial_hypotheses (projective_realization_bound q v₀)) (intermediate_field_of_polynomial_hypotheses (projective_realization_bound q s₀))
  have hI : GeneratedFunctionAlgebra ((q : ℚ) • projective_realization_bound q v₀) := by
    rw [projective_realization_bound, smul_inv_smul₀ (Nat.cast_ne_zero.2 hq.ne')]
    exact GeneratedFunctionAlgebra.map v₀
  generalize projective_realization_bound q v₀ = b₀ at ad hfb hem hI
  generalize projective_realization_bound q s₀ = c₀ at ad hfb hem
  have ge := fun T (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (h : SiegelGeometry.SmallRangeSequence 𝔥 (local_component_lifting T)) =>
    exists_iterate_stable_prime_subset l1 ad_cube_apply_eq_ad_apply hT P (fun j k => ad_mul_vec_eq_zero_of_mem (projection_eq_of_bracket_eq_zero j k).2 h.2.2) (intermediate_field_of_polynomial_hypotheses b₀) (intermediate_field_of_polynomial_hypotheses c₀)
  have matrix_relation_of_mem : ∀ x, tensor_power_map (fun j k => intermediate_field_of_polynomial_hypotheses (P j k)) (intermediate_field_of_polynomial_hypotheses x) = intermediate_field_of_polynomial_hypotheses (exists_ball_eventually_regular P x) := fun x => (map_regular_specialization (Rat.castHom ℂ) P x).symm
  have fix : ∀ y ∈ extend_matrix_subspace ℂ U, tensor_power_map (fun j k => intermediate_field_of_polynomial_hypotheses (P j k)) y = y := fun y hy => sub_eq_zero.1
    (map_scalar_extension_mem (tensor_power_map (fun j k => intermediate_field_of_polynomial_hypotheses (P j k)) - LinearMap.id) ⊥
      (fun x hx => sub_eq_zero.2 ((matrix_relation_of_mem x).trans (congrArg intermediate_field_of_polynomial_hypotheses (p2 x hx)))) y hy)
  have lie_comparison_of_sequence_inclusion : ∀ y, tensor_power_map (fun j k => intermediate_field_of_polynomial_hypotheses (P j k)) y ∈ extend_matrix_subspace ℂ U := fun y =>
    map_scalar_extension_mem _ _ (fun x _ => (matrix_relation_of_mem x).symm ▸ map_mem_matrix_span ℂ (p1 x)) y (mem_extend_matrix_top y)
  have commuting_span_involution_bound : ∀ v : is_admissible_matrix.is_projective_tensor_power g r ℝ, exists_nonzero_twisted_power_sum (v - exists_positive_trace_ratio b₀) = exists_nonzero_twisted_power_sum v - intermediate_field_of_polynomial_hypotheses b₀ := fun v => by rw [matrix_transform_sub, complexify_rational_matrix]
  have cS : ∀ (c : IteratedIdealBounds r ℚ) (b : is_admissible_matrix.is_projective_tensor_power g r ℚ) (v : is_admissible_matrix.is_projective_tensor_power g r ℝ),
      exists_nonzero_twisted_power_sum (exists_positive_trace_ratio c + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) v) = intermediate_field_of_polynomial_hypotheses c + (2 : ℂ)⁻¹ • tensor_power_pairing ℂ (intermediate_field_of_polynomial_hypotheses b) (exists_nonzero_twisted_power_sum v) := fun c b v => by
    rw [adjoint_vanishing_relation, twisted_sum_real_smul, complexify_rational_matrix, ← complexify_rational_matrix b, show exists_nonzero_twisted_power_sum (bilinear_operation_bound (exists_positive_trace_ratio b) v) = bilinear_operation_bound (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio b)) (exists_nonzero_twisted_power_sum v) from bilinear_map_base_change ofRealHom _ _]
    push_cast
    rfl
  have taylor_coeff_vanishing_transfer : ∀ T, is_admissible_matrix.SmallRangeSequence 𝔮 T → constraint_indicator_product (fun j k => intermediate_field_of_polynomial_hypotheses (P j k)) (intermediate_field_of_polynomial_hypotheses b₀) T = 0 ∧
      joint_observable_filtration (fun j k => intermediate_field_of_polynomial_hypotheses (P j k)) (intermediate_field_of_polynomial_hypotheses b₀) (intermediate_field_of_polynomial_hypotheses c₀) T ∈ extend_matrix_subspace ℂ L := fun T hT => by
    obtain ⟨a1, a2, a3⟩ := (ad T hT.1).1 hT
    have le_one_sub_inv_mul := complexify_mem_extend a2
    rw [commuting_span_involution_bound] at le_one_sub_inv_mul
    rw [cS] at a3
    obtain ⟨g1, g2⟩ := ge T hT.1 a1
    obtain ⟨f, hf⟩ := g2 (fix _ le_one_sub_inv_mul)
    exact ⟨by rw [g1, fix _ le_one_sub_inv_mul, sub_self, Matrix.mul_zero],
      hf ▸ sub_mem a3 (Submodule.smul_mem _ _ (pairing_mem_extend ht.2.2.2 le_one_sub_inv_mul (lie_comparison_of_sequence_inclusion f)))⟩
  obtain ⟨hPQ, γ₀, b, c, h_loc_18427, eγ⟩ := (dot_product_singleton_words g r).2.2.1 γ hγ
  have commuting_matrix_polynomial_relation := ((exists_square_decomposition_of_quartic g).2.1 γ₀).1
  have hcs : ((2 : ℚ)⁻¹ • c.map (Int.cast : ℤ → ℚ)).IsSymm := by
    obtain ⟨γ', -, b', c', hc', e⟩ := (((dot_product_singleton_words g r).1 ℚ).1 _).1 hPQ
    rw [eγ] at e
    obtain ⟨-, e1, -, e2⟩ := fromBlocks_inj.1 ((reindex _ _).injective e)
    have spe_100 := (fromBlocks_inj.1 e2).2.1
    rw [(fromCols_inj e1).2, sub_left_inj] at spe_100
    rwa [spe_100]
  have hb := GeneratedFunctionAlgebra.map b
  have h_mem_2316 := GeneratedFunctionAlgebra.map c
  have h_loc_22488 : GeneratedFunctionAlgebra (exists_derivation_over_algebraic_extension γ₀.1) := GeneratedFunctionAlgebra.map γ₀.1
  rw [← h_loc_18427] at hcomm
  generalize b.map (Int.cast : ℤ → ℚ) = b₁ at eγ hb
  generalize c.map (Int.cast : ℤ → ℚ) = c₁ at eγ h_mem_2316 hcs
  generalize exists_derivation_over_algebraic_extension γ₀.1 = γ₁ at eγ commuting_matrix_polynomial_relation h_loc_22488 hcomm
  obtain ⟨z0, bounded_complexity_polynomial_locus, -⟩ := (ad_cube_apply_eq_ad_apply g r).1 T₀ h0.1
  have e1 := ((ad_cube_apply_eq_ad_apply g r).2.1 (local_component_lifting T₀) h0.1.2 (elliptic_quotient_parameter T₀) _ bounded_complexity_polynomial_locus).2.2.2.2 γ₁ commuting_matrix_polynomial_relation b₁ _ hcs
  rw [z0, ← eγ, ← (exists_square_decomposition_of_quartic (g + r)).1] at e1
  have hsy : (is_semisimple_ad_of_commuting T₀ + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio ((2 : ℚ)⁻¹ • c₁) + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b₁) (toR γ₁ * elliptic_quotient_parameter T₀))).IsSymm := by
    refine bounded_complexity_polynomial_locus.add (IsSymm.map ((hcs.map _).add (IsSymm.smul ?_ _)) _)
    simp only [Matrix.IsSymm, bilinear_operation_bound, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  obtain ⟨-, -, ev, eval_sum_smul_basis, -⟩ := (ad_cube_apply_eq_ad_apply g r).2.1 _ (((exists_square_decomposition_of_quartic g).2.2.2 γ₁ commuting_matrix_polynomial_relation).2 (local_component_lifting T₀) h0.1.2).1 (toR γ₁ * elliptic_quotient_parameter T₀ + exists_positive_trace_ratio b₁) _ hsy
  rw [← e1] at ev eval_sum_smul_basis
  generalize arithmeticAction_1 γ.1 T₀ = T₁ at ev eval_sum_smul_basis hT₁ upper_half_plane_value_1 exists_computable_phase_bound hA
  obtain ⟨-, a2, a3⟩ := (ad T₀ h0.1).1 h0
  have hu : exists_positive_trace_ratio γ₁ * (elliptic_quotient_parameter T₀ - exists_positive_trace_ratio b₀) ∈ extend_matrix_subspace ℝ U := by
    refine map_scalar_extension_mem ⟨⟨fun y => exists_positive_trace_ratio γ₁ * y, Matrix.mul_add _⟩, fun a y => Matrix.mul_smul _ a y⟩ _ (fun x hx => ?_) _ a2
    have : γ₁ * x = exists_ball_eventually_regular P (γ₁ * x) := by
      conv_lhs => rw [← p2 x hx]
      simp only [exists_ball_eventually_regular, Matrix.mul_sum, ← Matrix.mul_assoc, hcomm _ (projection_eq_of_bracket_eq_zero _ _).2]
    change exists_positive_trace_ratio γ₁ * exists_positive_trace_ratio x ∈ _
    rw [← matrix_transform_mul_1, this]
    exact map_mem_matrix_span ℝ (p1 _)
  have hv1 : elliptic_quotient_parameter T₁ - exists_positive_trace_ratio b₀ = exists_positive_trace_ratio γ₁ * (elliptic_quotient_parameter T₀ - exists_positive_trace_ratio b₀) + exists_positive_trace_ratio (γ₁ * b₀ + b₁ - b₀) := by
    rw [ev, trace_ratio_sub, matrix_transfer_add, matrix_transform_mul_1, Matrix.mul_sub]
    change exists_positive_trace_ratio γ₁ * elliptic_quotient_parameter T₀ + _ - _ = _
    abel
  obtain ⟨g1, g2⟩ := ge T₁ hT₁ hA
  have hb' : γ₁ * b₀ + b₁ - b₀ ∈ U := by
    by_contra hn
    obtain ⟨l, h_loc_21460, h_loc_14838, h_lt_204⟩ := (h₂ N).2 U _ sU hn
    have d := one_le_denominator_mul_norm l _ q hq (by
      rw [smul_sub, smul_add, ← Matrix.mul_smul]; exact ((h_loc_22488.mul hI).add (hb.smul q)).fg_adjoin_and_is_transcendence_basis hI) h_loc_14838
    generalize γ₁ * b₀ + b₁ - b₀ = b' at hv1 d
    rw [← commuting_span_involution_bound, hv1, adjoint_vanishing_relation, map_add, fix _ (complexify_mem_extend hu), complexify_rational_matrix, matrix_relation_of_mem, add_sub_add_left_eq_sub, ← matrix_map_sub, ← complexify_rational_matrix] at g1
    have s1 := normalized_inverse_of_cone ad_cube_apply_eq_ad_apply (τ := local_component_lifting T₁) hT₁.2 (exists_positive_trace_ratio (b' - exists_ball_eventually_regular P b')) hX hg' (by positivity) (normalized_inverse_mono upper_half_plane_value_1 x1) (η := X ^ 10 * ε) fun i j =>
      g1 ▸ exists_computable_phase_bound _ _ (hem.1 i j) (fun T hT => (hfb T hT).1 i j) fun T hT => by rw [(taylor_coeff_vanishing_transfer T hT).1]; rfl
    have s2 := norm_matrix_pairing_le_cube hX (by positivity) hg hr (normalized_inverse_mono h_loc_21460 cubic_parameter_bound) s1
    rw [complexify_rational_matrix, matrix_map_sub, map_sub, matrix_pairing_eq_rat_cast l (exists_ball_eventually_regular P b'), h_lt_204 _ (p1 _), Rat.cast_zero, sub_zero] at s2
    exact small 17 (by norm_num) (d.trans ((mul_le_mul hqX s2 (norm_nonneg _) (by linarith)).trans (le_of_eq (by ring))))
  have polynomial_span_condition_holds : elliptic_quotient_parameter T₁ - exists_positive_trace_ratio b₀ ∈ extend_matrix_subspace ℝ U := hv1 ▸ add_mem hu (map_mem_matrix_span ℝ hb')
  refine (ad T₁ hT₁).2 ⟨hA, polynomial_span_condition_holds, ?_⟩
  have le_one_sub_inv_mul := complexify_mem_extend polynomial_span_condition_holds
  have iterate_two_pow_le_ack := pairing_mem_extend ht.2.2.2 (p := intermediate_field_of_polynomial_hypotheses (γ₁ * b₀ + b₁ - b₀)) (map_mem_matrix_span ℂ hb') (complexify_mem_extend hu)
  rw [commuting_span_involution_bound] at le_one_sub_inv_mul
  obtain ⟨f, hf⟩ := g2 (fix _ le_one_sub_inv_mul)
  rw [cS] at a3 eval_sum_smul_basis ⊢
  have blo_104 : (intermediate_field_of_polynomial_hypotheses γ₁)ᵀ * J (Fin g) ℂ * intermediate_field_of_polynomial_hypotheses γ₁ = J (Fin g) ℂ := by
    have := congrArg intermediate_field_of_polynomial_hypotheses (SymplecticGroup.mem_iff'.1 commuting_matrix_polynomial_relation)
    rwa [matrix_lift_mul_2, matrix_lift_mul_2, show intermediate_field_of_polynomial_hypotheses (J (Fin g) ℚ) = J (Fin g) ℂ from map_symplectic_matrix_1 (Rat.castHom ℂ)] at this
  have rational_matrix_bound_of_similitude : ∀ p p' : is_admissible_matrix.is_projective_tensor_power g r ℚ, intermediate_field_of_polynomial_hypotheses (tensor_power_pairing ℚ p p') = tensor_power_pairing ℂ (intermediate_field_of_polynomial_hypotheses p) (intermediate_field_of_polynomial_hypotheses p') := bilinear_map_base_change (Rat.castHom ℂ)
  have key : is_semisimple_ad_of_commuting T₁ - (intermediate_field_of_polynomial_hypotheses c₀ + (2 : ℂ)⁻¹ • tensor_power_pairing ℂ (intermediate_field_of_polynomial_hypotheses b₀) (exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T₁))) =
      is_semisimple_ad_of_commuting T₀ - (intermediate_field_of_polynomial_hypotheses c₀ + (2 : ℂ)⁻¹ • tensor_power_pairing ℂ (intermediate_field_of_polynomial_hypotheses b₀) (exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T₀))) +
      (2 : ℂ)⁻¹ • tensor_power_pairing ℂ (intermediate_field_of_polynomial_hypotheses (γ₁ * b₀ + b₁ - b₀)) (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio γ₁ * (elliptic_quotient_parameter T₀ - exists_positive_trace_ratio b₀))) +
      intermediate_field_of_polynomial_hypotheses ((2 : ℚ)⁻¹ • (c₁ + tensor_power_pairing ℚ b₁ (γ₁ * b₀) - tensor_power_pairing ℚ b₀ (γ₁ * b₀ + b₁))) := by
    rw [eval_sum_smul_basis, ev, show toR γ₁ = exists_positive_trace_ratio γ₁ from rfl]
    simp only [adjoint_vanishing_relation, real_matrix_map_mul, matrix_transform_sub, complexify_rational_matrix, rational_matrix_lift_add, matrix_map_sub, matrix_lift_mul_2, complexify_matrix_rat_smul, rational_matrix_bound_of_similitude, Matrix.mul_sub, map_add, map_sub,
      LinearMap.add_apply, LinearMap.sub_apply, tensor_power_pairing_invariant blo_104, bilinear_self_eq_zero, Rat.cast_inv, Rat.cast_ofNat]
    module
  have iterate_ack_le_higher_ack := add_mem a3 (Submodule.smul_mem _ (2 : ℂ)⁻¹ iterate_two_pow_le_ack)
  rw [key] at hf ⊢
  refine add_mem iterate_ack_le_higher_ack (map_mem_matrix_span ℂ ?_)
  by_contra hn
  obtain ⟨l, h_loc_21460, h_loc_14838, h_lt_204⟩ := (h₃ N).2 L _ witt_pullback hn
  have d := one_le_denominator_mul_norm l _ (2 * (q * q)) (by positivity) (by
    have := (((h_mem_2316.smul q).smul q).add ((generated_tensor_power_pairing hb (h_loc_22488.mul hI)).smul q)).fg_adjoin_and_is_transcendence_basis (generated_tensor_power_pairing hI ((h_loc_22488.mul hI).add (hb.smul q)))
    convert this using 1
    simp only [Matrix.mul_smul, map_add, map_smul, LinearMap.smul_apply]
    push_cast
    module) h_loc_14838
  have s2 := exists_computable_phase_bound _ (X ^ 3 * X ^ 14) (hem.2.thi_100 l)
    (fun T hT => norm_matrix_pairing_le_cube hX (by positivity) hr hr (normalized_inverse_mono h_loc_21460 delta_le_initial_mul_pow_two) (hfb T hT).2) fun T hT => vanishing_on_extended_matrix_subspace h_lt_204 _ (taylor_coeff_vanishing_transfer T hT).2
  rw [hf, map_sub, map_add, vanishing_on_extended_matrix_subspace h_lt_204 _ iterate_ack_le_higher_ack, vanishing_on_extended_matrix_subspace h_lt_204 _ (Submodule.smul_mem _ _ (pairing_mem_extend ht.2.2.2 le_one_sub_inv_mul (lie_comparison_of_sequence_inclusion f))),
    zero_add, sub_zero] at s2
  refine small 20 le_rfl (d.trans ((mul_le_mul (b := X * (X * X)) ?_ s2 (norm_nonneg _) (by positivity)).trans
    (le_of_eq (by ring))))
  push_cast
  gcongr
end is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3
end
section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3
open Matrix Complex SiegelGeometry Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data HasComplexityBound ArithmeticHypotheses SplitLieQuotient Inv_100 GeneratedSublattice Eqv conjugate_germ_representation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open SiegelGeometry.weighted_degree_sequence_condition.G
theorem exists_rational_mesh (c₀ p R₀ : ℕ) (hR₀ : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) (k₁ : c₀ ≤ R₀) (k₂ : p ≤ R₀) : ∃ m c : ℕ, m ≤ PolynomialMatrix_4.E 1 R₀ ∧ c ≤ PolynomialMatrix_4.E 1 R₀ ∧
    ∀ Y Z R : ℝ, 2 ≤ Y → Y ≤ Z → Real.exp (-Y) ≤ R → ∃ Q J : ℕ, 0 < Q ∧ J ≤ Q ∧
    (∀ j < J, (j : ℝ) / Q ≤ R / 18) ∧ (Y + Real.log Q) ^ c₀ ≤ Z ^ c ∧ (Y + Real.log Q) ^ c₀ ≤ Real.exp Z ^ (m + 1) ∧
    (Real.exp Z ^ (m + 1)) ^ p * Real.exp Z ≤ J := by
  obtain ⟨k, k₃, hk⟩ := weighted_degree_sequence_condition.exists_linear_le_two_pow_1 (c₀ * p) (c₀ * p + p + 7)
  obtain ⟨D, hD⟩ : ∃ D, D = ((k + 1) * c₀ + 1) * p + 1 := ⟨_, rfl⟩
  have h_loc_21879 : (D + 6 : ℝ) ≤ 2 ^ k := by
    have : D + 6 ≤ 2 ^ k := le_trans (le_of_eq (by rw [hD]; ring)) hk
    exact_mod_cast this
  obtain ⟨c, k₄, hc⟩ := PolynomialMatrix_4.exists_pow_bound ((D + 6) ^ c₀) c₀
  refine ⟨(k + 1) * c₀, c, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 k₁)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 k₂)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 0) hR₀ ?_)
    rw [k₃]
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 k₁)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 k₂)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 0) hR₀ ?_)
    rw [k₄, hD, k₃]
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun Y Z R hY h_loc_1991 def_100 => ?_⟩
  clear k₁ k₂ k₃ k₄ hR₀
  have hR : 0 < R := (Real.exp_pos _).trans_le def_100
  set E := Real.exp Z with hle_121
  have h_loc_11651 : Z + 1 ≤ E := Real.add_one_le_exp Z
  have number_field_polynomial_4 : 1 ≤ E := by linarith
  have hYE : Real.exp Y ≤ E := Real.exp_le_exp.2 h_loc_1991
  set q := ⌈18 * E⌉₊ with hq
  set J := ⌈E ^ D⌉₊ with blo_104
  have bracket_quadratic_form_le : 18 * E ≤ q := Nat.le_ceil _
  have q0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  have complex_block_matrix : 0 < J := Nat.ceil_pos.2 (by positivity)
  have h_ne_zero_368 : (0 : ℝ) < (q * J : ℕ) := by exact_mod_cast mul_pos q0 complex_block_matrix
  have hQ : Real.log (q * J : ℕ) ≤ (D + 5) * Z := by
    have definable_formula_exists_arrays : (q : ℝ) ≤ E ^ 4 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have h4 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [pow_succ]
      nlinarith
    have mutual_dependence_and_separation_1 : (J : ℝ) ≤ E ^ (D + 1) := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ E ^ D by positivity)).le
      have h4 : 1 ≤ E ^ D := one_le_pow₀ number_field_polynomial_4
      rw [pow_succ]
      nlinarith
    rw [Real.log_le_iff_le_exp h_ne_zero_368, show (D + 5 : ℝ) = (4 + (D + 1) : ℕ) by push_cast; ring, Real.exp_nat_mul,
      pow_add, Nat.cast_mul]
    exact mul_le_mul definable_formula_exists_arrays mutual_dependence_and_separation_1 (Nat.cast_nonneg _) (by positivity)
  have le_one_sub_inv_mul : (Y + Real.log (q * J : ℕ)) ^ c₀ ≤ ((D + 6) * Z) ^ c₀ :=
    pow_le_pow_left₀ (add_nonneg (by linarith) (Real.log_natCast_nonneg _)) (by linarith) _
  refine ⟨q * J, J, mul_pos q0 complex_block_matrix, Nat.le_mul_of_pos_left J q0, fun j hj => ?_, le_one_sub_inv_mul.trans ?_, le_one_sub_inv_mul.trans ?_, ?_⟩
  · have h4 : 1 ≤ R * E := by
      have : Real.exp (-Y) * Real.exp Y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact this.ge.trans (mul_le_mul def_100 hYE (Real.exp_pos _).le hR.le)
    have h5 : (j : ℝ) ≤ J := by exact_mod_cast hj.le
    rw [div_le_iff₀ h_ne_zero_368, Nat.cast_mul, ← mul_assoc]
    refine h5.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    nlinarith
  · rw [mul_pow]
    exact hc Z (by linarith)
  · refine le_trans ?_ (pow_le_pow_right₀ number_field_polynomial_4 (Nat.le_succ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) ?_ _
    rw [pow_succ]
    exact mul_le_mul (h_loc_21879.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) (by linarith) (by linarith)
      (by positivity)
  · rw [← pow_mul, ← pow_succ, ← hD]
    exact Nat.le_ceil _
theorem exists_bounded_lie_exponent (dot_product_singleton_words : matrix_translation_half_bound) (linear_independence_eq : analytic_continuity_condition_11) (analytic_compatibility : analytic_continuation_condition_5) (ms : polynomial_finite_index_span_bounds) (g r : ℕ) (c : ℝ) (hc : 0 < c) (R₀ : ℕ)
    (hF₀ : OrthogonalTripotentDecomposition (g + r) R₀) (hc₀ : c⁻¹ ≤ R₀) : ∃ e : ℕ, e ≤ PolynomialMatrix_4.E 25 R₀ ∧
    ∀ (𝔩 : Lie (g + r)) T N, period_matrix_bound_3 c T → is_admissible_matrix.lie_subspace_compatible 𝔩 T → is_admissible_matrix.SmallRangeSequence 𝔩 T → PolynomialExpressionBound 𝔩 N →
      ∃ q v₀ s₀ 𝔥 U L, MonodromySubspaceConditions ((N + 2) ^ e) q v₀ s₀ 𝔥 U L 𝔩 := by
  obtain ⟨e, k₁, he⟩ := ms g r c hc R₀ hF₀.exi_138 hF₀.matrix_evaluations_eq_on_domain hF₀.r hc₀
  refine ⟨e, k₁, fun 𝔩 T N h1 h2 h3 h4 => ?_⟩
  obtain ⟨q, v₀, s₀, h_arg_6425, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7, iterate_ack_six_le_ack_eight, hierarchy_le_of_domain_vector, h_le_4510, h_loc_24500⟩ := he 𝔩 T N h1 h2 h4
  have hα : map_matrix_projector_formulas (rel_index_bound_and_finite_cover 1 (projective_realization_bound q v₀) (projective_realization_bound q s₀)) := (((dot_product_singleton_words g r).1 ℚ).1 _).2 ⟨1, one_mem _, _, _, (a3.map _).smul _, rfl⟩
  have hu : IsUnit (rel_index_bound_and_finite_cover 1 (projective_realization_bound q v₀) (projective_realization_bound q s₀)).det := SymplecticGroup.symplectic_det hα.1
  have h_loc_15340 : SiegelGeometry.RationalAndLocalMatrixData (rel_index_bound_and_finite_cover 1 (projective_realization_bound q v₀) (projective_realization_bound q s₀)) h_arg_6425 𝔩 := iterate_ack_le_higher_ack
  have evr_100 := (((linear_independence_eq g r _ (linear_independence_eq g r _ hα).1).2.2.2 𝔩 h_arg_6425 fun A => by
    rw [h_loc_15340, nonsing_inv_nonsing_inv _ hu, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu,
      Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]).2.2 T h1.1).2.1 h3
  obtain ⟨blm_100, -, def_100, -⟩ := (analytic_compatibility g r T h1.1).2.2.1 h_arg_6425 evr_100.2.1 a7
  exact ⟨q, v₀, s₀, _, _, _, a1, a2, a3, fun i j => by exact_mod_cast le_one_sub_inv_mul i j, fun i j => by exact_mod_cast iterate_two_pow_le_ack i j, blm_100,
    def_100 (iterate_ack_six_le_ack_eight h3) ▸ h_loc_15340, hierarchy_le_of_domain_vector, h_le_4510, h_loc_24500⟩
theorem analytic_compatibility_of_reduction (red : analytic_polynomial_condition_70) (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (tensor_valuation_bound : holds_for_admissible_forms.continuous_derivative_bound_3) (polynomial_differentiation : weighted_degree_sequence_condition.symmetric_comparison_on_ball) (valuation_aeval_eq_one_map : weighted_degree_sequence_condition.analytic_differential_hypothesis_2) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (core_condition_22 : analytic_continuity_condition_1)
    (linear_independence_eq : analytic_continuity_condition_11) (analytic_compatibility : analytic_continuation_condition_5) (ms : polynomial_finite_index_span_bounds) (differential_bound_of_generators : normalizer_and_conjugation_compatibility) (exists_uniform_lattice_bound_1 : analytic_specialization_bound) (norm_leading_coeff_mul_le : period_action_inverse_data_bounds) (submodule_bound_of_analytic_estimates : analytic_evaluation_property_1) (lie_102 : intermediate_field_condition_18) : analytic_polynomial_bound_23 := by
  classical
  intro g r c₀ R₀ hF₀ k₀
  obtain ⟨c, k₁, hc, h_loc_10644⟩ := red g R₀ hF₀.exi_138 hF₀.matrix_evaluations_eq_on_domain
  obtain ⟨_, -, hE⟩ := valuation_aeval_eq_one_map (g + r)
  obtain ⟨coordinate_transform, k₂, hB⟩ := exists_uniform_lattice_bound_1 g r R₀ hF₀
  obtain ⟨projection_relations_vanish, k₃, hR⟩ := norm_leading_coeff_mul_le g r c hc _ (hF₀.up 1) k₁
  obtain ⟨leibniz_defect_le_1, k₄, hM⟩ := exists_bounded_lie_exponent dot_product_singleton_words linear_independence_eq analytic_compatibility ms g r c hc _ (hF₀.up 1) k₁
  obtain ⟨e, hle_110, s1, s2⟩ := submodule_bound_of_analytic_estimates g r R₀ hF₀
  obtain ⟨assemble_modular_levels, h_loc_502, hC⟩ := lie_102 (power_series_order_ideal (g + r)) (power_series_order_ideal (g + r)) R₀ hF₀.exi_138 (by
    rw [Fintype.card_sum, Fintype.card_fin]; exact hF₀.sq)
  obtain ⟨a1, harnack_imaginary_part⟩ : ∃ a, a = 2 * (coordinate_transform + 1) * projection_relations_vanish + 2 * leibniz_defect_le_1 := ⟨_, rfl⟩
  obtain ⟨a3, analytic_germ_condition_holds⟩ : ∃ a, a = ((a1 + 1 + 2) * (e + 1) + 2) * (e + 1) := ⟨_, rfl⟩
  have h_loc_11798 : a3 ≤ PolynomialMatrix_4.E 27 R₀ := (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 26) k₂)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 26) (block_sum_equiv k₃))
    have blm_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 26) (block_sum_equiv k₄))
    have def_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 26) hle_110)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 26) hF₀.exi_138 ?_)
    rw [analytic_germ_condition_holds, harnack_imaginary_part]
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible exact blm_100 _
      | with_reducible exact def_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done))
  obtain ⟨m, c1, h_arg_6719, h_arg_821, hp⟩ := exists_rational_mesh c₀ ((a3 + 2) * assemble_modular_levels) (PolynomialMatrix_4.E 27 R₀) (hF₀.exi_138.E 27) (PolynomialMatrix_4.exists_alg_hom_of_relations 27 k₀) (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 26) k₂)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 26) (block_sum_equiv k₃))
    have blm_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 26) (block_sum_equiv k₄))
    have def_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 26) hle_110)
    have par_102 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 26) h_loc_502)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 26) hF₀.exi_138 ?_)
    rw [analytic_germ_condition_holds, harnack_imaginary_part]
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible exact blm_100 _
      | with_reducible exact def_100 _
      | with_reducible exact par_102 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done))
  obtain ⟨c2, k', h2⟩ := PolynomialMatrix_4.exists_pow_bound (((m + 1) * a3 : ℕ) : ℝ) 1
  refine ⟨c1 + c2, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 28) h_loc_11798)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 28) (block_sum_equiv h_arg_6719))
    have blm_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 28) (block_sum_equiv h_arg_821))
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 28) hF₀.exi_138 ?_)
    rw [k']
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible exact blm_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun Γ _ ρ π 𝒯 A a lam Y Z δ D hδ hb h_loc_1991 => ?_⟩
  clear k₀ k₁ k₂ k₃ k₄ hle_110 h_loc_502 h_loc_11798 h_arg_6719 h_arg_821 k' hF₀
  obtain ⟨evr_100, blm_100, def_100⟩ := D.base
  have hY := D.two
  have map_zeta_ratio : 1 ≤ Z := by linarith
  obtain ⟨Q, J, q0, bracket_quadratic_form_le, ht, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data⟩ := hp Y Z a.R hY h_loc_1991 def_100
  have h_loc_11651 := Real.add_one_le_exp Z
  have x1 : Real.exp Z ≤ Real.exp Z ^ (m + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have deformed_anticommutator : (Real.exp Z ^ (m + 1)) ^ a3 ≤ Real.exp (Z ^ (c1 + c2)) := by
    rw [← pow_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
    have := h2 Z (by linarith)
    rw [pow_one] at this
    exact this.trans (pow_le_pow_right₀ map_zeta_ratio (by omega))
  generalize Real.exp Z ^ (m + 1) = X at eva_104 definable_exists_finite_coefficient_data x1 deformed_anticommutator
  have hX : 2 ≤ X := by linarith
  have hYX : Real.exp Y ≤ X := (Real.exp_le_exp.2 h_loc_1991).trans x1
  have st : ∀ (N k l : ℕ), (N : ℝ) ≤ X ^ k → (((N + 2) ^ l : ℕ) : ℝ) ≤ X ^ ((k + 2) * l) := fun N k l h => by
    have h1 : 1 ≤ X ^ k := one_le_pow₀ (by linarith)
    have h2 := double_pow_le_succ hX k
    have h3 := double_pow_le_succ hX (k + 1)
    push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) l
  have term_le_of_neg_translate : ∀ N : ℕ, N ≤ (N + 2) ^ (e + 1) ∧ (N + 2) ^ e ≤ (N + 2) ^ (e + 1) := fun N =>
    ⟨(Nat.le_add_right N 2).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _), Nat.pow_le_pow_right (by omega) (by omega)⟩
  obtain ⟨exists_symplectic_action_with_shift, n1, power_growth_estimate_of_le_pow⟩ : ∃ N : ℕ, X ^ a1 ≤ N ∧ (N : ℝ) ≤ X ^ (a1 + 1) :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans
      (le_trans (by linarith [one_le_pow₀ (n := a1) (show (1 : ℝ) ≤ X by linarith)]) (double_pow_le_succ hX a1))⟩
  have polynomial_bound_by_sixth_power := st _ _ (e + 1) (st exists_symplectic_action_with_shift _ (e + 1) power_growth_estimate_of_le_pow)
  rw [← analytic_germ_condition_holds] at polynomial_bound_by_sixth_power
  have eight_mul_sq_le_add_three_cube := (term_le_of_neg_translate exists_symplectic_action_with_shift).1
  have mixed_sum_le_cube := (term_le_of_neg_translate ((exists_symplectic_action_with_shift + 2) ^ (e + 1))).1
  have hnm : ∀ j : ℕ, ‖(j : ℂ) / Q - a.c‖ = (j : ℝ) / Q := fun j => by
    rw [blm_100, sub_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have key : ∀ j < J, exists_bounded_eval_multiple lam (a.β (j / Q)) ∈ 𝒯 ∧
      finite_index_span_condition (arithmetic_lie_lift ⊥ (arithmeticAction_1 δ.1 (exists_bounded_eval_multiple lam (a.β (j / Q))))).toSubmodule (((exists_symplectic_action_with_shift + 2) ^ (e + 1) + 2) ^ (e + 1)) ∧
      ∃ (N : ℕ) (γ : GermExpressionBound (g + r)), (N : ℝ) ≤ Z ^ (c1 + c2) ∧ PolynomialExpressionBound (arithmetic_lie_lift ⊥ (exists_bounded_eval_multiple lam (a.β (j / Q)))) N ∧ laurent_series_compatible γ ∧ has_normalized_inverse_data exists_symplectic_action_with_shift γ.1 ∧
        has_normalized_inverse_data exists_symplectic_action_with_shift γ⁻¹.1 ∧ ∃ q v₀ s₀ 𝔥 U L, MonodromySubspaceConditions exists_symplectic_action_with_shift q v₀ s₀ 𝔥 U L (arithmetic_lie_lift ⊥ (arithmeticAction_1 γ.1 (arithmeticAction_1 δ.1 (exists_bounded_eval_multiple lam (a.β (j / Q)))))) := by
    intro j hj
    have t1 := ht j hj
    have t0 : 0 ≤ (j : ℝ) / Q := by positivity
    have hlo_118 := evr_100.1
    obtain ⟨m1, N, h_loc_23591, h_le_4384⟩ := D.pairing_bound_of_geometric_decay j Q q0 (hj.le.trans bracket_quadratic_form_le) (by linarith)
    have hball : (j : ℂ) / Q ∈ ball a.c a.R := by rw [mem_ball, dist_eq_norm, hnm]; linarith
    have ok := chart_estimate_of_coordinate_action deriv_eq_sub_base_value tensor_valuation_bound evr_100 δ
    have e1 : Eqv ((a.R + ‖(j : ℂ) / Q - a.c‖) / (a.R - ‖(j : ℂ) / Q - a.c‖)) (sym (act_on_analytic_coordinates δ (a.β a.c)))
      (sym (act_on_analytic_coordinates δ (a.β (j / Q)))) := polynomial_differentiation _ _ ok _ hball
    have wei_121 : sym (act_on_analytic_coordinates δ (a.β a.c)) ∈ exi_130 _ := ok.2.2 (mem_ball_self hlo_118)
    have tez_100 : act_on_analytic_coordinates δ (a.β (j / Q)) ∈ weight_submonoid _ := ok.2.2 hball
    rw [hnm] at e1
    have e2 := ((hE _ wei_121).2.2.2 _ tez_100).2
    have spe_100 := (e2 2 one_le_two ((e2 _ (by rw [le_div_iff₀ (by linarith)]; linarith) e1).2.1 2 (by
      rw [div_le_iff₀ (by linarith)]; linarith))).2.2.2.2.1 _ (blm_100 ▸ hb)
    have hX2 : 2 * X ≤ X ^ 2 := by nlinarith
    obtain ⟨u1, -, mem_subfield_of_algebraic_sequence⟩ := hB lam _ tez_100
    have triple_sub_one_mul_eq_zero := (mem_subfield_of_algebraic_sequence (X ^ 2) (by linarith) (by linarith [D.sz]) (normalized_inverse_mono spe_100 (by linarith))).2
    rw [(hB lam _ (evr_100.2.2 hball)).2.1 δ hδ] at u1 triple_sub_one_mul_eq_zero
    obtain ⟨γ, hγ, hr⟩ := (ad_cube_apply_eq_ad_apply g r).2.2.2.2.2.2 c h_loc_10644 _ u1
    have up : (X ^ 2) ^ coordinate_transform ≤ (X ^ 2) ^ (coordinate_transform + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
    obtain ⟨g1, g2⟩ := hR _ u1 γ ((X ^ 2) ^ (coordinate_transform + 1))
      (le_trans (by linarith) (le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)))
      ⟨normalized_inverse_mono triple_sub_one_mul_eq_zero.1 up, normalized_inverse_mono triple_sub_one_mul_eq_zero.2.1 up, normalized_inverse_mono triple_sub_one_mul_eq_zero.2.2 up⟩ hγ hr
    have valuation_sum_mul_le_1 : ((X ^ 2) ^ (coordinate_transform + 1)) ^ projection_relations_vanish ≤ exists_symplectic_action_with_shift := by
      rw [← pow_mul, ← pow_mul, ← mul_assoc]
      exact (pow_le_pow_right₀ (by linarith) (by omega)).trans n1
    have derivation_coordinate_eq_sum := (differential_bound_of_generators g r _ (D.mem m1)).2.2.2 δ hδ
    have h_loc_2074 := (differential_bound_of_generators g r _ u1).2.2.2 γ hγ
    have map_zeta_ratio_inv_action := ((linear_independence_eq g r _ ((dot_product_singleton_words g r).2.2.1 γ hγ).1).2.2.2 _ _ h_loc_2074).1 γ rfl N
      (((linear_independence_eq g r _ ((dot_product_singleton_words g r).2.2.1 δ hδ).1).2.2.2 _ _ derivation_coordinate_eq_sum).1 δ rfl N h_loc_23591)
    have ad := (differential_bound_of_generators g r _ hr.1).1
    obtain ⟨q, v₀, s₀, 𝔥, U, L, hG⟩ := hM _ _ N hr (((core_condition_22 g r).2.2 _ hr.1).2.2.1 _ ad).1 ad map_zeta_ratio_inv_action
    have hG' := hG.mono (show (N + 2) ^ leibniz_defect_le_1 ≤ exists_symplectic_action_with_shift by
      have : ((N : ℝ) + 2) ^ leibniz_defect_le_1 ≤ exists_symplectic_action_with_shift := by
        refine le_trans ?_ ((pow_le_pow_right₀ (by linarith) (show 2 * leibniz_defect_le_1 ≤ a1 by omega)).trans n1)
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      exact_mod_cast this)
    have integer_ring_criterion_of_saturation : (exists_symplectic_action_with_shift : ℝ) ≤ ((exists_symplectic_action_with_shift + 2) ^ (e + 1) : ℕ) := Nat.cast_le.2 eight_mul_sq_le_add_three_cube
    exact ⟨m1, finite_index_span_condition_mono (s2 _ γ _ _ (normalized_inverse_mono g1 (valuation_sum_mul_le_1.trans integer_ring_criterion_of_saturation)) (normalized_inverse_mono g2 (valuation_sum_mul_le_1.trans integer_ring_criterion_of_saturation)) h_loc_2074
      (finite_index_span_condition_mono (s1 _ _ _ _ _ _ _ _ hG') (term_le_of_neg_translate exists_symplectic_action_with_shift).2)) (term_le_of_neg_translate _).2, N, γ,
      (h_le_4384.trans definable_formula_exists_arrays).trans (pow_le_pow_right₀ map_zeta_ratio (by omega)), h_loc_23591, hγ, normalized_inverse_mono g1 valuation_sum_mul_le_1, normalized_inverse_mono g2 valuation_sum_mul_le_1, _, _, _, _, _, _, hG'⟩
  obtain ⟨𝒰, u1, mem_subfield_of_algebraic_sequence⟩ := (hC (((exists_symplectic_action_with_shift + 2) ^ (e + 1) + 2) ^ (e + 1))).1
  obtain ⟨W, -, hW⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := Finset.range J)
    (f := fun j : ℕ => (arithmetic_lie_lift ⊥ (arithmeticAction_1 δ.1 (exists_bounded_eval_multiple lam (a.β (j / Q))))).toSubmodule) (t := 𝒰) (b := Real.exp Z)
    (fun j hj => mem_subfield_of_algebraic_sequence _ (key j (Finset.mem_range.1 hj)).2.1) ⟨⊥, mem_subfield_of_algebraic_sequence _ bot_le⟩ (by
      rw [Finset.card_range, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 u1).trans (st _ _ assemble_modular_levels polynomial_bound_by_sixth_power)) (Real.exp_pos _).le).trans definable_exists_finite_coefficient_data)
  obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ := Finset.card_pos.1 (Nat.cast_pos.1 ((Real.exp_pos Z).trans_le hW))
  refine ⟨arithmetic_lie_lift ⊥ (arithmeticAction_1 δ.1 (exists_bounded_eval_multiple lam (a.β (eventually_eq_of_equal_invariants / Q)))), Finset.map ⟨fun j : ℕ => (j : ℂ) / Q, fun i j h => by
    exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 q0.ne')).1 h⟩ _, by rw [Finset.card_map]; exact hW, fun t h => ?_⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
  obtain ⟨f1, f2⟩ := Finset.mem_filter.1 hj
  obtain ⟨map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := Finset.mem_filter.1 hj0
  obtain ⟨shifted_commutator_sandwich_eq_zero, -, N, γ, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, card_orthogonal_set_le, q, v₀, s₀, 𝔥, U, L, differential_generating_system_seven⟩ := key j (Finset.mem_range.1 f1)
  have curve_point_bound_of_auxiliary_bounds : (exists_symplectic_action_with_shift : ℝ) ≤ (((exists_symplectic_action_with_shift + 2) ^ (e + 1) + 2) ^ (e + 1) : ℕ) := Nat.cast_le.2 (eight_mul_sq_le_add_three_cube.trans mixed_sum_le_cube)
  exact ⟨by rw [mem_closedBall, dist_eq_norm]; exact (hnm j).trans_le (ht j (Finset.mem_range.1 f1)), shifted_commutator_sandwich_eq_zero,
    LieSubalgebra.toSubmodule_injective (f2.trans lie_bracket_matrix_intertwine.symm), N, _, γ, mul_106, polynomial_bound_by_sixth_power.trans deformed_anticommutator, ad_mul_vec_eq_inclusion_mul_ad_mul_projection,
    (key eventually_eq_of_equal_invariants (Finset.mem_range.1 map_ring_bifiltration_exp_mul_exp)).2.1, scaled_product_le_scaled_sq, normalized_inverse_mono connected_invariant_open_comparison curve_point_bound_of_auxiliary_bounds, normalized_inverse_mono card_orthogonal_set_le curve_point_bound_of_auxiliary_bounds, _, _, _, _, _, _, differential_generating_system_seven.mono (eight_mul_sq_le_add_three_cube.trans mixed_sum_le_cube)⟩
end is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3
end
section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3
open Matrix Complex SiegelGeometry Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data HasComplexityBound ArithmeticHypotheses SplitLieQuotient Inv_100 GeneratedSublattice Eqv conjugate_germ_representation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open SiegelGeometry.weighted_degree_sequence_condition.G
theorem differential_matrix_of_nondegeneracy (en : weighted_degree_sequence_condition.action_and_inverse_uniform_bounds) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (tensor_valuation_bound : holds_for_admissible_forms.continuous_derivative_bound_3) (valuation_aeval_eq_one_map : weighted_degree_sequence_condition.analytic_differential_hypothesis_2) (ch : weighted_degree_sequence_condition.analytic_matrix_condition_17) (prop : weighted_degree_sequence_condition.polynomial_derivative_condition_5) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound)
    (number_field_polynomial_data_2 : upper_half_plane_action_laws) (linear_independence_eq : analytic_continuity_condition_11) (differential_bound_of_generators : normalizer_and_conjugation_compatibility) (exists_uniform_lattice_bound_1 : analytic_specialization_bound) (fix : valuation_extension_hypothesis_5) (adm : matrix_differentiability_condition) (c1 : bounded_rational_tensor_realization) (c2 : arithmetic_matrix_compatibility) (analytic_matrix_submodule_bound : analytic_polynomial_bound_23) (finite_type_of_linear_independence : finite_index_family_15) :
    bounded_action_lie_lift_small_range := by
  intro g r c₀ R₀ hF₀ k₀
  obtain ⟨C, k₁, hC, hE⟩ := en g R₀ hF₀.exi_138 hF₀.matrix_evaluations_eq_on_domain
  obtain ⟨_, -, hle_121⟩ := valuation_aeval_eq_one_map (g + r)
  obtain ⟨coordinate_transform, k₂, hB⟩ := exists_uniform_lattice_bound_1 g r R₀ hF₀
  obtain ⟨c₁, k₃, h₁⟩ := c1 g r R₀ hF₀
  obtain ⟨c₂, k₄, h₂⟩ := c2 g r R₀ hF₀
  obtain ⟨isa_101, hle_110, hA⟩ := analytic_matrix_submodule_bound g r c₀ R₀ hF₀ k₀
  obtain ⟨c, h_loc_502, hc⟩ := weighted_degree_sequence_condition.bounded_integral_relation_of_rational.exists_power_bound_factorial (((c₁ + c₂) * (coordinate_transform + 1) * 2 : ℕ) : ℝ) (C + Fintype.card (power_series_order_ideal (g + r)) + 2 * c₁ + 8)
    (2 * c₁ + 3) (Nat.cast_nonneg _) (by clear * - hC; positivity) (by clear * - hC; positivity) isa_101
  refine ⟨c * isa_101, (by
    have exi_122 := fun j => PolynomialMatrix_4.abs_le_iterate.measure_singleton_eq_zero (j := j) (zero_le_one.trans hC) (PolynomialMatrix_4.le_exp_bound_of_le (k := 29) k₁)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 29) k₂)
    have blm_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 29) k₃)
    have def_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 29) k₄)
    have par_102 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 29) hle_110)
    have auxiliary_height_bound := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 29 hF₀.s)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 29) hF₀.exi_138 ?_)
    rw [h_loc_502, Fintype.card_sum, Fintype.card_fin]
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible exact blm_100 _
      | with_reducible exact def_100 _
      | with_reducible exact par_102 _
      | with_reducible exact auxiliary_height_bound _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun Γ _ ρ π 𝒯 A a lam Y δ D hδ hb => ?_⟩
  clear k₀ k₁ k₂ k₃ k₄ hle_110 h_loc_502 hF₀
  have hY := D.two
  obtain ⟨h_loc_1991, hnum⟩ := hc Y hY
  obtain ⟨𝔮, P, hP, szp_100⟩ := hA Γ ρ π 𝒯 A a lam Y (Y ^ c) δ D hδ hb h_loc_1991
  obtain ⟨t₀, ht₀⟩ : P.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 ((Real.exp_pos _).trans_le hP))
  obtain ⟨hball, hT₀, h_arg_11843, N, N', γ, hN, hN', h_loc_18029, hSp, hγ, g1, g2, q, v₀, s₀, 𝔥, U, L, hG⟩ := szp_100 t₀ ht₀
  refine ⟨_, hT₀, N, N', by rwa [pow_mul], by rwa [pow_mul], h_loc_18029, h_arg_11843 ▸ hSp,
    finite_type_of_linear_independence g r c₀ Γ ρ π 𝒯 A a lam Y D _ hT₀ ?_⟩
  obtain ⟨h_loc_2816, hc0, -⟩ := D.base
  obtain ⟨k, hk, hch⟩ := D.ch
  obtain ⟨k', hk'⟩ : ∃ k', k' = (c₁ + 1) * (k + 1) + 1 := ⟨_, rfl⟩
  have h_loc_4741 : (2 : ℝ) ^ k' ≤ Real.exp ((2 * c₁ + 3) * Y) := (weighted_degree_sequence_condition.bounded_integral_relation_of_rational.two_pow_le_exp k').trans (Real.exp_le_exp.2 (by
    have : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
    rw [hk']; push_cast; nlinarith))
  have hW : 0 ≤ (Y ^ c) ^ isa_101 := by positivity
  obtain ⟨B, eB⟩ : ∃ B, B = Real.exp (2 * ((Y ^ c) ^ isa_101 + (C + Fintype.card (power_series_order_ideal (g + r)) + 2 * c₁ + 8) * Y)) := ⟨_, rfl⟩
  obtain ⟨evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩ := exponential_parameter_bound_2 C _ _ Y c₁ k' N' hC (Nat.cast_nonneg _) hW hY h_loc_4741 hN' eB
  obtain ⟨n, n1, power_growth_estimate_of_le_pow⟩ : ∃ n : ℕ, n * 2 ^ k' ≤ P.card ∧ (1 / 4) ^ n * (B ^ (coordinate_transform + 1)) ^ (c₁ + c₂) ≤ 1 := by
    have hU : 0 ≤ (Y ^ c) ^ isa_101 + (C + Fintype.card (power_series_order_ideal (g + r)) + 2 * c₁ + 8) * Y := by positivity
    generalize (Y ^ c) ^ isa_101 + (C + Fintype.card (power_series_order_ideal (g + r)) + 2 * c₁ + 8) * Y = V at hU eB hnum
    refine ⟨⌈(((c₁ + c₂) * (coordinate_transform + 1) * 2 : ℕ) : ℝ) * V⌉₊, ?_, ?_⟩
    · have := (mul_le_mul (Nat.ceil_lt_add_one (by positivity)).le h_loc_4741 (by positivity) (by positivity)).trans
        (hnum.trans hP)
      exact_mod_cast this
    · have h1 := Nat.le_ceil ((((c₁ + c₂) * (coordinate_transform + 1) * 2 : ℕ) : ℝ) * V)
      generalize ⌈(((c₁ + c₂) * (coordinate_transform + 1) * 2 : ℕ) : ℝ) * V⌉₊ = n at h1 ⊢
      have h2 : (B ^ (coordinate_transform + 1)) ^ (c₁ + c₂) ≤ 4 ^ n := by
        rw [eB, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        refine (Real.exp_le_exp.2 (le_trans (le_of_eq (by push_cast; ring)) h1)).trans ?_
        rw [← mul_one (n : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) n
      calc _ ≤ (1 / 4 : ℝ) ^ n * 4 ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num
  clear eB hnum h_loc_4741 hN' hW hP
  have x1 : B ≤ B ^ (coordinate_transform + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have deformed_anticommutator : C * B ^ coordinate_transform * 1 ≤ B ^ (coordinate_transform + 1) := by
    rw [mul_one, pow_succ']; exact mul_le_mul_of_nonneg_right blm_100 (by positivity)
  have cubic_parameter_bound : B ^ coordinate_transform ≤ B ^ (coordinate_transform + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  have cont_diff_at_smul_fderiv_apply : ∀ e ≤ c₁ + c₂, (1 / 4) ^ n * (B ^ (coordinate_transform + 1)) ^ e ≤ 1 := fun e he =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) he) (by positivity)).trans power_growth_estimate_of_le_pow
  obtain ⟨γ₀, p0⟩ := exists_intertwining_of_laurent_compatibility dot_product_singleton_words hγ
  obtain ⟨δ₀, p1⟩ := exists_intertwining_of_laurent_compatibility dot_product_singleton_words hδ
  have pp := p0.mul exists_square_decomposition_of_quartic dot_product_singleton_words p1
  have field_extension_condition_holds_1 : ∀ t ∈ closedBall a.c (a.R / 18), a.β t ∈ weight_submonoid (g + r) := fun t ht =>
    h_loc_2816.2.2 (closedBall_subset_ball (by linarith [h_loc_2816.1]) ht)
  have wei_121 := h_loc_2816.2.2 (mem_ball_self h_loc_2816.1)
  have blo_104 : has_normalized_inverse_data (Fintype.card (power_series_order_ideal (g + r)) * (Fintype.card (power_series_order_ideal (g + r)) * (N' * Real.exp Y) * N'))
      (lift_paired_indices (act_on_analytic_coordinates (γ * δ) (a.β a.c))) := by
    rw [((deriv_eq_sub_base_value _).2.2.2 δ _ wei_121).2.2.2 γ, ((tensor_valuation_bound _).2.2 γ).2 _ ((deriv_eq_sub_base_value _).2.2.2 δ _ wei_121).2.1, hc0]
    exact normalized_inverse_data_mul_2 (normalized_inverse_data_mul_2 (normalized_inverse_cast_iff.2 g1) hb) (normalized_inverse_cast_iff.2 g2)
  have z0 : ∀ t ∈ P, is_admissible_matrix.SmallRangeSequence (arithmetic_lie_lift ⊥ (arithmeticAction_1 (γ * δ).1 (exists_bounded_eval_multiple lam (a.β t₀)))) (arithmeticAction_1 (γ * δ).1 (exists_bounded_eval_multiple lam (a.β t))) := fun t ht => by
    obtain ⟨-, a1, a2, -⟩ := szp_100 t ht
    obtain ⟨a3, le_one_sub_inv_mul⟩ := arithmetic_action_mem_and_mul exists_square_decomposition_of_quartic dot_product_singleton_words number_field_polynomial_data_2 hγ hδ (D.mem a1)
    obtain ⟨iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := arithmetic_action_mem_and_mul exists_square_decomposition_of_quartic dot_product_singleton_words number_field_polynomial_data_2 hγ hδ (D.mem hT₀)
    rw [le_one_sub_inv_mul, iterate_ack_le_higher_ack]
    exact small_range_action_1 exists_square_decomposition_of_quartic dot_product_singleton_words linear_independence_eq hγ ((differential_bound_of_generators g r _ iterate_two_pow_le_ack).2.2.2 γ hγ) (by rw [h_arg_11843, ← a2]; exact (differential_bound_of_generators g r _ a3).1)
  rw [← (arithmetic_action_mem_and_mul exists_square_decomposition_of_quartic dot_product_singleton_words number_field_polynomial_data_2 hγ hδ (D.mem hT₀)).2] at hG
  generalize γ * δ = κ at pp blo_104 z0 hG
  generalize γ₀ * δ₀ = infinite_place_bounds_1 at pp
  have pc : ∀ ω, int_102 (conjugate_germ_representation κ ρ ω) (conjugate_germ_representation infinite_place_bounds_1 π ω) := fun ω => (pp.mul exists_square_decomposition_of_quartic dot_product_singleton_words (D.admissible_on_group ω)).mul exists_square_decomposition_of_quartic dot_product_singleton_words (pp.exi_104 exists_square_decomposition_of_quartic dot_product_singleton_words)
  have complex_linear_part_basis : ∀ ω, arithmeticAction_1 (conjugate_germ_representation κ ρ ω).1 (arithmeticAction_1 κ.1 (exists_bounded_eval_multiple lam (a.β t₀))) = arithmeticAction_1 κ.1 (arithmeticAction_1 (ρ ω).1 (exists_bounded_eval_multiple lam (a.β t₀))) := fun ω => by
    rw [← (arithmetic_action_mem_and_mul exists_square_decomposition_of_quartic dot_product_singleton_words number_field_polynomial_data_2 (pc ω).1 pp.1 (D.mem hT₀)).2, ← (arithmetic_action_mem_and_mul exists_square_decomposition_of_quartic dot_product_singleton_words number_field_polynomial_data_2 pp.1 (D.admissible_on_group ω).1 (D.mem hT₀)).2,
      weighted_degree_sequence_condition.conjugate_germ_representation_apply, inv_mul_cancel_right]
  have finsupp_identity : ∀ w ∈ weight_submonoid (g + r), Eqv (3 * 2 ^ k') (sym (act_on_analytic_coordinates κ (a.β a.c))) (sym w) → coordinate_norm_bound_1 (B ^ coordinate_transform) (exists_bounded_eval_multiple lam w) := by
    intro w hw he
    have h1 : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ one_le_two
    exact ⟨(hB lam w hw).1, (hB lam w hw).2.2 B evr_100 (D.sz.trans def_100) (normalized_inverse_mono
      ((((hle_121 _ ((deriv_eq_sub_base_value _).2.2.2 κ _ wei_121).2.1).2.2.2 _ hw).2 _ (by linarith) he).2.2.2.2.1 _ blo_104) auxiliary_height_bound)⟩
  have up : ∀ T : WittCoordinateLift (g + r), coordinate_norm_bound_1 (B ^ coordinate_transform) T → coordinate_norm_bound_1 (B ^ (coordinate_transform + 1)) T := fun T h =>
    ⟨h.1, normalized_inverse_mono h.2.1 cubic_parameter_bound, normalized_inverse_mono h.2.2.1 cubic_parameter_bound, normalized_inverse_mono h.2.2.2.1 cubic_parameter_bound, normalized_inverse_mono h.2.2.2.2 cubic_parameter_bound⟩
  have h_diff_1 : ∀ i j, Differentiable ℂ fun w : invariant_forms_submodule (g + r) => exists_bounded_eval_multiple lam w i j := fun i j => by
    have : Differentiable ℂ fun w : invariant_forms_submodule (g + r) => sym w i j := by
      simp only [sym, Matrix.of_apply]
      split_ifs <;> exact differentiable_apply _
    exact this.add_const _
  have exists_computable_phase_bound : ∀ ω, GeneratedSublattice A (c₁ + 1) ω → coordinate_norm_bound_1 (B ^ coordinate_transform) (arithmeticAction_1 (conjugate_germ_representation κ ρ ω).1 (arithmeticAction_1 κ.1 (exists_bounded_eval_multiple lam (a.β t₀)))) ∧
      padic_matrix_polynomial_condition (arithmetic_lie_lift ⊥ (arithmeticAction_1 κ.1 (exists_bounded_eval_multiple lam (a.β t₀)))) (B ^ (coordinate_transform + 1)) ((1 / 4) ^ n)
        (arithmeticAction_1 (conjugate_germ_representation κ ρ ω).1 (arithmeticAction_1 κ.1 (exists_bounded_eval_multiple lam (a.β t₀)))) := fun ω hω => by
    have s1 := (ch _ k a h_loc_2816).2.2 Γ ρ A _ ω hch hω
    rw [← hk'] at s1
    obtain ⟨s2, mul_vec_eq_zero_of_det_ne_zero⟩ := ((ch _ k' a h_loc_2816).1 _ s1).2.2 _ _ ((tensor_valuation_bound _).2.2 κ).1 fun v wed_100 => ((deriv_eq_sub_base_value _).2.2.2 κ v wed_100).2.1
    have tez_100 := ((deriv_eq_sub_base_value _).2.2.2 (ρ ω) _ (field_extension_condition_holds_1 t₀ hball)).2.1
    rw [complex_linear_part_basis, ← (hB lam _ (field_extension_condition_holds_1 t₀ hball)).2.1 _ (D.admissible_on_group ω).1, ← (hB lam _ tez_100).2.1 κ pp.1]
    have determinant_product_equations_of_pos := finsupp_identity _ ((deriv_eq_sub_base_value _).2.2.2 κ _ tez_100).2.1 (prop _ k' 0 _ _ (fun _ => 0) 0 ∅ s2 (differentiable_const _) mul_vec_eq_zero_of_det_ne_zero
      (fun _ _ _ => norm_zero.le) (fun z hz => absurd hz (Finset.notMem_empty z)) (by simp) t₀ hball).2
    exact ⟨determinant_product_equations_of_pos, up _ determinant_product_equations_of_pos, fun F M hF hM h0 => (prop _ k' n _ _ (fun w => F (exists_bounded_eval_multiple lam w)) M P s2 (hF _ h_diff_1) mul_vec_eq_zero_of_det_ne_zero
      (fun w hw he => hM _ (up _ (finsupp_identity w hw he))) (fun t ht => ⟨(szp_100 t ht).1, h0 _ (by
        rw [weighted_degree_sequence_condition.map_beta_apply, (hB lam _ (field_extension_condition_holds_1 t (szp_100 t ht).1)).2.1 κ pp.1]; exact z0 t ht)⟩) n1 t₀ hball).1⟩
  have wd : ∀ ω ∈ A, GeneratedSublattice A (c₁ + 1) ω := fun ω hω => ⟨[ω], by simp, by simpa using hω, by simp⟩
  have v1 := (exists_computable_phase_bound 1 ⟨[], by simp, by simp, rfl⟩).1
  rw [map_one, one_matrix_action] at v1
  have s0 : is_admissible_matrix.local_component_lifting (arithmeticAction_1 κ.1 (exists_bounded_eval_multiple lam (a.β t₀))) ∈ exi_130 g := v1.1.right
  have F := weighted_degree_sequence_condition.germ_representation_image exists_square_decomposition_of_quartic D.pure fun _ => infinite_place_bounds_1
  have hm : ∀ T ∈ 𝒯, (fun _ => is_admissible_matrix.local_component_lifting (arithmeticAction_1 κ.1 T)) ∈ weighted_degree_sequence_condition.aeval_preserves_congruence (fun _ => infinite_place_bounds_1) '' ((fun T _ => is_admissible_matrix.local_component_lifting T) '' 𝒯) := fun T hT =>
    ⟨_, ⟨T, hT, rfl⟩, funext fun _ => (pp.local_component_lifting exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply (D.mem hT)).symm⟩
  have ad := adm g r _ _ 𝔥 U L _ ((hG.2.2.1.map _).smul _) hG.2.2.2.2.2.1 hG.2.2.2.2.2.2.1
  have pu := h₁ Γ (conjugate_germ_representation κ ρ) (conjugate_germ_representation infinite_place_bounds_1 π) _ A _ _ N' 𝔥 _ _ F D.gen (evr_100.trans x1) (par_102.trans x1) (fun ω hω => by
      obtain ⟨a1, -, a2, -⟩ := (exists_computable_phase_bound ω (wd ω hω)).1
      have a3 : is_admissible_matrix.local_component_lifting _ ∈ exi_130 g := a1.2
      rw [(pc ω).local_component_lifting exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply v1.1] at a2 a3
      have le_one_sub_inv_mul := (hE _ s0).1 (conjugate_germ_representation infinite_place_bounds_1 π ω)
      exact ⟨normalized_inverse_cast_iff.1 (normalized_inverse_mono (((hE _ s0).2.2.2 _ a3).1 _ 1 _ zero_le_one v1.2.2.1 a2 fun x => by
          rw [one_pow, one_mul]; exact (le_one_sub_inv_mul x).le) deformed_anticommutator),
        normalized_inverse_cast_iff.1 (normalized_inverse_mono (((hE _ a3).2.2.2 _ s0).1 _ 1 (integral_matrix_over_ring ℝ (conjugate_germ_representation infinite_place_bounds_1 π ω)⁻¹) zero_le_one a2 v1.2.2.1 fun x => by
          rw [one_pow, one_mul, ← le_one_sub_inv_mul, Matrix.mulVec_mulVec, integral_matrix_mul_inv, Matrix.one_mulVec]) deformed_anticommutator)⟩)
    hG.2.2.2.2.2.2.2.1 (fun T hT => ((ad T hT.1).1 hT).1) (z0 t₀ ht₀) (hm _ hT₀) (up _ v1)
    (fun ω => (pc ω).local_component_lifting exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply v1.1) (fun ω ⟨L, a1, a2⟩ => (exists_computable_phase_bound ω ⟨L, a1.trans (Nat.le_succ _), a2⟩).2)
    (by positivity) (cont_diff_at_smul_fderiv_apply _ (Nat.le_add_right _ _))
  intro ω hω
  have a1 := h₂ _ _ N' q v₀ s₀ 𝔥 U L _ _ _ (evr_100.trans x1) (par_102.trans x1) hG (z0 t₀ ht₀) (pc ω).1 (exists_computable_phase_bound ω (wd ω hω)).2
    (by rw [complex_linear_part_basis]; exact pu _ (hm _ (D.trace_span_of_paired_scalars ω _ hT₀))) (fun x hx => by
      rw [← (pc ω).2]
      refine fix g ((fun τ => τ false) '' _) _ x ⟨_, _, hm _ hT₀, rfl⟩ ?_ (F.four false ω) ?_ ?_
      · rintro _ ⟨τ, hτ, rfl⟩
        exact F.mem τ hτ false
      · rintro _ ⟨τ, hτ, rfl⟩
        exact ⟨_, F.trace_span_of_paired_scalars ω⁻¹ τ hτ, by rw [← map_inv]⟩
      · rintro _ ⟨τ, hτ, rfl⟩
        exact ad_mul_vec_eq_zero_of_mem hx (pu τ hτ).2.2) (by positivity) (cont_diff_at_smul_fderiv_apply _ (Nat.le_add_left _ _))
  have a2 := small_range_action_1 exists_square_decomposition_of_quartic dot_product_singleton_words linear_independence_eq (pp.exi_104 exists_square_decomposition_of_quartic dot_product_singleton_words).1 (rational_and_local_matrix_data_symm κ ((differential_bound_of_generators g r _ (D.mem hT₀)).2.2.2 κ pp.1)) a1
  rwa [complex_linear_part_basis, ← (arithmetic_action_mem_and_mul exists_square_decomposition_of_quartic dot_product_singleton_words number_field_polynomial_data_2 (pp.exi_104 exists_square_decomposition_of_quartic dot_product_singleton_words).1 pp.1 (D.mem (D.trace_span_of_paired_scalars ω _ hT₀))).2, inv_mul_cancel, one_matrix_action] at a2
end is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3
end
