import P.NormalizedInverseMono_M55979
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.weighted_degree_sequence_condition
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility)
open MvPolynomial (eval)
open SiegelGeometry.CompatibleRealComplexCoordinates
open is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3 (exists_bounded_eval_multiple BoundedGroupActionData residue_family)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem invariant_forms_of_witt_lift {G : ℕ} : Continuous (scalar_tower_polynomial_comparison : WittCoordinateLift G → invariant_forms_submodule G) := continuous_pi fun p => continuous_id.matrix_elem p.1.1 p.1.2

set_option maxHeartbeats 1000000 in
theorem analytic_condition_of_trace_nondegeneracy (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (tensor_valuation_bound : holds_for_admissible_forms.continuous_derivative_bound_3) (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) (pulled_back_operator_condition : analytic_differential_principle) (eventually_det_norm_controls_sum : holds_for_admissible_forms.analytic_regularity_hypothesis) (ht : kronecker_sum_representation_condition)
    (scaled_product_le_scaled_sq : holds_for_admissible_forms.intermediate_field_analyticity_2) (mon : holds_for_admissible_forms.lattice_pair_integral_polynomial_condition) (analytic_family_continuity : holds_for_admissible_forms.germ_subgroup_scalar_extension) (valuation_aeval_eq_one_map : analytic_differential_hypothesis_2) (ch : analytic_matrix_condition_17) (constant_prod_pow_pred_eq_one : analytic_derivative_hypothesis_2) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws)
    (card_budget_le : analytic_continuation_condition_4) (polynomial_condition_of_local_hypotheses : analytic_map_exponential_equivalence) (h_arg_12944 : polynomial_orbit_condition) (adjoin_image_eq_top_of_base_change : residue_family) : modular_branch_and_paired_action_bounds := by
  intro g r c₀ d _
  obtain ⟨c₁, polynomial_condition_of_local_hypotheses⟩ := polynomial_condition_of_local_hypotheses
  obtain ⟨c₂, g2⟩ := upper_lift_mem_of_bound l1 exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 g r
  obtain ⟨c₃, lift_compatibility_of_intertwining⟩ := upper_lift_mem_of_bound l1 exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 (g + g) (r + r)
  obtain ⟨c₄, adjoin_image_eq_top_of_base_change⟩ := adjoin_image_eq_top_of_base_change (g + g) (r + r) c₀
  obtain ⟨C, hC, bilinear_operation_bound⟩ := analytic_action_of_specialization exists_square_decomposition_of_quartic valuation_aeval_eq_one_map (g + r)
  obtain ⟨c, hc⟩ := power_bound_of_polynomial_growth c₀ c₁ (c₂ + c₃ + 1) c₄ C
  refine ⟨c, fun X e _ h S Γ ρ hX hz commuting_span_involution_bound => ?_⟩
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  obtain ⟨⟨π, hF⟩, ⟨π₂, hπ₂, hF₂⟩, h_monic_17⟩ := exists_paired_siegel_actions_and_conjugation_sum commuting_span_involution_bound exists_square_decomposition_of_quartic count_le_succ_height_mul_pi deriv_eq_sub_base_value tensor_valuation_bound h_le_2310 pulled_back_operator_condition eventually_det_norm_controls_sum ht scaled_product_le_scaled_sq mon analytic_family_continuity dot_product_singleton_words ad_cube_apply_eq_ad_apply card_budget_le h_arg_12944
  have hW : (1 : ℝ) ≤ X ^ c₁ := one_le_pow₀ (by linarith)
  obtain ⟨lam, homogeneous_pred⟩ : ∃ lam : ℝ, lam = X * X ^ c₁ := ⟨_, rfl⟩
  have height_linear_forms_le := fun p (hp : p ∈ S) => coordinate_growth_of_norm_le commuting_span_involution_bound ad_cube_apply_eq_ad_apply card_budget_le hp hW
  obtain ⟨s, y, n, β, eve_101, T, A, b, o, σ, a, k, P0, h_mem_2089, h_le_2645, h_loc_2816, hc0, hR, h_loc_7492, h_loc_17868, log_height_rat_cast_le_1, hgen, hk, hch, hE⟩ :=
    polynomial_condition_of_local_hypotheses _ _ d e X h S Γ (rescale_invariant_form (g := g + g) (r := r + r) (lam + 1)) Γ.subtype hX' commuting_span_involution_bound.size hz commuting_span_involution_bound.local_orbit_comparison commuting_span_involution_bound.conn commuting_span_involution_bound.finite_set_condition_6
      ⟨fun _ _ => analyticAt_id.add analyticAt_const, fun p hp h2 => show sym _ ∈ exi_130 _ by
        rw [sym_rescale_invariant_form, homogeneous_pred]; exact lift_mem_polynomial_cone (commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul p hp).1 (coordinate_condition_of_lift_mem (height_linear_forms_le p hp h2).1), fun γ p hp => by
        show _ = scalar_tower_polynomial_comparison (arithmeticAction_1 γ.1.1 (sym (rescale_invariant_form (g := g + g) (r := r + r) (lam + 1) p.2.1)))
        rw [sym_rescale_invariant_form, up, (arithmetic_action_mem_and_projection exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply (local_condition_of_analytic_continuation commuting_span_involution_bound card_budget_le γ) (commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul p hp).1).2.2 _ (scalar_identity_is_symm _)]
        rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = _ := ⟨_, rfl⟩
  replace hc := hc X Y hX' hY
  rw [← homogeneous_pred] at height_linear_forms_le hY
  have analytic_at_of_local_condition : 0 ≤ lam := by rw [homogeneous_pred]; positivity
  clear homogeneous_pred
  generalize (X : ℝ) ^ c₁ = W at *
  have v0 : 0 ≤ (X + W) ^ c₀ := by positivity
  obtain ⟨V₀, hV⟩ : ∃ V₀ : ℝ, V₀ = (X + W) ^ c₀ + lam + 1 := ⟨_, rfl⟩
  rw [← hV] at hY
  push_cast at hY
  have v2 : 0 ≤ c₂ * V₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have v3 : 0 ≤ c₃ * V₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have frame_residual : 0 ≤ Y ^ c₄ := pow_nonneg (by linarith) _
  have blm_100 : 2 ≤ Real.exp V₀ := by linarith [Real.add_one_le_exp V₀]
  have block_diagonal_adjoint : |lam + 1| ≤ Real.exp V₀ := by rw [abs_of_nonneg (by linarith)]; linarith [Real.add_one_le_exp V₀]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Real.exp (W + 2 * X + 2) := ⟨_, rfl⟩
  have shifted_commutator_sandwich_eq_zero : 1 ≤ K := hK ▸ Real.one_le_exp (by linarith)
  have com_109 : 0 ≤ K := by linarith
  have mul_106 : 1 ≤ K * K := one_le_mul_of_one_le_of_one_le shifted_commutator_sandwich_eq_zero shifted_commutator_sandwich_eq_zero
  have h_le_2659 : 1 ≤ K * K * (K * K) := one_le_mul_of_one_le_of_one_le mul_106 mul_106
  have exists_parity_witness : Real.exp W ≤ K := hK ▸ Real.exp_le_exp.2 (by linarith)
  have fin : C * Real.exp V₀ ^ c₂ * (K * K * (K * K)) ≤ 2 ^ X ^ c := by
    refine le_trans ?_ (family_count_of_projector_bound (t := C + c₂ * V₀ + 4 * (W + 2 * X + 2)) (by push_cast; linarith))
    rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, hK, ← Real.exp_add, ← Real.exp_add]
    gcongr
    · linarith [Real.add_one_le_exp C]
    · linarith
  let F : Bool → invariant_forms_submodule (configuration_permutation_subgroup g r) → invariant_forms_submodule (g + r) := fun j v => reindexed_term_comparison (reindex_sigma_of_admissible j) (rescale_invariant_form (g := g + g) (r := r + r) (lam + 1) v)
  have sF : ∀ j v, sym (F j v) = up (lam + 1) (affine_row_derivative j v) := fun j v => by
    simp only [F]; rw [sym_reindex, sym_rescale_invariant_form, upper_map_submatrix]; rfl
  have cF : ∀ j v, F j v = scalar_tower_polynomial_comparison (up (lam + 1) (affine_row_derivative j v)) := fun j v => by rw [← sF, ((deriv_eq_sub_base_value _).2.1 _).1]
  have estimate_of_bounded_index : ∀ j v, AnalyticAt ℂ (F j) v := fun j v => (analytic_at_reindex _ _).comp (analyticAt_id.add analyticAt_const)
  have mF : ∀ p ∈ S, ‖p.1‖ ≤ Real.exp W → ∀ j, up (lam + 1) (affine_row_derivative j p.2.1) ∈ exi_130 (g + r) := fun p hp h2 j =>
    lift_mem_polynomial_cone (real_specialization_mem_of_rat commuting_span_involution_bound card_budget_le hp j) (coordinate_condition_of_lift_mem ((height_linear_forms_le p hp h2).2 j))
  have upper_half_plane_twist : ∀ p ∈ S, ∀ (γ : Γ) j, up (lam + 1) (affine_row_derivative j (act_on_analytic_coordinates γ.1 p.2.1)) = arithmeticAction_1 (ρ j γ).1 (up (lam + 1) (affine_row_derivative j p.2.1)) :=
    fun p hp γ j => by
      rw [affine_row_action_equivariant commuting_span_involution_bound h_le_2310 card_budget_le γ hp, up, up, (arithmetic_action_mem_and_projection exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply ((commuting_span_involution_bound.grp γ).2.2 j) (real_specialization_mem_of_rat commuting_span_involution_bound card_budget_le hp j)).2.2 _ (scalar_identity_is_symm _)]
  have h_loc_5999 : ∀ i, ∀ u ∈ matrix_point_compatibility, (difference_eq_sum_self_pairings s y u, β i u) ∈ S := fun i => (P0.exists_integral_commutator_expansion i).2
  have hM := fun i j => constant_prod_pow_pred_eq_one (g + r) (eve_101 i) (fun u => F j (β i u).1) (ρ j (T i))
    (fun u hu => (estimate_of_bounded_index j _).comp (analytic_on_nhd_fst (P0.exists_integral_commutator_expansion i).1 u hu))
    (fun u hu => show sym _ ∈ exi_130 _ by rw [sF]; exact mF _ (h_loc_5999 i u hu) (h_mem_2089 u hu) j) (P0.eve_101 i).1 (representation_congruent_mod_four commuting_span_involution_bound j _)
    fun u hu => by
      rw [(P0.eve_101 i).2.2 u hu, act_on_analytic_coordinates, sF, cF]
      exact congrArg scalar_tower_polynomial_comparison (upper_half_plane_twist _ (h_loc_5999 i u hu) (T i) j)
  obtain ⟨h₀, n₀⟩ := h_loc_17868 0 (mem_ball_self h_loc_2816.1)
  have r₀ := log_height_rat_cast_le_1 0 1 one_pos zero_le_one
  rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at r₀
  choose α hα h_loc_24293 using (commuting_span_involution_bound.exists_uniform_integral_span_bound W (by linarith) _ h₀ r₀).2
  replace h_loc_24293 : ∀ j, has_normalized_inverse_data (Real.exp V₀) (transfer_invariant_valuation_predicate (arithmeticAction_1 (α j).1 (affine_row_derivative j (σ 0).1))) := fun j =>
    normalized_inverse_mono (h_loc_24293 j) (Real.exp_le_exp.2 (by linarith))
  have m₀ : ∀ j, affine_row_derivative j (σ 0).1 ∈ theta_coordinate_value_pow_four_transform g r := real_specialization_mem_of_rat commuting_span_involution_bound card_budget_le h₀
  have s₀ : ∀ j, up (lam + 1) (affine_row_derivative j (σ 0).1) ∈ exi_130 (g + r) := mF _ h₀ n₀
  have f₀ := fun j => g2 _ (m₀ j) lam _ (α j) (hα j) blm_100 block_diagonal_adjoint ((height_linear_forms_le _ h₀ n₀).2 j) (h_loc_24293 j)
  have h_loc_7268 : ∀ i j (κ : GermExpressionBound (g + r)), Eqv (K * K * (K * K)) (up (lam + 1) (affine_row_derivative j (σ 0).1))
      (arithmeticAction_1 κ.1 (up (lam + 1) (affine_row_derivative i (σ 0).1))) → has_normalized_inverse_data (2 ^ X ^ c) (α j * κ * (α i)⁻¹).1 := fun i j κ a =>
    normalized_inverse_mono (bilinear_operation_bound _ (s₀ i) _ (s₀ j) _ _ κ _ _ h_le_2659 (f₀ i) (f₀ j) a) fin
  have h_loc_6023 : ∀ i j, up (lam + 1) (affine_row_derivative j (β i I).1) ∈ exi_130 (g + r) := fun i => mF _ (h_loc_5999 i I identity_mem_compatible) (h_mem_2089 I identity_mem_compatible)
  have e1 : ∀ i j, Eqv K (up (lam + 1) (affine_row_derivative j (σ 0).1)) (up (lam + 1) (affine_row_derivative j (β i I).1)) := fun i j => by
    have := hE i _ (reindexed_term_comparison (reindex_sigma_of_admissible j)) (fun v _ => analytic_at_reindex _ v) (maps_to_weight_submonoid (injective_sigma_reindex j))
    rw [h_loc_7492] at this
    refine period_equiv_of_conjugate ?_ (s₀ j) (h_loc_6023 i j) exists_parity_witness
    rw [← sF, ← sF]; exact this
  have valuation_specialization_of_integral_generator : ∀ i, (eve_101 i : ℝ) ^ 2 + 4 ≤ K := fun i =>
    hK ▸ (pow_and_sq_le_exp 0 (eve_101 i) _ (by push_cast; linarith) (by linarith [(P0.eve_101 i).2.1])).2
  have e2 : ∀ i j b, witt_curve_condition (fun u => affine_row_derivative j (β i u).1) b → up (lam + 1) b ∈ exi_130 (g + r) ∧
      Eqv (K * K) (up (lam + 1) (affine_row_derivative j (σ 0).1)) (up (lam + 1) b) := fun i j b hb => by
    obtain ⟨a1, a2⟩ := scalar_tower_growth lam hb fun u hu => (height_linear_forms_le _ (h_loc_5999 i u hu) (h_mem_2089 u hu)).2 j
    have := (hM i j).2.2.2.2.2 (scalar_tower_polynomial_comparison (up (lam + 1) b)) ⟨show sym _ ∈ exi_130 _ by rwa [sym_of_symmetric a1.1], by
      simpa only [cF] using a2⟩
    rw [sF, sym_of_symmetric a1.1] at this
    exact ⟨a1, eqv_trans (e1 i j) (period_equiv_of_conjugate this (h_loc_6023 i j) a1
      (le_trans (by nlinarith [sq_nonneg ((eve_101 i : ℝ) - 2)]) (valuation_specialization_of_integral_generator i))) com_109 com_109⟩
  obtain ⟨δ, hδ, -, h_ne_zero_1125⟩ := (card_budget_le g r g r).2.1 _ _ (hα false) (hα true)
  have weighted_characteristic_integral : ∀ p ∈ S, arithmeticAction_1 δ.1 (sym p.2.1) = polynomial_sum_bound (arithmeticAction_1 (α false).1 (affine_row_derivative false p.2.1)) (arithmeticAction_1 (α true).1 (affine_row_derivative true p.2.1)) :=
    fun p hp => by rw [← h_ne_zero_1125 _ (real_specialization_mem_of_rat commuting_span_involution_bound card_budget_le hp false) _ (real_specialization_mem_of_rat commuting_span_involution_bound card_budget_le hp true), ← (commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul p hp).2]
  have sh : ∀ t, exists_bounded_eval_multiple (lam + 1) (a.β t) = sym (σ t).1 := fun t => by rw [h_loc_7492, exists_bounded_eval_multiple, sym_rescale_invariant_form, up_add_glue_neg_eq_self]
  obtain ⟨_, ⟨p, hp, rfl⟩, N, N', n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube⟩ := adjoin_image_eq_top_of_base_change Γ Γ.subtype π₂ ((fun p => sym p.2.1) '' S) A a (lam + 1) Y δ
    ⟨by linarith, block_diagonal_adjoint.trans (Real.exp_le_exp.2 (by linarith)), by rintro _ ⟨p, hp, rfl⟩; exact (commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul p hp).1,
      fun γ => ⟨local_condition_of_analytic_continuation commuting_span_involution_bound card_budget_le γ, hπ₂ γ⟩,
      by rintro γ _ ⟨p, hp, rfl⟩; exact ⟨_, commuting_span_involution_bound.local_orbit_comparison.der_100 γ.1 γ.2 p hp, sym_action_equivariant commuting_span_involution_bound h_le_2310 γ hp⟩, hF₂, by
        rintro U hU _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ x hx
        obtain ⟨n, c, γ, H⟩ := h_monic_17 p hp q hq
        rw [H x (hU x hx).1]
        exact sum_mem fun i _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨_, U.sub_mem ((hU x hx).2 (γ i)) hx, rfl⟩),
      hgen, ⟨h_loc_2816, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR⟩, ⟨k, by linarith, hch⟩, fun m Q hQ hm hlt => by
        obtain ⟨hξ, -⟩ := h_loc_17868 ((m : ℂ) / Q) (by
          rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
        have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
        obtain ⟨N, a1, a2⟩ := (commuting_span_involution_bound.exists_uniform_integral_span_bound _ (by linarith) _ hξ (log_height_rat_cast_le_1 m Q hQ hm)).1
        rw [sh]
        exact ⟨⟨_, hξ, rfl⟩, N, a1, a2.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩⟩ hδ (by
      have a1 := (arithmetic_action_mem_and_projection exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply hδ (commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul _ h₀).1).1
      have a2 := lift_compatibility_of_intertwining _ (commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul _ h₀).1 lam _ δ hδ blm_100 block_diagonal_adjoint (height_linear_forms_le _ h₀ n₀).1 (by
        rw [weighted_characteristic_integral _ h₀] at a1 ⊢
        rw [((card_budget_le g r g r).1 _ _).2.2 a1]
        exact normalized_inverse_combine (Real.exp_pos _).le (h_loc_24293 false) (h_loc_24293 true))
      show has_normalized_inverse_data _ (complex_of_rooted_direction_system (sym (act_on_analytic_coordinates δ (a.β 0))))
      rw [sym_action_eq deriv_eq_sub_base_value δ _ (h_loc_2816.2.2 (by rw [hc0]; exact mem_ball_self h_loc_2816.1)), h_loc_7492, sym_rescale_invariant_form]
      refine normalized_inverse_mono a2 ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by linarith))
  refine ⟨s, y, n, β, eve_101, T, π, A, α, ⟨P0.ind, P0.pos, P0.ne, P0.card, P0.exists_integral_commutator_expansion, P0.all, P0.intertwining_operator_comparison, P0.eve_101,
    fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => ⟨fun ⟨B, hB⟩ => ?_, fun h1 => ?_⟩⟩, hF, hgen,
    fun j => ⟨hα j, fun γ hγ => ?_⟩, fun i κ b hκ h1 h2 => h_loc_7268 _ _ κ ?_, _, ⟨p, hp, rfl⟩, ?_, ?_, ?_⟩
  · have key := (hM i j).2.2.1 ((hM i j).2.2.2.1 ⟨max B (Real.exp V₀) ^ c₂,
      (hB.and_eventually (eventually_gt_atTop 0)).mono fun t ⟨⟨γ, hγ, a1⟩, ht⟩ => ⟨γ, ?_⟩⟩)
    · obtain ⟨b, evr_100, def_100⟩ := key
      refine ⟨exists_bounded_eval_multiple (lam + 1) b, add_symmetric_glue_mem (cone_subset_transform_domain evr_100) (scalar_identity_is_symm _), ?_⟩
      refine (((continuous_sym.add continuous_const).tendsto b).comp def_100).congr fun t => ?_
      show sym (F j _) + _ = _
      rw [sF, up_add_glue_neg_eq_self]
    · have hu : (t : ℂ) * I ∈ matrix_point_compatibility := by simpa [matrix_point_compatibility] using ht
      show has_normalized_inverse_data _ (complex_of_rooted_direction_system (sym (act_on_analytic_coordinates γ (F j (β i (t * I)).1))))
      rw [sym_action_eq deriv_eq_sub_base_value γ _ (show sym _ ∈  exi_130 _ by rw [sF]; exact mF _ (h_loc_5999 i _ hu) (h_mem_2089 _ hu) j), sF]
      exact g2 _ (real_specialization_mem_of_rat commuting_span_involution_bound card_budget_le (h_loc_5999 i _ hu) j) lam _ γ hγ (le_max_of_le_right blm_100) (le_max_of_le_right block_diagonal_adjoint)
        ((height_linear_forms_le _ (h_loc_5999 i _ hu) (h_mem_2089 _ hu)).2 j) (normalized_inverse_mono a1 (le_max_left _ _))
  · have lower_block_projection_1 : ∀ v : invariant_forms_submodule (configuration_permutation_subgroup g r), sym (reindexed_term_comparison (reindex_sigma_of_admissible j ∘ Fin.castAdd r) v) = local_component_lifting (affine_row_derivative j v) := fun v => sym_reindex _ v
    obtain ⟨b, evr_100, def_100⟩ := (constant_prod_pow_pred_eq_one g (eve_101 i) (fun u => reindexed_term_comparison (reindex_sigma_of_admissible j ∘ Fin.castAdd r) (β i u).1) 1
      (fun u hu => (analytic_at_reindex _ _).comp (analytic_on_nhd_fst (P0.exists_integral_commutator_expansion i).1 u hu))
      (fun u hu => show sym _ ∈ exi_130 _ by rw [lower_block_projection_1]; exact (real_specialization_mem_of_rat commuting_span_involution_bound card_budget_le (h_loc_5999 i u hu) j).2) (P0.eve_101 i).1
      (fun _ _ => by simp) fun u hu => by
        have a1 := congrArg local_component_lifting (affine_row_action_equivariant commuting_span_involution_bound h_le_2310 card_budget_le (T i) (h_loc_5999 i u hu) j)
        rw [(arithmetic_action_mem_and_projection exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply ((commuting_span_involution_bound.grp _).2.2 j) (real_specialization_mem_of_rat commuting_span_involution_bound card_budget_le (h_loc_5999 i u hu) j)).2.1, h1] at a1
        rw [(P0.eve_101 i).2.2 u hu, act_on_analytic_coordinates, lower_block_projection_1]
        exact congrArg scalar_tower_polynomial_comparison a1).2.2.1 rfl
    exact ⟨sym b, evr_100, ((continuous_sym.tendsto b).comp def_100).congr fun t => lower_block_projection_1 _⟩
  · have a1 : Eqv (K * K * (K * K)) (up (lam + 1) (affine_row_derivative j (σ 0).1)) (arithmeticAction_1 (ρ j γ).1 (up (lam + 1) (affine_row_derivative j (σ 0).1))) := by
      rcases hγ with hγ | ⟨i, rfl⟩
      · obtain ⟨def_101, ist_100⟩ := ((ch _ k a h_loc_2816).1 _ (hch γ hγ)).2.2 _ (reindexed_term_comparison (reindex_sigma_of_admissible j)) (fun v _ => analytic_at_reindex _ v)
          (maps_to_weight_submonoid (injective_sigma_reindex j))
        have a2 : Eqv (2 ^ k) (sym (reindexed_term_comparison (reindex_sigma_of_admissible j) (a.β a.c))) (sym (reindexed_term_comparison (reindex_sigma_of_admissible j) (act_on_analytic_coordinates γ.1 (a.β a.c)))) :=
          ((ch _ k _ def_101).1 _ ist_100).2.1
        rw [sym_reindex, sym_reindex, sym_action_eq deriv_eq_sub_base_value _ _ (h_loc_2816.2.2 (mem_ball_self h_loc_2816.1)), hc0, h_loc_7492, sym_rescale_invariant_form, upper_map_submatrix] at a2
        have a3 : arithmeticAction_1 γ.1.1 (up (g := g + g) (r := r + r) (lam + 1) (sym (σ 0).1)) =
            up (g := g + g) (r := r + r) (lam + 1) (sym (act_on_analytic_coordinates γ.1 (σ 0).1)) := by
          rw [sym_action_equivariant commuting_span_involution_bound h_le_2310 γ h₀]
          exact (arithmetic_action_mem_and_projection exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply (local_condition_of_analytic_continuation commuting_span_involution_bound card_budget_le γ) (commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul _ h₀).1).2.2 _ (scalar_identity_is_symm _)
        rw [a3, upper_map_submatrix] at a2
        have le_one_sub_inv_mul := (pow_and_sq_le_exp k 0 (W + 2 * X + 2) (by linarith) (by push_cast; linarith)).1
        have iterate_two_pow_le_ack : (0 : ℝ) ≤ 2 ^ k := by positivity
        refine period_equiv_of_conjugate (κ := 2 ^ k) ?_ (s₀ j) (arithmetic_action_inv_cancel_2 exists_square_decomposition_of_quartic _ (s₀ j)).1 (by nlinarith)
        rw [← upper_half_plane_twist _ h₀ γ j]; exact a2
      · have a2 := (hM i j).2.2.2.2.1
        rw [sF] at a2
        exact eqv_trans (eqv_trans (e1 i j) (period_equiv_of_conjugate a2 (h_loc_6023 i j) (arithmetic_action_inv_cancel_2 exists_square_decomposition_of_quartic _ (h_loc_6023 i j)).1 (valuation_specialization_of_integral_generator i)) com_109 com_109)
          (arithmetic_action_preserves_equiv valuation_aeval_eq_one_map (period_equiv_of_conjugate (eqv_symm (e1 i j)) (h_loc_6023 i j) (s₀ j) (by nlinarith)) (h_loc_6023 i j) (s₀ j) mul_106 _)
          (by linarith) (by linarith)
    refine ⟨h_loc_7268 j j _ a1, h_loc_7268 j j _ (eqv_symm ?_)⟩
    have a2 := arithmetic_action_preserves_equiv valuation_aeval_eq_one_map a1 (s₀ j) (arithmetic_action_inv_cancel_2 exists_square_decomposition_of_quartic _ (s₀ j)).1 h_le_2659 (ρ j γ)⁻¹
    rwa [(arithmetic_action_inv_cancel_2 exists_square_decomposition_of_quartic _ (s₀ j)).2] at a2
  · obtain ⟨a1, a2⟩ := e2 i false b h1
    obtain ⟨-, a3⟩ := e2 i true _ h2
    rw [show up (lam + 1) (arithmeticAction_1 κ.1 b) = arithmeticAction_1 κ.1 (up (lam + 1) b) from
      ((arithmetic_action_mem_and_projection exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply hκ h1.1).2.2 _ (scalar_identity_is_symm _)).symm] at a3
    exact eqv_trans a3 (arithmetic_action_preserves_equiv valuation_aeval_eq_one_map (eqv_symm a2) a1 (s₀ false) mul_106 κ) (by linarith) (by linarith)
  · have : N ≤ X ^ c := by exact_mod_cast (show (N : ℝ) ≤ X ^ c by linarith)
    obtain ⟨γ, a1, a2⟩ := polynomial_bound_by_sixth_power
    simp only [← (commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul p hp).2]
    exact ⟨γ, a1, a2.trans (Submodule.span_mono fun _ ⟨a3, B, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ =>
      ⟨a3, B, fun i j => (le_one_sub_inv_mul i j).trans (Nat.cast_le.2 this), iterate_two_pow_le_ack⟩)⟩
  · have : N' ≤ 2 ^ X ^ c := by exact_mod_cast power_growth_estimate_of_le_pow.trans (family_count_of_projector_bound (n := X ^ c) (by push_cast; linarith))
    simp only [← weighted_characteristic_integral p hp]
    exact le_trans eight_mul_sq_le_add_three_cube (Submodule.span_mono fun _ ⟨a3, B, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ =>
      ⟨a3, B, fun i j => (le_one_sub_inv_mul i j).trans (Nat.cast_le.2 this), iterate_two_pow_le_ack⟩)
  · rintro _ ⟨q, hq, rfl⟩
    simp only [← (commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul p hp).2, ← (commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul q hq).2]
    exact mixed_sum_le_cube _ ⟨q, hq, rfl⟩

end is_admissible_matrix.galois_equivariant_correspondence_growth
