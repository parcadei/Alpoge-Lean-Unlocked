import P.ExistsIterateStablePrimeSubset_M18787
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3
open Matrix Complex SiegelGeometry Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data HasComplexityBound ArithmeticHypotheses SplitLieQuotient Inv_100 GeneratedSublattice Eqv conjugate_germ_representation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open SiegelGeometry.weighted_degree_sequence_condition.G

theorem ad_mul_vec_eq_zero_of_mem {𝔥 : Lie g} {x : upper_half_plane_relation g ℚ} (h : ∀ A ∈ 𝔥, A * x = x * A) {Y : upper_half_plane_relation g ℝ} (hY : Y ∈ derivation_residue_set 𝔥) :
    Y * exists_positive_trace_ratio x = exists_positive_trace_ratio x * Y :=
  sub_eq_zero.1 (map_scalar_extension_mem (U := 𝔥.toSubmodule) (LinearMap.mulRight ℝ (exists_positive_trace_ratio x) - LinearMap.mulLeft ℝ (exists_positive_trace_ratio x)) ⊥
    (fun A hA => sub_eq_zero.2 ((matrix_transform_mul_1 A x).symm.trans ((congrArg exists_positive_trace_ratio (h A hA)).trans (matrix_transform_mul_1 x A)))) Y hY)

theorem normalized_inverse_of_bounded_entries {m n : Type} {q N : ℕ} {z : Matrix m n ℤ} (hq : 0 < q) (h : ∀ i j, |z i j| ≤ N) {X : ℝ} (hX : (N : ℝ) ≤ X) :
    has_normalized_inverse_data (X ^ 1) (intermediate_field_of_polynomial_hypotheses (projective_realization_bound q z)) := fun i j => by
  have e : intermediate_field_of_polynomial_hypotheses (projective_realization_bound q z) i j = (z i j : ℂ) / q := by simp [intermediate_field_of_polynomial_hypotheses, projective_realization_bound, div_eq_inv_mul]
  rw [e, norm_div, Complex.norm_intCast, Complex.norm_natCast, pow_one]
  refine (div_le_self (abs_nonneg _) (by exact_mod_cast hq)).trans (le_trans ?_ hX)
  exact_mod_cast h i j

theorem is_term_grouped_coefficients (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (adm : matrix_differentiability_condition) (lie_102 : intermediate_field_valuation_extension_property) (dimension_bound_of_pointwise : matrix_derivative_condition_1) : card_common_zeros_le_of_not_dvd := by
  intro g r
  obtain ⟨e₁, h₁⟩ := dimension_bound_of_pointwise g r
  obtain ⟨e₂, h₂⟩ := lie_102 (power_series_order_ideal g) (Fin r)
  obtain ⟨e₃, h₃⟩ := lie_102 (Fin r) (Fin r)
  obtain ⟨e₄, h₄⟩ := exists_pow_bound (Fintype.card (power_series_order_ideal g) + Fintype.card (Fin r)) 0
  refine ⟨(1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) * 21, ?_⟩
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
