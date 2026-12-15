import P.ExistsNearbyValueWithBoundedFinset_M50068

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.subfield_descent
open Matrix Complex SiegelGeometry MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

structure WeightedAutomorphyFactor : Prop where
  exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions
  a2 : binary_lie_comparison_property
  m1 : block_coordinate_linearity_and_recovery
  dot_product_singleton_words : matrix_translation_half_bound
  ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound
  number_field_polynomial_data_2 : upper_half_plane_action_laws

theorem arithmetic_action_block_formula {G : ℕ} (γ : upper_half_plane_relation G ℤ) (T : WittCoordinateLift G) : arithmeticAction_1 γ T = upper_half_plane_action (exists_derivation_over_algebraic_extension γ) T := by
  have : (exists_derivation_over_algebraic_extension γ).map (Rat.cast : ℚ → ℂ) = γ.map (Int.cast : ℤ → ℂ) := by ext i j; simp [exists_derivation_over_algebraic_extension]
  rw [upper_half_plane_action, this]; rfl
theorem mixed_block_entry {R : Type} [Field R] (γ : upper_half_plane_relation g R) (b : is_projective_tensor_power g r R) (c : IteratedIdealBounds r R) (i : power_series_order_ideal g) (j : Fin r) :
    rel_index_bound_and_finite_cover γ b c (spe_100 g r (.inl i)) (spe_100 g r (.inr (.inr j))) = b i j := by simp [rel_index_bound_and_finite_cover, eval_sum_elim_eq_algebra_map_mul]
theorem symplectic_block_entry {R : Type} [Field R] (γ : upper_half_plane_relation g R) (b : is_projective_tensor_power g r R) (c : IteratedIdealBounds r R) (i j : Fin r) :
    rel_index_bound_and_finite_cover γ b c (spe_100 g r (.inr (.inl i))) (spe_100 g r (.inr (.inr j))) = (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) i j := by
  simp [rel_index_bound_and_finite_cover, eval_sum_elim_eq_algebra_map_mul]
theorem laurent_series_compatible.mul {γ δ : GermExpressionBound (g + r)} (a : laurent_series_compatible γ) (b : laurent_series_compatible δ) : laurent_series_compatible (γ * δ) := fun j => by
  rw [show (γ * δ).1 = γ.1 * δ.1 from rfl, ← Matrix.mulVec_mulVec, b j, a j]
theorem laurent_series_compatible.exi_104 {γ : GermExpressionBound (g + r)} (a : laurent_series_compatible γ) : laurent_series_compatible γ⁻¹ := fun j => by
  conv_lhs => rw [← a j, Matrix.mulVec_mulVec, scaled_corrections_mem_valuation_subring.inv_val_mul_val, Matrix.one_mulVec]
theorem laurent_series_compatible.tendsto_of_flat_valuation_transfer : laurent_series_compatible (1 : GermExpressionBound (g + r)) := fun _ => Matrix.one_mulVec _
def nat_matrix_cast {m n : Type} (A : Matrix m n ℤ) : Matrix m n ℚ := A.map Int.cast
structure padic_operator_condition (γ : GermExpressionBound (g + r)) (γ₀ : GermExpressionBound g) (b : is_projective_tensor_power g r ℤ) (c : IteratedIdealBounds r ℚ) : Prop where
  admissible_on_group : laurent_series_compatible γ
  auxiliary_polynomial_substitution_1 : c.IsSymm
  eq : exists_derivation_over_algebraic_extension γ.1 = rel_index_bound_and_finite_cover (exists_derivation_over_algebraic_extension γ₀.1) (nat_matrix_cast b) c
def valuation_of_directional_difference (γ₀ : upper_half_plane_relation g ℚ) (b : is_projective_tensor_power g r ℚ) (c : IteratedIdealBounds r ℚ) (v : is_projective_tensor_power g r ℝ) : IteratedIdealBounds r ℝ := exists_positive_trace_ratio c + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) (toR γ₀ * v)
theorem symmetric_transform {S : IteratedIdealBounds r ℝ} (h : S.IsSymm) : (exists_nonzero_twisted_power_sum S).IsSymm := h.map _
theorem map_im_eq_zero {m n : Type} (S : Matrix m n ℝ) : (exists_nonzero_twisted_power_sum S).map im = 0 := by ext i j; simp [exists_nonzero_twisted_power_sum]
theorem padic_operator_condition.hb {γ : GermExpressionBound (g + r)} {γ₀ b c} (d : padic_operator_condition γ γ₀ b c) (i j) :
    b i j = γ.1 (spe_100 g r (.inl i)) (spe_100 g r (.inr (.inr j))) :=
  Int.cast_injective (α := ℚ) ((mixed_block_entry _ (nat_matrix_cast b) c i j).symm.trans (congrFun (congrFun d.eq _) _).symm)
theorem padic_operator_condition.corrected_block_apply {γ : GermExpressionBound (g + r)} {γ₀ b c} (d : padic_operator_condition γ γ₀ b c) (i j) :
    (c - (2 : ℚ)⁻¹ • ((nat_matrix_cast b)ᵀ * J (Fin g) ℚ * nat_matrix_cast b)) i j = γ.1 (spe_100 g r (.inr (.inl i))) (spe_100 g r (.inr (.inr j))) :=
  (symplectic_block_entry _ (nat_matrix_cast b) c i j).symm.trans (congrFun (congrFun d.eq _) _).symm

namespace WeightedAutomorphyFactor
variable (H : WeightedAutomorphyFactor)
include H
theorem differential_estimate_of_coefficient_bounds (γ : GermExpressionBound g) : exists_derivation_over_algebraic_extension γ.1 ∈ symplecticGroup (Fin g) ℚ := ((H.exists_square_decomposition_of_quartic g).2.1 γ).1
theorem projection_eq_of_decomposition {γ : GermExpressionBound (g + r)} {γ₀ b c} (d : padic_operator_condition γ γ₀ b c) : algebraic_descent_of_valuation_tests γ.1 = γ₀.1 :=
  scaled_corrections_mem_valuation_subring.integral_matrix_transform_injective ((congrArg algebraic_descent_of_valuation_tests d.eq).trans (((H.dot_product_singleton_words g r).1 ℚ).2.2 _ (H.differential_estimate_of_coefficient_bounds γ₀) _ _).1)
theorem exists_approx_of_decomposition_invariant {γ : GermExpressionBound (g + r)} (h : laurent_series_compatible γ) : ∃ γ₀ b c, padic_operator_condition γ γ₀ b c := by
  obtain ⟨exists_coordinate_slice_degree_lt_three, γ₀, b, c, -, e⟩ := (H.dot_product_singleton_words g r).2.2.1 γ h
  obtain ⟨γ', -, b', c', auxiliary_polynomial_substitution_1, e'⟩ := (((H.dot_product_singleton_words g r).1 ℚ).1 _).1 exists_coordinate_slice_degree_lt_three
  have k := e.symm.trans e'
  have antilinear_part_eq : b.map (Int.cast : ℤ → ℚ) = b' := by
    ext i j; exact (mixed_block_entry _ _ _ i j).symm.trans ((congrFun (congrFun k _) _).trans (mixed_block_entry _ _ _ i j))
  have aeval_tower_eq_eval_map : (2 : ℚ)⁻¹ • c.map (Int.cast : ℤ → ℚ) = c' := sub_left_injective (b := (2 : ℚ)⁻¹ • (b'ᵀ * J (Fin g) ℚ * b')) (by
    ext i j; simp only []; rw [← symplectic_block_entry γ' b' c', ← k, symplectic_block_entry, antilinear_part_eq])
  exact ⟨γ₀, b, c', h, auxiliary_polynomial_substitution_1, aeval_tower_eq_eval_map ▸ e⟩
theorem exists_extension_of_transcendence_basis (γ₀ : GermExpressionBound g) (b : is_projective_tensor_power g r ℤ) {c : IteratedIdealBounds r ℚ} (auxiliary_polynomial_substitution_1 : c.IsSymm)
    (h : ∀ i j, ∃ n : ℤ, (c - (2 : ℚ)⁻¹ • ((nat_matrix_cast b)ᵀ * J (Fin g) ℚ * nat_matrix_cast b)) i j = n) : ∃ γ, padic_operator_condition γ γ₀ b c := by
  obtain ⟨γ, p, c', e, norm_sq_mul_pow_le_sum_of_squares⟩ := (H.dot_product_singleton_words g r).2.2.2 γ₀ b (-exists_positive_trace_ratio c) (Matrix.IsSymm.neg (auxiliary_polynomial_substitution_1.map _))
  refine ⟨γ, p, auxiliary_polynomial_substitution_1, e.trans (congrArg _ (Matrix.ext fun i j => ?_))⟩
  obtain ⟨n, hn⟩ := h i j
  have a : (c' - (2 : ℚ)⁻¹ • ((nat_matrix_cast b)ᵀ * J (Fin g) ℚ * nat_matrix_cast b)) i j = ((γ.1 _ _ : ℤ) : ℚ) :=
    (symplectic_block_entry _ (nat_matrix_cast b) c' i j).symm.trans (congrFun (congrFun e _) _).symm
  generalize γ.1 _ _ = n' at a
  rw [Matrix.sub_apply] at a hn
  have e1 : c' i j = c i j + ((n' - n : ℤ) : ℚ) := by push_cast; linarith
  have := norm_sq_mul_pow_le_sum_of_squares i j
  simp only [exists_positive_trace_ratio, Matrix.neg_apply, Matrix.map_apply, e1, Rat.cast_add, neg_add_cancel_left, Rat.cast_intCast] at this
  have z : n' - n = 0 := Int.abs_lt_one_iff.1 (by
    have : |((n' - n : ℤ) : ℝ)| < 1 := this.trans_lt (by norm_num)
    exact_mod_cast this)
  rw [e1, z, Int.cast_zero, add_zero]
theorem directional_difference_is_symmetric (γ₀ : upper_half_plane_relation g ℚ) (b : is_projective_tensor_power g r ℚ) {c : IteratedIdealBounds r ℚ} (auxiliary_polynomial_substitution_1 : c.IsSymm) (v : is_projective_tensor_power g r ℝ) : (valuation_of_directional_difference γ₀ b c v).IsSymm :=
  Matrix.IsSymm.add (auxiliary_polynomial_substitution_1.map _) ((((H.m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1).smul _)
theorem rep {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) : ∃ τ ∈ exi_130 g, ∃ (v : is_projective_tensor_power g r ℝ) (s : WittCoordinateLift r), s.IsSymm ∧ T = field_range_le_of_ratios_generate τ v s :=
  ⟨_, h.2, _, _, ((H.ad_cube_apply_eq_ad_apply g r).1 T h).2.1, ((H.ad_cube_apply_eq_ad_apply g r).1 T h).1.symm⟩
section
variable {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) (v : is_projective_tensor_power g r ℝ) {s : WittCoordinateLift r} (hs : s.IsSymm)
include hτ hs
theorem pow_mul_mem_of_span_mul_le : field_range_le_of_ratios_generate τ v s ∈ theta_coordinate_value_pow_four_transform g r := ((H.ad_cube_apply_eq_ad_apply g r).2.1 τ hτ v s hs).1
theorem local_component_lifting_recover : local_component_lifting (field_range_le_of_ratios_generate τ v s) = τ := ((H.ad_cube_apply_eq_ad_apply g r).2.1 τ hτ v s hs).2.1
theorem quotient_parameter_reconstruction : elliptic_quotient_parameter (field_range_le_of_ratios_generate τ v s) = v := ((H.ad_cube_apply_eq_ad_apply g r).2.1 τ hτ v s hs).2.2.1
theorem recover_semisimple_parameter : is_semisimple_ad_of_commuting (field_range_le_of_ratios_generate τ v s) = s := ((H.ad_cube_apply_eq_ad_apply g r).2.1 τ hτ v s hs).2.2.2.1
theorem add_block_eq_reconstruct (S : WittCoordinateLift r) : field_range_le_of_ratios_generate τ v (s + S) = field_range_le_of_ratios_generate τ v s + idempotent_glue_mul g S := by
  rw [((H.ad_cube_apply_eq_ad_apply g r).1 _ (H.pow_mul_mem_of_span_mul_le hτ v hs)).2.2.2 S, H.local_component_lifting_recover hτ v hs, H.quotient_parameter_reconstruction hτ v hs, H.recover_semisimple_parameter hτ v hs]
theorem exists_lift_of_arithmetic_action {γ : GermExpressionBound (g + r)} {γ₀ b c} (d : padic_operator_condition γ γ₀ b c) : arithmeticAction_1 γ.1 (field_range_le_of_ratios_generate τ v s) =
    field_range_le_of_ratios_generate (arithmeticAction_1 γ₀.1 τ) (toR (exists_derivation_over_algebraic_extension γ₀.1) * v + exists_positive_trace_ratio (nat_matrix_cast b)) (s + exists_nonzero_twisted_power_sum (valuation_of_directional_difference (exists_derivation_over_algebraic_extension γ₀.1) (nat_matrix_cast b) c v)) := by
  rw [arithmetic_action_block_formula, arithmetic_action_block_formula, d.eq]; exact ((H.ad_cube_apply_eq_ad_apply g r).2.1 τ hτ v s hs).2.2.2.2 _ (H.differential_estimate_of_coefficient_bounds γ₀) _ _ d.auxiliary_polynomial_substitution_1
end
variable {γ δ : GermExpressionBound (g + r)} {T : WittCoordinateLift (g + r)}
theorem aeval_mem_valuation_subring_2 (h : laurent_series_compatible γ) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) : arithmeticAction_1 γ.1 T ∈ theta_coordinate_value_pow_four_transform g r := by
  rw [arithmetic_action_block_formula]; exact ((H.number_field_polynomial_data_2 g r T hT).2.2.2 _ ((H.dot_product_singleton_words g r).2.2.1 γ h).1).1
theorem siegel_arithmetic_action_mul (h : laurent_series_compatible γ) (h' : laurent_series_compatible δ) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) : arithmeticAction_1 (δ * γ).1 T = arithmeticAction_1 δ.1 (arithmeticAction_1 γ.1 T) := by
  simp only [arithmetic_action_block_formula]
  rw [show exists_derivation_over_algebraic_extension (δ * γ).1 = exists_derivation_over_algebraic_extension δ.1 * exists_derivation_over_algebraic_extension γ.1 from scaled_corrections_mem_valuation_subring.germ_value_mul _ _]
  exact ((H.number_field_polynomial_data_2 g r T hT).2.2.2 _ ((H.dot_product_singleton_words g r).2.2.1 γ h).1).2.2 _ ((H.dot_product_singleton_words g r).2.2.1 δ h').1
theorem local_lift_equivariant {γ₀ b c} (d : padic_operator_condition γ γ₀ b c) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) : local_component_lifting (arithmeticAction_1 γ.1 T) = arithmeticAction_1 γ₀.1 (local_component_lifting T) := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep hT
  rw [H.exists_lift_of_arithmetic_action hτ v hs d, H.local_component_lifting_recover hτ v hs,
    H.local_component_lifting_recover (scaled_corrections_mem_valuation_subring.matrix_action_mem_of_maps_le H.exists_square_decomposition_of_quartic γ₀ hτ) _ (hs.add (symmetric_transform (H.directional_difference_is_symmetric _ _ d.auxiliary_polynomial_substitution_1 v)))]
theorem derivation_cross_mul_of_cyclic {γ₀ b c} (d : padic_operator_condition γ γ₀ b c) (T : WittCoordinateLift (g + r)) : (den γ.1 T).det = (den γ₀.1 (local_component_lifting T)).det := by
  rw [(H.ad_cube_apply_eq_ad_apply g r).2.2.1 γ d.admissible_on_group, H.projection_eq_of_decomposition d]
theorem interpolation_bound_of_height (h : laurent_series_compatible γ) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) : (den γ.1 T).det ≠ 0 := by
  obtain ⟨γ₀, b, c, d⟩ := H.exists_approx_of_decomposition_invariant h
  rw [H.derivation_cross_mul_of_cyclic d]; exact (((H.exists_square_decomposition_of_quartic g).2.1 γ₀).2 _ hT.2).1
theorem algebraic_descent_mul (h : laurent_series_compatible γ) (h' : laurent_series_compatible δ) : algebraic_descent_of_valuation_tests (δ * γ).1 = algebraic_descent_of_valuation_tests δ.1 * algebraic_descent_of_valuation_tests γ.1 := by
  obtain ⟨γ₀, b, c, d⟩ := H.exists_approx_of_decomposition_invariant h
  obtain ⟨δ₀, b', c', d'⟩ := H.exists_approx_of_decomposition_invariant h'
  refine scaled_corrections_mem_valuation_subring.integral_matrix_transform_injective ?_
  change algebraic_descent_of_valuation_tests (exists_derivation_over_algebraic_extension (δ.1 * γ.1)) = _
  rw [H.projection_eq_of_decomposition d, H.projection_eq_of_decomposition d', scaled_corrections_mem_valuation_subring.germ_value_mul, scaled_corrections_mem_valuation_subring.germ_value_mul, d.eq, d'.eq, (((H.dot_product_singleton_words g r).1 ℚ).2.2 _ (H.differential_estimate_of_coefficient_bounds δ₀) _ _).2.1]
  exact (((H.dot_product_singleton_words g r).1 ℚ).2.2 _ (mul_mem (H.differential_estimate_of_coefficient_bounds δ₀) (H.differential_estimate_of_coefficient_bounds γ₀)) _ _).1
theorem det_den_mul (h : laurent_series_compatible γ) (h' : laurent_series_compatible δ) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) :
    (den (δ * γ).1 T).det = (den δ.1 (arithmeticAction_1 γ.1 T)).det * (den γ.1 T).det := by
  obtain ⟨γ₀, b, c, d⟩ := H.exists_approx_of_decomposition_invariant h
  obtain ⟨δ₀, b', c', d'⟩ := H.exists_approx_of_decomposition_invariant h'
  rw [(H.ad_cube_apply_eq_ad_apply g r).2.2.1 _ (laurent_series_compatible.mul h' h), H.algebraic_descent_mul h h', H.projection_eq_of_decomposition d, H.projection_eq_of_decomposition d', H.derivation_cross_mul_of_cyclic d, H.derivation_cross_mul_of_cyclic d',
    H.local_lift_equivariant d hT, ← Matrix.det_mul]
  exact congrArg _ ((((H.exists_square_decomposition_of_quartic g).2.1 γ₀).2 _ hT.2).2 δ₀)
theorem finite_evaluation_moment_bound {M : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (l : Sig_100 g M 𝒯) (h : laurent_series_compatible γ) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (k : ℕ) :
    ‖number_field_evaluation_estimate M (local_component_lifting (arithmeticAction_1 γ.1 T))‖ ^ (2 * k) = ‖(den γ.1 T).det‖ ^ k * ‖number_field_evaluation_estimate M (local_component_lifting T)‖ ^ (2 * k) := by
  obtain ⟨γ₀, b, c, d⟩ := H.exists_approx_of_decomposition_invariant h
  rw [H.local_lift_equivariant d hT, H.derivation_cross_mul_of_cyclic d, pow_mul, pow_mul, (H.a2 g M 𝒯 l).2.2.2.2.2.2.1 γ₀ (local_component_lifting T) hT.2, mul_pow]
theorem im_diagonal_quadratic_form (h : laurent_series_compatible γ) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) : (is_semisimple_ad_of_commuting (arithmeticAction_1 γ.1 T)).map im = (is_semisimple_ad_of_commuting T).map im := by
  obtain ⟨γ₀, b, c, d⟩ := H.exists_approx_of_decomposition_invariant h
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep hT
  rw [H.exists_lift_of_arithmetic_action hτ v hs d, H.recover_semisimple_parameter hτ v hs,
    H.recover_semisimple_parameter (scaled_corrections_mem_valuation_subring.matrix_action_mem_of_maps_le H.exists_square_decomposition_of_quartic γ₀ hτ) _ (hs.add (symmetric_transform (H.directional_difference_is_symmetric _ _ d.auxiliary_polynomial_substitution_1 v)))]
  ext i j; simp [exists_nonzero_twisted_power_sum]
theorem homogeneous_triple_comparison (hT : T ∈ theta_coordinate_value_pow_four_transform g r) {S : WittCoordinateLift r} (hS : S.IsSymm) : T + idempotent_glue_mul g S ∈ theta_coordinate_value_pow_four_transform g r ∧
    local_component_lifting (T + idempotent_glue_mul g S) = local_component_lifting T ∧ is_semisimple_ad_of_commuting (T + idempotent_glue_mul g S) = is_semisimple_ad_of_commuting T + S ∧
    ∀ γ : GermExpressionBound (g + r), laurent_series_compatible γ → arithmeticAction_1 γ.1 (T + idempotent_glue_mul g S) = arithmeticAction_1 γ.1 T + idempotent_glue_mul g S ∧
      (den γ.1 (T + idempotent_glue_mul g S)).det = (den γ.1 T).det := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep hT
  rw [← H.add_block_eq_reconstruct hτ v hs]
  have e : local_component_lifting (field_range_le_of_ratios_generate τ v (s + S)) = local_component_lifting (field_range_le_of_ratios_generate τ v s) := by rw [H.local_component_lifting_recover hτ v hs, H.local_component_lifting_recover hτ v (hs.add hS)]
  refine ⟨H.pow_mul_mem_of_span_mul_le hτ v (hs.add hS), e, by rw [H.recover_semisimple_parameter hτ v hs, H.recover_semisimple_parameter hτ v (hs.add hS)], fun γ h => ?_⟩
  obtain ⟨γ₀, b, c, d⟩ := H.exists_approx_of_decomposition_invariant h
  rw [H.derivation_cross_mul_of_cyclic d, H.derivation_cross_mul_of_cyclic d, e, H.exists_lift_of_arithmetic_action hτ v hs d, H.exists_lift_of_arithmetic_action hτ v (hs.add hS) d, add_right_comm,
    H.add_block_eq_reconstruct (scaled_corrections_mem_valuation_subring.matrix_action_mem_of_maps_le H.exists_square_decomposition_of_quartic γ₀ hτ) _ (hs.add (symmetric_transform (H.directional_difference_is_symmetric _ _ d.auxiliary_polynomial_substitution_1 v)))]
  exact ⟨rfl, rfl⟩
end WeightedAutomorphyFactor

theorem exists_theta_addition_numerator (N : ℕ) (hN : 0 < N) (P : GermExpressionBound (g + r) → Prop) : ∃ G : Set (GermExpressionBound (g + r)), G.Finite ∧
    ∀ γ, P γ → ∃ γ' ∈ G, P γ' ∧ congruent_at_prime N (γ'⁻¹ * γ).1 1 ∧ congruent_at_prime N (γ * γ'⁻¹).1 1 := by
  haveI : NeZero N := ⟨hN.ne'⟩
  have : ∀ x : upper_half_plane_relation (g + r) (ZMod N), ∃ γ' : GermExpressionBound (g + r), ∀ γ, P γ → scaled_corrections_mem_valuation_subring.pow_100 N γ.1 = x → P γ' ∧ scaled_corrections_mem_valuation_subring.pow_100 N γ'.1 = x := fun x => by
    by_cases h : ∃ γ, P γ ∧ scaled_corrections_mem_valuation_subring.pow_100 N γ.1 = x
    · exact h.imp fun _ a _ _ _ => a
    · exact ⟨1, fun γ a b => absurd ⟨γ, a, b⟩ h⟩
  choose f hf using this
  refine ⟨_, Set.finite_range f, fun γ h => ⟨_, ⟨_, rfl⟩, (hf _ γ h rfl).1, ?_, ?_⟩⟩
  · have := scaled_corrections_mem_valuation_subring.congruent_intertwiner_mul (scaled_corrections_mem_valuation_subring.congruent_at_prime_refl N (f (scaled_corrections_mem_valuation_subring.pow_100 N γ.1))⁻¹.1) (scaled_corrections_mem_valuation_subring.congruent_iff_eq_add_smul.2 (hf _ γ h rfl).2.symm)
    rwa [scaled_corrections_mem_valuation_subring.inv_val_mul_val] at this
  · have := scaled_corrections_mem_valuation_subring.congruent_intertwiner_mul (scaled_corrections_mem_valuation_subring.congruent_iff_eq_add_smul.2 (hf _ γ h rfl).2.symm) (scaled_corrections_mem_valuation_subring.congruent_at_prime_refl N (f (scaled_corrections_mem_valuation_subring.pow_100 N γ.1))⁻¹.1)
    rwa [scaled_corrections_mem_valuation_subring.val_mul_inv_val] at this

section
variable {E n : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype n] [DecidableEq n] {s : Set E}
theorem differentiable_at_det {A : E → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun x => A x i j) s) :
    DifferentiableOn ℂ (fun x => (A x).det) s := by
  simp only [Matrix.det_apply']
  have p : ∀ (σ : n → n) (u : Finset n), DifferentiableOn ℂ (fun x => ∏ i ∈ u, A x (σ i) i) s := fun σ u => by
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u ha ih => simp only [Finset.prod_insert ha]; exact (h _ _).mul ih
  exact DifferentiableOn.fun_sum fun σ _ => (p σ _).const_mul _
theorem differentiable_on_inv_entry {A : E → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun x => A x i j) s)
    (h0 : ∀ x ∈ s, (A x).det ≠ 0) (i j : n) : DifferentiableOn ℂ (fun x => (A x)⁻¹ i j) s := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine ((differentiable_at_det h).inv h0).mul (differentiable_at_det fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  exacts [differentiableOn_const _, h a b]
end
theorem differentiable_on_affine_matrix_entry {G : ℕ} (P Q : WittCoordinateLift G) (s : Set (Fin G → Fin G → ℂ)) (i j : Fin G) :
    DifferentiableOn ℂ (fun T : Fin G → Fin G → ℂ => (P * Matrix.of T + Q) i j) s := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
  fun_prop
theorem differentiable_on_arithmetic_action {G : ℕ} (γ : upper_half_plane_relation G ℤ) {s : Set (Fin G → Fin G → ℂ)} (h : ∀ T ∈ s, (den γ (Matrix.of T)).det ≠ 0) :
    DifferentiableOn ℂ (fun (T : Fin G → Fin G → ℂ) i j => arithmeticAction_1 γ (Matrix.of T) i j) s := by
  refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
  simp only [arithmeticAction_1, Matrix.mul_apply (N := (den γ _)⁻¹)]
  exact DifferentiableOn.fun_sum fun k _ => (differentiable_on_affine_matrix_entry _ _ s i k).mul (differentiable_on_inv_entry (differentiable_on_affine_matrix_entry _ _ s) h k j)

end is_admissible_matrix.subfield_descent
