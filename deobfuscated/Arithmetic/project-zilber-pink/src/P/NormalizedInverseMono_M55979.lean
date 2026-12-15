import P.PolynomialRelationOfAnalyticBounds_M60696
import P.PolynomialSumRangeBound_M96150
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.weighted_degree_sequence_condition
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility)
open MvPolynomial (eval)
open SiegelGeometry.CompatibleRealComplexCoordinates
open SiegelGeometry.holds_for_admissible_forms (EquivariantAnalyticProjection)
open is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3 (exists_bounded_eval_multiple BoundedGroupActionData residue_family)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {κ κ' : ℝ} {a b c : WittCoordinateLift g}
theorem eqv_symm (h : Eqv κ a b) : Eqv κ b a := fun x => (h x).symm
theorem eqv_trans (h : Eqv κ a b) (h' : Eqv κ' b c) (h0 : 0 ≤ κ) (h1 : 0 ≤ κ') : Eqv (κ * κ') a c := fun x =>
  ⟨(h' x).1.trans ((mul_le_mul_of_nonneg_left (h x).1 h1).trans_eq (by ring)),
    (h x).2.trans ((mul_le_mul_of_nonneg_left (h' x).2 h0).trans_eq (by ring))⟩
theorem period_equiv_of_conjugate (h : Eqv κ a b) (ha : a ∈ exi_130 g) (hb : b ∈ exi_130 g) (e : κ ≤ κ') : Eqv κ' a b := fun x =>
  ⟨(h x).1.trans (mul_le_mul_of_nonneg_right e (norm_kernel_nonneg a ha x)),
    (h x).2.trans (mul_le_mul_of_nonneg_right e (norm_kernel_nonneg b hb x))⟩
theorem arithmetic_action_preserves_equiv (valuation_aeval_eq_one_map : analytic_differential_hypothesis_2) (h : Eqv κ a b) (ha : a ∈ exi_130 g) (hb : b ∈ exi_130 g) (h1 : 1 ≤ κ) (γ : GermExpressionBound g) :
    Eqv κ (arithmeticAction_1 γ.1 a) (arithmeticAction_1 γ.1 b) :=
  let ⟨_, _, E⟩ := valuation_aeval_eq_one_map g; (((E a ha).2.2.2 b hb).2 κ h1 h).2.2.2.1 γ
theorem arithmetic_action_inv_cancel_2 (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) (h : a ∈ exi_130 g) : arithmeticAction_1 γ.1 a ∈ exi_130 g ∧ arithmeticAction_1 γ⁻¹.1 (arithmeticAction_1 γ.1 a) = a := by
  have h1 := ((exists_square_decomposition_of_quartic g).2.2.2 _ ((exists_square_decomposition_of_quartic g).2.1 γ).1).2 a h
  have e : exists_derivation_over_algebraic_extension γ⁻¹.1 * exists_derivation_over_algebraic_extension γ.1 = 1 := (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans
    ((congrArg (fun x : GermExpressionBound g => exists_derivation_over_algebraic_extension x.1) (inv_mul_cancel γ)).trans (Matrix.map_one _ Int.cast_zero Int.cast_one))
  rw [(exists_square_decomposition_of_quartic g).1, (exists_square_decomposition_of_quartic g).1, ← h1.2.2 _ ((exists_square_decomposition_of_quartic g).2.1 γ⁻¹).1, e]
  exact ⟨h1.1, ((exists_square_decomposition_of_quartic g).2.2.1 a).1⟩
end
theorem normalized_inverse_mono {m n E : Type} [Norm E] {A : Matrix m n E} {B B' : ℝ} (h : has_normalized_inverse_data B A) (e : B ≤ B') : has_normalized_inverse_data B' A :=
  fun p q => (h p q).trans e
theorem polynomial_sum_preserves_predicate {R : Type} [Zero R] {m n : ℕ} {P : R → Prop} {A B : Matrix (Fin m) (Fin n) R} (h0 : P 0)
    (hA : ∀ a b, P (A a b)) (hB : ∀ a b, P (B a b)) (a b) : P (polynomial_sum_range_bound A B a b) := by
  simp only [polynomial_sum_range_bound, submatrix_apply]
  rcases finSumFinEquiv.symm a with a | a <;> rcases finSumFinEquiv.symm b with b | b
  exacts [hA a b, h0, h0, hB a b]
theorem upper_lift_mem_of_bound (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (g r : ℕ) : ∃ c : ℕ, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ (lam B : ℝ)
    (γ : GermExpressionBound (g + r)), laurent_series_compatible γ → 2 ≤ B → |lam + 1| ≤ B → up lam T ∈ exi_130 (g + r) → has_normalized_inverse_data B (transfer_invariant_valuation_predicate (arithmeticAction_1 γ.1 T)) →
    has_normalized_inverse_data (B ^ c) (complex_of_rooted_direction_system (arithmeticAction_1 γ.1 (up (lam + 1) T))) := by
  obtain ⟨c, H⟩ := inverse_data_height_bound l1 ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 g r
  refine ⟨c, fun T hT lam B γ hγ h1 h2 h3 h4 => ?_⟩
  obtain ⟨a1, -, a3⟩ := arithmetic_action_mem_and_projection exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply hγ hT
  have := (arithmetic_action_inv_cancel_2 exists_square_decomposition_of_quartic γ h3).1
  rw [up, a3 _ (scalar_identity_is_symm _)] at this ⊢
  exact H _ a1 lam B h1 h2 (coordinate_condition_of_lift_mem this) h4
theorem power_bound_of_polynomial_growth (c₀ c₁ c₂ c₄ : ℕ) (C : ℝ) : ∃ c : ℕ, ∀ X Y : ℝ, 2 ≤ X →
    Y = c₂ * ((X + X ^ c₁) ^ c₀ + X * X ^ c₁ + 1) + 4 * (X ^ c₁ + 2 * X + 2) + C → 2 * (Y + Y ^ c₄) ≤ X ^ c := by
  have hB : ∀ i : {X : ℝ // 2 ≤ X}, 2 ≤ i.1 := fun i => i.2
  have x := weighted_norm_bound.analytic_at_matrix_of hB
  have w := x.pow hB c₁
  have y := (((weighted_norm_bound.const hB (c₂ : ℝ)).mul (((((x.add hB w).pow hB c₀).add hB (x.mul w))).add hB (weighted_norm_bound.const hB 1))).add hB
    ((weighted_norm_bound.const hB 4).mul ((w.add hB ((weighted_norm_bound.const hB 2).mul x)).add hB (weighted_norm_bound.const hB 2)))).add hB (weighted_norm_bound.const hB C)
  obtain ⟨c, hc⟩ := (weighted_norm_bound.const hB 2).mul (y.add hB (y.pow hB c₄))
  exact ⟨c, fun X Y hX e => e ▸ (le_abs_self _).trans (hc ⟨X, hX⟩)⟩
theorem family_count_of_projector_bound {t : ℝ} {n : ℕ} (h : 2 * t ≤ n) : Real.exp t ≤ 2 ^ n := by
  have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
  calc Real.exp t ≤ Real.exp (n * (1 / 2)) := Real.exp_le_exp.2 (by linarith)
    _ ≤ 2 ^ n := by rw [Real.exp_nat_mul]; gcongr; linarith
theorem scalar_tower_growth {β : ℂ → WittCoordinateLift (g + r)} {b : WittCoordinateLift (g + r)} (lam : ℝ) (h : witt_curve_condition β b)
    (hβ : ∀ u ∈ matrix_point_compatibility, up lam (β u) ∈ exi_130 (g + r)) : up (lam + 1) b ∈ exi_130 (g + r) ∧
      Tendsto (fun y : ℝ => scalar_tower_polynomial_comparison (up (lam + 1) (β (y * I)))) atTop (𝓝 (scalar_tower_polynomial_comparison (up (lam + 1) b))) := by
  refine ⟨lift_mem_polynomial_cone h.1 fun x => ?_, ?_⟩
  · have c1 : Continuous fun T : WittCoordinateLift (g + r) => x ⬝ᵥ (up lam T).map im *ᵥ x :=
      continuous_const.dotProduct (((continuous_id.add continuous_const).matrix_map continuous_im).matrix_mulVec
        continuous_const)
    refine ge_of_tendsto ((c1.tendsto b).comp h.2) ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    exact coordinate_condition_of_lift_mem (hβ _ (by simpa [matrix_point_compatibility] using hy)) x
  · have c1 : Continuous fun T : WittCoordinateLift (g + r) => scalar_tower_polynomial_comparison (up (lam + 1) T) :=
      continuous_pi fun p => (continuous_id.add continuous_const).matrix_elem p.1.1 p.1.2
    exact (c1.tendsto b).comp h.2

section
variable {d e : Type} [Fintype d] [Fintype e] {c₀ : ℕ} {X : ℝ} {h : MvPolynomial d ℤ} {S : Set (conjugate_point_condition (configuration_permutation_subgroup g r) d e)}
  {Γ : Subgroup (GermExpressionBound (configuration_permutation_subgroup g r))} {ρ : Bool → Γ →* GermExpressionBound (g + r)} (commuting_span_involution_bound : IterateGrowthBounds c₀ X h S Γ ρ)
include commuting_span_involution_bound
theorem real_specialization_mem_of_rat (card_budget_le : analytic_continuation_condition_4) {p} (hp : p ∈ S) (j : Bool) : affine_row_derivative j p.2.1 ∈ theta_coordinate_value_pow_four_transform g r := by
  have := ((card_budget_le g r g r).1 _ _).1.1 ((commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul p hp).2 ▸ (commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul p hp).1)
  cases j
  exacts [this.1, this.2]
theorem local_condition_of_analytic_continuation (card_budget_le : analytic_continuation_condition_4) (γ : Γ) : laurent_series_compatible (g := g + g) (r := r + r) γ.1 := by
  obtain ⟨δ, h1, h2, -⟩ := (card_budget_le g r g r).2.1 _ _ ((commuting_span_involution_bound.grp γ).2.2 false) ((commuting_span_involution_bound.grp γ).2.2 true)
  rwa [show γ.1 = δ from Subtype.ext ((commuting_span_involution_bound.grp γ).1.trans h2.symm)]
theorem sym_action_equivariant (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) (γ : Γ) {p} (hp : p ∈ S) : sym (act_on_analytic_coordinates γ.1 p.2.1) = arithmeticAction_1 γ.1.1 (sym p.2.1) :=
  ((h_le_2310 _ p.2.1).2 γ.1 ((commuting_span_involution_bound.local_orbit_comparison.mem p hp).2 _ γ.2)).2.1
theorem affine_row_action_equivariant (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) (card_budget_le : analytic_continuation_condition_4) (γ : Γ) {p} (hp : p ∈ S) (j : Bool) :
    affine_row_derivative j (act_on_analytic_coordinates γ.1 p.2.1) = arithmeticAction_1 (ρ j γ).1 (affine_row_derivative j p.2.1) := by
  obtain ⟨δ, -, e, h⟩ := (card_budget_le g r g r).2.1 _ _ ((commuting_span_involution_bound.grp γ).2.2 false) ((commuting_span_involution_bound.grp γ).2.2 true)
  have h2 := h _ (real_specialization_mem_of_rat commuting_span_involution_bound card_budget_le hp false) _ (real_specialization_mem_of_rat commuting_span_involution_bound card_budget_le hp true)
  rw [← (commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul p hp).2, e, ← (commuting_span_involution_bound.grp γ).1, ← sym_action_equivariant commuting_span_involution_bound h_le_2310 γ hp] at h2
  ext a b
  rw [affine_row_derivative, h2, submatrix_apply, reindexed_block_entry]; cases j <;> rfl
theorem representation_congruent_mod_four (j : Bool) (γ : Γ) : congruent_at_prime 4 (ρ j γ).1 1 := by
  have := congruence_submatrix (injective_sigma_reindex j) (commuting_span_involution_bound.grp γ).2.1
  rwa [(commuting_span_involution_bound.grp γ).1, show (sum_root_multiplicity_eq_degree (ρ false γ).1 (ρ true γ).1).submatrix (Sum.map (reindex_sigma_of_admissible j) (reindex_sigma_of_admissible j)) (Sum.map (reindex_sigma_of_admissible j) (reindex_sigma_of_admissible j)) =
    (ρ j γ).1 by ext p q; rw [submatrix_apply, block_diagonal_entry_1]; cases j <;> rfl] at this
theorem coordinate_growth_of_norm_le (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (card_budget_le : analytic_continuation_condition_4) {p} (hp : p ∈ S) {R : ℝ} (h1 : 1 ≤ R) (h2 : ‖p.1‖ ≤ Real.exp R) :
    up (g := g + g) (r := r + r) (X * R) (sym p.2.1) ∈ exi_130 (configuration_permutation_subgroup g r) ∧ ∀ j, up (X * R) (affine_row_derivative j p.2.1) ∈ exi_130 (g + r) := by
  refine ⟨(padic_subfield_iff_matrix_identities ad_cube_apply_eq_ad_apply (commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul p hp).1 _).2 ?_, fun j => (padic_subfield_iff_matrix_identities ad_cube_apply_eq_ad_apply (real_specialization_mem_of_rat commuting_span_involution_bound card_budget_le hp j) _).2 (commuting_span_involution_bound.low p hp R h1 h2 j)⟩
  rw [(commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul p hp).2, adjoint_of_block_diagonal_sum (real_specialization_mem_of_rat commuting_span_involution_bound card_budget_le hp false) (real_specialization_mem_of_rat commuting_span_involution_bound card_budget_le hp true), analytic_parametrization_comp _ _ im rfl, ← block_diagonal_one (m := r),
    polynomial_sum_bound_smul, polynomial_sum_bound_add]
  exact (pos_def_from_blocks_zero_off_diagonal (commuting_span_involution_bound.low p hp R h1 h2 false) (commuting_span_involution_bound.low p hp R h1 h2 true)).submatrix finSumFinEquiv.symm.injective

theorem exists_paired_siegel_actions_and_conjugation_sum (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (tensor_valuation_bound : holds_for_admissible_forms.continuous_derivative_bound_3) (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) (pulled_back_operator_condition : analytic_differential_principle) (eventually_det_norm_controls_sum : holds_for_admissible_forms.analytic_regularity_hypothesis) (ht : kronecker_sum_representation_condition)
    (scaled_product_le_scaled_sq : holds_for_admissible_forms.intermediate_field_analyticity_2) (mon : holds_for_admissible_forms.lattice_pair_integral_polynomial_condition) (analytic_family_continuity : holds_for_admissible_forms.germ_subgroup_scalar_extension) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (card_budget_le : analytic_continuation_condition_4) (h_arg_12944 : polynomial_orbit_condition) :
    (∃ π, PairedSiegelActions ρ π (linear_dependence_of_minpoly_degree_bound S)) ∧ (∃ π : Γ →* GermExpressionBound (g + g), (∀ γ, (π γ).1 = algebraic_descent_of_valuation_tests (g := g + g) (r := r + r) γ.1.1) ∧
      Inv_100 (fun _ => π) ((fun (T : WittCoordinateLift ((g + g) + (r + r))) _ => local_component_lifting T) '' ((fun p => sym p.2.1) '' S))) ∧
    ∀ p ∈ S, ∀ q ∈ S, ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → Γ), ∀ Y : upper_half_plane_relation ((g + g) + (r + r)) ℚ, rational_block_condition Y →
      (transfer_invariant_valuation_predicate (sym p.2.1) - transfer_invariant_valuation_predicate (sym q.2.1)) * is_admissible_matrix.toC Y - is_admissible_matrix.toC Y * (transfer_invariant_valuation_predicate (sym p.2.1) - transfer_invariant_valuation_predicate (sym q.2.1)) =
        ∑ i, c i • is_admissible_matrix.toC (exists_derivation_over_algebraic_extension (γ i).1.1 * Y * exists_derivation_over_algebraic_extension (γ i)⁻¹.1.1 - Y) := by
  choose π hπ using fun j => exists_upper_left_block_representation dot_product_singleton_words (ρ j) fun γ => (commuting_span_involution_bound.grp γ).2.2 j
  obtain ⟨π₂, hπ₂⟩ := exists_upper_left_block_representation (g := g + g) (r := r + r) dot_product_singleton_words Γ.subtype (local_condition_of_analytic_continuation commuting_span_involution_bound card_budget_le)
  let Z : EquivariantAnalyticProjection S Γ (g + g) := ⟨reindexed_term_comparison (Fin.castAdd (r + r)), π₂,
    fun p hp => ⟨analytic_at_reindex _ _, show sym _ ∈ exi_130 _ by rw [sym_reindex]; exact (commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul p hp).1.2⟩, fun γ p hp => by
      show scalar_tower_polynomial_comparison (local_component_lifting (g := g + g) (r := r + r) (sym (act_on_analytic_coordinates γ.1 p.2.1))) = scalar_tower_polynomial_comparison (arithmeticAction_1 (π₂ γ).1 (sym (reindexed_term_comparison _ p.2.1)))
      rw [sym_action_equivariant commuting_span_involution_bound h_le_2310 γ hp, (arithmetic_action_mem_and_projection exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply (local_condition_of_analytic_continuation commuting_span_involution_bound card_budget_le γ) (commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul p hp).1).2.1, hπ₂, sym_reindex]
      rfl⟩
  have lie_bracket_matrix_intertwine : ∀ γ : Γ, congruent_at_prime 4 (Z.π γ).1 1 := fun γ => by
    show congruent_at_prime 4 (π₂ γ).1 1
    rw [hπ₂]; exact congruence_submatrix (Fin.castAdd_injective _ _) (commuting_span_involution_bound.grp γ).2.1
  obtain ⟨C, hC⟩ := commuting_span_involution_bound.two
  obtain ⟨𝔩, d1, d2⟩ := h_arg_12944 (g + g) (r + r) d e _ S Γ |C| commuting_span_involution_bound.local_orbit_comparison commuting_span_involution_bound.conn (fun p hp => (commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul p hp).1)
    (fun γ hγ => local_condition_of_analytic_continuation commuting_span_involution_bound card_budget_le ⟨γ, hγ⟩) fun p hp R h1 h2 h3 => by
      have := fun j a b => (hC p hp R h1 h2 h3 j a b).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith))
      rw [(commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul p hp).2, adjoint_of_block_diagonal_sum (real_specialization_mem_of_rat commuting_span_involution_bound card_budget_le hp false) (real_specialization_mem_of_rat commuting_span_involution_bound card_budget_le hp true)]
      exact polynomial_sum_preserves_predicate (P := fun z : ℂ => |z.im| ≤ |C| * R) (by rw [zero_im, abs_zero]; positivity) (this false) (this true)
  have hm := fun p hp q hq => sum_conjugate_transforms d2 (d1 p hp q hq)
  refine ⟨⟨π, ?_, fun j γ => ⟨(commuting_span_involution_bound.grp γ).2.2 j, hπ j γ⟩, ?_, ?_, ?_⟩, ⟨π₂, hπ₂, ?_⟩, hm⟩
  · rintro _ ⟨p, hp, rfl⟩ j; exact real_specialization_mem_of_rat commuting_span_involution_bound card_budget_le hp j
  · rintro γ _ ⟨p, hp, rfl⟩
    exact ⟨_, commuting_span_involution_bound.local_orbit_comparison.der_100 γ.1 γ.2 p hp, funext fun j => affine_row_action_equivariant commuting_span_involution_bound h_le_2310 card_budget_le γ hp j⟩
  · have := separation_of_mutual_dependence deriv_eq_sub_base_value tensor_valuation_bound pulled_back_operator_condition eventually_det_norm_controls_sum ht scaled_product_le_scaled_sq mon analytic_family_continuity count_le_succ_height_mul_pi commuting_span_involution_bound.local_orbit_comparison commuting_span_involution_bound.conn Z π ⟨fun p hp => ⟨fun j => scalar_tower_polynomial_comparison (local_component_lifting (affine_row_derivative j p.2.1)), ?_⟩,
      fun γ => ?_⟩ lie_bracket_matrix_intertwine
    · rw [linear_dependence_of_minpoly_degree_bound, Set.image_image]
      convert this using 4 with p _ j
      show _ = sym (reindexed_term_comparison (exists_map_of_aeval_eq_zero_iff j) (reindexed_term_comparison (Fin.castAdd (r + r)) p.2.1))
      rw [sym_reindex, sym_reindex]
      ext a b
      simp only [local_component_lifting, affine_row_derivative, submatrix_apply, reindex_cast_add]
    · show scalar_tower_polynomial_comparison (local_component_lifting (g := g + g) (r := r + r) (sym p.2.1)) =
        scalar_tower_polynomial_comparison (polynomial_sum_range_bound (sym (scalar_tower_polynomial_comparison (local_component_lifting (affine_row_derivative false p.2.1)))) (sym (scalar_tower_polynomial_comparison (local_component_lifting (affine_row_derivative true p.2.1)))))
      rw [sym_of_symmetric (τ := local_component_lifting _) (real_specialization_mem_of_rat commuting_span_involution_bound card_budget_le hp false).2.1, sym_of_symmetric (τ := local_component_lifting _) (real_specialization_mem_of_rat commuting_span_involution_bound card_budget_le hp true).2.1,
        ← local_lift_preserves_composition, ← (commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul p hp).2]
    · simp only [hπ]
      exact (hπ₂ γ).trans ((congrArg algebraic_descent_of_valuation_tests (commuting_span_involution_bound.grp γ).1).trans (paired_matrix_action_compatibility fun j => (ρ j γ).1))
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨n, c, γ, H⟩ := hm p hp q hq
    refine ⟨n, c, γ, fun Y hY => ?_⟩
    have := H Y hY
    simp only [fun γ => (commuting_span_involution_bound.grp γ).1, map_inv] at this
    simp only [← (commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul p hp).2, ← (commuting_span_involution_bound.eval_sum_elim_eq_algebra_map_mul q hq).2]
    exact this
  · have := analytic_bound_of_invariant_principal_open deriv_eq_sub_base_value tensor_valuation_bound eventually_det_norm_controls_sum ht scaled_product_le_scaled_sq mon analytic_family_continuity count_le_succ_height_mul_pi commuting_span_involution_bound.local_orbit_comparison commuting_span_involution_bound.conn Z lie_bracket_matrix_intertwine
    rw [Set.image_image]
    convert this using 4 with p j
    exact (sym_reindex _ _).symm
end
end is_admissible_matrix.galois_equivariant_correspondence_growth
