import P.FiniteIndexSpanConditionMono_M39443
import P.IsTermGroupedCoefficients_M08433
import P.ExistsFrameChangeDetAutomorphy_M21942
import P.TwoPowLeExp_M32906
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3
open Matrix Complex SiegelGeometry Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data HasComplexityBound ArithmeticHypotheses SplitLieQuotient Inv_100 GeneratedSublattice Eqv conjugate_germ_representation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open SiegelGeometry.weighted_degree_sequence_condition.G

def int_102 (γ : GermExpressionBound (g + r)) (γ₀ : GermExpressionBound g) : Prop := laurent_series_compatible γ ∧ γ₀.1 = algebraic_descent_of_valuation_tests γ.1
section
variable (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (dot_product_singleton_words : matrix_translation_half_bound) {γ δ : GermExpressionBound (g + r)} {γ₀ δ₀ : GermExpressionBound g}
include dot_product_singleton_words
theorem int_102.exists_approx_of_decomposition_invariant (h : int_102 γ γ₀) : ∃ b c, c.IsSymm ∧ exists_derivation_over_algebraic_extension γ.1 = rel_index_bound_and_finite_cover (exists_derivation_over_algebraic_extension γ₀.1) b c := by
  obtain ⟨γ', h1, b, c, hc, e⟩ := (((dot_product_singleton_words g r).1 ℚ).1 _).1 ((dot_product_singleton_words g r).2.2.1 γ h.1).1
  have e1 : exists_derivation_over_algebraic_extension γ₀.1 = γ' := by
    rw [h.2, ← (((dot_product_singleton_words g r).1 ℚ).2.2 γ' h1 b c).1, ← e]
    rfl
  exact ⟨b, c, hc, e1 ▸ e⟩
theorem exists_intertwining_of_laurent_compatibility (h : laurent_series_compatible γ) : ∃ γ₀, int_102 γ γ₀ :=
  let ⟨_, γ₀, _, _, e, _⟩ := (dot_product_singleton_words g r).2.2.1 γ h
  ⟨γ₀, h, e⟩
include exists_square_decomposition_of_quartic
theorem int_102.mul (h : int_102 γ γ₀) (h' : int_102 δ δ₀) : int_102 (γ * δ) (γ₀ * δ₀) := by
  obtain ⟨P, hP⟩ := (dot_product_singleton_words g r).2.1
  refine ⟨(hP _).1 (P.mul_mem ((hP _).2 h.1) ((hP _).2 h'.1)), Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_⟩
  obtain ⟨b, c, -, e⟩ := h.exists_approx_of_decomposition_invariant dot_product_singleton_words
  obtain ⟨b', c', -, e'⟩ := h'.exists_approx_of_decomposition_invariant dot_product_singleton_words
  change exists_derivation_over_algebraic_extension (γ₀ * δ₀).1 = algebraic_descent_of_valuation_tests (exists_derivation_over_algebraic_extension (γ * δ).1)
  rw [is_admissible_matrix.germ_value_mul, is_admissible_matrix.germ_value_mul, e, e', (((dot_product_singleton_words g r).1 ℚ).2.2 _ ((exists_square_decomposition_of_quartic g).2.1 γ₀).1 b c).2.1,
    (((dot_product_singleton_words g r).1 ℚ).2.2 _ (mul_mem ((exists_square_decomposition_of_quartic g).2.1 γ₀).1 ((exists_square_decomposition_of_quartic g).2.1 δ₀).1) _ _).1]
theorem int_102.exi_104 (h : int_102 γ γ₀) : int_102 γ⁻¹ γ₀⁻¹ := by
  obtain ⟨P, hP⟩ := (dot_product_singleton_words g r).2.1
  obtain ⟨γ', h'⟩ := exists_intertwining_of_laurent_compatibility dot_product_singleton_words ((hP _).1 (P.inv_mem ((hP _).2 h.1)))
  have e := (h'.mul exists_square_decomposition_of_quartic dot_product_singleton_words h).2
  rw [inv_mul_cancel] at e
  have e1 : γ' * γ₀ = 1 := Subtype.ext (e.trans
    (Matrix.submatrix_one _ ((Fin.castAdd_injective g r).sumMap (Fin.castAdd_injective g r))))
  rwa [← eq_inv_of_mul_eq_one_left e1]
theorem int_102.local_component_lifting (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (h : int_102 γ γ₀) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) :
    is_admissible_matrix.local_component_lifting (arithmeticAction_1 γ.1 T) = arithmeticAction_1 γ₀.1 (is_admissible_matrix.local_component_lifting T) := by
  obtain ⟨b, c, hc, e⟩ := h.exists_approx_of_decomposition_invariant dot_product_singleton_words
  obtain ⟨z0, bounded_complexity_polynomial_locus, -⟩ := (ad_cube_apply_eq_ad_apply g r).1 T hT
  have e1 := ((ad_cube_apply_eq_ad_apply g r).2.1 (is_admissible_matrix.local_component_lifting T) hT.2 (elliptic_quotient_parameter T) _ bounded_complexity_polynomial_locus).2.2.2.2 _ ((exists_square_decomposition_of_quartic g).2.1 γ₀).1 b c hc
  rw [z0, ← e, ← (exists_square_decomposition_of_quartic (g + r)).1, ← (exists_square_decomposition_of_quartic g).1] at e1
  rw [e1]
  ext i j
  simp [is_admissible_matrix.local_component_lifting, field_range_le_of_ratios_generate]
theorem arithmetic_action_mem_and_mul (number_field_polynomial_data_2 : upper_half_plane_action_laws) (h : laurent_series_compatible γ) (h' : laurent_series_compatible δ) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) :
    arithmeticAction_1 δ.1 T ∈ theta_coordinate_value_pow_four_transform g r ∧ arithmeticAction_1 (γ * δ).1 T = arithmeticAction_1 γ.1 (arithmeticAction_1 δ.1 T) := by
  obtain ⟨a, -, b⟩ := (number_field_polynomial_data_2 g r T hT).2.2.2 _ ((dot_product_singleton_words g r).2.2.1 δ h').1
  rw [(exists_square_decomposition_of_quartic (g + r)).1, (exists_square_decomposition_of_quartic (g + r)).1, (exists_square_decomposition_of_quartic (g + r)).1, is_admissible_matrix.germ_value_mul]
  exact ⟨a, b _ ((dot_product_singleton_words g r).2.2.1 γ h).1⟩
theorem small_range_action_1 (linear_independence_eq : analytic_continuity_condition_11) (h : laurent_series_compatible γ) {𝔩 h_arg_6425 : Lie (g + r)} (c : SiegelGeometry.RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔩 h_arg_6425) {T : WittCoordinateLift (g + r)} (a : is_admissible_matrix.SmallRangeSequence 𝔩 T) :
    is_admissible_matrix.SmallRangeSequence h_arg_6425 (arithmeticAction_1 γ.1 T) := by
  rw [(exists_square_decomposition_of_quartic (g + r)).1]
  exact (((linear_independence_eq g r _ ((dot_product_singleton_words g r).2.2.1 γ h).1).2.2.2 _ _ c).2.2 T a.1).2.1 a
end

theorem exponential_parameter_bound_2 (C n W Y : ℝ) (c k N : ℕ) (hC : 1 ≤ C) (hn : 0 ≤ n) (hW : 0 ≤ W) (hY : 2 ≤ Y)
    (hk : (2 : ℝ) ^ k ≤ Real.exp ((2 * c + 3) * Y)) (hN : (N : ℝ) ≤ Real.exp W) {B : ℝ}
    (hB : B = Real.exp (2 * (W + (C + n + 2 * c + 8) * Y))) :
    2 ≤ B ∧ C ≤ B ∧ Real.exp Y ≤ B ∧ N ≤ B ∧ 3 * 2 ^ k * (n * (n * (N * Real.exp Y) * N)) ≤ B := by
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have a1 : 0 ≤ c * Y := by positivity
  have a2 : C ≤ C * Y := by nlinarith
  have a3 : n ≤ n * Y := by nlinarith
  subst hB
  refine ⟨(weighted_degree_sequence_condition.bounded_integral_relation_of_rational.self_le_exp 2).trans (Real.exp_le_exp.2 (by linarith)), (weighted_degree_sequence_condition.bounded_integral_relation_of_rational.self_le_exp C).trans (Real.exp_le_exp.2 (by linarith)),
    Real.exp_le_exp.2 (by linarith), hN.trans (Real.exp_le_exp.2 (by linarith)), ?_⟩
  calc _ ≤ Real.exp 3 * Real.exp ((2 * c + 3) * Y) * (Real.exp n * (Real.exp n * (Real.exp W * Real.exp Y) * Real.exp W)) := by
        gcongr <;> exact weighted_degree_sequence_condition.bounded_integral_relation_of_rational.self_le_exp _
    _ ≤ _ := by
        simp only [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)

theorem matrix_differential_continuation (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (tensor_valuation_bound : holds_for_admissible_forms.continuous_derivative_bound_3) (valuation_aeval_eq_one_map : weighted_degree_sequence_condition.analytic_differential_hypothesis_2) (ch : weighted_degree_sequence_condition.analytic_matrix_condition_17) (prop : weighted_degree_sequence_condition.polynomial_derivative_condition_5) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound)
    (number_field_polynomial_data_2 : upper_half_plane_action_laws) (linear_independence_eq : analytic_continuity_condition_11) (differential_bound_of_generators : normalizer_and_conjugation_compatibility) (exists_uniform_lattice_bound_1 : theta_stabilizer_action_norm_bound) (fix : valuation_extension_hypothesis_5) (adm : matrix_differentiability_condition) (c1 : exists_dvd_of_box_dimension) (c2 : card_common_zeros_le_of_not_dvd) (analytic_matrix_submodule_bound : uniform_transform_bound_2) (finite_type_of_linear_independence : finite_index_family_15) :
    residue_family := by
  intro g r c₀
  obtain ⟨C, hC, hE⟩ := valuation_aeval_eq_one_map g
  obtain ⟨_, -, hle_121⟩ := valuation_aeval_eq_one_map (g + r)
  obtain ⟨coordinate_transform, hB⟩ := exists_uniform_lattice_bound_1 g r
  obtain ⟨c₁, h₁⟩ := c1 g r
  obtain ⟨c₂, h₂⟩ := c2 g r
  obtain ⟨isa_101, hA⟩ := analytic_matrix_submodule_bound g r c₀
  obtain ⟨c, hc⟩ := weighted_degree_sequence_condition.bounded_integral_relation_of_rational.exists_exponential_majorant (((c₁ + c₂) * (coordinate_transform + 1) * 2 : ℕ) : ℝ) (C + Fintype.card (power_series_order_ideal (g + r)) + 2 * c₁ + 8)
    (2 * c₁ + 3) (Nat.cast_nonneg _) (by positivity) (by positivity) isa_101
  refine ⟨c * isa_101, fun Γ _ ρ π 𝒯 A a lam Y δ D hδ hb => ?_⟩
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
