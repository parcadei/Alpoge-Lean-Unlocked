import P.CoefficientBoundOfAlgebraicIndependenc_M75417

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.subfield_descent
open Matrix Complex SiegelGeometry
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r n : ℕ}

namespace U
def lie_coordinate_locus (𝔥 : Lie g) (B : Submodule ℚ (power_series_order_ideal g → ℚ)) (L : Submodule ℚ (Fin n → ℚ)) : Set (WittCoordinateLift (g + (n + 1))) :=
  {T | ∃ τ ∈ exists_uniform_specialization_bounds 𝔥, ∃ v ∈ rational_span ℝ (B : Set (power_series_order_ideal g → ℚ)), ∃ w ∈ rational_span ℂ (L : Set (Fin n → ℚ)), ∃ a,
    T = field_range_le_of_ratios_generate τ (commuting_span_involution_bound n v) (coefficient_bound_of_algebraic_independence a w)}
def PolarizedPeriodData (𝔥 : Lie g) (B : Submodule ℚ (power_series_order_ideal g → ℚ)) (v₀ : power_series_order_ideal g → ℚ) (L : Submodule ℚ (Fin n → ℚ)) (w₀ : Fin n → ℚ) :
    Set (WittCoordinateLift (g + (n + 1))) :=
  {T | ∃ τ ∈ exists_uniform_specialization_bounds 𝔥, ∃ v ∈ rational_span ℝ (B : Set (power_series_order_ideal g → ℚ)), ∃ w ∈ rational_span ℂ (L : Set (Fin n → ℚ)), ∃ a,
    T = field_range_le_of_ratios_generate τ (commuting_span_involution_bound n fun i => (v₀ i : ℝ) + v i) (coefficient_bound_of_algebraic_independence a fun j => (w₀ j : ℂ) + w j)}
abbrev extended_lie_algebra (𝔥 : Lie g) (B : Submodule ℚ (power_series_order_ideal g → ℚ)) (L : Submodule ℚ (Fin n → ℚ)) : Lie (g + (n + 1)) :=
  mk true 𝔥 (B.map (coordinate_column_map ℚ (power_series_order_ideal g) n)) (LocalMatrixAlgebraData L)
theorem mem_sequence_set_iff_small_range {𝔪 : Lie (g + r)} {T₀ : WittCoordinateLift (g + r)} (h : SmallRangeSequence 𝔪 T₀) (T : WittCoordinateLift (g + r)) : T ∈ analytic_sequence_of_auxiliary_hypotheses 𝔪 T₀ ↔ SmallRangeSequence 𝔪 T :=
  ⟨fun a => ⟨a.1, h.2.1, by simpa using add_mem a.2 h.2.2⟩, fun a => ⟨a.1, sub_mem a.2.2 h.2.2⟩⟩
theorem period_mem_substitution_relations (l1 : coefficientNorm_1) {𝔥 : Lie g} {τ : WittCoordinateLift g} : τ ∈ exists_uniform_specialization_bounds 𝔥 ↔ τ ∈ exi_130 g ∧ complex_of_rooted_direction_system τ ∈ derivation_residue_set 𝔥 :=
  and_congr_right fun h => ⟨fun ⟨J, a, b⟩ => ((((l1 g).1 τ h).2.2.2.2 J).1 b) ▸ a,
    fun a => ⟨_, a, (((l1 g).1 τ h).2.2.2.2 _).2 rfl⟩⟩
theorem lie_coordinate_locus_criterion {𝔥 : Lie g} {B v₀ L w₀} : exists_limit_polynomial_system (n := n) 𝔥 B v₀ L w₀ ⊆ exists_etale_algebra_of_polynomials g n := by
  rintro p ⟨a, -, w, -, e⟩
  exact ⟨a.1, fun j => by rw [e]; exact exp_ne_zero _⟩

structure IrreducibleChartCriterion : Prop where
  H : WeightedAutomorphyFactor
  l1 : coefficientNorm_1
  exists_affine_fourth_power_repr : exponential_coordinate_list
  polynomial_matrix_data_5 : small_range_lie_subspace_laws
  lie_compatible_arithmetic_action : continuous_polynomial_condition_36
  core_condition_22 : analytic_continuity_condition_1
  linear_independence_eq : analytic_continuity_condition_11
  analytic_compatibility : analytic_continuation_condition_5
  number_field_eq : analytic_continuation_condition_40
  exponent_condition : annihilator_continuity_condition
  evr_100 : vector_submodule_of_matrix
namespace IrreducibleChartCriterion
variable (Y : IrreducibleChartCriterion)
include Y
theorem exists_coordinate_slice_degree_lt_three (b : is_projective_tensor_power g r ℚ) {c : IteratedIdealBounds r ℚ} (h : c.IsSymm) : map_matrix_projector_formulas (rel_index_bound_and_finite_cover 1 b c) :=
  (((Y.H.dot_product_singleton_words g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, h, rfl⟩
theorem symmetric_period_translation {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) (v : is_projective_tensor_power g r ℝ) {s : WittCoordinateLift r} (hs : s.IsSymm) (b : is_projective_tensor_power g r ℚ) {c : IteratedIdealBounds r ℚ}
    (h : c.IsSymm) : upper_half_plane_action (rel_index_bound_and_finite_cover 1 b c) (field_range_le_of_ratios_generate τ v s) = field_range_le_of_ratios_generate τ (v + exists_positive_trace_ratio b) (s + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio c + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) v)) ∧
      (s + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio c + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) v)).IsSymm := by
  have e : toR (1 : upper_half_plane_relation g ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have a := ((Y.H.ad_cube_apply_eq_ad_apply g r).2.1 τ hτ v s hs).2.2.2.2 1 (one_mem _) b c h
  have b' := Y.H.directional_difference_is_symmetric 1 b h v
  rw [valuation_of_directional_difference] at b'
  rw [e, Matrix.one_mul] at a b'
  rw [((Y.H.exists_square_decomposition_of_quartic g).2.2.1 τ).1] at a
  exact ⟨a, hs.add (symmetric_transform b')⟩
theorem trans {α : upper_half_plane_relation (g + r) ℚ} (p : map_matrix_projector_formulas α) {𝔲 : Sub r} {𝔩 : Lie (g + r)} {T} (a : SmallRangeSequence 𝔩 T) (u : bounded_doubled_coordinates g 𝔲 ≤ 𝔩) :
    ∃ h_arg_6425, SmallRangeSequence h_arg_6425 (upper_half_plane_action α T) ∧ bounded_doubled_coordinates g 𝔲 ≤ h_arg_6425 ∧ upper_half_plane_action α '' analytic_sequence_of_auxiliary_hypotheses 𝔩 T = analytic_sequence_of_auxiliary_hypotheses h_arg_6425 (upper_half_plane_action α T) ∧ dyadic_quadratic_valuation_bound h_arg_6425 (upper_half_plane_action α T) = dyadic_quadratic_valuation_bound 𝔩 T := by
  obtain ⟨h_arg_6425, j⟩ := (Y.lie_compatible_arithmetic_action _ _ p.1).1 𝔩
  obtain ⟨-, x, y, z⟩ := ((Y.linear_independence_eq g r _ p).2.2.2 𝔩 h_arg_6425 j).2.2 T a.1
  refine ⟨h_arg_6425, x a, fun A hA => ?_, y, z⟩
  have d := SymplecticGroup.symplectic_det p.1
  have e : α * (α⁻¹ * A * α) * α⁻¹ = A := by
    rw [Matrix.mul_assoc α⁻¹, Matrix.mul_nonsing_inv_cancel_left _ _ d, Matrix.mul_nonsing_inv_cancel_right _ _ d]
  have k := (j _).1 (u (((Y.linear_independence_eq g r _ p).2.1 𝔲 (α⁻¹ * A * α)).2 (by rw [e]; exact hA)))
  rwa [e] at k
theorem involution_span_identity {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) (v : power_series_order_ideal g → ℝ) (v₀ : power_series_order_ideal g → ℚ) (a₀ : ℚ) (w₀ : Fin n → ℚ) : ∃ t : ℂ, ∀ a w,
    upper_half_plane_action (rel_index_bound_and_finite_cover 1 (commuting_span_involution_bound n v₀) (coefficient_bound_of_algebraic_independence a₀ w₀)) (field_range_le_of_ratios_generate τ (commuting_span_involution_bound n v) (coefficient_bound_of_algebraic_independence a w)) =
      field_range_le_of_ratios_generate τ (commuting_span_involution_bound n fun i => (v₀ i : ℝ) + v i) (coefficient_bound_of_algebraic_independence (a + t) fun j => (w₀ j : ℂ) + w j) := by
  obtain ⟨t, ht⟩ := exists_pairing_scalar (n := n) (fun i => (v₀ i : ℝ)) v
  have e1 : exists_positive_trace_ratio (commuting_span_involution_bound n v₀) = commuting_span_involution_bound n fun i => (v₀ i : ℝ) := map_span_matrix _ Rat.cast_zero v₀
  have e2 : exists_positive_trace_ratio (coefficient_bound_of_algebraic_independence a₀ w₀) = coefficient_bound_of_algebraic_independence (a₀ : ℝ) fun j => (w₀ j : ℝ) := coefficient_bound_map_1 (Rat.castHom ℝ) a₀ w₀
  have spe_100 : ∀ (a : ℝ) (w : Fin n → ℝ), exists_nonzero_twisted_power_sum (coefficient_bound_of_algebraic_independence a w) = coefficient_bound_of_algebraic_independence (a : ℂ) fun j => (w j : ℂ) := coefficient_bound_map_1 ofRealHom
  refine ⟨(((a₀ : ℝ) + 2⁻¹ * t : ℝ) : ℂ), fun a w => ?_⟩
  rw [(Y.symmetric_period_translation hτ _ (coefficient_matrix_is_symm a w) _ (coefficient_matrix_is_symm a₀ w₀)).1, e1, e2, ht, coefficient_bound_smul, total_degree_add_le_of_le, spe_100, total_degree_add_le_of_le, ← commuting_span_bound_add]
  congr 2
  · exact add_comm _ _
  · funext j
    simp [add_comm]
theorem move (𝔥 : Lie g) (B) (v₀ : power_series_order_ideal g → ℚ) (L) (a₀ : ℚ) (w₀ : Fin n → ℚ) :
    upper_half_plane_action (rel_index_bound_and_finite_cover 1 (commuting_span_involution_bound n v₀) (coefficient_bound_of_algebraic_independence a₀ w₀)) '' lie_coordinate_locus 𝔥 B L = PolarizedPeriodData 𝔥 B v₀ L w₀ := by
  ext T
  constructor
  · rintro ⟨_, ⟨τ, hτ, v, wed_100, w, hw, a, rfl⟩, rfl⟩
    obtain ⟨t, ht⟩ := Y.involution_span_identity hτ.1 v v₀ a₀ w₀
    exact ⟨τ, hτ, v, wed_100, w, hw, _, ht a w⟩
  · rintro ⟨τ, hτ, v, wed_100, w, hw, a, rfl⟩
    obtain ⟨t, ht⟩ := Y.involution_span_identity hτ.1 v v₀ a₀ w₀
    exact ⟨_, ⟨τ, hτ, v, wed_100, w, hw, a - t, rfl⟩, by rw [ht, sub_add_cancel]⟩
theorem indicator_decomposition_bound {𝔥 : Lie g} {B L} (t : IndicatorDecomposition (r := r) 𝔥 B L) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) (v : is_projective_tensor_power g r ℝ) {s : WittCoordinateLift r}
    (hs : s.IsSymm) : SmallRangeSequence (is_admissible_matrix.mk true 𝔥 B L) (field_range_le_of_ratios_generate τ v s) ↔ τ ∈ exists_uniform_specialization_bounds 𝔥 ∧ v ∈ extend_matrix_subspace ℝ B ∧ s ∈ extend_matrix_subspace ℂ L := by
  rw [((Y.analytic_compatibility g r _ (Y.H.pow_mul_mem_of_span_mul_le hτ v hs)).2.1 𝔥 B L t).1, Y.H.local_component_lifting_recover hτ v hs, Y.H.quotient_parameter_reconstruction hτ v hs, Y.H.recover_semisimple_parameter hτ v hs,
    period_mem_substitution_relations Y.l1]
  exact and_congr_left' ⟨fun a => ⟨a.1, a.2.2⟩, fun a => ⟨a.1, t.1, a.2⟩⟩
theorem log_bound_of_coordinate_estimates {𝔥 : Lie g} {B : Submodule ℚ (power_series_order_ideal g → ℚ)} {L : Submodule ℚ (Fin n → ℚ)}
    (t : IndicatorDecomposition 𝔥 (B.map (coordinate_column_map ℚ (power_series_order_ideal g) n)) (LocalMatrixAlgebraData L)) (T) : SmallRangeSequence (extended_lie_algebra 𝔥 B L) T ↔ T ∈ lie_coordinate_locus 𝔥 B L := by
  constructor
  · intro a
    obtain ⟨τ, hτ, v, s, hs, rfl⟩ := Y.H.rep a.1
    obtain ⟨x, y, z⟩ := (Y.indicator_decomposition_bound t hτ v hs).1 a
    obtain ⟨v', wed_100, rfl⟩ := mem_column_span_iff.1 y
    obtain ⟨w, hw, a', rfl⟩ := mem_diagonal_extension_iff.1 z
    exact ⟨τ, x, v', wed_100, w, hw, a', rfl⟩
  · rintro ⟨τ, hτ, v, wed_100, w, hw, a, rfl⟩
    exact (Y.indicator_decomposition_bound t hτ.1 _ (coefficient_matrix_is_symm a w)).2 ⟨hτ, mem_column_span_iff.2 ⟨v, wed_100, rfl⟩, mem_diagonal_extension_iff.2 ⟨w, hw, a, rfl⟩⟩
theorem exists_nonzero_specialization_factor {𝔥 : Lie g} (h : upper_half_plane_condition_1 𝔥) {B : Submodule ℚ (power_series_order_ideal g → ℚ)} (hB : ∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B) (v₀)
    (L : Submodule ℚ (Fin n → ℚ)) (w₀) {τ} (hτ : τ ∈ exists_uniform_specialization_bounds 𝔥) : ∃ 𝔪 T, SmallRangeSequence 𝔪 T ∧ bounded_doubled_coordinates g (successor_subspace n) ≤ 𝔪 ∧
    analytic_sequence_of_auxiliary_hypotheses 𝔪 T = PolarizedPeriodData 𝔥 B v₀ L w₀ ∧ 2 * dyadic_quadratic_valuation_bound 𝔪 T = 2 * SiegelGeometry.dyadic_quadratic_valuation_bound 𝔥 τ + Module.finrank ℚ (B.map (coordinate_column_map ℚ (power_series_order_ideal g) n)) +
      2 * Module.finrank ℚ (LocalMatrixAlgebraData L) := by
  have t := exi_200 h hB L
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := (Y.H.m1 g (n + 1)).2.2.2 true _ _ _ t
  have a := (Y.log_bound_of_coordinate_estimates t _).2 ⟨τ, hτ, 0, zero_mem _, 0, zero_mem _, 0, rfl⟩
  obtain ⟨𝔪, x, y, z, d⟩ := Y.trans (Y.exists_coordinate_slice_degree_lt_three (commuting_span_involution_bound n v₀) (coefficient_matrix_is_symm 0 w₀)) (𝔲 := successor_subspace n) a fun A hA => by
    obtain ⟨S, hS, rfl⟩ := ((Y.H.m1 g (n + 1)).2.2.1 _ A).1 hA
    exact (shifted_commutator_sandwich_eq_zero _).2 ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, Submodule.mem_sup_left hS, rfl⟩
  refine ⟨𝔪, _, x, y, ?_, ?_⟩
  · rw [← z, ← Y.move 𝔥 B v₀ L 0 w₀]
    exact congrArg _ (Set.ext fun T => (mem_sequence_set_iff_small_range a T).trans (Y.log_bound_of_coordinate_estimates t T))
  · have := (((Y.analytic_compatibility g (n + 1) _ a.1).2.2.1 _ a.2.1 (LieSubalgebra.le_normalizer _ ((shifted_commutator_sandwich_eq_zero _).2
      ⟨1, fun e => absurd e (by decide), 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, rfl⟩))).2.2.2
      (((Y.core_condition_22 g (n + 1)).2.2 _ a.1).2.2.1 _ a).1).2.2
    rw [mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, Y.H.local_component_lifting_recover hτ.1 _ (coefficient_matrix_is_symm 0 0)] at this
    rw [d]
    exact this
theorem period_coordinate_coefficient_bound (M : ℕ) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) (x : power_series_order_ideal g → ℝ) (u : Fin n → ℂ) :
    co M (exists_combined_theta_data (τ, eve_101 τ x, fun j => eval_product_coeff_relation (u j))) = co M (field_range_le_of_ratios_generate τ (commuting_span_involution_bound n x) (coefficient_bound_of_algebraic_independence (mem_of_automorphic_norm_identity τ x) u)) := by
  obtain ⟨k, hk⟩ := exists_integer_period_shift u
  rw [combined_theta_data_apply, hk, involution_succ_zero, add_right_comm, total_degree_add_le_of_le 0 _ u, zero_add, add_zero]
  have s1 := coefficient_matrix_is_symm (mem_of_automorphic_norm_identity τ x) u
  have s2 := s1.add (coefficient_matrix_is_symm 0 fun j => (k j : ℂ))
  funext o
  rw [(((Y.evr_100 g _).1 _ (Y.H.pow_mul_mem_of_span_mul_le hτ _ s1)).2.2.2 M o).1, (((Y.evr_100 g _).1 _ (Y.H.pow_mul_mem_of_span_mul_le hτ _ s2)).2.2.2 M o).1,
    Y.H.local_component_lifting_recover hτ _ s1, Y.H.local_component_lifting_recover hτ _ s2, Y.H.quotient_parameter_reconstruction hτ _ s1, Y.H.quotient_parameter_reconstruction hτ _ s2, Y.H.recover_semisimple_parameter hτ _ s1, Y.H.recover_semisimple_parameter hτ _ s2, quadratic_exp_invariant_int_shift]
variable {M : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}
theorem theta_elimination_iff (D : dist_le_of_observable_family_close g (n + 1) M (successor_subspace n)) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) (x : power_series_order_ideal g → ℝ) (u : Fin n → ℂ) {T}
    (hT : T ∈ theta_coordinate_value_pow_four_transform g (n + 1)) : HomogeneousEliminationData (D.θ (exists_combined_theta_data (τ, eve_101 τ x, fun j => eval_product_coeff_relation (u j)))) (D.θ T) ↔
      ∃ γ ∈ iterated_ratio_analytic_criterion g (n + 1) M, ∃ a, T = arithmeticAction_1 γ.1 (field_range_le_of_ratios_generate τ (commuting_span_involution_bound n x) (coefficient_bound_of_algebraic_independence a u)) := by
  have s1 := coefficient_matrix_is_symm (mem_of_automorphic_norm_identity τ x) u
  have m := Y.H.pow_mul_mem_of_span_mul_le hτ (commuting_span_involution_bound n x) s1
  have k : ∀ t : ℂ, field_range_le_of_ratios_generate τ (commuting_span_involution_bound n x) (coefficient_bound_of_algebraic_independence (mem_of_automorphic_norm_identity τ x) u) + idempotent_glue_mul g (t • single 0 0 1) = field_range_le_of_ratios_generate τ (commuting_span_involution_bound n x) (coefficient_bound_of_algebraic_independence (mem_of_automorphic_norm_identity τ x + t) u) :=
    fun t => by rw [← Y.H.add_block_eq_reconstruct hτ _ s1, involution_succ_zero, total_degree_add_le_of_le, add_zero]
  rw [dist_le_of_observable_family_close.θ, dist_le_of_observable_family_close.θ, Y.period_coordinate_coefficient_bound M hτ, D.sep _ m T hT, (((Y.core_condition_22 g _).2.2 _ m).2.2.2.2.2 _ D.symm).2.2.2, extend_successor_subspace]
  refine exists_congr fun γ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨_, h, rfl⟩, e⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨_, by rw [e, k]⟩
  · rintro ⟨a, e⟩
    exact ⟨_, ⟨_, Submodule.mem_span_singleton.2 ⟨a - mem_of_automorphic_norm_identity τ x, rfl⟩, by rw [k, add_sub_cancel]⟩, e⟩
theorem polarized_period_transport (combine_algebra_blocks : ThetaMonodromyCriterion g (n + 1) M 𝒯) (D : dist_le_of_observable_family_close g (n + 1) M (successor_subspace n)) (𝔥 : Lie g) (B v₀ L w₀) :
    up (theta_coordinate_value_pow_four_transform g (n + 1)) D.θ exists_combined_theta_data (exists_limit_polynomial_system 𝔥 B v₀ L w₀) = mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g (n + 1) M) (PolarizedPeriodData 𝔥 B v₀ L w₀) := by
  ext T
  constructor
  · rintro ⟨hT, ⟨τ, z, y⟩, ⟨hτ, ⟨v, wed_100, e⟩, w, hw, e'⟩, p⟩
    obtain rfl : z = eve_101 τ fun i => (v₀ i : ℝ) + v i := e
    obtain rfl : y = fun j => eval_product_coeff_relation ((w₀ j : ℂ) + w j) := e'
    obtain ⟨γ, hγ, a, e⟩ := (Y.theta_elimination_iff D (τ := τ) hτ.1 (fun i => (v₀ i : ℝ) + v i) (fun j => (w₀ j : ℂ) + w j) hT).1 p
    exact ⟨γ, hγ, _, ⟨τ, hτ, v, wed_100, w, hw, a, rfl⟩, e⟩
  · rintro ⟨γ, hγ, _, ⟨τ, hτ, v, wed_100, w, hw, a, rfl⟩, rfl⟩
    have hT := Y.H.aeval_mem_valuation_subring_2 ((combine_algebra_blocks.mem γ).1 hγ).1 (Y.H.pow_mul_mem_of_span_mul_le hτ.1 (commuting_span_involution_bound n fun i => (v₀ i : ℝ) + v i)
      (coefficient_matrix_is_symm a fun j => (w₀ j : ℂ) + w j))
    exact ⟨hT, (τ, eve_101 τ fun i => (v₀ i : ℝ) + v i, fun j => eval_product_coeff_relation ((w₀ j : ℂ) + w j)), ⟨hτ, ⟨v, wed_100, rfl⟩, w, hw, rfl⟩,
      (Y.theta_elimination_iff D hτ.1 (fun i => (v₀ i : ℝ) + v i) (fun j => (w₀ j : ℂ) + w j) hT).2 ⟨γ, hγ, a, rfl⟩⟩
theorem etale_system_eq_limit_system {𝔰 : Lie g} (h : exists_uniform_specialization_bounds 𝔰 = exi_130 g) : exists_etale_algebra_of_polynomials g n = exists_limit_polynomial_system 𝔰 ⊤ 0 ⊤ 0 := by
  refine le_antisymm ?_ lie_coordinate_locus_criterion
  rintro ⟨τ, z, y⟩ ⟨hτ, hy⟩
  have t : local_component_lifting (exists_combined_theta_data (n := 0) (τ, z, 0)) = τ := by ext i j; simp [local_component_lifting, exists_combined_theta_data]
  have m : exists_combined_theta_data (n := 0) (τ, z, 0) ∈ theta_coordinate_value_pow_four_transform g (0 + 1) :=
    ⟨(Matrix.IsSymm.fromBlocks hτ.1 rfl (isSymm_diagonal _)).submatrix _, by
      have : local_component_lifting (exists_combined_theta_data (n := 0) (τ, z, 0)) ∈ exi_130 g := by rw [t]; exact hτ
      exact this⟩
  have e := ((Y.H.ad_cube_apply_eq_ad_apply g _).1 _ m).1
  rw [t] at e
  generalize elliptic_quotient_parameter (exists_combined_theta_data (n := 0) (τ, z, 0)) = v at e
  refine ⟨h.ge hτ, ⟨fun i => v i 0, valuation_extension_estimate _, funext fun i => ?_⟩, fun j => log (y j) / (2 * Real.pi * I), valuation_extension_estimate _,
    funext fun j => ?_⟩
  · have := congrFun (congrFun e (Fin.castAdd _ i)) (Fin.natAdd g 0)
    simp only [field_range_le_of_ratios_generate, exists_combined_theta_data, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      fromBlocks_apply₁₂] at this
    simp only [Pi.zero_apply, Rat.cast_zero, zero_add]
    exact this.symm
  · simp only [Pi.zero_apply, Rat.cast_zero, zero_add, eval_product_coeff_relation]
    rw [mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log (hy j)]
theorem closure_arithmetic_image (combine_algebra_blocks : ThetaMonodromyCriterion g r M 𝒯) {γ : GermExpressionBound (g + r)} (hγ : γ ∈ iterated_ratio_analytic_criterion g r M) {X : Set (WittCoordinateLift (g + r))} (hX : X ⊆ theta_coordinate_value_pow_four_transform g r) :
    mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (arithmeticAction_1 γ.1 '' X) = mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) X := by
  have p := fun δ (h : δ ∈ iterated_ratio_analytic_criterion g r M) => ((combine_algebra_blocks.mem δ).1 h).1
  ext T
  constructor
  · rintro ⟨δ, hδ, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨δ * γ, mul_mem hδ hγ, x, hx, (Y.H.siegel_arithmetic_action_mul (p _ hγ) (p _ hδ) (hX hx)).symm⟩
  · rintro ⟨δ, hδ, x, hx, rfl⟩
    have k := mul_mem hδ (inv_mem hγ)
    refine ⟨_, k, _, ⟨x, hx, rfl⟩, ?_⟩
    rw [← Y.H.siegel_arithmetic_action_mul (p _ hγ) (p _ k) (hX hx), inv_mul_cancel_right]
theorem transport_auxiliary_family {γ : GermExpressionBound (g + r)} (p : laurent_series_compatible γ) {𝔲 : Sub r} {𝔩 : Lie (g + r)} {T} (a : SmallRangeSequence 𝔩 T) (u : bounded_doubled_coordinates g 𝔲 ≤ 𝔩) :
    ∃ h_arg_6425 T', SmallRangeSequence h_arg_6425 T' ∧ bounded_doubled_coordinates g 𝔲 ≤ h_arg_6425 ∧ arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 T = analytic_sequence_of_auxiliary_hypotheses h_arg_6425 T' := by
  obtain ⟨h_arg_6425, x, y, z, -⟩ := Y.trans ((Y.H.dot_product_singleton_words g r).2.2.1 γ p).1 a u
  rw [show arithmeticAction_1 γ.1 = upper_half_plane_action (exists_derivation_over_algebraic_extension γ.1) from funext (arithmetic_action_block_formula _)]
  exact ⟨h_arg_6425, _, x, y, z⟩
theorem lie_comparison_of_sequence_inclusion (combine_algebra_blocks : ThetaMonodromyCriterion g r M 𝒯) {𝔲 : Sub r} {𝔩 𝔪 : Lie (g + r)} {T T₀} (a : SmallRangeSequence 𝔩 T) (u : bounded_doubled_coordinates g 𝔲 ≤ 𝔩) (a₀ : SmallRangeSequence 𝔪 T₀)
    (u₀ : bounded_doubled_coordinates g 𝔲 ≤ 𝔪) (h : mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 T) ⊆ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔪 T₀)) :
    ∃ h_arg_6425 T', SmallRangeSequence h_arg_6425 T' ∧ bounded_doubled_coordinates g 𝔲 ≤ h_arg_6425 ∧ analytic_sequence_of_auxiliary_hypotheses h_arg_6425 T' ⊆ analytic_sequence_of_auxiliary_hypotheses 𝔪 T₀ ∧ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 T) = mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses h_arg_6425 T') := by
  have one : ∀ T : WittCoordinateLift (g + r), arithmeticAction_1 (1 : GermExpressionBound (g + r)).1 T = T := fun T => by
    rw [arithmetic_action_block_formula, show exists_derivation_over_algebraic_extension (1 : GermExpressionBound (g + r)).1 = 1 from scaled_corrections_mem_valuation_subring.extension_map_one]; exact ((Y.H.exists_square_decomposition_of_quartic _).2.2.1 T).1
  have exists_spanning_field_generators : ∀ {𝔨 : Lie (g + r)} {T}, SmallRangeSequence 𝔨 T → lie_subspace_compatible 𝔨 T := fun a => (((Y.core_condition_22 g r).2.2 _ a.1).2.2.1 _ a).1
  have : Countable (upper_half_plane_relation (g + r) ℤ) := inferInstanceAs (Countable (power_series_order_ideal (g + r) → power_series_order_ideal (g + r) → ℤ))
  obtain ⟨D, Φ, Ξ, c⟩ := Y.number_field_eq g r 𝔩 T (exists_spanning_field_generators a)
  obtain ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction, -, cubic_threshold_le⟩ := c.op
  obtain ⟨_, ⟨γ, hγ, rfl⟩, k⟩ := Y.exponent_condition g r _ D Φ ((fun γ : GermExpressionBound (g + r) => arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔪 T₀) '' (iterated_ratio_analytic_criterion g r M : Set _)) def_101
    (ist_100.isConnected ⟨0, matrix_criterion_of_valuation_reduction⟩) c.ana_103 ((Set.to_countable _).image _) (by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨𝔨, T', x, -, z⟩ := Y.transport_auxiliary_family ((combine_algebra_blocks.mem γ).1 hγ).1 a₀ u₀
      exact ⟨𝔨, T', exists_spanning_field_generators x, z⟩) (fun T hT => (cubic_threshold_le.le hT).1)
    ⟨0, matrix_criterion_of_valuation_reduction, Filter.mem_of_superset (def_101.mem_nhds matrix_criterion_of_valuation_reduction) fun w hw => by
      obtain ⟨γ, hγ, x, hx, e⟩ := h ⟨1, one_mem _, Φ w, cubic_threshold_le.le ⟨w, hw, rfl⟩, (one _).symm⟩
      exact ⟨_, ⟨γ, hγ, rfl⟩, x, hx, e.symm⟩⟩
  have p := ((combine_algebra_blocks.mem γ).1 hγ).1
  obtain ⟨h_arg_6425, T', x, y, z⟩ := Y.transport_auxiliary_family (laurent_series_compatible.exi_104 p) a u
  refine ⟨h_arg_6425, T', x, y, ?_, by rw [← z, Y.closure_arithmetic_image combine_algebra_blocks (inv_mem hγ) fun T hT => hT.1]⟩
  rw [← z]
  rintro _ ⟨T₁, h₁, rfl⟩
  obtain ⟨T₂, h₂, rfl⟩ := k (cubic_threshold_le.ge h₁)
  rw [← Y.H.siegel_arithmetic_action_mul p (laurent_series_compatible.exi_104 p) h₂.1, inv_mul_cancel, one]
  exact h₂
theorem eventually_filtration_succ_eq {𝔩 : Lie (g + (n + 1))} {T} (a : SmallRangeSequence 𝔩 T) (u : bounded_doubled_coordinates g (successor_subspace n) ≤ 𝔩) {𝔰 : Lie g} {B₀ x₀ L₀ y₀}
    (h : analytic_sequence_of_auxiliary_hypotheses 𝔩 T ⊆ PolarizedPeriodData 𝔰 B₀ x₀ L₀ y₀) : ∃ (𝔥 : Lie g) (B : Submodule ℚ (power_series_order_ideal g → ℚ)) (v₀ : power_series_order_ideal g → ℚ)
      (L : Submodule ℚ (Fin n → ℚ)) (w₀ : Fin n → ℚ), (exists_uniform_specialization_bounds 𝔥).Nonempty ∧ (∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B) ∧
        analytic_sequence_of_auxiliary_hypotheses 𝔩 T = PolarizedPeriodData 𝔥 B v₀ L w₀ := by
  obtain ⟨v₀, s₀, auxiliary_polynomial_substitution_1, hw⟩ := (Y.analytic_compatibility g _ T a.1).1
  obtain ⟨𝔨, x, y, z, -⟩ := Y.trans (Y.exists_coordinate_slice_degree_lt_three v₀ auxiliary_polynomial_substitution_1) a u
  have back : upper_half_plane_action (rel_index_bound_and_finite_cover 1 (-v₀) (-s₀)) '' analytic_sequence_of_auxiliary_hypotheses 𝔨 (upper_half_plane_action (rel_index_bound_and_finite_cover 1 v₀ s₀) T) = analytic_sequence_of_auxiliary_hypotheses 𝔩 T := by
    have e : rel_index_bound_and_finite_cover (1 : upper_half_plane_relation g ℚ) (-v₀) (-s₀) * rel_index_bound_and_finite_cover 1 v₀ s₀ = 1 := by
      rw [(((Y.H.dot_product_singleton_words g _).1 ℚ).2.2 1 (one_mem _) _ _).2.1, ← ((Y.H.dot_product_singleton_words g _).1 ℚ).2.1]
      congr 1 <;> simp [bilinear_operation_bound]
    rw [← z, Set.image_image]
    refine (Set.image_congr fun T' hT' => ?_).trans (Set.image_id _)
    rw [← ((Y.H.number_field_polynomial_data_2 g _ T' hT'.1).2.2.2 _ (Y.exists_coordinate_slice_degree_lt_three v₀ auxiliary_polynomial_substitution_1)).2.2 _ (Y.exists_coordinate_slice_degree_lt_three (-v₀) auxiliary_polynomial_substitution_1.neg), e]
    exact ((Y.H.exists_square_decomposition_of_quartic _).2.2.1 T').1
  have h_loc_2054 := auxiliary_polynomial_substitution_1.neg
  generalize upper_half_plane_action (rel_index_bound_and_finite_cover 1 v₀ s₀) T = T' at hw x back
  generalize -v₀ = b at back
  generalize -s₀ = c at back h_loc_2054
  have w := ((Y.core_condition_22 g _).2.2 _ x.1).2.1 𝔨 x.2.2 hw
  obtain ⟨t, -, e, -⟩ := (Y.analytic_compatibility g _ T' x.1).2.2.1 𝔨 x.2.1 (LieSubalgebra.le_normalizer _ w)
  replace e := e w
  have hE : (single 0 0 1 : IteratedIdealBounds (n + 1) ℚ) ∈ ana_101 𝔨 := Submodule.subset_span
    (y (((Y.H.m1 g _).2.2.1 _ _).2 ⟨_, Submodule.subset_span rfl, rfl⟩))
  generalize ad_sq_sub_two_i_smul_ad_eq_zero 𝔨 = 𝔥 at t e
  generalize analytic_composition_bound 𝔨 = B at t e
  generalize ana_101 𝔨 = L at t e hE
  subst e
  obtain ⟨τ, hτ, v₁, s₁, hs₁, rfl⟩ := Y.H.rep x.1
  have d := ((Y.indicator_decomposition_bound t hτ v₁ hs₁).1 x).1
  have key : ∀ v ∈ B, ∀ s ∈ L, (∀ i (j : Fin n), (v + b) i j.succ = 0) ∧
      (v = 0 → ∀ i j, i ≠ j → (s + c) i j = 0) := fun v wed_100 s hs => by
    have s1 : (s.map (Rat.cast : ℚ → ℂ)).IsSymm := (t.2.1 s hs).map _
    obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := Y.symmetric_period_translation hτ (exists_positive_trace_ratio v) s1 b h_loc_2054
    obtain ⟨τ', hτ', v', -, w', -, a', eva_104⟩ := h (back.le ⟨_, (mem_sequence_set_iff_small_range x _).2 ((Y.indicator_decomposition_bound t hτ (exists_positive_trace_ratio v) s1).2
      ⟨d, Submodule.subset_span ⟨v, wed_100, rfl⟩, Submodule.subset_span ⟨s, hs, rfl⟩⟩), bracket_quadratic_form_le⟩)
    have definable_exists_finite_coefficient_data := (Y.H.quotient_parameter_reconstruction hτ _ definable_formula_exists_arrays).symm.trans ((congrArg elliptic_quotient_parameter eva_104).trans (Y.H.quotient_parameter_reconstruction hτ'.1 _ (coefficient_matrix_is_symm _ _)))
    have normal_level_polynomial_bound := (Y.H.recover_semisimple_parameter hτ _ definable_formula_exists_arrays).symm.trans ((congrArg is_semisimple_ad_of_commuting eva_104).trans (Y.H.recover_semisimple_parameter hτ'.1 _ (coefficient_matrix_is_symm _ _)))
    refine ⟨fun i j => ?_, fun e i j ne => ?_⟩
    · have : ((v i j.succ : ℚ) : ℝ) + (b i j.succ : ℚ) = 0 := congrFun (congrFun definable_exists_finite_coefficient_data i) j.succ
      rw [Matrix.add_apply]
      exact_mod_cast this
    · rw [e, show exists_positive_trace_ratio (0 : is_projective_tensor_power g (n + 1) ℚ) = 0 from Matrix.map_zero _ Rat.cast_zero,
        show bilinear_operation_bound (exists_positive_trace_ratio b) 0 = 0 by simp [bilinear_operation_bound], smul_zero, add_zero] at normal_level_polynomial_bound
      have : ((s i j : ℚ) : ℂ) + (((c i j : ℚ) : ℝ) : ℂ) = 0 := (congrFun (congrFun normal_level_polynomial_bound i) j).trans (diagonal_apply_ne_1 _ _ ne)
      rw [Matrix.add_apply]
      exact_mod_cast this
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := key 0 (zero_mem _) 0 (zero_mem _)
  replace mul_106 := mul_106 rfl
  rw [zero_add] at shifted_commutator_sandwich_eq_zero mul_106
  have eB : (B.comap (coordinate_column_map ℚ (power_series_order_ideal g) n)).map (coordinate_column_map ℚ (power_series_order_ideal g) n) = B := Submodule.map_comap_eq_self fun v wed_100 =>
    ⟨_, (eq_first_column_of_succ_eq_zero fun i j => by simpa [shifted_commutator_sandwich_eq_zero] using (key v wed_100 0 (zero_mem _)).1 i j).symm⟩
  have eL : LocalMatrixAlgebraData (L.comap (adjoin_right_coordinate_eq_one ℚ n)) = L := by
    refine le_antisymm (sup_le (Submodule.span_le.2 (Set.singleton_subset_iff.2 hE)) (Submodule.map_comap_le _ _))
      fun s hs => ?_
    have e := diagonal_matrix_reconstruction (s := s) fun i j ne => by simpa [mul_106 i j ne] using (key 0 (zero_mem _) s hs).2 rfl i j ne
    refine mem_matrix_algebra_iff.2 ⟨_, ?_, _, e⟩
    have hs' : (coefficient_bound_of_algebraic_independence (s 0 0) fun j => s j.succ j.succ / 2) ∈ L := by rw [← e]; exact hs
    have := L.add_mem hs' (L.smul_mem (-s 0 0) hE)
    rw [involution_succ_zero, total_degree_add_le_of_le, add_neg_cancel, add_zero] at this
    exact this
  refine ⟨𝔥, B.comap (coordinate_column_map ℚ (power_series_order_ideal g) n), fun i => b i 0, L.comap (adjoin_right_coordinate_eq_one ℚ n), fun j => c j.succ j.succ / 2, ⟨τ, d⟩,
    fun a ha v wed_100 => ?_, ?_⟩
  · have := t.2.2.1 a ha (commuting_span_involution_bound n v) wed_100
    rw [mul_column_eq_column_mul_vec_1] at this
    exact this
  · rw [← back, ← Y.move _ _ _ _ (c 0 0), ← eq_first_column_of_succ_eq_zero shifted_commutator_sandwich_eq_zero, ← diagonal_matrix_reconstruction mul_106]
    refine congrArg _ (Set.ext fun T => (mem_sequence_set_iff_small_range x T).trans ?_)
    rw [← Y.log_bound_of_coordinate_estimates (by rw [eB, eL]; exact t), extended_lie_algebra, eB, eL]
end IrreducibleChartCriterion
end U

open U in
theorem analytic_reduction_of_span_bounds (pair_eq_code_of_equality : SiegelCoordinateHypotheses) (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (core_condition_22 : analytic_continuity_condition_1) (linear_independence_eq : analytic_continuity_condition_11) (analytic_compatibility : analytic_continuation_condition_5) (number_field_eq : analytic_continuation_condition_40)
    (exponent_condition : annihilator_continuity_condition) (evr_100 : vector_submodule_of_matrix) (hb : admissible_weight) : orbit_image_characterization_and_dimension := by
  intro g n M c 𝒯 G D
  have Y : IrreducibleChartCriterion := ⟨⟨pair_eq_code_of_equality.matrix_nondegenerate, pair_eq_code_of_equality.binary_map_property_1, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩, pair_eq_code_of_equality.coefficient_norm_1, pair_eq_code_of_equality.exponential_coordinates_2, pair_eq_code_of_equality.siegel_matrix_data, pair_eq_code_of_equality.siegel_group_condition, core_condition_22, linear_independence_eq, analytic_compatibility, number_field_eq, exponent_condition, evr_100⟩
  have combine_algebra_blocks := hb g (n + 1) M c 𝒯 G
  obtain ⟨τ₀, h₀⟩ := (Y.l1 g).2.2.2
  obtain ⟨-, -, 𝔰, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := (Y.polynomial_matrix_data_5 g τ₀).2.2.2 h₀
  obtain ⟨𝔪, T₀, a₀, u₀, e₀, d₀⟩ := Y.exists_nonzero_specialization_factor (n := n) s1.2.1 (B := ⊤) (fun _ _ _ _ => trivial) 0 ⊤ 0 (s2.ge h₀)
  have top : up (theta_coordinate_value_pow_four_transform g (n + 1)) D.θ exists_combined_theta_data (exists_etale_algebra_of_polynomials g n) = mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g (n + 1) M) (analytic_sequence_of_auxiliary_hypotheses 𝔪 T₀) := by
    rw [Y.etale_system_eq_limit_system s2, Y.polarized_period_transport combine_algebra_blocks, e₀]
  refine ⟨fun S' => ⟨?_, ?_⟩, 𝔪, T₀, a₀, u₀, top, ?_⟩
  · rintro ⟨h, 𝔩, T, a, u, rfl⟩
    obtain ⟨h_arg_6425, T', x, y, z, e⟩ := Y.lie_comparison_of_sequence_inclusion combine_algebra_blocks a u a₀ u₀ (h.trans top.le)
    obtain ⟨𝔥, B, v₀, L, w₀, p, q, e'⟩ := Y.eventually_filtration_succ_eq x y (z.trans e₀.le)
    exact ⟨𝔥, B, v₀, L, w₀, p, q, by rw [e, e', Y.polarized_period_transport combine_algebra_blocks]⟩
  · rintro ⟨𝔥, B, v₀, L, w₀, ⟨τ, hτ⟩, q, rfl⟩
    refine ⟨fun T ⟨a, p, b, e⟩ => ⟨a, p, lie_coordinate_locus_criterion b, e⟩, ?_⟩
    obtain ⟨h_arg_3416, t1, t2⟩ := (Y.exists_affine_fourth_power_repr g).2.1
    have e1 : derivation_residue_set (𝔥 ⊓ h_arg_3416) = derivation_residue_set 𝔥 ⊓ derivation_residue_set h_arg_3416 := by rw [← sInf_pair, (Y.exists_affine_fourth_power_repr g).1, iInf_pair]
    have e2 : exists_uniform_specialization_bounds (𝔥 ⊓ h_arg_3416) = exists_uniform_specialization_bounds 𝔥 := Set.ext fun τ => by
      rw [period_mem_substitution_relations Y.l1, period_mem_substitution_relations Y.l1, e1]
      exact and_congr_right fun h => and_iff_left ((t2 _).2 ((Y.l1 g).1 τ h).2.1)
    obtain ⟨h_arg_1812, T', a, u, e, -⟩ := Y.exists_nonzero_specialization_factor (𝔥 := 𝔥 ⊓ h_arg_3416) (fun A hA => (t1 A).1 hA.2) (fun a ha => q a ha.1) v₀ L w₀ (e2.ge hτ)
    exact ⟨h_arg_1812, T', a, u, by rw [Y.polarized_period_transport combine_algebra_blocks, e, PolarizedPeriodData, PolarizedPeriodData, e2]⟩
  · rw [mul_vec_eq_zero_of_det_ne_zero, finrank_power_series_image, finrank_local_matrix] at d₀
    omega

end is_admissible_matrix.subfield_descent
