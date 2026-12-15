import P.FgAdjoinAndIsTranscendenceBasis_M04123
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.G
open Matrix Complex SiegelGeometry Filter Topology
open SiegelGeometry.holds_for_admissible_forms (integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data Isr_100 Inv_100 germ_derivation_polynomial is_term_add etale_solution_span_pow real_span_of_lattice DomainScaleBound conjugate_germ_representation aeval_preserves_congruence IsFractionFieldImage GeneratedSublattice)
open SiegelGeometry.weighted_degree_sequence_condition.G hiding bounded_doubled_coordinates exists_quartic_duplication_matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

structure DifferentialGeneratingSystem : Prop where
  (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (core_condition_22 : analytic_continuity_condition_1) (linear_independence_eq : analytic_continuity_condition_11) (algebra_identity_eq_1 : annihilator_analytic_extension_condition) (card_budget_le : analytic_continuation_condition_4)
section
variable {K : Type} [Field K] [CharZero K] [Algebra ℚ K]
omit [Algebra ℚ K] in
theorem map_rational_coordinate_matrix : arithmetic_analytic_parametrization_base_change K (eventually_bounded_family_relation_of_mem_adjoin g r ℚ) = eventually_bounded_family_relation_of_mem_adjoin g r K := map_projection_matrix (Rat.castHom K)
omit [Algebra ℚ K] in
theorem base_change_pp : arithmetic_analytic_parametrization_base_change K (pp g r ℚ) = pp g r K := map_span_nat_cast_le (Rat.castHom K)
omit [Algebra ℚ K] in
theorem place_specialization_base_change {G : ℕ} {A : upper_half_plane_relation G ℚ} (h : PlaceSpecialization A) : PlaceSpecialization (arithmetic_analytic_parametrization_base_change K A) := by
  have := congrArg (arithmetic_analytic_parametrization_base_change K) h
  rwa [matrix_base_change_add, matrix_condition_base_change_mul, matrix_condition_base_change_mul, base_change_symplectic_form, matrix_base_change_zero] at this
omit [CharZero K] in
theorem map_place_specialization {G : ℕ} {Y : upper_half_plane_relation G K} (h : PlaceSpecialization Y) (l : K →ₗ[ℚ] ℚ) : PlaceSpecialization (Y.map l) := by
  have := congrArg (fun M : upper_half_plane_relation G K => M.map l) h
  simp only [← base_change_symplectic_form (K := K), matrix_map_linear_add, map_base_change_mul, map_mul_base_change, Matrix.map_zero _ (map_zero l)] at this
  exact this
omit [Algebra ℚ K] in
theorem ArithmeticAnalyticParametrization.arithmetic_analytic_parametrization_base_change {c : ℚ} {A : upper_half_plane_relation (g + r) ℚ} (h : ArithmeticAnalyticParametrization c A) : ArithmeticAnalyticParametrization (c : K) (arithmetic_analytic_parametrization_base_change K A) :=
  ⟨place_specialization_base_change h.1, by rw [← map_rational_coordinate_matrix, ← matrix_condition_base_change_mul, h.2, matrix_base_change_smul]⟩
theorem ArithmeticAnalyticParametrization.scaled_det_eq_of_mem_span {c : K} {Y : upper_half_plane_relation (g + r) K} (h : ArithmeticAnalyticParametrization c Y) (l : K →ₗ[ℚ] ℚ) : ArithmeticAnalyticParametrization (l c) (Y.map l) :=
  ⟨map_place_specialization h.1 l, by rw [← map_mul_base_change, map_rational_coordinate_matrix, h.2, ← map_rational_coordinate_matrix, map_smul_base_change]⟩
end
def exists_bounded_integral_realization (g r : ℕ) : Lie (g + r) := lie_of_predicate (fun A => ∃ c, ArithmeticAnalyticParametrization c A) ⟨0, arithmetic_parametrization_zero⟩ (fun _ _ ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.add k⟩)
  (fun c _ ⟨_, h⟩ => ⟨_, h.smul c⟩) fun _ _ ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.exists_integral_commutator_expansion k⟩
theorem commutator_stability_of_lift {𝔲 : Sub r} {T : WittCoordinateLift (g + r)} {A : upper_half_plane_relation (g + r) ℚ} :
    A ∈ arithmetic_lie_lift 𝔲 T ↔ (∀ b ∈ witt_lie_lift 𝔲 T, A * b - b * A ∈ witt_lie_lift 𝔲 T) ∧ rational_block_condition A :=
  (LieSubalgebra.mem_inf _ _ _).trans (and_congr mem_normalizer_iff_commutator ⟨fun h => theta_elimination_iff.2
    (LieSubalgebra.lieSpan_le (K := exists_bounded_integral_realization g r).2 (fun _ h => theta_elimination_iff.1 h) h), fun h => LieSubalgebra.subset_lieSpan h⟩)
theorem mem_complexification_iff {G : ℕ} {𝔩 : Lie G} {Y : upper_half_plane_relation G ℂ} : Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩 ↔ ∀ l : ℂ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔩 :=
  mem_complex_span_iff_forall_linear_map (U := 𝔩.toSubmodule)
theorem base_change_mem_complex_lie {G : ℕ} {𝔩 : Lie G} {A : upper_half_plane_relation G ℚ} (h : A ∈ 𝔩) : arithmetic_analytic_parametrization_base_change ℂ A ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩 := map_mem_matrix_span (U := 𝔩.toSubmodule) h
theorem linear_map_mem_of_span {G : ℕ} {𝔩 h_arg_6425 : Lie G} (h : 𝔩 ≤ h_arg_6425) : is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩 ≤ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral h_arg_6425 := Submodule.span_mono (Set.image_mono h)
theorem commutator_mem_scalar_extension {G : ℕ} {U V W : Lie G} (h : ∀ A ∈ U, ∀ B ∈ V, A * B - B * A ∈ W) :
    ∀ Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral U, ∀ Z ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral V, Y * Z - Z * Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral W :=
  commutator_mem_extension (U := U.toSubmodule) (V := V.toSubmodule) (W := W.toSubmodule) h
theorem exists_arithmetic_analytic_parametrization {𝔩 : Lie (g + r)} (h : ∀ A ∈ 𝔩, rational_block_condition A) {Y : upper_half_plane_relation (g + r) ℂ} (hY : Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩) : ∃ c, ArithmeticAnalyticParametrization c Y := by
  induction hY using Submodule.span_induction with
  | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; obtain ⟨c, hc⟩ := theta_elimination_iff.1 (h A hA); exact ⟨_, hc.arithmetic_analytic_parametrization_base_change⟩
  | zero => exact ⟨0, arithmetic_parametrization_zero⟩
  | add x y _ _ hx hy => exact ⟨_, hx.choose_spec.add hy.choose_spec⟩
  | smul a x _ hx => exact ⟨_, hx.choose_spec.smul a⟩
theorem rational_block_period_action {A : upper_half_plane_relation (g + r) ℚ} (h : rational_block_condition A) {γ : GermExpressionBound (g + r)} (k : laurent_series_compatible γ) : rational_block_condition (period_relation_action ℚ γ A) :=
  theta_elimination_iff.2 ((theta_elimination_iff.1 h).imp fun _ h => h.period_map_absolute_value_bound k)
theorem real_matrix_map_mul {m n k : Type} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n k ℝ) : exists_nonzero_twisted_power_sum (A * B) = exists_nonzero_twisted_power_sum A * exists_nonzero_twisted_power_sum B :=
  Matrix.map_mul (f := ofRealHom)
theorem matrix_transform_sub {m n : Type} (A B : Matrix m n ℝ) : exists_nonzero_twisted_power_sum (A - B) = exists_nonzero_twisted_power_sum A - exists_nonzero_twisted_power_sum B := by ext; simp [exists_nonzero_twisted_power_sum]
theorem complexify_real_base_change {m n : Type} (A : Matrix m n ℚ) : exists_nonzero_twisted_power_sum (arithmetic_analytic_parametrization_base_change ℝ A) = arithmetic_analytic_parametrization_base_change ℂ A := by ext; simp [exists_nonzero_twisted_power_sum]
theorem complexification_period_action {G : ℕ} (γ : GermExpressionBound G) (A : upper_half_plane_relation G ℝ) : exists_nonzero_twisted_power_sum (period_relation_action ℝ γ A) = period_relation_action ℂ γ (exists_nonzero_twisted_power_sum A) := by
  rw [period_relation_action, real_matrix_map_mul, real_matrix_map_mul, ← integral_matrix_base_change (K := ℝ) γ, ← integral_matrix_base_change (K := ℝ) γ⁻¹, complexify_real_base_change, complexify_real_base_change, integral_matrix_base_change, integral_matrix_base_change]; rfl

namespace DifferentialGeneratingSystem
variable (F : DifferentialGeneratingSystem) {T : WittCoordinateLift (g + r)} {𝔲 : Sub r}
include F
theorem small_range_sequence_of_det (h : T ∈ theta_coordinate_value_pow_four_transform g r) : is_admissible_matrix.SmallRangeSequence (is_admissible_matrix.subobject_of_weighted_submodule T) T := ((F.core_condition_22 g r).2.2 T h).1
theorem transform_subobject_le_lie (h : T ∈ theta_coordinate_value_pow_four_transform g r) {𝔥 : Lie (g + r)} (k : transfer_invariant_valuation_predicate T ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥) : is_admissible_matrix.subobject_of_weighted_submodule T ≤ 𝔥 := ((F.core_condition_22 g r).2.2 T h).2.1 𝔥 k
theorem witt_lift_sequence (h : T ∈ theta_coordinate_value_pow_four_transform g r) (u : OrthogonalMatrixSplitting 𝔲) : is_admissible_matrix.SmallRangeSequence (witt_lie_lift 𝔲 T) T := (((F.core_condition_22 g r).2.2 T h).2.2.2.2.2 𝔲 u).1
theorem exists_spanning_field_generators {𝔥 : Lie (g + r)} (h : is_admissible_matrix.SmallRangeSequence 𝔥 T) : is_admissible_matrix.lie_subspace_compatible 𝔥 T := (((F.core_condition_22 g r).2.2 T h.1).2.2.1 𝔥 h).1
theorem lie_compatible_iff_le_normalizer (h : T ∈ theta_coordinate_value_pow_four_transform g r) {𝔩 : Lie (g + r)} (k : ∀ A ∈ 𝔩, rational_block_condition A) : is_admissible_matrix.lie_subspace_compatible 𝔩 T ↔ is_admissible_matrix.subobject_of_weighted_submodule T ≤ 𝔩.normalizer :=
  ((F.core_condition_22 g r).2.2 T h).2.2.2.1 𝔩 k
theorem analytic_parametrization_neg_i (h : T ∈ theta_coordinate_value_pow_four_transform g r) : ArithmeticAnalyticParametrization (-I) (transfer_invariant_valuation_predicate T) :=
  ⟨(exists_arithmetic_analytic_parametrization (F.small_range_sequence_of_det h).2.1 (F.small_range_sequence_of_det h).2.2).choose_spec.1, transform_eq_iff_restriction_eq.1 (((F.number_field_polynomial_data_2 g r T h).2.1 _).2 rfl).2.2⟩
theorem complex_structure_sq_eq_neg_one (h : T ∈ theta_coordinate_value_pow_four_transform g r) : transfer_invariant_valuation_predicate T * transfer_invariant_valuation_predicate T = -1 := by
  have d := (F.number_field_polynomial_data_2 g r T h).1.isUnit
  have e : (fromBlocks (I • 1) 0 0 (-I • 1) : upper_half_plane_relation (g + r) ℂ) * fromBlocks (I • 1) 0 0 (-I • 1) = -1 := by
    rw [← fromBlocks_one, fromBlocks_neg, fromBlocks_multiply]; simp [smul_smul]
  unfold transfer_invariant_valuation_predicate
  generalize (fromBlocks (I • 1) 0 0 (-I • 1) : upper_half_plane_relation (g + r) ℂ) = D at e
  linear_combination (norm := noncomm_ring) exists_homogeneous_of_bounded_polynomial T * D * nonsing_inv_mul _ d * D * (exists_homogeneous_of_bounded_polynomial T)⁻¹ + exists_homogeneous_of_bounded_polynomial T * e * (exists_homogeneous_of_bounded_polynomial T)⁻¹
    - mul_nonsing_inv _ d
theorem recover_common_denominator_parameter {R : Type} [Field R] (c : R) (a : upper_half_plane_relation g R) (v : is_admissible_matrix.is_projective_tensor_power g r R) (S : IteratedIdealBounds r R) : algebraic_descent_of_valuation_tests (bounded_aeval_of_common_denominator c a v S) = a :=
  ((F.m1 g r).1 R c c c a a v v S S).2.2.1
theorem projection_matrix_compatibility (h : T ∈ theta_coordinate_value_pow_four_transform g r) : algebraic_descent_of_valuation_tests (transfer_invariant_valuation_predicate T) = exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T)) := by rw [(F.number_field_polynomial_data_2 g r T h).2.2.1, F.recover_common_denominator_parameter]
theorem exists_coordinate_slice_degree_lt_three {γ : GermExpressionBound (g + r)} (k : laurent_series_compatible γ) : map_matrix_projector_formulas (exists_derivation_over_algebraic_extension γ.1) := ((F.dot_product_singleton_words g r).2.2.1 γ k).1
theorem arithmetic_action_block_formula {G : ℕ} (γ : upper_half_plane_relation G ℤ) (τ : WittCoordinateLift G) : arithmeticAction_1 γ τ = upper_half_plane_action (exists_derivation_over_algebraic_extension γ) τ := (F.exists_square_decomposition_of_quartic G).1 γ τ
theorem arithmetic_action_invariant_transform (h : T ∈ theta_coordinate_value_pow_four_transform g r) {γ : GermExpressionBound (g + r)} (k : laurent_series_compatible γ) :
    arithmeticAction_1 γ.1 T ∈ theta_coordinate_value_pow_four_transform g r ∧ transfer_invariant_valuation_predicate (arithmeticAction_1 γ.1 T) = period_relation_action ℂ γ (transfer_invariant_valuation_predicate T) := by
  obtain ⟨a, b, -⟩ := (F.number_field_polynomial_data_2 g r T h).2.2.2 _ (F.exists_coordinate_slice_degree_lt_three k)
  rw [F.arithmetic_action_block_formula, b, show is_admissible_matrix.toC (exists_derivation_over_algebraic_extension γ.1) = integral_matrix_over_ring ℂ γ from integral_matrix_base_change γ, integral_matrix_inv]
  exact ⟨a, rfl⟩
theorem arithmetic_action_mul_of_compatible (h : T ∈ theta_coordinate_value_pow_four_transform g r) {γ δ : GermExpressionBound (g + r)} (k : laurent_series_compatible γ) (k' : laurent_series_compatible δ) :
    arithmeticAction_1 (γ * δ).1 T = arithmeticAction_1 γ.1 (arithmeticAction_1 δ.1 T) := by
  rw [F.arithmetic_action_block_formula, F.arithmetic_action_block_formula, F.arithmetic_action_block_formula, Submonoid.coe_mul, weighted_degree_sequence_condition.G.germ_value_mul]
  exact ((F.number_field_polynomial_data_2 g r T h).2.2.2 _ (F.exists_coordinate_slice_degree_lt_three k')).2.2 _ (F.exists_coordinate_slice_degree_lt_three k)
theorem inverse_arithmetic_action_apply (h : T ∈ theta_coordinate_value_pow_four_transform g r) {γ : GermExpressionBound (g + r)} (k : laurent_series_compatible γ) : arithmeticAction_1 (γ⁻¹).1 (arithmeticAction_1 γ.1 T) = T := by
  rw [← F.arithmetic_action_mul_of_compatible h (admissible_inv k) k, inv_mul_cancel, weighted_degree_sequence_condition.G.one_matrix_action F.exists_square_decomposition_of_quartic]
theorem local_lift_equivariant (h : T ∈ theta_coordinate_value_pow_four_transform g r) {γ : GermExpressionBound (g + r)} (k : laurent_series_compatible γ) {γ₀ : GermExpressionBound g} (e : γ₀.1 = algebraic_descent_of_valuation_tests γ.1) :
    local_component_lifting (arithmeticAction_1 γ.1 T) = arithmeticAction_1 γ₀.1 (local_component_lifting T) := by
  obtain ⟨a, b⟩ := F.arithmetic_action_invariant_transform h k
  obtain ⟨c, d⟩ := symplectic_action_mem_and_intertwine F.exists_square_decomposition_of_quartic γ₀ (τ := local_component_lifting T) h.2
  refine (F.l1 g).2.1 a.2 c (Matrix.map_injective ofReal_injective ?_)
  change exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting _)) = exists_nonzero_twisted_power_sum _
  rw [← F.projection_matrix_compatibility a, b, descent_period_relation_action (F.analytic_parametrization_neg_i h) k e, F.projection_matrix_compatibility h, d, complexification_period_action]
theorem continuous_at_of_det_ne_zero : ContinuousOn transfer_invariant_valuation_predicate (theta_coordinate_value_pow_four_transform g r) := fun T h => by
  have c1 : Continuous (stacked_period_matrix : WittCoordinateLift (g + r) → _) := continuous_matrix fun a b => by
    rcases a with a | a
    · exact continuous_id.matrix_elem a b
    · exact continuous_const
  have c2 : Continuous (exists_homogeneous_of_bounded_polynomial : WittCoordinateLift (g + r) → _) := continuous_matrix fun a b => by
    rcases b with b | b
    · exact c1.matrix_elem a b
    · induction b using Fin.addCases with
      | left b => simpa [exists_homogeneous_of_bounded_polynomial] using (c1.matrix_elem a (Fin.castAdd r b)).star
      | right b => simpa [exists_homogeneous_of_bounded_polynomial] using continuous_const
  have e : (fun T : WittCoordinateLift (g + r) => (exists_homogeneous_of_bounded_polynomial T)⁻¹) = fun T => ((exists_homogeneous_of_bounded_polynomial T).det)⁻¹ • (exists_homogeneous_of_bounded_polynomial T).adjugate := by
    funext σ; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have curve_point_vanishing_of_fiber_hypotheses : ContinuousAt (fun T : WittCoordinateLift (g + r) => (exists_homogeneous_of_bounded_polynomial T)⁻¹) T :=
    e ▸ ((c2.matrix_det.continuousAt).inv₀ (F.number_field_polynomial_data_2 g r T h).1).smul c2.matrix_adjugate.continuousAt
  exact ((c2.continuousAt.mul continuousAt_const).mul curve_point_vanishing_of_fiber_hypotheses).continuousWithinAt
theorem exists_symmetric_matrix_decomposition {R : Type} [Field R] {c : R} {A : upper_half_plane_relation (g + r) R} (h : ArithmeticAnalyticParametrization c A) :
    ∃ (v : is_admissible_matrix.is_projective_tensor_power g r R) (S : IteratedIdealBounds r R), PlaceSpecialization (algebraic_descent_of_valuation_tests A) ∧ S.IsSymm ∧ A = bounded_aeval_of_common_denominator (-c) (algebraic_descent_of_valuation_tests A) v S := by
  obtain ⟨a, v, S, h1, h2, h3⟩ := ((F.m1 g r).2.1 R A (-c)).1 ⟨h.1, by rw [neg_neg]; exact transform_eq_iff_restriction_eq.2 h.2⟩
  have : algebraic_descent_of_valuation_tests A = a := by rw [h3, F.recover_common_denominator_parameter]
  exact ⟨v, S, this ▸ h1, h2, this ▸ h3⟩
theorem block_matrix_commutator {R : Type} [Field R] (c c' : R) {a a' : upper_half_plane_relation g R} (v v' : is_admissible_matrix.is_projective_tensor_power g r R) (S S' : IteratedIdealBounds r R) (h : PlaceSpecialization a)
    (h' : PlaceSpecialization a') : bounded_aeval_of_common_denominator c a v S * bounded_aeval_of_common_denominator c' a' v' S' - bounded_aeval_of_common_denominator c' a' v' S' * bounded_aeval_of_common_denominator c a v S =
      bounded_aeval_of_common_denominator 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (bilinear_operation_bound v v' + (2 * c') • S - (2 * c) • S') :=
  ((F.m1 g r).1 R c c' c a a' v v' S S').2.2.2.2 h h'
theorem commutator_mem_doubled_coordinates {A u : upper_half_plane_relation (g + r) ℚ} (h : rational_block_condition A) (hu : u ∈ bounded_doubled_coordinates g 𝔲) : A * u - u * A ∈ bounded_doubled_coordinates g 𝔲 := by
  obtain ⟨c, h⟩ := theta_elimination_iff.1 h
  obtain ⟨v, S, h1, -, h3⟩ := F.exists_symmetric_matrix_decomposition h
  obtain ⟨S', k, rfl⟩ := ((F.m1 g r).2.2.1 𝔲 u).1 hu
  refine ((F.m1 g r).2.2.1 𝔲 _).2 ⟨(2 * c) • S', 𝔲.smul_mem _ k, ?_⟩
  rw [h3, F.block_matrix_commutator _ _ _ _ _ _ h1 zero_family_of_tendsto_at_top]
  simp [bilinear_operation_bound]
theorem witt_splitting_of_transform (h : T ∈ theta_coordinate_value_pow_four_transform g r) (u : OrthogonalMatrixSplitting 𝔲) : witt_lie_lift 𝔲 T ≤ arithmetic_lie_lift 𝔲 T := fun A hA =>
  commutator_stability_of_lift.2 ⟨fun _ hb => ad_mem_of_mem_derivation_residue hA hb, (F.witt_lift_sequence h u).2.1 A hA⟩
theorem arithmetic_lie_lift_small_range (h : T ∈ theta_coordinate_value_pow_four_transform g r) (u : OrthogonalMatrixSplitting 𝔲) : is_admissible_matrix.SmallRangeSequence (arithmetic_lie_lift 𝔲 T) T :=
  ⟨h, fun _ hA => (commutator_stability_of_lift.1 hA).2, linear_map_mem_of_span (F.witt_splitting_of_transform h u) (F.witt_lift_sequence h u).2.2⟩
theorem mul_mem_witt_span (h : T ∈ theta_coordinate_value_pow_four_transform g r) (u : OrthogonalMatrixSplitting 𝔲) {Y : upper_half_plane_relation (g + r) ℂ} (k : Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (arithmetic_lie_lift 𝔲 T)) :
    Y * transfer_invariant_valuation_predicate T - transfer_invariant_valuation_predicate T * Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (witt_lie_lift 𝔲 T) := commutator_mem_scalar_extension (fun _ hA => (commutator_stability_of_lift.1 hA).1) Y k _ (F.witt_lift_sequence h u).2.2
theorem mem_arithmetic_lie_lift (h : T ∈ theta_coordinate_value_pow_four_transform g r) (u : OrthogonalMatrixSplitting 𝔲) {A : upper_half_plane_relation (g + r) ℚ} (hA : rational_block_condition A)
    (k : arithmetic_analytic_parametrization_base_change ℂ A * transfer_invariant_valuation_predicate T - transfer_invariant_valuation_predicate T * arithmetic_analytic_parametrization_base_change ℂ A ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (arithmetic_lie_lift 𝔲 T)) : A ∈ arithmetic_lie_lift 𝔲 T := by
  have mul_106 := F.mul_mem_witt_span h u (linear_map_mem_of_span (F.witt_splitting_of_transform h u) (F.mul_mem_witt_span h u k))
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : arithmetic_analytic_parametrization_base_change ℂ A * transfer_invariant_valuation_predicate T - transfer_invariant_valuation_predicate T * arithmetic_analytic_parametrization_base_change ℂ A ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (witt_lie_lift 𝔲 T) := by
    refine (Submodule.smul_mem_iff _ (show ((4 : ℕ) : ℂ) ≠ 0 by norm_num)).1 ?_
    rw [Nat.cast_smul_eq_nsmul]
    convert neg_mem mul_106 using 1
    have s := F.complex_structure_sq_eq_neg_one h
    generalize transfer_invariant_valuation_predicate T = j at *
    generalize arithmetic_analytic_parametrization_base_change ℂ A = a
    linear_combination (norm := noncomm_ring) a * j * s - 3 * j * a * s + 3 * s * a * j - s * j * a
  have : witt_lie_lift 𝔲 T ≤ optional_place_transition A (witt_lie_lift 𝔲 T) := sup_le (F.transform_subobject_le_lie h (mem_extended_matrix_subspace_1 (F.witt_lift_sequence h u).2.2 ad_mul_vec_eq_inclusion_mul_ad_mul_projection)) fun x hx =>
    ⟨(le_sup_right : bounded_doubled_coordinates g 𝔲 ≤ witt_lie_lift 𝔲 T) hx, (le_sup_right : bounded_doubled_coordinates g 𝔲 ≤ witt_lie_lift 𝔲 T) (F.commutator_mem_doubled_coordinates hA hx)⟩
  exact commutator_stability_of_lift.2 ⟨fun b hb => (this hb).2, hA⟩
theorem mem_lift_of_mem_normalizer (h : T ∈ theta_coordinate_value_pow_four_transform g r) (u : OrthogonalMatrixSplitting 𝔲) {A : upper_half_plane_relation (g + r) ℚ} (hA : rational_block_condition A) (k : A ∈ (arithmetic_lie_lift 𝔲 T).normalizer) :
    A ∈ arithmetic_lie_lift 𝔲 T := F.mem_arithmetic_lie_lift h u hA (commutator_mem_scalar_extension (fun _ hA => mem_normalizer_iff_commutator.1 hA) _ (base_change_mem_complex_lie k) _ (F.arithmetic_lie_lift_small_range h u).2.2)
theorem lie_lift_subset_witt_lift (h : T ∈ theta_coordinate_value_pow_four_transform g r) (u : OrthogonalMatrixSplitting 𝔲) : is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (arithmetic_lie_lift 𝔲 T) T ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 T) T := by
  refine ((F.algebra_identity_eq_1 g r _ T (F.exists_spanning_field_generators (F.arithmetic_lie_lift_small_range h u))).2.2.2.1 _ (F.exists_spanning_field_generators (F.witt_lift_sequence h u))).2.2.2.1.2 ?_
  rw [inf_eq_right.2 (F.witt_splitting_of_transform h u)]
  refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨A, hA, rfl⟩
  have r1 : transfer_invariant_valuation_predicate T * stacked_period_matrix T = I • stacked_period_matrix T := (((F.number_field_polynomial_data_2 g r T h).2.1 _).2 rfl).1
  have e : derivation_to_triples T = (stacked_period_matrix T)ᵀ * J (Fin (g + r)) ℂ := by
    rw [stacked_period_matrix, transpose_fromRows, h.1.eq, J, fromCols_mul_fromBlocks]; simp [derivation_to_triples]
  have r2 : derivation_to_triples T * transfer_invariant_valuation_predicate T = -(I • derivation_to_triples T) := by
    rw [e, Matrix.mul_assoc, eq_neg_of_add_eq_zero_right (F.analytic_parametrization_neg_i h).1, Matrix.mul_neg, ← Matrix.mul_assoc,
      ← transpose_mul, r1, transpose_smul, Matrix.smul_mul]
  let f : upper_half_plane_relation (g + r) ℂ →ₗ[ℂ] WittCoordinateLift (g + r) :=
    ⟨⟨fun Y => derivation_to_triples T * Y * stacked_period_matrix T, fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul]⟩, fun _ _ => by simp⟩
  have k : derivation_to_triples T * (arithmetic_analytic_parametrization_base_change ℂ A * transfer_invariant_valuation_predicate T - transfer_invariant_valuation_predicate T * arithmetic_analytic_parametrization_base_change ℂ A) * stacked_period_matrix T ∈ eval_eq_sum_of_degree_cover (witt_lie_lift 𝔲 T) T :=
    map_scalar_extension_mem (U := (witt_lie_lift 𝔲 T).toSubmodule) f (eval_eq_sum_of_degree_cover (witt_lie_lift 𝔲 T) T) (fun B hB => Submodule.subset_span ⟨B, hB, rfl⟩) _ (F.mul_mem_witt_span h u (base_change_mem_complex_lie hA))
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc _ (transfer_invariant_valuation_predicate T), r2, ← Matrix.mul_assoc, Matrix.mul_assoc _ (transfer_invariant_valuation_predicate T), r1,
    Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, sub_neg_eq_add, ← add_smul] at k
  exact (Submodule.smul_mem_iff _ (by simp [← two_mul])).1 k
theorem witt_lift_action_compatible (h : T ∈ theta_coordinate_value_pow_four_transform g r) {γ : GermExpressionBound (g + r)} (k : laurent_series_compatible γ) : SiegelGeometry.RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) (witt_lie_lift 𝔲 T) (witt_lie_lift 𝔲 (arithmeticAction_1 γ.1 T)) := by
  rw [F.arithmetic_action_block_formula]; exact (F.linear_independence_eq g r _ (F.exists_coordinate_slice_degree_lt_three k)).2.2.1 𝔲 T h
theorem arithmetic_lie_lift_equivariant (h : T ∈ theta_coordinate_value_pow_four_transform g r) {γ : GermExpressionBound (g + r)} (k : laurent_series_compatible γ) : SiegelGeometry.RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) (arithmetic_lie_lift 𝔲 T) (arithmetic_lie_lift 𝔲 (arithmeticAction_1 γ.1 T)) := by
  have c := intertwine_conj_iff (F.witt_lift_action_compatible (𝔲 := 𝔲) h k)
  refine level_monodromy_comparison fun A => ?_
  rw [commutator_stability_of_lift, commutator_stability_of_lift]
  refine ⟨fun ⟨a, b⟩ => ⟨fun x hx => ?_, rational_block_period_action b k⟩, fun ⟨a, b⟩ => ⟨fun x hx => ?_, ?_⟩⟩
  · have := (c _).1 (a (period_relation_action ℚ γ⁻¹ x) ((c _).2 (by rwa [period_action_inv_cancel])))
    rwa [period_action_bracket, period_action_inv_cancel] at this
  · rw [c, period_action_bracket]; exact a _ ((c x).1 hx)
  · have := rational_block_period_action b (admissible_inv k)
    rwa [period_action_inv] at this
theorem exp_coordinate_formula (h : T ∈ theta_coordinate_value_pow_four_transform g r) : ∃ w ∈ is_admissible_matrix.subobject_of_weighted_submodule T, ArithmeticAnalyticParametrization (-1) w ∧ algebraic_descent_of_valuation_tests w = 0 := by
  obtain ⟨l, hl⟩ := exists_linear_functional_map_one ℝ
  refine ⟨_, mem_complexification_iff.1 (F.small_range_sequence_of_det h).2.2 (l ∘ₗ imLm.restrictScalars ℚ), ?_, ?_⟩
  · have := (F.analytic_parametrization_neg_i h).scaled_det_eq_of_mem_span (l ∘ₗ imLm.restrictScalars ℚ)
    simpa [hl] using this
  · change (algebraic_descent_of_valuation_tests (transfer_invariant_valuation_predicate T)).map (l ∘ₗ imLm.restrictScalars ℚ) = (0 : upper_half_plane_relation g ℚ)
    rw [F.projection_matrix_compatibility h]; ext; simp [exists_nonzero_twisted_power_sum]
end DifferentialGeneratingSystem

end is_admissible_matrix.galois_equivariant_correspondence_growth.G
