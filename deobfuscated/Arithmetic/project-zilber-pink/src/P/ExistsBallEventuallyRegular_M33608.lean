import P.AevalPreservesCongruence_M08948
import P.FiniteVariableFamily_M16108
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3
open Matrix Complex SiegelGeometry Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data HasComplexityBound ArithmeticHypotheses SplitLieQuotient Inv_100 GeneratedSublattice Eqv conjugate_germ_representation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def exists_bounded_eval_multiple (lam : ℝ) (w : invariant_forms_submodule (g + r)) : WittCoordinateLift (g + r) := sym w + idempotent_glue_mul g (-((lam : ℂ) * I) • (1 : WittCoordinateLift r))
structure BoundedGroupActionData {Γ : Type} [Group Γ] (c₀ : ℕ) (ρ : Γ →* GermExpressionBound (g + r)) (π : Γ →* GermExpressionBound g) (𝒯 : Set (WittCoordinateLift (g + r))) (A : Set Γ)
    (a : HasComplexityBound (g + r)) (lam Y : ℝ) : Prop where
  two : 2 ≤ Y
  sz : |lam| ≤ Real.exp Y
  mem : 𝒯 ⊆ theta_coordinate_value_pow_four_transform g r
  admissible_on_group : ∀ γ, laurent_series_compatible (ρ γ) ∧ (π γ).1 = algebraic_descent_of_valuation_tests (ρ γ).1
  trace_span_of_paired_scalars : ∀ γ, ∀ T ∈ 𝒯, arithmeticAction_1 (ρ γ).1 T ∈ 𝒯
  pure : Inv_100 (fun _ => π) ((fun T _ => local_component_lifting T) '' 𝒯)
  mon : ∀ U : Submodule ℚ (upper_half_plane_relation (g + r) ℚ), (∀ x ∈ U, rational_block_condition x ∧ ∀ γ, exists_derivation_over_algebraic_extension (ρ γ).1 * x * exists_derivation_over_algebraic_extension (ρ γ)⁻¹.1 ∈ U) →
    ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, ∀ x ∈ U, (transfer_invariant_valuation_predicate T - transfer_invariant_valuation_predicate T') * toC x - toC x * (transfer_invariant_valuation_predicate T - transfer_invariant_valuation_predicate T') ∈ extend_matrix_subspace ℂ U
  gen : Submonoid.closure A = ⊤
  base : a.projective_chart_valuation_estimate ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, ArithmeticHypotheses SplitLieQuotient k a (a.map (act_on_analytic_coordinates (ρ γ)))
  pairing_bound_of_geometric_decay : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → exists_bounded_eval_multiple lam (a.β (m / Q)) ∈ 𝒯 ∧
    ∃ N : ℕ, PolynomialExpressionBound (arithmetic_lie_lift ⊥ (exists_bounded_eval_multiple lam (a.β (m / Q)))) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀
def residue_family : Prop := ∀ g r c₀, ∃ c : ℕ, ∀ (Γ : Type) [Group Γ] (ρ : Γ →* GermExpressionBound (g + r)) π 𝒯 A a (lam Y : ℝ) (δ : GermExpressionBound (g + r)),
  BoundedGroupActionData c₀ ρ π 𝒯 A a lam Y → laurent_series_compatible δ → has_normalized_inverse_data (Real.exp Y) (lift_paired_indices (act_on_analytic_coordinates δ (a.β 0))) → ∃ T ∈ 𝒯, ∃ N N' : ℕ, (N : ℝ) ≤ Y ^ c ∧
    (N' : ℝ) ≤ Real.exp (Y ^ c) ∧ PolynomialExpressionBound (arithmetic_lie_lift ⊥ T) N ∧ finite_index_span_condition (arithmetic_lie_lift ⊥ (arithmeticAction_1 δ.1 T)).toSubmodule N' ∧ ∀ P ∈ 𝒯, is_admissible_matrix.SmallRangeSequence (arithmetic_lie_lift ⊥ T) P

def normalizer_and_conjugation_compatibility : Prop := ∀ g r, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, is_admissible_matrix.SmallRangeSequence (arithmetic_lie_lift ⊥ T) T ∧ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (arithmetic_lie_lift ⊥ T) T ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift ⊥ T) T ∧
  (∀ A, rational_block_condition A → A ∈ (arithmetic_lie_lift ⊥ T).normalizer → A ∈ arithmetic_lie_lift ⊥ T) ∧
  ∀ γ : GermExpressionBound (g + r), laurent_series_compatible γ → SiegelGeometry.RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) (arithmetic_lie_lift ⊥ T) (arithmetic_lie_lift ⊥ (arithmeticAction_1 γ.1 T))
def block_matrix_data (B : ℝ) (T : WittCoordinateLift (g + r)) : Prop := has_normalized_inverse_data B (complex_of_rooted_direction_system (local_component_lifting T)) ∧ has_normalized_inverse_data B (elliptic_quotient_parameter T) ∧ has_normalized_inverse_data B (is_semisimple_ad_of_commuting T)
def theta_stabilizer_action_norm_bound : Prop := ∀ g r, ∃ c : ℕ, ∀ (lam : ℝ), ∀ w ∈ weight_submonoid (g + r), exists_bounded_eval_multiple lam w ∈ theta_coordinate_value_pow_four_transform g r ∧
  (∀ γ : GermExpressionBound (g + r), laurent_series_compatible γ → exists_bounded_eval_multiple lam (act_on_analytic_coordinates γ w) = arithmeticAction_1 γ.1 (exists_bounded_eval_multiple lam w)) ∧
  ∀ B : ℝ, 2 ≤ B → |lam| ≤ B → has_normalized_inverse_data B (lift_paired_indices w) → has_normalized_inverse_data (B ^ c) (exists_bounded_eval_multiple lam w) ∧ block_matrix_data (B ^ c) (exists_bounded_eval_multiple lam w)
def matrix_differential_condition_3 : Prop := ∀ g r (c : ℝ), 0 < c → ∃ e : ℕ, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ (γ : GermExpressionBound (g + r)) (B : ℝ), 2 ≤ B → block_matrix_data B T → laurent_series_compatible γ →
  period_matrix_bound_3 c (arithmeticAction_1 γ.1 T) → has_normalized_inverse_data (B ^ e) γ.1 ∧ has_normalized_inverse_data (B ^ e) γ⁻¹.1
def projective_realization_bound {m n : Type} (q : ℕ) (z : Matrix m n ℤ) : Matrix m n ℚ := (q : ℚ)⁻¹ • z.map Int.cast
def MonodromySubspaceConditions (N q : ℕ) (v₀ : is_admissible_matrix.is_projective_tensor_power g r ℤ) (s₀ : IteratedIdealBounds r ℤ) (𝔥 : Lie g) (B : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)) (L : Sub r)
    (𝔮 : Lie (g + r)) : Prop := 0 < q ∧ q ≤ N ∧ s₀.IsSymm ∧ (∀ i j, |v₀ i j| ≤ N) ∧ (∀ i j, |s₀ i j| ≤ N) ∧ IndicatorDecomposition 𝔥 B L ∧
  SiegelGeometry.RationalAndLocalMatrixData (rel_index_bound_and_finite_cover 1 (projective_realization_bound q v₀) (projective_realization_bound q s₀)) (mk true 𝔥 B L) 𝔮 ∧ finite_index_span_condition 𝔥.toSubmodule N ∧ finite_index_span_condition B N ∧ finite_index_span_condition L N
def theta_intermediate_polynomial_condition : Prop := ∀ g r, ∃ e : ℕ, (∀ N q v₀ s₀ 𝔥 B L (𝔮 : Lie (g + r)), MonodromySubspaceConditions N q v₀ s₀ 𝔥 B L 𝔮 →
    finite_index_span_condition 𝔮.toSubmodule ((N + 2) ^ e)) ∧ ∀ (N : ℕ) (γ : GermExpressionBound (g + r)) (𝔮 h_arg_4013 : Lie (g + r)), has_normalized_inverse_data N γ.1 → has_normalized_inverse_data N γ⁻¹.1 →
    SiegelGeometry.RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔮 h_arg_4013 → finite_index_span_condition h_arg_4013.toSubmodule N → finite_index_span_condition 𝔮.toSubmodule ((N + 2) ^ e)
def thi_100 {m n R : Type} [Fintype m] [Fintype n] [Ring R] (l : Matrix m n ℤ) (x : Matrix m n R) : R := ∑ i, ∑ j, l i j * x i j
def intermediate_field_valuation_extension_property : Prop := ∀ (m n : Type) [Fintype m] [Fintype n], ∃ e : ℕ, ∀ N : ℕ,
  (∃ 𝒰 : Finset (Submodule ℚ (Matrix m n ℚ)), 𝒰.card ≤ (N + 2) ^ e ∧ ∀ U, finite_index_span_condition U N → U ∈ 𝒰) ∧
  ∀ (U : Submodule ℚ (Matrix m n ℚ)) x, finite_index_span_condition U N → x ∉ U → ∃ l : Matrix m n ℤ, has_normalized_inverse_data ((N + 2) ^ e) l ∧ thi_100 l x ≠ 0 ∧
    ∀ y ∈ U, thi_100 l y = 0
def exists_ball_eventually_regular {R : Type} [CommRing R] (P : Fin r → Fin r → upper_half_plane_relation g R) (x : is_admissible_matrix.is_projective_tensor_power g r R) : is_admissible_matrix.is_projective_tensor_power g r R :=
  ∑ j, ∑ k, P j k * x * single k j (1 : R)
def matrix_derivative_condition_1 : Prop := ∀ g r, ∃ e : ℕ, ∀ (𝔥 : Lie g) (B : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)) τ (X : ℝ), 2 ≤ X → SiegelGeometry.SmallRangeSequence 𝔥 τ →
  has_normalized_inverse_data X (complex_of_rooted_direction_system τ) → (∀ A ∈ 𝔥, ∀ v ∈ B, A * v ∈ B) → ∃ P : Fin r → Fin r → upper_half_plane_relation g ℚ, (∀ x, exists_ball_eventually_regular P x ∈ B) ∧ (∀ x ∈ B, exists_ball_eventually_regular P x = x) ∧
    ∀ j k, has_normalized_inverse_data (X ^ e) (P j k) ∧ ∀ A ∈ 𝔥, A * P j k = P j k * A
def valuation_extension_hypothesis_5 : Prop := ∀ g (𝒯 : Set (WittCoordinateLift g)) (γ : GermExpressionBound g) (x : upper_half_plane_relation g ℚ), 𝒯.Nonempty → 𝒯 ⊆ exi_130 g → congruent_at_prime 4 γ.1 1 →
  (∀ τ ∈ 𝒯, arithmeticAction_1 γ⁻¹.1 τ ∈ 𝒯) → (∀ τ ∈ 𝒯, complex_of_rooted_direction_system τ * toR x = toR x * complex_of_rooted_direction_system τ) → exists_derivation_over_algebraic_extension γ.1 * x = x * exists_derivation_over_algebraic_extension γ.1

def coordinate_norm_bound_1 (B : ℝ) (T : WittCoordinateLift (g + r)) : Prop := T ∈ theta_coordinate_value_pow_four_transform g r ∧ has_normalized_inverse_data B T ∧ block_matrix_data B T
def complex_function_condition_2 (F : WittCoordinateLift (g + r) → ℂ) : Prop := ∀ T : invariant_forms_submodule (g + r) → WittCoordinateLift (g + r), (∀ i j, Differentiable ℂ fun w => T w i j) →
  Differentiable ℂ fun w => F (T w)
def padic_matrix_polynomial_condition (𝔮 : Lie (g + r)) (B ε : ℝ) (T₁ : WittCoordinateLift (g + r)) : Prop := coordinate_norm_bound_1 B T₁ ∧ ∀ (F : WittCoordinateLift (g + r) → ℂ) (M : ℝ), complex_function_condition_2 F →
  (∀ T, coordinate_norm_bound_1 B T → ‖F T‖ ≤ M) → (∀ T, is_admissible_matrix.SmallRangeSequence 𝔮 T → F T = 0) → ‖F T₁‖ ≤ M * ε
def matrix_differentiability_condition : Prop := ∀ g r (b : is_admissible_matrix.is_projective_tensor_power g r ℚ) (c : IteratedIdealBounds r ℚ) 𝔥 B L 𝔮, c.IsSymm → IndicatorDecomposition 𝔥 B L → SiegelGeometry.RationalAndLocalMatrixData (rel_index_bound_and_finite_cover 1 b c) (mk true 𝔥 B L) 𝔮 →
  ∀ T ∈ theta_coordinate_value_pow_four_transform g r, is_admissible_matrix.SmallRangeSequence 𝔮 T ↔ SiegelGeometry.SmallRangeSequence 𝔥 (local_component_lifting T) ∧ elliptic_quotient_parameter T - exists_positive_trace_ratio b ∈ extend_matrix_subspace ℝ B ∧
    is_semisimple_ad_of_commuting T - exists_nonzero_twisted_power_sum (exists_positive_trace_ratio c + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) (elliptic_quotient_parameter T)) ∈ extend_matrix_subspace ℂ L
def exists_dvd_of_box_dimension : Prop := ∀ g r, ∃ c : ℕ, ∀ (Γ : Type) [Group Γ] (ρ : Γ →* GermExpressionBound (g + r)) (π : Γ →* GermExpressionBound g) (𝒯 : Set (Bool → WittCoordinateLift g))
  (A : Set Γ) (B ε : ℝ) (N : ℕ) (𝔥 : Lie g) 𝔮 T₀, Inv_100 (fun _ => π) 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → (N : ℝ) ≤ B →
  SiegelGeometry.weighted_degree_sequence_condition.HomogeneousMonomialCircuit π A B → finite_index_span_condition 𝔥.toSubmodule N → (∀ T, is_admissible_matrix.SmallRangeSequence 𝔮 T → SiegelGeometry.SmallRangeSequence 𝔥 (local_component_lifting T)) → is_admissible_matrix.SmallRangeSequence 𝔮 T₀ → (fun _ => local_component_lifting T₀) ∈ 𝒯 →
  coordinate_norm_bound_1 B T₀ → (∀ γ, local_component_lifting (arithmeticAction_1 (ρ γ).1 T₀) = arithmeticAction_1 (π γ).1 (local_component_lifting T₀)) → (∀ γ, GeneratedSublattice A c γ → padic_matrix_polynomial_condition 𝔮 B ε (arithmeticAction_1 (ρ γ).1 T₀)) → 0 ≤ ε →
  ε * B ^ c ≤ 1 → ∀ τ ∈ 𝒯, SiegelGeometry.SmallRangeSequence 𝔥 (τ false)
def card_common_zeros_le_of_not_dvd : Prop := ∀ g r, ∃ c : ℕ, ∀ (B ε : ℝ) (N q : ℕ) v₀ s₀ 𝔥 U L (𝔮 : Lie (g + r)) T₀ (γ : GermExpressionBound (g + r)), 2 ≤ B → (N : ℝ) ≤ B →
  MonodromySubspaceConditions N q v₀ s₀ 𝔥 U L 𝔮 → is_admissible_matrix.SmallRangeSequence 𝔮 T₀ → laurent_series_compatible γ → padic_matrix_polynomial_condition 𝔮 B ε (arithmeticAction_1 γ.1 T₀) → SiegelGeometry.SmallRangeSequence 𝔥 (local_component_lifting (arithmeticAction_1 γ.1 T₀)) →
  (∀ x : upper_half_plane_relation g ℚ, (∀ A ∈ 𝔥, A * x = x * A) → exists_derivation_over_algebraic_extension (algebraic_descent_of_valuation_tests γ.1) * x = x * exists_derivation_over_algebraic_extension (algebraic_descent_of_valuation_tests γ.1)) → 0 ≤ ε → ε * B ^ c ≤ 1 →
    is_admissible_matrix.SmallRangeSequence 𝔮 (arithmeticAction_1 γ.1 T₀)
def uniform_transform_bound_2 : Prop := ∀ g r c₀, ∃ c : ℕ, ∀ (Γ : Type) [Group Γ] (ρ : Γ →* GermExpressionBound (g + r)) π 𝒯 A a (lam Y Z : ℝ) (δ : GermExpressionBound (g + r)),
  BoundedGroupActionData c₀ ρ π 𝒯 A a lam Y → laurent_series_compatible δ → has_normalized_inverse_data (Real.exp Y) (lift_paired_indices (act_on_analytic_coordinates δ (a.β 0))) → Y ≤ Z → ∃ (𝔮 : Lie (g + r)) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧ exists_bounded_eval_multiple lam (a.β t) ∈ 𝒯 ∧
      arithmetic_lie_lift ⊥ (arithmeticAction_1 δ.1 (exists_bounded_eval_multiple lam (a.β t))) = 𝔮 ∧ ∃ (N N' : ℕ) (γ : GermExpressionBound (g + r)), (N : ℝ) ≤ Z ^ c ∧ (N' : ℝ) ≤ Real.exp (Z ^ c) ∧
        PolynomialExpressionBound (arithmetic_lie_lift ⊥ (exists_bounded_eval_multiple lam (a.β t))) N ∧ finite_index_span_condition 𝔮.toSubmodule N' ∧ laurent_series_compatible γ ∧ has_normalized_inverse_data N' γ.1 ∧ has_normalized_inverse_data N' γ⁻¹.1 ∧
        ∃ q v₀ s₀ 𝔥 U L, MonodromySubspaceConditions N' q v₀ s₀ 𝔥 U L (arithmetic_lie_lift ⊥ (arithmeticAction_1 γ.1 (arithmeticAction_1 δ.1 (exists_bounded_eval_multiple lam (a.β t)))))
def finite_index_family_15 : Prop := ∀ g r c₀ (Γ : Type) [Group Γ] (ρ : Γ →* GermExpressionBound (g + r)) π 𝒯 A a (lam Y : ℝ), BoundedGroupActionData c₀ ρ π 𝒯 A a lam Y →
  ∀ T ∈ 𝒯, (∀ γ ∈ A, is_admissible_matrix.SmallRangeSequence (arithmetic_lie_lift ⊥ T) (arithmeticAction_1 (ρ γ).1 T)) → ∀ P ∈ 𝒯, is_admissible_matrix.SmallRangeSequence (arithmetic_lie_lift ⊥ T) P
end is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3
