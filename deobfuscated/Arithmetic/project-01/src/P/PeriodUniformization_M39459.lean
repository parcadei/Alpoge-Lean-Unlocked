import Mathlib
import P.ProjectiveLineZeroCount_M74077
import P.ExistsBoundedAnnihilatorOfAeval_M58032
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {G g r : ℕ} {d e : Type} [Fintype d] [Fintype e]
structure SymmetricCocycleRelations {Γ : Type} [Group Γ] (π : Γ →* GermExpressionBound g) (b : Γ → is_projective_tensor_power g r ℚ) (c : Γ → IteratedIdealBounds r ℚ) : Prop where
  auxiliary_polynomial_substitution_1 : ∀ γ, (c γ).IsSymm
  matrix_bound_mul_1 : ∀ γ δ, b (γ * δ) = b γ + integral_matrix_over_ring ℚ (π γ) * b δ
  coeff_mul_sub_extremes_mem : ∀ γ δ, c (γ * δ) = c γ + c δ + (2 : ℚ)⁻¹ • bilinear_operation_bound (b γ) (integral_matrix_over_ring ℚ (π γ) * b δ)
def tensor_pairing (H : upper_half_plane_relation g ℝ) (x y : is_projective_tensor_power g r ℝ) : ℝ := (xᵀ * H * y).trace
structure InvariantTensorData_1 (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition G d e)) (Γ : Subgroup (GermExpressionBound G)) (g r : ℕ) extends EquivariantAnalyticProjection S Γ g where
  v : invariant_forms_submodule G → is_projective_tensor_power g r ℝ
  s₁ : invariant_forms_submodule G → IteratedIdealBounds r ℝ
  s₂ : invariant_forms_submodule G → IteratedIdealBounds r ℝ
  b : Γ → is_projective_tensor_power g r ℚ
  c : Γ → IteratedIdealBounds r ℚ
  automorphy_factor_action : SymmetricCocycleRelations π b c
  ran : ∀ p ∈ S, matrix_analytic_on ℝ v {p.2.1} ∧ matrix_analytic_on ℝ s₁ {p.2.1} ∧ matrix_analytic_on ℝ s₂ {p.2.1} ∧ (s₁ p.2.1).IsSymm ∧ (s₂ p.2.1).IsSymm
  law : ∀ γ : Γ, ∀ p ∈ S, v (act_on_analytic_coordinates γ.1 p.2.1) = integral_matrix_over_ring ℝ (π γ) * v p.2.1 + exists_positive_trace_ratio (b γ) ∧ s₂ (act_on_analytic_coordinates γ.1 p.2.1) = s₂ p.2.1 ∧
    s₁ (act_on_analytic_coordinates γ.1 p.2.1) = s₁ p.2.1 + exists_positive_trace_ratio (c γ) + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio (b γ)) (integral_matrix_over_ring ℝ (π γ) * v p.2.1)
  cr : ∀ p ∈ S, ∀ z, matrix_directional_derivative ℝ v p.2.1 (I • z) = -(lift_paired_indices (pr p.2.1) * matrix_directional_derivative ℝ v p.2.1 z) ∧
    matrix_directional_derivative ℝ s₂ p.2.1 (I • z) = matrix_directional_derivative ℝ s₁ p.2.1 z - (2 : ℝ)⁻¹ • bilinear_operation_bound (v p.2.1) (matrix_directional_derivative ℝ v p.2.1 z)
  scaled_span_pow_mul_mem : ∀ β, Lift h S β → ∃ C : ℝ, ∀ u ∈ matrix_point_compatibility, tensor_pairing (invariant_form_coordinates (pr (β u).2.1)) (v (β u).2.1) (v (β u).2.1) ≤ C * exists_integral_lift_of_integer u ∧
    ∀ i j, |s₂ (β u).2.1 i j| ≤ C * (1 + u.im)
def Stab {Γ : Type} [Group Γ] (π : Γ →* GermExpressionBound g) (B : Submodule ℚ (is_projective_tensor_power g r ℚ)) : Prop := ∀ γ, ∀ x ∈ B, integral_matrix_over_ring ℚ (π γ) * x ∈ B
def tensor_cocycle_condition {Γ : Type} [Group Γ] (π : Γ →* GermExpressionBound g) (b : Γ → is_projective_tensor_power g r ℚ) (B : Submodule ℚ (is_projective_tensor_power g r ℚ)) : Prop :=
  ∀ μ : is_projective_tensor_power g r ℚ →ₗ[ℚ] ℚ, (fun γ => μ (b γ)) ∈ exists_nonzero_coeff_expansion π → ∀ x ∈ B, μ x = 0
def tensor_submodule_condition {Γ : Type} (b : Γ → is_projective_tensor_power g r ℚ) (c : Γ → IteratedIdealBounds r ℚ) (B : Submodule ℚ (is_projective_tensor_power g r ℚ)) (L : Sub r) : Prop :=
  ∀ (l : IteratedIdealBounds r ℚ →ₗ[ℚ] ℚ) (μ : is_projective_tensor_power g r ℚ →ₗ[ℚ] ℚ), (∀ x ∈ B, ∀ y ∈ B, l (bilinear_operation_bound x y) = 0) →
    (∀ γ, l (c γ) + μ (b γ) = 0) → ∀ A ∈ L, l A = 0
structure StableRepresentationConditions {Γ : Type} [Group Γ] (π : Γ →* GermExpressionBound g) (b : Γ → is_projective_tensor_power g r ℚ) (c : Γ → IteratedIdealBounds r ℚ)
    (B : Submodule ℚ (is_projective_tensor_power g r ℚ)) (L : Sub r) : Prop where
  automorphy_factor_action : SymmetricCocycleRelations π b c
  mean : PlaceAveragingData π
  trace_span_of_paired_scalars : Stab π B
  mem : ∀ γ, b γ ∈ B ∧ c γ ∈ L
  comparison_of_bifiltration : tensor_cocycle_condition π b B
  finite_bound_of_embedding_weights : tensor_submodule_condition b c B L
variable {h : MvPolynomial d ℂ} {S : Set (conjugate_point_condition G d e)} {Γ : Subgroup (GermExpressionBound G)}
structure InvariantTensorData (X : InvariantTensorData_1 h S Γ g r) (B : Submodule ℚ (is_projective_tensor_power g r ℚ)) (y : is_projective_tensor_power g r ℝ) : Prop where
  trace_span_of_paired_scalars : Stab X.π B
  mem : ∀ γ, X.b γ ∈ B
  comparison_of_bifiltration : tensor_cocycle_condition X.π X.b B
  inv : ∀ γ, integral_matrix_over_ring ℝ (X.π γ) * y = y
  pt : ∀ p ∈ S, X.v p.2.1 - y ∈ extend_matrix_subspace ℝ B ∧ ∀ x ∈ extend_matrix_subspace ℝ B, lift_paired_indices (X.pr p.2.1) * x ∈ extend_matrix_subspace ℝ B
def PeriodUniformization (X Y : InvariantTensorData_1 h S Γ g r) (v₀ : is_projective_tensor_power g r ℚ) : Prop := Y.toEquivariantAnalyticProjection = X.toEquivariantAnalyticProjection ∧ (∀ x, Y.v x = X.v x - exists_positive_trace_ratio v₀ ∧
    Y.s₁ x = X.s₁ x - (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio v₀) (X.v x) ∧ Y.s₂ x = X.s₂ x) ∧
  ∀ γ, Y.b γ = X.b γ + integral_matrix_over_ring ℚ (X.π γ) * v₀ - v₀ ∧ Y.c γ = X.c γ + (2 : ℚ)⁻¹ • bilinear_operation_bound (X.b γ) (integral_matrix_over_ring ℚ (X.π γ) * v₀) -
    (2 : ℚ)⁻¹ • bilinear_operation_bound v₀ (X.b γ + integral_matrix_over_ring ℚ (X.π γ) * v₀)
structure MonodromySubspaceConditions (X : InvariantTensorData_1 h S Γ g r) (𝔫 : Lie g) (B : Submodule ℚ (is_projective_tensor_power g r ℚ)) (L : Sub r) : Prop where
  mon : SymplecticLieConditions ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫
  exi_200 : IndicatorDecomposition 𝔫 B L
  canonical_height_estimate : StableRepresentationConditions X.π X.b X.c B L
  abs_val_form_le : ∀ p ∈ S, ∀ q ∈ S, X.v p.2.1 - X.v q.2.1 ∈ extend_matrix_subspace ℝ B ∧ X.s₁ p.2.1 - X.s₁ q.2.1 ∈ extend_matrix_subspace ℝ L ∧
    X.s₂ p.2.1 - X.s₂ q.2.1 ∈ extend_matrix_subspace ℝ L
  exists_spanning_field_generators : ∀ p ∈ S, (∀ x ∈ B, lift_paired_indices (X.pr p.2.1) * exists_positive_trace_ratio x ∈ extend_matrix_subspace ℝ B ∧ bilinear_operation_bound (X.v p.2.1) (exists_positive_trace_ratio x) ∈ extend_matrix_subspace ℝ L) ∧
    ∀ a ∈ 𝔫, toR a * X.v p.2.1 ∈ extend_matrix_subspace ℝ B
end
def field_tower_derivation_property (P : ∀ {G g r : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (conjugate_point_condition G d e)}
    {Γ : Subgroup (GermExpressionBound G)}, InvariantTensorData_1 h S Γ g r → Prop) : Prop :=
  ∀ (G g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition G d e))
    (Γ : Subgroup (GermExpressionBound G)), InvariantPrincipalOpenData h S Γ → IsConnected S → ∀ X : InvariantTensorData_1 h S Γ g r, P X

def valuation_bound_apply_pair : Prop := ∀ (m n : Type) [Fintype m] [Fintype n],
  (∀ (K : Submodule ℚ (Matrix m n ℚ)) (x : Matrix m n ℝ), x ∈ extend_matrix_subspace ℝ K ↔ ∀ l : ℝ →ₗ[ℚ] ℚ, x.map l ∈ K) ∧
  ∀ N : Submodule ℝ (Matrix m n ℝ), (∀ μ : Matrix m n ℝ, (∀ x ∈ N, (μᵀ * x).trace = 0) → ∀ l : ℝ →ₗ[ℚ] ℚ,
    ∀ x ∈ N, ((exists_positive_trace_ratio (μ.map l))ᵀ * x).trace = 0) → ∃ K : Submodule ℚ (Matrix m n ℚ), extend_matrix_subspace ℝ K = N
def polynomial_comparison_hypothesis_1 : Prop := field_tower_derivation_property fun X => ∀ v₀, ∃ Y, PeriodUniformization X Y v₀
def tensor_representation_condition : Prop := complex_sequence_estimate → analytic_differential_condition_52 → polynomial_comparison_hypothesis_1
def equivariant_tensor_projection : Prop := field_tower_derivation_property fun {_ g r _ _ _ _ _ S _} X => ∀ K, Stab X.π K → ∃ P : is_projective_tensor_power g r ℝ →ₗ[ℝ] is_projective_tensor_power g r ℝ,
  (∀ x, P x ∈ extend_matrix_subspace ℝ K) ∧ (∀ x ∈ extend_matrix_subspace ℝ K, P x = x) ∧ (∀ γ x, P (integral_matrix_over_ring ℝ (X.π γ) * x) = integral_matrix_over_ring ℝ (X.π γ) * P x) ∧
    ∀ p ∈ S, ∀ x y, tensor_pairing (invariant_form_coordinates (X.pr p.2.1)) (P x) y = tensor_pairing (invariant_form_coordinates (X.pr p.2.1)) x (P y)
def tensor_subspace_condition_1 : Prop := arithmetic_valuation_hypothesis_3 → weighted_degree_sequence_condition → rel_101 → equivariant_tensor_projection
def fixed_tensor_mod_stable_subspace : Prop := field_tower_derivation_property fun {_ g r _ _ _ _ _ S _} X => ∀ K, Stab X.π K → (∀ γ, X.b γ ∈ K) →
  ∃ y : is_projective_tensor_power g r ℝ, (∀ γ, integral_matrix_over_ring ℝ (X.π γ) * y = y) ∧ ∀ p ∈ S, X.v p.2.1 - y ∈ extend_matrix_subspace ℝ K
def tensor_invariance_condition : Prop := dedekind_valuation_condition_1 → complex_sequence_estimate → continuous_derivative_bound_3 → orthogonal_projection_differential_condition → analytic_derivative_hypothesis_1 → rational_coefficient_bound → differential_and_entire_of_lift → equivariant_tensor_projection → fixed_tensor_mod_stable_subspace
def polynomial_comparison_conclusion : Prop := ∀ (g r : ℕ) (Γ : Type) [Group Γ] (π : Γ →* GermExpressionBound g) (b : Γ → is_projective_tensor_power g r ℚ) (K : Submodule ℚ (is_projective_tensor_power g r ℚ)),
  PlaceAveragingData π → (∀ γ δ, b (γ * δ) = b γ + integral_matrix_over_ring ℚ (π γ) * b δ) →
    (∀ μ : is_projective_tensor_power g r ℚ →ₗ[ℚ] ℚ, (∀ x ∈ K, μ x = 0) → (fun γ => μ (b γ)) ∈ exists_nonzero_coeff_expansion π) →
    ∃ v₀ : is_projective_tensor_power g r ℚ, ∀ γ, b γ + integral_matrix_over_ring ℚ (π γ) * v₀ - v₀ ∈ K
def padic_field_derivation : Prop := field_tower_derivation_property fun {_ g r _ _ _ _ _ S _} X =>
  (∀ μ : is_projective_tensor_power g r ℚ, (fun γ => (μᵀ * X.b γ).trace) ∈ exists_nonzero_coeff_expansion X.π →
    ∀ p ∈ S, ∀ q ∈ S, ((exists_positive_trace_ratio μ)ᵀ * (X.v p.2.1 - X.v q.2.1)).trace = 0) ∧
  ∀ μ : is_projective_tensor_power g r ℝ, (∀ p ∈ S, ∀ q ∈ S, (μᵀ * (X.v p.2.1 - X.v q.2.1)).trace = 0) → ∀ l : ℝ →ₗ[ℚ] ℚ,
    (fun γ => ((μ.map l)ᵀ * X.b γ).trace) ∈ exists_nonzero_coeff_expansion X.π
def tensor_orbit_condition : Prop := TorsionPoints_1 → place_averaging_of_connected_invariant_open → polynomial_comparison_conclusion → polynomial_comparison_hypothesis_1 → fixed_tensor_mod_stable_subspace → padic_field_derivation
def difference_span_invariance : Prop := field_tower_derivation_property fun {_ _ _ _ _ _ _ _ S _} X =>
  ∀ x ∈ Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1},
    (∀ γ, integral_matrix_over_ring ℝ (X.π γ) * x ∈ Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1}) ∧
    ∀ p ∈ S, lift_paired_indices (X.pr p.2.1) * x ∈ Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1}
def tensor_span_condition : Prop := differential_and_entire_of_lift → intermediate_field_span_condition_1 → difference_span_invariance
def singleton_height_bound_iff : Prop := field_tower_derivation_property fun X => ∃ v₀ Y B y, PeriodUniformization X Y v₀ ∧ InvariantTensorData Y B y
def multivariate_elimination_hypothesis : Prop := place_averaging_of_connected_invariant_open → valuation_bound_apply_pair → polynomial_comparison_conclusion → polynomial_comparison_hypothesis_1 → fixed_tensor_mod_stable_subspace → padic_field_derivation → difference_span_invariance → singleton_height_bound_iff
def invariant_linear_form_sq_le_pairing : Prop := field_tower_derivation_property fun {_ g r _ _ _ _ _ S _} X => ∀ B, Stab X.π B → ∀ χ : is_projective_tensor_power g r ℝ →ₗ[ℝ] ℝ,
  (∀ γ, ∀ x ∈ extend_matrix_subspace ℝ B, χ (integral_matrix_over_ring ℝ (X.π γ) * x) = χ x) →
    ∃ C : ℝ, ∀ p ∈ S, ∀ x ∈ extend_matrix_subspace ℝ B, χ x ^ 2 ≤ C * tensor_pairing (invariant_form_coordinates (X.pr p.2.1)) x x
def tensor_decomposition_condition : Prop := complex_sequence_estimate → intermediate_field_span_condition_1 → equivariant_tensor_projection → invariant_linear_form_sq_le_pairing
def continuous_action_condition : Prop := field_tower_derivation_property fun {_ g r _ _ _ _ _ S _} X => ∀ B y, InvariantTensorData X B y → ∀ (l : IteratedIdealBounds r ℝ →ₗ[ℝ] ℝ) (χ : is_projective_tensor_power g r ℝ →ₗ[ℝ] ℝ),
  (∀ x ∈ extend_matrix_subspace ℝ B, ∀ x' ∈ extend_matrix_subspace ℝ B, l (bilinear_operation_bound x x') = 0) → (∀ γ, l (exists_positive_trace_ratio (X.c γ) + bilinear_operation_bound (exists_positive_trace_ratio (X.b γ)) y) = χ (exists_positive_trace_ratio (X.b γ))) →
    (∀ x ∈ extend_matrix_subspace ℝ B, χ x = 0) ∧ ∀ p ∈ S, ∀ q ∈ S, l (X.s₂ p.2.1 - X.s₂ q.2.1) = 0 ∧
      l (X.s₁ p.2.1 - X.s₁ q.2.1 + (2 : ℝ)⁻¹ • bilinear_operation_bound (X.v p.2.1 - X.v q.2.1) y) = 0
def tensor_degree_condition : Prop := dedekind_valuation_condition_1 → complex_sequence_estimate → continuous_derivative_bound_3 → analytic_differential_condition_52 → analytic_derivative_hypothesis_1 → abs_re_weight_of_im_growth → differential_and_entire_of_lift → intermediate_field_span_condition_1 → invariant_linear_form_sq_le_pairing → continuous_action_condition
def polynomial_differentiation_condition_1 : Prop := field_tower_derivation_property fun {_ _ _ _ _ _ _ _ S _} X => ∀ B y, InvariantTensorData X B y →
  ∀ 𝔫, SymplecticLieConditions ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 →
    ∃ v₁ Y L, PeriodUniformization X Y v₁ ∧ MonodromySubspaceConditions Y 𝔫 B L ∧ ∀ γ, integral_matrix_over_ring ℚ (X.π γ) * v₁ = v₁
def tensor_uniform_bound : Prop := place_averaging_of_connected_invariant_open → intermediate_field_span_condition_1 → valuation_bound_apply_pair → polynomial_comparison_hypothesis_1 → continuous_action_condition → polynomial_differentiation_condition_1
def height_bound_condition_3 : Prop := ∀ (g r : ℕ) (Γ : Type) [Group Γ] (π : Γ →* GermExpressionBound g) (b : Γ → is_projective_tensor_power g r ℚ) c B L, StableRepresentationConditions π b c B L →
  ∀ (l : Γ → IteratedIdealBounds r ℚ →ₗ[ℚ] ℚ) (q : Γ → is_projective_tensor_power g r ℚ →ₗ[ℚ] is_projective_tensor_power g r ℚ →ₗ[ℚ] ℚ) (μ : Γ → is_projective_tensor_power g r ℚ →ₗ[ℚ] ℚ) (m : Γ → ℚ),
    (∀ A, (fun γ => l γ A) ∈ exists_nonzero_coeff_expansion π) → (∀ x y, (fun γ => q γ x y) ∈ exists_nonzero_coeff_expansion π) → (∀ x, (fun γ => μ γ x) ∈ exists_nonzero_coeff_expansion π) →
    m ∈ exists_nonzero_coeff_expansion π → (∀ γ, l γ (c γ) + q γ (b γ) (b γ) + μ γ (b γ) + m γ = 0) →
    ∀ γ, (∀ A ∈ L, l γ A = 0) ∧ (∀ x ∈ B, q γ x x = 0 ∧ μ γ x = 0) ∧ m γ = 0
def height_bound_of_valuation_bound : Prop := TorsionPoints_1 → analytic_polynomial_condition_37 → height_bound_condition_3
def number_field_valuation_criterion : Prop := ∀ (g r : ℕ) (Γ : Type) [Group Γ] (π : Γ →* GermExpressionBound g) (b : Γ → is_projective_tensor_power g r ℚ) c B L, StableRepresentationConditions π b c B L →
  ∀ a, PlaceSpecialization a → germ_action_condition π ℚ a → ∀ x ∈ B, ∀ A ∈ L, ∃ (s : Finset Γ) (t : Γ → ℚ), ∀ Y : upper_half_plane_relation (g + r) ℚ, rational_block_condition Y →
    bounded_aeval_of_common_denominator 0 a x A * Y - Y * bounded_aeval_of_common_denominator 0 a x A =
      ∑ γ ∈ s, t γ • (rel_index_bound_and_finite_cover (integral_matrix_over_ring ℚ (π γ)) (b γ) (c γ) * Y * (rel_index_bound_and_finite_cover (integral_matrix_over_ring ℚ (π γ)) (b γ) (c γ))⁻¹ - Y)
def intermediate_valuation_of_extension_and_descent : Prop := block_coordinate_linearity_and_recovery → matrix_translation_half_bound → TorsionPoints_1 → height_bound_condition_3 → number_field_valuation_criterion

end is_admissible_matrix.holds_for_admissible_forms
