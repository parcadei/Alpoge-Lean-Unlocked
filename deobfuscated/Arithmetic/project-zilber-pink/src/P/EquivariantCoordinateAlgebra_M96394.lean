import P.ExistsUniformValuationBoundOfIsAlgebra_M74127
import P.DifferentialHeightData_M94773

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.finite_place_chordal_distance_properties
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev Equ_100 := IntermediateField ℚ ℂ
abbrev optional_place_transition (𝔩 : Lie g) : Set (upper_half_plane_relation g ℚ) := (𝔩 : Set (upper_half_plane_relation g ℚ))
def complex_series_value (τ : WittCoordinateLift g) (y : power_series_order_ideal g → ℝ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
def GeneratedFunctionAlgebra (M : ℕ) (k : Equ_100) (τ : WittCoordinateLift g) : Prop := τ ∈ exi_130 g ∧ FiniteDimensional ℚ k ∧
  ex (1 / (8 * M ^ 2)) ∈ k ∧ ∀ c₀ c, tangent_minor_cross_identity M c₀ τ c ∈ k
def arithmetic_point_condition (M : ℕ) (k : Equ_100) (τ : WittCoordinateLift g) (η : ℝ) : Prop := 0 ≤ η ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i,
  s * number_field_evaluation_estimate M τ i ∈ k ∧ IsIntegral ℤ (s * number_field_evaluation_estimate M τ i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * number_field_evaluation_estimate M τ i)‖ ≤ Real.exp η
def bou_100 (k : Equ_100) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ k, σ a = a
def lie_lift_compatible (𝔥 : Lie g) (τ : WittCoordinateLift g) : Prop := SmallRangeSequence 𝔥 τ ∧ ∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ subobject_of_weighted_submodule τ
def BoundedCoefficientFamily (τ : WittCoordinateLift g) (N : ℕ) : Prop := ∃ 𝔥, lie_lift_compatible 𝔥 τ ∧ subalgebra_compatibility (optional_place_transition 𝔥) N
def LieWeightReduction (𝔩 : Lie g) (τ : WittCoordinateLift g) : Prop := ultrafilter_bounded 𝔩 τ ∧ 𝔩 ≤ subobject_of_weighted_submodule τ ∧ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ = analytic_sequence_of_auxiliary_hypotheses (subobject_of_weighted_submodule τ) τ
def ComplexVectorPairData (𝔫 : Lie g) (t : upper_half_plane_relation g ℤ) (τ : WittCoordinateLift g) : Prop := exists_derivation_over_algebraic_extension t ∈ 𝔫 ∧
  ∀ A ∈ 𝔫, A * exists_derivation_over_algebraic_extension t = exists_derivation_over_algebraic_extension t * A → complex_of_rooted_direction_system τ * toR A = toR A * complex_of_rooted_direction_system τ

def is_admissible_theta_system : Prop := ∀ g, ThresholdIndexedPath fun M => ∃ c : ℕ, ∀ (τ : WittCoordinateLift g) k η, GeneratedFunctionAlgebra M k τ → arithmetic_point_condition M k τ η →
  ∃ N, BoundedCoefficientFamily τ N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def even_theta_relations_condition_4 : Prop := ∀ g, ThresholdIndexedPath fun M => ∃ c : ℕ, ∀ (τ : WittCoordinateLift g) k 𝔫 X, GeneratedFunctionAlgebra M k τ → ultrafilter_bounded 𝔫 τ → 𝔫 ≤ subobject_of_weighted_submodule τ → 𝔫 ≠ ⊥ →
  subalgebra_compatibility (optional_place_transition 𝔫) X → ∃ (τ₁ : WittCoordinateLift g) (k₁ : Equ_100), GeneratedFunctionAlgebra M k₁ τ₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (subobject_of_weighted_submodule τ₁) < Module.finrank ℚ (subobject_of_weighted_submodule τ) ∧ ∀ N₁, BoundedCoefficientFamily τ₁ N₁ → ∃ N, BoundedCoefficientFamily τ N ∧ N ≤ (X + N₁ + 2) ^ c
def weighted_degree_sequence_condition : Prop := ∀ g, ThresholdIndexedPath fun M => ∃ c : ℕ, ∀ (τ : WittCoordinateLift g) k N, GeneratedFunctionAlgebra M k τ → BoundedCoefficientFamily τ N →
  arithmetic_point_condition M k τ ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (𝔫 : Lie g) (X : ℕ), 𝔫 ≠ ⊥ ∧
    MatrixSubmoduleGeometry.rational_matrix_height_condition_1 (optional_place_transition 𝔫) ∧ 𝔫 ≤ subobject_of_weighted_submodule τ ∧ lie_subspace_compatible 𝔫 τ ∧ subalgebra_compatibility (optional_place_transition 𝔫) X ∧
      (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c

def ad_on_lower_blocks : Prop := ∀ g, ∀ τ ∈ exi_130 g, MatrixSubmoduleGeometry.DifferentiablePointGerm (-J (Fin g) ℤ) (-complex_of_rooted_direction_system τ) (complex_series_value τ)
def integral_extension_condition_3 : Prop := ∀ g, MatrixSubmoduleGeometry.Std (-J (Fin g) ℤ) ∧ ∀ τ ∈ exi_130 g, MatrixSubmoduleGeometry.EvenAutomorphicFunctionConditions (-J (Fin g) ℤ) (-complex_of_rooted_direction_system τ) (complex_series_value τ) ∧
  ∀ y : power_series_order_ideal g → ℚ, complex_series_value τ (fun i => (y i : ℝ)) = exists_rational_intertwiner_of_weight_vanishing τ y
def real_regularity_at : Prop := ∀ g, ∀ τ ∈ exi_130 g, MatrixSubmoduleGeometry.theta_transformation_law_3 g (-J (Fin g) ℤ) (complex_series_value τ)
def extend_with_witnesses : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ (τ : WittCoordinateLift g) k σ, GeneratedFunctionAlgebra M k τ → bou_100 k σ →
  ∃ u, GaloisLevelCompatibility σ τ τ u ∧ (congruent_at_prime 4 (u 4) 1 ∨ congruent_at_prime 4 (u 4) (-1))
def weierstrass_series_ideal : Prop := ∀ g σ (τ : WittCoordinateLift g) u, GaloisLevelCompatibility σ τ τ u → (congruent_at_prime 4 (u 4) 1 ∨ congruent_at_prime 4 (u 4) (-1)) →
  ∀ N : ℕ, 0 < N → MatrixSubmoduleGeometry.real_matrix_level_condition (-complex_of_rooted_direction_system τ) N (u N)
def assemble_complex_blocks : Prop := ∀ g σ (τ : WittCoordinateLift g) u (N : ℕ), GaloisLevelCompatibility σ τ τ u → 0 < N →
  MatrixSubmoduleGeometry.theta_transformation_law (-J (Fin g) ℤ) (complex_series_value τ) N σ (u (2 * N ^ 2)) ∧ ∀ 𝔩, LieWeightReduction 𝔩 τ → MatrixSubmoduleGeometry.integral_matrix_level_condition (optional_place_transition 𝔩) N (u N)
def level_subgroup : Prop := ∀ g (γ : GermExpressionBound g) (τ : WittCoordinateLift g), (∀ N, BoundedCoefficientFamily τ N → BoundedCoefficientFamily (arithmeticAction_1 γ.1 τ) N) ∧ ∀ M c 𝒯 k, Base g M c 𝒯 → 0 < M →
  GeneratedFunctionAlgebra M k τ → GeneratedFunctionAlgebra M k (arithmeticAction_1 γ.1 τ) ∧ ∀ η, arithmetic_point_condition M k τ η → arithmetic_point_condition M k (arithmeticAction_1 γ.1 τ) η
def bounded_integral_relation_of_rational : Prop := ∀ g M c 𝒯, Base g M c 𝒯 → 0 < c → ∃ C : ℝ, ∀ (τ : WittCoordinateLift g) k η, Med_100 c τ → GeneratedFunctionAlgebra M k τ →
  arithmetic_point_condition M k τ η → ∀ i j, |complex_of_rooted_direction_system τ i j| ≤ C * ((Module.finrank ℚ k + 1) * η + 1)
def valuation_normalization_condition : Prop := ∀ g (c : ℝ), 0 < c → ∃ κ : ℕ, ∀ (𝔩 : Lie g) τ, lie_subspace_compatible 𝔩 τ →
  (∀ N, Med_100 c τ → subalgebra_compatibility (optional_place_transition 𝔩) N → MatrixSubmoduleGeometry.projective_point_field_condition (optional_place_transition 𝔩) ((N + 2) ^ κ)) ∧
  ∀ X : ℝ, 0 ≤ X → MatrixSubmoduleGeometry.projective_point_field_condition (optional_place_transition 𝔩) X → ∃ N : ℕ, subalgebra_compatibility (optional_place_transition 𝔩) N ∧ (N : ℝ) ≤ (X + 2) ^ κ
def coordinate_algebra_intermediate_integrality : Prop := ∀ g, ∀ τ ∈ exi_130 g, (∃ N, BoundedCoefficientFamily τ N) ∧ (∀ 𝔥, lie_lift_compatible 𝔥 τ → dyadic_quadratic_valuation_bound 𝔥 τ = sd τ) ∧ (∃ 𝔩, LieWeightReduction 𝔩 τ) ∧
  (∀ 𝔩, LieWeightReduction 𝔩 τ → ∀ A ∈ subobject_of_weighted_submodule τ, ∃ B ∈ 𝔩, complex_of_rooted_direction_system τ * toR (A - B) = toR (A - B) * complex_of_rooted_direction_system τ) ∧
  ∀ 𝔫 : Lie g, MatrixSubmoduleGeometry.rational_matrix_height_condition_1 (optional_place_transition 𝔫) → 𝔫 ≤ subobject_of_weighted_submodule τ → lie_subspace_compatible 𝔫 τ → ultrafilter_bounded 𝔫 τ
def divisor_count_cube_bound_1 : Prop := ∀ g (c : ℝ), 0 < c → ∃ κ : ℕ, ∀ (𝔩 : Lie g) τ (N : ℕ) (X : ℝ), Med_100 c τ → LieWeightReduction 𝔩 τ →
  subalgebra_compatibility (optional_place_transition 𝔩) N → N ≤ X → MatrixSubmoduleGeometry.projective_point_field_condition (MatrixSubmoduleGeometry.period_endomorphism_algebra (-complex_of_rooted_direction_system τ)) X → ∃ N', BoundedCoefficientFamily τ N' ∧ (N' : ℝ) ≤ (X + 2) ^ κ
def theta_system_admissibility_criterion : Prop := absolute_value_hypothesis → valuation_reduction_principle → nondegenerate_matrix_conditions → lie_trace_nondegeneracy → lie_normalizer_reduction_2 → integral_extension_condition_3 → real_regularity_at → MatrixSubmoduleGeometry.padic_field_derivation → MatrixSubmoduleGeometry.number_field_extension_property → MatrixSubmoduleGeometry.integral_polynomial_hypothesis →
  extend_with_witnesses → weierstrass_series_ideal → assemble_complex_blocks → level_subgroup → bounded_integral_relation_of_rational → coordinate_algebra_intermediate_integrality → divisor_count_cube_bound_1 → is_admissible_theta_system

def adjoint_mem_and_neg_eigenvalue : Prop := ∀ g (𝔫 : Lie g) τ (X : ℕ) (t : upper_half_plane_relation g ℤ), lie_subspace_compatible 𝔫 τ → 0 < X → exists_derivation_over_algebraic_extension t ∈ 𝔫 →
  (∀ Y ∈ 𝔫, (((X : ℚ) • exists_derivation_over_algebraic_extension (J (Fin g) ℤ) - exists_derivation_over_algebraic_extension t) * Y).trace = 0) → ∃ τ₁ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔫 τ, ComplexVectorPairData 𝔫 t τ₁
def coordinate_field : Prop := ∀ g (u u' : ℕ → upper_half_plane_relation g ℤ) (𝔩 h_arg_6425 : Lie g), (∀ N, 0 < N → congruent_at_prime N (u' N * u N) 1) →
  FinitePrefixPermutation u (optional_place_transition 𝔩) (optional_place_transition h_arg_6425) → Module.finrank ℚ h_arg_6425 = Module.finrank ℚ 𝔩 →
  FinitePrefixPermutation u' (optional_place_transition h_arg_6425) (optional_place_transition 𝔩) ∧ ∀ X D, subalgebra_compatibility (optional_place_transition 𝔩) X → subalgebra_compatibility (optional_place_transition h_arg_6425) D → subalgebra_compatibility (optional_place_transition h_arg_6425) X
def adjoint_translation_formula : Prop := ∀ g σ (τ τ₁ : WittCoordinateLift g) u 𝔫 t X, GaloisLevelCompatibility σ τ τ u → ultrafilter_bounded 𝔫 τ → subalgebra_compatibility (optional_place_transition 𝔫) X → τ₁ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔫 τ →
  ComplexVectorPairData 𝔫 t τ₁ → ∃ h_arg_8307 t' τ₁' u₁, ultrafilter_bounded h_arg_8307 τ ∧ subalgebra_compatibility (optional_place_transition h_arg_8307) X ∧ τ₁' ∈ analytic_sequence_of_auxiliary_hypotheses h_arg_8307 τ ∧ GaloisLevelCompatibility σ τ₁ τ₁' u₁ ∧
    ComplexVectorPairData h_arg_8307 t' τ₁' ∧ (t' * t').trace = (t * t).trace
def analytic_subfield_condition_6 : Prop := ∀ g (c : ℝ), 0 < c → ∃ C : ℝ, ∀ (𝔫 𝔷 : Lie g) τ τ' (γ : GermExpressionBound g) D v, Med_100 c τ → lie_subspace_compatible 𝔫 τ →
  lie_subspace_compatible 𝔷 τ → (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) → τ' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔫 τ → Med_100 c (arithmeticAction_1 γ.1 τ') → HomogeneousMetricData 𝔷 D v →
  ∀ a b i j, |((γ.1 * cont_diff_at_complex_linear_apply v (single a b 1) * γ⁻¹.1) i j : ℝ)| ≤ C * D ^ 2
def analytic_subfield_condition_1 : Prop := ∀ g (𝔫 : Lie g) t τ₁ τ₂, lie_subspace_compatible 𝔫 τ₁ → τ₂ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔫 τ₁ → ComplexVectorPairData 𝔫 t τ₁ → ComplexVectorPairData 𝔫 t τ₂ → τ₂ = τ₁
def AdjointGeneratingTriple : Prop := ∀ g (c : ℝ), 0 < c → ∃ κ : ℕ, ∀ (τ : WittCoordinateLift g) (X Y : ℕ), Med_100 c τ → ∃ S : Finset (WittCoordinateLift g),
  S.card ≤ (X + Y + 2) ^ κ ∧ ∀ 𝔫 t τ' (γ : GermExpressionBound g), ultrafilter_bounded 𝔫 τ → subalgebra_compatibility (optional_place_transition 𝔫) X → τ' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔫 τ → ComplexVectorPairData 𝔫 t τ' →
    |(t * t).trace| ≤ Y → Med_100 c (arithmeticAction_1 γ.1 τ') → arithmeticAction_1 γ.1 τ' ∈ S
def multivariate_polynomial_condition_29 : Prop := ∀ g M c 𝒯, Base g M c 𝒯 → 0 < M → ∃ C : ℕ, ∀ (τ : WittCoordinateLift g) (k : Equ_100) (S : Finset (WittCoordinateLift g)),
  FiniteDimensional ℚ k → ex (1 / (8 * M ^ 2)) ∈ k →
  (∀ σ, bou_100 k σ → ∃ (τ' : WittCoordinateLift g) (u : _) (γ : GermExpressionBound g), GaloisLevelCompatibility σ τ τ' u ∧ arithmeticAction_1 γ.1 τ' ∈ S) →
  ∃ k₁, GeneratedFunctionAlgebra M k₁ τ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (C * S.card)
def finite_prime_condition : Prop := ∀ g (𝔫 : Lie g) t τ τ₁, ultrafilter_bounded 𝔫 τ → 𝔫 ≤ subobject_of_weighted_submodule τ → 𝔫 ≠ ⊥ → τ₁ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔫 τ → ComplexVectorPairData 𝔫 t τ₁ → subobject_of_weighted_submodule τ₁ < subobject_of_weighted_submodule τ
def prime_local_pairing_lower_bounds : Prop := ∀ g, ∃ κ : ℕ, ∀ (𝔫 : Lie g) τ τ₁ X N₁, lie_subspace_compatible 𝔫 τ → 𝔫 ≤ subobject_of_weighted_submodule τ → τ₁ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔫 τ → subalgebra_compatibility (optional_place_transition 𝔫) X →
  BoundedCoefficientFamily τ₁ N₁ → ∃ N, BoundedCoefficientFamily τ N ∧ N ≤ (X + N₁ + 2) ^ κ
def analytic_vanishing_condition : Prop := absolute_value_hypothesis → valuation_reduction_principle → nondegenerate_matrix_conditions → continuous_polynomial_condition_36 → unlikely_intersection_height_bound → extend_with_witnesses → level_subgroup → adjoint_mem_and_neg_eigenvalue → adjoint_translation_formula → AdjointGeneratingTriple → multivariate_polynomial_condition_29 → finite_prime_condition → prime_local_pairing_lower_bounds → even_theta_relations_condition_4
def valuation_esymm_at_threshold_card : Prop := (∀ g M d (τ : WittCoordinateLift g), 0 < M → τ ∈ exi_130 g → (complex_polynomial_ideal_degree_condition ⊥ M d τ → 0 < d ∧ ∃ k, GeneratedFunctionAlgebra M k τ ∧
    Module.finrank ℚ k ≤ 8 * M ^ 2 * d)) ∧
  ∀ a : ℕ, ∃ b : ℕ, ∀ d N : ℕ, (N : ℝ) ≤ (d * Real.log (3 * N) + 2) ^ a → N ≤ (d + 2) ^ b
def theta_field_of_admissible_even_system : Prop := coordinate_algebra_intermediate_integrality → valuation_esymm_at_threshold_card → is_admissible_theta_system → even_theta_relations_condition_4 → weighted_degree_sequence_condition → theta_relations_field_condition

end SiegelGeometry.finite_place_chordal_distance_properties
