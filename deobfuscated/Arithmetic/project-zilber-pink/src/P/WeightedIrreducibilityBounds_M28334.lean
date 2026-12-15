import P.EigenvalueValuationEqOfIntegralLeftMul_M02963
import P.FiniteVariableFamily_M16108

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix Complex SiegelGeometry
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds OrthogonalMatrixSplitting bounded_lift_relation witt_coordinate_bound_3 number_field_valuation_condition_167 integral_differential_tensor_lattice valuation_subspace_2)
open is_admissible_matrix.complex_span_of_rational_vectors (ArithmeticProjectorData norm_sq_mul_pow_le_sum_of_squares Ext intermediate_field_relation_hypothesis norm_bound_galois_field_condition exists_local_siegel_curve_relations eigenvalue_matrix_condition number_field_condition_1)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def polynomial_ideal_point_set_condition {m n : Type} (D : ℕ) (α : Matrix m n ℚ) : Prop := 0 < D ∧ ∃ A : Matrix m n ℤ, A.map (Int.cast : ℤ → ℚ) = (D : ℚ) • α
def WeightedIrreducibilityBounds {m n : Type} (X : ℕ) (α : Matrix m n ℚ) : Prop := ∃ (D : ℕ) (A : Matrix m n ℤ), 0 < D ∧ D ≤ X ∧
  (∀ i j, |A i j| ≤ X) ∧ A.map (Int.cast : ℤ → ℚ) = (D : ℚ) • α
def coefficient_bound_of_algebraic_independence (r : ℕ) : Matrix (Fin (r + r)) (Fin r) ℤ := (1 : Matrix (Fin r) (Fin r) ℤ).submatrix (Fin.addCases id id) id
def derivative_transformed_section (T₀ : WittCoordinateLift (g₀ + r)) (T₁ : WittCoordinateLift (g₁ + r)) : WittCoordinateLift ((g₀ + g₁) + r) := pull ((coefficient_bound_of_algebraic_independence r).map Int.cast) (polynomial_sum_bound T₀ T₁)
def ih (r : ℕ) (f : Fin g₀ → Fin g) : Fin (g₀ + r) → Fin (g + r) :=
  Fin.addCases (fun i => Fin.castAdd r (f i)) (Fin.natAdd g)
def exi_102 (R : Type) [CommRing R] (f : Fin g₀ → Fin g) : Matrix (power_series_order_ideal g) (power_series_order_ideal g₀) R := (1 : upper_half_plane_relation g R).submatrix id (Sum.map f f)
def up {R : Type} [CommRing R] (f : Fin g₀ → Fin g) (A : upper_half_plane_relation g₀ R) : upper_half_plane_relation g R := exi_102 R f * A * (exi_102 R f)ᵀ
def lie_pushforward (f : Fin g₀ → Fin g) (𝔩 : Lie g₀) : Lie g := LieSubalgebra.lieSpan ℚ _ (up f '' (𝔩 : Set (upper_half_plane_relation g₀ ℚ)))
def valuation_nat_eq_one_of_comap_eq {R : Type} (w : is_admissible_matrix.is_projective_tensor_power g r R) : power_series_order_ideal g × Fin r → R := fun p => w p.1 p.2
def witt_matrix_condition (τ : WittCoordinateLift g) (D : ℕ) (P : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) ℤ) : Prop := 0 < D ∧ P * P = (D : ℤ) • P ∧
  Pᵀ * norm_sq_mul_pow_le_sum_of_squares (Fin r) (J (Fin g) ℤ) = norm_sq_mul_pow_le_sum_of_squares (Fin r) (J (Fin g) ℤ) * P ∧ MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le P ∈ MatrixSubmoduleGeometry.period_endomorphism_algebra (norm_sq_mul_pow_le_sum_of_squares (Fin r) (complex_of_rooted_direction_system τ))
def ThetaLevelHypotheses (D : ℕ) (P : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) ℤ) (w : is_admissible_matrix.is_projective_tensor_power g r ℚ) : Prop := MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le P *ᵥ valuation_nat_eq_one_of_comap_eq w = (D : ℚ) • valuation_nat_eq_one_of_comap_eq w
def CoordinateComplexityBounds (M : ℕ) (T : WittCoordinateLift (g + r)) (k : Equ_100) : Prop := T ∈ theta_coordinate_value_pow_four_transform g r ∧ FiniteDimensional ℚ k ∧ galois_equivariant_correspondence_growth.dou_100 M ∈ k ∧ ArithmeticProjectorData k (co M T)
def bounded_lie_submodule_condition (Y : ℕ) (𝔨 : Lie g) (B : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)) (L : Sub r) : Prop :=
  IndicatorDecomposition 𝔨 B L ∧ finite_index_span_condition 𝔨.toSubmodule Y ∧ finite_index_span_condition B Y ∧ finite_index_span_condition L Y
def FinitaryPlaceInvolution (𝔨 : Lie g₁) (B : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g₁ r ℚ)) (L : Sub r) (T : WittCoordinateLift ((g₀ + g₁) + r)) : Prop :=
  is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (lie_pushforward (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L)) T ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.subobject_of_weighted_submodule T) T
def period_block_height_condition (Y : ℕ) (T : WittCoordinateLift ((g₀ + g₁) + r)) : Prop := ∃ (α : upper_half_plane_relation ((g₀ + g₁) + r) ℚ) (D : ℕ), ∃ T₀ ∈ theta_coordinate_value_pow_four_transform g₀ r,
  ∃ T₁ ∈ theta_coordinate_value_pow_four_transform g₁ r, ∃ 𝔨 B L, map_matrix_projector_formulas α ∧ polynomial_ideal_point_set_condition D α ∧ D ≤ Y ∧ upper_half_plane_action α T = derivative_transformed_section T₀ T₁ ∧ bounded_lie_submodule_condition Y 𝔨 B L ∧ SiegelGeometry.SmallRangeSequence 𝔨 (local_component_lifting T₁) ∧
    elliptic_quotient_parameter T₁ ∈ extend_matrix_subspace ℝ B ∧ FinitaryPlaceInvolution 𝔨 B L (derivative_transformed_section T₀ T₁)

def tagged_matrix_inverse_separation_condition : Prop := ∀ g, ∃ c : ℕ, ∀ (X : ℕ) (ε : upper_half_plane_relation g ℚ), WeightedIrreducibilityBounds X ε → ε * ε = ε → εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε →
  ∃ k ≤ g, ∃ α ∈ symplecticGroup (Fin g) ℚ, WeightedIrreducibilityBounds ((X + 2) ^ c) α ∧
    α * ε = diagonal (fun i : power_series_order_ideal g => if k ≤ ((Sum.elim id id i : Fin g) : ℕ) then 1 else 0) * α
def matrix_subspace_condition_3 : Prop := ∀ g r, ∃ c : ℕ, ∀ (α : upper_half_plane_relation (g + r) ℚ) D, map_matrix_projector_formulas α → polynomial_ideal_point_set_condition D α → ∃ γ, laurent_series_compatible γ ∧ WeightedIrreducibilityBounds ((D + 2) ^ c) (exists_derivation_over_algebraic_extension γ.1 * α)
def matrix_subspace_comparison : Prop := ∀ g r, ∃ c : ℕ, ∀ (α α' : upper_half_plane_relation (g + r) ℚ) (D : ℕ) (𝔲 : Sub r) (Y : ℝ) T T', map_matrix_projector_formulas α → map_matrix_projector_formulas α' → polynomial_ideal_point_set_condition D α →
  polynomial_ideal_point_set_condition D α' → OrthogonalMatrixSplitting 𝔲 → bounded_lift_relation 𝔲 Y T T' → bounded_lift_relation 𝔲 ((D + Y + 2) ^ c) (upper_half_plane_action α T) (upper_half_plane_action α' T')
def bounded_trace_matrix_reduction : Prop := ∀ r, ∃ c : ℕ, ∀ (L : Sub r) (Y : ℕ), OrthogonalMatrixSplitting L → finite_index_span_condition L Y → ∃ (D : ℕ) (χ : Fin r → Fin r → IteratedIdealBounds r ℤ), 0 < D ∧
  D ≤ (Y + 2) ^ c ∧ (∀ i j, (χ i j).IsSymm ∧ χ i j = χ j i ∧ (∀ a b, |χ i j a b| ≤ (Y + 2) ^ c) ∧
    ∀ S ∈ L, ((χ i j).map (Int.cast : ℤ → ℚ) * S).trace = 0) ∧ ∀ (K : Type) [Field K] [CharZero K] (s : IteratedIdealBounds r K), s.IsSymm →
      (D : K) • s - (of fun i j => ((χ i j).map (Int.cast : ℤ → K) * s).trace) ∈ extend_matrix_subspace K L
def modular_matrix_condition_3 : Prop := ∀ g r, ∃ c : ℕ, ∀ τ ∈ exi_130 g, ∀ (B : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)) (Y : ℕ), finite_index_span_condition B Y →
  (∀ w ∈ B, complex_of_rooted_direction_system τ * exists_positive_trace_ratio w ∈ extend_matrix_subspace ℝ B) → ∃ D P, D ≤ (Y + 2) ^ c ∧ witt_matrix_condition τ D P ∧ ∀ w, w ∈ B ↔ ThetaLevelHypotheses D P w
def stabilizer_index_and_conjugate_bounds : Prop := ∀ g r, ∃ c : ℕ, ∀ τ ∈ exi_130 g, ∀ D (P : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) ℤ), witt_matrix_condition τ D P →
  ∃ (γ : GermExpressionBound g) (𝔨 : Lie g) (B : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)), SiegelGeometry.SmallRangeSequence 𝔨 (arithmeticAction_1 γ.1 τ) ∧ (∀ a ∈ 𝔨, ∀ w ∈ B, a * w ∈ B) ∧
    finite_index_span_condition 𝔨.toSubmodule ((D + 2) ^ c) ∧ finite_index_span_condition B ((D + 2) ^ c) ∧ ∀ w : is_admissible_matrix.is_projective_tensor_power g r ℚ, exists_derivation_over_algebraic_extension γ.1 * w ∈ B ↔ ThetaLevelHypotheses D P w
def relative_derivation_of_matrix_difference : Prop := ∀ g r σ (τ τ' : WittCoordinateLift g) u D (P : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) ℤ), GaloisLevelCompatibility σ τ τ' u → witt_matrix_condition τ D P →
  ∃ P', witt_matrix_condition τ' D P' ∧ ∀ N : ℕ, 0 < N → weighted_degree_sequence_condition.Isr_100 N (norm_sq_mul_pow_le_sum_of_squares (Fin r) (u N) * P - P' * norm_sq_mul_pow_le_sum_of_squares (Fin r) (u N))
def theta_presentation_condition_1 : Prop := ∀ g r, ∃ c : ℕ, ∀ σ (T T' : WittCoordinateLift (g + r)) u (Y : ℕ) 𝔨 B L, ConjugateLiftConditions σ T T' u → bounded_lie_submodule_condition Y 𝔨 B L →
  is_admissible_matrix.SmallRangeSequence (mk true 𝔨 B L) T → ∃ β D h_loc_10035 B', map_matrix_projector_formulas β ∧ polynomial_ideal_point_set_condition D β ∧ D ≤ (Y + 2) ^ c ∧ bounded_lie_submodule_condition ((Y + 2) ^ c) h_loc_10035 B' L ∧
    is_admissible_matrix.SmallRangeSequence (mk true h_loc_10035 B' L) (upper_half_plane_action β T')
def intermediate_field_valuation_condition_22 : Prop := ∀ g₀ g₁, ∀ τ₀ ∈ exi_130 g₀, ∀ τ₁ ∈ exi_130 g₁, ∀ y : power_series_order_ideal (g₀ + g₁) → ℝ,
  complex_series_value (reindex finSumFinEquiv finSumFinEquiv (fromBlocks τ₀ 0 0 τ₁)) y =
    complex_series_value τ₀ (y ∘ Sum.map (Fin.castAdd g₁) (Fin.castAdd g₁)) * complex_series_value τ₁ (y ∘ Sum.map (Fin.natAdd g₀) (Fin.natAdd g₀))
def SubobjectUltraproduct : Prop := ∀ g₀ g r (f : Fin g₀ → Fin g), Function.Injective f → Function.Injective (ih r f) ∧
  (∀ (R : Type) [CommRing R], (exi_102 R f)ᵀ * exi_102 R f = 1 ∧ J (Fin g) R * exi_102 R f = exi_102 R f * J (Fin g₀) R ∧
    ∀ j, exi_102 R (ih r f) *ᵥ low R g₀ j = low R g j) ∧
  (∀ (R : Type) [Field R] c a (v : is_admissible_matrix.is_projective_tensor_power g₀ r R) S, up (ih r f) (bounded_aeval_of_common_denominator c a v S) = bounded_aeval_of_common_denominator c (up f a) (exi_102 R f * v) S) ∧
  ∀ 𝔩 : Lie g₀, (∀ A, A ∈ lie_pushforward f 𝔩 ↔ ∃ A₀ ∈ 𝔩, A = up f A₀) ∧ ∀ Y, Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (lie_pushforward f 𝔩) ↔ ∃ Y₀ ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩, Y = up f Y₀
def bounded_power_series_subring : Prop := ∀ g₀ g₁ r, (∀ T₀ ∈ theta_coordinate_value_pow_four_transform g₀ r, ∀ T₁ ∈ theta_coordinate_value_pow_four_transform g₁ r, derivative_transformed_section T₀ T₁ ∈ theta_coordinate_value_pow_four_transform (g₀ + g₁) r ∧
    complex_of_rooted_direction_system (local_component_lifting (derivative_transformed_section T₀ T₁)) = up (Fin.castAdd g₁) (complex_of_rooted_direction_system (local_component_lifting T₀)) + up (Fin.natAdd g₀) (complex_of_rooted_direction_system (local_component_lifting T₁)) ∧
    elliptic_quotient_parameter (derivative_transformed_section T₀ T₁) = exi_102 ℝ (Fin.castAdd g₁) * elliptic_quotient_parameter T₀ + exi_102 ℝ (Fin.natAdd g₀) * elliptic_quotient_parameter T₁ ∧ is_semisimple_ad_of_commuting (derivative_transformed_section T₀ T₁) = is_semisimple_ad_of_commuting T₀ + is_semisimple_ad_of_commuting T₁ ∧
    transfer_invariant_valuation_predicate (derivative_transformed_section T₀ T₁) = up (ih r (Fin.castAdd g₁)) (transfer_invariant_valuation_predicate T₀) + up (ih r (Fin.natAdd g₀)) (transfer_invariant_valuation_predicate T₁) - I • is_admissible_matrix.toC (quotient_curve_label (g₀ + g₁) r) ∧
    (∀ S : WittCoordinateLift r, S.IsSymm → derivative_transformed_section (T₀ + idempotent_glue_mul g₀ S) (T₁ + idempotent_glue_mul g₁ (-S)) = derivative_transformed_section T₀ T₁) ∧
    (∀ M o (c : FiniteRelationWitnesses (g₀ + g₁) M), co M (derivative_transformed_section T₀ T₁) (o, c) = co M T₀ (o, c ∘ Sum.map (Fin.castAdd g₁) (Fin.castAdd g₁)) *
      co M T₁ (o, c ∘ Sum.map (Fin.natAdd g₀) (Fin.natAdd g₀))) ∧
    ∀ β D, map_matrix_projector_formulas β → polynomial_ideal_point_set_condition D β → ∃ β', map_matrix_projector_formulas β' ∧ polynomial_ideal_point_set_condition D β' ∧ upper_half_plane_action β' (derivative_transformed_section T₀ T₁) = derivative_transformed_section T₀ (upper_half_plane_action β T₁)) ∧
  ∀ T ∈ theta_coordinate_value_pow_four_transform (g₀ + g₁) r, complex_of_rooted_direction_system (local_component_lifting T) * up (Fin.natAdd g₀) 1 = up (Fin.natAdd g₀) 1 * complex_of_rooted_direction_system (local_component_lifting T) →
    ∃ T₀ ∈ theta_coordinate_value_pow_four_transform g₀ r, ∃ T₁ ∈ theta_coordinate_value_pow_four_transform g₁ r, T = derivative_transformed_section T₀ T₁
def indicator_decomposition_locus_inclusion : Prop := ∀ g r (T : WittCoordinateLift (g + r)) 𝔨 B L, IndicatorDecomposition 𝔨 B L → is_admissible_matrix.lie_subspace_compatible (mk false 𝔨 B L) T →
  L ≤ Submodule.span ℚ {S | ∃ b ∈ B, ∃ b' ∈ B, S = bilinear_operation_bound b b'} → (∀ b ∈ B, bounded_aeval_of_common_denominator 0 0 b 0 ∈ witt_lie_lift (valuation_subspace_2 r) T) →
  SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses 𝔨 (local_component_lifting T) ⊆ SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T)) (local_component_lifting T) → is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (mk false 𝔨 B L) T ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.subobject_of_weighted_submodule T) T
def translated_modular_norm : Prop := ∀ g r, ∃ c : ℕ, ∀ X : ℝ, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, witt_coordinate_bound_3 X T → ∃ (g₀ g₁ Y : ℕ) (h : g = g₀ + g₁), 0 < g₁ ∧
  (Y : ℝ) ≤ (X + 2) ^ c ∧ period_block_height_condition Y (h ▸ T : WittCoordinateLift ((g₀ + g₁) + r))
def polynomial_distribution_condition : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ r (T : WittCoordinateLift (g + r)) k σ, CoordinateComplexityBounds M T k → complex_span_of_rational_vectors.ThetaLevelHypotheses k σ → ∃ u, ConjugateLiftConditions σ T T u
def cubic_relation_height_bound : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ r, ∃ c : ℕ, ∀ (T : WittCoordinateLift (g + r)) k α D, CoordinateComplexityBounds M T k → map_matrix_projector_formulas α → polynomial_ideal_point_set_condition D α → ∃ k', k ≤ k' ∧
  Module.finrank ℚ k' ≤ Module.finrank ℚ k * (D + 2) ^ c ∧ CoordinateComplexityBounds M (upper_half_plane_action α T) k' ∧
    complex_vector_height (co M (upper_half_plane_action α T)) ≤ (D + 2) ^ c * (complex_vector_height (co M T) + 1)
def siegel_family_number_field_valuation_condition_1 : Prop := ∀ g₁, ThresholdIndexedPath fun M => ∀ g₀ r, ∃ c : ℕ, ∀ T₀ ∈ theta_coordinate_value_pow_four_transform g₀ r, ∀ T₁ ∈ theta_coordinate_value_pow_four_transform g₁ r, ∀ k (Y : ℕ) 𝔨 B L,
  CoordinateComplexityBounds M (derivative_transformed_section T₀ T₁) k → bounded_lie_submodule_condition Y 𝔨 B L → SiegelGeometry.SmallRangeSequence 𝔨 (local_component_lifting T₁) → elliptic_quotient_parameter T₁ ∈ extend_matrix_subspace ℝ B → ∃ (S : WittCoordinateLift r) (k' : Equ_100), S.IsSymm ∧
    is_semisimple_ad_of_commuting T₁ - S ∈ extend_matrix_subspace ℂ L ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (Y + 2) ^ c ∧ CoordinateComplexityBounds M (T₀ + idempotent_glue_mul g₀ S) k' ∧
    complex_vector_height (co M (T₀ + idempotent_glue_mul g₀ S)) ≤ (Y + 2) ^ c * (complex_vector_height (co M (derivative_transformed_section T₀ T₁)) + 1)
def finite_matrix_span_condition_1 : Prop := ∀ g₀ g₁ r (T₀ h_loc_7208 : WittCoordinateLift (g₀ + r)) (T₁ T₁' : WittCoordinateLift (g₁ + r)) (N : ℕ) (Y : ℝ) 𝔨 B h_loc_10035 B' (L 𝔲 : Sub r),
  bounded_lie_submodule_condition N 𝔨 B L → bounded_lie_submodule_condition N h_loc_10035 B' L → is_admissible_matrix.SmallRangeSequence (mk true 𝔨 B L) T₁ → is_admissible_matrix.SmallRangeSequence (mk true h_loc_10035 B' L) T₁' → OrthogonalMatrixSplitting 𝔲 →
  FinitaryPlaceInvolution 𝔨 B L (derivative_transformed_section T₀ T₁) → bounded_lift_relation (𝔲 ⊔ L) Y h_loc_7208 T₀ → bounded_lift_relation 𝔲 (N + Y) (derivative_transformed_section h_loc_7208 T₁') (derivative_transformed_section T₀ T₁)

def matrix_submodule_condition_32 : Prop := Ext → matrix_subspace_condition_3
def matrix_submodule_extension_condition : Prop := Ext → analytic_continuation_condition_4 → matrix_subspace_condition_3 → matrix_subspace_comparison
def matrix_submodule_condition_18 : Prop := Ext → bounded_trace_matrix_reduction
def matrix_submodule_condition_34 : Prop := Ext → modular_matrix_condition_3
def matrix_submodule_index_bound : Prop := Ext → stabilizer_index_and_conjugate_bounds
def matrix_submodule_hypothesis_1 : Prop := Ext → relative_derivation_of_matrix_difference
def matrix_submodule_compatibility_1 : Prop := Ext → bounded_trace_matrix_reduction → modular_matrix_condition_3 → stabilizer_index_and_conjugate_bounds → relative_derivation_of_matrix_difference → theta_presentation_condition_1
def subobject_ultraproduct_of_degree_bound : Prop := Ext → SubobjectUltraproduct
def submodule_matrix_constraint : Prop := Ext → analytic_continuation_condition_4 → intermediate_field_valuation_condition_22 → SubobjectUltraproduct → bounded_power_series_subring
def matrix_submodule_criterion_7 : Prop := Ext → indicator_decomposition_locus_inclusion
def matrix_subspace_property : Prop := Ext → tagged_matrix_inverse_separation_condition → SubobjectUltraproduct → bounded_power_series_subring → indicator_decomposition_locus_inclusion → translated_modular_norm
def polynomial_measure_condition_25 : Prop := Ext → polynomial_distribution_condition
def matrix_lattice_condition : Prop := Ext → integral_differential_tensor_lattice → intermediate_field_relation_hypothesis → norm_bound_galois_field_condition → exists_local_siegel_curve_relations → polynomial_distribution_condition → eigenvalue_matrix_condition → cubic_relation_height_bound
def projective_specialization_condition : Prop := Ext → integral_differential_tensor_lattice → intermediate_field_relation_hypothesis → norm_bound_galois_field_condition → modular_matrix_condition_3 → exists_local_siegel_curve_relations → polynomial_distribution_condition → eigenvalue_matrix_condition → number_field_condition_1
def matrix_subspace_hypothesis : Prop := Ext → integral_differential_tensor_lattice → intermediate_field_relation_hypothesis → bounded_trace_matrix_reduction → bounded_power_series_subring → number_field_condition_1 → siegel_family_number_field_valuation_condition_1
def matrix_span_condition_1 : Prop := Ext → annihilator_analytic_extension_condition → analytic_continuation_condition_4 → SubobjectUltraproduct → bounded_power_series_subring → finite_matrix_span_condition_1
def matrix_subspace_condition_4 : Prop := Ext → polynomial_atlas_evaluation_condition → integral_differential_tensor_lattice → matrix_subspace_comparison → theta_presentation_condition_1 → bounded_power_series_subring → translated_modular_norm → cubic_relation_height_bound → siegel_family_number_field_valuation_condition_1 → finite_matrix_span_condition_1 → number_field_valuation_condition_167
end is_admissible_matrix.PointedDifferentialAlgebra
