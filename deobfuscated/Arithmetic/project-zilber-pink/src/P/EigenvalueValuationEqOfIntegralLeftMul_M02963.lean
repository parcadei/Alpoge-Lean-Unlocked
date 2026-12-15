import P.NormSqMulPowLeSumOfSquares_M43680
import P.EtaleSolution_M85226
import P.MatrixImplicationChain_M24358

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.complex_span_of_rational_vectors
open Matrix Complex NumberField SiegelGeometry
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds is_algebraic_of_mem_adjoin_1 arithmetic_lie_lift OrthogonalMatrixSplitting uniform_height_bound_condition_2 differential_height_or_witt_bound integral_differential_tensor_lattice monomial_parameter_count_condition exists_symplectic_action_with_shift siegel_family_number_field_valuation_condition)
open SiegelGeometry.finite_place_chordal_distance_properties (GeneratedFunctionAlgebra arithmetic_point_condition LieWeightReduction)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def witt_coordinate_height_condition (M : ℕ) (T : WittCoordinateLift (g + r)) (k : Equ_100) (X : ℝ) : Prop := T ∈ theta_coordinate_value_pow_four_transform g r ∧ FiniteDimensional ℚ k ∧ galois_equivariant_correspondence_growth.dou_100 M ∈ k ∧
  ArithmeticProjectorData k (co M T) ∧ Module.finrank ℚ k ≤ X ∧ complex_vector_height (definable_coordinate_bounds (co M T)) ≤ X
def eigenvalue_valuation_eq_of_integral_left_mul (T : WittCoordinateLift (g + r)) (x : power_series_order_ideal g → ℝ) (m : Fin r → ℤ) : ℂ :=
  weight_lt_of_boundary_bound (local_component_lifting T) x (elliptic_quotient_parameter T *ᵥ MatrixSubmoduleGeometry.mixed_monomial_coordinate m) * ex (((fun j => (m j : ℂ)) ⬝ᵥ is_semisimple_ad_of_commuting T *ᵥ fun j => (m j : ℂ)) / 2)
def projective_realization_bound {m n : Type} (q : ℕ) (z : Matrix m n ℤ) : Matrix m n ℚ := (q : ℚ)⁻¹ • z.map Int.cast
def exists_bounded_homogeneous_matrix (T : WittCoordinateLift (g + r)) (v₀ : is_admissible_matrix.is_projective_tensor_power g r ℚ) : WittCoordinateLift r := is_semisimple_ad_of_commuting T + exists_nonzero_twisted_power_sum ((2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio v₀) (elliptic_quotient_parameter T))
def tensor_subspace_condition (χ : IteratedIdealBounds r ℤ) (U : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)) : Prop :=
  χ.IsSymm ∧ ∀ w ∈ U, ∀ w' ∈ U, (χ.map Int.cast * bilinear_operation_bound w w').trace = 0
def rational_tensor_subspace_condition (τ : WittCoordinateLift g) (v : is_admissible_matrix.is_projective_tensor_power g r ℝ) (v₀ : is_admissible_matrix.is_projective_tensor_power g r ℚ) (U : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)) : Prop :=
  (∀ a ∈ SiegelGeometry.subobject_of_weighted_submodule τ, ∀ w ∈ U, a * w ∈ U) ∧ v + exists_positive_trace_ratio v₀ ∈ extend_matrix_subspace ℝ U ∧ ∀ φ : Fin r → upper_half_plane_relation g ℚ, (∀ j, φ j ∈ MatrixSubmoduleGeometry.period_endomorphism_algebra (-complex_of_rooted_direction_system τ)) →
    (∃ b : power_series_order_ideal g → ℚ, ∑ j, toR (φ j) *ᵥ vᵀ j = fun i => (b i : ℝ)) → ∀ w ∈ U, ∑ j, φ j *ᵥ wᵀ j = 0
def tensor_submodule_condition_1 (s : WittCoordinateLift r) (U : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)) (s₀ : IteratedIdealBounds r ℚ) (L : Sub r) : Prop := s₀.IsSymm ∧ OrthogonalMatrixSplitting L ∧
  (∀ w ∈ U, ∀ w' ∈ U, bilinear_operation_bound w w' ∈ L) ∧ s + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio s₀) ∈ extend_matrix_subspace ℂ L ∧ ∀ χ, tensor_subspace_condition χ U →
    (∃ b : ℚ, (χ.map (Int.cast : ℤ → ℂ) * s).trace = (b : ℂ)) → ∀ S ∈ L, (χ.map Int.cast * S).trace = 0

def projective_image_condition_6 : Prop := ∀ g (c : ℝ), 0 < c → ThresholdIndexedPath fun M => ∃ e : ℕ, ∀ (τ : WittCoordinateLift g) k η, Med_100 c τ → GeneratedFunctionAlgebra M k τ → arithmetic_point_condition M k τ η →
  let P := (Module.finrank ℚ k + η + 2) ^ e
  (∀ i j, |complex_of_rooted_direction_system τ i j| ≤ P) ∧ witt_lift_scale τ ≤ P ∧ MatrixSubmoduleGeometry.projective_point_field_condition (MatrixSubmoduleGeometry.period_endomorphism_algebra (-complex_of_rooted_direction_system τ)) P ∧ ∃ 𝔩, LieWeightReduction 𝔩 τ ∧ MatrixSubmoduleGeometry.projective_point_field_condition (finite_place_chordal_distance_properties.optional_place_transition 𝔩) P
def prime_power_residue_ring : Prop := ∀ g, ThresholdIndexedPath fun M => ∃ C : ℕ, ∀ (τ : WittCoordinateLift g) k, GeneratedFunctionAlgebra M k τ → ∃ k₁ : Equ_100, FiniteDimensional ℚ k₁ ∧ k ≤ k₁ ∧
  Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k ^ 2 ∧ ∀ r (v : is_admissible_matrix.is_projective_tensor_power g r ℝ) k', k₁ ≤ k' →
    (∀ j, ArithmeticProjectorData k' (is_algebraic_of_mem_adjoin_1 (-J (Fin g) ℤ) (finite_place_chordal_distance_properties.complex_series_value τ) M (vᵀ j))) → equivariant_coordinate_condition_2 (-J (Fin g) ℤ) (finite_place_chordal_distance_properties.complex_series_value τ) k' v
def exists_local_siegel_curve_relations : Prop := ∀ g, ∃ e : ℕ, ∀ r M, 4 ∣ M → 0 < M → ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ c₀, number_field_evaluation_estimate M (local_component_lifting T) c₀ ≠ 0 →
  ∀ (N n : ℕ) (x : power_series_order_ideal g → ℤ) (m : Fin r → ℤ), 0 < N → ∑ j, |m j| ≤ n → Le (e * (n ^ 2 + 1))
    ![eigenvalue_valuation_eq_of_integral_left_mul T (MatrixSubmoduleGeometry.exists_fraction_of_adjoin_eq N x) m / number_field_evaluation_estimate M (local_component_lifting T) c₀] ((fun p : Fin 2 × _ => ![1, 1 / 2] p.1 * definable_coordinate_bounds (co M T) p.2) ^ (e * (n ^ 2 + 1)))
def subalgebra_orbit_condition : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ r, 0 < r → ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ (k : Equ_100) σ, galois_equivariant_correspondence_growth.dou_100 M ∈ k → ArithmeticProjectorData k (co M T) → ThetaLevelHypotheses k σ →
  ∃ u, ConjugateLiftConditions σ T T u
def eigenvalue_matrix_condition : Prop := ∀ g r M, 0 < M → ∃ c : ℕ, ∀ (T : WittCoordinateLift (g + r)) (k : Equ_100) [NumberField k] (N : ℕ) (𝓜 : Finset (Fin r → ℤ)),
  0 < N → (∀ σ, ThetaLevelHypotheses k σ → ∃ u, ConjugateLiftConditions σ T T u) → ∃ k' : Equ_100, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ex (1 / (2 * N ^ 2 : ℕ)) ∈ k' ∧
    ∀ c₀ x, ∀ m ∈ 𝓜, eigenvalue_valuation_eq_of_integral_left_mul T (MatrixSubmoduleGeometry.exists_fraction_of_adjoin_eq N x) m / number_field_evaluation_estimate M (local_component_lifting T) c₀ ∈ k'
def number_field_condition_1 : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ r, ∃ c : ℕ, ∀ (T : WittCoordinateLift (g + r)) k (X : ℝ) (Y q : ℕ) v₀ U, witt_coordinate_height_condition M T k X →
  0 < q → q ≤ Y → finite_index_span_condition U Y → (∀ w ∈ U, complex_of_rooted_direction_system (local_component_lifting T) * exists_positive_trace_ratio w ∈ extend_matrix_subspace ℝ U) → elliptic_quotient_parameter T + exists_positive_trace_ratio (projective_realization_bound q v₀) ∈ extend_matrix_subspace ℝ U → ∃ n : ℕ, 0 < n ∧ n ≤ (Y + 2) ^ c ∧
  ∀ χ : IteratedIdealBounds r ℤ, tensor_subspace_condition χ U → (∀ i j, |χ i j| ≤ Y) → let β := ex (n * (χ.map Int.cast * exists_bounded_homogeneous_matrix T (projective_realization_bound q v₀)).trace)
  ∃ k' : Equ_100, FiniteDimensional ℚ k' ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (Y + 2) ^ c ∧ β ∈ k' ∧
    complex_vector_height ![1, β] ≤ (Y + 2) ^ c * (complex_vector_height (definable_coordinate_bounds (co M T)) + 1)
def exists_dvd_of_box_dimension : Prop := ∀ g r m, ∃ c : ℕ, ∀ τ ∈ exi_130 g, ∀ (v : is_admissible_matrix.is_projective_tensor_power g r ℝ) (ψ : Fin m → upper_half_plane_relation g ℤ) (D : Fin m → ℕ) (X : ℕ),
  (∀ i j, |v i j| ≤ 1) → (∀ l, 0 < D l ∧ D l ≤ X ∧ exists_derivation_over_algebraic_extension (ψ l) ∈ MatrixSubmoduleGeometry.period_endomorphism_algebra (-complex_of_rooted_direction_system τ) ∧ ∀ i j, |ψ l i j| ≤ X) →
  MatrixSubmoduleGeometry.period_endomorphism_algebra (-complex_of_rooted_direction_system τ) ⊆ Submodule.span ℚ (Set.range fun l => exists_derivation_over_algebraic_extension (ψ l)) →
  Bou_100 (of fun p : Fin (m * r) => (D p.divNat : ℝ)⁻¹ • toR (exists_derivation_over_algebraic_extension (ψ p.divNat)) *ᵥ vᵀ p.modNat)ᵀ X →
  ∃ (q : ℕ) (v₀ : is_admissible_matrix.is_projective_tensor_power g r ℤ) (U : _), 0 < q ∧ q ≤ (X + 2) ^ c ∧ (∀ i j, |v₀ i j| ≤ (X + 2) ^ c) ∧ finite_index_span_condition U ((X + 2) ^ c) ∧
    rational_tensor_subspace_condition τ v (projective_realization_bound q v₀) U
def card_common_zeros_le_of_not_dvd : Prop := ∀ g r, ∃ c : ℕ, ∀ (U : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)) (X : ℕ), finite_index_span_condition U X → ∃ χ : Fin (r * r) → IteratedIdealBounds r ℤ,
  (∀ l, tensor_subspace_condition (χ l) U ∧ ∀ i j, |χ l i j| ≤ (X + 2) ^ c) ∧ ∀ (s : WittCoordinateLift r) (Y n : ℕ), 0 < n → n ≤ Y → s.IsSymm → X ≤ Y → (∀ i j, |(s i j).re| ≤ Y) →
    Bou_100 (replicateRow Unit fun l => (n : ℂ) * ((χ l).map Int.cast * s).trace) Y → ∃ (q : ℕ) (s₀ : IteratedIdealBounds r ℤ) (L : _), 0 < q ∧
      q ≤ (Y + 2) ^ c ∧ (∀ i j, |s₀ i j| ≤ (Y + 2) ^ c) ∧ finite_index_span_condition L ((Y + 2) ^ c) ∧ tensor_submodule_condition_1 s U (projective_realization_bound q s₀) L
def rational_local_matrix_data_of_tensor_conditions : Prop := ∀ g r, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ v₀ U s₀ L, rational_tensor_subspace_condition (local_component_lifting T) (elliptic_quotient_parameter T) v₀ U → tensor_submodule_condition_1 (exists_bounded_homogeneous_matrix T v₀) U s₀ L →
  RationalAndLocalMatrixData (rel_index_bound_and_finite_cover 1 v₀ s₀) (is_admissible_matrix.subobject_of_weighted_submodule T) (mk true (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T)) U L)
def number_field_matrix_condition_7 : Prop := ∀ g r (τ : WittCoordinateLift g) 𝔩 (U : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)) L, LieWeightReduction 𝔩 τ → IndicatorDecomposition (SiegelGeometry.subobject_of_weighted_submodule τ) U L → ∀ A,
  A ∈ (mk true (SiegelGeometry.subobject_of_weighted_submodule τ) U L).normalizer ⊓ LieSubalgebra.lieSpan ℚ _ {A | rational_block_condition A} ↔ ∃ c a, ∃ v ∈ U, ∃ S ∈ L,
    A = bounded_aeval_of_common_denominator c a v S ∧ PlaceSpecialization a ∧ (∃ b ∈ 𝔩, a - b ∈ MatrixSubmoduleGeometry.period_endomorphism_algebra (-complex_of_rooted_direction_system τ)) ∧ ∀ w ∈ U, a * w ∈ U
def finite_index_span_of_specializations : Prop := ∀ g r, ∃ c : ℕ, ∀ (𝔩 𝔢 : Submodule ℚ (upper_half_plane_relation g ℚ)) (U : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)) (L : Sub r) (X q q' : ℕ)
  (v₀ : is_admissible_matrix.is_projective_tensor_power g r ℤ) (s₀ : IteratedIdealBounds r ℤ) (𝔥 : Lie (g + r)), finite_index_span_condition 𝔩 X → finite_index_span_condition 𝔢 X → finite_index_span_condition U X → finite_index_span_condition L X → 0 < q → q ≤ X → 0 < q' → q' ≤ X → (∀ i j, |v₀ i j| ≤ X) →
  (∀ i j, |s₀ i j| ≤ X) → s₀.IsSymm → (∀ A, A ∈ 𝔥 ↔ ∃ c a, ∃ v ∈ U, ∃ S ∈ L, rel_index_bound_and_finite_cover 1 (projective_realization_bound q v₀) (projective_realization_bound q' s₀) * A *
    (rel_index_bound_and_finite_cover 1 (projective_realization_bound q v₀) (projective_realization_bound q' s₀))⁻¹ = bounded_aeval_of_common_denominator c a v S ∧ PlaceSpecialization a ∧ (∃ b ∈ 𝔩, a - b ∈ 𝔢) ∧ ∀ w ∈ U, a * w ∈ U) →
  finite_index_span_condition 𝔥.toSubmodule ((X + 2) ^ c)
def period_block_projection : Prop := ∀ g (c : ℝ), 0 < c → ThresholdIndexedPath fun M => ∀ r, ∃ e : ℕ, ∀ (T : WittCoordinateLift (g + r)) k (X : ℕ), period_matrix_bound_3 c T → witt_coordinate_height_condition M T k X →
  ∃ (𝔩 : Lie g) (q : ℕ) (v₀ : is_admissible_matrix.is_projective_tensor_power g r ℤ) (U : _), LieWeightReduction 𝔩 (local_component_lifting T) ∧ MatrixSubmoduleGeometry.projective_point_field_condition (finite_place_chordal_distance_properties.optional_place_transition 𝔩) ((X + 2) ^ e) ∧
    MatrixSubmoduleGeometry.projective_point_field_condition (MatrixSubmoduleGeometry.period_endomorphism_algebra (-complex_of_rooted_direction_system (local_component_lifting T))) ((X + 2) ^ e) ∧ 0 < q ∧ q ≤ (X + 2) ^ e ∧ (∀ i j, |v₀ i j| ≤ (X + 2) ^ e) ∧
    finite_index_span_condition U ((X + 2) ^ e) ∧ rational_tensor_subspace_condition (local_component_lifting T) (elliptic_quotient_parameter T) (projective_realization_bound q v₀) U

structure Ext : Prop where
  fr : finite_place_chordal_distance_properties.Frame
  map_ring_bifiltration_exp_mul_exp : MatrixSubmoduleGeometry.binary_cubic_value_1
  iterate_ack_le_higher_ack : MatrixSubmoduleGeometry.local_analytic_sublevel_bound_1
  scaled_det_eq_of_mem_span : block_coordinate_linearity_and_recovery ∧ matrix_translation_half_bound ∧ exists_action_period_matrix_bound ∧ upper_half_plane_action_laws ∧ analytic_continuity_condition_1 ∧ analytic_continuity_condition_11 ∧ analytic_continuation_condition_5
  exists_bounded_integral_solution : annihilator_continuity_condition_1
  b : analytic_continuation_hypothesis_1 ∧ vector_submodule_of_matrix ∧ polynomial_identity_condition_5 ∧ analytic_number_field_condition_1 ∧ admissible_weight ∧ conjugate_lift_and_filtered_expansion
  exists_independent_descent : matrix_submodule_condition_5 ∧ analytic_polynomial_condition_54 ∧ invariant_valuation_matrix_submodule_condition
def arithmetic_matrix_condition_8 : Prop := Ext → projective_image_condition_6
def prime_power_residue_ring_of_expansion : Prop := Ext → prime_power_residue_ring
def analytic_continuity_of_extension_comparison : Prop := Ext → monomial_parameter_count_condition → approximate_orbit_set → exists_local_siegel_curve_relations
def number_field_matrix_condition_44 : Prop := Ext → subalgebra_orbit_condition
def number_field_matrix_bound_6 : Prop := Ext → eigenvalue_matrix_condition
def projective_specialization_condition : Prop := Ext → integral_differential_tensor_lattice → intermediate_field_relation_hypothesis → norm_bound_galois_field_condition → maps_to_and_image_diameter_bound → exists_local_siegel_curve_relations → subalgebra_orbit_condition → eigenvalue_matrix_condition → number_field_condition_1
def number_field_matrix_condition : Prop := Ext → integral_differential_tensor_lattice → intermediate_field_relation_hypothesis → exists_symplectic_action_with_shift → norm_bound_galois_field_condition → mv_polynomial_degree_bound_1 → ThetaDivisionTower → affine_lie_arithmetic_point_transfer → repeated_block_matrix → projective_image_condition_6 → prime_power_residue_ring → exists_dvd_of_box_dimension → period_block_projection
def arithmetic_matrix_compatibility_1 : Prop := Ext → integral_differential_tensor_lattice → intermediate_field_relation_hypothesis → galois_coordinate_condition → number_field_condition_1 → card_common_zeros_le_of_not_dvd → rational_local_matrix_data_of_tensor_conditions → number_field_matrix_condition_7 → finite_index_span_of_specializations → period_block_projection → uniform_height_bound_condition_2
def number_field_matrix_criterion_2 : Prop := Ext → number_field_matrix_condition_7 → differential_height_or_witt_bound

end is_admissible_matrix.complex_span_of_rational_vectors
