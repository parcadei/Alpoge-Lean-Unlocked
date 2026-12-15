import P.NormSqMulPowLeSumOfSquares_M35809
import P.WeightedIrreducibilityBounds_M28334
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open SiegelGeometry
def PairedRepresentationBounds (g M : ℕ) : Prop := ∃ c 𝒯, is_admissible_matrix.Num_100 g M c 𝒯
def paired_rep_number_field_matrix_condition : Prop := ∀ g R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → ∃ c : ℝ, c⁻¹ ≤ PolynomialMatrix_4.E 1 R₀ ∧ 0 < c ∧
  ∀ τ ∈ exi_130 g, ∃ γ : GermExpressionBound g, Med_100 c (arithmeticAction_1 γ.1 τ)
end is_admissible_matrix.PointedDifferentialAlgebra
section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
def PointedDifferentialAlgebra.bounded_integer_kernel_span_and_scaled_solution : Prop := ∀ (κ : Type) [Fintype κ], ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → Fintype.card κ ≤ R₀ → ∃ e : ℕ, e ≤ PolynomialMatrix_4.E 1 R₀ ∧
  ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
end is_admissible_matrix
end
section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex NumberField
open MatrixSubmoduleGeometry (eval_product_coeff_relation exists_integral_adjoint_separator exists_bounded_radical_certificate mixed_monomial_coordinate exists_fraction_of_adjoin_eq PeriodUniformization EvenAutomorphicFunctionConditions DifferentiablePointGerm theta_transformation_law_3 mat_110 FiberDegreeCompatibility Dual)
def matrix_realization_condition : Prop := ∃ e : ℕ, e ≤ 6 ∧ ∀ (𝔸 Λ Γ : Type) [AddCommGroup 𝔸] [AddCommGroup Λ] [LinearOrderedCommGroupWithZero Γ]
  (j : Λ →+ 𝔸) (H : ℤ) (K lam : Γ) (φ ψ : 𝔸 → Γ), EvenHeightInequalities j H K lam φ ψ → (∀ a, ψ a ≠ 0) →
  (∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ (K * lam) ^ e * (ψ P * ψ Q) ^ 2 ∧
    (ψ P * ψ Q) ^ 2 ≤ (K * lam) ^ e * (ψ (P + Q) * ψ (P - Q))) ∧
  (∀ P x (n : ℕ), 0 < n → n • x ∈ j.range → ψ (P + x) ≤ (K * lam) ^ e * ψ P) ∧
  (∀ P (n : ℕ), ψ P ^ n ^ 2 ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ (n • P) ∧
    ψ (n • P) ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ P ^ n ^ 2) ∧
  ∀ (r : ℕ) (p : Fin r → 𝔸) (B : Γ) (m : Fin r → ℤ) (n : ℕ), 1 ≤ B → (∀ i, ψ (p i) ≤ B ∧ 1 ≤ B * ψ (p i)) →
    (∀ i i', i ≠ i' → ψ (p i + p i') ≤ B ∧ 1 ≤ B * ψ (p i + p i')) → ∑ i, |m i| ≤ n →
      ψ (∑ i, m i • p i) ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) ∧ 1 ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) * ψ (∑ i, m i • p i)
end is_admissible_matrix.galois_equivariant_correspondence_growth
end
section
namespace is_admissible_matrix.complex_span_of_rational_vectors
open Matrix Complex NumberField SiegelGeometry
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds is_algebraic_of_mem_adjoin_1 arithmetic_lie_lift OrthogonalMatrixSplitting uniform_height_bound_condition_2 differential_height_or_witt_bound integral_differential_tensor_lattice monomial_parameter_count_condition exists_symplectic_action_with_shift siegel_family_number_field_valuation_condition)
open SiegelGeometry.finite_place_chordal_distance_properties (GeneratedFunctionAlgebra arithmetic_point_condition LieWeightReduction)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
def number_field_matrix_condition_37 : Prop := ∀ g, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → ∃ e : ℕ, e ≤ PolynomialMatrix_4.E 1 R₀ ∧
  ∀ r M, 4 ∣ M → 0 < M → ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ c₀, number_field_evaluation_estimate M (local_component_lifting T) c₀ ≠ 0 →
  ∀ (N n : ℕ) (x : power_series_order_ideal g → ℤ) (m : Fin r → ℤ), 0 < N → ∑ j, |m j| ≤ n → Le (e * (n ^ 2 + 1))
    ![eigenvalue_valuation_eq_of_integral_left_mul T (MatrixSubmoduleGeometry.exists_fraction_of_adjoin_eq N x) m / number_field_evaluation_estimate M (local_component_lifting T) c₀] ((fun p : Fin 2 × _ => ![1, 1 / 2] p.1 * definable_coordinate_bounds (co M T) p.2) ^ (e * (n ^ 2 + 1)))
def algebraic_matrix_bound : Prop := ∀ g r M, 0 < M → ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 1 R₀ ∧
  ∀ (T : WittCoordinateLift (g + r)) (k : Equ_100) [NumberField k] (N : ℕ) (𝓜 : Finset (Fin r → ℤ)),
  0 < N → (∀ σ, ThetaLevelHypotheses k σ → ∃ u, ConjugateLiftConditions σ T T u) → ∃ k' : Equ_100, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ex (1 / (2 * N ^ 2 : ℕ)) ∈ k' ∧
    ∀ c₀ x, ∀ m ∈ 𝓜, eigenvalue_valuation_eq_of_integral_left_mul T (MatrixSubmoduleGeometry.exists_fraction_of_adjoin_eq N x) m / number_field_evaluation_estimate M (local_component_lifting T) c₀ ∈ k'
def trace_exponential_degree_and_height_bounds : Prop := ∀ g, ∀ M, PointedDifferentialAlgebra.PairedRepresentationBounds g M → ∀ r, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 3 R₀ ∧
  ∀ (T : WittCoordinateLift (g + r)) k (X : ℝ) (Y q : ℕ) v₀ U, witt_coordinate_height_condition M T k X →
  0 < q → q ≤ Y → finite_index_span_condition U Y → (∀ w ∈ U, complex_of_rooted_direction_system (local_component_lifting T) * exists_positive_trace_ratio w ∈ extend_matrix_subspace ℝ U) → elliptic_quotient_parameter T + exists_positive_trace_ratio (projective_realization_bound q v₀) ∈ extend_matrix_subspace ℝ U → ∃ n : ℕ, 0 < n ∧ n ≤ (Y + 2) ^ c ∧
  ∀ χ : IteratedIdealBounds r ℤ, tensor_subspace_condition χ U → (∀ i j, |χ i j| ≤ Y) → let β := ex (n * (χ.map Int.cast * exists_bounded_homogeneous_matrix T (projective_realization_bound q v₀)).trace)
  ∃ k' : Equ_100, FiniteDimensional ℚ k' ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (Y + 2) ^ c ∧ β ∈ k' ∧
    complex_vector_height ![1, β] ≤ (Y + 2) ^ c * (complex_vector_height (definable_coordinate_bounds (co M T)) + 1)
end is_admissible_matrix.complex_span_of_rational_vectors
end
section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix Complex SiegelGeometry
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds OrthogonalMatrixSplitting bounded_lift_relation witt_coordinate_bound_3 number_field_valuation_condition_167 integral_differential_tensor_lattice valuation_subspace_2)
open is_admissible_matrix.complex_span_of_rational_vectors (ArithmeticProjectorData norm_sq_mul_pow_le_sum_of_squares Ext intermediate_field_relation_hypothesis norm_bound_galois_field_condition exists_local_siegel_curve_relations eigenvalue_matrix_condition number_field_condition_1)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
def matrix_height_condition_6 : Prop := ∀ g, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 1 R₀ ∧
  ∀ (X : ℕ) (ε : upper_half_plane_relation g ℚ), WeightedIrreducibilityBounds X ε → ε * ε = ε → εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε →
  ∃ k ≤ g, ∃ α ∈ symplecticGroup (Fin g) ℚ, WeightedIrreducibilityBounds ((X + 2) ^ c) α ∧
    α * ε = diagonal (fun i : power_series_order_ideal g => if k ≤ ((Sum.elim id id i : Fin g) : ℕ) then 1 else 0) * α
def number_field_matrix_bound_15 : Prop := ∀ g r, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 5 R₀ ∧
  ∀ (α : upper_half_plane_relation (g + r) ℚ) D, map_matrix_projector_formulas α → polynomial_ideal_point_set_condition D α → ∃ γ, laurent_series_compatible γ ∧ WeightedIrreducibilityBounds ((D + 2) ^ c) (exists_derivation_over_algebraic_extension γ.1 * α)
def number_field_matrix_descent : Prop := ∀ g r, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 7 R₀ ∧
  ∀ (α α' : upper_half_plane_relation (g + r) ℚ) (D : ℕ) (𝔲 : Sub r) (Y : ℝ) T T', map_matrix_projector_formulas α → map_matrix_projector_formulas α' → polynomial_ideal_point_set_condition D α →
  polynomial_ideal_point_set_condition D α' → OrthogonalMatrixSplitting 𝔲 → bounded_lift_relation 𝔲 Y T T' → bounded_lift_relation 𝔲 ((D + Y + 2) ^ c) (upper_half_plane_action α T) (upper_half_plane_action α' T')
def symmetric_matrix_trace_reduction : Prop := ∀ r, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 4 R₀ ∧
  ∀ (L : Sub r) (Y : ℕ), OrthogonalMatrixSplitting L → finite_index_span_condition L Y → ∃ (D : ℕ) (χ : Fin r → Fin r → IteratedIdealBounds r ℤ), 0 < D ∧
  D ≤ (Y + 2) ^ c ∧ (∀ i j, (χ i j).IsSymm ∧ χ i j = χ j i ∧ (∀ a b, |χ i j a b| ≤ (Y + 2) ^ c) ∧
    ∀ S ∈ L, ((χ i j).map (Int.cast : ℤ → ℚ) * S).trace = 0) ∧ ∀ (K : Type) [Field K] [CharZero K] (s : IteratedIdealBounds r K), s.IsSymm →
      (D : K) • s - (of fun i j => ((χ i j).map (Int.cast : ℤ → K) * s).trace) ∈ extend_matrix_subspace K L
def bounded_witt_subspace_presentation : Prop := ∀ g r, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 1 R₀ ∧
  ∀ τ ∈ exi_130 g, ∀ (B : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)) (Y : ℕ), finite_index_span_condition B Y →
  (∀ w ∈ B, complex_of_rooted_direction_system τ * exists_positive_trace_ratio w ∈ extend_matrix_subspace ℝ B) → ∃ D P, D ≤ (Y + 2) ^ c ∧ witt_matrix_condition τ D P ∧ ∀ w, w ∈ B ↔ ThetaLevelHypotheses D P w
def number_field_matrix_condition_39 : Prop := ∀ g r, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 11 R₀ ∧
  ∀ τ ∈ exi_130 g, ∀ D (P : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) ℤ), witt_matrix_condition τ D P →
  ∃ (γ : GermExpressionBound g) (𝔨 : Lie g) (B : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)), SiegelGeometry.SmallRangeSequence 𝔨 (arithmeticAction_1 γ.1 τ) ∧ (∀ a ∈ 𝔨, ∀ w ∈ B, a * w ∈ B) ∧
    finite_index_span_condition 𝔨.toSubmodule ((D + 2) ^ c) ∧ finite_index_span_condition B ((D + 2) ^ c) ∧ ∀ w : is_admissible_matrix.is_projective_tensor_power g r ℚ, exists_derivation_over_algebraic_extension γ.1 * w ∈ B ↔ ThetaLevelHypotheses D P w
def matrix_embedding_hypotheses : Prop := ∀ g r, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 12 R₀ ∧
  ∀ σ (T T' : WittCoordinateLift (g + r)) u (Y : ℕ) 𝔨 B L, ConjugateLiftConditions σ T T' u → bounded_lie_submodule_condition Y 𝔨 B L →
  is_admissible_matrix.SmallRangeSequence (mk true 𝔨 B L) T → ∃ β D h_loc_10035 B', map_matrix_projector_formulas β ∧ polynomial_ideal_point_set_condition D β ∧ D ≤ (Y + 2) ^ c ∧ bounded_lie_submodule_condition ((Y + 2) ^ c) h_loc_10035 B' L ∧
    is_admissible_matrix.SmallRangeSequence (mk true h_loc_10035 B' L) (upper_half_plane_action β T')
def number_field_realization_condition : Prop := ∀ g r, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 2 R₀ ∧
  ∀ X : ℝ, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, witt_coordinate_bound_3 X T → ∃ (g₀ g₁ Y : ℕ) (h : g = g₀ + g₁), 0 < g₁ ∧
  (Y : ℝ) ≤ (X + 2) ^ c ∧ period_block_height_condition Y (h ▸ T : WittCoordinateLift ((g₀ + g₁) + r))
def matrix_field_compatibility : Prop := ∀ g, ∀ M, PointedDifferentialAlgebra.PairedRepresentationBounds g M → ∀ r (T : WittCoordinateLift (g + r)) k σ, CoordinateComplexityBounds M T k → complex_span_of_rational_vectors.ThetaLevelHypotheses k σ → ∃ u, ConjugateLiftConditions σ T T u
def upper_half_plane_action_complexity_bounds : Prop := ∀ g, ∀ M, PointedDifferentialAlgebra.PairedRepresentationBounds g M → ∀ r, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 3 R₀ ∧
  ∀ (T : WittCoordinateLift (g + r)) k α D, CoordinateComplexityBounds M T k → map_matrix_projector_formulas α → polynomial_ideal_point_set_condition D α → ∃ k', k ≤ k' ∧
  Module.finrank ℚ k' ≤ Module.finrank ℚ k * (D + 2) ^ c ∧ CoordinateComplexityBounds M (upper_half_plane_action α T) k' ∧
    complex_vector_height (co M (upper_half_plane_action α T)) ≤ (D + 2) ^ c * (complex_vector_height (co M T) + 1)
def matrix_integrality_hypotheses : Prop := ∀ g₁, ∀ M, PointedDifferentialAlgebra.PairedRepresentationBounds g₁ M → ∀ g₀ r, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g₀ ≤ R₀ → g₁ ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 5 R₀ ∧
  ∀ T₀ ∈ theta_coordinate_value_pow_four_transform g₀ r, ∀ T₁ ∈ theta_coordinate_value_pow_four_transform g₁ r, ∀ k (Y : ℕ) 𝔨 B L,
  CoordinateComplexityBounds M (derivative_transformed_section T₀ T₁) k → bounded_lie_submodule_condition Y 𝔨 B L → SiegelGeometry.SmallRangeSequence 𝔨 (local_component_lifting T₁) → elliptic_quotient_parameter T₁ ∈ extend_matrix_subspace ℝ B → ∃ (S : WittCoordinateLift r) (k' : Equ_100), S.IsSymm ∧
    is_semisimple_ad_of_commuting T₁ - S ∈ extend_matrix_subspace ℂ L ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (Y + 2) ^ c ∧ CoordinateComplexityBounds M (T₀ + idempotent_glue_mul g₀ S) k' ∧
    complex_vector_height (co M (T₀ + idempotent_glue_mul g₀ S)) ≤ (Y + 2) ^ c * (complex_vector_height (co M (derivative_transformed_section T₀ T₁)) + 1)
end is_admissible_matrix.PointedDifferentialAlgebra
end
section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex SiegelGeometry NumberField Filter Topology
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1 finite_place_sum ClosedProjectiveEmbedding)
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le exists_combined_theta_data weighted_product_bound not_mem_of_residue_relations finite_witness_condition Isr_100 has_normalized_inverse_data Pol_100 complexify_polynomial_1 rename_option_variables bounded_weighted_family_estimate bounded_orbit_condition PolynomialIdentityWitness difference_eq_sum_self_pairings complex_coordinate_bound IsFractionFieldImage exists_residue_specialization exi_101 Inv_100 GeneratedSublattice eval_valuation_subring_compatibility complex_neighborhood_condition rational_growth_condition valuation_neighborhood_condition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}
def polynomial_lift_relation_bound : Prop := ∀ g, ∀ M, (∀ a ≤ g, PointedDifferentialAlgebra.PairedRepresentationBounds a M) → ∀ r, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 14 R₀ ∧
  ∀ (X : ℝ) (T : WittCoordinateLift (g + r)) (k : Equ_100) [NumberField k] y, 2 ≤ X →
  TorusCoordinateRealization M T k y → witt_coordinate_bound_3 X T → ∃ g₀ < g, ∃ (T₀ : WittCoordinateLift (g₀ + r)) (admissible_subobject : Sub r) (k₀ : Equ_100) (_ : NumberField k₀) (y₀ : _ → k₀), k ≤ k₀ ∧
    (Module.finrank ℚ k₀ : ℝ) ≤ X ^ c * Module.finrank ℚ k ∧ TorusCoordinateRealization M T₀ k₀ y₀ ∧ ht y₀ ≤ X ^ c * (ht y + 1) ∧ OrthogonalMatrixSplitting admissible_subobject ∧
    ∀ (σ : ℂ ≃+* ℂ) T' h_loc_7208 𝔲 (Y : ℝ), OrthogonalMatrixSplitting 𝔲 → σ (galois_equivariant_correspondence_growth.dou_100 M) = galois_equivariant_correspondence_growth.dou_100 M → F.FilteredMatrixExpansion (theta_coordinate_value_pow_four_transform g r) (is_admissible_matrix.co M) σ T T' →
      F.FilteredMatrixExpansion (theta_coordinate_value_pow_four_transform g₀ r) (is_admissible_matrix.co M) σ T₀ h_loc_7208 → bounded_lift_relation (𝔲 ⊔ admissible_subobject) Y h_loc_7208 T₀ → bounded_lift_relation 𝔲 ((X + Y) ^ c) T' T
end is_admissible_matrix.galois_equivariant_correspondence_growth
end
