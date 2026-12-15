import P.ExplicitNumberFieldMatrixBound_M83392
import P.ProductCoordinateBound_M66674
import P.PolynomialMatrixBoundReduction_M25683
import P.QuadraticFormConsCompleteSquare_M21784
import P.ExistsUniformDiagonalLowerBound_M98266
import P.MatrixPolynomialIdentity_M94370
import P.TowerExponentTranslation_M95738
import P.SiegelTransformOne_M93854
import P.ThetaCharacteristicExpansion_M16133
import P.ContinuousPolynomialOfGenusBound_M46274
import P.PolynomialDimensionBoundPos_M05114
import P.EvalSmulOfHomogeneousTernary_M65570
import P.DedekindCoordinateSpec_M80734
import P.PolynomialCoordinateDegreeBound_M67722
import P.DedekindExtensionConditionHolds_M58321
import P.ComplexMatrixResult_M95735
import P.ComputableUniformBounds_M02318
import P.FiniteMatrixRelationConditionHolds_M85905
import P.ArithmeticConditionsJoint_M75396
import P.ArithmeticBoundOfEven_M76969
import P.PolynomialBoundOfFourDvdLevel_M75872
import P.NumberFieldExtensionCriterion_M59188
import P.GeometricDifferentialConditionHolds_M73892

namespace w_arith.AbelianHeights_1

open RealPolynomialCoordinates

theorem factorial_embedding_bound :
    real_growth_condition (fun g => 4 * NumberFieldEmbeddings_1.matrix_dimension_bound_1 g) NumberFieldEmbeddings_1.ran_100
      (fun g _ => 1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g) := by
  intro g
  refine ⟨by unfold NumberFieldEmbeddings_1.matrix_dimension_bound_1; positivity, fun M hM hd => ?_⟩
  have hL : NumberFieldEmbeddings_1.matrix_dimension_bound_1 g ≤ M := Nat.le_of_dvd hM ((dvd_mul_left _ _).trans hd)
  have h₄ : 4 ∣ M := (dvd_mul_right _ _).trans hd
  have h₂ : Even M := even_iff_two_dvd.2 (.trans (by decide) h₄)
  exact ⟨by positivity, NumberFieldEmbeddings_1.even_level_matrix_estimate hL h₂,
    NumberFieldEmbeddings_1.polynomial_bound_of_four_dvd_level hM h₄, NumberFieldEmbeddings_1.arithmetic_bound_of_even hM h₂⟩

theorem polynomial_condition_of_dimension_dvd (g : ℕ) :
    0 < NumberFieldEmbeddings_1.polynomial_dimension_bound g ∧ ∀ M : ℕ, 0 < M → NumberFieldEmbeddings_1.polynomial_dimension_bound g ∣ M →
      genus_measure_bound g M :=
  ⟨polynomial_dimension_bound_pos g, fun _ hM hd _ hτ L _ _ i y hy hζ =>
    (embedded_theta_coordinate_bound hM hd hτ L i y hy hζ).ge⟩

theorem genus_bound_condition : continuous_polynomial_bound_1 genus_real_bound :=
  continuous_polynomial_of_genus_bound matrix_polynomial_criterion_2 matrix_polynomial_estimate_1
    matrix_polynomial_identity

theorem uniform_parameter_reduction {k : ℕ → ℕ} (hk : degree_growth_condition_4 k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : polynomial_bound_condition_6 m) {B : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → exists_nonzero_period_frame_value g (genus_real_bound g) M)
    {endomorphism_condition : ℕ → ℕ} (polynomial_height_condition_holds_8 : ∀ g, 0 < endomorphism_condition g ∧ uniform_coordinate_condition_1 g 2 (endomorphism_condition g))
    {parity_subring : ℕ → ℕ} (hKs : ∀ g, 0 < parity_subring g ∧ coordinate_bound_condition g (parity_subring g))
    {h_le_3440 : ℕ → ℕ} {IsRelativeDerivation_1 : ℕ → ℕ → ℕ} (h_loc_4113 : uniform_length_degree_bounds h_le_3440 IsRelativeDerivation_1) :
    scale_growth_condition_1 (composite_parameter_bound k m twice_clamped_degree_threshold B
      (fun g => polynomial_cutoff g (genus_real_bound g)) endomorphism_condition parity_subring NumberFieldEmbeddings_1.polynomial_dimension_bound h_le_3440) IsRelativeDerivation_1 :=
  polynomial_matrix_bound_reduction NumberFieldEmbeddings_1.arithmetic_conditions_joint.2.2.1 NumberFieldEmbeddings_1.arithmetic_conditions_joint.2.2.2.2.2.1
    NumberFieldEmbeddings_1.arithmetic_conditions_joint.2.2.2.2.1 CoordinateMap.differentiability_holds
    CoordinateMap.linear_independence_condition_holds hk hm
    (matrix_condition_of_real_coordinates matrix_polynomial_criterion_2 matrix_polynomial_estimate_1
      matrix_polynomial_identity real_polynomial_coordinates
      matrix_polynomial_construction)
    genus_bound_condition hB
    (fun g _ hM => real_polynomial_coordinate_property g (genus_real_bound g) (genus_bound_condition g).1 _ hM)
    polynomial_height_condition_holds_8 hKs polynomial_condition_of_dimension_dvd h_loc_4113


noncomputable def combined_growth_bound_2 (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (B endomorphism_condition parity_subring h_le_3440 : ℕ → ℕ) (g : ℕ) : ℕ :=
  composite_parameter_bound k m twice_clamped_degree_threshold B
      (fun g => polynomial_cutoff g (genus_real_bound g)) endomorphism_condition parity_subring NumberFieldEmbeddings_1.polynomial_dimension_bound h_le_3440 g *
    (4 * NumberFieldEmbeddings_1.matrix_dimension_bound_1 g) * NumberFieldEmbeddings_1.polynomial_dimension_bound g

noncomputable def dimension_constant (g _M : ℕ) : ℝ := 1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g

theorem arithmetic_reduction_of_endomorphism {k : ℕ → ℕ} (hk : degree_growth_condition_4 k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : polynomial_bound_condition_6 m) {B : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → exists_nonzero_period_frame_value g (genus_real_bound g) M)
    {endomorphism_condition : ℕ → ℕ} (polynomial_height_condition_holds_8 : ∀ g, 0 < endomorphism_condition g ∧ uniform_coordinate_condition_1 g 2 (endomorphism_condition g))
    {parity_subring : ℕ → ℕ} (hKs : ∀ g, 0 < parity_subring g ∧ coordinate_bound_condition g (parity_subring g))
    {h_le_3440 : ℕ → ℕ} {IsRelativeDerivation_1 : ℕ → ℕ → ℕ} (h_loc_4113 : uniform_length_degree_bounds h_le_3440 IsRelativeDerivation_1) :
    uniform_polynomial_bound_condition
        (fun g n => w_arith.NatBounds.FiniteEnumeration_12.binary_growth_function g n *
          (combined_growth_bound_2 k m B endomorphism_condition parity_subring h_le_3440 g * combined_growth_bound_2 k m B endomorphism_condition parity_subring h_le_3440 g))
        (fun g n M d => w_arith.NatBounds.FiniteEnumeration_12.recursive_parameter_bound g n M d +
          ⌈auxiliary_size_bound_1 IsRelativeDerivation_1 NumberFieldEmbeddings_1.ran_100 dimension_constant g M d⌉₊) ∧
      number_field_differential_condition_1 :=
  ⟨arithmetic_logarithmic_bound w_arith.NatBounds.FiniteEnumeration_12.explicit_number_field_matrix_bound
    (product_coordinate_bound (uniform_parameter_reduction hk hm hB polynomial_height_condition_holds_8 hKs h_loc_4113)
      factorial_embedding_bound (R := NumberFieldEmbeddings_1.polynomial_dimension_bound) polynomial_dimension_bound_pos
      fun _ _ hM hd => polynomial_bound_of_dimension_dvd hM hd),
    number_field_differential_condition_holds⟩

theorem arithmetic_atlas_of_endomorphism {k : ℕ → ℕ} (hk : degree_growth_condition_4 k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : polynomial_bound_condition_6 m) {B : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → exists_nonzero_period_frame_value g (genus_real_bound g) M)
    {endomorphism_condition : ℕ → ℕ} (polynomial_height_condition_holds_8 : ∀ g, 0 < endomorphism_condition g ∧ uniform_coordinate_condition_1 g 2 (endomorphism_condition g))
    {parity_subring : ℕ → ℕ} (hKs : ∀ g, 0 < parity_subring g ∧ coordinate_bound_condition g (parity_subring g))
    {h_le_3440 : ℕ → ℕ} {IsRelativeDerivation_1 : ℕ → ℕ → ℕ} (h_loc_4113 : uniform_length_degree_bounds h_le_3440 IsRelativeDerivation_1) :
    uniform_complexity_condition_1 (dedekind_degree_bound_of_functions
      (fun g n => w_arith.NatBounds.FiniteEnumeration_12.binary_growth_function g n *
        ((composite_parameter_bound k m twice_clamped_degree_threshold B
            (fun g => polynomial_cutoff g (genus_real_bound g)) endomorphism_condition parity_subring NumberFieldEmbeddings_1.polynomial_dimension_bound h_le_3440 g *
            (4 * NumberFieldEmbeddings_1.matrix_dimension_bound_1 g) * NumberFieldEmbeddings_1.polynomial_dimension_bound g) *
          (composite_parameter_bound k m twice_clamped_degree_threshold B
            (fun g => polynomial_cutoff g (genus_real_bound g)) endomorphism_condition parity_subring NumberFieldEmbeddings_1.polynomial_dimension_bound h_le_3440 g *
            (4 * NumberFieldEmbeddings_1.matrix_dimension_bound_1 g) * NumberFieldEmbeddings_1.polynomial_dimension_bound g)))
      (fun g n M d => w_arith.NatBounds.FiniteEnumeration_12.recursive_parameter_bound g n M d +
        ⌈auxiliary_size_bound_1 IsRelativeDerivation_1 NumberFieldEmbeddings_1.ran_100 dimension_constant g M d⌉₊)
      auxiliary_number_field_degree_bound arithmetic_degree_constant) :=
  height_transfer_of_arithmetic_bounds w_arith.NatBounds.FiniteEnumeration_12.explicit_number_field_matrix_bound
    (uniform_parameter_reduction hk hm hB polynomial_height_condition_holds_8 hKs h_loc_4113) factorial_embedding_bound polynomial_dimension_bound_pos
    (fun _ _ hM hd => polynomial_bound_of_dimension_dvd hM hd) NumberFieldEmbeddings_1.dedekind_coordinate_spec
    NumberFieldEmbeddings_1.number_field_extension_criterion NumberFieldEmbeddings_1.number_field_intermediate_property_1 NumberFieldEmbeddings_1.geometric_differential_condition_holds
    dedekind_extension_condition_holds_12 dedekind_ring_condition_holds

theorem height_one_bound_of_enumeration :
    uniform_height_bound_condition (fun g n => 8 * w_arith.NatBounds.FiniteEnumeration_12.binary_growth_function (8 * g) n)
      (fun g M d => IdealMatrices.number_field_degree_bound (g + M + d))
      (valuation_pullback_constant w_arith.NatBounds.FiniteEnumeration_12.recursive_parameter_bound
        (fun g M d => IdealMatrices.number_field_degree_bound (g + M + d)) fun D _ => ideal_degree_constant D) :=
  height_one_bound_of_reduction w_arith.NatBounds.FiniteEnumeration_12.explicit_number_field_matrix_bound
    NumberFieldEmbeddings_1.polynomial_coordinate_degree_bound

theorem exists_period_shift_of_theta_data_equivalent : finite_matrix_condition_6 :=
  finite_matrix_relation_condition_holds NumberFieldEmbeddings_1.arithmetic_conditions_joint.2.2.2.2.2.1 CoordinateMap.differentiability_holds

theorem enumeration_polynomial_bound {k : ℕ → ℕ} (hk : degree_growth_condition_4 k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : polynomial_bound_condition_6 m)
    {h_le_3440 : ℕ → ℕ} {IsRelativeDerivation_1 : ℕ → ℕ → ℕ} (h_loc_4113 : uniform_length_degree_bounds h_le_3440 IsRelativeDerivation_1) :
    uniform_polynomial_bound_condition
        (fun g n => w_arith.NatBounds.FiniteEnumeration_12.binary_growth_function g n *
          (combined_growth_bound_2 k m complex_matrix_dimension (fun _ => 4) (fun _ => 12) h_le_3440 g *
            combined_growth_bound_2 k m complex_matrix_dimension (fun _ => 4) (fun _ => 12) h_le_3440 g))
        (fun g n M d => w_arith.NatBounds.FiniteEnumeration_12.recursive_parameter_bound g n M d +
          ⌈auxiliary_size_bound_1 IsRelativeDerivation_1 NumberFieldEmbeddings_1.ran_100 dimension_constant g M d⌉₊) ∧
      number_field_differential_condition_1 :=
  arithmetic_reduction_of_endomorphism hk hm (B := complex_matrix_dimension) complex_matrix_result
    coordinate_condition_four
    (matrix_group_condition_twelve exists_period_shift_of_theta_data_equivalent CoordinateMap.differentiability_holds) h_loc_4113

theorem enumeration_real_bound {k : ℕ → ℕ} (hk : degree_growth_condition_4 k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : polynomial_bound_condition_6 m)
    {h_le_3440 : ℕ → ℕ} {IsRelativeDerivation_1 : ℕ → ℕ → ℕ} (h_loc_4113 : uniform_length_degree_bounds h_le_3440 IsRelativeDerivation_1) :
    uniform_complexity_condition_1 (dedekind_degree_bound_of_functions
      (fun g n => w_arith.NatBounds.FiniteEnumeration_12.binary_growth_function g n *
        ((composite_parameter_bound k m twice_clamped_degree_threshold complex_matrix_dimension
            (fun g => polynomial_cutoff g (genus_real_bound g)) (fun _ => 4) (fun _ => 12)
            NumberFieldEmbeddings_1.polynomial_dimension_bound h_le_3440 g *
            (4 * NumberFieldEmbeddings_1.matrix_dimension_bound_1 g) * NumberFieldEmbeddings_1.polynomial_dimension_bound g) *
          (composite_parameter_bound k m twice_clamped_degree_threshold complex_matrix_dimension
            (fun g => polynomial_cutoff g (genus_real_bound g)) (fun _ => 4) (fun _ => 12)
            NumberFieldEmbeddings_1.polynomial_dimension_bound h_le_3440 g *
            (4 * NumberFieldEmbeddings_1.matrix_dimension_bound_1 g) * NumberFieldEmbeddings_1.polynomial_dimension_bound g)))
      (fun g n M d => w_arith.NatBounds.FiniteEnumeration_12.recursive_parameter_bound g n M d +
        ⌈auxiliary_size_bound_1 IsRelativeDerivation_1 NumberFieldEmbeddings_1.ran_100 dimension_constant g M d⌉₊)
      auxiliary_number_field_degree_bound arithmetic_degree_constant) :=
  arithmetic_atlas_of_endomorphism hk hm (B := complex_matrix_dimension)
    complex_matrix_result coordinate_condition_four
    (matrix_group_condition_twelve exists_period_shift_of_theta_data_equivalent CoordinateMap.differentiability_holds) h_loc_4113

theorem polynomial_bound_of_enumeration :
    uniform_polynomial_bound_condition
        (fun g n => w_arith.NatBounds.FiniteEnumeration_12.binary_growth_function g n *
          (combined_growth_bound_2 NumberFieldEmbeddings_1.core_dimension_bound NumberFieldEmbeddings_1.core_dimension_bound_1 complex_matrix_dimension
              (fun _ => 4) (fun _ => 12) NumberFieldEmbeddings_1.genus_bound_3 g *
            combined_growth_bound_2 NumberFieldEmbeddings_1.core_dimension_bound NumberFieldEmbeddings_1.core_dimension_bound_1 complex_matrix_dimension
              (fun _ => 4) (fun _ => 12) NumberFieldEmbeddings_1.genus_bound_3 g))
        (fun g n M d => w_arith.NatBounds.FiniteEnumeration_12.recursive_parameter_bound g n M d +
          ⌈auxiliary_size_bound_1 NumberFieldEmbeddings_1.core_height_bound NumberFieldEmbeddings_1.ran_100
            dimension_constant g M d⌉₊) ∧
      number_field_differential_condition_1 :=
  enumeration_polynomial_bound NumberFieldEmbeddings_1.computable_uniform_bounds.1.1 NumberFieldEmbeddings_1.computable_uniform_bounds.1.2.1
    NumberFieldEmbeddings_1.computable_uniform_bounds.1.2.2

theorem real_bound_of_enumeration :
    uniform_complexity_condition_1 (dedekind_degree_bound_of_functions
      (fun g n => w_arith.NatBounds.FiniteEnumeration_12.binary_growth_function g n *
        ((composite_parameter_bound NumberFieldEmbeddings_1.core_dimension_bound NumberFieldEmbeddings_1.core_dimension_bound_1
            twice_clamped_degree_threshold complex_matrix_dimension
            (fun g => polynomial_cutoff g (genus_real_bound g)) (fun _ => 4) (fun _ => 12)
            NumberFieldEmbeddings_1.polynomial_dimension_bound NumberFieldEmbeddings_1.genus_bound_3 g *
            (4 * NumberFieldEmbeddings_1.matrix_dimension_bound_1 g) * NumberFieldEmbeddings_1.polynomial_dimension_bound g) *
          (composite_parameter_bound NumberFieldEmbeddings_1.core_dimension_bound NumberFieldEmbeddings_1.core_dimension_bound_1
            twice_clamped_degree_threshold complex_matrix_dimension
            (fun g => polynomial_cutoff g (genus_real_bound g)) (fun _ => 4) (fun _ => 12)
            NumberFieldEmbeddings_1.polynomial_dimension_bound NumberFieldEmbeddings_1.genus_bound_3 g *
            (4 * NumberFieldEmbeddings_1.matrix_dimension_bound_1 g) * NumberFieldEmbeddings_1.polynomial_dimension_bound g)))
      (fun g n M d => w_arith.NatBounds.FiniteEnumeration_12.recursive_parameter_bound g n M d +
        ⌈auxiliary_size_bound_1 NumberFieldEmbeddings_1.core_height_bound NumberFieldEmbeddings_1.ran_100
          dimension_constant g M d⌉₊)
      auxiliary_number_field_degree_bound arithmetic_degree_constant) :=
  enumeration_real_bound NumberFieldEmbeddings_1.computable_uniform_bounds.1.1 NumberFieldEmbeddings_1.computable_uniform_bounds.1.2.1
    NumberFieldEmbeddings_1.computable_uniform_bounds.1.2.2

end w_arith.AbelianHeights_1

