import P.ExistsBoundedRationalWitness_M26497
import P.PowerSeriesEvaluationCondition_M24435
import P.AnalyticAtOfLocalCondition_M64508
import P.WeightedIrreducibilityBounds_M22481
import P.InvariantSiegelFamily_M34855
import P.PolynomialBoundCondition_M68205
import P.IntermediateFieldSpecializationPrincip_M63826
import P.GermDerivationRealSpanCondition_M89277
import P.PolynomialEliminationCondition_M53675
import P.ActionAndInverseUniformBounds_M34976

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.H
open finite_scale_index finite_scale_index.H finite_scale_index.lie_matrix_subgroup NumberFieldPolynomials_5
variable (S : DerivationEmbeddingInvariance) (D : IsHypersurfacePresentation) (R : ℕ)
def Le (j : ℕ) (P : ℕ → Prop) : Prop := ∃ c ≤ A j R, P c

def reduction_witness_predicate := norm_sq_mul_pow_le_sum_of_squares fun h : local_valuation_condition_5 => h D
structure ReductionBounds : Prop where
  exi_138 : ContainsSpecialLinear_1 R
  sz : NumberFieldPolynomials_5.PolynomialExpressionBound D R
  frame_residual : ‖D.y₀‖ ≤ R
  co : ∀ y ∈ D.X, ‖D.co D.y₀ y‖ ≤ R
  us : ∃ c ≤ R, reduction_witness_predicate D c
def finite_index_type := norm_sq_mul_pow_le_sum_of_squares fun h : analytic_differential_hypothesis_2 => h D
def polynomial_relation_witness_predicate := norm_sq_mul_pow_le_sum_of_squares fun h : polynomial_relation_condition_16 => h D
def finite_index_family_5 (n : ℕ) := norm_sq_mul_pow_le_sum_of_squares fun h : prime_power_residue_ring => h n
def hypersurface_chart := norm_sq_mul_pow_le_sum_of_squares fun h : analytic_local_constraints => h D
def finite_family_index_1 := norm_sq_mul_pow_le_sum_of_squares fun h : number_field_polynomial_height_condition_6 => h D
def finite_index_family := norm_sq_mul_pow_le_sum_of_squares fun h : lie_matrix_subgroup.analytic_matrix_condition_17 => h D
def finite_index_family_15 (c₀ : ℕ) := norm_sq_mul_pow_le_sum_of_squares fun h : uniform_transform_bound_3 => h D c₀
def bounded_index_family (c₀ : ℕ) (d : Type) [Fintype d] := norm_sq_mul_pow_le_sum_of_squares fun h : intermediate_field_polynomial_condition_15 => h D c₀ d
def extend_with_witnesses : Prop := ∀ D R c₀, ReductionBounds D R → c₀ ≤ R → Le R 120 (finite_index_type D) ∧ Le R 120 (polynomial_relation_witness_predicate D) ∧ Le R 120 (finite_index_family_5 D.n) ∧ Le R 120 (hypersurface_chart D) ∧
  Le R 120 (finite_family_index_1 D) ∧ Le R 120 (finite_index_family D) ∧ Le R 120 (finite_index_family_15 D c₀)
def finite_index_condition_17 : Prop := N.analytic_matrix_condition_17 → N.zilber_pink_height_bound_13 → F.CanonicalHeights_1 → F.lie_trace_nondegeneracy → F.polynomial_continuity_condition_17 → F.lie_normalizer_reduction_2 → SiegelGeometry.weighted_degree_sequence_condition.aeval_congruence_differentiability_condition → SiegelGeometry.weighted_degree_sequence_condition.polynomial_model_condition → extend_with_witnesses
def nat_function_growth_condition_3 : Prop := ∀ D R c₀ (d : Type) [Fintype d], ReductionBounds D R → c₀ ≤ R → Le R 200 (bounded_index_family D c₀ d)
def polynomial_differentiability_condition_2 : Prop := holds_after_finite_extension.differential_extension_condition_2 → SiegelGeometry.weighted_degree_sequence_condition.two_point_test_equivalence_bound → SiegelGeometry.weighted_degree_sequence_condition.polynomial_elimination_condition_3 → SiegelGeometry.weighted_degree_sequence_condition.analytic_differentiability_condition_3 → even_theta_parameter_criterion → extend_with_witnesses → nat_function_growth_condition_3

section
variable {D} (C : D.LevelIndexedCoordinateFamily) (ζ : ℂ)
def graded_polynomial_family_specialization := norm_sq_mul_pow_le_sum_of_squares fun h : signed_level_action_growth_bounds => h D C
def finite_family_2 (m : ℕ) := norm_sq_mul_pow_le_sum_of_squares fun h : root_of_unity_condition C ζ m => h
def finite_family_condition_2 : Prop := ∀ c₀, ∃ 𝓔, (∀ f ∈ 𝓔, SiegelGeometry.scalar_extension_condition_1.ClosedProjectiveEmbedding f R (2 ^ R)) ∧ norm_sq_mul_pow_le_sum_of_squares (fun h : finite_equations_for_tangent_minor_image ∧ complex_valuation_condition C ζ => h.1 D C ζ h.2 c₀) 𝓔
structure FiniteReductionBounds : Prop where
  derivation_eq_on_transcendence_basis : ReductionBounds D R
  dou_100 : complex_valuation_condition C ζ
  prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : analytic_descent_1.FiniteReductionBounds C ζ R
  scaled_det_eq_of_mem_span : ∃ b ≤ R, graded_polynomial_family_specialization C (b : ℕ)
  pairing_bound_of_geometric_decay : ∃ c ≤ R, PolynomialMethods.graded_analytic_condition C c
  eqn : finite_family_condition_2 R C ζ
def finite_pair_index_2 (m n : ℕ) := norm_sq_mul_pow_le_sum_of_squares fun h : CanonicalHeights_1 ∧ complex_valuation_condition C ζ ∧ H.graded_analytic_condition C => h.1 D C ζ h.2.1 m n h.2.2
def finite_cardinality_estimate (m₀ m c₁ : ℕ) := norm_sq_mul_pow_le_sum_of_squares fun h : polynomial_method_condition ∧ complex_valuation_condition C ζ ∧ H.graded_analytic_condition C ∧ root_of_unity_condition C ζ m₀ => h.1 D C ζ h.2.1 m₀ m c₁ h.2.2.1 h.2.2.2
def root_of_unity_condition : Prop := ∃ ζ, is_dependent_over_set R ζ ∧ complex_valuation_condition C ζ ∧ ∃ m ≤ R, ∃ c ≤ R, finite_family_2 C ζ m c
end
def theta_valuation_specialization := norm_sq_mul_pow_le_sum_of_squares fun h : even_theta_relations_valuation_condition S => h D
def valuation_level_without_equivariant_orbit := norm_sq_mul_pow_le_sum_of_squares fun h : theta_bounded_subalgebra_condition S => h D
def residue_specialization_mem_principle : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) ζ R m n, FiniteReductionBounds R C ζ → m ≤ R → n ≤ R → Le R 260 (finite_pair_index_2 C ζ m n)
def number_field_valuation_condition_169 : Prop := holds_after_finite_extension.differential_continuity_condition_36 → holds_after_finite_extension.UniformBounds_1 → SiegelGeometry.holds_for_admissible_forms.uniformized_torsion_subgroup → holds_after_finite_extension.weierstrass_arithmetic_condition_12 → holds_after_finite_extension.automorphic_period_and_dual_lattice_laws → holds_after_finite_extension.differential_extension_condition_2 → SiegelGeometry.scalar_extension_condition_1.scaled_corrections_mem_valuation_subring → SiegelGeometry.scalar_extension_condition_1.binary_cubic_covariant → SiegelGeometry.scalar_extension_condition_1.intermediate_field_matrix_condition_4 → MatrixSubmoduleGeometry.joint_observable_filtration → SiegelGeometry.weighted_degree_sequence_condition.intermediate_field_specialization_principle →
  SiegelGeometry.weighted_degree_sequence_condition.embedding_conjugacy_condition → SiegelGeometry.weighted_degree_sequence_condition.intermediate_field_valuation_bound_7 → number_field_valuation_hypothesis_7 → valuative_field_condition_2 → subfield_valuation_hypothesis → paired_orbit_test_and_nontriviality → intermediate_valuation_hypothesis_4 → SiegelGeometry.weighted_degree_sequence_condition.valuation_extension_neighborhood_hypothesis → SiegelGeometry.weighted_degree_sequence_condition.valued_intermediate_field_condition_1 → SiegelGeometry.weighted_degree_sequence_condition.neighborhood_valuation_extension_condition → SiegelGeometry.weighted_degree_sequence_condition.group_image_intersection_density_bound → SiegelGeometry.weighted_degree_sequence_condition.density_bound_on_disjoint_union → nat_function_growth_condition_3 → residue_specialization_mem_principle
def number_field_valuation_condition_22 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) ζ R m₀ m c₁, FiniteReductionBounds R C ζ → m₀ ≤ R → m ≤ R → c₁ ≤ R → (∃ c ≤ R, finite_family_2 C ζ m₀ c) →
  Le R 320 (finite_cardinality_estimate C ζ m₀ m c₁)
def number_field_valuation_condition_20 : Prop := SiegelGeometry.scalar_extension_condition_1.integer_witness_or_projective_image → SiegelGeometry.scalar_extension_condition_1.polynomial_bound_condition_4 → SiegelGeometry.scalar_extension_condition_1.binary_polynomial_valuation_condition → SiegelGeometry.weighted_degree_sequence_condition.intermediate_field_specialization_principle → SiegelGeometry.weighted_degree_sequence_condition.tripotent_valuation_extension_condition → SiegelGeometry.weighted_degree_sequence_condition.prime_field_principle → SiegelGeometry.weighted_degree_sequence_condition.number_field_valuation_hypothesis_10 → local_number_field_condition_1 → valuation_extension_condition_9 → SiegelGeometry.F.zilber_pink_height_bound_13 →
  residue_specialization_mem_principle → number_field_valuation_condition_22
def square_corner_number_field_condition : Prop := ∀ (S : DerivationEmbeddingInvariance) D ζ R m₀, FiniteReductionBounds R (S.C D) ζ → graded_family_valuation_condition (S.C D) → m₀ ≤ R → (∃ c ≤ R, finite_family_2 (S.C D) ζ m₀ c) → Le R 360 (valuation_level_without_equivariant_orbit S D)
def theta_valuation_of_lie_and_matrix_hypotheses : Prop := F.lie_trace_nondegeneracy → SiegelGeometry.weighted_degree_sequence_condition.number_field_valuation_property → number_field_valuation_condition_22 → analytic_descent_1.coordinate_neighborhood true → analytic_descent_1.coordinate_neighborhood false → square_corner_number_field_condition
def even_theta_relation_condition_2 : Prop := ∀ (S : DerivationEmbeddingInvariance) D R, ContainsSpecialLinear_1 R → (∃ c ≤ R, theta_valuation_specialization S D c) → (∃ c ≤ R, valuation_level_without_equivariant_orbit S D c) → theta_frame_condition_2 (S.C D) (A 9 R)
def bounded_dependent_valuation_witness : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) R, ContainsSpecialLinear_1 R → C.r 3 + 2 ≤ R → analytic_descent_1.valuation_bound_at_scale C R → root_of_unity_condition R C →
  ∃ ζ, is_dependent_over_set (A 20 R) ζ ∧ complex_valuation_condition C ζ ∧ finite_family_condition_2 (A 20 R) C ζ ∧ ∃ m ≤ R, ∃ c ≤ R, finite_family_2 C ζ m c

structure GeneratedFunctionAlgebra : Prop where
  derivation_eq_on_transcendence_basis : ReductionBounds D R
  r : (S.C D).r 3 + 2 ≤ R
  cl : analytic_descent_1.valuation_bound_at_scale (S.C D) R
  scaled_det_eq_of_mem_span : ∃ b ≤ R, graded_polynomial_family_specialization (S.C D) (b : ℕ)
  pairing_bound_of_geometric_decay : ∃ c ≤ R, PolynomialMethods.graded_analytic_condition (S.C D) c
  sz : ∃ c ≤ R, theta_valuation_specialization S D c
  cont_diff_at_smul_fderiv_apply : root_of_unity_condition R (S.C D)
def exponential_parameter_transfer : Prop := ∀ S D R, GeneratedFunctionAlgebra S D R → theta_frame_condition_2 (S.C D) (A 400 R)
def weighted_degree_of_theta_and_valuation_data : Prop := (∀ (S : DerivationEmbeddingInvariance) D, graded_family_valuation_condition (S.C D)) → bounded_dependent_valuation_witness → square_corner_number_field_condition → even_theta_relation_condition_2 → exponential_parameter_transfer
end PolynomialMethods.H
