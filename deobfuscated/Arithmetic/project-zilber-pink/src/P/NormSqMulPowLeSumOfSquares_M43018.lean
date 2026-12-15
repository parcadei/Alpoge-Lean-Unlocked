import P.DerivationFinsetProd_M31363
import P.ExistsAlgClosedValuationExtension_M22063
import P.NormSqMulPowLeSumOfSquares_M85531
import P.EventualLinearChangeHeightCriterion_M46262

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.NumberFieldPolynomials_5
open finite_scale_index integral_polynomial_hypothesis
open finite_scale_index.Top (is_admissible_form hypersurface_root_condition)
open polynomial_differentiation_condition_1 (has_valuation_pullback_bounds)
def norm_sq_mul_pow_le_sum_of_squares {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def norm_bound_high_imaginary {X : Prop} {α β : Type} {P : α → β → Prop} (_ : X → ∃ a b, P a b) := P
def norm_mul_pow_le_of_norm_le {X : Prop} {α β γ : Type} {P : α → β → γ → Prop} (_ : X → ∃ a b c, P a b c) := P
variable (S : DerivationEmbeddingInvariance) (D D' : IsHypersurfacePresentation) (U₀ : RootCorootAxioms D.n) (h_arg_12012 : RootCorootAxioms D'.n) (n f R : ℕ)

def finite_index_family := norm_sq_mul_pow_le_sum_of_squares fun h : E.analytic_matrix_condition_17 => h
def prime_index_family_4 := norm_sq_mul_pow_le_sum_of_squares fun h : SiegelGeometry.weighted_degree_sequence_condition.scalar_extension_hypothesis => h
def finite_prime_data_2 := norm_sq_mul_pow_le_sum_of_squares fun h => indexed_polynomial_row.AlgebraicFunctions.exists_separating_polynomial_data h n
def matrix_norm_mul_pow_sum_bound : Prop := ∀ n (ε : transform_compatible n ℂ), norm_sq_mul_pow_le_sum_of_squares (fun h => B.exists_polynomial_matrix_complexity_bound h ε) (2 * n ^ 2)
def finite_prime_family := norm_bound_high_imaginary fun h : indexed_polynomial_row.number_field_valuation_property S ∧ is_admissible_form D => h.1 D h.2
def finite_family_2 := norm_sq_mul_pow_le_sum_of_squares fun h : fib_100.stabilizer_lift_compatibility => h D
def complex_height_condition (r₀ : ℕ) [Fact r₀.Prime] := norm_mul_pow_le_of_norm_le fun h : IntegralValuations_3.theta_presentation_condition S ∧ is_admissible_form D ∧ 2 < r₀ => h.1 D h.2.1 r₀ h.2.2
def prime_parameter_1 (r₀ : ℕ) [Fact r₀.Prime] := norm_bound_high_imaginary fun h : RankedValueSpace.theta_presentation_condition_1 S ∧ number_field_extension_condition_17 ∧ is_admissible_form D ∧ Lie.Isn_100 D.L ∧ 2 < r₀ => h.1 h.2.1 D h.2.2.1 h.2.2.2.1 r₀ h.2.2.2.2
def quadratic_metric_entry_bound (C : ℕ) : Prop := ∀ x ∈ D.X, ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∀ U N, D.lie_subspace_compatible U (arithmeticAction_1 γ x) → D.subalgebra_compatibility U N →
  ∃ v, D.HomogeneousMetricData U N v ∧ ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ)
def PolynomialExpressionBound : Prop := D.n ≤ R ∧ ∀ i j k, (D.L.c i j k).natAbs ≤ R
def coordinate_set_bound : Prop := ContainsSpecialLinear_1 R ∧ (∃ c ≤ R, finite_index_family c) ∧ ∃ c ≤ R, prime_index_family_4 c
structure GeneratedFunctionAlgebra : Prop where
  complexity_select_option : hypersurface_root_condition D U₀
  sz : PolynomialExpressionBound D R
  dyadic_quadratic_valuation_bound : (S.C D).r 3 ≤ R ∧ is_dependent_over_set R ((S.C D).ζ 3)
  exists_integral_tuple_nonvanishing : ∃ c ≤ R, ∃ n ≤ R, finite_prime_family S D c n
  transcendence_basis_specialization_step : ∃ r₀ ≤ R, ∃ _ : Fact r₀.Prime, 2 < r₀ ∧ (∀ y ∈ D.X, y ∈ derivation_residue_set U₀ → MatrixReduction.WeightedIrreducibilityBounds D r₀ y) ∧
    (∃ c, ∃ c' ≤ R, ∃ ζ, is_dependent_over_set R ζ ∧ complex_height_condition S D r₀ c c' ζ) ∧ (has_valuation_pullback_bounds D → ∃ c, ∃ c' ≤ R, prime_parameter_1 S D r₀ c c')
def finite_prime_condition_12 : Prop := has_valuation_pullback_bounds D ∧ (∃ c ≤ R, finite_family_2 D c) ∧ (∃ C ≤ R, quadratic_metric_entry_bound D C) ∧ ∃ c ≤ R, finite_prime_data_2 (1 + D.n + D.n) c

def finite_prime_family_2 := norm_sq_mul_pow_le_sum_of_squares fun h : E.intermediate_field_boundedness => h n
def prime_indexed_data (l : ℕ) [Fact l.Prime] := norm_sq_mul_pow_le_sum_of_squares fun h : E.padic_matrix_nonvanishing_on_coset => h n l
def prime_index_set_2 := norm_sq_mul_pow_le_sum_of_squares fun h : finitary_prime_condition.scalar_extension_hypothesis => h n
def finite_prime_data_1 := norm_sq_mul_pow_le_sum_of_squares fun h : E.subfield_descent_with_bounds S => h D
def analytic_number_field_condition_at := norm_sq_mul_pow_le_sum_of_squares fun h : E.analytic_number_field_condition_1 S => h D
def finite_prime_family_1 := norm_sq_mul_pow_le_sum_of_squares fun h : absolute_value_bound_statement => h
def prime_indexed_valuation_specialization (κ : Type) [Fintype κ] [DecidableEq κ] (l : ℕ) [Fact l.Prime] (d s : ℕ) := norm_sq_mul_pow_le_sum_of_squares fun h : kernel_generator_valuation_condition => h κ l d s
def prime_index_family := norm_sq_mul_pow_le_sum_of_squares fun h : kernel_generator_valuation_condition_1 S ∧ is_admissible_form D ∧ is_admissible_form D' => h.1 D D' h.2.1 h.2.2
def presentation_valuation_specialization := norm_sq_mul_pow_le_sum_of_squares fun h : integer_kernel_valuation_condition => h D
def finite_prime_data := norm_mul_pow_le_of_norm_le fun h : exists_exceptional_modulus_and_prime_power_bound S ∧ hypersurface_root_condition D U₀ => h.1 D U₀ h.2
def presentation_matrix_norm := norm_sq_mul_pow_le_sum_of_squares fun h : modular_matrix_condition_3 => h D
def prime_family_size := norm_sq_mul_pow_le_sum_of_squares fun h : product_locus_dimension_bound_1 => h D
def prime_index_cardinality := norm_bound_high_imaginary fun h : multivariate_polynomial_valuation_condition S ∧ hypersurface_root_condition D U₀ ∧ has_valuation_pullback_bounds D => h.1 D U₀ h.2.1 h.2.2
def finite_prime_parameters_1 := norm_sq_mul_pow_le_sum_of_squares fun h : AdmissibleHeightParameters => h n
def root_coroot_witness_predicate := norm_sq_mul_pow_le_sum_of_squares fun h : root_coroot_compatibility_3 => h D
def prime_index_family_2 := norm_sq_mul_pow_le_sum_of_squares fun h : period_lattice_pairing_1 => h D
def prime_cardinality_bound := norm_sq_mul_pow_le_sum_of_squares fun h : integral_polynomial_hypothesis.theta_locus_cardinality_criterion S => h D
def finite_prime_parameter := norm_sq_mul_pow_le_sum_of_squares fun h : integral_polynomial_hypothesis.scalar_extension_hypothesis S => h f D
def paired_analytic_differentiability := norm_sq_mul_pow_le_sum_of_squares fun h : analytic_differentiability_condition_38 S => h D' D

def algebraic_matroid_rank_union_adjoin := norm_sq_mul_pow_le_sum_of_squares fun h : indexed_polynomial_row.maximal_valuation_difference S ∧ hypersurface_root_condition D U₀ => h.1 D U₀ h.2
def finite_prime_parameters := norm_sq_mul_pow_le_sum_of_squares fun h : indexed_polynomial_row.intertwining_and_projection_identities S ∧ hypersurface_root_condition D U₀ ∧ has_valuation_pullback_bounds D ∧ hypersurface_root_condition D' h_arg_12012 => h.1 f D U₀ D' h_arg_12012 h.2.1 h.2.2.1 h.2.2.2
def polynomial_normalization_condition : Prop := ∀ D U₀ R, coordinate_set_bound R → GeneratedFunctionAlgebra S D U₀ R → ∃ c ≤ A 300 R, algebraic_matroid_rank_union_adjoin S D U₀ c
def prime_family_condition_9 : Prop := ∀ D D' U₀ h_arg_12012 f R, coordinate_set_bound R → GeneratedFunctionAlgebra S D U₀ R → finite_prime_condition_12 D R → GeneratedFunctionAlgebra S D' h_arg_12012 R → f ≤ R → ∃ c ≤ A 300 R, finite_prime_parameters S D D' U₀ h_arg_12012 f c
def finite_prime_condition_3 : Prop := F.CanonicalHeights_1 → F.lie_trace_nondegeneracy → F.lie_normalizer_reduction_2 → F.continuous_polynomial_condition_36 → valuation_reduction_principle → unlikely_intersection_height_bound → fib_100.stabilizer_lift_compatibility → IntegralValuations_3.valuation_conditions_comap_iff → SiegelGeometry.weighted_degree_sequence_condition.number_field_valuation_property → matrix_norm_mul_pow_sum_bound →
  ∀ S, indexed_polynomial_row.Ext S → indexed_polynomial_row.number_field_valuation_condition_65 S → indexed_polynomial_row.linearized_chart_valuation_condition → polynomial_normalization_condition S ∧ prime_family_condition_9 S
end PolynomialMethods.NumberFieldPolynomials_5
