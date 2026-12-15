import P.ArithmeticCompatibility_M34877
import P.IntermediateFieldSpecializationPrincip_M36625
import P.ExistsUniformIntegralSpanBound_M83926
import P.FermionicVacuumRelations_M45729

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra
open Matrix finite_scale_index ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation
open PolynomialMethods (ContainsSpecialLinear_1 GradedFractionGenerators FixedFieldGeneratorBounds mem_succ_of_bounded_iteration HeightGrowthBounds Ari_100)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 definable_coordinate_bounds ht field_height_constant DifferentialHeightData matrix_subspace_map_condition)
def field_height_constant_le_sum : Prop := ∀ (K k : Equ_100) [NumberField K] [NumberField k] (κ : Type) [Fintype κ] (ξ : κ → ℂ)
  (T : Finset (κ → ℂ)) (lam : (κ → ℂ) → ℝ), k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ) → ↑T = is_admissible_matrix.galois_equivariant_correspondence_growth.RationalAndLocalMatrixData K ξ \ {ξ} →
  (∀ coordinate_values ∈ T, ∀ (k' : Equ_100) [NumberField k'], k ≤ k' → (∀ i, coordinate_values i ∈ k') → DifferentialHeightData k' (matrix_subspace_map_condition ξ coordinate_values) (lam coordinate_values)) →
    field_height_constant k ≤ field_height_constant K + 2 * (Module.finrank ℚ k : ℝ) ^ 2 + ∑ coordinate_values ∈ T, lam coordinate_values
variable (F : ℕ → ℕ) (S : DerivationEmbeddingInvariance)
def number_field_valuation_comparison_1 : Prop := ∀ D M R, HeightGrowthBounds D R → Ari_100 M R → ∀ y ∈ D.X, ∀ (k : Equ_100) [NumberField k] (η : Fin ((S.C D).r M) × Fin ((S.C D).r M) → k),
  (S.C D).ζ 3 ∈ k → (S.C D).ζ M ∈ k → (∀ i, (η i : ℂ) = definable_coordinate_bounds ((S.C D).θ M y) i) →
  (∃ ξ, equivariant_coordinate_condition_1 (S.C D) y k ξ ∧ ht η ≤ F R * (ht ξ + 1)) ∧ ∀ y' ∈ D.X, ∀ O : ValuationSubring ℂ, O.valuation ((F R).factorial : ℂ) = 1 →
    matrix_subspace_map_condition (definable_coordinate_bounds ((S.C D).θ M y)) (definable_coordinate_bounds ((S.C D).θ M y')) O → matrix_subspace_map_condition (definable_coordinate_bounds ((S.C D).θ 3 y)) (definable_coordinate_bounds ((S.C D).θ 3 y')) O ∧
      (¬ H.CoprimeTripleSequence (S.C D) y O → y' ∈ finite_scale_index.mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) {y} → y' ∈ finite_scale_index.mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) {y})
def polynomial_matrix_complexity_of_height_growth : Prop := ∀ D R, HeightGrowthBounds D R → ∃ c, PolynomialMethods.Z.PolynomialMatrixComplexityBounds (S.C D) c F (F R)
def number_field_valuation_condition_98 : Prop := ∀ F S, FixedFieldGeneratorBounds F → PolynomialMethods.ExplicitInequalities_1 F S → polynomial_matrix_complexity_of_height_growth F S → number_field_valuation_comparison_1 (mem_succ_of_bounded_iteration F) S
def theta_valuation_of_finite_variable_family : Prop := field_height_constant_le_sum → ∀ F S, FixedFieldGeneratorBounds F → PolynomialMethods.ExplicitInequalities_1 F S → polynomial_matrix_complexity_of_height_growth F S → number_field_matrix_condition_6 (PolynomialMethods.derivation_finset_prod (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration F))) S
def number_field_valuation_hypothesis_3 : Prop := field_height_constant_le_sum → weighted_degree_of_theta_and_valuation_data
def number_field_valuation_condition_44 : Prop := field_height_constant_le_sum → ∀ F S, LocalScaleSystem F S → PolynomialMethods.multivariate_polynomial_condition_29.admissible_growth F → square_corner_number_field_condition F S → number_field_matrix_condition_6 F S → scale_dominates_or_differential_height_bound (PolynomialMethods.derivation_finset_prod (mem_succ_of_bounded_iteration F)) S
def number_field_valuation_criterion_8 : Prop := field_height_constant_le_sum → point_direction_relation (fun F S => multivariate_polynomial_valuation_condition F S ∧ field_automorphism_action_lift F S ∧ number_field_valuation_comparison_1 F S ∧ number_field_degree_condition F S ∧ square_corner_number_field_condition F S ∧ number_field_matrix_condition_6 F S ∧ scale_dominates_or_differential_height_bound F S) fun F S => number_field_height_condition_12 F S ∧ arithmetic_analytic_bound_of_theta_frame F S
def number_field_valuation_bound_45 : Prop := transformation_condition_1 → descent_polynomial_specialization_condition_1 → arithmetic_family_specialization_condition → ∀ F S, LocalScaleSystem F S → intermediate_field_condition_11 F S → square_corner_polynomial_hypothesis_1 F S → even_theta_growth_condition (PolynomialMethods.derivation_finset_prod (mem_succ_of_bounded_iteration F)) S
def number_field_bound_of_point_direction : Prop := point_direction_relation (fun F S => PolynomialMethods.exists_compatible_level_operators F ∧ intermediate_field_condition_11 F S) number_field_bound_2
end ArithmeticAlgebra
