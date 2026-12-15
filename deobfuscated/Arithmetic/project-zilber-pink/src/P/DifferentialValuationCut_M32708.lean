import P.ValuationExtensionCondition_M48103
import P.ExistsPullbackEvaluation_M40680

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix
open Matrix finite_scale_index PeriodDomainRepresentation
open SiegelGeometry.F (exists_valuation_comparison_family)
def DifferentialValuationCut {g r : ℕ} {B : PeriodDomainRepresentation g} (M : ℕ) (𝔲 : is_admissible_matrix.Sub r) (a : B.P r) (S : Set (B.P r)) : Prop :=
  ∃ (E₂ : IsHypersurfacePresentation) (e₂ : _) (𝔥 : _) (G : RootCorootAxioms E₂.n), fib_100.analytic_polynomial_principle (E := E₂) e₂ ∧ S.Nonempty ∧ (∀ T T', is_admissible_matrix.SmallRangeSequence 𝔥 (is_admissible_matrix.polynomial_sum_bound T T') →
    ∀ Z ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲) T, ∀ Z' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲) T', is_admissible_matrix.SmallRangeSequence 𝔥 (is_admissible_matrix.polynomial_sum_bound Z Z')) ∧ S = mem_of_iterate_smul_relation M {z | LieFactorIsomorphism B B e₂ 𝔥 G a z}
def even_theta_matrix_condition (S : DerivationEmbeddingInvariance) : Prop := period_coordinate_condition_1 S fun _ r M 𝔲 B _ _ θ => ∀ a ∈ B.X r,
  SiegelGeometry.F.zilber_pink_height_bound_2 (B.X r) (exists_valuation_comparison_family θ) (DifferentialValuationCut M 𝔲 a) ∧ SiegelGeometry.F.witt_lift_matrix_differential_condition (B.X r) (exists_valuation_comparison_family θ) (DifferentialValuationCut M 𝔲 a)
def matrix_action_principle : Prop := hypersurface_action_compatibility → analytic_regularity_hypothesis_3 → relation_witness_polynomial_condition → filtration_integrability_condition_1 → segment_estimate_of_transverse_separation → arithmetic_degree_compatibility → arithmetic_height_compatibility → arithmetic_polynomial_degree_condition_2 → infinite_place_bound_condition_2 → ∀ S, even_theta_relations_hold S → even_theta_generation S → even_theta_matrix_condition S
def matrix_comparison_principle : Prop := affine_embedding_principle fun _ D μ₀ _ _ _ 𝔲 e => ∀ M Γ, e.matrix_subgroup_level_condition M Γ → ∀ a ∈ prime_quotient_substitution_relations D μ₀, ∀ W ⊆ prime_quotient_substitution_relations D μ₀, is_admissible_matrix.exists_bounded_galois_extension (Eqv D Γ) W = W →
  (complex_point_condition D μ₀ Γ a W ↔ DifferentialValuationCut M 𝔲 (e.σ a) (mem_of_iterate_smul_relation M (e.σ '' W)))
def matrix_hypothesis_1 : Prop := valuation_derivation_principle fun _ D μ₀ => ∀ Γ S, is_arithmetic_subgroup D μ₀ Γ → is_rational_affine_slice D μ₀ Γ S → SiegelGeometry.F.matrix_domain_condition (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ) S
def matrix_relation_condition : Prop := valuation_derivation_principle fun _ D μ₀ => ∀ Γ, ∀ a ∈ prime_quotient_substitution_relations D μ₀, (∀ S, complex_point_condition D μ₀ Γ a S → is_rational_affine_slice D μ₀ Γ S) ∧
  ∀ p ∈ exists_pullback_evaluation D μ₀ a, complex_point_condition D μ₀ Γ a (is_admissible_matrix.exists_bounded_galois_extension (Eqv D Γ) {p})
def matrix_condition_3 : Prop := tagged_matrix_analytic_condition → local_conjugate_weight_compatibility → zilber_pink_height_bound_13 → analytic_matrix_condition_4 → even_theta_relations_condition_5 → infinite_place_condition → archimedean_polynomial_condition → matrix_comparison_principle → matrix_hypothesis_1 → matrix_relation_condition → arithmetic_degree_compatibility → arithmetic_polynomial_degree_condition_2 → (∃ S, even_theta_matrix_condition S) → pullback_matrix_submodule_condition
def local_number_field_condition_2 : Prop := (matrix_differential_hypothesis_1 → intermediate_polynomial_condition_3) ∧ (matrix_relation_condition → pullback_matrix_submodule_condition → matrix_submodule_condition_10)
end ArithmeticMatrix
