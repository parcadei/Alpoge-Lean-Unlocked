import P.IntegralFieldRealization_M06259
import P.SquareCornerBounds_M00159

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra
open Matrix finite_scale_index ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation
open PolynomialMethods (ContainsSpecialLinear_1 A GradedFractionGenerators FixedFieldGeneratorBounds invariant_family_height_axioms)
open PolynomialMatrix_4 (is_relative_polynomial_zero_locus)
open SiegelGeometry (HomogeneousEliminationData WittCoordinateLift)
open SiegelGeometry.F (exists_valuation_comparison_family)

section
variable {n : ℕ} (D : ApproximateRootTranslations n) (μ₀ : complex_coordinate_condition n ℂ) (Γ : Subgroup (matrix_transformation_group n)) {P κ : Type} (X : Set P) (Θ : P → κ → ℂ) (is_subalgebra_orbit_image : Set P → Prop) (σ : complex_coordinate_condition n ℂ → P)
def exists_nsmul_mem_lattice_span (W : Set (complex_coordinate_condition n ℂ)) : Set P := {p ∈ X | ∃ μ ∈ W, HomogeneousEliminationData (Θ (σ μ)) (Θ p)}
structure ThetaOrbitSeparation : Prop where
  mem : Set.MapsTo σ (prime_quotient_substitution_relations D μ₀) X
  sep : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, ∀ μ' ∈ prime_quotient_substitution_relations D μ₀, HomogeneousEliminationData (Θ (σ μ)) (Θ (σ μ')) ↔ ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ
  exists_nonzero_specialization_factor : (∀ S, ArithmeticMatrix.dyadic_derivation_condition D.box_parametrization_bot μ₀ Γ S → is_subalgebra_orbit_image (exists_nsmul_mem_lattice_span X Θ σ S)) ∧
    ∀ Z ⊆ exists_nsmul_mem_lattice_span X Θ σ (prime_quotient_substitution_relations D μ₀), is_subalgebra_orbit_image Z → ∃ S, ArithmeticMatrix.dyadic_derivation_condition D.box_parametrization_bot μ₀ Γ S ∧ Z = exists_nsmul_mem_lattice_span X Θ σ S
def polynomial_ideal_point_set_condition (c : ℕ → ℕ) : Prop := ∀ δ V, CutOutInWeight_1 D.box_parametrization_bot μ₀ Γ δ V → is_relative_polynomial_zero_locus X Θ Set.univ (c δ) (exists_nsmul_mem_lattice_span X Θ σ V)
def bounded_lattice_pairs_of_mem (c : ℕ → ℕ) : Prop := ∀ δ Z, is_relative_polynomial_zero_locus X Θ Set.univ δ Z → CutOutInWeight_1 D.box_parametrization_bot μ₀ Γ (c δ) {μ ∈ prime_quotient_substitution_relations D μ₀ | σ μ ∈ Z}
def matrix_presentation_condition : Prop := ∀ x ∈ transfer_invariant_valuation_predicate D.L D.w ℚ 0, (∀ v ∈ transfer_invariant_valuation_predicate D.L D.w ℚ 1 ∪ transfer_invariant_valuation_predicate D.L D.w ℚ 2, ad D.L ℚ x *ᵥ v = 0) → x = 0
end
def theta_family_composed_bound : Prop := valuation_derivation_principle fun _ D μ₀ => ∀ Γ (P κ : Type) [Fintype κ] X (Θ : P → κ → ℂ) 𝒯 is_subalgebra_orbit_image σ b (c c' : ℕ → ℕ), ArithmeticMatrix.is_arithmetic_subgroup D μ₀ Γ →
  SiegelGeometry.F.ProjectiveImageCriterion X Θ 𝒯 → SiegelGeometry.F.zilber_pink_height_bound_2 X (exists_valuation_comparison_family Θ) is_subalgebra_orbit_image → ThetaOrbitSeparation D μ₀ Γ X Θ is_subalgebra_orbit_image σ → ContainsSpecialLinear_1 b → Fintype.card κ ≤ b → Monotone c → (∀ x, x ≤ c x) →
  polynomial_ideal_point_set_condition D μ₀ Γ X Θ σ c → bounded_lattice_pairs_of_mem D μ₀ Γ X Θ σ c → number_field_degree_bounds X Θ is_subalgebra_orbit_image c' → uniform_genus_bound D.box_parametrization_bot μ₀ Γ fun δ => c (A 1 (c' (c δ) + b))
def analytic_continuity_condition_3 : Prop := tagged_matrix_family_condition fun _ D μ₀ _ r B _ e M _ _ Θ Γ => SiegelGeometry.F.zilber_pink_height_bound_2 (B.X r) (exists_valuation_comparison_family Θ) (is_subalgebra_orbit_image M ⊥) ∧ ThetaOrbitSeparation D μ₀ Γ (B.X r) Θ (is_subalgebra_orbit_image M ⊥) e.σ ∧
  ∀ c, ConstantFamily_1 e Θ M Γ c → polynomial_ideal_point_set_condition D μ₀ Γ (B.X r) Θ e.σ c ∧ bounded_lattice_pairs_of_mem D μ₀ Γ (B.X r) Θ e.σ c
def finite_matrix_rank_condition : Prop := absolute_value_hypothesis → tagged_matrix_analytic_condition → even_theta_relations_condition_5 → separating_level_coordinates_of_base → theta_family_composed_bound → analytic_continuity_condition_3 → paired_representation_bounds_empty → paired_indices_of_signed_level_realization → exists_monotone_family_parameter → ∀ S, even_theta_polynomial_condition S → zilber_pink_height_condition_2
def even_theta_growth_condition (F : ℕ → ℕ) (S : DerivationEmbeddingInvariance) : Prop := ∀ g r M R (B : PeriodDomainRepresentation g), differentiable_function_integral_estimate.Ari_100 9 g M → differentiable_function_integral_estimate.rep_top_eq_smul g r M R → valuative_approximation B R →
  number_field_degree_bounds (B.X r) (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) ((S.C B.D).θ M)) (is_subalgebra_orbit_image M ⊥) fun δ => F (δ + R)
def rational_witness_intermediate_field_matrix_cond : Prop := transformation_condition_1 → theta_family_composed_bound → analytic_continuity_condition_3 → paired_representation_bounds_empty → paired_indices_of_signed_level_realization → ∀ F S, FixedFieldGeneratorBounds F → (∀ R, ContainsSpecialLinear_1 R → F R ≤ ack 23 R) → PolynomialMethods.ExplicitInequalities_1 F S →
  prime_matrix_hypothesis F → exists_level_subgroup_with_monomial_index F → number_field_bound_2 F S → even_theta_growth_condition F S → genus_bound_core_condition

section
variable {n g r g' : ℕ} {D : ApproximateRootTranslations n} {μ₀ : complex_coordinate_condition n ℂ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} (e : TaggedMatrixPreservation D μ₀ r B 𝔲) (τ : complex_coordinate_condition B.D.n ℝ → WittCoordinateLift g')
def exists_combined_theta_data (μ : complex_coordinate_condition n ℂ) : WittCoordinateLift ((g + g') + (r + 0)) := is_admissible_matrix.polynomial_sum_bound (e.σ μ).1 (show WittCoordinateLift (g' + 0) from τ (e.σ μ).2)
def ArithmeticCompatibility (M : ℕ) (Γ : Subgroup (matrix_transformation_group n)) : Prop := ArithmeticMatrix.is_arithmetic_subgroup D μ₀ Γ ∧ ∀ γ ∈ Γ, ∃ β ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M, ∃ δ, ∃ δ' ∈ SiegelGeometry.trace_span_of_paired_scalars g' M, PolynomialMethods.B.ComplexPeriodPresentation τ δ δ' ∧
  e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α ∧ ∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * SiegelGeometry.exists_derivation_over_algebraic_extension β.1 = SiegelGeometry.exists_derivation_over_algebraic_extension β.1 * e.ρ x
end
variable (F : ℕ → ℕ)
def derivation_tower_condition (Q : ∀ (n : ℕ) (D : ApproximateRootTranslations n) (μ₀ : complex_coordinate_condition n ℂ) (g r : ℕ) (B : PeriodDomainRepresentation g) (𝔲 : is_admissible_matrix.Sub r) (_ : TaggedMatrixPreservation D μ₀ r B 𝔲) (g' : ℕ),
    (complex_coordinate_condition B.D.n ℝ → WittCoordinateLift g') → ℕ → ℕ → Prop) : Prop :=
  affine_embedding_principle fun n D μ₀ g r B 𝔲 e => ∀ g' m (c : Sym_100.SeparatingFormFamily B.D.L B.D.y₀ g' m) τ q M R, matrix_transform_bound e R → invariant_family_height_axioms c R → PolynomialMethods.B.AffineLieMorphism c τ → 0 < q → q ≤ R →
    PolynomialMethods.B.square_corner_polynomial_order_condition c q → differentiable_function_integral_estimate.Ari_100 9 (g + g') M → Q n D μ₀ g r B 𝔲 e g' τ M R
def matrix_growth_condition_1 : Prop := affine_embedding_principle fun _ D _ g _ B _ e => matrix_presentation_condition D → ∀ R, matrix_transform_bound e R → ∃ (m : ℕ) (c : Sym_100.SeparatingFormFamily B.D.L B.D.y₀ g m), invariant_family_height_axioms c (F R)
def continuity_bound_condition : Prop := derivation_tower_condition fun _ D μ₀ g r _ _ e g' τ M R => (F R).factorial ∣ M → ∃ Γ, ArithmeticCompatibility e τ M Γ ∧ sta_100 D μ₀ Γ (F (R + M)) ∧
  ThetaOrbitSeparation D μ₀ Γ (is_admissible_matrix.theta_coordinate_value_pow_four_transform (g + g') (r + 0)) (is_admissible_matrix.co M) (is_admissible_matrix.period_block_projection.IndexedLocus M) (exists_combined_theta_data e τ)
def valued_subfield_of_arithmetic_compatibility : Prop := derivation_tower_condition fun _ D μ₀ g r _ _ e g' τ M R => ∀ Γ, ArithmeticCompatibility e τ M Γ →
  bounded_lattice_pairs_of_mem D μ₀ Γ (is_admissible_matrix.theta_coordinate_value_pow_four_transform (g + g') (r + 0)) (is_admissible_matrix.co M) (exists_combined_theta_data e τ) fun δ => F (δ + R + M)
def theta_orbit_separation_of_compatibility : Prop := derivation_tower_condition fun _ D μ₀ g r _ _ e g' τ M R => ∀ Γ, ArithmeticCompatibility e τ M Γ → ThetaOrbitSeparation D μ₀ Γ (is_admissible_matrix.theta_coordinate_value_pow_four_transform (g + g') (r + 0)) (is_admissible_matrix.co M) (is_admissible_matrix.period_block_projection.IndexedLocus M) (exists_combined_theta_data e τ) →
  polynomial_ideal_point_set_condition D μ₀ Γ (is_admissible_matrix.theta_coordinate_value_pow_four_transform (g + g') (r + 0)) (is_admissible_matrix.co M) (exists_combined_theta_data e τ) fun δ => F (δ + R + M)
def finite_matrix_condition_61 : Prop := theta_family_composed_bound → paired_representation_bounds_empty → paired_indices_of_signed_level_realization → PolynomialMethods.B.exists_bounded_invariant_family_and_order → is_admissible_matrix.period_block_projection.shifted_degree_bounds_of_bot → ∀ F, GradedFractionGenerators F → (∀ R, ContainsSpecialLinear_1 R → F R ≤ ack 11 R) →
  prime_matrix_hypothesis F → matrix_growth_condition_1 F → continuity_bound_condition F → valued_subfield_of_arithmetic_compatibility F → theta_orbit_separation_of_compatibility F → zilber_pink_condition
end ArithmeticAlgebra
