import P.Cone_M08830
import P.ArithmeticCompatibility_M34877

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.Q
open Matrix finite_scale_index ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation MvPolynomial
open PolynomialMethods (ContainsSpecialLinear_1 A GradedFractionGenerators FixedFieldGeneratorBounds bounded_automorphy_condition)
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (exists_valuation_comparison_family)
def ConvexCoordinateChart {P κ : Type} [Fintype κ] (Θ : P → κ → ℂ) (R : ℕ) (W : Set P) : Prop := bounded_automorphy_condition R fun z => ∃ p ∈ W, HomogeneousEliminationData (Θ p) z
def exists_nonvanishing_differentiable_multiplier : Prop := ∀ (κ : Type) [Fintype κ] R, ContainsSpecialLinear_1 R → Fintype.card κ ≤ R →
  (∀ η (𝓔 : Set (MvPolynomial (Option κ) ℤ)), NaturalScalarFamilyCondition R η → (∀ P ∈ 𝓔, PolynomialExpressionBound R P) →
    bounded_automorphy_condition (A 9 R) fun x : κ → ℂ => ∀ P ∈ 𝓔, ∀ s : ℂ, s ≠ 0 → aeval (fun o => o.elim η (s • x)) P = 0) ∧
  ∀ C : (κ → ℂ) → Prop, bounded_automorphy_condition R C → ∃ η, NaturalScalarFamilyCondition (A 20 R) η ∧ ∃ 𝓔 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔, PolynomialExpressionBound (A 20 R) P) ∧
    ∀ x, (∀ P ∈ 𝓔, aeval (fun o => o.elim η x) P = 0) ↔ ∀ f : MvPolynomial κ ℂ, (∀ y, C y → eval y f = 0) → eval x f = 0
def coordinate_field_polynomial_solution_condition : Prop := valuation_derivation_principle fun _ D μ₀ => ∀ Λ Γ V, Λ ≤ Γ → ArithmeticMatrix.is_arithmetic_subgroup D μ₀ Λ → ArithmeticMatrix.is_arithmetic_subgroup D μ₀ Γ →
  is_admissible_matrix.Closed_1 (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ) V → is_admissible_matrix.Closed_1 (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D.box_parametrization_bot μ₀ Λ) V ∧
    ∀ W, ideal_rank_relation D μ₀ Γ V W → ∃ 𝒲 : Set (Set _), (∀ W₀ ∈ 𝒲, ideal_rank_relation D.box_parametrization_bot μ₀ Λ V W₀) ∧ W = Set.sUnion 𝒲
variable (F : ℕ → ℕ) (S : DerivationEmbeddingInvariance)
def commutator_eq_pairing_smul : Prop := ∀ g r M R (B : PeriodDomainRepresentation g), differentiable_function_integral_estimate.Ari_100 9 g M → differentiable_function_integral_estimate.rep_top_eq_smul g r M R → valuative_approximation B R → let Θ := exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) ((S.C B.D).θ M)
  (∀ (l : B.L r) x, SmallRangeSequence l x → PeriodDomainRepresentation.PolynomialExpressionBound l R → ConvexCoordinateChart Θ (F R) (mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x))) ∧ ∀ V, SiegelGeometry.F.Closed_1 (B.X r) (exists_valuation_comparison_family Θ) V → ConvexCoordinateChart Θ R V →
    {W | SiegelGeometry.F.domain_pair_condition (B.X r) (exists_valuation_comparison_family Θ) (is_subalgebra_orbit_image M ⊥) V W}.Finite ∧ {W | SiegelGeometry.F.domain_pair_condition (B.X r) (exists_valuation_comparison_family Θ) (is_subalgebra_orbit_image M ⊥) V W}.ncard ≤ F R ∧
      ∀ W, SiegelGeometry.F.domain_pair_condition (B.X r) (exists_valuation_comparison_family Θ) (is_subalgebra_orbit_image M ⊥) V W → ConvexCoordinateChart Θ (F R) W
def multivariate_polynomial_condition_97 : Prop := transformation_condition_1 → point_direction_relation (fun F S => valuation_frame_condition_3 F S ∧ period_growth_number_field_polynomial_condition F S ∧ square_corner_polynomial_hypothesis_1 F S) commutator_eq_pairing_smul
def theta_valuation_condition : Prop := affine_embedding_principle fun n D μ₀ g r B _ e => ∀ R M Λ, matrix_transform_bound e R → differentiable_function_integral_estimate.Ari_100 9 g M → M ≤ R → e.matrix_subgroup_level_condition M Λ → ∀ μ₁ ∈ prime_quotient_substitution_relations D μ₀, ∃ k ≤ F R,
  ∃ (χ : is_admissible_matrix.is_admissible_complex_matrix g r M × Fin ((S.C B.D).r M) → complex_coordinate_condition n ℚ) (f : _ → ArithmeticMatrix.DifferentialGeneratingSystem D μ₀ → ℂ), (∀ i, HeightAxioms (F R) (χ i) ∧ IsForm_1 D μ₀ Λ k (χ i) (f i)) ∧
    ∀ μ Y, IntegralDifferentialBasis D μ₀ μ Y → ∃ s : ℂ, (μ = μ₁ → s ≠ 0) ∧ ∀ i, f i Y = s * exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) ((S.C B.D).θ M) (e.σ μ) i
def multivariate_polynomial_condition_14 : Prop := affine_embedding_principle fun _ _ _ g _ _ _ e => ∀ R N M Λ, matrix_transform_bound e R → differentiable_function_integral_estimate.Ari_100 9 g M → N * (F R).factorial ∣ M → e.matrix_subgroup_level_condition M Λ →
  ∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j
def lie_closed_subspace_expression_bound : Prop := affine_embedding_principle fun _ D μ₀ _ _ _ _ e => ∀ R (U : RootCorootAxioms _), matrix_transform_bound e R → (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) →
  U ≤ Submodule.span ℚ {x ∈ U | HeightAxioms R x} → (exists_uniform_specialization_bounds D μ₀ U).Nonempty → PeriodDomainRepresentation.PolynomialExpressionBound (e.root_system_element U) (F R)
def polynomial_relation_condition_25 : Prop := exists_nonvanishing_differentiable_multiplier → coordinate_field_polynomial_solution_condition → transformation_condition_1 → analytic_continuity_condition_3 → ∀ F S, GradedFractionGenerators F → (∀ R, ContainsSpecialLinear_1 R → F R ≤ ack 23 R) → PolynomialMethods.ExplicitInequalities_1 F S →
  prime_matrix_hypothesis F → exists_level_subgroup_with_monomial_index F → number_field_bound_2 F S → commutator_eq_pairing_smul F S → theta_valuation_condition F S → multivariate_polynomial_condition_14 F → lie_closed_subspace_expression_bound F → number_field_zeta_condition
end ArithmeticAlgebra.Q
