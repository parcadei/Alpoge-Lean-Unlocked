import P.PeriodGrowthBounds_M74800
import P.BlockDiagonalAdjoint_M91164

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra
open Matrix finite_scale_index ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation MvPolynomial
open PolynomialMethods (ContainsSpecialLinear_1 A GradedFractionGenerators mem_succ_of_bounded_iteration)
open differentiable_function_integral_estimate (theta_family_bound)
open PolynomialMatrix_4 (is_relative_polynomial_zero_locus CommonFormallyEtaleHypersurfaceChart)
open SiegelGeometry.F (exists_valuation_comparison_family)

section
variable {g r j : ℕ} {B : PeriodDomainRepresentation g} {B' : PeriodDomainRepresentation (g * j)} (e : Fin j × Fin B.D.n ≃ Fin B'.D.n) (M : ℕ)
def block_diagonal_adjoint (p : Fin j → B.P r) : B'.P (r * j) := (is_admissible_matrix.period_block_projection.block_diagonal_adjoint j fun i => (p i).1, PolynomialMethods.U.block_diagonal_adjoint e fun i => (p i).2)
def exi_145 (W : Set (B'.P (r * j))) : Set (Fin j → B.P r) := {q | ∃ p, (∀ i, p i ∈ B.X r ∧ q i ∈ mem_of_iterate_smul_relation M {p i}) ∧ block_diagonal_adjoint e p ∈ W}
def polynomial_locus_condition_3 (Z : Set (Fin j → B.P r)) : Prop := ∃ l p, SmallRangeSequence l (block_diagonal_adjoint e p) ∧ analytic_sequence_of_auxiliary_hypotheses l (block_diagonal_adjoint e p) ⊆ Set.range (block_diagonal_adjoint e) ∧ Z = exi_145 e M (analytic_sequence_of_auxiliary_hypotheses l (block_diagonal_adjoint e p))
def symplectic_real_identity (p : Fin j → B.P r) : Set (Fin j → B.P r) := exi_145 e M (analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift ⊥ (block_diagonal_adjoint e p)) (block_diagonal_adjoint e p))
end
def valuative_chart_principle (Q : ∀ (g r j : ℕ) (B : PeriodDomainRepresentation g) (B' : PeriodDomainRepresentation (g * j)), (Fin j × Fin B.D.n ≃ Fin B'.D.n) → Prop) : Prop :=
  ∀ g r j B B' e, PolynomialMethods.U.TupleClosureAxioms e → Q g r j B B' e
structure SeparatingLevelCoordinates {g : ℕ} (B : PeriodDomainRepresentation g) (r M : ℕ) {κ : Type} [Fintype κ] (θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ) : Prop where
  norm_kronecker_eq_mul : 0 < M ∧ 3 ∣ M ∧ (∃ c 𝒯, is_admissible_matrix.Num_100 g M c 𝒯) ∧ ∃ 𝒯, B.D.Base M θ 𝒯
  mod : ∃ 𝒯, SiegelGeometry.F.ProjectiveImageCriterion (B.X r) (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) 𝒯
  sep : ∀ x ∈ B.X r, ∀ z ∈ B.X r, SiegelGeometry.HomogeneousEliminationData (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ x) (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ z) ↔ z ∈ mem_of_iterate_smul_relation M {x}
  alg : ∀ (l : B.L r) x, lie_subspace_compatible l x → SiegelGeometry.F.matrix_domain_condition (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) (mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x)) ∧
    SiegelGeometry.F.dim (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) (mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x)) = dyadic_quadratic_valuation_bound l x
def separating_level_coordinates_of_base : Prop := ∀ g, SiegelGeometry.ThresholdIndexedPath fun M => 3 ∣ M → ∀ r (B : PeriodDomainRepresentation g) (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 → SeparatingLevelCoordinates B r M θ
def transformation_condition_1 : Prop := ∀ g M, differentiable_function_integral_estimate.Ari_100 7 g M → ∀ r (B : PeriodDomainRepresentation g) (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 → SeparatingLevelCoordinates B r M θ
def mv_polynomial_degree_bound_1 : Prop := valuative_chart_principle fun g r j B B' e => Function.Injective (block_diagonal_adjoint (r := r) e) ∧ (∀ p, block_diagonal_adjoint e p ∈ B'.X (r * j) ↔ ∀ i, p i ∈ B.X r) ∧
  (∃ k, ∀ z, SmallRangeSequence k z ↔ z ∈ B'.X (r * j) ∧ z ∈ Set.range (block_diagonal_adjoint (r := r) e)) ∧
  (∀ l (p : Fin j → B.P r) i, lie_subspace_compatible l (block_diagonal_adjoint e p) → ∃ k, lie_subspace_compatible k (p i) ∧ analytic_sequence_of_auxiliary_hypotheses k (p i) = {z | block_diagonal_adjoint e (Function.update p i z) ∈ analytic_sequence_of_auxiliary_hypotheses l (block_diagonal_adjoint e p)}) ∧
  ∀ (l : B.L r) x (p : Fin j → B.P r), lie_subspace_compatible l x → (∀ i, p i ∈ analytic_sequence_of_auxiliary_hypotheses l x) →
    dyadic_quadratic_valuation_bound (witt_lie_lift ⊥ (block_diagonal_adjoint e p)) (block_diagonal_adjoint e p) ≤ (g + r) ^ 2 + B.E.n + ∑ i, dyadic_quadratic_valuation_bound (l ⊓ witt_lie_lift ⊥ (p i)) (p i)
def level_change_dimension_condition : Prop := valuative_chart_principle fun _ r j B B' e => ∀ M M' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : _ → κ → ℂ) (θ' : _ → κ' → ℂ), M ∣ M' →
  SeparatingLevelCoordinates B r M θ → SeparatingLevelCoordinates B' (r * j) M' θ' → let X := Set.univ.pi fun _ : Fin j => B.X r
  let Θ := fun (p : Fin j → B.P r) (c : Fin j → _) => ∏ i, exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ (p i) (c i)
  (∀ Z, SiegelGeometry.F.Closed_1 X (exists_valuation_comparison_family Θ) Z → SiegelGeometry.F.Closed_1 (B'.X _) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M') θ')) (mem_of_iterate_smul_relation M' (block_diagonal_adjoint e '' Z))) ∧
  ∀ W ⊆ mem_of_iterate_smul_relation M' (block_diagonal_adjoint e '' X), SiegelGeometry.F.matrix_domain_condition (B'.X _) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M') θ')) W → SiegelGeometry.F.matrix_domain_condition X (exists_valuation_comparison_family Θ) (exi_145 e M W) ∧
    SiegelGeometry.F.dim X (exists_valuation_comparison_family Θ) (exi_145 e M W) = SiegelGeometry.F.dim (B'.X _) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M') θ')) W
def descent_polynomial_specialization_condition_1 : Prop := valuative_chart_principle fun g r j B B' e => ∀ M M' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : _ → κ → ℂ) (θ' : _ → κ' → ℂ), M ∣ M' →
  SeparatingLevelCoordinates B r M θ → SeparatingLevelCoordinates B' (r * j) M' θ' → TupleClosureAxioms (B.X r) (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) (is_subalgebra_orbit_image M ⊥) (period_function_space_2 M ⊥) j ((g + r) ^ 2 + B.E.n) (polynomial_locus_condition_3 e M) (symplectic_real_identity e M) ∧
  ∀ Z W, SiegelGeometry.F.Closed_1 (Set.univ.pi fun _ => B.X r) (exists_valuation_comparison_family fun p (c : Fin j → _) => ∏ i, exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ (p i) (c i)) Z →
    SiegelGeometry.F.domain_pair_condition (Set.univ.pi fun _ => B.X r) (exists_valuation_comparison_family fun p (c : Fin j → _) => ∏ i, exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ (p i) (c i)) (polynomial_locus_condition_3 e M) Z W →
      ∃ W', SiegelGeometry.F.domain_pair_condition (B'.X _) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M') θ')) (is_subalgebra_orbit_image M' ⊥) (mem_of_iterate_smul_relation M' (block_diagonal_adjoint e '' Z)) W' ∧ W = exi_145 e M W'
def polynomial_specialization_condition_100 : Prop := hypersurface_action_compatibility → analytic_regularity_hypothesis_3 → mv_polynomial_degree_bound_1 → level_change_dimension_condition → descent_polynomial_specialization_condition_1
def even_theta_polynomial_condition (S : DerivationEmbeddingInvariance) : Prop := ∀ g r M (B : PeriodDomainRepresentation g), SeparatingLevelCoordinates B r M ((S.C B.D).θ M) →
  ∃ c, Monotone c ∧ number_field_degree_bounds (B.X r) (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) ((S.C B.D).θ M)) (is_subalgebra_orbit_image M ⊥) c
def polynomial_comparison_condition_5 : Prop := separating_level_coordinates_of_base → descent_polynomial_specialization_condition_1 → arithmetic_family_specialization_condition → arithmetic_family_polynomial_lifting → ∀ S, even_theta_generation S → even_theta_polynomial_condition S

def tagged_matrix_family_condition (Q : ∀ (n : ℕ) (D : ApproximateRootTranslations n) (μ₀ : complex_coordinate_condition n ℂ) (g r : ℕ) (B : PeriodDomainRepresentation g) (𝔲 : is_admissible_matrix.Sub r) (_ : TaggedMatrixPreservation D μ₀ r B 𝔲) (_M : ℕ) (κ : Type) [Fintype κ],
    (B.P r → κ → ℂ) → Subgroup (matrix_transformation_group n) → Prop) : Prop :=
  affine_embedding_principle fun n D μ₀ g r B 𝔲 e => ∀ M (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) Γ, SeparatingLevelCoordinates B r M θ → e.matrix_subgroup_level_condition M Γ → Q n D μ₀ g r B 𝔲 e M _ (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) Γ
def multivariate_polynomial_condition_67 : Prop := tagged_matrix_family_condition fun _ D μ₀ _ r B _ e M κ _ Θ Γ => ∀ b (c c' : ℕ → ℕ), ContainsSpecialLinear_1 b → Fintype.card κ ≤ b → Monotone c → Monotone c' →
  (∀ x, x ≤ c x) → ConstantFamily_1 e Θ M Γ c → number_field_degree_bounds (B.X r) Θ (is_subalgebra_orbit_image M ⊥) c' → uniform_genus_bound D μ₀ Γ fun δ => c (A 1 (c' (c δ) + b))
def exists_monotone_family_parameter : Prop := tagged_matrix_family_condition fun _ _ _ _ _ _ _ e M _ _ Θ Γ => ∃ c, Monotone c ∧ ConstantFamily_1 e Θ M Γ c
def continuous_extension_condition_15 : Prop := absolute_value_hypothesis → tagged_matrix_analytic_condition → even_theta_relations_condition_5 → separating_level_coordinates_of_base → multivariate_polynomial_condition_67 → paired_indices_of_signed_level_realization → exists_monotone_family_parameter → ∀ S, even_theta_polynomial_condition S → zilber_pink_height_condition_2
def polynomial_comparison_hypothesis : Prop := transformation_condition_1 → multivariate_polynomial_condition_67 → paired_indices_of_signed_level_realization → is_admissible_matrix.period_block_projection.shifted_degree_bounds_of_bot → ∀ F, GradedFractionGenerators F → (∀ R, ContainsSpecialLinear_1 R → F R ≤ ack 10 R) → number_field_polynomial_condition_190 F → exists_level_subgroup_with_monomial_index F → number_field_coefficient_condition_2 F → zilber_pink_condition
end ArithmeticAlgebra
