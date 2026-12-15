import P.DifferentialGeneratingSystem_M99013
import P.GradedFractionGenerators_M58596
import P.AffineRelationSystem_M26483
import P.NormalizedWeightCoordinates_M20087

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix
open Matrix Complex finite_scale_index Filter
open SiegelGeometry (WittCoordinateLift ThresholdIndexedPath HomogeneousEliminationData complex_family_growth exists_uniform_residue_bound)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 definable_coordinate_bounds ht field_height_constant DifferentialHeightData matrix_subspace_map_condition bounded_period_condition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def equivariant_coordinate_condition_1 {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (y : complex_coordinate_condition D.n ℝ) (k : Equ_100) (ξ : Fin (C.r 3) × Fin (C.r 3) → k) : Prop :=
  C.GeneratedFunctionAlgebra k y ∧ ∀ i, (ξ i : ℂ) = definable_coordinate_bounds (C.θ 3 y) i
def even_theta_relation_condition_1 (S : DerivationEmbeddingInvariance) : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ y y' (k : Equ_100) [NumberField k] ξ, equivariant_coordinate_condition_1 (S.C D) y k ξ →
  (S.C D).GeneratedFunctionAlgebra k y' → H.projective_point_field_condition D y (A ^ c) ∨ DifferentialHeightData k (fun O => H.CoprimeTripleSequence (S.C D) y O ∨
    (matrix_subspace_map_condition (definable_coordinate_bounds ((S.C D).θ 3 y)) (definable_coordinate_bounds ((S.C D).θ 3 y')) O ∧ y' ∉ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) {y})) (ht ξ / A + A ^ c)
def even_theta_relations_condition_6 (S : DerivationEmbeddingInvariance) : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℝ, ∀ y (k : Equ_100) [NumberField k] ξ (t : ℝ), equivariant_coordinate_condition_1 (S.C D) y k ξ →
  DifferentialHeightData k (H.CoprimeTripleSequence (S.C D) y) t → ht ξ ≤ c * (field_height_constant k + t + (Module.finrank ℚ k : ℝ) ^ 2)
def field_height_constant_le_finrank_sq_add_sum : Prop := ∃ c : ℝ, ∀ (K k : Equ_100) [NumberField K] [NumberField k] (κ : Type) [Fintype κ] (ξ : κ → ℂ)
  (T : Finset (κ → ℂ)) (lam : (κ → ℂ) → ℝ), k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ) → ↑T = is_admissible_matrix.galois_equivariant_correspondence_growth.RationalAndLocalMatrixData K ξ \ {ξ} →
  (∀ coordinate_values ∈ T, ∀ (k' : Equ_100) [NumberField k'], k ≤ k' → (∀ i, coordinate_values i ∈ k') → DifferentialHeightData k' (matrix_subspace_map_condition ξ coordinate_values) (lam coordinate_values)) →
    field_height_constant k ≤ field_height_constant K + c * (Module.finrank ℚ k : ℝ) ^ 2 + ∑ coordinate_values ∈ T, lam coordinate_values
def ScaleDominates (D : IsHypersurfacePresentation) (X : ℝ) (y y' : complex_coordinate_condition D.n ℝ) : Prop :=
  ∃ (U : RootCorootAxioms D.n) (N : ℕ), D.ultrafilter_bounded U y ∧ U ≤ D.subobject_of_weighted_submodule y ∧ D.subalgebra_compatibility U N ∧ (N : ℝ) ≤ X ∧ y' ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses U y)
def even_theta_height_alternative (S : DerivationEmbeddingInvariance) : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ y y' (k₀ k : Equ_100) [NumberField k₀] [NumberField k],
  (S.C D).GeneratedFunctionAlgebra k₀ y → k₀ ≤ k → (S.C D).GeneratedFunctionAlgebra k y' → ScaleDominates D (A ^ c) y y' ∨
    DifferentialHeightData k (matrix_subspace_map_condition (definable_coordinate_bounds ((S.C D).θ 3 y)) (definable_coordinate_bounds ((S.C D).θ 3 y'))) (field_height_constant k₀ / A + (A + Module.finrank ℚ k) ^ c)
def even_theta_compatibility_of_relation_conditions : Prop := valuation_reduction_principle → unlikely_intersection_height_bound → unlikely_intersection_height_bound_3 → fib_100.integer_exponent_data → fib_100.K → fib_100.graded_fraction_polynomial_condition → fib_100.adjoint_mem_and_neg_eigenvalue → fib_100.adjoint_translation_formula → fib_100.AdjointGeneratingTriple → fib_100.multivariate_polynomial_condition_29 → fib_100.finite_prime_condition → fib_100.stabilizer_lift_compatibility → fib_100.polynomial_analyticity_condition_1 →
  field_height_constant_le_finrank_sq_add_sum → ∀ S, even_theta_relation_condition_1 S → even_theta_relations_condition_6 S → even_theta_height_alternative S

structure PeriodDomainRepresentation (g : ℕ) where
  (D LieDirectSumDecomposition E : IsHypersurfacePresentation)
  ρ : complex_coordinate_condition LieDirectSumDecomposition.n ℚ →ₗ[ℚ] SiegelGeometry.upper_half_plane_relation g ℚ
  π : WittCoordinateLift g → complex_coordinate_condition LieDirectSumDecomposition.n ℝ
  e : Fin LieDirectSumDecomposition.n ⊕ Fin D.n ≃ Fin E.n
  real_bound_of_theta_relations : fib_100.hypersurface_coordinate_condition LieDirectSumDecomposition ρ π
  prod_map_permuted_ratio : fib_100.analytic_polynomial_principle e
namespace PeriodDomainRepresentation
variable {g r M : ℕ} {𝔲 : is_admissible_matrix.Sub r} (B : PeriodDomainRepresentation g)
abbrev P (r : ℕ) := WittCoordinateLift (g + r) × complex_coordinate_condition B.D.n ℝ
def X (r : ℕ) : Set (B.P r) := is_admissible_matrix.theta_coordinate_value_pow_four_transform g r ×ˢ B.D.X
def image_kernel_factorizations (x : B.P r) : complex_coordinate_condition B.E.n ℝ := fib_100.thi_100 B.e (B.π (is_admissible_matrix.local_component_lifting x.1)) x.2
abbrev L (r : ℕ) := SiegelGeometry.Lie (g + r) × RootCorootAxioms B.E.n
variable {B}
def analytic_sequence_of_auxiliary_hypotheses (l : B.L r) (x : B.P r) : Set (B.P r) := {z | z.1 ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses l.1 x.1 ∧ B.image_kernel_factorizations z ∈ B.E.analytic_sequence_of_auxiliary_hypotheses l.2 (B.image_kernel_factorizations x)}
def lie_subspace_compatible (l : B.L r) (x : B.P r) : Prop := is_admissible_matrix.lie_subspace_compatible l.1 x.1 ∧ B.E.lie_subspace_compatible l.2 (B.image_kernel_factorizations x)
def SmallRangeSequence (l : B.L r) (x : B.P r) : Prop := is_admissible_matrix.SmallRangeSequence l.1 x.1 ∧ B.E.SmallRangeSequence l.2 (B.image_kernel_factorizations x)
def PolynomialExpressionBound (l : B.L r) (N : ℕ) : Prop := is_admissible_matrix.PolynomialExpressionBound l.1 N ∧ ∃ N' ≤ N, B.E.subalgebra_compatibility l.2 N'
def dyadic_quadratic_valuation_bound (l : B.L r) (x : B.P r) : ℕ := is_admissible_matrix.dyadic_quadratic_valuation_bound (l.1 ⊓ LieSubalgebra.lieSpan ℚ _ {A | is_admissible_matrix.rational_block_condition A ∧ is_admissible_matrix.algebraic_descent_of_valuation_tests A = 0}) x.1 +
  B.E.dyadic_quadratic_valuation_bound (l.2 ⊓ Submodule.span ℚ {a | ∃ A ∈ l.1, is_admissible_matrix.algebraic_descent_of_valuation_tests A = B.ρ fun i => a (B.e (.inl i))}) (B.image_kernel_factorizations x)
def witt_lie_lift (𝔲 : is_admissible_matrix.Sub r) (x : B.P r) : B.L r := (is_admissible_matrix.witt_lie_lift 𝔲 x.1, B.E.subobject_of_weighted_submodule (B.image_kernel_factorizations x))
def mem_of_iterate_smul_relation (M : ℕ) (W : Set (B.P r)) : Set (B.P r) :=
  {z | ∃ γ ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M, ∃ δ ∈ B.D.norm_kronecker_eq_mul M, ∃ x ∈ W, z = (SiegelGeometry.arithmeticAction_1 γ.1 x.1, arithmeticAction_1 δ x.2)}
def exists_generators_with_coordinate_ratios {κ κ' : Type} (θ : WittCoordinateLift (g + r) → κ → ℂ) (θ' : complex_coordinate_condition B.D.n ℝ → κ' → ℂ) (x : B.P r) (i : κ × κ') : ℂ := θ x.1 i.1 * θ' x.2 i.2
def is_subalgebra_orbit_image (M : ℕ) (𝔲 : is_admissible_matrix.Sub r) (S : Set (B.P r)) : Prop := ∃ l x, SmallRangeSequence l x ∧ is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ≤ l.1 ∧ S = mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x)
def period_function_space_2 (M : ℕ) (𝔲 : is_admissible_matrix.Sub r) (S : Set (B.P r)) : Prop := ∃ l x, lie_subspace_compatible l x ∧ is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ≤ l.1 ∧ S = mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x)
def map_aeval_eq_zero_of_ker_le (M : ℕ) (𝔲 : is_admissible_matrix.Sub r) (x : B.P r) : Set (B.P r) := mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 x) x)
def BoundedCoefficientFamily (M : ℕ) (S : Set (B.P r)) (N : ℕ) : Prop := ∃ l x, SmallRangeSequence l x ∧ PolynomialExpressionBound l N ∧ S = mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x)
def PowerSeriesIntegralModel (x : ℂ → B.P r) : Prop := is_admissible_matrix.witt_curve_condition_1 (fun t => (x t).1) ∧ SiegelGeometry.DifferentiablePointGerm (fun t => B.D.co B.D.y₀ (x t).2) ∧
  (∀ t ∈ Metric.ball (0 : ℂ) 1, (x t).2 ∈ B.D.X) ∧ ∃ t ∈ Metric.ball (0 : ℂ) 1, x t ≠ x 0
end PeriodDomainRepresentation
open PeriodDomainRepresentation
def period_representation_condition (Q : ∀ (g r _M : ℕ) (_ : is_admissible_matrix.Sub r) (B : PeriodDomainRepresentation g) (κ : Type) [Fintype κ], (B.P r → κ → ℂ) → Prop) : Prop :=
  is_admissible_matrix.IntegralMatrixHypotheses fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ (B : PeriodDomainRepresentation g) (κ : Type) [Fintype κ] (θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 →
    Q g r M 𝔲 B _ (exists_generators_with_coordinate_ratios 𝒟.θ θ)
def period_coordinate_condition_1 (S : DerivationEmbeddingInvariance) (Q : ∀ (g r _M : ℕ) (_ : is_admissible_matrix.Sub r) (B : PeriodDomainRepresentation g) (κ : Type) [Fintype κ], (B.P r → κ → ℂ) → Prop) : Prop :=
  is_admissible_matrix.IntegralMatrixHypotheses fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ B : PeriodDomainRepresentation g, Q g r M 𝔲 B _ (exists_generators_with_coordinate_ratios 𝒟.θ ((S.C B.D).θ M))
def arithmetic_degree_compatibility : Prop := period_representation_condition fun _ r M 𝔲 B _ _ θ => (∃ 𝒯, SiegelGeometry.F.ProjectiveImageCriterion (B.X r) θ 𝒯) ∧
  ∀ x ∈ B.X r, ∀ z ∈ B.X r, HomogeneousEliminationData (θ x) (θ z) ↔ z ∈ mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates _ 𝔲, ⊥) x)
def arithmetic_polynomial_degree_condition_2 : Prop := period_representation_condition fun g r M 𝔲 B _ _ θ => ∀ l x, lie_subspace_compatible l x → is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ≤ l.1 →
  SiegelGeometry.F.matrix_domain_condition (B.X r) (SiegelGeometry.F.exists_valuation_comparison_family θ) (mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x)) ∧
    SiegelGeometry.F.dim (B.X r) (SiegelGeometry.F.exists_valuation_comparison_family θ) (mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x)) + Module.finrank ℚ 𝔲 = dyadic_quadratic_valuation_bound l x
def indexed_infinite_place_condition_1 : Prop := ∀ g, ThresholdIndexedPath fun M => 3 ∣ M → ∀ r (B : PeriodDomainRepresentation g) (κ : Type) [Fintype κ] (θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 →
  ∀ (x : ℂ → B.P r) c₀, PowerSeriesIntegralModel x → (∀ t ∈ Metric.ball (0 : ℂ) 1, exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ (x t) c₀ ≠ 0) →
  ∃ l, lie_subspace_compatible l (x 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, x t ∈ analytic_sequence_of_auxiliary_hypotheses l (x 0)) ∧ ∀ a b,
    complex_family_growth a (fun t => Sum.elim (exists_uniform_residue_bound (fun t => (x t).1) t) (B.D.co B.D.y₀ (x t).2)) →
    complex_family_growth b (fun t => SiegelGeometry.F.exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) c₀ (x t)) → dyadic_quadratic_valuation_bound l (x 0) + 1 ≤ a + b
def least_period_space_of_closed_set : Prop := period_representation_condition fun g r M 𝔲 B _ _ θ => ∀ V, SiegelGeometry.F.matrix_domain_condition (B.X r) (SiegelGeometry.F.exists_valuation_comparison_family θ) V → ∃ 𝒰 : Set (B.L r), 𝒰.Finite ∧
  ∀ W, SiegelGeometry.F.domain_pair_condition (B.X r) (SiegelGeometry.F.exists_valuation_comparison_family θ) (period_function_space_2 M 𝔲) V W → ∃ l ∈ 𝒰, ∃ x, lie_subspace_compatible l x ∧ is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ≤ l.1 ∧
    IsLeast {Z | period_function_space_2 M 𝔲 Z ∧ W ⊆ Z} (mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x))
def arithmetic_height_bound_at_level : Prop := period_representation_condition fun _ r M 𝔲 B _ _ θ => ∀ V (ε : ℝ), SiegelGeometry.F.Closed_1 (B.X r) (SiegelGeometry.F.exists_valuation_comparison_family θ) V → 0 < ε → ∃ C : ℝ,
  ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (F : Finset (B.P r)), 1 ≤ N →
    (∀ p ∈ F, p ∈ V ∧ SiegelGeometry.F.dim (B.X r) (SiegelGeometry.F.exists_valuation_comparison_family θ) (map_aeval_eq_zero_of_ker_le M 𝔲 p) = k ∧ is_admissible_matrix.galois_equivariant_correspondence_growth.bounded_lift_relation 𝔲 N s.1 p.1 ∧ ScaleDominates B.E N (B.image_kernel_factorizations p) (B.image_kernel_factorizations s)) →
    (∀ p ∈ F, ∀ q ∈ F, HomogeneousEliminationData (θ p) (θ q) → p = q) → C * N ^ ε < F.card → ∃ p ∈ F, SiegelGeometry.F.theta_locus_at (B.X r) θ (map_aeval_eq_zero_of_ker_le M 𝔲) V p
def infinite_place_coefficient_bound : Prop := period_representation_condition fun _ r M 𝔲 B _ _ θ => SiegelGeometry.F.DistinctProjectiveOrbit (B.X r) θ (map_aeval_eq_zero_of_ker_le M 𝔲) (BoundedCoefficientFamily M)
def even_theta_relations_hold (S : DerivationEmbeddingInvariance) : Prop := period_coordinate_condition_1 S fun _ r M 𝔲 B _ _ θ => ∃ ζ, IsAlgebraic ℚ ζ ∧ SiegelGeometry.F.Spec (B.X r) θ (is_subalgebra_orbit_image M 𝔲) (map_aeval_eq_zero_of_ker_le M 𝔲) (BoundedCoefficientFamily M) ζ
def theta_degree_condition_1 (S : DerivationEmbeddingInvariance) : Prop := period_coordinate_condition_1 S fun _ r M 𝔲 B _ _ θ => ∀ (K : Subfield ℂ) V, FiniteDimensional ℚ K →
  SiegelGeometry.F.Closed_1 (B.X r) (SiegelGeometry.F.complex_point_set θ K) V → ∃ c k : ℕ, ∀ d, ∀ p ∈ V, SiegelGeometry.F.complex_polynomial_ideal_degree_condition K d (θ p) →
    ¬ SiegelGeometry.F.theta_locus_at (B.X r) θ (map_aeval_eq_zero_of_ker_le M 𝔲) V p → BoundedCoefficientFamily M (map_aeval_eq_zero_of_ker_le M 𝔲 p) (c * d ^ k) ∨ ∃ (σ : ℂ ≃+* ℂ) (p' : B.P r), (∀ a ∈ K, σ a = a) ∧
      SiegelGeometry.F.FilteredMatrixExpansion (B.X r) θ σ p p' ∧ (bounded_period_condition 𝔲 c p'.1 ∨ H.projective_point_field_condition B.D p'.2 c)
def even_theta_generation (S : DerivationEmbeddingInvariance) : Prop := period_coordinate_condition_1 S fun _ r M 𝔲 B _ _ θ => SiegelGeometry.F.witt_lift_matrix_differential_condition (B.X r) (SiegelGeometry.F.exists_valuation_comparison_family θ) (is_subalgebra_orbit_image M 𝔲)
def correspondence_growth_condition : Prop := arithmetic_degree_compatibility → arithmetic_polynomial_degree_condition_2 → least_period_space_of_closed_set → infinite_place_coefficient_bound → ∀ S, even_theta_relations_hold S → theta_degree_condition_1 S → even_theta_generation S
def subgroup_domain_condition : Prop := arithmetic_degree_compatibility → arithmetic_polynomial_degree_condition_2 → (∃ S, even_theta_generation S) → matrix_differential_hypothesis_1
def matrix_differential_of_admissible_theta_system : Prop := (∃ S, is_admissible_theta_system S) → matrix_differential_hypothesis_1
end ArithmeticMatrix
