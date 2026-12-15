import P.DifferentialGeneratingSystem_M06210
import P.PrimeTransformCondition_M19091
import P.AdjointOrbitApproximation_M31386
import P.AnalyticParametrization_M78877
import P.WeightedIrreducibilityBounds_M56581
import P.ReductionBounds_M23102
import P.ComplexFamilyCondition_M01950
import P.ValuationParameterIff_M45628

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.X
open finite_scale_index NumberFieldPolynomials_5 Matrix NumberField
open multivariate_polynomial_analytic_hypothesis (Pad_200 polynomial_ideal_point_set_condition)
open MatrixReduction (ProjectiveBoxChart WeightedIrreducibilityBounds Num_100 EquivariantDomainMap)
variable (F : ℕ → ℕ) (S : DerivationEmbeddingInvariance)
def homogeneous_point_criterion_1 (P : ℕ → ℕ → Prop) : Prop := ∀ n R, ContainsSpecialLinear_1 R → n ≤ R → ∃ c ≤ F R, P n c
def universal_height_condition (P : IsHypersurfacePresentation → ℕ → Prop) : Prop := ∀ D R, HeightGrowthBounds D R → ∃ c ≤ F R, P D c
def field_tower_property (P : IsHypersurfacePresentation → ℕ → Prop) : Prop := ∀ D R, prime_finset_condition_6.has_valuation_pullback_bounds R D → ∃ c ≤ F R, P D c

def saturation_equivalence_for_tripotent_data : Prop := ∀ R, ContainsSpecialLinear_1 R → NumberFieldPolynomials_5.coordinate_set_bound R
def scale_dominance_valuation_extension := homogeneous_point_criterion_1 F fun n => norm_sq_mul_pow_le_sum_of_squares fun h : polynomial_differentiation_condition_1.scale_dominance_valuation_extension => h n
def finite_fiber_closure := homogeneous_point_criterion_1 F fun n => norm_sq_mul_pow_le_sum_of_squares fun h : polynomial_differentiation_condition_1.finite_fiber_closure => h n
def differential_growth_condition := homogeneous_point_criterion_1 F fun n => norm_sq_mul_pow_le_sum_of_squares fun h : polynomial_differentiation_condition_1.differential_growth_condition => h n
def hypersurface_size_condition_1 := universal_height_condition F fun D => norm_sq_mul_pow_le_sum_of_squares fun h : indexed_polynomial_row.hypersurface_size_condition_1 => h D

def matrix_descent_1 : Prop := ∀ (D : IsHypersurfacePresentation) R k, HeightGrowthBounds D R → (∀ i, D.OrthogonalTripotentDecomposition 3 k fun y => (S.C D).θ 3 y i) →
  ∃ ζ, is_dependent_over_set (F R) ζ ∧ norm_sq_mul_pow_le_sum_of_squares (fun h : H.matrix_descent_1 ∧ ∀ i, D.OrthogonalTripotentDecomposition 3 k fun y => (S.C D).θ 3 y i => h.1 D (S.C D) k h.2) ζ
def intermediate_field_condition_118 : Prop := ∀ D n R, prime_finset_condition_6.has_valuation_pullback_bounds R D → n ≤ R → ArithmeticLinearRelations.prime_distribution_condition_12 S D n (F R)
def intermediate_field_bound_2 : Prop := ∀ D n R, prime_finset_condition_6.has_valuation_pullback_bounds R D → n ≤ R → ArithmeticLinearRelations.prime_sum_condition_3 S D n (F R)
def uniform_valuative_condition : Prop := M.uniform_valuative_condition F S fun b 𝒢 => ∀ g ∈ 𝒢, C.FiniteMatrixPresentation b g
def number_field_valuation_property : Prop := ∀ D R, HeightGrowthBounds D R → Top.is_admissible_form D → ∃ c ≤ F R, ∃ n ≤ F R, finite_prime_family S D c n

def matrix_sequence_congruence {D : IsHypersurfacePresentation} (p E : ℕ) (γ : ℕ → transform_compatible D.n ℤ) (w : ℕ → matrix_transformation_group D.n) (δ : transform_compatible D.n ℚ) : Prop :=
  (∃ η ∈ Algebra.adjoin ℚ {δ}, δ ∈ Algebra.adjoin ℚ {η} ∧ D.Hom D η ∧ (∃ N ≤ E, ∃ j, polynomial_ideal_point_set_condition (N * p ^ j) η) ∧
    ∃ N ≤ E, 0 < N ∧ IsIntegral ℤ ((N : ℚ) • η)) ∧ ∃ E', multivariate_polynomial_analytic_hypothesis.matrix_sequence_congruence p E' γ w δ
section
variable (D : IsHypersurfacePresentation) (r₀ : ℕ) [Fact r₀.Prime]
def complex_height_condition (c c' : ℕ) (ζ : ℂ) : Prop := 0 < c ∧ IsAlgebraic ℚ ζ ∧ ∀ p (v : Pad_200 p) y γ, IntegralValuations_3.val_166 v → WeightedIrreducibilityBounds D r₀ y → ConjugatePeriodLattice r₀ (γ r₀) 1 → c' < p →
  v.σ ζ = ζ → Num_100 (S.C D) v y → (S.C D).GaloisLevelCompatibility v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, ProjectiveBoxChart (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ multivariate_polynomial_analytic_hypothesis.exists_monic_division_degree_bound c p ∧ matrix_sequence_congruence p (p ^ c') γ w δ
def prime_parameter_1 (c c' : ℕ) : Prop := 0 < c ∧ ∀ y k η U (t : complex_coordinate_condition D.n ℤ) (B : ℕ), WeightedIrreducibilityBounds D r₀ y → (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η →
  RankedValueSpace.GeneralPosition_1 D U t y → D.subalgebra_compatibility U B → (∀ i, |t i| ≤ B) →
  let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧ (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : Pad_200 p) γ, IntegralValuations_3.val_166 v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).GaloisLevelCompatibility v.σ y y γ → ConjugatePeriodLattice r₀ (γ r₀) 1 → EquivariantDomainMap r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, ProjectiveBoxChart (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ multivariate_polynomial_analytic_hypothesis.exists_monic_division_degree_bound c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧ ArithmeticLinearRelations.Sub c' p E U t y x γ w 𝔱
end
def theta_presentation_condition : Prop := ∀ D R (r₀ : ℕ) [Fact r₀.Prime], HeightGrowthBounds D R → Top.is_admissible_form D → 2 < r₀ → r₀ ≤ R →
  ∃ c, ∃ c' ≤ F R, ∃ ζ, is_dependent_over_set (F R) ζ ∧ complex_height_condition S D r₀ c c' ζ
def theta_presentation_condition_1 : Prop := ∀ D R (r₀ : ℕ) [Fact r₀.Prime], HeightGrowthBounds D R → Top.is_admissible_form D → Lie.Isn_100 D.L → 2 < r₀ → r₀ ≤ R →
  ∃ c, ∃ c' ≤ F R, prime_parameter_1 S D r₀ c c'
structure GeneratedFunctionAlgebra (D : IsHypersurfacePresentation) (U₀ : RootCorootAxioms D.n) (R : ℕ) : Prop where
  complexity_select_option : Top.hypersurface_root_condition D U₀
  sz : NumberFieldPolynomials_5.PolynomialExpressionBound D R
  dyadic_quadratic_valuation_bound : (S.C D).r 3 ≤ R ∧ is_dependent_over_set R ((S.C D).ζ 3)
  exists_integral_tuple_nonvanishing : ∃ c ≤ R, ∃ n ≤ R, finite_prime_family S D c n
  transcendence_basis_specialization_step : ∃ r₀ ≤ R, ∃ _ : Fact r₀.Prime, 2 < r₀ ∧ (∀ y ∈ D.X, y ∈ derivation_residue_set U₀ → WeightedIrreducibilityBounds D r₀ y) ∧
    (∃ c, ∃ c' ≤ R, ∃ ζ, is_dependent_over_set R ζ ∧ complex_height_condition S D r₀ c c' ζ) ∧ (polynomial_differentiation_condition_1.has_valuation_pullback_bounds D → ∃ c, ∃ c' ≤ R, prime_parameter_1 S D r₀ c c')
def galois_rigidity_of_affine_lie_morphisms : Prop := ∀ D U₀ R, prime_finset_condition_6.hypersurface_root_condition R D U₀ → GeneratedFunctionAlgebra S D U₀ (F R)

def prime_map_matrix_norm_bound := field_tower_property F fun D => norm_sq_mul_pow_le_sum_of_squares fun h : indexed_polynomial_row.prime_map_matrix_norm_bound ∧ polynomial_differentiation_condition_1.has_valuation_pullback_bounds D => h.1 D h.2
def number_field_absolute_value_condition_17 := field_tower_property F fun D => norm_sq_mul_pow_le_sum_of_squares fun h : indexed_polynomial_row.number_field_absolute_value_condition_17 S ∧ polynomial_differentiation_condition_1.has_valuation_pullback_bounds D => h.1 D h.2
def polynomial_bound_in_finrank_and_height := universal_height_condition F (FiniteCoordinates.arithmetic_valuation_witness_predicate S)
def differential_valuation_subfield_polynomial_cond : Prop := ∀ D R, HeightGrowthBounds D R → FiniteCoordinates.joint_index_and_prime_data_bounds S D (F R)
def even_theta_root_of_unity_witnesses : Prop := ∀ D R, HeightGrowthBounds D R → H.root_of_unity_condition (F R) (S.C D)
def generated_function_algebra_of_height_growth : Prop := ∀ D R, HeightGrowthBounds D R → H.GeneratedFunctionAlgebra S D (F R)
end PolynomialMethods.X
