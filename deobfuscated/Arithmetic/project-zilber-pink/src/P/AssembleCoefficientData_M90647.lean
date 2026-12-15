import P.ExistsSmallKernelVector_M30844
import P.WeightedIrreducibilityBounds_M56581

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.M
open finite_scale_index finite_scale_index.valuation_polynomial_data_1 finite_scale_index.ValuationLinearAlgebra
open integral_matrix_polynomial_bound (PadicComplexValuation ValuativeRankOneBounds IntegerRingDomain IsFiniteOrbitCover)
open scaled_measure_family (ParameterIdentities weighted_lie_basis_condition CartierFiltrationConditions)
variable (F : ℕ → ℕ) (S : DerivationEmbeddingInvariance)
def coefficient_data_finite_prime_condition : Prop := ∀ (D : IsHypersurfacePresentation) R, HeightGrowthBounds D R → ∃ (s : ValuativeRankOneBounds) (l : ℕ) (H : finite_scale_index.multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l), ∃ ν 𝒬 E₀, PolynomialMethods.C.BoundedHomogeneousMonomialCircuit (F R) s H ν 𝒬 ∧ valuation_matrix_subring.ProductCoordinateModel D s E₀
def stabilizer_lift_compatibility : Prop := uniform_realization_condition S fun _ _ _ _ o m R => PolynomialMethods.C.WeightedIrreducibilityBounds (F R) o m
def assemble_coefficient_data : Prop := uniform_projective_property S fun D 𝔱 _ o m x R => ∀ ε, ParameterIdentities (S.C D) o m ε → ∃ (s : ValuativeRankOneBounds) (l : ℕ) (H : finite_scale_index.multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) (μ : Fin l → ℤ)
  (N₀ : ℕ) (K : BoundedLieFiltration) (W : extended_lie_algebra.LocalEvaluationField D (S.C D) s K), weighted_lie_basis_condition s H μ ∧ (projective_point_field_condition s.L (F R) ∧ N₀ ≤ F R ∧ K ≤ exists_germ_in_orbit (F R) ∧ PolynomialMethods.C.local_field_valuation_condition_1 (F R) W) ∧ R.factorial ∣ N₀ ∧
    exists_germ_in_orbit R ≤ K ∧ W.LocalArithmeticCompatibility H N₀ ∧ W.valuation_embedding_condition_2 N₀ ∧ W.ProjectiveBoxChart o m ε.symm ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → ∀ (v : PadicComplexValuation p) r m₀ δ,
      CartierFiltrationConditions (S.C D) 𝔱 o m x v K r m₀ δ → W.GoodReductionPrime N₀ v
def even_theta_parameter_criterion : Prop := uniform_projective_property S fun D 𝔱 _ o m x R => ∀ ε, ParameterIdentities (S.C D) o m ε → ∃ (s : ValuativeRankOneBounds) (l : ℕ) (H : finite_scale_index.multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) (μ : Fin l → ℤ)
  (N₀ : ℕ) (K : BoundedLieFiltration) (𝒢 : Set (IntegerRingDomain (S.C D) s K N₀)), weighted_lie_basis_condition s H μ ∧ (projective_point_field_condition s.L (F R) ∧ N₀ ≤ F R ∧ K ≤ exists_germ_in_orbit (F R) ∧ ∀ g ∈ 𝒢, PolynomialMethods.C.FiniteMatrixPresentation (F R) g) ∧
    0 < N₀ ∧ R.factorial ∣ N₀ ∧ exists_germ_in_orbit R ≤ K ∧ IsFiniteOrbitCover (S.C D) s 𝒢 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ (v : PadicComplexValuation p) r m₀ δ,
      CartierFiltrationConditions (S.C D) 𝔱 o m x v K r m₀ δ → ∃ 𝒜, integral_matrix_polynomial_bound.Inv_100 v (S.C D) s H 𝒜 𝒢 r (3 * m₀) (o.pr x) 𝔱 o m ε.symm

end PolynomialMethods.M
