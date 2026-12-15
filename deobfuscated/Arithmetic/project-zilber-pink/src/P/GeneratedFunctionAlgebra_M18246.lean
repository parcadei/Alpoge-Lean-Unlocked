import P.IndependentResidueFamily_M16444
import P.ReductionBounds_M55320
import P.LocalNumberFieldEstimate_M25263
import P.GradedWittAction_M80413
import P.FiniteScaleHypotheses_M53917

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticPolynomial_4
open Matrix finite_scale_index finite_scale_index.RankedValueSpace PolynomialMethods.NumberFieldPolynomials_5 NumberField
open finite_scale_index.multivariate_polynomial_analytic_hypothesis (Pad_200)
variable (S : DerivationEmbeddingInvariance) (D : IsHypersurfacePresentation) (R : ℕ)
def number_field_prime_family := norm_sq_mul_pow_le_sum_of_squares fun h : indexed_polynomial_row.number_field_absolute_value_condition_17 S ∧ polynomial_differentiation_condition_1.has_valuation_pullback_bounds D => h.1 D h.2
def number_field_prime_map := norm_sq_mul_pow_le_sum_of_squares fun h : indexed_polynomial_row.prime_map_matrix_norm_bound ∧ polynomial_differentiation_condition_1.has_valuation_pullback_bounds D => h.1 D h.2
def prime_index_parameter (k : ℕ) := norm_sq_mul_pow_le_sum_of_squares fun h : H.matrix_descent_1 ∧ ∀ i, D.OrthogonalTripotentDecomposition 3 k fun y => (S.C D).θ 3 y i => h.1 D _ k h.2
def number_field_prime_condition_52 : Prop := ∃ (g : LocalSubgroupData D (S.C D)) (ζ : ℂ), IndependentResidueFamily R g ∧ is_dependent_over_set R ζ ∧
  ∀ (p : ℕ) [Fact p.Prime] (v : Pad_200 p), R < p → IntegralValuations_3.val_166 v → v.σ ζ = ζ → ∃ e : RationalMatrixAlgebraConditions D (S.C D) p, e.v = v ∧ e.toLocalSubgroupData = g
structure GeneratedFunctionAlgebra : Prop where
  abs : coordinate_set_bound R
  env : number_field_prime_condition_52 S D R
  dou_100 : is_dependent_over_set R ((S.C D).ζ 3)
  associated_valuation : polynomial_differentiation_condition_1.has_valuation_pullback_bounds D → (∃ c ≤ R, number_field_prime_family S D c) ∧ (∃ c ≤ R, number_field_prime_map D c) ∧ (∃ c ≤ R, number_field_polynomial_bound.finite_matrix_bound_3 S D c) ∧
    ∀ k, (∀ i, D.OrthogonalTripotentDecomposition 3 k fun y => (S.C D).θ 3 y i) → ∃ ζ, is_dependent_over_set R ζ ∧ prime_index_parameter S D k ζ
def uniformization_uniqueness_and_boundary_condition : Prop := ArithmeticDifferential.FiniteScaleHypotheses → ∀ S D R (r₀ : ℕ) [Fact r₀.Prime], Top.is_admissible_form D → GeneratedFunctionAlgebra S D R → 2 < r₀ → r₀ ≤ R → LatticeSpanningWitness S D (ack 8 R) r₀

def prime_distribution_condition_14 : Prop := ∀ (s : HomogeneousMonomialCircuit) R, ContainsSpecialLinear_1 R → projective_point_field_condition s.s.L R → ∀ a, ∃ c ≤ A 9 R, norm_sq_mul_pow_le_sum_of_squares (fun h : PadicLieComparison.bounded_kernel_presentation_of_series_data => h s a) c
def number_field_prime_condition_15 : Prop := ∀ (s : HomogeneousMonomialCircuit) R, ContainsSpecialLinear_1 R → projective_point_field_condition s.s.L R → ∃ c ≤ A 9 R, ∃ r ≤ A 9 R, norm_bound_high_imaginary (fun h : PadicLieComparison.polynomial_arithmetic_valuation_condition => h s) c r
def number_field_prime_bound_6 : Prop := ∀ d J R, ContainsSpecialLinear_1 R → d ≤ R → J ≤ R → ∃ c ≤ A 9 R, norm_sq_mul_pow_le_sum_of_squares (fun h : PadicLieComparison.tripotent_decomposition_of_adjoint_approximation => h d J) c
def number_field_prime_criterion_5 : Prop := ∀ n R, ContainsSpecialLinear_1 R → n ≤ R → ∃ c ≤ A 9 R, norm_sq_mul_pow_le_sum_of_squares (fun h : PadicLieComparison.number_field_extension_condition_19 => h n) c
def prime_counting_condition_4 : Prop := ∀ n l (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l) (σ : growth_subalgebra.Std H) R, ContainsSpecialLinear_1 R → projective_point_field_condition H.L R → ∃ N ≤ A 9 R, norm_sq_mul_pow_le_sum_of_squares (fun h : ring_filtration_prime_polynomial_condition => h n l H σ) N
def differential_data_point_height_bound : Prop := ∀ S D R (a : Top.is_admissible_form D) (b : Lie.Isn_100 D.L), GeneratedFunctionAlgebra S D R → ∃ c ≤ A 30 R, norm_sq_mul_pow_le_sum_of_squares (fun h : has_bounded_valuation_representation S => h D a b) c

end PolynomialMethods.ArithmeticPolynomial_4
