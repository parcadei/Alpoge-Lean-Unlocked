import P.PadicComplexValuation_M73946
import P.TrdegOfIndependentCoordinatePolynomial_M34713

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.R
open finite_scale_index finite_scale_index.H PolynomialMethods PolynomialMethods.NumberFieldPolynomials_5
open PolynomialMethods.H (ReductionBounds FiniteReductionBounds finite_family_2)
variable (S : DerivationEmbeddingInvariance) (D : IsHypersurfacePresentation)
def finite_index_family_12 := norm_sq_mul_pow_le_sum_of_squares fun h : ArithmeticMatrix.finite_place_condition_10 => h D
def bounded_index_family (c₀ : ℕ) (d : Type) [Fintype d] := norm_sq_mul_pow_le_sum_of_squares fun h : ArithmeticMatrix.R.intermediate_field_polynomial_condition_15 => h D c₀ d
def valuation_level_without_equivariant_orbit := norm_sq_mul_pow_le_sum_of_squares fun h : ArithmeticMatrix.even_theta_relation_condition_1 S => h D
variable {D} (C : D.LevelIndexedCoordinateFamily) (ζ : ℂ)
def finite_pair_index_2 (m n : ℕ) := norm_sq_mul_pow_le_sum_of_squares fun h : ArithmeticMatrix.R.CanonicalHeights_1 ∧ complex_valuation_condition C ζ ∧ H.graded_analytic_condition C => h.1 D C ζ h.2.1 m n h.2.2
def finite_cardinality_estimate (m₀ m c₁ : ℕ) := norm_sq_mul_pow_le_sum_of_squares fun h : ArithmeticMatrix.R.polynomial_method_condition ∧ complex_valuation_condition C ζ ∧ H.graded_analytic_condition C ∧ H.root_of_unity_condition C ζ m₀ ∧ graded_family_valuation_condition C =>
  h.1 D C ζ h.2.1 m₀ m c₁ h.2.2.1 h.2.2.2.1 h.2.2.2.2
def finite_index_family_7 (t : Bool) (m₀ : ℕ) := norm_bound_high_imaginary fun h : ArithmeticMatrix.R.coordinate_neighborhood t ∧ complex_valuation_condition C ζ => h.1 D C ζ h.2 m₀
def nat_function_growth_condition_3 : Prop := ∀ D R c₀ (d : Type) [Fintype d], ReductionBounds D R → c₀ ≤ R → ∃ c ≤ A 200 R, bounded_index_family D c₀ d c
def residue_specialization_mem_principle : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) ζ R m n, FiniteReductionBounds R C ζ → m ≤ R → n ≤ R → ∃ c ≤ A 260 R, finite_pair_index_2 C ζ m n c
def number_field_valuation_condition_22 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) ζ R m₀ m c₁, FiniteReductionBounds R C ζ → graded_family_valuation_condition C → m₀ ≤ R → m ≤ R → c₁ ≤ R → (∃ c ≤ R, finite_family_2 C ζ m₀ c) →
  ∃ c ≤ A 320 R, finite_cardinality_estimate C ζ m₀ m c₁ c
def boolean_condition (t : Bool) : Prop := universal_derivation_condition fun _ C ζ => ∀ m₀ R, analytic_descent_1.FiniteReductionBounds C ζ R → m₀ ≤ R → ∃ m c, m ≤ A 9 R ∧ c ≤ A 9 R ∧ finite_index_family_7 C ζ t m₀ m c
def local_valuation_bound_of_finite_reduction : Prop := ∀ (S : DerivationEmbeddingInvariance) D ζ R m₀, FiniteReductionBounds R (S.C D) ζ → graded_family_valuation_condition (S.C D) → m₀ ≤ R → (∃ c ≤ R, finite_family_2 (S.C D) ζ m₀ c) →
  ∃ c ≤ A 360 R, valuation_level_without_equivariant_orbit S D c
end ArithmeticAlgebra.R
