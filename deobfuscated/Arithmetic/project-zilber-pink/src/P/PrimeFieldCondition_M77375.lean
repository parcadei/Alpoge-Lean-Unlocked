import P.GeneratedFunctionAlgebra_M18246
import P.BoundedCentralizerWitness_M81357
import P.ExistsAnalyticInverseAdd_M72294
import P.ExistsAdjoinCoeffsOfValuationCover_M70542
import P.ExistsResidueSpecialization_M20525

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticPolynomial_4
open Matrix finite_scale_index finite_scale_index.RankedValueSpace PolynomialMethods.NumberFieldPolynomials_5
open finite_scale_index.RankedValueSpace.B (U)
def matrix_hypothesis : Prop := ∀ R (a : ℂ), ContainsSpecialLinear_1 R → is_dependent_over_set R a → ∃ c ≤ A 9 R, norm_sq_mul_pow_le_sum_of_squares (period_coordinate_list.PolynomialIdeal_4.exists_adic_preimage_of_algebraic (a := a)) c
def relation_path_condition : Prop := ∀ R (a : ℂ), ContainsSpecialLinear_1 R → is_dependent_over_set R a → ∃ c ≤ A 9 R, norm_sq_mul_pow_le_sum_of_squares (B.exists_padic_preimage_of_fixed (a := a)) c
def prime_field_condition_15 : Prop := ∀ R (a b : ℂ), ContainsSpecialLinear_1 R → is_dependent_over_set R a → is_dependent_over_set R b → ∃ z : ℂ, is_dependent_over_set (A 9 R) z ∧ ∀ σ : ℂ ≃+* ℂ, σ z = z → σ a = a ∧ σ b = b
def matrix_compatibility_3 : Prop := ∀ R (a : ℂ), is_dependent_over_set R a → ∀ σ : ℂ ≃+* ℂ, has_prescribed_valuation_exponents.bou_100 (.adjoin ℚ {a}) (σ ^ R.factorial)
def matrix_dependence_condition : Prop := ∀ R n (P : transform_compatible n ℂ), ContainsSpecialLinear_1 R → n ≤ R → (∀ i j, is_dependent_over_set R (P i j)) → is_dependent_over_set (A 9 R) P.det⁻¹ ∧ ∀ i j, is_dependent_over_set (A 9 R) (P⁻¹ i j)

end PolynomialMethods.ArithmeticPolynomial_4
