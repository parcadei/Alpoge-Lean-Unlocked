import P.AnalyticParametrization_M78877

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.M
open finite_scale_index finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations finite_scale_index.ValuationLinearAlgebra
variable (F : ℕ → ℕ)
def prime_field_principle : Prop := differential_certificate_induction fun T m R => ∀ (ξ x : T.X) (g h : T.R), GeneralPosition_1 ξ → h ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ → T.ev x h ≠ 0 →
  ArithmeticProjectorData ℂ R (smul_mixed_monomial_inl m ξ) (T.ev ξ g / T.ev ξ h) → ArithmeticProjectorData ℂ (F R) (smul_mixed_monomial_inl m x) (T.ev x g / T.ev x h)
def intermediate_field_ideal_condition_2 : Prop := differential_certificate_induction fun T m R => ∀ x I τ f b, sequence_index_bound m R x → T.ev x (m.z (I 0) * m.J I) ≠ 0 → relation_witness_compatible m x I τ → lowering_eq_inv_smul_raising m R f →
  is_dependent_over_set (F R) (MvPowerSeries.coeff (.single b 1) (τ f))
def multivariate_polynomial_condition_14 : Prop := ∀ (T : CompatibleLevelOperators) (m : T.PadicComplexRealization) R (E : Finset T.R), (∀ f ∈ E, lowering_eq_inv_smul_raising m R f) →
  ∃ A, ValuationLinearAlgebra.Ari_100 m A ∧ (∀ f ∈ E, f ∈ T.exists_base_coordinates_of_galois_stable_line A) ∧ A.relIndex m.Γ ∣ R.factorial ^ E.card

end PolynomialMethods.M
