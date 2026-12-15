module
public import P.SplitPolynomialVariables_M12160

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.Pol_100
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Pol_100

def polynomial_specialization_condition_51 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ),
  ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι ℤ) (MvPolynomial ι ℤ),
    ∀ k j : {i // i ∉ T}, D k (ρ j) = if k = j then (complementary_jacobian T ρ).det else 0

def multivariate_relation_condition_13 : Prop := polynomial_support_condition_8 → polynomial_specialization_condition_51 → polynomial_elimination_condition_2 →
  polynomial_coefficient_condition_3 → univariate_specialization_condition_2 → polynomial_elimination_condition_51

end w_arith.Variants_1.residue_model_polynomial_vector_condition.Pol_100
