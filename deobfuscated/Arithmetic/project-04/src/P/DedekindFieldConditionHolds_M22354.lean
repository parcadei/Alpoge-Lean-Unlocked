module
public import P.NumberFieldCondition_M73365
public import P.ExistsPolynomialWithCoeffsInIdeal_M80859
public import P.ModularFamilyCoefficientIdealCondition_M90476

@[expose] public section

namespace Corollaries_1

theorem dedekind_field_condition_holds : number_field_dedekind_condition := by
  intro A _ _ I N a c f hN hf hc he
  exact ModularForm.exists_polynomial_with_coeffs_in_ideal I hN hf hc he

theorem number_field_condition_holds_2 : number_field_condition := by
  intro A _ _ I ι _ F N b c hN hF hc he k
  exact ModularForm.fourier_ideal_of_permuted_family I hN hF hc he k

theorem dedekind_field_condition_holds_13 : dedekind_domain_and_field_condition := by
  intro A _ _ I N a b c f hN hτ hσ hc he
  exact ModularForm.bivariate_q_expansion_ideal I hN hτ hσ hc he

end Corollaries_1
