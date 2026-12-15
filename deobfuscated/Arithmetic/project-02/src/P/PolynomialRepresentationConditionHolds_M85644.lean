import P.ExistsUniformModelThreshold_M90124

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients

theorem polynomial_representation_condition_holds : polynomial_representation_condition := by
  intro σ K _ S F R hR hRS hne_107
  obtain ⟨G, rfl⟩ := hne_107
  have hF : F ≠ 0 := left_ne_zero_of_mul hR
  have hG : G ≠ 0 := right_ne_zero_of_mul hR
  rw [MvPolynomial.mem_supported] at hRS ⊢
  intro i hi
  apply hRS
  rw [Finset.mem_coe, mem_vars_iff_degreeOf_ne_zero] at hi ⊢
  rw [degreeOf_mul_eq hF hG]
  omega

end w_arith.MultivariatePolynomialCoefficients
