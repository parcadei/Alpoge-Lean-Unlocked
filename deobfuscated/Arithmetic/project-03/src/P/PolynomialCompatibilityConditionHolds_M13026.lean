import P.ExistsUniformModelThreshold_M90124

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients

theorem polynomial_compatibility_condition_holds : polynomial_compatibility_condition := by
  intro L σ _ _ v wed_100
  have h := wed_100.cardinalMk_le_trdeg
  rw [← (MvPolynomial.optionEquivLeft L σ).trdeg_eq, MvPolynomial.trdeg_of_isDomain] at h
  simp [Cardinal.mk_fintype] at h

end w_arith.MultivariatePolynomialCoefficients
