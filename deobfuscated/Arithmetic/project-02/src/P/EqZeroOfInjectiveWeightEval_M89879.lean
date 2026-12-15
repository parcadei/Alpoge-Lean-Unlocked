import P.ModelLiftingPrinciples_M83199

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.curve_open_pair_data.PolynomialDomain

open w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1

variable {R : Type} [CommRing R] [IsDomain R]

theorem eq_zero_of_injective_weight_eval (hK : integral_field_extension_condition_2) {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart R} {X : Fin 3 → R⸨X⸩}
    (hP : chart_series_condition δ G X) {n : ℕ} {H : CommonFormallyEtaleHypersurfaceChart R} (hH : H.IsHomogeneous n) (exists_weighted_homogeneous_monic_relation : degreeOf 2 H < δ)
    (h0 : aeval X H = 0) : H = 0 := by
  obtain ⟨Q, rfl⟩ := hK δ R G X hP n H hH h0
  by_contra eva_108
  rw [degreeOf_mul_eq (left_ne_zero_of_mul eva_108) (right_ne_zero_of_mul eva_108)] at exists_weighted_homogeneous_monic_relation
  have hmem : Finsupp.single 2 δ ∈ G.support := by
    rw [mem_support_iff, hP.2.2.1]
    exact one_ne_zero
  have hG : δ ≤ degreeOf 2 G := by simpa using monomial_le_degreeOf 2 hmem
  omega

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.curve_open_pair_data.PolynomialDomain
