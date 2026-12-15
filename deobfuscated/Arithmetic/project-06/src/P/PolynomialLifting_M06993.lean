module
public import P.MvPolynomialLiftingCondition_M21334

@[expose] public section

noncomputable section
namespace w_arith.ridout_form_condition.ValuationOperatorBounds
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace mv_polynomial_lifting_condition

theorem witt_map_constant_comp_1 {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {σ : Type} {S : Type} [CommRing S] [Algebra K S]
    (φ : MvPolynomial σ K →ₐ[K] S) (θ : WittVector p K) :
    WittVector.map (φ : MvPolynomial σ K →+* S) (WittVector.map (C : K →+* MvPolynomial σ K) θ) =
      WittVector.map (algebraMap K S) θ := by
  ext n
  simp only [WittVector.map_coeff, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

end mv_polynomial_lifting_condition

theorem polynomial_lifting_1 : mv_polynomial_lifting_condition := by
  intro p _ K _ m S _ _ φ θ e
  funext i
  fin_cases i
  · simp [witt_coordinate_lift_of_vector_1, parameter_matrix_2, MultivariatePolynomial_2.arithmeticAction_1, MultivariatePolynomial_2.algebraic_relation_of_cofinite_specializations, Matrix.mulVec, dotProduct, WittCoordinateLift.map, Fin.sum_univ_two]
  · simp [witt_coordinate_lift_of_vector_1, parameter_matrix_2, MultivariatePolynomial_2.arithmeticAction_1, MultivariatePolynomial_2.algebraic_relation_of_cofinite_specializations, Matrix.mulVec, dotProduct, WittCoordinateLift.map, Fin.sum_univ_two,
      mv_polynomial_lifting_condition.witt_map_constant_comp_1]
    ring

end w_arith.ridout_form_condition.ValuationOperatorBounds
