module
public import P.WeightedLinearOperator_M29572

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.FixedPairDecomposition
open Polynomial

namespace bivariate_evaluation

theorem eval_comp_first_variable {S : Type} [CommRing S] [Algebra ℚ S] (s t : S) :
    (MvPolynomial.aeval ![s, t]).toRingHom.comp (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) =
      eval₂RingHom (algebraMap ℚ S) s := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp
  · simp

end bivariate_evaluation

theorem bivariate_evaluation_holds : bivariate_evaluation := by
  intro S _ _ G s t
  have h := Polynomial.hom_eval₂ G (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.aeval ![s, t]).toRingHom (MvPolynomial.X 1)
  rw [bivariate_evaluation.eval_comp_first_variable] at h
  simpa [weighted_linear_operator] using h

end w_arith.PolynomialMeasure_10.FixedPairDecomposition
