import P.EliminationDataOfArithmeticAction_M88968
import P.MatrixRelationCombine_M33562

set_option autoImplicit false
namespace ArithmeticAlgebra.GradedPolynomialFractions
open finite_scale_index ArithmeticMatrix
theorem deriv_eval_along_curve (pd : fib_100.matrix_function_bound) (F : ℕ → ℕ) (g : PolynomialMethods.GradedFractionGenerators F) : matrix_ring_condition F := fun D D' R a b =>
  let ⟨E, e, h⟩ := pd D D'; ⟨E, e, h, height_growth_of_le_1 (ArithmeticAlgebra.IntegerMatrix.height_bounds_add h a b) (PolynomialMethods.K.o097893 (PolynomialMethods.K.product_coordinate_model_of_automorphic_norm g a.1) (R + R) 1)⟩
theorem polynomial_condition_of_quasiperiodic_lifts (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (y : FiberAnalyticHypotheses) (l1 : analytic_regularity_hypothesis_3) (g_of_lefschetz_and_symmetric_operators : is_admissible_matrix.arithmetic_level_condition 8) (al : AlgebraicPolynomials.arithmetic_polynomial_degree_condition_2 8)
    (fa : ∀ S, is_admissible_theta_system S → ∀ g M, differentiable_function_integral_estimate.Ari_100 8 g M → ∀ i : FiniteRelationWitnesses g M, Nonempty (IsQuasiperiodicLift S i)) : valuation_and_frame_transfer :=
  quasiperiodic_lift_criterion a x y l1 g_of_lefschetz_and_symmetric_operators al fa (deriv_eval_along_curve y.pd)
end ArithmeticAlgebra.GradedPolynomialFractions
