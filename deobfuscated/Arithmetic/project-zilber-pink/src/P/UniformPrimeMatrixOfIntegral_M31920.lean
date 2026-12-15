import P.AlgebraicIndependentOfAdjoinEqTop_M14407
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.EventualPrimeDeterminantBound_M09601
import P.BoundedAnalyticChartCondition_M95365
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.MonotoneOrbitBounds
open Matrix BoundedLieFiltration K A
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses AnalyticLocalSection)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p d M M' M'' : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p} {P Q : WittCoordinateLift e} {α : transform_compatible D.n ℚ} {η : transform_compatible D.n (EventuallyRingHom p)}
  {a : AnalyticLocalSection e.w C e.s M} {b : AnalyticLocalSection e.w C e.s M'} {c c' : AnalyticLocalSection e.w C e.s 3} {h h' : transform_compatible e.s.N ℂ} {φ : b.R →+* a.R} {Γ : transform_compatible e.s.N a.R}
theorem uniform_prime_matrix_of_integral (ty : matrix_ideal_condition_2) (nat : matrix_ideal_condition_1) (exists_congruent_lift_of_small_coordinates : ideal_matrix_condition_1) (fb : ideal_condition) (weighted_projectors_mul_inverse : growth_subalgebra.valuative_ideal_condition) (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (red : prime_integral_condition) : uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 12)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun e _ => AdicFiberLiftingHypotheses e := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := eventual_prime_determinant_bound ty nat exists_congruent_lift_of_small_coordinates _ _ g.H g.hH.1
  obtain ⟨c2, -, h2⟩ := fb _ _ g.H g.hH.1
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, h3⟩ := bounded_analytic_chart_condition weighted_projectors_mul_inverse g.hH.1
  obtain ⟨integer_ring_criterion_of_saturation, -, h4⟩ := red D C g s
  refine ⟨c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation, by omega, ?_⟩
  rintro p _ e rfl l
  obtain ⟨-, r1, r2⟩ := h4 p e rfl (by omega)
  have w := exists_bounded_degree_coefficients.2 p e.toLoc
  exact ⟨fun Λ => h1 Λ p _ prod_vars_is_homogeneous (by omega) (finsupp_weight_bound e.toHomogeneousMonomialCircuit), fun M a m x => (h2 ⊤ p _ prod_vars_is_homogeneous (by omega) (finsupp_weight_bound e.toHomogeneousMonomialCircuit) _ _ _ (projective_chart_valuation_estimate m) _ _ x
    w.2.1 w.2.2.2.1).imp_right fun k G u => ⟨(k G u).1, (k G u).2.2⟩, ⟨curve_point_vanishing_of_fiber_hypotheses, h3, is_unit_factorial_of_lt_prime prod_vars_is_homogeneous (by omega) w.2.1⟩, exists_bounded_degree_coefficients,
    fun P c x h u η m => ⟨(r2 P c x h u).1 η m, (r2 P c x h u).2.2.2.2 η m⟩, fun P Q r => ((r1 P Q).2 r).2.2⟩
variable (E : AdicFiberLiftingHypotheses e)
include E
end finite_scale_index.RankedValueSpace.MonotoneOrbitBounds
