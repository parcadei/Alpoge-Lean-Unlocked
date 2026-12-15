import P.TransferDerivationBounds_M89527
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ThetaFieldPolynomialCondition_M18965
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.has_prescribed_valuation_exponents
open Matrix Finset IsHypersurfacePresentation finite_scale_index.L Complex
open integral_matrix_polynomial_bound (Frame AnalyticLocalSection Over WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open RankedValueSpace (RationalMatrixAlgebraConditions transform_compatible_at SelfAdjointLieProjection ControlledFiberMap differential_family_bound dist_le_of_observable_family_close RingBifiltration valuation_transform_condition differential_transform_compatible)
variable {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ}
section
variable {s : integral_matrix_polynomial_bound.ValuativeRankOneBounds} {E : Matrix (Fin s.N) (Fin D.n) ℂ}
variable (F : Frame s y E)
include F
variable (hy : y ∈ D.X)
include hy
end
variable {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] (e : RationalMatrixAlgebraConditions D C p) {R : Type} [CommRing R]
theorem matrix_criterion_of_split_frame (exists_polynomial_split_frame : RankedValueSpace.polynomial_valuation_condition_13) (exists_bounded_degree_coefficients : RankedValueSpace.automorphic_norm_condition_1) : exists_ring_hom_lift_of_is_unit_jacobian := fun _ _ _ _ => ⟨1, one_pos, fun _ _ e _ _ _ a _ => etale_coordinates_of_unit_jacobian e exists_polynomial_split_frame exists_bounded_degree_coefficients a⟩
end finite_scale_index.has_prescribed_valuation_exponents
