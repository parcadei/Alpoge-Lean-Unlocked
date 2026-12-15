import P.TendstoOfFlatValuationTransfer_M00576
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.PrimeIntegralCondition_M23623
import P.IdealCondition_M32157
import P.IrreducibilityBoundsOfStandardGrowth_M12420
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.MonotoneOrbitBounds
open Matrix BoundedLieFiltration Filter
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l m m' p : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {a : ScaledLaurentMonomialData n m R} {a' : ScaledLaurentMonomialData n m' R'} {I J : Ideal A} {x x' x'' : R →+* A} {Y Y' : transform_compatible n A} {π : A}
theorem eventual_prime_determinant_bound (ty : matrix_ideal_condition_2) (nat : matrix_ideal_condition_1) (exists_congruent_lift_of_small_coordinates : ideal_matrix_condition_1) : weighted_basis_bound_spec (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 3)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun p _ _ H μ Λ _ => PrimeAdicLiftingHypotheses p H μ Λ := fun n l H s => by
  obtain ⟨c0, p0, h0⟩ := irreducibility_bounds_of_standard_growth s
  obtain ⟨c1, -, h1⟩ := ty n l H s
  obtain ⟨c2, -, h2⟩ := nat n l H s
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, h3⟩ := exists_congruent_lift_of_small_coordinates n l H s
  exact ⟨c0 + c1 + c2 + curve_point_vanishing_of_fiber_hypotheses, by omega, fun Λ p μ hp c w => ⟨⟨hp, (h0 p μ hp (by omega) w).1⟩, (h0 p μ hp (by omega) w).2,
    h1 Λ p μ hp (by omega) w, h2 Λ p μ hp (by omega) w, h3 Λ p μ hp (by omega) w⟩⟩
variable (K : PrimeAdicLiftingHypotheses p H μ Λ) (o : a.AffineRelationSystem p H μ Λ) (d : BoundedMatrixComparison p I π)
include K o d
omit K o d
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} [Fact p.Prime] (e : RationalMatrixAlgebraConditions D C p) {M : ℕ} {c : integral_matrix_polynomial_bound.AnalyticLocalSection e.w C e.s M}
omit e in
theorem prime_integrality_of_congruent_lifts (ty : matrix_ideal_condition_2) (nat : matrix_ideal_condition_1) (exists_congruent_lift_of_small_coordinates : ideal_matrix_condition_1) : prime_integrality_condition_2 := fun D C g _ => (eventual_prime_determinant_bound ty nat exists_congruent_lift_of_small_coordinates _ _ g.H g.hH.1).projective_point_condition_mono fun _ h => ⟨h.1, by
  rintro p _ e rfl c M a m
  exact ⟨exists_lift_of_mem e m, fun φ f => ⟨affine_relations_of_lift e m f, fun φ' f' A _ ψ x G => controlled_fiber_of_oscillation e (h.2 ⊤ p _ Fact.out c (finsupp_weight_bound e.toHomogeneousMonomialCircuit)) m f f'⟩⟩⟩
end finite_scale_index.RankedValueSpace.MonotoneOrbitBounds
