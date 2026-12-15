import P.NormKroneckerEqMul_M60232
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.IdealRepresentationCondition_M79009
import P.IdealConditionHolds_M07310
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.polynomial_differentiation_condition_1
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration
open finite_scale_index.SelfAdjointLieProjection (SplitAdicFrameConditions local_condition_of_mem_1 self_adjoint_lie_projection_map_1 differential_transition_mul frobenius_lifts_congruent witt_lift_of_coordinate_congruence bounded_matrix_comparison_of_odd_prime differential_transform_identity SplitInvariantFrame eq_zero_of_mem_all_ideal_powers)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ Λ' : growth_subalgebra.IntegralLieBracketBasis l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : ScaledLaurentMonomialData n m R} {b : ScaledLaurentMonomialData n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : transform_compatible n A}
  {Z Z' : complex_coordinate_condition n A}
theorem eventual_prime_determinant_bound (s : growth_subalgebra.Std H) : PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds n).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds l).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds H))) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 3) PolynomialMethods.Y.WeightedIrreducibilityBounds fun c => 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → PrimeAdicLiftingHypotheses p H μ := by
  obtain ⟨c, c0, h⟩ := irreducibility_bounds_of_standard_growth s
  obtain ⟨c1, -, h1⟩ := finite_scale_index.SelfAdjointLieProjection.ideal_condition_holds _ _ H s
  obtain ⟨c2, -, h2⟩ := finite_scale_index.SelfAdjointLieProjection.ideal_matrix_condition_holds _ _ H s
  refine ⟨c + c1 + c2, by omega, fun p μ hp u w => ?_⟩
  obtain ⟨o, E⟩ := h p μ hp (by omega) w
  refine ⟨hp, by omega, fun P => E _ _ P.2 (mem_span_singleton_self _), fun {A _ Λ g} P h => ?_, fun ok P affine_lie_morphism_of_torsion_fixed f =>
    (((h1 _ p μ hp (by omega) w _ _ _ ok _ _ _ P affine_lie_morphism_of_torsion_fixed).2 _ f).imp_right And.left), fun ok P z x =>
    (h2 _ p μ hp (by omega) w _ _ _ ok _ _ _ x (bounded_matrix_comparison_of_odd_prime hp (by omega) P)).1 _ z⟩
  have E := E _ _ P.2 (mem_span_singleton_self _)
  have log_height_ratio_le : IsUnit (2 * 3 : A) := by convert E.log_height_ratio_le using 1; norm_num
  have γ : growth_subalgebra.PairedRepresentationBounds H A := ⟨isUnit_of_mul_isUnit_left log_height_ratio_le, isUnit_of_mul_isUnit_right log_height_ratio_le, E.k, fun i hi => by
    have := congrArg (Int.castRingHom A).mapMatrix (s.mem_of_coordinate_extension i hi)
    rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from growth_subalgebra.coeff_derivative_recurrence i] at this
    rw [growth_subalgebra.coeff_derivative_recurrence]; exact this⟩
  obtain ⟨g', -, e⟩ := growth_subalgebra.binary_lie_comparison_property.exists_right_inverse_mem γ h
  exact ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse e), growth_subalgebra.binary_lie_comparison_property.parabolic_lie_automorphism_of_mem γ h⟩, fun i j z => by_contra fun c =>
    z (growth_subalgebra.binary_lie_comparison_property.mem_homogeneous_monomial_circuit_1 h i j c)⟩
theorem weighted_basis_bound_of_adic_lifting {Q : ∀ (_ : ℕ) {n l : ℕ}, WeightedLieBasis n l → (Fin l → ℤ) → growth_subalgebra.IntegralLieBracketBasis l → ℕ → Prop}
    (h : ∀ p n l (H : WeightedLieBasis n l) μ Λ c, PrimeAdicLiftingHypotheses p H μ → Q p H μ Λ c) : weighted_basis_bound_spec (h_arg_2719 := (Nat.mul 30 (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 4))) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) Q :=
  fun n l H s => (eventual_prime_determinant_bound s).projective_point_condition_mono fun c a => ⟨a.1, fun Λ p μ hp b w => h p n l H μ Λ c (a.2 p μ hp b w)⟩
namespace PrimeAdicLiftingHypotheses
variable (K : PrimeAdicLiftingHypotheses p H μ) (ok : a.AffineRelationSystem p H μ Λ) (P : comm_ring_condition p A)
include K ok P
end PrimeAdicLiftingHypotheses
theorem compatible_matrix_locus_of_controlled_fiber_maps : compatible_matrix_locus_of_controlled_fiber_maps_1 := finite_scale_index.RankedValueSpace.universal_family_condition.up ( weighted_basis_bound_of_adic_lifting fun _ _ _ _ _ _ _ K _ _ _ _ ok _ _ _ _ _ _ _ _ _ _ h_loc_15063 fl f c _ _ _ _ P _ => K.controlled_fiber_map_comparison_1 ok P h_loc_15063 fl f c)
end finite_scale_index.period_coordinate_list.polynomial_differentiation_condition_1
