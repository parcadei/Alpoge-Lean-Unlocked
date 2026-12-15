import P.MatrixBoundsOfEntrywiseApprox_M46520
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.IdealCondition_M32157
import P.WeightedBasisOfAdicCompleteness_M53486
import P.WeightedBasisBoundSpecialization_M09041
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.BoundedLieFiltration
open Matrix MvPowerSeries
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l p m : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A R : Type} [CommRing A] [CommRing R] {a : ScaledLaurentMonomialData n m R}
theorem weighted_basis_bound_of_ideal_matrix (ty : matrix_ideal_condition_2) (fb : ideal_condition) (exists_congruent_lift_of_small_coordinates : ideal_matrix_condition_1) : weighted_basis_bound_spec (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 3)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun p _ _ H μ Λ _ => AdicLiftingConditions p H μ Λ := finite_scale_index.RankedValueSpace.weighted_basis_bound_spec.up (
  weighted_basis_bound_specialization ty (weighted_basis_bound_specialization fb (weighted_basis_bound_specialization exists_congruent_lift_of_small_coordinates (weighted_basis_of_adic_completeness fun _ _ _ _ _ _ _ hp o E exists_congruent_lift_of_small_coordinates fb ty => ⟨⟨hp, o⟩, E, fun m R _ a k =>
    ⟨ty m R a k, fb m R a k, fun A _ I π x h => (exists_congruent_lift_of_small_coordinates m R a k A I π x h).1⟩⟩))))
namespace AdicLiftingConditions
variable (W : AdicLiftingConditions p H μ Λ) (o : a.AffineRelationSystem p H μ Λ)
include W
include o
end AdicLiftingConditions
theorem ideal_bound_of_prime_condition (ty : matrix_ideal_condition_2) (fb : ideal_condition) (exists_congruent_lift_of_small_coordinates : ideal_matrix_condition_1) (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) : ideal_matrix_condition_2 := finite_scale_index.RankedValueSpace.universal_family_condition.up ( weighted_basis_bound_specialization (weighted_basis_bound_of_ideal_matrix ty fb exists_congruent_lift_of_small_coordinates) (weighted_basis_of_adic_completeness fun p _ _ _ _ _ _ hp _ _ W _ _ _ a o
    A _ m' φ₀ φ x₀ G₀ G k₀ w r b wn shifted_commutator_sandwich_eq_zero c => by
  obtain ⟨s, ⟨f, t⟩, u⟩ := W.move o w.1 w.2.1 (fun a h => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    (IsReduced.eq_zero _ ⟨p, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h)⟩))) b (eventually_comap_eq wn _) shifted_commutator_sandwich_eq_zero c
  obtain ⟨z, ⟨f', e1, e2⟩, u'⟩ := W.invariant_siegel_family_of_exp_action o zero_free_polydisc_iff_ring_bifiltration w wn f
  refine ⟨z, ⟨f'.1, f'.2.1, f'.2.2, e1 ▸ e2 ▸ t⟩, fun y ⟨mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2⟩ => ?_⟩
  have := Prod.ext_iff.1 (u (_, _) ⟨invariant_family_map ⟨mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ constantCoeff (constant_coeff_comp_frobenius zero_free_polydisc_iff_ring_bifiltration hp w).symm, distinguished_value_2⟩)
  exact u' y ⟨⟨mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩, this⟩))
end finite_scale_index.RankedValueSpace.BoundedLieFiltration
