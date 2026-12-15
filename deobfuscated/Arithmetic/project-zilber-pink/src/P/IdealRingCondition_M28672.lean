import P.BifiltrationAndDerivCompatibilityOfOve_M13008
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.EventualPrimeDeterminantBound_M01716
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
variable {s : ℤ} {c : A} {u : transform_compatible n A} {ν : Fin l → ℤ}
theorem ideal_ring_condition : compatible_matrix_locus_of_period_pair := finite_scale_index.period_coordinate_list.differential_valuation_extension_condition.up ( weighted_basis_bound_of_adic_lifting fun _ _ _ _ _ _ _ K _ _ _ _ _ _ _ _ _ _ w affine_lie_morphism_of_torsion_fixed _ I _ _ _ _ _ P h_loc_24047 f =>
  ⟨K.exists_bounded_endomorphism_factorization I.ok.1 P I.ok.2.2 f, fun _ q _ h => have := P.2
    (K.adic_lift_of_frobenius_compatibility I.ok.1 P I.ok.2.2 f q w.2.1 (eq_of_adic_matrix_bounds (mem_span_singleton_self _) (exists_pow_congruent_mod_prime w) (frobenius_lifts_congruent h_loc_24047 affine_lie_morphism_of_torsion_fixed)) h).2⟩)
end finite_scale_index.period_coordinate_list.polynomial_differentiation_condition_1
