import P.ExistsBoundedAnnihilatorOfAeval_M19977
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
variable {U V : RingExtensionWithParameters p W m} {σ : W →+* W}
local notation "mk" => Ideal.Quotient.mk
namespace PrimeAdicLiftingHypotheses
variable (K : PrimeAdicLiftingHypotheses p H μ) (ok : a.AffineRelationSystem p H μ ⊤)
include K ok
variable (el : polynomial_integrality_principle) (eval_sum_smul_basis : mv_polynomial_integrality) (w : FourierJacobiConditions p W) (affine_lie_morphism_of_torsion_fixed : Lift p σ)
include el eval_sum_smul_basis w affine_lie_morphism_of_torsion_fixed
end PrimeAdicLiftingHypotheses
theorem ring_condition_of_integrality (el : polynomial_integrality_principle) (eval_sum_smul_basis : mv_polynomial_integrality) : ideal_representation_condition := finite_scale_index.period_coordinate_list.differential_valuation_extension_condition.up ( weighted_basis_bound_of_adic_lifting fun _ _ _ _ _ _ _ K _ _ _ _ ok _ _ e _ _ w affine_lie_morphism_of_torsion_fixed => by
  subst e
  exact ⟨K.exists_compatible_lift_zero ok el eval_sum_smul_basis w affine_lie_morphism_of_torsion_fixed, fun _ I => ⟨K.exists_compatible_lift_of_automorphism el eval_sum_smul_basis w affine_lie_morphism_of_torsion_fixed I, fun _ _ _ z _ => K.projection_sum_independent_of_basis ok I z⟩⟩)
end finite_scale_index.period_coordinate_list.polynomial_differentiation_condition_1
