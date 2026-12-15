module
public import P.ThetaLevelEq_M18766
public import P.IntegralityInvariantUnderModification_M41177
public import P.ResidueWeightEqSucc_M71103

@[expose] public section

noncomputable section
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

def residue_backward_orbit (P : Nat.Primes) : ThresholdIndexedPath (prime_field_alg_closure P) :=
  haveI : Fact P.1.Prime := ⟨P.2⟩
  ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (prime_field_alg_closure P) P.1

theorem residue_orbit_initial (P : Nat.Primes) : (residue_backward_orbit P).Q 0 = 1 := by
  simp [ThresholdIndexedPath.Q]

namespace GradedCoefficientSystem
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}
  (Z : GradedCoefficientSystem B ι R)

def transcendental_parameter_1 (c : FixedPairDecomposition M) : TranscendentalParameter (residue_backward_orbit P) R := (Z.restrict_fixed_pair c).backward_orbit_parameter (residue_backward_orbit P) 0

theorem fiber_eq_residue_pair_value (c : FixedPairDecomposition M) (s : OnePoint (prime_field_alg_closure P)) : (Z.transcendental_parameter_1 c).exi_113 s = Z.residue_pair_value_2 c (field_range_le_of_ratios_generate s) := by
  unfold transcendental_parameter_1
  rw [FixedPairDecomposition.specialization_field_range]
  cases s <;> rfl

theorem projective_matrix_estimate (c : FixedPairDecomposition M) (s : OnePoint (prime_field_alg_closure P)) (z : R.F) :
    TranscendentalParameter.estimate_of_single_depth_weight s z (Z.transcendental_parameter_1 c) = (Z.restrict_fixed_pair c).estimate_of_single_depth_weight (projective_point_matrix s) z := by
  unfold transcendental_parameter_1
  rw [FixedPairDecomposition.depth_weight_eq_scaled_quotient, residue_orbit_initial, one_smul, NNReal.coe_one, div_one]
  cases s <;> rfl

theorem coefficient_bound_le_restrict (c : FixedPairDecomposition M) : (Z.transcendental_parameter_1 c).transcendental_parameter_condition ∧ (Z.transcendental_parameter_1 c).coefficient_bound_of_algebraic_independence ≤ (Z.restrict_fixed_pair c).coefficient_bound_of_algebraic_independence := by
  have h := (Z.restrict_fixed_pair c).orbit_coefficient_bound_le_div (Λ := residue_backward_orbit P) 0
  rw [residue_orbit_initial, NNReal.coe_one, div_one] at h
  exact h

theorem one_point_factor_ne_zero (s : OnePoint (prime_field_alg_closure P)) : field_range_le_of_ratios_generate s ≠ 0 := by
  cases s <;> simp [field_range_le_of_ratios_generate]

theorem theta_level_eq_of_ne_zero (c : FixedPairDecomposition M) {p : 𝔽 × 𝔽} (hp : p ≠ 0) : (Z.transcendental_parameter_1 c).exists_computable_theta_level = (c.exi_113 p).exists_computable_theta_level := by
  rw [← TranscendentalParameter.period_action_permutation (Z.transcendental_parameter_1 c) OnePoint.infty, fiber_eq_residue_pair_value]
  exact Z.theta_level_eq_1 c (one_point_factor_ne_zero _) hp

theorem pair_local_tests (c : FixedPairDecomposition M) {p : 𝔽 × 𝔽} (hp : p ≠ 0) : isi_100 (Z.transcendental_parameter_1 c) = isi_100 (c.exi_113 p) := by
  rw [← TranscendentalParameter.integrality_invariant_under_modification_1 (Z.transcendental_parameter_1 c) OnePoint.infty]
  have h : isi_100 ((Z.transcendental_parameter_1 c).exi_113 OnePoint.infty) ^ 2 = isi_100 (c.exi_113 p) ^ 2 := by
    rw [Mri_100.norm_sq_eq_integral_sq, Mri_100.norm_sq_eq_integral_sq, TranscendentalParameter.period_action_permutation, Z.theta_level_eq_of_ne_zero c hp]
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h

end GradedCoefficientSystem
end com_125.Field
