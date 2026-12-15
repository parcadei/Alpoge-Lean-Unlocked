module
public import P.OnePointFactorNeZero_M36251
public import P.EstimateAddLimitLeTranslate_M77331

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

namespace GradedCoefficientSystem
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}
  (Z : GradedCoefficientSystem B ι R)

def scaled_filtration_equivariant_le (c : FixedPairDecomposition M) (k : ℕ) (a₀ : ℝ≥0) : TranscendentalParameter (residue_backward_orbit P) R := ((k : ℝ≥0) * a₀)⁻¹ • Z.transcendental_parameter_1 c

theorem normalized_fiber_eq_inv_smul (c : FixedPairDecomposition M) (k : ℕ) (a₀ : ℝ≥0) (s : OnePoint (prime_field_alg_closure P)) :
    (Z.scaled_filtration_equivariant_le c k a₀).exi_113 s = ((k : ℝ≥0) * a₀)⁻¹ • Z.residue_pair_value_2 c (field_range_le_of_ratios_generate s) := by
  simp only [scaled_filtration_equivariant_le, TranscendentalParameter.polynomial_criterion_smul, Z.fiber_eq_residue_pair_value]

theorem single_depth_weight_bound (c : FixedPairDecomposition M) (k : ℕ) (a₀ : ℝ≥0) (s : OnePoint (prime_field_alg_closure P)) (z : R.F) :
    TranscendentalParameter.estimate_of_single_depth_weight s z (Z.scaled_filtration_equivariant_le c k a₀) = TranscendentalParameter.estimate_of_single_depth_weight s z (Z.transcendental_parameter_1 c) / ((k : ℝ) * a₀) := by
  rw [scaled_filtration_equivariant_le, TranscendentalParameter.single_depth_weight_smul, div_eq_inv_mul]
  push_cast
  ring

theorem normalized_parameter_norm (c : FixedPairDecomposition M) (k : ℕ) (a₀ : ℝ≥0) :
    isi_100 (Z.scaled_filtration_equivariant_le c k a₀) = isi_100 (Z.transcendental_parameter_1 c) / ((k : ℝ) * a₀) := by
  rw [scaled_filtration_equivariant_le, gauss_valuation_smul, div_eq_inv_mul]
  push_cast
  ring

theorem scaled_filtration_parameter (c : FixedPairDecomposition M) (k : ℕ) (a₀ : ℝ≥0) : (Z.scaled_filtration_equivariant_le c k a₀).transcendental_parameter_condition := by
  unfold TranscendentalParameter.transcendental_parameter_condition
  rw [scaled_filtration_equivariant_le, TranscendentalParameter.differential_operator_smul]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (Z.coefficient_bound_le_restrict c).1

theorem normalized_coefficient_bound_eq (c : FixedPairDecomposition M) (k : ℕ) (a₀ : ℝ≥0) :
    (Z.scaled_filtration_equivariant_le c k a₀).coefficient_bound_of_algebraic_independence = (Z.transcendental_parameter_1 c).coefficient_bound_of_algebraic_independence / ((k : ℝ) * a₀) := by
  unfold TranscendentalParameter.coefficient_bound_of_algebraic_independence
  rw [scaled_filtration_equivariant_le, TranscendentalParameter.differential_operator_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, div_eq_inv_mul]
  push_cast
  ring

end GradedCoefficientSystem

end com_125.Field
