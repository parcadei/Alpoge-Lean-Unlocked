import P.NumberFieldMeasureHypothesis_M03082

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace PrimesAbove

theorem prime_local_pairing_nonneg (A : MaskedCoefficientBounds) (q : Nat.Primes) {S T : A.M.Sub Unit}
    (h : Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.prime_local_discrepancy ℓ S T) : 0 ≤ A.B.prime_local_pairing q S T := by
  have h' : Real.log q * A.B.prime_local_discrepancy q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.prime_local_discrepancy ℓ S T := by
    have h'' := h.sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rwa [Finset.sum_singleton] at h''
  unfold PrimeLocalModels.prime_local_pairing PrimeLocalModels.exists_padic_embedding
  linarith

end PrimesAbove

theorem number_field_prime_condition_of_measure (deg : ArithmeticPrimeBounds.number_field_measure_degree_condition) (summable : ArithmeticPrimeBounds.number_field_measure_hypothesis)
    (h_arg_12879 : ArithmeticPrimeBounds.local_mass_supermodular_up_to_discrepancy) : residue_value_join_meet_inequality := by
  intro A q n S T hS hT
  refine ⟨PrimesAbove.prime_local_pairing_nonneg A q (summable A S T hS hT), ?_⟩
  have exists_weighted_homogeneous_monic_relation := deg A S T hS hT
  have hb := mul_le_mul_of_nonneg_left (h_arg_12879 A q S T n hS hT) (Real.log_natCast_nonneg (q : ℕ))
  unfold MaskedCoefficientBounds.projective_residue_value PrimeLocalModels.prime_local_pairing
  linarith [hb, exists_weighted_homogeneous_monic_relation]

end w_arith.AllDegreesForm_1.EquivariantRadialContraction
