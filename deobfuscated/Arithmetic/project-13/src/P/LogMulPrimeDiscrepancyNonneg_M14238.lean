import P.AuxiliaryCompatibilityCondition_M11260

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace local_meet_comparison

private theorem log_mul_prime_discrepancy_nonneg (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    0 ≤ Real.log ℓ * A.B.prime_local_discrepancy ℓ U U' :=
  mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem term_pairing_nonneg (A : MaskedCoefficientBounds) (U U' : A.M.Sub Unit) : 0 ≤ A.B.exists_padic_embedding U U' :=
  tsum_nonneg fun ℓ => log_mul_prime_discrepancy_nonneg A ℓ U U'

end local_meet_comparison

open local_meet_comparison in
theorem local_meet_of_box (parts : Box.auxiliary_compatibility_condition_1) : local_meet_comparison := by
  obtain ⟨exists_weighted_homogeneous_monic_relation, hsum, h_loc_10644⟩ := parts
  intro A U U' hU hU'
  have hsup := exists_weighted_homogeneous_monic_relation A U U' hU hU'
  have hs := A.growth_filtration_nonpos (A.generated_sublattice_sup hU hU')
  have hi := A.growth_filtration_nonpos (A.generated_sublattice_inf hU hU')
  have h_loc_3846 := term_pairing_nonneg A U U'
  refine ⟨⟨fun ℓ => ENNReal.toReal_nonneg, fun s => ?_⟩, by linarith, by linarith, h_loc_10644 A U U' hU hU'⟩
  have hle : ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_local_discrepancy ℓ U U' ≤ A.B.exists_padic_embedding U U' :=
    (hsum A U U' hU hU').sum_le_tsum s fun ℓ _ => log_mul_prime_discrepancy_nonneg A ℓ U U'
  have heq : ∑ ℓ ∈ s, A.B.prime_local_discrepancy ℓ U U' * Real.log (ℓ : ℕ) = ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_local_discrepancy ℓ U U' :=
    Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
  rw [heq]
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction
