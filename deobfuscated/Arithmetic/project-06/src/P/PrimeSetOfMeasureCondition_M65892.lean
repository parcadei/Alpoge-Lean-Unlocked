import P.NumberFieldMeasureHypothesis_M92620

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets w_arith.AllDegreesForm_1.EquivariantRadialContraction

theorem prime_set_of_measure_condition (h : number_field_measure_hypothesis) : number_field_prime_condition_71 := by
  intro A q U U' s hU hU' hq
  have hsum := (h A U U' hU hU').2
  have hle : ∑ ℓ ∈ insert q s, Real.log ℓ * A.B.prime_local_discrepancy ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.prime_local_discrepancy ℓ U U' :=
    hsum.sum_le_tsum _ fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Finset.sum_insert hq] at hle
  unfold PrimeLocalModels.prime_local_pairing PrimeLocalModels.exists_padic_embedding
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
