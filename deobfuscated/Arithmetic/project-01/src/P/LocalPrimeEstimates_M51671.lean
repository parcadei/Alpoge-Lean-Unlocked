import P.NumberFieldMeasureHypothesis_M92620

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets w_arith.AllDegreesForm_1.EquivariantRadialContraction

namespace local_prime_bounds

theorem weight_nonneg_of_depth_bound {F : Type} [Field F] [NumberField F] (ℓ : Nat.Primes) (a : 𝓞 F) :
    0 ≤ Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) :=
  mul_nonneg (Real.log_natCast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end local_prime_bounds

open local_prime_bounds in
theorem local_prime_estimates : local_prime_bounds := by
  intro le valuation_implication A q a U U' ha
  have hsum := (valuation_implication A.F q a ha).1
  have hrel : 0 ≤ Con_101.rel U U' := Con_101.rel_nonneg U U'
  refine ⟨?_, ?_⟩
  · unfold PrimeLocalModels.prime_pair_weight_2
    exact Finset.sum_nonneg fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [hsum, Finset.sum_mul]
    unfold PrimeLocalModels.prime_pair_weight_2
    calc _ ≤ ∑ ℓ ∈ (number_field_zeta_condition.ResidueDerivationData.ultrametric_theta_torsion_criterion (Algebra.norm ℤ a).natAbs).erase q,
            Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F) * Con_101.rel U U' := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le A ℓ a U U' ha) (Real.log_natCast_nonneg _)
      _ ≤ _ := by
          convert Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset q _)
            (fun ℓ _ _ => mul_nonneg (weight_nonneg_of_depth_bound ℓ a) hrel)

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
