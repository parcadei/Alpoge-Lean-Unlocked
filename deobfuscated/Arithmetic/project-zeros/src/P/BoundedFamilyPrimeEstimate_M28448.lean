module

public import P.ConfigurationMapNormalization_M98452
import P.ConeOfNonnegativeFamily_M90789
import P.MeasurableBoundedOfFamilyBound_M74270
import P.PrimePowerLiftConditionReindex_M74183
import P.ExistsRelationWithNonzeroConstant_M07851
import P.DisjointAverageNormDistBounds_M28661
import P.MatrixFamilyPairingComm_M10674

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.AdelicIntegration_5.LocalEquivariantData.NumberFieldReductionBounds
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem bounded_family_prime_estimate (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) (P : Nat.Primes) {ν ν' : Type} [Fintype ν] [Fintype ν']
    {n n' : ℕ} {A : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {A' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hA : ∀ i, nonnegative_function_family_bound n (A i)) (hA' : ∀ i, nonnegative_function_family_bound n' (A' i))
    {E : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n)} {E' : ν' × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n')}
    {V : ν → characteristic_locus → 𝓞 L} {V' : ν' → characteristic_locus → 𝓞 L} {ε ε' : ℝ} (hE : w.prime_power_approximation_1 P n ε E V) (hle_121 : w.prime_power_approximation_1 P n' ε' E' V') :
    0 ≤ matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P n (A i) (E i))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P n' (A' i) (E' i)) := by
  classical
  have h_loc_1940 : siegel_uniformization_1 fun o i => E i o := hE.1
  have h_ne_zero_1026 : siegel_uniformization_1 fun o i => E' i o := hle_121.1
  have h_loc_24041 : ∀ i, siegel_uniformization_1 (E i) := (Ari_102.PrimeLocalAnalysis.joint_iff_marginals_and_independence.mp h_loc_1940).1
  have h_loc_13117 : ∀ j, siegel_uniformization_1 (E' j) := (Ari_102.PrimeLocalAnalysis.joint_iff_marginals_and_independence.mp h_ne_zero_1026).1
  have single : ∀ i j, 0 ≤ matrix_family_bilinear_form (w.exists_derivation_over_algebraic_extension.con_100 P n (A i) (E i)) (w.exists_derivation_over_algebraic_extension.con_100 P n' (A' j) (E' j)) := by
    intro i j
    simp only [com_125.FlatUltrafilterModel.con_100]
    split_ifs with h
    · rw [((w.exists_derivation_over_algebraic_extension.core P).preserves_pairing_and_invariant _ _).1]
      exact com_125.Cone.pairing_increments_nonneg _ (hA i) (h_loc_24041 i)
        ((com_125.Cone.ResidueMeasure_2.bounded_sum_filtration_increments_1 _ (hA' j) (h_loc_13117 j)).parameter_condition_of_local (h_loc_13117 j).1)
    · simp
  set u := fun i => w.exists_derivation_over_algebraic_extension.con_100 P n (A i) (E i)
  set v := fun j => w.exists_derivation_over_algebraic_extension.con_100 P n' (A' j) (E' j)
  calc (0 : ℝ) ≤ ∑ i, ∑ j, matrix_family_bilinear_form (u i) (v j) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => single i j
    _ ≤ ∑ i, matrix_family_bilinear_form (u i) (prime_power_fiber_scaling_finset_sum Finset.univ v) := Finset.sum_le_sum fun i _ => sum_bilinear_form_le _ _ _
    _ = ∑ i, matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ v) (u i) := Finset.sum_congr rfl fun i _ => matrix_family_pairing_comm _ _
    _ ≤ matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ v) (prime_power_fiber_scaling_finset_sum Finset.univ u) := sum_bilinear_form_le _ _ _
    _ = matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ u) (prime_power_fiber_scaling_finset_sum Finset.univ v) := matrix_family_pairing_comm _ _

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.AdelicIntegration_5.LocalEquivariantData.NumberFieldReductionBounds
