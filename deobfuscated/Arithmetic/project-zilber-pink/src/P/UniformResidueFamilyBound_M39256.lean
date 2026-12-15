module
public import P.InvariantPairApproximation_M30483
public import P.ProjectionSumEqZero_M98436
public import P.FinsetSumMemCone_M24116

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.ShrinkingBallSystem
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

open Classical in
theorem uniform_residue_family_bound {ν : Type} [Fintype ν] [DecidableEq ν] (P : Nat.Primes) (n : ℕ)
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (ha : ∀ i, nonnegative_function_family_bound n (a i))
    (E : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n)) (hE : siegel_uniformization_1 fun o i => E i o)
    (reindex_coefficients : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ reindex_coefficients, a i = 0) :
    (prime_power_fiber_scaling_finset_sum Finset.univ fun γ => prime_power_fiber_scaling_finset_sum Finset.univ fun τ' =>
        if (γ, τ') ∈ reindex_coefficients then w.exists_derivation_over_algebraic_extension.con_100 P n (a (γ, τ')) (E (γ, τ')) else 0) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P n (a i) (E i) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · have h_loc_10509 := com_125.uniformization_coord hE
    obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar (com_125.joint_observable_of_uniformization hE)
      (x := fun i => sum_filtration_increments (w.exists_derivation_over_algebraic_extension.sys P h7) n (a i) (E i))
      fun i => ⟨(com_125.Cone.equivariant_sum_filtration_increments (w.exists_derivation_over_algebraic_extension.sys P h7) (ha i)).preserved_under_nonneg_shift _ (h_loc_10509 i),
        (com_125.Cone.equivariant_sum_filtration_increments (w.exists_derivation_over_algebraic_extension.sys P h7) (ha i)).eqv.exists_base_coordinates_of_galois_stable_line (h_loc_10509 i)⟩
    have h_loc_9307 : (w.exists_derivation_over_algebraic_extension.core P).exi_102 0 = 0 := by
      have h := com_125.Core.map_finset_sum_2 (w.exists_derivation_over_algebraic_extension.core P) (∅ : Finset Unit) (fun _ => 0)
      simpa [prime_power_fiber_scaling_finset_sum] using h
    have hif : ∀ i, (if i ∈ reindex_coefficients then w.exists_derivation_over_algebraic_extension.con_100 P n (a i) (E i) else 0) =
        (w.exists_derivation_over_algebraic_extension.core P).exi_102 (sum_filtration_increments (w.exists_derivation_over_algebraic_extension.sys P h7) n (a i) (E i)) := by
      intro i
      simp only [com_125.FlatUltrafilterModel.con_100, dif_pos h7]
      split_ifs with hi
      · rfl
      · rw [ha0 i hi, com_125.Cone.sum_filtration_increments_zero_1 (w.exists_derivation_over_algebraic_extension.sys P h7) (h_loc_10509 i), h_loc_9307]
    have combine_arithmetic_bounds : (fun γ => prime_power_fiber_scaling_finset_sum Finset.univ fun τ' =>
        if (γ, τ') ∈ reindex_coefficients then w.exists_derivation_over_algebraic_extension.con_100 P n (a (γ, τ')) (E (γ, τ')) else 0) =
        fun γ => (w.exists_derivation_over_algebraic_extension.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => sum_filtration_increments (w.exists_derivation_over_algebraic_extension.sys P h7) n (a (γ, τ')) (E (γ, τ'))) := by
      funext γ
      rw [com_125.Core.map_finset_sum_2 (w.exists_derivation_over_algebraic_extension.core P)]
      exact finset_sum_character_congr_1 fun τ' _ => hif (γ, τ')
    rw [combine_arithmetic_bounds, ← com_125.Core.map_finset_sum_2 (w.exists_derivation_over_algebraic_extension.core P)]
    have hr : (fun i => w.exists_derivation_over_algebraic_extension.con_100 P n (a i) (E i)) =
        fun i => (w.exists_derivation_over_algebraic_extension.core P).exi_102 (sum_filtration_increments (w.exists_derivation_over_algebraic_extension.sys P h7) n (a i) (E i)) := by
      funext i
      simp only [com_125.FlatUltrafilterModel.con_100, dif_pos h7]
    rw [hr, ← com_125.Core.map_finset_sum_2 (w.exists_derivation_over_algebraic_extension.core P)]
    congr 1
    rw [← com_125.Cone.LocalResidueMeasures.sum_character_product hK Finset.univ Finset.univ (fun q => hmem q),
      Finset.univ_product_univ]
  · have hz : ∀ i, w.exists_derivation_over_algebraic_extension.con_100 P n (a i) (E i) = 0 := fun i => by
      simp only [com_125.FlatUltrafilterModel.con_100, dif_neg h7]
    simp only [hz, ite_self, com_125.finset_sum_character_zero_1]

end com_125.Field.Quantitative_1.ShrinkingBallSystem
