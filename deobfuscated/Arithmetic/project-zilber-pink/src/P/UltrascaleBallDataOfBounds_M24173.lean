module
public import P.UltrascaleValuationFamily_M97227

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.AdelicIntegration_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ultrascale_ball_data_of_bounds (hH : galois_field_measure_condition L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (measure_eq_2 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : PadicComplexValuation L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (Alg_100 : ν → ℕ) [∀ γ, NeZero (Alg_100 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (uniform_polynomial_criterion_bind : ℝ) (Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind)
      (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω),
      UltrascaleValuationFamily K Alg_100 a Λ X pos ω W →
    ∀ (k : residue_coordinate_space) (is_degree_bound analytic_continuity_principle_1 : FilteredNilpotentGenerators), (∀ γ, prime_power_lift_condition_reindex k (X γ) = extend_coordinate_family w X pos W γ) → (∀ α, prime_power_lift_condition_reindex k (W α) = W α) →
      is_degree_bound.Is (fun o α => X (pos α) o) → analytic_continuity_principle_1.Is (fun o α => W α o) → analytic_continuity_principle_1.filtered_generator_condition (fun o γ => X γ o) →
      is_degree_bound.filtered_generator_condition (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
      k • w.map_105 p (Λ.field_range_le_of_ratios_generate X) = w.map_105 p (Λ.field_range_le_of_ratios_generate (extend_coordinate_family w X pos W)) := by
  classical
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g measure_eq_2 σ p κ _ _ K ν _ _ Alg_100 _ a uniform_polynomial_criterion_bind Λ X pos ω _ W hG k is_degree_bound analytic_continuity_principle_1 h_loc_312 h_loc_1877 _ _ _ _
  have h_loc_20584 : ∀ γ, siegel_uniformization_1 (X γ) := (joint_iff_marginals_and_independence.mp hG.measure_data_identity).1
  have wed_100 : k • Λ.field_range_le_of_ratios_generate X = Λ.field_range_le_of_ratios_generate (extend_coordinate_family w X pos W) := by
    simp only [FlatUltrafilterModel.Inv_100.field_range_le_of_ratios_generate, smul_finset_sum_character_1]
    congr 1
    funext γ
    rw [Λ.eqv γ k (X γ) (h_loc_20584 γ), h_loc_312 γ]
  rw [← wed_100, NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.smul_eq_left_mul_matrix, MaskedCoefficientBounds.residue_map_permute]

end com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.AdelicIntegration_1
