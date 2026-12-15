module
public import P.WeightedMatrixCharacterSum_M29021
public import P.ExistsUltrascaleBallExponent_M44246
public import P.ExistsBallMeasureThreshold_M18845
public import P.UltrascaleBallDataOfBounds_M24173
public import P.WeightedMatrixSum_M05889
public import P.BoundedSumCharacter_M24335

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ultrascale_ball_residue_estimate (hH : galois_field_measure_condition L) :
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
      Mri_100.weighted_witt_matrix_condition (analytic_continuity_principle_1.top (w.A.res p.1.P)) (analytic_continuity_principle_1.exi_106 (w.A.res p.1.P)) (w.map_105 p (Λ.field_range_le_of_ratios_generate X)) ∧
        matrix_family_bilinear_form (w.map_105 p (Λ.field_range_le_of_ratios_generate X)) (analytic_continuity_principle_1.top (w.A.res p.1.P)) = 0 ∧
        dist (k • (w.map_105 p (Λ.field_range_le_of_ratios_generate X) ⊞₂ analytic_continuity_principle_1.top (w.A.res p.1.P))) (w.map_105 p (Λ.field_range_le_of_ratios_generate X) ⊞₂ analytic_continuity_principle_1.top (w.A.res p.1.P)) ≤ 50 * sc.e ∧
        k • w.map_105 p (Λ.field_range_le_of_ratios_generate X) = w.map_105 p (Λ.field_range_le_of_ratios_generate (extend_coordinate_family w X pos W)) ∧
        Mri_100.weighted_witt_matrix_condition (is_degree_bound.top (w.A.res p.1.P)) (is_degree_bound.exi_106 (w.A.res p.1.P)) (w.map_105 p (Λ.field_range_le_of_ratios_generate X)) ∧
        ∀ C, residue_coordinate_condition w p W C → 0 ≤ matrix_family_bilinear_form (w.map_105 p (Λ.field_range_le_of_ratios_generate X)) C := by
  obtain ⟨c1, h1⟩ := AdelicIntegration_1.exists_ultrascale_ball_threshold_1 hH
  obtain ⟨c2, h2⟩ := AdelicIntegration_1.exists_ultrascale_ball_exponent hH
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, h3⟩ := AdelicIntegration_1.exists_ball_measure_threshold_2 hH
  obtain ⟨integer_ring_criterion_of_saturation, h4⟩ := AdelicIntegration_1.ultrascale_ball_data_of_bounds hH
  obtain ⟨curve_point_bound_of_auxiliary_bounds, h5⟩ := AdelicIntegration_1.exists_ball_threshold hH
  obtain ⟨valuation_extension_of_approximation, abv_100⟩ := AdelicIntegration_1.ultrascale_ball_data_of_scale hH
  refine ⟨c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + curve_point_bound_of_auxiliary_bounds + valuation_extension_of_approximation, ?_⟩
  intro c hc cF hcF w sc g measure_eq_2 σ p κ _ _ K ν _ _ Alg_100 _ a uniform_polynomial_criterion_bind Λ X pos ω _ W hG k is_degree_bound analytic_continuity_principle_1 h_loc_312 h_loc_1877 hBX h_mem_1894 h_arg_913 h_arg_9179
  exact ⟨h1 c (by omega) cF hcF w sc g measure_eq_2 σ p κ K ν Alg_100 a uniform_polynomial_criterion_bind Λ X pos ω W hG k is_degree_bound analytic_continuity_principle_1 h_loc_312 h_loc_1877 hBX h_mem_1894 h_arg_913 h_arg_9179, h2 c (by omega) cF hcF w sc g measure_eq_2 σ p κ K ν Alg_100 a uniform_polynomial_criterion_bind Λ X pos ω W hG k is_degree_bound analytic_continuity_principle_1 h_loc_312 h_loc_1877 hBX h_mem_1894 h_arg_913 h_arg_9179, h3 c (by omega) cF hcF w sc g measure_eq_2 σ p κ K ν Alg_100 a uniform_polynomial_criterion_bind Λ X pos ω W hG k is_degree_bound analytic_continuity_principle_1 h_loc_312 h_loc_1877 hBX h_mem_1894 h_arg_913 h_arg_9179, h4 c (by omega) cF hcF w sc g measure_eq_2 σ p κ K ν Alg_100 a uniform_polynomial_criterion_bind Λ X pos ω W hG k is_degree_bound analytic_continuity_principle_1 h_loc_312 h_loc_1877 hBX h_mem_1894 h_arg_913 h_arg_9179, h5 c (by omega) cF hcF w sc g measure_eq_2 σ p κ K ν Alg_100 a uniform_polynomial_criterion_bind Λ X pos ω W hG k is_degree_bound analytic_continuity_principle_1 h_loc_312 h_loc_1877 hBX h_mem_1894 h_arg_913 h_arg_9179, abv_100 c (by omega) cF hcF w sc g measure_eq_2 σ p κ K ν Alg_100 a uniform_polynomial_criterion_bind Λ X pos ω W hG k is_degree_bound analytic_continuity_principle_1 h_loc_312 h_loc_1877 hBX h_mem_1894 h_arg_913 h_arg_9179⟩

end com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData
