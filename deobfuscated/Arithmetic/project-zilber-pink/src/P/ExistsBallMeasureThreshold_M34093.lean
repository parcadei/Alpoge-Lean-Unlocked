module
public import P.ValuativeScaleFamily_M41321
public import P.ExistsSecondaryUltrascale_M18267
public import P.ExistsGaloisBallThreshold_M15697
public import P.MulInvPowLeOfLogLe_M23280
public import P.NonnegOfInvariantApproximation_M68529

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_ball_measure_threshold_1 (hH : galois_field_measure_condition L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) : ∃ h_arg_11237 : ℕ, c₂ ≤ h_arg_11237 ∧ ∀ cF : ℕ, h_arg_11237 ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (V : ∀ α, characteristic_locus → Θ α) (Ps : Finset (PadicComplexValuation L)) (s : κ → PadicComplexValuation L → ℝ),
      UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s →
    Nonempty (ValuativeScaleFamily w c c₂ cF sc g σ iA is_term_binary_apply S q J X V Ps) := by
  obtain ⟨extension_set_of_finset, extension_size_le, hL⟩ := exists_galois_ball_threshold_1 hH c₂ hc₂
  obtain ⟨tot_100, h_loc_19548, hC⟩ := exists_galois_ball_threshold_2 hH c₂ hc₂
  refine ⟨max extension_set_of_finset tot_100, le_trans extension_size_le (le_max_left _ _), ?_⟩
  intro cF hcF
  obtain ⟨cS, hS⟩ := exists_secondary_ultrascale (L := L) c₂ cF (by omega)
  obtain ⟨c₁, hL'⟩ := hL cF (le_trans (le_max_left _ _) hcF)
  obtain ⟨c₃, hC'⟩ := hC cF (le_trans (le_max_right _ _) hcF)
  refine ⟨max cS (max c₁ c₃), ?_⟩
  intro c hc w sc g σ κ _ _ iA is_term_binary_apply S q _ J Θ _ _ _ X V Ps s hyp
  have h_mem_621 : cS ≤ c := le_trans (le_max_left _ _) hc
  have hc₁ : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hc₃ : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  obtain ⟨sc₂, hI⟩ := hS w sc g (FlatUltrafilterModel.ball_scale_condition.mono w h_mem_621 hyp.log_terms_le_fractional_powers) hyp.eta
  obtain ⟨lv⟩ := hL' c hc₁ w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hyp sc₂ hI
  have hK := hC' c hc₃ w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hyp sc₂ hI
  choose K hK using hK
  exact ⟨⟨sc₂, hI, lv, K, fun p hp ↦ (hK p hp).1, fun p hp ↦ (hK p hp).2.1, fun p hp ↦ (hK p hp).2.2⟩⟩

end com_125.Field.Quantitative_1.subspace_bound_condition
