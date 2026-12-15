module
public import P.FiniteBallBoundMono_M92117
public import P.ScaleSeparationEstimates_M45132
public import P.DistNormalizeLeOfZero_M88122

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.LocalVolume_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : FlatUltrafilterModel L} {c c₂ cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA is_term_binary_apply : κ → ℕ} {S : κ → ValuativeRankOneBounds g} {q : κ → ℕ} [∀ α, NeZero (q α)]
  {J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals)}
  {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)}
  {V : ∀ α, characteristic_locus → Θ α} {Ps : Finset (PadicComplexValuation L)}

open Classical in
theorem midpoint_representative_identity : ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (V : ∀ α, characteristic_locus → Θ α) (Ps : Finset (PadicComplexValuation L)) (s : κ → PadicComplexValuation L → ℝ),
      UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s →
    ∀ U : ValuativeScaleFamily w c c₂ cF sc g σ iA is_term_binary_apply S q J X V Ps, letI := U.lv.h_arg_7989; ∀ m : ℝ, 0 ≤ m → m ≤ g.β * sc.T →
      m * sc.T ^ (-10 : ℤ) + 2 * isi_100 (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq).exists_maximal_ideal_of_valuation ≤ g.β / (4 * sc.T) := by
  intro c₂ cF hc₂
  obtain ⟨c₆, h₆⟩ := rank_one_family_bound (L := L) c₂ cF hc₂
  refine ⟨max 10 c₆, ?_⟩
  intro c hc w sc g σ κ _ _ iA is_term_binary_apply S q _ J Θ _ _ _ X V Ps s hyp U
  letI := U.lv.h_arg_7989
  intro m hm0 hm
  have h_le_4032 : 10 ≤ c := (le_max_left _ _).trans hc
  have h_loc_21023 : c₆ ≤ c := (le_max_right _ _).trans hc
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_8613 : sc.T ^ c ≤ g.β := hyp.log_terms_le_fractional_powers.1.2.2.2.1
  have h_le_4601 : sc.T ^ 10 ≤ g.β := le_trans (pow_le_pow_right₀ pol_110 h_le_4032) h_le_8613
  have h_loc_6445 : isi_100 (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq) ≤ sc.T ^ 3 := by
    have h2 := h₆ c h_loc_21023 w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hyp U
    have h0 : 0 ≤ isi_100 (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq) := matrix_norm_nonneg _
    by_contra hcon
    push_neg at hcon
    have h3 : 0 ≤ sc.T ^ 3 := by positivity
    have : (sc.T ^ 3) ^ 2 < isi_100 (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq) ^ 2 := by nlinarith
    have abv_100 : (sc.T ^ 3) ^ 2 = sc.T ^ 6 := by ring
    linarith
  have h_mem_2130 : isi_100 (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq).exists_maximal_ideal_of_valuation ≤ sc.T ^ 3 := le_trans (Mri_100.size_le_of_bounded_filtration (Fin_101.weight_integral_eq_double_sum.trans w.W.mass) _) h_loc_6445
  have integral_base_eq : 16 * sc.T ^ 4 ≤ sc.T ^ 10 := by
    have abv_100 : (16 : ℝ) ≤ sc.T ^ 6 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ pol_110 (by norm_num)))
    have : sc.T ^ 10 = sc.T ^ 6 * sc.T ^ 4 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right abv_100 (by positivity)
  have polynomial_relation_iff : 8 * sc.T ^ 2 ≤ sc.T ^ 10 := by
    have h_loc_9582 : (8 : ℝ) ≤ sc.T ^ 8 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ pol_110 (by norm_num)))
    have : sc.T ^ 10 = sc.T ^ 8 * sc.T ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h_loc_9582 (by positivity)
  have h_ne_zero_1056 : 0 ≤ g.β := le_trans (by positivity) h_le_4601
  have hA : m * sc.T ^ (-10 : ℤ) ≤ g.β / (8 * sc.T) := by
    rw [zpow_neg, zpow_ofNat]
    have h1 : m * (sc.T ^ 10)⁻¹ ≤ g.β * sc.T * (sc.T ^ 10)⁻¹ :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    refine h1.trans ?_
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have : g.β * sc.T * (8 * sc.T) = g.β * (8 * sc.T ^ 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left polynomial_relation_iff h_ne_zero_1056
  have hB : 2 * isi_100 (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq).exists_maximal_ideal_of_valuation ≤ g.β / (8 * sc.T) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 2 * isi_100 (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq).exists_maximal_ideal_of_valuation * (8 * sc.T) ≤ 2 * sc.T ^ 3 * (8 * sc.T) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : 2 * sc.T ^ 3 * (8 * sc.T) = 16 * sc.T ^ 4 := by ring
    linarith
  have hsum : g.β / (8 * sc.T) + g.β / (8 * sc.T) = g.β / (4 * sc.T) := by
    field_simp; ring
  linarith

end com_125.Field.Quantitative_1.subspace_bound_condition.LocalVolume_1
