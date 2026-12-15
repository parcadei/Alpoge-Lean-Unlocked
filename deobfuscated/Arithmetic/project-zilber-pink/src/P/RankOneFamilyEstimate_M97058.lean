module
public import P.ValuativeScaleFamily_M41321
public import P.GaloisFieldMeasureCondition_M09036
public import P.PrimeLeScale_M83041
public import P.InvariantSiegelFamilyEstimate_M27458
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.SevenLeScale_M02033
public import P.PrimePowerLiftConditionReindex_M74183
public import P.FinitePolynomialSystemEstimate_M25480

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.QuotientMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem rank_one_family_estimate (hH : galois_field_measure_condition L) : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (V : ∀ α, characteristic_locus → Θ α) (Ps : Finset (PadicComplexValuation L)) (s : κ → PadicComplexValuation L → ℝ),
      UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s →
    ∀ U : ValuativeScaleFamily w c c₂ cF sc g σ iA is_term_binary_apply S q J X V Ps, letI := U.lv.h_arg_7989;
      (Fintype.card (local_coordinate_family κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 ∧ isi_100 (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq) ^ 2 ≤ sc.T ^ 6 := by
  intro c₂ cF
  refine ⟨0, ?_⟩
  intro c _ w sc g σ κ _ _ iA is_term_binary_apply S q _ J Θ _ _ _ X V Ps s hyp U
  letI := U.lv.h_arg_7989
  have extension_size_le : (100 : ℝ) ≤ w.extension_set_of_finset := w.radial_contraction.hundred
  have h_le_7833 : w.extension_set_of_finset ^ 10 ≤ sc.T := hyp.log_terms_le_fractional_powers.2.2.2
  have h_loc_15926 : (0 : ℝ) ≤ w.extension_set_of_finset := by linarith
  have h_loc_24026 : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := FlatUltrafilterModel.card_domain_le_bound (w := w)
  have exists_weighted_homogeneous_monic_relation : (Module.finrank ℚ L : ℝ) = Fintype.card w.D := by
    exact_mod_cast (FlatUltrafilterModel.card_eq_finrank_1 (w := w)).symm
  have h_loc_19907 : (10 : ℝ) ^ 20 ≤ sc.T := by
    have h1 : (100 : ℝ) ^ 10 ≤ w.extension_set_of_finset ^ 10 := pow_le_pow_left₀ (by norm_num) extension_size_le 10
    have h2 : (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
    linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_loc_19907
  have h_lt_1085 : w.extension_set_of_finset ≤ sc.T ^ ((1 : ℝ) / 10) := by
    have h := Real.rpow_le_rpow (pow_nonneg h_loc_15926 10) h_le_7833 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul h_loc_15926,
      show ((10 : ℕ) : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one] at h
  have hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10) := by
    rw [exists_weighted_homogeneous_monic_relation]; exact h_loc_24026.trans h_lt_1085
  have hcard : (Fintype.card (local_coordinate_family κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 / 2 :=
    hyp.card_local_family_le h_loc_19907 hd sc.scale_index_le
  refine ⟨hcard.trans (by nlinarith [pow_nonneg (zero_le_one.trans pol_110) 4]), ?_⟩
  have hX : siegel_uniformization_1 (fun t γ => U.lv.normalization_eq γ t) :=
    siegel_uniformization_1.exists_level_three_translate (E := fun o γ => U.lv.normalization_eq γ o) (E' := fun o α => V α o) U.lv.local_measure_condition_8
  have h_le_8708 : ∀ γ, siegel_uniformization_1 (U.lv.normalization_eq γ) := ((joint_iff_marginals_and_independence (E := fun γ o => U.lv.normalization_eq γ o)).1 hX).1
  have hn₂ : U.sc₂.n = sc.n := U.inner.1.2.1
  have h_loc_1239 : U.sc₂.Y = sc.Y := U.inner.1.2.2.2.1
  have h_loc_3706 : (0 : ℝ) ≤ sc.n * Real.log sc.Y :=
    mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans sc.one_le_log_scale_1)
  have has_deriv_at_linear_mul_difference : 2 * (Fintype.card w.D : ℝ) ^ 2 ≤ sc.T := by
    have h_loc_9582 : (2 : ℝ) ≤ w.extension_set_of_finset ^ 8 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) extension_size_le 8)
    have hsq : (Fintype.card w.D : ℝ) ^ 2 ≤ w.extension_set_of_finset ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h_loc_24026 2
    have hlo_156 : w.extension_set_of_finset ^ 10 = w.extension_set_of_finset ^ 2 * w.extension_set_of_finset ^ 8 := by ring
    nlinarith [pow_nonneg h_loc_15926 2]
  have shear_error_le_max : ∀ γ, isi_100 (U.lv.Λ.part γ (U.lv.normalization_eq γ)) ^ 2 ≤ 2 * sc.T ^ 2 := by
    intro γ
    have h := U.lv.Λ.norm_sq_eq_step_sum γ (U.lv.normalization_eq γ) (h_le_8708 γ)
    rw [hn₂, h_loc_1239] at h
    have h2 : 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y ≤ sc.T * sc.T := by
      have := mul_le_mul has_deriv_at_linear_mul_difference sc.log_bound_eq h_loc_3706 (zero_le_one.trans pol_110)
      linarith
    nlinarith
  have hsplit := (FiltrationBreakpoints.Inv_100.invariant_siegel_family_estimate_1 U.lv.Λ U.lv.normalization_eq hX).2.2.2
  rw [hsplit]
  calc ∑ γ, isi_100 (U.lv.Λ.part γ (U.lv.normalization_eq γ)) ^ 2 ≤ ∑ h_arg_7046 : local_coordinate_family κ Ps sc.n, 2 * sc.T ^ 2 :=
        Finset.sum_le_sum fun γ _ => shear_error_le_max γ
    _ = (Fintype.card (local_coordinate_family κ Ps sc.n) : ℝ) * (2 * sc.T ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ sc.T ^ 4 / 2 * (2 * sc.T ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = sc.T ^ 6 := by ring

end com_125.Field.Quantitative_1.subspace_bound_condition.QuotientMeasure
