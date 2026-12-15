module
public import P.ValuativeScaleFamily_M41321
public import P.PrimeLeScale_M83041
public import P.FiltrationEstimateOfIndep_M42752
public import P.SevenLeScale_M02033

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.AdelicMeasure_5
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem scaled_count_le_sixth_power {T x N : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ T) (lie_103 : 0 ≤ N)
    (hN : N ≤ T ^ 4 / 2) : N * (2 * x * T + 1) ≤ T ^ 6 := by
  have h_loc_6446 : x ≤ T / 10 := by nlinarith
  have h1 : 0 ≤ 2 * x * T + 1 := by positivity
  have integral_base_eq : 0 ≤ T ^ 4 := by positivity
  calc N * (2 * x * T + 1) ≤ T ^ 4 / 2 * (2 * x * T + 1) := mul_le_mul_of_nonneg_right hN h1
    _ ≤ T ^ 4 / 2 * (2 * (T / 10) * T + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
    _ ≤ T ^ 6 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 2]

open Classical in
theorem exists_uniform_scaled_measure_exponent : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (V : ∀ α, characteristic_locus → Θ α) (Ps : Finset (PadicComplexValuation L)) (s : κ → PadicComplexValuation L → ℝ),
      UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s → σ = 1 →
    ∀ U : ValuativeScaleFamily w c c₂ cF sc g σ iA is_term_binary_apply S q J X V Ps, letI := U.lv.h_arg_7989;
      isi_100 (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq) ^ 2 ≤ sc.T ^ 6 := by
  intro c₂ cF
  refine ⟨0, fun c _ w sc g σ κ _ _ iA is_term_binary_apply S q _ J Θ _ _ _ X V Ps s hyp _ U => ?_⟩
  letI := U.lv.h_arg_7989
  have hU : siegel_uniformization_1 (fun o γ => U.lv.normalization_eq γ o) :=
    siegel_uniformization_1.exists_level_three_translate (E := fun o γ => U.lv.normalization_eq γ o) (E' := fun o α => V α o) U.lv.local_measure_condition_8
  obtain ⟨h_loc_9624, hI⟩ := joint_iff_marginals_and_independence.mp hU
  have h_loc_9527 : ∀ γ, mem_polar_cone_1 (U.lv.Λ.part γ (U.lv.normalization_eq γ)) ∧ bou_100 (U.lv.normalization_eq γ) (U.lv.Λ.part γ (U.lv.normalization_eq γ)) :=
    fun γ => ⟨U.lv.Λ.preserved_under_nonneg_shift γ _ (h_loc_9624 γ), U.lv.Λ.fix γ _ (h_loc_9624 γ)⟩
  have hsum : isi_100 (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq) ^ 2 = ∑ γ, isi_100 (U.lv.Λ.part γ (U.lv.normalization_eq γ)) ^ 2 :=
    (com_125.Field.Quantitative_1.filtration_estimate_of_indep (h := w.toMaskedCoefficientBounds) hI h_loc_9527 h_loc_9527).2.1
  have h_loc_8039 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have extension_size_le : w.extension_set_of_finset ^ 10 ≤ sc.T := hyp.log_terms_le_fractional_powers.2.2.2
  have h_le_7788 : (100 : ℝ) ≤ w.extension_set_of_finset := w.radial_contraction.hundred
  have h_loc_24026 : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.radial_contraction.finite_conjugates_of_integral_tuple
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_ne_85 : (1 : ℝ) ≤ w.extension_set_of_finset := by linarith
  have h_loc_19758 : ((Fintype.card w.D : ℝ) ^ 2) ^ 2 ≤ sc.T := by
    calc ((Fintype.card w.D : ℝ) ^ 2) ^ 2 = (Fintype.card w.D : ℝ) ^ 4 := by ring
      _ ≤ w.extension_set_of_finset ^ 4 := pow_le_pow_left₀ has_matrix_derivative_at_ratio h_loc_24026 4
      _ ≤ w.extension_set_of_finset ^ 10 := pow_le_pow_right₀ h_ne_85 (by norm_num)
      _ ≤ sc.T := extension_size_le
  have h_loc_19907 : (10 : ℝ) ^ 20 ≤ sc.T := by
    calc (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
      _ ≤ w.extension_set_of_finset ^ 10 := pow_le_pow_left₀ (by norm_num) h_le_7788 10
      _ ≤ sc.T := extension_size_le
  have h_loc_24193 : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10) := by
    have h_loc_15926 : (0 : ℝ) ≤ w.extension_set_of_finset := by linarith
    have h1 : w.extension_set_of_finset = (w.extension_set_of_finset ^ 10) ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_loc_15926]; norm_num
    have hD : (Fintype.card w.D : ℝ) = Module.finrank ℚ L := by exact_mod_cast w.card_eq_finrank_1
    rw [← hD]
    calc (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := h_loc_24026
      _ = (w.extension_set_of_finset ^ 10) ^ ((1 : ℝ) / 10) := h1
      _ ≤ sc.T ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (by positivity) extension_size_le (by norm_num)
  have hcard := hyp.card_local_family_le h_loc_19907 h_loc_24193 (RationalUltrascale.scale_index_le sc)
  have hn : U.sc₂.n = sc.n := U.inner.1.2.1
  have hY : U.sc₂.Y = sc.Y := U.inner.1.2.2.2.1
  have shear_error_le_max : ∀ γ, isi_100 (U.lv.Λ.part γ (U.lv.normalization_eq γ)) ^ 2 ≤
      2 * (Fintype.card w.D : ℝ) ^ 2 * sc.T + 1 := by
    intro γ
    have h := U.lv.Λ.norm_sq_eq_step_sum γ _ (h_loc_9624 γ)
    rw [hn, hY] at h
    have hnl : (sc.n : ℝ) * Real.log sc.Y ≤ sc.T := sc.log_bound_eq
    have has_deriv_at_linear_mul_difference : (0 : ℝ) ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 := by positivity
    calc _ ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 := h
      _ = 2 * (Fintype.card w.D : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log sc.Y) + 1 := by ring
      _ ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.T + 1 := by
        gcongr
  rw [hsum]
  calc ∑ γ, isi_100 (U.lv.Λ.part γ (U.lv.normalization_eq γ)) ^ 2
      ≤ ∑ h_arg_7046 : local_coordinate_family κ Ps sc.n, (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.T + 1) :=
        Finset.sum_le_sum fun γ _ => shear_error_le_max γ
    _ = (Fintype.card (local_coordinate_family κ Ps sc.n) : ℝ) * (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.T + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ sc.T ^ 6 := scaled_count_le_sixth_power h_loc_8039 (by positivity) h_loc_19758 (Nat.cast_nonneg _) hcard

end com_125.Field.Quantitative_1.subspace_bound_condition.AdelicMeasure_5
