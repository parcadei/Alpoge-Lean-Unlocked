module

public import P.ModelTransformBounds_M98076
public import P.OnePointFactorNeZero_M97880

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone weighted_atlas_transform

variable {A : DenseRationalPlaceSystem} (P : Nat.Primes)

theorem minor_bound_le_rank_multiplier {𝔟 : SaturatedSiegelFamilyData A.M} (h : 𝔟.polynomial_measure_principle) (U : A.M.Sub Unit) {p : prime_field_alg_closure P × prime_field_alg_closure P} (hp : p ≠ 0) :
    (𝔟.log_quadratic_bound (SaturatedSiegelFamilyData.const U)).exi_111 ≤ Fin_101.eta_100 (M := (A.res P).M) ((restrict_model P 𝔟).exi_113 p ⊓ A.red P U) := by
  obtain ⟨hfin, -, -, hle⟩ := model_transform_bounds P h
  have hc : (𝔟.log_quadratic_bound (SaturatedSiegelFamilyData.const U)).polynomial_measure_principle := h.log_quadratic_bound (SaturatedSiegelFamilyData.const_condition_and_bound U).1
  have hd : ((restrict_model P 𝔟).log_quadratic_bound (SaturatedSiegelFamilyData.const (A.red P U))).polynomial_measure_principle := hfin.log_quadratic_bound (SaturatedSiegelFamilyData.const_condition_and_bound _).1
  have hlg : ∀ e : ℕ, Fin_101.eta_100 ((𝔟.log_quadratic_bound (SaturatedSiegelFamilyData.const U)).b e) ≤
      Fin_101.eta_100 (((restrict_model P 𝔟).log_quadratic_bound (SaturatedSiegelFamilyData.const (A.red P U))).b e) := by
    intro e
    rw [← A.eventually_exists_bounded_ratio_multiplier_1 P ((𝔟.log_quadratic_bound (SaturatedSiegelFamilyData.const U)).b e), ← Fin_101.val_eq_ratio_multiplier, ← Fin_101.val_eq_ratio_multiplier]
    apply Con_101.val_mono
    show A.red P (𝔟.b e ⊓ weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun _ : Fin e => U) ≤
      (restrict_model P 𝔟).b e ⊓ weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun _ : Fin e => A.red P U
    refine le_inf (((A.red P).monotone inf_le_left).trans (hle e)) ?_
    exact ((A.red P).monotone inf_le_right).trans (DenseRationalPlaceSystem.derivative_sum_reduction P (fun _ : Fin e => U)).le
  have key : (𝔟.log_quadratic_bound (SaturatedSiegelFamilyData.const U)).exi_111 ≤ ((restrict_model P 𝔟).log_quadratic_bound (SaturatedSiegelFamilyData.const (A.red P U))).exi_111 := by
    by_contra hlt
    push_neg at hlt
    have hconv := hc.tendsto_of_controlled_product.sub hd.tendsto_of_controlled_product
    have coefficient_linear_map_3 : Filter.Tendsto (fun e : ℕ => (e : ℝ) * ((𝔟.log_quadratic_bound (SaturatedSiegelFamilyData.const U)).exi_111 -
        ((restrict_model P 𝔟).log_quadratic_bound (SaturatedSiegelFamilyData.const (A.red P U))).exi_111)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hlt)
    have h_loc_15676 : Filter.Tendsto (fun e : ℕ => ((e : ℝ) * (𝔟.log_quadratic_bound (SaturatedSiegelFamilyData.const U)).exi_111 -
        Fin_101.eta_100 ((𝔟.log_quadratic_bound (SaturatedSiegelFamilyData.const U)).b e)) - ((e : ℝ) * ((restrict_model P 𝔟).log_quadratic_bound (SaturatedSiegelFamilyData.const (A.red P U))).exi_111 -
        Fin_101.eta_100 (((restrict_model P 𝔟).log_quadratic_bound (SaturatedSiegelFamilyData.const (A.red P U))).b e))) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun e => by nlinarith [hlg e]) coefficient_linear_map_3
    exact not_tendsto_nhds_of_tendsto_atTop h_loc_15676 _ hconv
  calc (𝔟.log_quadratic_bound (SaturatedSiegelFamilyData.const U)).exi_111 ≤ ((restrict_model P 𝔟).log_quadratic_bound (SaturatedSiegelFamilyData.const (A.red P U))).exi_111 := key
    _ ≤ Fin_101.eta_100 (M := (A.res P).M) ((restrict_model P 𝔟).exi_113 p ⊓ (SaturatedSiegelFamilyData.const (A.red P U)).exi_113 p) :=
        SaturatedSiegelFamilyData.paired_model_measure_bound _ _ hp
    _ = _ := by rw [SaturatedSiegelFamilyData.const_fiber]

theorem bounded_filtration_of_step_bounds {𝔟 : SaturatedSiegelFamilyData A.M} (h : 𝔟.polynomial_measure_principle) {q : ℚ × ℚ} (hq : q ≠ 0) {p : prime_field_alg_closure P × prime_field_alg_closure P}
    (hp : p ≠ 0) {y : A.M.F} {ε b₀ b₁ : ℝ} (hb₀ : ∀ b ≤ b₀, y.step b = ⊤) (hb₁ : ∀ b, b₁ ≤ b → y.step b = ⊥)
    (h_exists_120 : ∀ U ∈ Set.range y.step, Fin_101.eta_100 (M := A.M) (𝔟.exi_113 q ⊓ U) ≤ (𝔟.log_quadratic_bound (SaturatedSiegelFamilyData.const U)).exi_111 + ε) :
    matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exi_113 q)) y ≤
      matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((restrict_model P 𝔟).exi_113 p)) (A.map_105 P y) + (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal * ε := by
  obtain ⟨-, hrk, -, -⟩ := model_transform_bounds P h
  have com_102 : val (𝔟.exi_113 q) = val ((restrict_model P 𝔟).exi_113 p) := by
    rw [Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier, SaturatedSiegelFamilyData.fiber_rank_eq _ hq, SaturatedSiegelFamilyData.fiber_rank_eq _ hp, hrk]
  have hf := Mri_100.IntegrableFunctions_2.integrable_meet_step_sub (𝔟.exi_113 q) y
  have hg := Mri_100.IntegrableFunctions_2.integrable_meet_step_sub ((restrict_model P 𝔟).exi_113 p) (A.map_105 P y)
  have hi : MeasureTheory.Integrable ((Set.Ioo b₀ b₁).indicator fun _ => ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ b, (val (𝔟.exi_113 q ⊓ y.step b) - if b ≤ 0 then val (𝔟.exi_113 q) else 0) ≤
      (val ((restrict_model P 𝔟).exi_113 p ⊓ (A.map_105 P y).step b) - if b ≤ 0 then val ((restrict_model P 𝔟).exi_113 p) else 0) +
        (Set.Ioo b₀ b₁).indicator (fun _ => ε) b := by
    intro b
    have exists_square_parameter_configuration : (A.map_105 P y).step b = A.red P (y.step b) := by simp [DenseRationalPlaceSystem.map_105]
    rw [exists_square_parameter_configuration, com_102]
    by_cases hlo : b ≤ b₀
    · have hnot : b ∉ Set.Ioo b₀ b₁ := fun hb => (not_lt.2 hlo) hb.1
      rw [hb₀ b hlo, A.reduction_top P, inf_top_eq, inf_top_eq, com_102, Set.indicator_of_notMem hnot]
      simp
    · by_cases hhi : b₁ ≤ b
      · have hnot : b ∉ Set.Ioo b₀ b₁ := fun hb => (not_lt.2 hhi) hb.2
        rw [hb₁ b hhi, DenseRationalPlaceSystem.reduction_bot_1 P, inf_bot_eq, inf_bot_eq, Set.indicator_of_notMem hnot]
        simp [Fin_101.val_eq_ratio_multiplier, Fin_101.bottom_weight_eq_zero]
      · push_neg at hlo hhi
        rw [Set.indicator_of_mem (show b ∈ Set.Ioo b₀ b₁ from ⟨hlo, hhi⟩)]
        have h1 := h_exists_120 (y.step b) ⟨b, rfl⟩
        have h2 := minor_bound_le_rank_multiplier P h (y.step b) hp
        simp only [Fin_101.val_eq_ratio_multiplier]
        linarith
  rw [Mri_100.IntegrableFunctions_2.step_pairing_eq_integral, Mri_100.IntegrableFunctions_2.step_pairing_eq_integral]
  calc ∫ b, (val (𝔟.exi_113 q ⊓ y.step b) - if b ≤ 0 then val (𝔟.exi_113 q) else 0)
      ≤ ∫ b, ((val ((restrict_model P 𝔟).exi_113 p ⊓ (A.map_105 P y).step b) -
          if b ≤ 0 then val ((restrict_model P 𝔟).exi_113 p) else 0) + (Set.Ioo b₀ b₁).indicator (fun _ => ε) b) :=
        MeasureTheory.integral_mono hf (hg.add hi) exists_ad_nilpotent_eigenvector_of_row_pairings
    _ = _ := by
        rw [MeasureTheory.integral_add hg hi, MeasureTheory.integral_indicator_const _ measurableSet_Ioo]
        simp [MeasureTheory.Measure.real, smul_eq_mul]

theorem residue_pair_map_comparison {k : ℕ} (D : weighted_atlas_transform.Data_1 A.M k) {p : prime_field_alg_closure P × prime_field_alg_closure P} (hp : p ≠ 0) {y : A.M.F}
    (hy : (Set.range y.step).Finite) : ∑ v, matrix_family_bilinear_form (D.z v) y ≤ matrix_family_bilinear_form (residue_pair_value_2 P D.exi_107 p) (A.map_105 P y) := by
  obtain ⟨b₀, b₁, hb₀, hb₁⟩ := exists_step_top_bot_thresholds hy
  obtain ⟨a₀, ha₀⟩ := D.exi_107.low
  obtain ⟨a₁, ha₁⟩ := D.exi_107.high
  have htop : ∀ a ≤ a₀, D.exi_107.step a = SaturatedSiegelFamilyData.const ⊤ := fun a ha =>
    le_antisymm (model_le_const_top _) (ha₀ ▸ D.exi_107.anti ha)
  have hbot : ∀ a, a₁ ≤ a → D.exi_107.step a = SaturatedSiegelFamilyData.const ⊥ := fun a ha =>
    le_antisymm (ha₁ ▸ D.exi_107.anti ha) (const_bot_le _)
  set padic_matrix_set_transform := (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal
  set local_bracket_compatibility := (MeasureTheory.volume (Set.Ioo a₀ a₁)).toReal
  have h_le_8262 : 0 ≤ local_bracket_compatibility := ENNReal.toReal_nonneg
  have h_le_5319 : 0 ≤ padic_matrix_set_transform := ENNReal.toReal_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (local_bracket_compatibility * padic_matrix_set_transform + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have exi_115 : ∀ᶠ s : OnePoint ℚ in Filter.cofinite, ∀ 𝔟 ∈ Set.range D.exi_107.step, ∀ U ∈ Set.range y.step,
      Fin_101.eta_100 (M := A.M) (𝔟.exi_113 (weighted_atlas_transform.field_range_le_of_ratios_generate s) ⊓ U) ≤ (𝔟.log_quadratic_bound (SaturatedSiegelFamilyData.const U)).exi_111 + ε := by
    rw [Filter.eventually_all_finite D.exi_107.fin]
    rintro 𝔟 ⟨a, rfl⟩
    rw [Filter.eventually_all_finite hy]
    intro U _
    have ht := SaturatedSiegelFamilyData.tendsto_inf_1 (D.exi_107.deg a) (SaturatedSiegelFamilyData.const_condition_and_bound U).1
    simp only [SaturatedSiegelFamilyData.const_fiber] at ht
    exact ht.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))
  haveI : Infinite (OnePoint ℚ) := Infinite.of_injective _ OnePoint.coe_injective
  obtain ⟨s, hs⟩ := exi_115.exists
  have hps := one_point_factor_ne_zero s
  have h_loc_21451 : (A.map_105 P y).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average := (Ari_102.PrimeLocalAnalysis.residue_map_preserves_invariants P y).1
  have hf := Mri_100.IntegrableFunctions_2.integrable_centered_weighted_tail (D.exi_107.exi_113 (weighted_atlas_transform.field_range_le_of_ratios_generate s)) y
  have hg := Mri_100.IntegrableFunctions_2.integrable_centered_weighted_tail (residue_pair_value_2 P D.exi_107 p) (A.map_105 P y)
  have hi : MeasureTheory.Integrable ((Set.Ioo a₀ a₁).indicator fun _ => padic_matrix_set_transform * ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ a, (matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((D.exi_107.exi_113 (weighted_atlas_transform.field_range_le_of_ratios_generate s)).step a)) y - if a ≤ 0 then y.mul_volume_ball_le_lintegral_of_circle_average else 0) ≤
      (matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((residue_pair_value_2 P D.exi_107 p).step a)) (A.map_105 P y) - if a ≤ 0 then (A.map_105 P y).mul_volume_ball_le_lintegral_of_circle_average else 0) +
        (Set.Ioo a₀ a₁).indicator (fun _ => padic_matrix_set_transform * ε) a := by
    intro a
    have hc : (D.exi_107.exi_113 (weighted_atlas_transform.field_range_le_of_ratios_generate s)).step a = (D.exi_107.step a).exi_113 (weighted_atlas_transform.field_range_le_of_ratios_generate s) := by simp [weighted_atlas_transform.FixedPairDecomposition.exi_113]
    rw [hc, restrict_step_eq_step_restrict P D.exi_107 hp a, h_loc_21451]
    by_cases hlo : a ≤ a₀
    · have hnot : a ∉ Set.Ioo a₀ a₁ := fun ha => (not_lt.2 hlo) ha.1
      rw [htop a hlo, SaturatedSiegelFamilyData.const_fiber, constant_top_fiber P hp, Set.indicator_of_notMem hnot,
        Mri_100.IntegrableFunctions_2.pairing_top_eq, Mri_100.IntegrableFunctions_2.pairing_top_eq, h_loc_21451]
      simp
    · by_cases hhi : a₁ ≤ a
      · have hnot : a ∉ Set.Ioo a₀ a₁ := fun ha => (not_lt.2 hhi) ha.2
        rw [hbot a hhi, SaturatedSiegelFamilyData.const_fiber, constant_bot_fiber P p, Set.indicator_of_notMem hnot, Mri_100.residual_bot,
          Mri_100.residual_bot, bilinear_form_zero_left, bilinear_form_zero_left]
        simp
      · push_neg at hlo hhi
        rw [Set.indicator_of_mem (show a ∈ Set.Ioo a₀ a₁ from ⟨hlo, hhi⟩)]
        have := bounded_filtration_of_step_bounds P (D.exi_107.deg a) hps hp hb₀ hb₁ (hs _ ⟨a, rfl⟩)
        linarith
  have h_loc_3471 : matrix_family_bilinear_form (D.exi_107.exi_113 (weighted_atlas_transform.field_range_le_of_ratios_generate s)) y ≤ matrix_family_bilinear_form (residue_pair_value_2 P D.exi_107 p) (A.map_105 P y) + local_bracket_compatibility * (padic_matrix_set_transform * ε) := by
    rw [Mri_100.IntegrableFunctions_2.integrable_and_pairing_eq_integral, Mri_100.IntegrableFunctions_2.integrable_and_pairing_eq_integral (residue_pair_value_2 P D.exi_107 p)]
    calc _ ≤ ∫ a, ((matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((residue_pair_value_2 P D.exi_107 p).step a)) (A.map_105 P y) -
            if a ≤ 0 then (A.map_105 P y).mul_volume_ball_le_lintegral_of_circle_average else 0) + (Set.Ioo a₀ a₁).indicator (fun _ => padic_matrix_set_transform * ε) a) :=
          MeasureTheory.integral_mono hf (hg.add hi) exists_ad_nilpotent_eigenvector_of_row_pairings
      _ = _ := by
          rw [MeasureTheory.integral_add hg hi, MeasureTheory.integral_indicator_const _ measurableSet_Ioo]
          simp [MeasureTheory.Measure.real, smul_eq_mul, local_bracket_compatibility]
  have h_loc_18716 : local_bracket_compatibility * (padic_matrix_set_transform * ε) ≤ δ := by
    have : local_bracket_compatibility * (padic_matrix_set_transform * ε) = δ * (local_bracket_compatibility * padic_matrix_set_transform / (local_bracket_compatibility * padic_matrix_set_transform + 1)) := by
      simp only [ε]; field_simp
    rw [this]
    have : local_bracket_compatibility * padic_matrix_set_transform / (local_bracket_compatibility * padic_matrix_set_transform + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    nlinarith
  calc ∑ v, matrix_family_bilinear_form (D.z v) y ≤ matrix_family_bilinear_form (D.exi_107.exi_113 (weighted_atlas_transform.field_range_le_of_ratios_generate s)) y := weighted_atlas_transform.localized_indicator_weight_sub_eq D (weighted_atlas_transform.field_range_le_of_ratios_generate s) hps y
    _ ≤ _ := h_loc_3471
    _ ≤ _ := by linarith

theorem residue_pair_value_estimate {k : ℕ} (D : weighted_atlas_transform.Data_1 A.M k) {p : prime_field_alg_closure P × prime_field_alg_closure P} (hp : p ≠ 0) (y : A.M.F) :
    ∑ v, matrix_family_bilinear_form (D.z v) y ≤ matrix_family_bilinear_form (residue_pair_value_2 P D.exi_107 p) (A.map_105 P y) := by
  have h_loc_10644 : LipschitzWith 1 (A.map_105 P) :=
    LipschitzWith.of_dist_le_mul fun y z => by simpa using Ari_102.PrimeLocalAnalysis.dist_map_to_residue_field_le P y z
  have hL : Continuous fun y : A.M.F => ∑ v, matrix_family_bilinear_form (D.z v) y :=
    continuous_finset_sum _ fun v _ => (bilinear_form_continuity_bound (D.z v)).continuous
  have hR : Continuous fun y : A.M.F => matrix_family_bilinear_form (residue_pair_value_2 P D.exi_107 p) (A.map_105 P y) :=
    (bilinear_form_continuity_bound _).continuous.comp h_loc_10644.continuous
  have hC := isClosed_le hL hR
  have hsub : {y : A.M.F | (Set.range y.step).Finite} ⊆
      {y : A.M.F | ∑ v, matrix_family_bilinear_form (D.z v) y ≤ matrix_family_bilinear_form (residue_pair_value_2 P D.exi_107 p) (A.map_105 P y)} :=
    fun y hy => residue_pair_map_comparison P D hp hy
  have szp_100 := (Mri_100.dense_finite_range_steps.mono hsub).closure_eq
  rw [hC.closure_eq] at szp_100
  have hy : y ∈ {y : A.M.F | ∑ v, matrix_family_bilinear_form (D.z v) y ≤ matrix_family_bilinear_form (residue_pair_value_2 P D.exi_107 p) (A.map_105 P y)} := by
    rw [szp_100]; exact Set.mem_univ y
  exact hy

end com_125
