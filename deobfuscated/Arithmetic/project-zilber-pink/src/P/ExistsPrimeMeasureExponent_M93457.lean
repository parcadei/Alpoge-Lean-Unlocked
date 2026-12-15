module
public import P.GaloisProfileBaseChangeBound_M70160
public import P.EventuallyNormSubFderivLeSecondVariabl_M70818
public import P.ProfileSequenceBound_M29175
public import P.ErrorTransformIntegralIdentity_M76730
public import P.LevelParameterBound_M23598
public import P.QuarterPowerLogBound_M03037
public import P.PrimeScaleParameterBounds_M98091
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.IsRatSmul_M97998
public import P.PrimeProfileBoundOfSupport_M61408
public import P.CardDomainPos_M49382
public import P.LogScaleParameterEstimate_M05922
public import P.FinThreeCastInjective_M17843
public import P.ReprLiftApply_M58307
public import P.ProdScaledConjugatesEqMinpoly_M42902
public import P.WeightParityTransform_M27182
public import P.LocalizedIndicatorWeightSubEq_M07097
public import P.FiltrationLevelOfBoundedIntegral_M13752
public import P.PairingSingletonEqIntegral_M11882

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

set_option maxHeartbeats 800000 in
theorem exists_prime_measure_exponent (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (β : L ≃ₐ[ℚ] L) (S G iterated_ratio_closure l B e R₀ : ℝ) (k q₀ q' Q : ℕ)
    [NeZero q₀] [NeZero q'] (f : ℝ → ℝ≥0) (X : characteristic_locus → mem_of_coordinate_extension w.D q₀) (Y : characteristic_locus → mem_of_coordinate_extension w.D q') (y : w.W.M.F)
    (f₀ : Nat.Primes → ℝ),
    w.UltrafilterScale ω S G → w.extension_set_of_finset ≤ iterated_ratio_closure → 2 ≤ iterated_ratio_closure → iterated_ratio_closure ^ c ≤ S → Real.log S ≤ iterated_ratio_closure → (∀ P ∈ ω.S, Real.log P ≤ iterated_ratio_closure) →
    S ^ 60 ≤ l → l ^ 2 ≤ G →
    Measurable f → (∀ μ, (f μ : ℝ) ≤ l) → (∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) → (∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) →
    (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ iterated_ratio_closure ^ 2 → 1 ≤ Q → Real.log Q ≤ S ^ (1 / 4 : ℝ) →
    B ≤ l * S → e ≤ 2 * S ^ (-(1 / 2) : ℝ) →
    siegel_uniformization_1 (exi_114 X Y) → w.IsRat y R₀ B → R₀ ≤ 100 * iterated_ratio_closure ^ 2 → (∀ P, 0 ≤ f₀ P) → ∑ P ∈ ω.S, ω.w P * f₀ P ≤ e →
    (∀ P ∈ ω.S, ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ 1), w.prime_power_lift_condition_1 P 1 (local_component_lifting S) E (w.conjugate_integer_family β X) →
      dist (w.dist_le_of_rare_residue_error P y) (w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P (fun μ => f μ / l.toNNReal) (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ E)) ≤ f₀ P) →
    (∀ P ∈ ω.S, ∃ E E₀ : characteristic_locus → ZMod ((P : ℕ) ^ 1), siegel_uniformization_1 (exi_114 E E₀) ∧
      ∀ v : ℕ, v < k → w.prime_power_lift_condition_1 P 1 (local_component_lifting S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
        (w.conjugate_integer_family β (w.galois_translate β X fun o => -(v : 𝓞 L) * w.conjugate_integer_family β Y o))) →
    ∃ (u : w.W.M.F) (g : Nat.Primes → ℝ),
      w.IsRat u (S ^ 7)
        (B + Real.log Q * (2 * (∫ μ, (error_bound_transform k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * iterated_ratio_closure ^ c) ∧
      (∀ P, 0 ≤ g P) ∧ ∑ P ∈ ω.S, ω.w P * g P ≤ e + 7 / S ∧
      ω.hol_101 (S ^ 9)⁻¹ fun P => ∀ E E₀ : characteristic_locus → ZMod ((P : ℕ) ^ 1), siegel_uniformization_1 (exi_114 E E₀) →
        (∀ v : ℕ, v < k → w.prime_power_lift_condition_1 P 1 (local_component_lifting S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
          (w.conjugate_integer_family β (w.galois_translate β X fun o => -(v : 𝓞 L) * w.conjugate_integer_family β Y o))) →
        dist (w.dist_le_of_rare_residue_error P u) (w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P (fun μ => error_bound_transform k f μ / l.toNNReal) (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ E) ⊞₂
          w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P (fun μ => (f μ - error_bound_transform k f μ) / l.toNNReal) (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ E₀)) ≤ g P + (S ^ 2)⁻¹ := by
  refine ⟨42, ?_⟩
  intro w ω β S G iterated_ratio_closure l B e R₀ k q₀ q' Q _ _ f X Y y f₀ hreg extension_size_le hL2 hLc h_le_6265 h_le_110 h_le_8160 exc_100 hfm hfl hfμ pairing_sub_left hPl
    prime_measure_eq_4 h_le_3510 h_loc_3705 h_loc_2990 hB he hXY hy hR₀ hf₀ h_arg_8426 h_arg_7901 h_loc_7251
  have h_loc_5190 : com_125.UltrafilterScale ω S G := hreg.1
  have hω : w.GeneratedFunctionAlgebra ω := hreg.2.1
  have hS : 100 ≤ S := h_loc_5190.1
  have h_loc_22808 : S ^ 50 ≤ G := h_loc_5190.2.1
  have hΛ : G ^ 1000 ≤ ω.Λ := h_loc_5190.2.2.2
  have h_le_3426 : w.extension_set_of_finset ^ 10 ≤ S := hreg.2.2
  have h_le_5029 : iterated_ratio_closure ^ 40 ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hLc
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have hdc : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.card_domain_le_bound
  have eva_108 : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := ω.sum_fiber_eq_sum_sigma
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := eva_108
  have level_ne_one : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) h_le_8160
  have hlo_200 : 0 < l := by linarith
  have h_le_7037 : Real.log l ≤ iterated_ratio_closure := by
    have h1 := hPl P₀ hP₀
    have h2 := h_le_110 P₀ hP₀
    have h3 : l ≤ (P₀ : ℝ) := by nlinarith
    have := Real.log_le_log hlo_200 h3
    linarith
  have val_151 : 1 ≤ k := by omega
  have h_loc_23798 : (3 : ℝ) ≤ k := by exact_mod_cast prime_measure_eq_4
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast h_loc_3705
  obtain ⟨z, N, h_arg_11973, hzint, hN, h_arg_4513, h_loc_5154, h_diff_64⟩ := exists_scaled_rational_approximation w hy level_ne_one
  set R : ℕ := N + 1 with h_loc_18331
  have h_mem_1236 : weighted_atlas_transform.is_bounded_integral_filtration z R := by
    refine ⟨hzint.1, ?_, ?_⟩
    · apply top_unique
      rw [← hzint.2.1]
      exact z.anti (by simp only [h_loc_18331]; push_cast; linarith)
    · apply le_antisymm _ bot_le
      rw [← hzint.2.2]
      exact z.anti (by simp only [h_loc_18331]; push_cast; linarith)
  have hR1 : (1 : ℝ) ≤ R := by simp [h_loc_18331]
  have h_loc_14013 : (R : ℝ) ≤ 100 * l * iterated_ratio_closure ^ 2 + 4 := by
    have : (R : ℝ) = N + 1 := by simp [h_loc_18331]
    nlinarith
  choose g h_le_6348 h_loc_2516 using fun v : Fin k => exists_coordinate_translation (w.is_transcendence_basis_sum_elim β) hXY ((v : ℕ) : 𝓞 L)
  have hfin : ∀ v, w.type_a_weight_parity_condition (g v • z) := fun v => by
    rw [NormalizedMeasureAction.smul_eq_left_mul_matrix]; exact w.finite_chart_images _ h_arg_11973
  have hint : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (g v • z) R := fun v => by
    rw [NormalizedMeasureAction.smul_eq_left_mul_matrix]; exact Ari_102.number_field_zeta_condition.RealScaleEstimates.bounded_filtration_permute h_mem_1236 _
  obtain ⟨E, h_loc_2030, h_le_943, h_loc_3017, hH⟩ : ∃ E : w.IntegralUnimodularLifts k, (∀ v, E.z v = g v • z) ∧
      (∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) ∧ (∀ v, E.R v = R) ∧ E.H = k :=
    ⟨GaloisExtensions_3.integral_unimodular_lifts w val_151 (fun v => g v • z) R hfin hint, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩
  have h_loc_4634 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * R := by
    simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, h_loc_3017]
  have hDz : ∀ v, w.height_1 (E.z v) = w.height_1 z := fun v => by
    rw [h_loc_2030, NormalizedMeasureAction.smul_eq_left_mul_matrix, w.height_invariant_of_parity _ h_arg_11973]
  set B' : ℝ := max B 0 with h_arg_2380
  have h_le_288 : 0 ≤ B' := le_max_right _ _
  have hBB' : B ≤ B' := le_max_left _ _
  have h_le_5921 : B' ≤ l * S := max_le hB (by positivity)
  set M₀ : ℝ := 2000 * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
    (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k)) with h_loc_3537
  have h_le_7928 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
  have h_le_646 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQR
  have hnb : w.unimodular_lift_bound_1 w.extension_set_of_finset E (Q + k) ≤ w.extension_set_of_finset / 1000 * M₀ :=
    GaloisExtensions_3.equal_height_lift_estimate w E val_151 h_loc_3705 h_loc_4634 hH hDz (h_loc_5154.trans (mul_le_mul_of_nonneg_left hBB' hlo_200.le))
      (mul_nonneg hlo_200.le h_le_288) (by linarith)
  have hlo_168 := finite_model_error_le w ω hω E Q hnb
  have h_loc_13512 : ((k : ℝ) + 1) * ((Fintype.card w.D : ℝ) * (4 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * (w.extension_set_of_finset / 1000 * M₀)) / ω.Λ) ≤
      (S ^ 9)⁻¹ := by
    rw [h_loc_4634]
    exact ComplexLogarithm_1.log_scale_parameter_estimate_1 hS h_loc_22808 hΛ h_le_5029 hL2 (by linarith) h_le_3510 hR1 h_loc_14013 level_ne_one exc_100 h_le_5921 hQR h_loc_2990
      (by linarith) hdc h_le_3426
  have h_lt_20 : (S ^ 9)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have : (100 : ℝ) ≤ S ^ 9 := le_trans hS (le_self_pow₀ (by linarith) (by norm_num))
    linarith
  have he0 : 0 ≤ e := le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hf₀ P)) h_arg_8426
  obtain ⟨P₁, hP₁, h_loc_1326, h_arg_1742⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists_good_point_le_mean_bound ω hlo_168 (by linarith) f₀ hf₀ h_arg_8426
  have h_le_1468 : f₀ P₁ ≤ 2 * e := by
    refine le_trans h_arg_1742 ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hX : Loc X := (uniform_pair_iff.1 hXY).1.1
  have hY : Loc Y := (uniform_pair_iff.1 hXY).2.1.1
  have h_le_4076 : ∀ P ∈ ω.S, (k : ℝ) ≤ (P : ℕ) ∧ 2 * l < (P : ℕ) ∧
      4 * k * l * √(Real.log (P : ℕ)) / (P : ℕ) ≤ 1 ∧ 4 / l ≤ (S ^ 2)⁻¹ ∧ 100 * iterated_ratio_closure ^ 2 + 6 ≤ S ^ 7 :=
    fun P hP => prime_scale_parameter_bounds hS hL2 h_le_5029 h_le_8160 (hPl P hP) (h_le_110 P hP) h_loc_23798 h_le_3510
  obtain ⟨h_ne_138, h_mem_1399, h_loc_4914⟩ := GaloisExtensions_3.valuation_comparison_bounds w E h_le_943 h_loc_3705
  have hne_107 : filtration_level_condition (E.exi_113 ((Q : L), 1)) E.arithmetic_compatibility_of_three_comparisons := com_125.filtration_level_of_bounded_integral h_mem_1399
  have h_le_1494 : ∀ v, (E.z v).mul_volume_ball_le_lintegral_of_circle_average = z.mul_volume_ball_le_lintegral_of_circle_average := fun v => by
    rw [h_loc_2030, NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.projection_coloring_invariant]
  have h_monic_9 : |(E.exi_113 ((Q : L), 1)).mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * k := by
    rw [h_loc_4914, Finset.sum_congr rfl (fun v _ => h_le_1494 v),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, abs_mul, Nat.abs_cast]
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left h_arg_4513 (Nat.cast_nonneg _)
  have log_height_rat_cast_le_1 := Ext.IsRat.smul (Ext.IsRat.exists_maximal_ideal_of_valuation h_ne_138 hne_107) (((k : ℝ≥0) * l.toNNReal)⁻¹)
  rw [← Mri_100.filtration_value_smul] at log_height_rat_cast_le_1
  have hc : ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) = 1 / ((k : ℝ) * l) := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ hlo_200.le, one_div]
  rw [hc] at log_height_rat_cast_le_1
  have exists_compatible_local_transform : (0 : ℝ) < k * l := by positivity
  obtain ⟨E₁, E₂, h_loc_17808, h_arg_6766⟩ := h_loc_7251 P₁ hP₁
  have h_mem_1317 : P₁ ∈ w.GermExpressionBound := hω hP₁
  have hsz₁ := h_le_4076 P₁ hP₁
  have h_loc_5630 : ∀ v : Fin k, prime_power_lift_condition_reindex (g v) X = w.galois_translate β X fun o => -((v : ℕ) : 𝓞 L) * w.conjugate_integer_family β Y o := h_le_6348
  have h_loc_14484 : ∀ E' : weighted_atlas_transform.Data_1 (w.A.res P₁).M k, E.IsValuationRingSpecialization (w.pair_of_node_eq_some P₁ h_mem_1317) E' →
      dist (w.dist_le_of_rare_residue_error P₁ ((E.h w.W.mass).exi_113 (((Q : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P₁).mass).exi_113 (((Q : ℤ) : prime_field_alg_closure P₁), ((1 : ℤ) : prime_field_alg_closure P₁))) ≤ 1 ∧
      ∀ v : Fin k, dist (w.dist_le_of_rare_residue_error P₁ ((E.h w.W.mass).exi_113 (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P₁).mass).exi_113 (((-((v : ℕ) : ℤ) : ℤ) : prime_field_alg_closure P₁), ((1 : ℤ) : prime_field_alg_closure P₁))) ≤ 1 :=
    by
      intro E' hle_121
      obtain ⟨h1, h2⟩ := h_loc_1326 h_mem_1317 E' hle_121
      exact ⟨h1, fun v => by simpa only [Int.cast_neg] using h2 v⟩
  have hy₁ : ∀ E : characteristic_locus → ZMod ((P₁ : ℕ) ^ 1), w.prime_power_lift_condition_1 P₁ 1 (local_component_lifting S) E (w.conjugate_integer_family β X) →
      dist (w.dist_le_of_rare_residue_error P₁ y) (w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P₁ (fun μ => f μ / l.toNNReal) (admissible_ray_of_local_bounds (P₁ : ℕ) 0 ∘ E)) ≤ f₀ P₁ := h_arg_7901 P₁ hP₁
  have h_le_1723 : k ≤ (P₁ : ℕ) := by exact_mod_cast hsz₁.1
  have hp₁ := (prime_profile_bound_of_support w h_mem_1317 prime_measure_eq_4 h_le_1723 hfm level_ne_one hfl hfμ pairing_sub_left hsz₁.2.1 hsz₁.2.2.1 hX hY
    (hf₀ P₁) hy₁ h_diff_64 g h_loc_5630 E h_loc_2030 h_le_943 h_loc_3017 h_loc_3705 h_loc_14484 h_loc_17808 h_arg_6766).2
  simp only [Int.cast_natCast, Int.cast_neg, Int.cast_one] at hp₁
  have h_loc_19495 := w.radial_contraction.finite_log_condition_3 E val_151 (by omega : 1 ≤ R) h_loc_3705 h_loc_3017 hH h_le_943
  have h_loc_22266 : ∑ v, w.height_1 (E.z v) ≤ k * (l * B) := by
    rw [Finset.sum_congr rfl (fun v _ => hDz v), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left h_loc_5154 (by positivity)
  have ha : f₀ P₁ ≤ 4 * S ^ (-(1 / 2) : ℝ) := by linarith
  have hlo_101 := ComplexLogarithm_1.log_scale_quarter_power_bound hS hL2 hLc h_le_8160 h_le_7037 (hf₀ P₁) ha h_le_646 h_loc_2990 h_loc_23798 h_le_3510 hR1 h_loc_14013 exists_normalized_moment_derivative hdc extension_size_le
  rw [div_le_iff₀ exists_compatible_local_transform] at hlo_101
  refine ⟨_, f₀, log_height_rat_cast_le_1.mono ?_ ?_, hf₀, ?_, indexed_polynomial_family_parameter_condition.hol_101.mono ω hlo_168 h_loc_13512 fun P hP h_le_6047 E₁ E₂ hE h_loc_11213 => ?_⟩
  · rw [h_loc_4634, div_mul_eq_mul_div, one_mul, div_le_iff₀ exists_compatible_local_transform]
    have h1 : (k : ℝ) * R + |(E.exi_113 ((Q : L), 1)).mul_volume_ball_le_lintegral_of_circle_average| ≤ k * (100 * l * iterated_ratio_closure ^ 2 + 6) := by
      have := mul_le_mul_of_nonneg_left h_loc_14013 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      linarith
    have h2 : (k : ℝ) * (100 * l * iterated_ratio_closure ^ 2 + 6) ≤ k * l * (100 * iterated_ratio_closure ^ 2 + 6) := by
      have := mul_le_mul_of_nonneg_left level_ne_one (by positivity : (0 : ℝ) ≤ 6 * k)
      linarith
    have h3 : (k : ℝ) * l * (100 * iterated_ratio_closure ^ 2 + 6) ≤ k * l * S ^ 7 :=
      mul_le_mul_of_nonneg_left hsz₁.2.2.2.2 exists_compatible_local_transform.le
    linarith
  · generalize hI1 : (∫ μ, (error_bound_transform k f μ : ℝ)) = sublattice_degree_inequalities at hp₁ ⊢
    generalize hI2 : (∫ μ, (f μ : ℝ)) = two_mul_I_ne_zero at hp₁ ⊢
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ exists_compatible_local_transform]
    have hm := mul_le_mul_of_nonneg_left hp₁ h_le_646
    have hmid : Real.log Q * (2 * sublattice_degree_inequalities / l - two_mul_I_ne_zero / l) * (k * l) = Real.log Q * (k * (2 * sublattice_degree_inequalities - two_mul_I_ne_zero)) := by
      field_simp
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : (B + Real.log Q * (2 * sublattice_degree_inequalities / l - two_mul_I_ne_zero / l) + l * iterated_ratio_closure ^ 42) * (k * l) =
        B * (k * l) + Real.log Q * (2 * sublattice_degree_inequalities / l - two_mul_I_ne_zero / l) * (k * l) + l * iterated_ratio_closure ^ 42 * (k * l) := by ring
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, hmid]
    linarith
  · have : 0 ≤ 7 / S := by positivity
    linarith
  · have h_loc_14536 : P ∈ w.GermExpressionBound := hω hP
    have log_height_le_of_size_bound := h_le_4076 P hP
    have h_loc_14080 : ∀ E' : weighted_atlas_transform.Data_1 (w.A.res P).M k, E.IsValuationRingSpecialization (w.pair_of_node_eq_some P h_loc_14536) E' →
        dist (w.dist_le_of_rare_residue_error P ((E.h w.W.mass).exi_113 (((Q : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).exi_113 (((Q : ℤ) : prime_field_alg_closure P), ((1 : ℤ) : prime_field_alg_closure P))) ≤ 1 ∧
        ∀ v : Fin k, dist (w.dist_le_of_rare_residue_error P ((E.h w.W.mass).exi_113 (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).exi_113 (((-((v : ℕ) : ℤ) : ℤ) : prime_field_alg_closure P), ((1 : ℤ) : prime_field_alg_closure P))) ≤ 1 := by
      intro E' hle_121
      obtain ⟨h1, h2⟩ := h_le_6047 h_loc_14536 E' hle_121
      exact ⟨h1, fun v => by simpa only [Int.cast_neg] using h2 v⟩
    have h_loc_22316 : ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ 1), w.prime_power_lift_condition_1 P 1 (local_component_lifting S) E (w.conjugate_integer_family β X) →
        dist (w.dist_le_of_rare_residue_error P y) (w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P (fun μ => f μ / l.toNNReal) (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ E)) ≤ f₀ P := h_arg_7901 P hP
    have ultrafilter_prime_weight : k ≤ (P : ℕ) := by exact_mod_cast log_height_le_of_size_bound.1
    have := (prime_profile_bound_of_support w h_loc_14536 prime_measure_eq_4 ultrafilter_prime_weight hfm level_ne_one hfl hfμ pairing_sub_left log_height_le_of_size_bound.2.1 log_height_le_of_size_bound.2.2.1 hX hY
      (hf₀ P) h_loc_22316 h_diff_64 g h_loc_5630 E h_loc_2030 h_le_943 h_loc_3017 h_loc_3705 h_loc_14080 hE h_loc_11213).1
    simp only [Int.cast_natCast, Int.cast_one] at this
    linarith [log_height_le_of_size_bound.2.2.2.1]

end com_125.Field.Quantitative_1
