module
public import P.ProfileSequenceBound_M29175
public import P.ExistsUniformResidueSplit_M65263
public import P.ErrorTransformIntegralIdentity_M76730
public import P.WittLevelRepresentationBound_M08736
public import P.IsRatSmul_M96174
public import P.ExistsFixedResidueReindex_M97316
public import P.PrimeProfileBoundOfSupport_M19741
public import P.FiniteModelErrorLe_M83982
public import P.LevelParameterBound_M23598
public import P.QuarterPowerLogBound_M03037
public import P.PrimeScaleParameterBounds_M98091
public import P.MatrixActionMemOfMapsLe_M07785
public import P.GeneratedSublatticeOfWeightParity_M54562
public import P.PairingSingletonEqIntegral_M11882

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

set_option maxHeartbeats 800000 in
theorem exists_prime_measure_exponent : ∃ c : ℕ, ∀ (w : FlatUltrafilterModel) (ω : indexed_polynomial_family_parameter_condition) (S G L l B e R₀ : ℝ) (k q₀ q' Q : ℕ)
    [NeZero q₀] [NeZero q'] (f : ℝ → ℝ≥0) (X : characteristic_locus → ZMod q₀) (Y : characteristic_locus → ZMod q') (y : w.A.M.F)
    (f₀ : Nat.Primes → ℝ),
    UltrafilterScale ω S G → 2 ≤ L → L ^ c ≤ S → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    S ^ 60 ≤ l → l ^ 2 ≤ G →
    Measurable f → (∀ μ, (f μ : ℝ) ≤ l) → (∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) → (∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) →
    (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ L ^ 2 → 1 ≤ Q → Real.log Q ≤ S ^ (1 / 4 : ℝ) →
    B ≤ l * S → e ≤ 2 * S ^ (-(1 / 2) : ℝ) →
    siegel_uniformization_1 (exi_114 X Y) → IsRat w.d y R₀ B → R₀ ≤ 100 * L ^ 2 → (∀ P, 0 ≤ f₀ P) → ∑ P ∈ ω.S, ω.w P * f₀ P ≤ e →
    (∀ P ∈ ω.S, ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ 1), modular_event_bound (local_component_lifting S) E (exists_uniform_adjoint_residual_bound X) →
      dist (w.A.map_105 P y) (w.indicator_transform_at_six P (fun μ => f μ / l.toNNReal) (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ E)) ≤ f₀ P) →
    (∀ P ∈ ω.S, ∃ E E₀ : characteristic_locus → ZMod ((P : ℕ) ^ 1), siegel_uniformization_1 (exi_114 E E₀) ∧
      ∀ v : ℕ, v < k → modular_event_bound (local_component_lifting S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
        (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun o => -(v : ℤ) * exists_uniform_adjoint_residual_bound Y o))) →
    ∃ (u : w.A.M.F) (g : Nat.Primes → ℝ),
      IsRat w.d u (S ^ 7)
        (B + Real.log Q * (2 * (∫ μ, (error_bound_transform k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * L ^ c) ∧
      (∀ P, 0 ≤ g P) ∧ ∑ P ∈ ω.S, ω.w P * g P ≤ e + 7 / S ∧
      ω.hol_101 (S ^ 9)⁻¹ fun P => ∀ E E₀ : characteristic_locus → ZMod ((P : ℕ) ^ 1), siegel_uniformization_1 (exi_114 E E₀) →
        (∀ v : ℕ, v < k → modular_event_bound (local_component_lifting S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
          (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun o => -(v : ℤ) * exists_uniform_adjoint_residual_bound Y o))) →
        dist (w.A.map_105 P u) (w.indicator_transform_at_six P (fun μ => error_bound_transform k f μ / l.toNNReal) (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ E) ⊞₂
          w.indicator_transform_at_six P (fun μ => (f μ - error_bound_transform k f μ) / l.toNNReal) (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ E₀)) ≤ g P + (S ^ 2)⁻¹ := by
  refine ⟨40, ?_⟩
  intro w ω S G L l B e R₀ k q₀ q' Q _ _ f X Y y f₀ hreg hL2 hLc h_le_6265 h_le_110 h_le_8160 exc_100 hfm hfl hfμ pairing_sub_left hPl prime_measure_eq_4
    h_le_3510 h_loc_3705 h_loc_2990 hB he hXY hy hR₀ hf₀ h_arg_8426 h_arg_7901 h_loc_7251
  have hS : 100 ≤ S := hreg.1
  have h_loc_22808 : S ^ 50 ≤ G := hreg.2.1
  have hΛ : G ^ 1000 ≤ ω.Λ := hreg.2.2.2
  have eva_108 : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := ω.sum_fiber_eq_sum_sigma
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := eva_108
  have level_ne_one : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) h_le_8160
  have hlo_200 : 0 < l := by linarith
  have h_le_7037 : Real.log l ≤ L := by
    have h1 := hPl P₀ hP₀
    have h2 := h_le_110 P₀ hP₀
    have h3 : l ≤ (P₀ : ℝ) := by nlinarith
    have := Real.log_le_log hlo_200 h3
    linarith
  have val_151 : 1 ≤ k := by omega
  have h_loc_23798 : (3 : ℝ) ≤ k := by exact_mod_cast prime_measure_eq_4
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast h_loc_3705
  obtain ⟨z, N, h_arg_11973, hzint, hN, h_arg_4513, h_loc_5154, h_diff_64⟩ := exists_scaled_rational_approximation w.exists_bihomogeneous_coordinates hy level_ne_one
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
  have h_loc_14013 : (R : ℝ) ≤ 100 * l * L ^ 2 + 4 := by
    have : (R : ℝ) = N + 1 := by simp [h_loc_18331]
    nlinarith
  choose g h_le_6348 h_loc_2516 using fun v : Fin k => exists_fixed_residue_reindex hXY ((v : ℕ) : ℤ)
  have hfin : ∀ v, w.A.type_a_weight_parity_condition (g v • z) := fun v => by
    rw [NormalizedMeasureAction.smul_eq_left_mul_matrix]; exact h_arg_11973.aeval_preserves_congruence _
  have hint : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (g v • z) R := fun v => by
    rw [NormalizedMeasureAction.smul_eq_left_mul_matrix]; exact Ari_102.number_field_zeta_condition.RealScaleEstimates.bounded_filtration_permute h_mem_1236 _
  set E := polynomial_point_condition.integral_tuple_of_filtration (fun v => g v • z) R hfin hint with h_loc_18443
  have h_loc_2030 : ∀ v, E.z v = g v • z := fun v => rfl
  have h_le_943 : ∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, ((v : ℕ) : ℤ); 0, 1] := fun v => rfl
  have h_loc_3017 : ∀ v, E.R v = R := fun v => rfl
  have hH : E.H = k := rfl
  have h_loc_4634 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * R := by
    simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, h_loc_3017]
  have hDz : ∀ v, w.d.D (E.z v) = w.d.D z := fun v => by
    rw [h_loc_2030, NormalizedMeasureAction.smul_eq_left_mul_matrix, SubspaceDegree.degree_invariant_of_weight_parity _ _ h_arg_11973]
  set M₀ : ℝ := 2000 * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * (l * B) + ((k : ℝ) * R + 1) ^ 2 *
    (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k)) with h_loc_3537
  have hnb : ∀ p : ℤ × ℤ, ht p ≤ Real.log Q + Real.log k → w.d.unimodular_tuple_pair_height_weight 2000 E p ≤ M₀ := by
    intro p hp
    unfold SubspaceDegree.unimodular_tuple_pair_height_weight
    rw [Finset.sum_congr rfl (fun v _ => hDz v), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, h_loc_4634, hH]
    have h1 : (k : ℝ) * w.d.D z ≤ k * (l * B) := mul_le_mul_of_nonneg_left h_loc_5154 (by positivity)
    have h3 : 0 ≤ ((k : ℝ) * R + 1) ^ 2 := by positivity
    have h4 : 0 ≤ 2000 * ((k : ℝ) * R + 1) ^ 2 := by positivity
    refine mul_le_mul_of_nonneg_left ?_ h4
    have := mul_le_mul_of_nonneg_left (show Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + ht p ≤
      Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k by linarith) h3
    linarith
  have h_le_7928 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
  have h_le_646 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQR
  have h_loc_12841 : ht ((Q : ℤ), 1) ≤ Real.log Q + Real.log k := by
    have : ht ((Q : ℤ), 1) = Real.log Q := by
      simp [ht, Int.natAbs_natCast, max_eq_left h_loc_3705]
    linarith
  have h_loc_24905 : ∀ v : Fin k, ht (-((v : ℕ) : ℤ), 1) ≤ Real.log Q + Real.log k := by
    intro v
    have h1 : ht (-((v : ℕ) : ℤ), 1) = Real.log (max (v : ℕ) 1 : ℕ) := by simp [ht]
    have h2 : ((max (v : ℕ) 1 : ℕ) : ℝ) ≤ k := by
      exact_mod_cast max_le v.2.le val_151
    have h3 : (0 : ℝ) < (max (v : ℕ) 1 : ℕ) := by exact_mod_cast lt_of_lt_of_le one_pos (le_max_right _ _)
    have := Real.log_le_log h3 h2
    linarith
  have hlo_168 := finite_model_error_le w ω E Q (hnb _ h_loc_12841) fun v => hnb _ (h_loc_24905 v)
  have h_loc_13512 : ((k : ℝ) + 1) * (4 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * M₀ / ω.Λ) ≤ (S ^ 9)⁻¹ := by
    rw [h_loc_4634]
    exact level_parameter_bound_2 hS h_loc_22808 hΛ hLc hL2 (by linarith) h_le_3510 hR1 h_loc_14013 level_ne_one exc_100 hB hQR h_loc_2990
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
      4 * k * l * √(Real.log (P : ℕ)) / (P : ℕ) ≤ 1 ∧ 4 / l ≤ (S ^ 2)⁻¹ ∧ 100 * L ^ 2 + 6 ≤ S ^ 7 :=
    fun P hP => prime_scale_parameter_bounds hS hL2 hLc h_le_8160 (hPl P hP) (h_le_110 P hP) h_loc_23798 h_le_3510
  have hprime : ∀ P ∈ ω.S, (∀ E' : weighted_atlas_transform.Data_1 (w.A.res P).M k, E.IsValuationRingSpecialization P E' →
        dist (w.A.map_105 P ((E.h w.A.mass).exi_113 (eventually_bounded_family_relation_of_mem_adjoin ((Q : ℤ), 1))))
            ((E'.h (w.A.res P).mass).exi_113 (((Q : ℤ) : prime_field_alg_closure P), ((1 : ℤ) : prime_field_alg_closure P))) ≤ 1 ∧
        ∀ v : Fin k, dist (w.A.map_105 P ((E.h w.A.mass).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (-((v : ℕ) : ℤ), 1))))
            ((E'.h (w.A.res P).mass).exi_113 (((-((v : ℕ) : ℤ) : ℤ) : prime_field_alg_closure P), ((1 : ℤ) : prime_field_alg_closure P))) ≤ 1) →
      ∀ {E₁ E₂ : characteristic_locus → ZMod ((P : ℕ) ^ 1)}, siegel_uniformization_1 (exi_114 E₁ E₂) →
      (∀ v : ℕ, v < k → modular_event_bound (local_component_lifting S) (fun o => E₁ o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₂ o)
        (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun o => -(v : ℤ) * exists_uniform_adjoint_residual_bound Y o))) →
      dist (w.A.map_105 P ((((k : ℝ≥0) * l.toNNReal)⁻¹ • E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin ((Q : ℤ), 1))).exists_maximal_ideal_of_valuation))
          (w.indicator_transform_at_six P (fun μ => error_bound_transform k f μ / l.toNNReal) (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ E₁) ⊞₂
            w.indicator_transform_at_six P (fun μ => (f μ - error_bound_transform k f μ) / l.toNNReal) (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ E₂)) ≤ f₀ P + 4 / l ∧
        ∑ v, matrix_family_bilinear_form (E.z v) (E.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (-((v : ℕ) : ℤ), 1))) - isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin ((Q : ℤ), 1))) ^ 2 ≤
          k * (2 * (∫ μ, (error_bound_transform k f μ : ℝ)) - ∫ μ, (f μ : ℝ)) +
            20 * (k : ℝ) ^ 2 * (l * f₀ P + 4) * (l + l * f₀ P + 4) := by
    intro P hP h_le_6047 E₁ E₂ hE h_loc_11213
    have log_height_le_of_size_bound := h_le_4076 P hP
    exact prime_profile_bound_of_support w prime_measure_eq_4 (by exact_mod_cast log_height_le_of_size_bound.1) hfm level_ne_one hfl hfμ pairing_sub_left log_height_le_of_size_bound.2.1 log_height_le_of_size_bound.2.2.1 hX hY (hf₀ P)
      (h_arg_7901 P hP) h_diff_64 g h_le_6348 E h_loc_2030 h_le_943 h_loc_3017 h_loc_3705 h_le_6047 hE h_loc_11213
  set F := E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin ((Q : ℤ), 1)) with h_loc_13165
  have hoff := polynomial_point_condition.uniform_criterion_of_avoiding_integers E h_le_943 h_loc_3705
  have h_ne_138 : w.A.type_a_weight_parity_condition F := DenseRationalPlaceSystem.weight_parity_transform E.toData_1 E.fin _
  have hne_107 : filtration_level_condition F E.arithmetic_compatibility_of_three_comparisons := Lift.filtration_level_of_bounded_integral (PrimeMatrixConstructions.integral_filtration_at_infty E hoff)
  have h_le_1494 : ∀ v, (E.z v).mul_volume_ball_le_lintegral_of_circle_average = z.mul_volume_ball_le_lintegral_of_circle_average := fun v => by
    rw [h_loc_2030, NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.projection_coloring_invariant]
  have h_monic_9 : |F.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * k := by
    rw [h_loc_13165, PrimeMatrixConstructions.projection_weight_eq_sum_1 E hoff, Finset.sum_congr rfl (fun v _ => h_le_1494 v), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, abs_mul, Nat.abs_cast]
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left h_arg_4513 (Nat.cast_nonneg _)
  have log_height_rat_cast_le_1 := IsRat.smul w.exists_bihomogeneous_coordinates (IsRat.exists_maximal_ideal_of_valuation w.exists_bihomogeneous_coordinates h_ne_138 hne_107) (((k : ℝ≥0) * l.toNNReal)⁻¹)
  rw [← Mri_100.filtration_value_smul] at log_height_rat_cast_le_1
  have hc : ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) = 1 / ((k : ℝ) * l) := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ hlo_200.le, one_div]
  rw [hc] at log_height_rat_cast_le_1
  have exists_compatible_local_transform : (0 : ℝ) < k * l := by positivity
  obtain ⟨E₁, E₂, h_loc_17808, h_arg_6766⟩ := h_loc_7251 P₁ hP₁
  have hp₁ := (hprime P₁ hP₁ h_loc_1326 h_loc_17808 h_arg_6766).2
  have h_loc_19495 := uniform_translation_box_bound w.exists_bihomogeneous_coordinates E val_151 (by omega : 1 ≤ R) h_loc_3705 h_loc_3017 hH h_le_943
  have h_loc_22266 : ∑ v, w.d.D (E.z v) ≤ k * (l * B) := by
    rw [Finset.sum_congr rfl (fun v _ => hDz v), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left h_loc_5154 (by positivity)
  have ha : f₀ P₁ ≤ 4 * S ^ (-(1 / 2) : ℝ) := by linarith
  have hlo_101 := quarter_power_log_bound hS hL2 hLc h_le_8160 h_le_7037 (hf₀ P₁) ha h_le_646 h_loc_2990 h_loc_23798 h_le_3510 hR1 h_loc_14013
  rw [div_le_iff₀ exists_compatible_local_transform] at hlo_101
  have hsz₁ := h_le_4076 P₁ hP₁
  refine ⟨_, f₀, log_height_rat_cast_le_1.mono ?_ ?_, hf₀, ?_, indexed_polynomial_family_parameter_condition.hol_101.mono ω hlo_168 h_loc_13512 fun P hP h_le_6047 E₁ E₂ hE h_loc_11213 => ?_⟩
  · rw [h_loc_4634, div_mul_eq_mul_div, one_mul, div_le_iff₀ exists_compatible_local_transform]
    have h1 : (k : ℝ) * R + |F.mul_volume_ball_le_lintegral_of_circle_average| ≤ k * (100 * l * L ^ 2 + 6) := by
      have := mul_le_mul_of_nonneg_left h_loc_14013 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      linarith
    have h2 : (k : ℝ) * (100 * l * L ^ 2 + 6) ≤ k * l * (100 * L ^ 2 + 6) := by
      have := mul_le_mul_of_nonneg_left level_ne_one (by positivity : (0 : ℝ) ≤ 6 * k)
      linarith
    have h3 : (k : ℝ) * l * (100 * L ^ 2 + 6) ≤ k * l * S ^ 7 :=
      mul_le_mul_of_nonneg_left hsz₁.2.2.2.2 exists_compatible_local_transform.le
    linarith
  · generalize hI1 : (∫ μ, (error_bound_transform k f μ : ℝ)) = sublattice_degree_inequalities at hp₁ ⊢
    generalize hI2 : (∫ μ, (f μ : ℝ)) = two_mul_I_ne_zero at hp₁ ⊢
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ exists_compatible_local_transform]
    have hm := mul_le_mul_of_nonneg_left hp₁ h_le_646
    have hmid : Real.log Q * (2 * sublattice_degree_inequalities / l - two_mul_I_ne_zero / l) * (k * l) = Real.log Q * (k * (2 * sublattice_degree_inequalities - two_mul_I_ne_zero)) := by
      field_simp
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : (B + Real.log Q * (2 * sublattice_degree_inequalities / l - two_mul_I_ne_zero / l) + l * L ^ 40) * (k * l) =
        B * (k * l) + Real.log Q * (2 * sublattice_degree_inequalities / l - two_mul_I_ne_zero / l) * (k * l) + l * L ^ 40 * (k * l) := by ring
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, hmid]
    try rw [← h_loc_13165] at h_loc_19495
    try rw [← h_loc_13165] at hm
    linarith
  · have : 0 ≤ 7 / S := by positivity
    linarith
  · have := (hprime P hP h_le_6047 hE h_loc_11213).1
    linarith [(h_le_4076 P hP).2.2.2.1]

end com_125
