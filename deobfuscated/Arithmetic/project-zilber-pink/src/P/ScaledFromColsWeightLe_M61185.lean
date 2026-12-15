module
public import P.ResidueIndependencePairing_M31911
public import P.IntegralStepEqLocalSum_M21313
public import P.StepIntegralEqGridSum_M63950
public import P.IsTranscendenceBasisSumElim_M90161
public import P.SublatticeWeightTop_M83406
public import P.DistNormalizeLeOfZero_M88122
public import P.FiltrationSumProjection_M65838
public import P.ResidueWeightEqSucc_M71103
public import P.AlgebraicIndependentOfAdjoinEqTop_M96917
public import P.FiltrationLevelConditionBoundedFiltrat_M52114

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.PlaceMeasure_8
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

namespace NumberFieldIntegration_2

theorem eliminant_bot_eq_zero (ν : h.LocalDivisorSpaces) (s : Finset (PadicComplexValuation L)) (u : ∀ p : PadicComplexValuation L, (h.A.res p.1.P).M.F) :
    exists_bounded_eliminant_of_invariant_family h ν s u ⊥ = 0 := by
  have hr : ∀ p : PadicComplexValuation L, (h.res p).red (⊥ : h.W.M.Sub Unit) = ⊥ := fun p =>
    CompleteValuedLattice.eq_bot_of_val_nonpos_1 (by
      rw [Fin_101.val_eq_ratio_multiplier, (h.res p).eventually_exists_bounded_ratio_multiplier_1, Fin_101.bottom_weight_eq_zero])
  simp [exists_bounded_eliminant_of_invariant_family, h.submodule_measure_bot, Place_1.local_image_bot, hr, Mri_100.residual_bot, Closed_1.measure_bot_eq_zero (ν.n _).pt.2]

theorem eliminant_top_eq_zero (ν : h.LocalDivisorSpaces) (s : Finset (PadicComplexValuation L)) (u : ∀ p : PadicComplexValuation L, (h.A.res p.1.P).M.F)
    (h_loc_21451 : ∀ p, (u p).mul_volume_ball_le_lintegral_of_circle_average = 0) : exists_bounded_eliminant_of_invariant_family h ν s u ⊤ = 0 := by
  have hb : ∀ p : PadicComplexValuation L, (h.exists_alg_closed_valuation_extension p).T.relative_subobject_weight ((h.exists_alg_closed_valuation_extension p).disjoint_average_norm_dist_bounds ⊤) (ν.n p).pt.1 = 0 := fun p => by
    have h1 := Closed_1.measure_pow_eq_card_mul (ι := Unit) (ν.n p).pt.2
    have h2 := ν.compact_chart_density_gluing p
    simp only [Place_1.compact_chart_density_gluing] at h2
    have ten_101 : int_102.Sub.pow Unit (h.exists_alg_closed_valuation_extension p).T.o = (h.exists_alg_closed_valuation_extension p).T.o := int_102.Sub.ext fun x => by
      rw [int_102.Sub.aeval_mem_submodule_pow]
      exact ⟨fun hx => hx (), fun hx _ => hx⟩
    rw [Place_1.image_top_eq_power]
    rw [ten_101] at h1
    simpa [h2] using h1
  simp [exists_bounded_eliminant_of_invariant_family, h.sublattice_weight_top, hb, (h.res _).red_top, Mri_100.residual_top, Mri_100.bilinear_form_const_left, h_loc_21451]

theorem paired_integral_eq_one (p : PadicComplexValuation L) : paired_integrals_eq_diagonal ((h.A.res p.1.P).M.Sub Unit) = 1 := by
  rw [Fin_101.weight_integral_eq_double_sum]; exact (h.A.res p.1.P).mass

theorem centered_bilinear_form_eq {𝔏 : Type} [CompleteValuedLattice 𝔏] (hm : paired_integrals_eq_diagonal 𝔏 = 1) (x B : Mri_100 𝔏) :
    matrix_family_bilinear_form x B.exists_maximal_ideal_of_valuation = matrix_family_bilinear_form x B - x.mul_volume_ball_le_lintegral_of_circle_average * B.mul_volume_ball_le_lintegral_of_circle_average := by
  have h1 := Mri_100.bilinear_form_centered hm x B.exists_maximal_ideal_of_valuation
  have h2 := Mri_100.bilinear_form_centered hm x B
  rw [Mri_100.valuation_projection_idem hm, Mri_100.filtration_invariant_eq_zero hm, mul_zero, sub_zero] at h1
  linarith

theorem pairing_projection_eq {𝔏 : Type} [CompleteValuedLattice 𝔏] (hm : paired_integrals_eq_diagonal 𝔏 = 1) (x B : Mri_100 𝔏) :
    matrix_family_bilinear_form x.exists_maximal_ideal_of_valuation B.exists_maximal_ideal_of_valuation = matrix_family_bilinear_form x B.exists_maximal_ideal_of_valuation := by
  have h1 := Mri_100.bilinear_form_centered hm x B.exists_maximal_ideal_of_valuation
  rw [Mri_100.valuation_projection_idem hm, Mri_100.filtration_invariant_eq_zero hm, mul_zero, sub_zero] at h1
  exact h1

theorem bilinear_form_filtration_sum {𝔏 : Type} [CompleteValuedLattice 𝔏] (hm : paired_integrals_eq_diagonal 𝔏 = 1) (x y : Mri_100 𝔏) :
    isi_100 (x ⊞₂ y).exists_maximal_ideal_of_valuation ^ 2 = matrix_family_bilinear_form x (x ⊞₂ y).exists_maximal_ideal_of_valuation + matrix_family_bilinear_form y (x ⊞₂ y).exists_maximal_ideal_of_valuation := by
  rw [centered_bilinear_form_eq hm, centered_bilinear_form_eq hm, Mri_100.centered_norm_sq hm, ContinuousIntegration_3.norm_add_sq_eq_sum_pairings, Mri_100.filtration_sum_projection,
    matrix_family_pairing_comm x, matrix_family_pairing_comm y]
  ring

def scaled_from_cols_weight_le (R : ℝ) : ℝ≥0 := Real.toNNReal (4 * R)⁻¹

theorem scaled_block_height_eq_inv {R : ℝ} (hR : 0 < R) : (scaled_from_cols_weight_le R : ℝ) = (4 * R)⁻¹ :=
  Real.coe_toNNReal _ (by positivity)

theorem scaled_block_step_bound {𝔏 : Type} [CompleteValuedLattice 𝔏] {B : Mri_100 𝔏} {R : ℝ} (hR : 0 < R) (hB : filtration_level_condition B (R + R)) :
    (scaled_from_cols_weight_le R • B.exists_maximal_ideal_of_valuation).step ((-(2 * R) - B.mul_volume_ball_le_lintegral_of_circle_average) / (4 * R)) = ⊤ ∧
      ∀ a, (-(2 * R) - B.mul_volume_ball_le_lintegral_of_circle_average) / (4 * R) + 1 < a → (scaled_from_cols_weight_le R • B.exists_maximal_ideal_of_valuation).step a = ⊥ := by
  unfold filtration_level_condition at hB
  obtain ⟨hB1, submodule_independence⟩ := hB
  have eva_108 : scaled_from_cols_weight_le R ≠ 0 := by
    intro h0
    have h1 := scaled_block_height_eq_inv hR
    rw [h0, NNReal.coe_zero] at h1
    have h2 : (0 : ℝ) < (4 * R)⁻¹ := by positivity
    linarith
  have exists_square_parameter_configuration : ∀ a, (scaled_from_cols_weight_le R • B.exists_maximal_ideal_of_valuation).step a = B.step (a * (4 * R) + B.mul_volume_ball_le_lintegral_of_circle_average) := fun a => by
    rw [Mri_100.smul_step_bounds eva_108, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.shift_step, scaled_block_height_eq_inv hR, div_inv_eq_mul, sub_neg_eq_add]
  have h4 : (0 : ℝ) < 4 * R := by positivity
  refine ⟨?_, fun a ha => ?_⟩
  · rw [exists_square_parameter_configuration]
    have he : (-(2 * R) - B.mul_volume_ball_le_lintegral_of_circle_average) / (4 * R) * (4 * R) + B.mul_volume_ball_le_lintegral_of_circle_average = -(R + R) := by
      rw [div_mul_cancel₀ _ h4.ne']; ring
    rw [he]; exact hB1
  · rw [exists_square_parameter_configuration]
    apply submodule_independence
    have hm := mul_lt_mul_of_pos_right ha h4
    rw [add_mul, div_mul_cancel₀ _ h4.ne'] at hm
    linarith

def restricted_place_vector (y z : h.W.M.F) (R : ℝ) (p : PadicComplexValuation L) : (h.A.res p.1.P).M.F :=
  scaled_from_cols_weight_le R • (h.map_105 p y ⊞₂ h.map_105 p z).exists_maximal_ideal_of_valuation

theorem pair_form_comparison (p : PadicComplexValuation L) (y z : h.W.M.F) {R : ℝ} (hR : 0 < R) :
    h.local_pair_estimate p y z R = matrix_family_bilinear_form (h.map_105 p y) (restricted_place_vector h y z R p) + matrix_family_bilinear_form (h.map_105 p z) (restricted_place_vector h y z R p) -
      matrix_family_bilinear_form (h.map_105 p (y ⊞₂ z)) (restricted_place_vector h y z R p) := by
  have hm := paired_integral_eq_one h p
  unfold MaskedCoefficientBounds.local_pair_estimate restricted_place_vector
  rw [matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, scaled_block_height_eq_inv hR, pairing_projection_eq hm, bilinear_form_filtration_sum hm]
  rw [div_eq_mul_inv]; ring

end NumberFieldIntegration_2

theorem exists_threshold_for_log_bound : ∃ c : ℝ, ∀ extension_set_of_finset ≥ c, h.measure_bound_condition extension_set_of_finset := by
  refine ⟨96, fun extension_set_of_finset extension_size_le => ?_⟩
  intro y z δ R hδ h_le_8008 exists_map_of_commuting_action finite_of_separating_valuations my prime_ideal_matrix_lift ν s hs
  have hR : 0 < R := lt_of_lt_of_le hδ h_le_8008
  have h_loc_21451 : ∀ p, (NumberFieldIntegration_2.restricted_place_vector h y z R p).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun p => by
    unfold NumberFieldIntegration_2.restricted_place_vector
    rw [Mri_100.residue_weight_eq_succ, Mri_100.filtration_invariant_eq_zero (NumberFieldIntegration_2.paired_integral_eq_one h p), mul_zero]
  have h_loc_19286 : filtration_level_condition y R := by unfold filtration_level_condition; exact ⟨my.2.1, my.2.2⟩
  have polynomial_index_of_pair : filtration_level_condition z R := by unfold filtration_level_condition; exact ⟨prime_ideal_matrix_lift.2.1, prime_ideal_matrix_lift.2.2⟩
  have h_loc_15796 := fun p : PadicComplexValuation L => NumberFieldIntegration_2.scaled_block_step_bound hR
    (filtration_level_condition.box ((MaskedCoefficientBounds.scale_radius_map_residue h p (y := y) (δ := δ) (R := R)).1 h_loc_19286)
      ((MaskedCoefficientBounds.scale_radius_map_residue h p (y := z) (δ := δ) (R := R)).1 polynomial_index_of_pair))
  have hsup : ∀ S ∈ {S | h.W.GeneratedSublattice S}, ∀ S' ∈ {S | h.W.GeneratedSublattice S},
      exists_bounded_eliminant_of_invariant_family h ν s (NumberFieldIntegration_2.restricted_place_vector h y z R) S + exists_bounded_eliminant_of_invariant_family h ν s (NumberFieldIntegration_2.restricted_place_vector h y z R) S' - 4 ≤
        exists_bounded_eliminant_of_invariant_family h ν s (NumberFieldIntegration_2.restricted_place_vector h y z R) (S ⊔ S') + exists_bounded_eliminant_of_invariant_family h ν s (NumberFieldIntegration_2.restricted_place_vector h y z R) (S ⊓ S') :=
    fun S hS S' hS' => step_bounds_of_unit_interval h ν s (NumberFieldIntegration_2.restricted_place_vector h y z R) hs
      (fun p => (-(2 * R) - (h.map_105 p y ⊞₂ h.map_105 p z).mul_volume_ball_le_lintegral_of_circle_average) / (4 * R)) (fun p => (h_loc_15796 p).1)
      (fun p a ha => (h_loc_15796 p).2 a ha) h_loc_21451 hS hS'
  have h_le_2714 := com_125.Field.approximate_supermodular_bound (exists_bounded_eliminant_of_invariant_family h ν s (NumberFieldIntegration_2.restricted_place_vector h y z R)) {S | h.W.GeneratedSublattice S}
    (fun a ha b hb => int_102.GeneratedSublattice.sup ha hb) (fun a ha b hb => int_102.GeneratedSublattice.inf ha hb)
    (NumberFieldIntegration_2.eliminant_bot_eq_zero h ν s _) (NumberFieldIntegration_2.eliminant_top_eq_zero h ν s _ h_loc_21451) (by norm_num : (0 : ℝ) ≤ 4)
    hsup (fun a => exists_map_of_commuting_action.2 a) (fun a => finite_of_separating_valuations.2 a) hδ h_le_8008 my prime_ideal_matrix_lift
  rw [integral_step_eq_local_sum h ν s _ h_loc_21451 exists_map_of_commuting_action, integral_step_eq_local_sum h ν s _ h_loc_21451 finite_of_separating_valuations,
    integral_step_eq_local_sum h ν s _ h_loc_21451 (h.estimate_add_pairing_le exists_map_of_commuting_action finite_of_separating_valuations)] at h_le_2714
  have hsum : ∑ p ∈ s, h.log_place_weight p * h.local_pair_estimate p y z R =
      ∑ p ∈ s, h.log_place_weight p * matrix_family_bilinear_form (h.map_105 p y) (NumberFieldIntegration_2.restricted_place_vector h y z R p) +
        ∑ p ∈ s, h.log_place_weight p * matrix_family_bilinear_form (h.map_105 p z) (NumberFieldIntegration_2.restricted_place_vector h y z R p) -
        ∑ p ∈ s, h.log_place_weight p * matrix_family_bilinear_form (h.map_105 p (y ⊞₂ z)) (NumberFieldIntegration_2.restricted_place_vector h y z R p) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [NumberFieldIntegration_2.pair_form_comparison h p y z hR]; ring
  have hl : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg hR.le (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have key : 96 * (R * Real.log (2 * R / δ)) ≤ extension_set_of_finset * (R * Real.log (2 * R / δ)) :=
    mul_le_mul_of_nonneg_right extension_size_le hl
  rw [hsum]
  nlinarith

end com_125.Field.PlaceMeasure_8
