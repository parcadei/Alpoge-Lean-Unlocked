module

public import P.DisjointAverageNormDistBounds_M85473
public import P.ExtendedAuxiliaryPolynomialBounds_M14356
public import P.EvaluationConditionSmul_M42866
public import P.WeightedSumOnCountFibre_M75290
public import P.UniformizationOfEncodingBounds_M69489
public import P.UniformOfCoordinateExtension_M43038
public import P.ScaleErrorLeInvPow_M87635
public import P.NormFinsetSumLe_M64123
public import P.BoundedAndZeroSmul_M52753
public import P.BilinearFormLowerBound_M42036
public import P.GaloisFieldMeasureCondition_M09036

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticMeasure_10
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem different_projection_eq_zero (E : BlowupSequenceOpenCover L) {m q : ℕ} [NeZero q] {a : galois_weight_type L} {X : characteristic_locus → mem_of_coordinate_extension E.w.D q}
    (hf : E.EncodingSizeBounds m a q) (hX : siegel_uniformization_1 X) : (E.ℛ.pow_100 a q X).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  obtain ⟨h1, hn, -, ha, hq⟩ := hf
  exact (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X, h1, hn, ha, ha, hq, hX, rfl⟩).1.1

theorem finite_action_finset_sum (E : BlowupSequenceOpenCover L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
    (prime_power_fiber_scaling_finset_sum s u).mul_volume_ball_le_lintegral_of_circle_average = ∑ i ∈ s, (u i).mul_volume_ball_le_lintegral_of_circle_average := by
  have key : ∀ l : List E.w.W.M.F, (l.foldr (· ⊞₂ ·) 0).mul_volume_ball_le_lintegral_of_circle_average = (l.map Mri_100.mul_volume_ball_le_lintegral_of_circle_average).sum := by
    intro l
    induction l with
    | nil => simpa using Mri_100.projection_eq_zero_of_galois
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, Mri_100.filtration_sum_projection, ih]
  unfold prime_power_fiber_scaling_finset_sum
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem distinguished_height_bounds : ∀ κ : ℕ, ∃ κ' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ →
    F.p.mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ F.distinguished_filtration.mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ isi_100 F.p ≤ E.Z ^ κ' ∧ isi_100 F.distinguished_filtration ≤ E.Z ^ κ' := by
  intro κ
  obtain ⟨nat_matrix_to_real, hR⟩ := exists_uniform_different_bound_1 (L := L)
  obtain ⟨cF, hF⟩ := exists_uniform_differential_point_bound_1 (L := L)
  refine ⟨κ + 2, nat_matrix_to_real + cF, fun E hE F hM => ?_⟩
  obtain ⟨h_loc_15316, -, -, -⟩ := hF E (hE.mono (by omega)) F
  obtain ⟨hUX, h_loc_21130, -, -⟩ := arithmetic_indices_spec F
  have h_loc_21308 : E.EncodingSizeBounds F.m F.exists_rational_intertwiner_of_weight_vanishing F.q := h_loc_15316 F.exists_rational_intertwiner_of_weight_vanishing (by simp) F.q (by simp)
  have pairing_sub_left : E.EncodingSizeBounds F.m F.s F.q₁ := h_loc_15316 F.s (by simp) F.q₁ (by simp)
  have hfy : E.EncodingSizeBounds F.m F.y F.q₁ := h_loc_15316 F.y (by simp) F.q₁ (by simp)
  have h_loc_10156 : ∀ k, siegel_uniformization_1 (F.sequence_index_bound k) := fun k => FieldVolume_1.uniform_of_coordinate_extension E F.sequence_index_bound h_loc_21130 k
  have hp0 : F.p.mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    show (E.ℛ.pow_100 F.exists_rational_intertwiner_of_weight_vanishing F.q F.X ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ fun k => E.ℛ.pow_100 F.s F.q₁ (F.sequence_index_bound k)).mul_volume_ball_le_lintegral_of_circle_average = 0
    rw [Mri_100.filtration_sum_projection, different_projection_eq_zero E h_loc_21308 hUX, finite_action_finset_sum,
      Finset.sum_eq_zero fun k _ => different_projection_eq_zero E pairing_sub_left (h_loc_10156 k), add_zero]
  have h_loc_7007 : F.distinguished_filtration.mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    show (prime_power_fiber_scaling_finset_sum Finset.univ fun k => E.ℛ.pow_100 F.y F.q₁ (F.sequence_index_bound k)).mul_volume_ball_le_lintegral_of_circle_average = 0
    rw [finite_action_finset_sum]
    exact Finset.sum_eq_zero fun k _ => different_projection_eq_zero E hfy (h_loc_10156 k)
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have hnr : ∀ {q : ℕ} [NeZero q] {a : galois_weight_type L} {X : characteristic_locus → mem_of_coordinate_extension E.w.D q}, E.EncodingSizeBounds F.m a q → siegel_uniformization_1 X →
      isi_100 (E.ℛ.pow_100 a q X) ≤ E.Z := by
    intro q _ a X hf hX
    have h := hR E (hE.mono (by omega)) F.m q a X hf hX
    have h0 := matrix_norm_nonneg (E.ℛ.pow_100 a q X)
    nlinarith
  have hsum : ∀ a : galois_weight_type L, E.EncodingSizeBounds F.m a F.q₁ →
      isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun k => E.ℛ.pow_100 a F.q₁ (F.sequence_index_bound k)) ≤ E.Z ^ (κ + 1) := by
    intro a hf
    have h1 := ExtendedRiemannHypothesis_1.NumberFieldMeasure_4.PositiveDefiniteLatticeData.norm_finset_sum_le_1 (E := E) Finset.univ fun k => E.ℛ.pow_100 a F.q₁ (F.sequence_index_bound k)
    have h2 : ∑ k : Fin F.M, isi_100 (E.ℛ.pow_100 a F.q₁ (F.sequence_index_bound k)) ≤ ∑ _k : Fin F.M, E.Z :=
      Finset.sum_le_sum fun k _ => hnr hf (h_loc_10156 k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : (F.M : ℝ) * E.Z ≤ E.Z ^ κ * E.Z := mul_le_mul_of_nonneg_right hM (by linarith)
    rw [pow_succ]
    linarith
  have h_le_1571 : E.Z ≤ E.Z ^ (κ + 1) := by simpa using pow_le_pow_right₀ map_zeta_ratio (show 1 ≤ κ + 1 by omega)
  have hZ2 : 2 * E.Z ^ (κ + 1) ≤ E.Z ^ (κ + 2) := by
    rw [show κ + 2 = (κ + 1) + 1 by omega, pow_succ E.Z (κ + 1)]; nlinarith [one_le_pow₀ (n := κ + 1) map_zeta_ratio, E.number_field_measure_eq]
  refine ⟨hp0, h_loc_7007, ?_, ?_⟩
  · show isi_100 (E.ℛ.pow_100 F.exists_rational_intertwiner_of_weight_vanishing F.q F.X ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ fun k => E.ℛ.pow_100 F.s F.q₁ (F.sequence_index_bound k)) ≤ _
    have h1 := ExtendedRiemannHypothesis_1.GaloisLogMeasure.uniformization_weighted_bound (E.ℛ.pow_100 F.exists_rational_intertwiner_of_weight_vanishing F.q F.X) (prime_power_fiber_scaling_finset_sum Finset.univ fun k => E.ℛ.pow_100 F.s F.q₁ (F.sequence_index_bound k))
    have h2 := hnr h_loc_21308 hUX
    have h3 := hsum F.s pairing_sub_left
    linarith
  · have h3 := hsum F.y hfy
    have : isi_100 F.distinguished_filtration ≤ E.Z ^ (κ + 1) := h3
    linarith [one_le_pow₀ (n := κ + 1) map_zeta_ratio]

theorem filtered_matrix_lower_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices,
    (F.M : ℝ) ≤ E.Z ^ κ → (∀ j, -(E.Z ^ k)⁻¹ ≤ matrix_family_bilinear_form (F.arithmetic_analytic_parametrization_base_change j) F.p) ∧ -(E.Z ^ k)⁻¹ ≤ matrix_family_bilinear_form F.p F.FilteredCoefficientConditions := by
  intro κ k
  obtain ⟨cF, hF⟩ := exists_uniform_differential_point_bound_1 (L := L)
  refine ⟨cF + (k + 2 * κ + 3), fun E hE F hM => ?_⟩
  obtain ⟨h_loc_15316, -, -, -⟩ := hF E (hE.mono (by omega)) F
  obtain ⟨hUX, h_loc_21130, hUc, -⟩ := arithmetic_indices_spec F
  have h_loc_10156 : ∀ k, siegel_uniformization_1 (F.sequence_index_bound k) := fun k => FieldVolume_1.uniform_of_coordinate_extension E F.sequence_index_bound h_loc_21130 k
  have h_loc_21308 : E.EncodingSizeBounds F.m F.exists_rational_intertwiner_of_weight_vanishing F.q := h_loc_15316 F.exists_rational_intertwiner_of_weight_vanishing (by simp) F.q (by simp)
  have pairing_sub_left : E.EncodingSizeBounds F.m F.s F.q₁ := h_loc_15316 F.s (by simp) F.q₁ (by simp)
  have hfc : E.EncodingSizeBounds F.m F.c F.q := h_loc_15316 F.c (by simp) F.q (by simp)
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have hneg : ∀ {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : galois_weight_type L} {X : characteristic_locus → mem_of_coordinate_extension E.w.D q}
      {X' : characteristic_locus → mem_of_coordinate_extension E.w.D q'}, E.EncodingSizeBounds F.m a q → E.EncodingSizeBounds F.m a' q' → siegel_uniformization_1 X → siegel_uniformization_1 X' →
      -(E.sc.e * E.sc.T ^ 2) ≤ matrix_family_bilinear_form (E.ℛ.pow_100 a q X) (E.ℛ.pow_100 a' q' X') := by
    intro q q' _ _ a a' X X' hf hf' hX hX'
    obtain ⟨h1, hn, -, ha, hq⟩ := hf
    obtain ⟨h_loc_21736, hn', -, ha', hq'⟩ := hf'
    exact E.ℛ.galois_pair_comparison hc1 ⟨h1, hn, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, ha⟩ ⟨h_loc_21736, hn', E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, ha'⟩ hq hq' hX hX'
  have hε0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.ramification_index_pos.le (by positivity)
  have h_le_8797 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2 * κ + 1))⁻¹ := ArithmeticOrbit.scale_error_le_inv_pow E _ (hE.mono (by omega))
  set ε := E.sc.e * E.sc.T ^ 2 with hε
  have h_loc_5588 : F.p = E.ℛ.pow_100 F.exists_rational_intertwiner_of_weight_vanishing F.q F.X ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ fun k => E.ℛ.pow_100 F.s F.q₁ (F.sequence_index_bound k) := rfl
  have h1 : ∀ j, -((F.M : ℝ) + 1) * ε ≤ matrix_family_bilinear_form (F.arithmetic_analytic_parametrization_base_change j) F.p := by
    intro j
    rw [h_loc_5588]
    have hb := pairing_box_add_of_opposite (F.arithmetic_analytic_parametrization_base_change j) (E.ℛ.pow_100 F.exists_rational_intertwiner_of_weight_vanishing F.q F.X) (prime_power_fiber_scaling_finset_sum Finset.univ fun k => E.ℛ.pow_100 F.s F.q₁ (F.sequence_index_bound k))
    have ht := frame_relation_condition.sum_le_bilinear_form_finset_sum Finset.univ (fun k => E.ℛ.pow_100 F.s F.q₁ (F.sequence_index_bound k)) (F.arithmetic_analytic_parametrization_base_change j)
    have h0 : -ε ≤ matrix_family_bilinear_form (F.arithmetic_analytic_parametrization_base_change j) (E.ℛ.pow_100 F.exists_rational_intertwiner_of_weight_vanishing F.q F.X) := hneg hfc h_loc_21308 (hUc j) hUX
    have hs : ∑ _k : Fin F.M, (-ε) ≤ ∑ k : Fin F.M, matrix_family_bilinear_form (F.arithmetic_analytic_parametrization_base_change j) (E.ℛ.pow_100 F.s F.q₁ (F.sequence_index_bound k)) :=
      Finset.sum_le_sum fun k _ => hneg hfc pairing_sub_left (hUc j) (h_loc_10156 k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  have h2 : -((F.M : ℝ) * ((F.M : ℝ) + 1)) * ε ≤ matrix_family_bilinear_form F.p F.C := by
    have ht := frame_relation_condition.sum_le_bilinear_form_finset_sum Finset.univ F.arithmetic_analytic_parametrization_base_change F.p
    have hl : ∀ l, -((F.M : ℝ) + 1) * ε ≤ matrix_family_bilinear_form F.p (F.arithmetic_analytic_parametrization_base_change l) := fun l => by rw [matrix_family_pairing_comm]; exact h1 l
    have hs : ∑ _l : Fin F.M, (-((F.M : ℝ) + 1) * ε) ≤ ∑ l : Fin F.M, matrix_family_bilinear_form F.p (F.arithmetic_analytic_parametrization_base_change l) :=
      Finset.sum_le_sum fun l _ => hl l
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hC : prime_power_fiber_scaling_finset_sum Finset.univ F.arithmetic_analytic_parametrization_base_change = F.C := rfl
    rw [hC] at ht
    linarith
  have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.one_le_cast_add_one
  have hK : 0 ≤ (F.M : ℝ) * ((F.M : ℝ) + 1) * ε := by positivity
  have h3 : -((F.M : ℝ) * ((F.M : ℝ) + 1) * ε) ≤ matrix_family_bilinear_form F.p F.FilteredCoefficientConditions := by
    have commute_adjoin_of_commute_pow : matrix_family_bilinear_form F.p F.FilteredCoefficientConditions = (((F.M : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * matrix_family_bilinear_form F.p F.C := by
      show matrix_family_bilinear_form F.p ((F.M : ℝ≥0)⁻¹ • F.C) = _
      rw [matrix_family_bilinear_form_smul_right]
    rw [commute_adjoin_of_commute_pow]
    push_cast
    have exc_101 : 0 ≤ (F.M : ℝ)⁻¹ := by positivity
    have mem_base_of_mem_dvr_localizations : (F.M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
    have h4 := mul_le_mul_of_nonneg_left h2 exc_101
    have h5 := mul_le_of_le_one_left hK mem_base_of_mem_dvr_localizations
    linarith
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith
  have h_diff : (0 : ℝ) < E.Z := by linarith
  have h_loc_18314 : (F.M : ℝ) * ((F.M : ℝ) + 1) ≤ 2 * E.Z ^ (2 * κ) := by
    have h_lt_1098 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ map_zeta_ratio
    have abv_100 : (F.M : ℝ) + 1 ≤ 2 * E.Z ^ κ := by linarith
    calc (F.M : ℝ) * ((F.M : ℝ) + 1) ≤ E.Z ^ κ * (2 * E.Z ^ κ) :=
          mul_le_mul hM abv_100 (by positivity) (by positivity)
      _ = 2 * E.Z ^ (2 * κ) := by rw [two_mul κ, pow_add]; ring
  have hlo_102 : 2 * E.Z ^ (2 * κ) * (E.Z ^ (k + 2 * κ + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hA : 0 < E.Z ^ (2 * κ) := by positivity
    have hB : 0 < E.Z ^ k := by positivity
    rw [show E.Z ^ (k + 2 * κ + 1) = E.Z ^ (2 * κ) * E.Z ^ k * E.Z by rw [pow_succ, pow_add]; ring]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have he : (E.Z ^ k)⁻¹ * (E.Z ^ (2 * κ) * E.Z ^ k * E.Z) = E.Z ^ (2 * κ) * E.Z := by
      field_simp
    rw [he]
    nlinarith
  have h_loc_15676 : (F.M : ℝ) * ((F.M : ℝ) + 1) * ε ≤ (E.Z ^ k)⁻¹ := by
    have h7 := mul_le_mul h_loc_18314 h_le_8797 hε0 (by positivity)
    linarith
  have h_loc_18716 : ((F.M : ℝ) + 1) * ε ≤ (F.M : ℝ) * ((F.M : ℝ) + 1) * ε := by
    have h_loc_9582 : 0 ≤ ((F.M : ℝ) + 1) * ε := by positivity
    nlinarith
  refine ⟨fun j => ?_, by linarith⟩
  have := h1 j
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticMeasure_10

end
