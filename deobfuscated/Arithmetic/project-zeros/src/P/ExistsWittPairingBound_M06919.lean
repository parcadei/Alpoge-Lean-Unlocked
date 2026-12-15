module

public import P.WeightSequenceData_M83083
public import P.ResidueErrorProjectionEq_M58109
public import P.ExistsWittWeightBound_M89834
public import P.CoordinateIndexVal_M50145

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_6
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_witt_pairing_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.WeightSequenceData, E.galois_weight_bound_1 F.m F.r (E.Z ^ k')⁻¹ (E.frame_vanishing_and_independence F.v) →
      E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) + E.S.b (witt_lift_matrix_condition E.w.W F.X.V) (E.S.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (F.B ⊞₂ witt_lift_matrix_condition E.w.W F.X.V) (E.S.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) := by
  intro k
  obtain ⟨translated_coordinate_estimate, cs, hs⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.residue_bilinear_form_error_bound (L := L) 6 k
  obtain ⟨pairing_eq_zero_of_weight_sum_ne_zero_1, co, ho⟩ := NumberFieldDistribution_5.residue_error_dist_le (L := L) (translated_coordinate_estimate + 1)
  obtain ⟨cn, hn⟩ := NumberFieldDistribution_5.exists_witt_weight_bound (L := L)
  refine ⟨pairing_eq_zero_of_weight_sum_ne_zero_1, max (max cs co) (max cn (translated_coordinate_estimate + 4)), fun E hE F hR => ?_⟩
  have h_mem_2178 : E.AffineRelationSystem cs := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_loc_22671 : E.AffineRelationSystem co := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_loc_1323 : E.AffineRelationSystem cn := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hc : translated_coordinate_estimate + 4 ≤ max (max cs co) (max cn (translated_coordinate_estimate + 4)) := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨weight_le, h_le_952, h_mem_291, hVn, hd, hip⟩ := hn E h_loc_1323 F
  have exists_linear_derivation_matrix := ho E h_loc_22671 F hR
  have int_109 := E.number_field_measure_eq
  have h_diff : 0 < E.Z := by linarith
  have map_zeta_ratio : 1 ≤ E.Z := by linarith
  have hcR : translated_coordinate_estimate + 4 ≤ E.nat_matrix_to_real := hc.trans hE.1
  have hZT : E.Z ^ (translated_coordinate_estimate + 4) ≤ E.sc.T := (pow_le_pow_right₀ map_zeta_ratio hc).trans hE.2.1
  have pol_110 : 1 ≤ E.sc.T := (one_le_pow₀ map_zeta_ratio).trans hZT
  have adj_101 : 0 < E.sc.T := by linarith
  have h_loc_22088 : E.sc.T ^ E.nat_matrix_to_real ≤ E.g.β := E.log_terms_le_fractional_powers.1.2.2.2.1
  have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.log_terms_le_fractional_powers.1.1.1
  have h_ne_zero_1056 : 0 < E.g.β := lt_of_lt_of_le (pow_pos adj_101 _) h_loc_22088
  have h_loc_6344 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (translated_coordinate_estimate + 1))⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right he (pow_nonneg adj_101.le 2)
      _ ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos adj_101 3) (pow_le_pow_right₀ pol_110 (by omega)))
            (pow_nonneg adj_101.le 2)
      _ = E.sc.T⁻¹ := by field_simp; try ring
      _ ≤ (E.Z ^ (translated_coordinate_estimate + 4))⁻¹ := inv_anti₀ (pow_pos h_diff _) hZT
      _ ≤ (E.Z ^ (translated_coordinate_estimate + 1))⁻¹ := inv_anti₀ (pow_pos h_diff _) (pow_le_pow_right₀ map_zeta_ratio (by omega))
  have hε : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error F.B) (E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W F.X.V)) - matrix_family_bilinear_form F.B (witt_lift_matrix_condition E.w.W F.X.V) ≤ (E.Z ^ translated_coordinate_estimate)⁻¹ := by
    have h2 : 2 * (E.Z ^ (translated_coordinate_estimate + 1))⁻¹ ≤ (E.Z ^ translated_coordinate_estimate)⁻¹ := by
      rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
      have : 2 * E.Z⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one h_diff]; linarith
      calc (E.Z ^ translated_coordinate_estimate)⁻¹ * (2 * E.Z⁻¹) ≤ (E.Z ^ translated_coordinate_estimate)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left this (inv_nonneg.2 (pow_nonneg h_diff.le _))
        _ = (E.Z ^ translated_coordinate_estimate)⁻¹ := mul_one _
    linarith
  have hvol : E.S.compact_chart_density_gluing (E.S.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) = 0 := (E.S.exists_alg_closed_valuation_extension.filtration_projection_properties F.lagrange_numerator F.lagrange_numerator).2.1
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg h_ne_zero_1056.le h_diff.le)
  have hdist : dist (E.S.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) ProjectiveKobayashiChain.o ≤ E.A * E.Z ^ 6 := by
    rw [hA]
    calc dist (E.S.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) ProjectiveKobayashiChain.o ≤ E.g.β * E.Z ^ 6 := hd
      _ ≤ E.g.β * E.Z * E.Z ^ 6 := by
          have : E.g.β * E.Z ^ 6 ≤ E.g.β * E.Z ^ 6 * E.Z :=
            le_mul_of_one_le_right (mul_nonneg h_ne_zero_1056.le (pow_nonneg h_diff.le _)) map_zeta_ratio
          linarith [show E.g.β * E.Z ^ 6 * E.Z = E.g.β * E.Z * E.Z ^ 6 by ring]
  have h_loc_13110 : isi_100 F.B ≤ E.Z ^ 6 := h_le_952.trans (le_self_pow₀ map_zeta_ratio (by norm_num))
  have h_loc_16982 : isi_100 (witt_lift_matrix_condition E.w.W F.X.V) ≤ E.Z ^ 6 :=
    hVn.trans (pow_le_pow_right₀ map_zeta_ratio (by norm_num))
  exact hs E h_mem_2178 F.B (witt_lift_matrix_condition E.w.W F.X.V) (E.S.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) weight_le h_mem_291 h_loc_13110 h_loc_16982 hε hvol hdist

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_6

end
