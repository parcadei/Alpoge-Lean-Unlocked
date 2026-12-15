import P.DisjointIndexBlocks_M18618
import P.PrimePowPos_M84837
import P.MatrixFamilyPairingComm_M10674
import P.DistNormalizeLeOfZero_M88122
import P.ExistsUniformWeightPowerBound_M00188

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 MetricCone

theorem reduction_hypothesis_holds_3 : prime_place_bound_of_height_transfer := by
  intro h_loc_21951 h_loc_8922 h_loc_11712 A n S 𝒜 σ _ _ _ _ Z w a b y y' e e' p m m' hF hy hy' hR hR' hlt
  have L := h_loc_21951 S
  obtain ⟨P, hP, ⟨h1, h2⟩, -, -, hd, hip⟩ :=
    L.exists_of_small_exception (L.and (L.and hR hR') (h_loc_8922 S y y' hy hy').2.2) hlt
  obtain ⟨E, hE⟩ := hF P hP
  have d1 : dist (A.map_105 P y) (S.field_range_le_of_ratios_generate w a P E) ≤ e := h1.2 E hE
  have d2 : dist (A.map_105 P y') (S.field_range_le_of_ratios_generate w b P E) ≤ e' := h2.2 E hE
  have lie_bracket_eq_zero_of_ne : 0 ≤ e' := dist_nonneg.trans d2
  have hL := h_loc_11712 S P w E hP h1.1 hE.1
  obtain ⟨hdist, hna, parabolic_automorphism_of_scale, length_condition⟩ := hL.metric a b
  obtain ⟨-, hnb, hmb, -⟩ := hL.metric b a
  have key : ∀ x z : (A.exists_residue_specialization P).M.F, |isi_100 x - isi_100 z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  have h_loc_18941 : Ari_102.paired_integrals_eq_diagonal ((A.exists_residue_specialization P).M.Sub Unit) = 1 := (A.exists_residue_specialization P).mass
  have h_loc_6445 : |isi_100 y - g_of_lefschetz_and_symmetric_operators S a 0| ≤ e := by
    rw [← A.integrality_test_map_residue P y, ← hna]
    exact (key _ _).trans d1
  have h_loc_21451 : ∀ (x : A.M.F) (c : ℝ) (u : σ × Fin n → ℝ≥0), (S.field_range_le_of_ratios_generate w u P E).mul_volume_ball_le_lintegral_of_circle_average = 0 →
      dist (A.map_105 P x) (S.field_range_le_of_ratios_generate w u P E) ≤ c → |x.mul_volume_ball_le_lintegral_of_circle_average| ≤ c := fun x c u hu hx => by
    have t := Mri_100.abs_sub_le_dist_of_normalized h_loc_18941 (A.map_105 P x) (S.field_range_le_of_ratios_generate w u P E)
    rw [A.residue_map_preserves_invariants, hu, sub_zero] at t
    exact t.trans hx
  have h_loc_22616 := h_loc_21451 y e a parabolic_automorphism_of_scale d1
  have h_loc_15922 := h_loc_21451 y' e' b hmb d2
  have exists_eval_growth_lipschitz : dist (A.map_105 P y) (A.map_105 P y') ≤ dist y y' := by
    simpa using (A.dist_map_to_residue_field_le P).dist_le_mul y y'
  refine ⟨?_, ?_, ?_, h_loc_6445, h_loc_22616⟩
  · rw [← hdist]
    have q := dist_dist_dist_le (A.map_105 P y) (A.map_105 P y') (S.field_range_le_of_ratios_generate w a P E) (S.field_range_le_of_ratios_generate w b P E)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · have h_loc_16241 := A.pairing_le_residue_pairing P y y'
    rw [Mri_100.bilinear_form_centered (show Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 from A.paired_integrals_eq_diagonal), ← length_condition]
    have ist_101 := pairing_sub_profile_bound (A.map_105 P y) (A.map_105 P y') (S.field_range_le_of_ratios_generate w b P E)
    have ite_101 := pairing_sub_profile_bound (S.field_range_le_of_ratios_generate w b P E) (A.map_105 P y) (S.field_range_le_of_ratios_generate w a P E)
    rw [matrix_family_pairing_comm (S.field_range_le_of_ratios_generate w b P E) (A.map_105 P y), matrix_family_pairing_comm (S.field_range_le_of_ratios_generate w b P E) (S.field_range_le_of_ratios_generate w a P E), hnb] at ite_101
    rw [A.integrality_test_map_residue] at ist_101
    have hg : 0 ≤ g_of_lefschetz_and_symmetric_operators S b 0 := Real.sqrt_nonneg _
    have m1 : isi_100 y * dist (A.map_105 P y') (S.field_range_le_of_ratios_generate w b P E) ≤ e' * isi_100 y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (matrix_norm_nonneg _)
    have dot_product_singleton_words : g_of_lefschetz_and_symmetric_operators S b 0 * dist (A.map_105 P y) (S.field_range_le_of_ratios_generate w a P E) ≤ e * g_of_lefschetz_and_symmetric_operators S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have ad_cube_apply_eq_ad_apply : e' * isi_100 y ≤ e' * (g_of_lefschetz_and_symmetric_operators S a 0 + e) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h_loc_6445).2]) lie_bracket_eq_zero_of_ne
    have height_bound_prod : |y.mul_volume_ball_le_lintegral_of_circle_average * y'.mul_volume_ball_le_lintegral_of_circle_average| ≤ e * e' := by
      rw [abs_mul]
      exact mul_le_mul h_loc_22616 h_loc_15922 (abs_nonneg _) ((abs_nonneg _).trans h_loc_22616)
    have derivation_coordinate_eq_sum := abs_le.1 ist_101
    have deriv_eq_sub_base_value := abs_le.1 ite_101
    have tensor_valuation_bound := abs_le.1 height_bound_prod
    rw [abs_le]
    constructor <;> nlinarith [derivation_coordinate_eq_sum.1, derivation_coordinate_eq_sum.2, deriv_eq_sub_base_value.1, deriv_eq_sub_base_value.2, tensor_valuation_bound.1, tensor_valuation_bound.2]
  · have hc : A.map_105 P y.exists_maximal_ideal_of_valuation = (A.map_105 P y).exists_maximal_ideal_of_valuation := by
      rw [show y.exists_maximal_ideal_of_valuation = y.represents_ultralimit_scalar_action (-y.mul_volume_ball_le_lintegral_of_circle_average) from rfl, A.residue_map_commutes_with_scaling, ← A.residue_map_preserves_invariants P y]
      rfl
    have hz : (S.field_range_le_of_ratios_generate w a P E).exists_maximal_ideal_of_valuation = S.field_range_le_of_ratios_generate w a P E := by
      rw [show (S.field_range_le_of_ratios_generate w a P E).exists_maximal_ideal_of_valuation = (S.field_range_le_of_ratios_generate w a P E).represents_ultralimit_scalar_action (-(S.field_range_le_of_ratios_generate w a P E).mul_volume_ball_le_lintegral_of_circle_average) from rfl, parabolic_automorphism_of_scale,
        neg_zero]
      simp
    rw [← A.integrality_test_map_residue P y.exists_maximal_ideal_of_valuation, hc, ← hna, ← hz]
    exact (key _ _).trans ((Mri_100.dist_normalize_le_of_zero h_loc_18941 _ _).trans d1)

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets
