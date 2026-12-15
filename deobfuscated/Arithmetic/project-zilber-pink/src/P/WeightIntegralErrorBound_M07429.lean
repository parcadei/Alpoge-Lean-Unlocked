module
public import P.PairedIntegralEqWeightIntegral_M81353

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

variable (w : FlatUltrafilterModel) {sc : RationalUltrascale}

set_option maxHeartbeats 800000 in
theorem FlatUltrafilterModel.InvariantPairApproximation.weight_integral_error_bound {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc q a)
    {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) :
    |matrix_family_bilinear_form (J.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) - weight_family_integral sc.n a| ≤ 100 * sc.e * sc.T := by
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have he := sc.ramification_index_pos
  have he1 := sc.linear_count_le_log_cube
  have adj_101 : 0 < sc.T := by linarith
  have h_loc_6344 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ adj_101] at he1
  have h_le_4378 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ adj_101 (by norm_num)]; linarith)
  have h_lt_922 : sc.e ≤ 1 := by linarith
  have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt adj_101.le
  have h_le_5896 : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have h_loc_23778 : 1 ≤ √sc.T := by linarith
  have h_le_6496 : √sc.T ≤ sc.T / 10 := by nlinarith
  have h_loc_3603 : Real.log q ≤ sc.T := J.measure_eq_1
  have hH : H X = Real.log q := by rw [siegel_uniformization_1.H hX, ZMod.card]
  have dimension_eq_1 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) ^ 2 = Real.log q := by rw [local_value_sq_eq hX.1, hH]
  have h_le_5005 : 0 ≤ Real.log q := by rw [← dimension_eq_1]; positivity
  have h_ne_zero_861 : 0 ≤ isi_100 (J.Y X) := matrix_norm_nonneg _
  have hA : isi_100 (J.Y X) ≤ 2 * √sc.T := J.exists_uniform_weight_power_bound w hX
  have first_period_eq : 0 ≤ weight_family_integral sc.n a := by
    unfold weight_family_integral
    refine Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    have : (0 : ℝ) < μ := hμ
    positivity
  have h_le_1407 : 4 * sc.e / sc.T ≤ sc.e / 25 := by
    rw [div_le_div_iff₀ adj_101 (by norm_num)]; nlinarith
  have hN : sc.ω.hol_101 sc.e _ := J.names X hX
  obtain ⟨P, hP, hQ⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists _ hN (by linarith)
  obtain ⟨E, h1, hE⟩ := J.prime_pair_approximation w hX hP hQ
  have h_loc_20742 : isi_100 (witt_lift_matrix_condition (w.A.res P) X) ^ 2 = Real.log q := by rw [local_value_sq_eq hX.1, hH]
  have h_le_3263 : isi_100 (witt_lift_matrix_condition (w.A.res P) X) ≤ √sc.T :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [h_loc_20742]; exact h_loc_3603))
  have h_loc_10644 := DenseRationalPlaceSystem.pairing_le_residue_pairing P (J.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X)
  rw [residue_map_valuation_matrix P hX.1, matrix_family_pairing_comm (w.A.map_105 P (J.Y X))] at h_loc_10644
  have homogeneous_component_mem_move := pairing_sub_le_dist_mul_norm (witt_lift_matrix_condition (w.A.res P) X) (w.A.map_105 P (J.Y X)) (w.con_100 P sc.n a E)
  have height_bound_prod : isi_100 (witt_lift_matrix_condition (w.A.res P) X) * dist (w.A.map_105 P (J.Y X)) (w.con_100 P sc.n a E) ≤ √sc.T * sc.e :=
    mul_le_mul h_le_3263 h1 dist_nonneg (by positivity)
  have h_loc_4851 : (isi_100 (J.Y X) + sc.e) * (4 * sc.e / sc.T) ≤ (2 * √sc.T + 1) * (sc.e / 25) :=
    mul_le_mul (by linarith) h_le_1407 (by positivity) (by positivity)
  have h_loc_24930 := abs_le.mp hE
  have h_le_8493 : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right h_le_6496 he.le
  have h_loc_13604 : sc.e ≤ sc.e * sc.T := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.T by linarith) he.le
    linarith
  have h_le_8340 : 0 ≤ sc.e * sc.T := by positivity
  have h_loc_7700 : matrix_family_bilinear_form (J.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) ≤ weight_family_integral sc.n a + 100 * sc.e * sc.T := by
    linarith only [h_loc_10644, homogeneous_component_mem_move, height_bound_prod, h_loc_24930.2, h_loc_4851, h_le_8493, h_loc_13604, h_le_8340]
  have hcone : ∀ P ∈ sc.ω.S, (∀ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), modular_event_bound sc.τ E (exists_uniform_adjoint_residual_bound X) →
      dist (w.A.map_105 P (J.Y X)) (w.con_100 P sc.n a E) ≤ sc.e) →
      dist (w.A.map_105 P (J.Y X)) (w.A.map_105 P (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X)) ≤ sc.e +
        √((isi_100 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * weight_family_integral sc.n a +
          2 * ((isi_100 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ∧
      0 ≤ (isi_100 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * weight_family_integral sc.n a +
          2 * ((isi_100 (J.Y X) + sc.e) * (4 * sc.e / sc.T)) := by
    intro P hP hQ
    obtain ⟨E, h1, hE⟩ := J.prime_pair_approximation w hX hP hQ
    rw [residue_map_valuation_matrix P hX.1]
    have h_loc_5286 : isi_100 (witt_lift_matrix_condition (w.A.res P) X) ^ 2 = Real.log q := by rw [local_value_sq_eq hX.1, hH]
    have hnc : isi_100 (w.con_100 P sc.n a E) ≤ isi_100 (J.Y X) + sc.e := by
      have h_loc_16003 := dist_triangle (w.con_100 P sc.n a E) (w.A.map_105 P (J.Y X)) 0
      have h_loc_21736 : dist (w.con_100 P sc.n a E) (w.A.map_105 P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
      have hr : isi_100 (w.A.map_105 P (J.Y X)) = isi_100 (J.Y X) := DenseRationalPlaceSystem.integrality_test_map_residue P _
      have hc0 : isi_100 (w.con_100 P sc.n a E) = dist (w.con_100 P sc.n a E) 0 := rfl
      have hr0 : isi_100 (w.A.map_105 P (J.Y X)) = dist (w.A.map_105 P (J.Y X)) 0 := rfl
      linarith
    have hc0 := matrix_norm_nonneg (w.con_100 P sc.n a E)
    have h_loc_24930 := abs_le.mp hE
    rw [matrix_family_pairing_comm] at h_loc_24930
    have h_loc_12723 : dist (w.con_100 P sc.n a E) (witt_lift_matrix_condition (w.A.res P) X) ^ 2 ≤
        (isi_100 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * weight_family_integral sc.n a +
          2 * ((isi_100 (J.Y X) + sc.e) * (4 * sc.e / sc.T)) := by
      rw [dist_sq_eq_symm_integral, h_loc_5286]; nlinarith
    refine ⟨?_, le_trans (sq_nonneg _) h_loc_12723⟩
    calc dist (w.A.map_105 P (J.Y X)) (witt_lift_matrix_condition (w.A.res P) X)
        ≤ dist (w.A.map_105 P (J.Y X)) (w.con_100 P sc.n a E) + dist (w.con_100 P sc.n a E) (witt_lift_matrix_condition (w.A.res P) X) :=
          dist_triangle _ _ _
      _ ≤ _ := add_le_add h1 (Real.le_sqrt_of_sq_le h_loc_12723)
  have hM := indexed_polynomial_family_parameter_condition.hol_101.mono _ hN le_rfl fun P hP hQ => (hcone P hP hQ).1
  have hlo_118 := (hcone P hP hQ).2
  have hle_122 : H X ≤ √sc.T ^ 2 := by rw [hsq, hH]; exact h_loc_3603
  have hFa := weighted_fiber_estimate_of_entropy w hX.1 h_loc_23778 he h_lt_922 hle_122
  rw [hsq] at hFa
  have h_loc_2793 := J.approx X hX
  have h_ne_zero_650 : 0 ≤ 10 * sc.T / sc.e := by positivity
  have h_le_7940 : 10 * sc.T / sc.e ≤ 10 * sc.T ^ 2 / sc.e := by
    apply div_le_div_of_nonneg_right _ he.le; nlinarith
  have h_le_4192 : 2000 * (√sc.T + 1) ≤ 2000 * (sc.T + 1) := by linarith
  have h_loc_13512 := scale_error_bound (S := sc.G + 10 * sc.T / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) hT hle_120 he he1 sc.bound_trans_eq h_ne_zero_650 h_le_7940
    (by positivity) h_le_4192 rfl rfl
  have h_loc_240 := (by linarith only [h_loc_13512, h_le_4378] : sc.e + (sc.G + 2000 * (√sc.T + 1) + 2000 * (sc.G + 10 * sc.T / sc.e + 2) *
      (2 * (sc.G + 10 * sc.T / sc.e + 2) / sc.e)) / (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) * sc.ω.Λ) < 1)
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [h_ne_zero_650, h_lt_922]
  have hS2 : 10 * sc.T / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [h_lt_922, hle_120, hT]
  have h_lt_1189 : 0 < sc.G + 10 * sc.T / sc.e + 2 := by linarith only [h_ne_zero_650, hle_120, hT]
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) := by positivity
  have key := w.weighted_fiber_distance_bound h_loc_2793 hFa he hS1 hS2 hK0 sc.ω hM h_loc_240
  have h_loc_9582 : √(8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)))) = sc.e := by
    have valuation_extension_6 : 8 * (sc.G + 10 * sc.T / sc.e + 2) ≠ 0 := by positivity
    rw [show 8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ valuation_extension_6]]
    exact Real.sqrt_sq he.le
  rw [h_loc_9582, dimension_eq_1] at key
  have det_eq_weight_two_minor := Real.sq_sqrt hlo_118
  have hs0 := Real.sqrt_nonneg ((isi_100 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * weight_family_integral sc.n a +
    2 * ((isi_100 (J.Y X) + sc.e) * (4 * sc.e / sc.T)))
  have h_le_4387 : (isi_100 (J.Y X) + sc.e) ^ 2 ≤ (2 * √sc.T + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hA, h_lt_922]) 2
  have h_le_3087 : (2 * √sc.T + 1) ^ 2 = 4 * sc.T + 4 * √sc.T + 1 := by
    have : (2 * √sc.T + 1) ^ 2 = 4 * √sc.T ^ 2 + 4 * √sc.T + 1 := by ring
    rw [this, hsq]
  have h_le_5509 : (2 * √sc.T + 1) * (sc.e / 25) ≤ 1 := by
    have h_loc_21736 : 2 * √sc.T + 1 ≤ sc.T := by linarith only [h_le_6496, hT]
    have h2' : sc.e / 25 ≤ 1 / sc.T := by linarith only [he1, he]
    calc (2 * √sc.T + 1) * (sc.e / 25) ≤ sc.T * (1 / sc.T) :=
          mul_le_mul h_loc_21736 h2' (by positivity) adj_101.le
      _ = 1 := by field_simp
  have h_loc_102 : (isi_100 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * weight_family_integral sc.n a +
      2 * ((isi_100 (J.Y X) + sc.e) * (4 * sc.e / sc.T)) ≤ (3 * √sc.T) ^ 2 := by
    have h_loc_8875 : (3 * √sc.T) ^ 2 = 9 * sc.T := by
      have : (3 * √sc.T) ^ 2 = 9 * √sc.T ^ 2 := by ring
      rw [this, hsq]
    rw [h_loc_8875]
    linarith only [h_le_4387, h_le_3087, h_loc_4851, h_le_5509, h_loc_3603, first_period_eq, h_le_6496, hT]
  have h_le_7763 : √((isi_100 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * weight_family_integral sc.n a +
      2 * ((isi_100 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ≤ 3 * √sc.T := by
    rw [show 3 * √sc.T = √((3 * √sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt h_loc_102
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (sc.e + √((isi_100 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * weight_family_integral sc.n a +
      2 * ((isi_100 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 =
      √((isi_100 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * weight_family_integral sc.n a +
      2 * ((isi_100 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ^ 2 + 28 * (√((isi_100 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * weight_family_integral sc.n a +
      2 * ((isi_100 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) * sc.e) + 196 * (sc.e * sc.e) := by ring
  have h_loc_2198 : √((isi_100 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * weight_family_integral sc.n a +
      2 * ((isi_100 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ^ 2 = isi_100 (J.Y X) ^ 2 + 2 * (isi_100 (J.Y X) * sc.e) + sc.e * sc.e + Real.log q -
      2 * weight_family_integral sc.n a + 2 * ((isi_100 (J.Y X) + sc.e) * (4 * sc.e / sc.T)) := by rw [det_eq_weight_two_minor]; ring
  have hb1 : isi_100 (J.Y X) * sc.e ≤ 2 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have hb2 : √((isi_100 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * weight_family_integral sc.n a +
      2 * ((isi_100 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) * sc.e ≤ 3 * √sc.T * sc.e := mul_le_mul_of_nonneg_right h_le_7763 he.le
  have h_loc_15306 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right h_le_4378 he.le
  have h_loc_20391 : weight_family_integral sc.n a - 100 * sc.e * sc.T ≤ matrix_family_bilinear_form (J.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) := by
    linarith only [key, parabolic_lie_automorphism_exp_of_nilpotent_ad, h_loc_2198, hb1, hb2, h_loc_15306, h_le_8493, h_loc_13604, h_loc_4851, h_le_8340]
  rw [abs_le]
  constructor
  · linarith only [h_loc_20391]
  · linarith only [h_loc_7700]

end com_125
