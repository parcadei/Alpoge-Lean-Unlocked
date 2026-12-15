module
public import P.SiegelScaleEstimate_M48164

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.WeightedFiberBounds
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem residue_map_add_distance {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {x x' : w.A.M.F} {o : ℝ} (hx : w.WeightedFiberEstimate x sc.G sc.G o)
    (hx' : w.WeightedFiberEstimate x' sc.G sc.G o) :
    sc.ω.hol_101 (1 / sc.T) fun P =>
      dist (w.A.map_105 P (x ⊞₂ x')) (w.A.map_105 P x ⊞₂ w.A.map_105 P x') ≤ 4 * o + 1 / sc.T := by
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hle_120 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have adj_101 : 0 < sc.T := by linarith
  have hne_106 : 0 < sc.G := by linarith
  have hu0 : 0 < 1 / sc.T := by positivity
  have hu1 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_loc_22210
  set S : ℝ := sc.G + 1 with h_loc_17124
  have hS0 : 0 < S := by linarith
  have hδ : (0 : ℝ) < 1 / sc.T / 32 := by positivity
  have hS : sc.G + 2 * (1 / sc.T / 32) ≤ S := by rw [h_loc_17124]; linarith
  obtain ⟨y, z, hy, hz, -, -, -, h_loc_22551⟩ := w.exists_nearby_pair hx hx' hδ hS hS
  set K : ℝ := 1 / (32 * S * sc.T ^ 2) with h_loc_10744
  have hK : 0 < K := by positivity
  have h_loc_13512 : (sc.G + sc.G + 2000 * S * (2 * S / (1 / sc.T / 32))) / (K * sc.ω.Λ) ≤ 1 / sc.T := by
    have h_loc_2841 : 2 * S / (1 / sc.T / 32) = 64 * S * sc.T := by field_simp; ring
    have hΛ : sc.G ^ 20 * sc.T ^ 20 ≤ sc.ω.Λ := by
      have h1 : sc.G * sc.T ≤ sc.G / sc.e := by
        have := div_le_div_of_nonneg_left hne_106.le sc.ramification_index_pos sc.linear_count_le_log_cube
        have h2 : sc.G / (1 / sc.T) = sc.G * sc.T := by field_simp
        linarith
      have h3 := pow_le_pow_left₀ (by positivity) h1 20
      rw [mul_pow] at h3
      exact h3.trans sc.bound_trans_eq
    have hS2 : S ≤ 2 * sc.G := by rw [h_loc_17124]; linarith
    have h_le_6653 : S ^ 2 ≤ (2 * sc.G) ^ 2 := pow_le_pow_left₀ hS0.le hS2 2
    have lift_compatibility_1 : 2 * sc.G ≤ sc.G ^ 3 := by nlinarith
    have hA : 2 * sc.G + 128000 * S ^ 2 * sc.T ≤ 600000 * sc.G ^ 3 := by
      have : S ^ 2 * sc.T ≤ (2 * sc.G) ^ 2 * sc.G := mul_le_mul h_le_6653 hle_120 adj_101.le (by positivity)
      nlinarith
    have combined_bound_eq : sc.T ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ adj_101.le hle_120 3
    have hB : 32 * S * sc.T ^ 3 ≤ 64 * sc.G ^ 4 := by
      have : S * sc.T ^ 3 ≤ (2 * sc.G) * sc.G ^ 3 := mul_le_mul hS2 combined_bound_eq (by positivity) (by positivity)
      nlinarith
    have hC : (2 * sc.G + 128000 * S ^ 2 * sc.T) * (32 * S * sc.T ^ 3) ≤ 600000 * sc.G ^ 3 * (64 * sc.G ^ 4) :=
      mul_le_mul hA hB (by positivity) (by positivity)
    have h_le_7145 : (100 : ℝ) ^ 13 ≤ sc.G ^ 13 := pow_le_pow_left₀ (by norm_num) (by linarith) 13
    have h_loc_19907 : (1 : ℝ) ≤ sc.T ^ 20 := one_le_pow₀ (by linarith)
    have hD : 600000 * sc.G ^ 3 * (64 * sc.G ^ 4) ≤ sc.G ^ 20 * sc.T ^ 20 := by
      have e1 : 600000 * sc.G ^ 3 * (64 * sc.G ^ 4) = 38400000 * sc.G ^ 7 := by ring
      have e2 : sc.G ^ 20 = sc.G ^ 13 * sc.G ^ 7 := by ring
      have polynomial_matrix_identity_2 : 0 < sc.G ^ 7 := by positivity
      have h4 : 38400000 * sc.G ^ 7 ≤ sc.G ^ 13 * sc.G ^ 7 := by nlinarith
      have h5 : sc.G ^ 20 ≤ sc.G ^ 20 * sc.T ^ 20 := le_mul_of_one_le_right (by positivity) h_loc_19907
      rw [e1]; rw [e2] at h5 ⊢; linarith
    rw [h_loc_2841, div_le_div_iff₀ (mul_pos hK sc.ω.lambda_pos) adj_101, one_mul, h_loc_10744, one_div_mul_eq_div,
      le_div_iff₀ (by positivity)]
    have spe_100 : (sc.G + sc.G + 2000 * S * (64 * S * sc.T)) * sc.T * (32 * S * sc.T ^ 2) =
        (2 * sc.G + 128000 * S ^ 2 * sc.T) * (32 * S * sc.T ^ 3) := by ring
    rw [spe_100]; linarith
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (h_loc_22551 sc.ω K hK) h_loc_13512 ?_
  rintro P - ⟨h1, -⟩
  have hsq : 8 * S * K = (1 / sc.T / 2) ^ 2 := by rw [h_loc_10744]; field_simp; ring
  rw [hsq] at h1
  have h_loc_21736 : dist (w.A.map_105 P (y ⊞₂ z)) (w.A.map_105 P y ⊞₂ w.A.map_105 P z) ≤ 1 / sc.T / 2 :=
    (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 h1
  have a1 := w.dist_residue_map_le_1 P (x ⊞₂ x') (y ⊞₂ z)
  have a2 := MetricCone.dist_translate_scaled_sum x x' y z
  have a3 := MetricCone.dist_translate_scaled_sum (w.A.map_105 P y) (w.A.map_105 P z) (w.A.map_105 P x) (w.A.map_105 P x')
  have le_one_sub_inv_mul := w.dist_residue_map_le_1 P y x
  have iterate_two_pow_le_ack := w.dist_residue_map_le_1 P z x'
  have t := dist_triangle4 (w.A.map_105 P (x ⊞₂ x')) (w.A.map_105 P (y ⊞₂ z))
    (w.A.map_105 P y ⊞₂ w.A.map_105 P z) (w.A.map_105 P x ⊞₂ w.A.map_105 P x')
  rw [dist_comm x y, dist_comm x' z] at a2
  linarith

end ExtendedRiemannHypothesis_1.Full_1.WeightedFiberBounds
