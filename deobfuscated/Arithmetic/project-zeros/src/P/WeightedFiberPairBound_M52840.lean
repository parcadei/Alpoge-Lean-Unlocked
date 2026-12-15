module

public import P.PrimeResidueTransform_M13618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.PrimeResidueMeasure_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.complex_period_condition ExtendedRiemannHypothesis_1.complex_period_condition.PrimeMeasure_17

variable {w : com_125.FlatUltrafilterModel}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

set_option maxHeartbeats 800000 in
theorem weighted_fiber_pair_bound {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {x x' : w.A.M.F}
    (hx : w.WeightedFiberEstimate x (2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ((2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ^ 9 / 10 ^ 9) (2 / sc.T))
    (hx' : w.WeightedFiberEstimate x' (2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ((2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ^ 9 / 10 ^ 9) (2 / sc.T)) :
    sc.ω.hol_101 (prime_power_residue_family_condition.neg_mul_error_bound sc 5 / 4) fun P => dist x x' ≤ dist (w.A.map_105 P x) (w.A.map_105 P x') + 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
  classical
  set T := sc.T with h_arg_14208
  set G := sc.G with h_loc_7129
  set u : ℝ := T ^ (1 / 100 : ℝ) with hu
  set R : ℝ := 2 * u * G with hR
  set B : ℝ := R ^ 9 / 10 ^ 9 with hB
  set spe_100 := prime_power_residue_family_condition.neg_mul_error_bound sc 3 with h_arg_11859
  set integral_polynomial_hypothesis_of_aux_conditions := prime_power_residue_family_condition.neg_mul_error_bound sc 5 with h_arg_14629
  have h_loc_22210 : (100 : ℝ) ≤ T := sc.hundred_le_thirtieth_power
  have hle_120 : T ≤ G := sc.cubic_splitting_bound
  have adj_101 : 0 < T := by linarith
  have h_ne_zero_192 : T ≠ 0 := adj_101.ne'
  have pol_110 : 1 ≤ T := by linarith
  have hne_106 : 0 < G := by linarith
  have continuous_matrix_eq : 1 ≤ G := by linarith
  have hu1 : 1 ≤ u := Real.one_le_rpow pol_110 (by norm_num)
  have h_loc_1774 : u ≤ T := by
    calc u ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = T := Real.rpow_one T
  have hlo_118 : 0 ≤ R := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hne_106.le
  have h_loc_14013 : R ≤ 2 * G ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (h_loc_1774.trans hle_120) hne_106.le
    rw [hR]; nlinarith
  set S : ℝ := R + 1 with hS
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have h_loc_22759 : S ≠ 0 := hS0.ne'
  have h_le_7875 : S ≤ 3 * G ^ 2 := by nlinarith
  set δ : ℝ := 1 / T ^ 2 with hδ
  have prime_bound_le : 0 < δ := div_pos one_pos (pow_pos adj_101 2)
  have h_mem_2306 : δ ≤ 1 / T := by
    rw [hδ, div_le_div_iff₀ (pow_pos adj_101 2) adj_101]; nlinarith
  have hRS : R + 2 * δ ≤ S := by
    have : 1 / T ≤ 1 / 100 := by
      rw [div_le_div_iff₀ adj_101 (by norm_num)]; linarith
    linarith
  set L := Real.log T with hL
  have h_loc_15738 : T = Real.exp L := (Real.exp_log adj_101).symm
  have trace_nondegenerate : 5000 ≤ L := by
    have continuous_matrix_eq_2 : (10 : ℝ) ^ 5000 ≤ T := aev_102.1
    have hlo_156 : (1 : ℝ) ≤ Real.log 10 := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 10 := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have h := Real.log_le_log (by positivity) continuous_matrix_eq_2
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have h_loc_4200 : spe_100 = Real.exp (L * (-(1 / 27))) := by
    rw [h_arg_11859]
    show sc.T ^ (-((1 / 3 : ℝ) ^ 3)) = _
    rw [Real.rpow_def_of_pos adj_101]
    norm_num
    all_goals exact hL.symm
  have h_le_2983 : integral_polynomial_hypothesis_of_aux_conditions = Real.exp (L * (-(1 / 243))) := by
    rw [h_arg_14629]
    show sc.T ^ (-((1 / 3 : ℝ) ^ 5)) = _
    rw [Real.rpow_def_of_pos adj_101]
    norm_num
    all_goals exact hL.symm
  have h_lt_150 : 0 < spe_100 := by rw [h_loc_4200]; exact Real.exp_pos _
  have h_loc_3384 : 1 / T = Real.exp (-L) := by
    rw [Real.exp_neg, ← h_loc_15738, one_div]
  have h_le_7516 : 1 / T ≤ spe_100 := by
    rw [h_loc_3384, h_loc_4200]; exact Real.exp_le_exp.2 (by linarith)
  have h_loc_2861 : 0 < 1 / T := div_pos one_pos adj_101
  have h_le_4831 : 1 / T ≤ integral_polynomial_hypothesis_of_aux_conditions := by
    rw [h_loc_3384, h_le_2983]; exact Real.exp_le_exp.2 (by linarith)
  have h_lt_382 : 16 / T ≤ spe_100 := by
    have hsplit : Real.exp (L * (-(1 / 27))) = Real.exp (-L) * Real.exp (L * (26 / 27)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h_loc_15676 : (16 : ℝ) ≤ Real.exp (L * (26 / 27)) := by
      linarith [Real.add_one_le_exp (L * (26 / 27))]
    have h' : 16 / T = Real.exp (-L) * 16 := by rw [div_eq_mul_one_div, h_loc_3384]; ring
    rw [h', h_loc_4200, hsplit]
    exact mul_le_mul_of_nonneg_left h_loc_15676 (Real.exp_pos _).le
  set K : ℝ := spe_100 ^ 2 / (32 * S) with hK
  have hK0 : 0 < K := div_pos (pow_pos h_lt_150 2) (by linarith)
  have h_loc_10555 : G * T ≤ G / sc.e := by
    rw [le_div_iff₀ sc.ramification_index_pos]
    have h1 : sc.e * T ≤ 1 := by
      have := sc.linear_count_le_log_cube
      rw [le_div_iff₀ adj_101] at this
      linarith
    nlinarith
  have hle_115 : (G * T) ^ 20 ≤ sc.ω.Λ :=
    (pow_le_pow_left₀ (by positivity) h_loc_10555 20).trans sc.bound_trans_eq
  have h_le_3902 : 0 < sc.ω.Λ := lt_of_lt_of_le (by positivity) hle_115
  have h_loc_13512 : (B + B + 2000 * S * (2 * S / δ)) / (K * sc.ω.Λ) ≤ integral_polynomial_hypothesis_of_aux_conditions / 4 := by
    rw [div_le_iff₀ (mul_pos hK0 h_le_3902)]
    have hB' : B ≤ 512 * G ^ 18 := by
      have h1 : B ≤ R ^ 9 := div_le_self (pow_nonneg hlo_118 9) (by norm_num)
      have h2 : R ^ 9 ≤ (2 * G ^ 2) ^ 9 := pow_le_pow_left₀ hlo_118 h_loc_14013 9
      calc B ≤ _ := h1.trans h2
        _ = 512 * G ^ 18 := by ring
    have h_le_6691 : 2 * S / δ = 2 * S * T ^ 2 := by rw [hδ]; field_simp
    have polynomial_relation_iff : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ adj_101.le hle_120 2
    have hS2 : S ^ 2 ≤ 9 * G ^ 4 :=
      (pow_le_pow_left₀ hS0.le h_le_7875 2).trans (le_of_eq (by ring))
    have intermediate_field_integrality_33 : G ^ 6 ≤ G ^ 18 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
    have hmid : 2000 * S * (2 * S / δ) ≤ 36000 * G ^ 18 := by
      rw [h_le_6691]
      calc 2000 * S * (2 * S * T ^ 2) = 4000 * S ^ 2 * T ^ 2 := by ring
        _ ≤ 4000 * (9 * G ^ 4) * G ^ 2 := by gcongr
        _ = 36000 * G ^ 6 := by ring
        _ ≤ 36000 * G ^ 18 := by gcongr
    have hei_109 : 10 ^ 5 * G ^ 18 ≤ integral_polynomial_hypothesis_of_aux_conditions / 4 * (K * sc.ω.Λ) := by
      have heq : integral_polynomial_hypothesis_of_aux_conditions / 4 * (K * sc.ω.Λ) = integral_polynomial_hypothesis_of_aux_conditions * spe_100 ^ 2 * sc.ω.Λ / (128 * S) := by
        rw [hK]; field_simp; ring
      rw [heq, le_div_iff₀ (by linarith)]
      have h_loc_5650 : (384 * 10 ^ 5 : ℝ) ≤ T ^ 17 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_loc_22210 17)
      have h_le_6996 : 0 ≤ G ^ 20 := by positivity
      calc 10 ^ 5 * G ^ 18 * (128 * S) ≤ 10 ^ 5 * G ^ 18 * (128 * (3 * G ^ 2)) := by gcongr
        _ = (384 * 10 ^ 5) * G ^ 20 := by ring
        _ ≤ T ^ 17 * G ^ 20 := mul_le_mul_of_nonneg_right h_loc_5650 h_le_6996
        _ = (1 / T) * (1 / T) ^ 2 * (G * T) ^ 20 := by field_simp
        _ ≤ integral_polynomial_hypothesis_of_aux_conditions * spe_100 ^ 2 * sc.ω.Λ := by
          have h1 : (1 / T) * (1 / T) ^ 2 ≤ integral_polynomial_hypothesis_of_aux_conditions * spe_100 ^ 2 :=
            mul_le_mul h_le_4831 (pow_le_pow_left₀ h_loc_2861.le h_le_7516 2) (by positivity)
              (h_loc_2861.le.trans h_le_4831)
          exact mul_le_mul h1 hle_115 (by positivity) (mul_nonneg (h_loc_2861.le.trans h_le_4831) (sq_nonneg _))
    have h_le_2449 : 0 ≤ G ^ 18 := by positivity
    linarith
  obtain ⟨y, z, hy, hz, -, -, -, h_loc_22551⟩ := w.exists_nearby_pair hx hx' prime_bound_le hRS hRS
  refine (h_loc_22551 sc.ω K hK0).mono sc.ω h_loc_13512 fun P _ hP => ?_
  obtain ⟨-, hP2⟩ := hP
  have h_loc_10100 : 8 * S * K = (spe_100 / 2) ^ 2 := by rw [hK]; field_simp; ring
  rw [h_loc_10100] at hP2
  have has_matrix_derivative_at_ratio : 0 ≤ dist y z := dist_nonneg
  have ha0 : 0 ≤ dist (w.A.map_105 P y) (w.A.map_105 P z) := dist_nonneg
  have hc0 : 0 ≤ spe_100 / 2 := by linarith
  have hsq : dist y z ^ 2 ≤ (dist (w.A.map_105 P y) (w.A.map_105 P z) + spe_100 / 2) ^ 2 := by
    nlinarith [mul_nonneg ha0 hc0]
  have hyz : dist y z ≤ dist (w.A.map_105 P y) (w.A.map_105 P z) + spe_100 / 2 := by
    by_contra hcon
    push_neg at hcon
    have h := mul_self_lt_mul_self (add_nonneg ha0 hc0) hcon
    rw [← sq, ← sq] at h
    linarith
  have hr1 := w.dist_residue_map_le_1 P y x
  have rea_104 := w.dist_residue_map_le_1 P z x'
  have h4 := dist_triangle4 x y z x'
  have h_loc_14099 := dist_triangle4 (w.A.map_105 P y) (w.A.map_105 P x) (w.A.map_105 P x') (w.A.map_105 P z)
  have c1 : dist x y = dist y x := dist_comm _ _
  have c2 : dist (w.A.map_105 P x') (w.A.map_105 P z) = dist (w.A.map_105 P z) (w.A.map_105 P x') := dist_comm _ _
  have ite_101 : 2 / T = 2 * (1 / T) := by ring
  have scaled_sum_le_bound : 16 / T = 16 * (1 / T) := by ring
  linarith

end ExtendedRiemannHypothesis_1.complex_period_condition.PrimeResidueMeasure_2
