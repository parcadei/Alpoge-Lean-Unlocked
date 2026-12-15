module

public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.ZeroMemPolarCone_M19271
public import P.ExistsUniformWeightPowerBound_M38826
public import P.FinsetSumMemCone_M52545
public import P.ApproximationExponentLe_M83637
public import P.SiegelUniformizationCompEquiv_M37323
public import P.BinarySumComm_M19347
public import P.MatrixBoundsOfEntrywiseApprox_M14974
public import P.LieRepresentationOfAdjointGeneration_M73837

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularMeasure_8

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}


theorem bilinear_additivity_defect (f g Θ : w.A.M.F) :
    dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) ^ 2 ≤ 2 * (matrix_family_bilinear_form f (g ⊞₂ Θ) - matrix_family_bilinear_form f g - matrix_family_bilinear_form f Θ) := by
  have h1 := norm_add_sq_1 (f ⊞₂ g) Θ
  have h2 := norm_add_sq_1 f (g ⊞₂ Θ)
  have h3 := norm_add_sq_1 f g
  have h4 := norm_add_sq_1 g Θ
  have hd := dist_sq_eq_symm_integral ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ))
  have ist_101 := pairing_box_add_of_opposite ((f ⊞₂ g) ⊞₂ Θ) f (g ⊞₂ Θ)
  have ite_101 := pairing_box_add_of_opposite f (f ⊞₂ g) Θ
  have ite_102 := ContinuousWeights.pairing_add_self f g
  have fou_104 := pairing_box_add_of_opposite (g ⊞₂ Θ) (f ⊞₂ g) Θ
  have iterate_five_apply := pairing_box_add_of_opposite (f ⊞₂ g) g Θ
  have iterate_six_apply := ContinuousWeights.pairing_add_self g f
  have mul_le_two_pow := ContinuousWeights.pairing_add_self Θ g
  rw [binary_sum_comm g f] at iterate_six_apply
  rw [binary_sum_comm Θ g] at mul_le_two_pow
  have c1 := matrix_family_pairing_comm ((f ⊞₂ g) ⊞₂ Θ) f
  have c2 := matrix_family_pairing_comm ((f ⊞₂ g) ⊞₂ Θ) (g ⊞₂ Θ)
  have curve_point_vanishing_of_fiber_hypotheses := matrix_family_pairing_comm (g ⊞₂ Θ) (f ⊞₂ g)
  have integer_ring_criterion_of_saturation := matrix_family_pairing_comm (f ⊞₂ g) g
  have curve_point_bound_of_auxiliary_bounds := matrix_family_pairing_comm (g ⊞₂ Θ) Θ
  have valuation_extension_of_approximation := matrix_family_pairing_comm g f
  have polynomial_reduction_of_finite_count := matrix_family_pairing_comm Θ g
  nlinarith

theorem dist_zero_eq_norm (y : w.A.M.F) : dist 0 y = isi_100 y := by
  have h := dist_add_right_1 (0 : w.A.M.F) y
  rwa [zero_box_add_1] at h

theorem siz_101 (y y' : w.A.M.F) : isi_100 y ≤ isi_100 y' + dist y y' := by
  have h := dist_triangle (0 : w.A.M.F) y' y
  rw [dist_zero_eq_norm, dist_zero_eq_norm, dist_comm y' y] at h
  exact h

theorem weighted_pairing_polarization (x y y' : w.A.M.F) :
    matrix_family_bilinear_form x y - matrix_family_bilinear_form x y' ≤ dist y y' * (2 * isi_100 x + isi_100 y + isi_100 y') := by
  have e1 := dist_sq_eq_symm_integral x y
  have e2 := dist_sq_eq_symm_integral x y'
  have t1 : dist x y ≤ isi_100 x + isi_100 y := by
    have := dist_triangle x 0 y
    rwa [dist_comm x 0, dist_zero_eq_norm, dist_zero_eq_norm] at this
  have t2 : dist x y' ≤ dist x y + dist y y' := dist_triangle x y y'
  have matrix_submodule_bound_combined : dist x y ≤ dist x y' + dist y y' := by
    have := dist_triangle x y' y
    rwa [dist_comm y' y] at this
  have n1 := siz_101 y y'
  have power_growth_estimate_of_le_pow := siz_101 y' y
  rw [dist_comm y' y] at power_growth_estimate_of_le_pow
  have has_matrix_derivative_at_ratio := dist_nonneg (x := x) (y := y)
  have exists_normalized_moment_derivative := dist_nonneg (x := x) (y := y')
  have has_deriv_at_linear_mul_difference := dist_nonneg (x := y) (y := y')
  have form_nonneg_of_mem := matrix_norm_nonneg x
  have hn1 := matrix_norm_nonneg y
  have hn2 := matrix_norm_nonneg y'
  have h_loc_9356 : dist x y' ≤ isi_100 x + isi_100 y' := by
    have := dist_triangle x 0 y'
    rwa [dist_comm x 0, dist_zero_eq_norm, dist_zero_eq_norm] at this
  have key : 2 * (matrix_family_bilinear_form x y - matrix_family_bilinear_form x y') = (isi_100 y ^ 2 - isi_100 y' ^ 2) + (dist x y' ^ 2 - dist x y ^ 2) := by
    linarith
  have shifted_commutator_sandwich_eq_zero : isi_100 y ^ 2 - isi_100 y' ^ 2 ≤ dist y y' * (isi_100 y + isi_100 y') := by
    nlinarith [mul_le_mul_of_nonneg_right n1 (add_nonneg hn1 hn2)]
  have mul_106 : dist x y' ^ 2 - dist x y ^ 2 ≤ dist y y' * (dist x y' + dist x y) := by
    nlinarith [mul_le_mul_of_nonneg_right t2 (add_nonneg exists_normalized_moment_derivative has_matrix_derivative_at_ratio)]
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : dist y y' * (dist x y' + dist x y) ≤ dist y y' * (2 * isi_100 x + isi_100 y + isi_100 y') :=
    mul_le_mul_of_nonneg_left (by linarith) has_deriv_at_linear_mul_difference
  nlinarith [mul_nonneg has_deriv_at_linear_mul_difference form_nonneg_of_mem, mul_nonneg has_deriv_at_linear_mul_difference hn1, mul_nonneg has_deriv_at_linear_mul_difference hn2]

theorem bounded_parameter_of_observable_relation {Γ Δ : Type} {Y : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (h : observable_relation Y Z) {y : w.A.M.F} (hy : bou_100 Y y) :
    bou_100 Z y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)


theorem height_le_of_sum_bounds (T : ℝ) (hT : (10 : ℝ) ^ 5000 ≤ T) :
    14 / T + √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + 36 / √T)) ≤
      T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have pol_110 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have adj_101 : (0 : ℝ) < T := lt_of_lt_of_le one_pos pol_110
  have h_loc_23783 : (32 : ℝ) ^ 8 ≤ T :=
    calc (32 : ℝ) ^ 8 ≤ 10 ^ 13 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ T := hT
  clear hT
  set p := T ^ (-(1 / 8 : ℝ)) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos adj_101 _
  have h_le_3883 : p ^ 8 = 1 / T := by
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
    rw [Real.rpow_neg_one]
  have h_loc_23778 : 1 / √T = p ^ 4 := by
    have h1 : √(1 / T) = p ^ 4 := by
      rw [← h_le_3883, show p ^ 8 = (p ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [← h1, Real.sqrt_div' 1 adj_101.le, Real.sqrt_one]
  have h_le_2031 : 0 < √T := Real.sqrt_pos.2 adj_101
  have h_loc_10516 : √T * √T = T := Real.mul_self_sqrt adj_101.le
  have h_loc_20011 : 1 / T * √(2 * T) = √2 * p ^ 4 := by
    rw [Real.sqrt_mul (by norm_num) T, ← h_loc_23778]
    field_simp
    nlinarith [h_loc_10516]
  have h_loc_18716 : p ≤ 1 / 32 := by
    have h32 : ((1 : ℝ) / 32) ^ 8 = 1 / 32 ^ 8 := by norm_num
    have hle : p ^ 8 ≤ (1 / 32) ^ 8 := by
      rw [h_le_3883, h32]
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      exact h_loc_23783
    exact (pow_le_pow_iff_left₀ hp0.le (by norm_num) (by norm_num)).1 hle
  have hp1 : p ≤ 1 := by linarith
  have det_eq_weight_two_minor : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h_le_3848 : p ^ 4 ≤ p ^ 2 := pow_le_pow_of_le_one hp0.le hp1 (by norm_num)
  have h_le_2778 : p ^ 8 ≤ p ^ 4 := pow_le_pow_of_le_one hp0.le hp1 (by norm_num)
  have hinner : 2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + 36 / √T) ≤ (18 * p ^ 2) ^ 2 := by
    have e1 : 2 / T = 2 * p ^ 8 := by rw [h_le_3883]; ring
    have e2 : 1 / T * (6 * √(2 * T) + 1 / T) = 6 * (1 / T * √(2 * T)) + (1 / T) ^ 2 := by ring
    have spe_100 : 36 / √T = 36 * (1 / √T) := by ring
    have finite_prime_condition_of_max_valuation_diff : (1 / T) ^ 2 = (p ^ 8) ^ 2 := by rw [h_le_3883]
    rw [e1, e2, spe_100, h_loc_20011, finite_prime_condition_of_max_valuation_diff, h_loc_23778]
    nlinarith [pow_pos hp0 4, pow_pos hp0 8, pow_pos hp0 2, Real.sqrt_nonneg 2]
  have hr : √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + 36 / √T)) ≤ 18 * p ^ 2 := by
    calc _ ≤ √((18 * p ^ 2) ^ 2) := Real.sqrt_le_sqrt hinner
      _ = 18 * p ^ 2 := Real.sqrt_sq (by positivity)
  have h_le_3817 : 14 / T = 14 * p ^ 8 := by rw [h_le_3883]; ring
  have hpe : p ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) :=
    Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hp2 : p ^ 2 ≤ p / 32 := by nlinarith
  nlinarith [pow_pos hp0 8]


theorem log_height_error_estimate (T : ℝ) (hT : (10 : ℝ) ^ 5000 ≤ T) {δ : ℝ} (hδ : δ ≤ 6 / T) :
    2 / T + 2 * δ + √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + δ * (6 * √T))) ≤
      T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have hfin := height_le_of_sum_bounds T hT
  have pol_110 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  clear hT
  have adj_101 : (0 : ℝ) < T := lt_of_lt_of_le one_pos pol_110
  have h_loc_23778 : √T * √T = T := Real.mul_self_sqrt adj_101.le
  have h_le_2031 : 0 < √T := Real.sqrt_pos.2 adj_101
  have h_loc_6622 : 6 / T * (6 * √T) = 36 / √T := by
    rw [div_mul_eq_mul_div, div_eq_div_iff adj_101.ne' h_le_2031.ne']
    linear_combination 36 * h_loc_23778
  have hm : δ * (6 * √T) ≤ 36 / √T := by
    rw [← h_loc_6622]
    exact mul_le_mul_of_nonneg_right hδ (by positivity)
  have hs : √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + δ * (6 * √T))) ≤
      √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + 36 / √T)) :=
    Real.sqrt_le_sqrt (by linarith)
  have h_le_3817 : 2 / T + 2 * δ ≤ 14 / T := by
    rw [show 14 / T = 2 / T + 2 * (6 / T) by ring]
    linarith
  linarith

theorem ultrascale_error_log_bounds {sc : RationalUltrascale} {Q : ℕ} (hT : modular_divisibility_data_condition_1 sc) (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) :
    (100 : ℝ) ≤ sc.T ∧ 100 * sc.e * sc.T ≤ 1 / sc.T ∧ Real.log Q ≤ sc.T / 2 := by
  obtain ⟨h_loc_16402, -, h_loc_6344⟩ := hT
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_loc_16402
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have h_loc_22210 : (100 : ℝ) ≤ sc.T :=
    calc (100 : ℝ) ≤ 10 ^ 5000 := by
          calc (100 : ℝ) = 10 ^ 2 := by norm_num
            _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ sc.T := h_loc_16402
  clear h_loc_16402
  refine ⟨h_loc_22210, ?_, ?_⟩
  · have h_le_6587 : sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ := by
      rw [Real.rpow_neg adj_101.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h_le_6587] at h_loc_6344
    have h_loc_2474 : (100 : ℝ) ≤ sc.T ^ 18 := le_trans h_loc_22210 (le_self_pow₀ pol_110 (by norm_num))
    have h_le_7115 : (0 : ℝ) < sc.T ^ 20 := by positivity
    have hmul : sc.e * sc.T ^ 20 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h_loc_6344 h_le_7115.le
      rwa [inv_mul_cancel₀ h_le_7115.ne'] at this
    rw [le_div_iff₀ adj_101]
    have : sc.T ^ 20 = sc.T ^ 18 * sc.T ^ 2 := by ring
    nlinarith [sc.ramification_index_pos, pow_pos adj_101 2, pow_pos adj_101 18]
  · have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    have hs := Real.mul_self_sqrt adj_101.le
    have det_eq_weight_two_minor : (2 : ℝ) ≤ √sc.T := by
      rw [Real.le_sqrt (by norm_num) adj_101.le]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right det_eq_weight_two_minor (Real.sqrt_nonneg sc.T)]

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularMeasure_8
