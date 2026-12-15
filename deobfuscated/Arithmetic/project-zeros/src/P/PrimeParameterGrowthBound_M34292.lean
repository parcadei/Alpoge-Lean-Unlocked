module

public import P.BinEntropyLeThreeMulSqrt_M59044

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.LocalFieldMeasures.RealLogEstimate


theorem growth_mul_pow_le {x K p r : ℝ} (hx : 1 ≤ x) (hK0 : 0 ≤ K) (hK : K ≤ x) (hpr : p + 2 ≤ r) :
    K * (x * x ^ p) ≤ x ^ r := by
  have hx0 : 0 < x := by linarith
  have hxp : 0 ≤ x ^ p := Real.rpow_nonneg hx0.le _
  calc K * (x * x ^ p) ≤ x * (x * x ^ p) := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = x ^ (p + 2) := by rw [Real.rpow_add hx0, Real.rpow_two]; ring
    _ ≤ x ^ r := Real.rpow_le_rpow_of_exponent_le hx hpr

theorem pow_mul_le_pow {x p Z : ℝ} (hx : 1 ≤ x) (hp : 0 ≤ p) (int_109 : x ^ p ≤ Z) (k : ℕ) :
    x ^ (p * k) ≤ Z ^ k := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_mul_natCast hx0.le]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hx0.le _) int_109 k

theorem approximation_exponent_le_four_sq {τ T s : ℝ} (h_le_4907 : 0 ≤ τ) (hs0 : 0 < s) (hs1 : s ≤ 1 / 100) (h_loc_23778 : s * T = 1)
    (hτ : τ ≤ s ^ 8) : com_125.exists_uniform_approximation_exponent (2 * τ) T ≤ 4 * s ^ 2 := by
  have h_loc_15025 : s ^ 8 ≤ s := pow_le_of_le_one hs0.le (by linarith) (by norm_num)
  have h12 : 2 * τ ≤ 1 / 2 := by nlinarith [pow_pos hs0 8]
  have h4 : 2 * τ ≤ (2 * s ^ 2) ^ 4 := by nlinarith [pow_pos hs0 8]
  have h_loc_9582 : s ^ 8 * T = s ^ 7 := by
    calc s ^ 8 * T = s ^ 7 * (s * T) := by ring
      _ = s ^ 7 := by rw [h_loc_23778, mul_one]
  have adj_101 : 0 ≤ T := by
    by_contra hneg
    push_neg at hneg
    nlinarith
  have h_loc_9879 : s ^ 7 ≤ s ^ 4 := pow_le_pow_of_le_one hs0.le (by linarith) (by norm_num)
  have h2 : 2 * τ * T ≤ (2 * s ^ 2) ^ 2 := by
    have : τ * T ≤ s ^ 8 * T := mul_le_mul_of_nonneg_right hτ adj_101
    nlinarith [pow_pos hs0 4]
  have := com_125.Field.GaloisEstimates.approximation_exponent_le_twice (by linarith) (by positivity) h12 h4 h2
  linarith

theorem weighted_sum_le_of_margin {x a k d : ℝ} (hx1 : 1 ≤ x) (ha : 0 ≤ a) (hk : 0 ≤ k) (has_matrix_derivative_at_ratio : 0 ≤ d) (hdx : 8 * d ≤ x) :
    2 * (d * (x ^ ((a + 12) * k) + 2)) ≤ x ^ ((a + 12) * (k + 1)) := by
  have hx0 : 0 < x := by linarith
  have h_loc_12370 : 1 ≤ x ^ ((a + 12) * k) := Real.one_le_rpow hx1 (mul_nonneg (by linarith) hk)
  have hsplit : x ^ ((a + 12) * (k + 1)) = x ^ ((a + 12) * k) * x ^ (a + 12) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have hxa : x ≤ x ^ (a + 12) := by
    conv_lhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  rw [hsplit]
  have h_le_4681 : 0 ≤ x ^ ((a + 12) * k) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hxa h_le_4681, mul_nonneg (sub_nonneg.2 hdx) h_le_4681,
    mul_nonneg has_matrix_derivative_at_ratio (sub_nonneg.2 h_loc_12370), mul_nonneg has_matrix_derivative_at_ratio h_le_4681]

theorem exists_discriminant_log_bound {x a d D f eT s : ℝ} (hx : 200000 ≤ x) (ha : 0 ≤ a) (hd : d ≤ x) (hD0 : 0 ≤ D) (hD : D ≤ x)
    (eq_zero_of_rat_mul_integral : 0 ≤ f) (hf : f ≤ 4 * s ^ 2) (h_loc_6344 : eT ≤ s ^ 2) (det_eq_weight_two_minor : s ^ 2 ≤ x ^ (-(8 * a + 240))) :
    20 * d * x ^ (-(20 * (a + 12))) + (D * (1000 * x ^ (-(20 * (a + 12))) + 1000 * f) + eT) ≤
      x ^ (-(2 * a + 20)) := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have he₀ : 0 ≤ x ^ (-(20 * (a + 12))) := Real.rpow_nonneg hx0.le _
  have combine_arithmetic_bounds : 1000 * x ^ (-(20 * (a + 12))) + 1000 * f ≤
      1000 * x ^ (-(20 * (a + 12))) + 4000 * x ^ (-(8 * a + 240)) := by linarith
  have hD' := mul_le_mul hD combine_arithmetic_bounds (by linarith) hx0.le
  have hsx : s ^ 2 ≤ x * x ^ (-(8 * a + 240)) :=
    det_eq_weight_two_minor.trans (le_mul_of_one_le_left (Real.rpow_nonneg hx0.le _) hx1)
  have h_le_6587 : d * x ^ (-(20 * (a + 12))) ≤ x * x ^ (-(20 * (a + 12))) := mul_le_mul_of_nonneg_right hd he₀
  have t1 := growth_mul_pow_le hx1 (K := 2040) (p := -(20 * (a + 12))) (r := -(2 * a + 20)) (by norm_num)
    (by linarith) (by linarith)
  have t2 := growth_mul_pow_le hx1 (K := 8002) (p := -(8 * a + 240)) (r := -(2 * a + 20)) (by norm_num)
    (by linarith) (by linarith)
  linarith

theorem prime_parameter_growth_bound {x a d h extension_set_of_finset R₀ Z : ℝ} (hx1 : 1 ≤ x) (ha : 0 ≤ a) (exists_normalized_moment_derivative : 1 ≤ d) (hdx : 8 * d ≤ x)
    (h_le_5451 : 100 ≤ Z) (hh : Z ^ 100 ≤ h) (h_loc_21712 : x ≤ Z) (h_loc_15926 : 0 ≤ extension_set_of_finset) (h_le_1796 : extension_set_of_finset ≤ Z) (h_loc_12370 : 1 ≤ R₀)
    (h_le_6192 : R₀ ≤ Z) (h_loc_4302 : x ^ (10 * a + 70) ≤ Z ^ 3) (h_loc_11658 : x ^ (20 * (a + 12)) ≤ Z ^ 5) :
    d * (h * x ^ (-(10 * a + 79))) + extension_set_of_finset * d * (d * (R₀ + 2)) * Real.log (2 * (d * (R₀ + 2)) / x ^ (-(20 * (a + 12))))
      ≤ h * x ^ (-(10 * a + 70)) := by
  have hx0 : 0 < x := by linarith
  have map_zeta_ratio : 1 ≤ Z := by linarith
  have h_le_3732 : 1 ≤ h := (one_le_pow₀ map_zeta_ratio).trans hh
  have height_cons_one_le_sum : 0 < x ^ (-(10 * a + 70)) := Real.rpow_pos_of_pos hx0 _
  have h_le_6609 : x ^ (-(10 * a + 79)) = x ^ (-(10 * a + 70)) * x ^ (-9 : ℝ) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have billion_le_parameter : d * x ^ (-9 : ℝ) ≤ 1 / 2 := by
    have h1 : x ^ (-9 : ℝ) ≤ x ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    have h2 : d * x⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hx0]; linarith
    calc d * x ^ (-9 : ℝ) ≤ d * x⁻¹ := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ 1 / 2 := h2
  have h_loc_13423 : 0 ≤ h * x ^ (-(10 * a + 70)) := mul_nonneg (by linarith) height_cons_one_le_sum.le
  have h_exists_153 : d * (h * x ^ (-(10 * a + 79))) ≤ h * x ^ (-(10 * a + 70)) / 2 := by
    rw [h_le_6609]
    calc d * (h * (x ^ (-(10 * a + 70)) * x ^ (-9 : ℝ)))
        = h * x ^ (-(10 * a + 70)) * (d * x ^ (-9 : ℝ)) := by ring
      _ ≤ h * x ^ (-(10 * a + 70)) * (1 / 2) := mul_le_mul_of_nonneg_left billion_le_parameter h_loc_13423
      _ = h * x ^ (-(10 * a + 70)) / 2 := by ring
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = d * (R₀ + 2) := ⟨_, rfl⟩
  rw [← hS]
  have h_loc_13288 : d ≤ Z := by linarith
  have root_relations : S ≤ 3 * Z ^ 2 := by
    rw [hS]
    calc d * (R₀ + 2) ≤ Z * (3 * Z) :=
          mul_le_mul h_loc_13288 (by linarith) (by linarith) (by linarith)
      _ = 3 * Z ^ 2 := by ring
  have hS1 : 1 ≤ S := by rw [hS]; nlinarith
  have hy : 2 * S / x ^ (-(20 * (a + 12))) = 2 * S * x ^ (20 * (a + 12)) := by
    rw [Real.rpow_neg hx0.le, div_inv_eq_mul]
  have hP0 : 1 ≤ x ^ (20 * (a + 12)) := Real.one_le_rpow hx1 (by linarith)
  have hy1 : 1 ≤ 2 * S * x ^ (20 * (a + 12)) := by nlinarith
  have hle_124 : 0 ≤ Real.log (2 * S / x ^ (-(20 * (a + 12)))) := by rw [hy]; exact Real.log_nonneg hy1
  have h_loc_24871 : Real.log (2 * S / x ^ (-(20 * (a + 12)))) ≤ 6 * Z ^ 7 := by
    rw [hy]
    refine (Real.log_le_sub_one_of_pos (by linarith)).trans ?_
    have h1 : 2 * S * x ^ (20 * (a + 12)) ≤ (6 * Z ^ 2) * Z ^ 5 :=
      mul_le_mul (by linarith) h_loc_11658 (by linarith) (by positivity)
    have h2 : (6 * Z ^ 2) * Z ^ 5 = 6 * Z ^ 7 := by ring
    linarith
  have h_le_5993 : extension_set_of_finset * d * S * Real.log (2 * S / x ^ (-(20 * (a + 12)))) ≤ 18 * Z ^ 11 := by
    have h1 : extension_set_of_finset * d ≤ Z * Z := mul_le_mul h_le_1796 h_loc_13288 (by linarith) (by linarith)
    have h2 : extension_set_of_finset * d * S ≤ Z * Z * (3 * Z ^ 2) := mul_le_mul h1 root_relations (by linarith) (by positivity)
    have h3 := mul_le_mul h2 h_loc_24871 hle_124 (by positivity)
    have h4 : Z * Z * (3 * Z ^ 2) * (6 * Z ^ 7) = 18 * Z ^ 11 := by ring
    linarith
  have h_loc_8470 : (Z ^ 3)⁻¹ ≤ x ^ (-(10 * a + 70)) := by
    rw [Real.rpow_neg hx0.le]; exact inv_anti₀ (Real.rpow_pos_of_pos hx0 _) h_loc_4302
  have h_le_8122 : Z ^ 97 ≤ h * x ^ (-(10 * a + 70)) := by
    have h1 : Z ^ 97 = Z ^ 100 * (Z ^ 3)⁻¹ := by
      rw [show (100 : ℕ) = 97 + 3 from rfl, pow_add, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    rw [h1]
    exact mul_le_mul hh h_loc_8470 (by positivity) (by linarith)
  have h_loc_21707 : 36 * Z ^ 11 ≤ Z ^ 97 := by
    have h1 : 36 ≤ Z ^ 86 := by
      have := le_self_pow₀ map_zeta_ratio (show (86 : ℕ) ≠ 0 by norm_num); linarith
    have h2 : Z ^ 97 = Z ^ 11 * Z ^ 86 := by rw [← pow_add]
    rw [h2]; nlinarith [pow_pos (show (0 : ℝ) < Z by linarith) 11]
  linarith

end ExtendedRiemannHypothesis_1.LocalFieldMeasures.RealLogEstimate
