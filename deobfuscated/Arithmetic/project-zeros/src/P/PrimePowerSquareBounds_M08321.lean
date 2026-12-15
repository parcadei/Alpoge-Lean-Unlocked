module

public import P.GaloisInfinitePlace_M35235

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisIntegers

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem log_exp_scale_bounds (a : ℝ) (ha : 0 ≤ a) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (h Z : ℝ) (q₀ P : ℕ), 0 < h →
    5 ≤ P → P ≤ q₀ ^ 2 → x ≤ q₀ → (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) ≤ Z →
    0 < log_prime_scale x a P ∧ log_prime_scale x a P ≤ 1 / 50 ∧ 2 ≤ logarithmic_cutoff_2 x a ∧ 1 ≤ logarithmic_cutoff_1 x a P ∧ logarithmic_cutoff_1 x a P ≤ logarithmic_scale_index x a q₀ P ∧
      (logarithmic_cutoff_2 x a : ℝ) * log_prime_scale x a P ≤ 1 / 50 ∧ (logarithmic_cutoff_2 x a : ℝ) * logarithmic_cutoff_1 x a P * log_prime_scale x a P = Real.log P ∧
      ((logarithmic_cutoff_2 x a * logarithmic_scale_index x a q₀ P : ℕ) : ℝ) ≤ Z ∧
      Real.exp (((logarithmic_cutoff_2 x a * logarithmic_scale_index x a q₀ P : ℕ) : ℝ) * log_prime_scale x a P) ≤ Z ∧
      h * x ≤ galois_infinite_place h x q₀ * Real.exp (((logarithmic_scale_index x a q₀ P : ℝ) - logarithmic_cutoff_1 x a P) * logarithmic_cutoff_2 x a * log_prime_scale x a P) ∧
      galois_infinite_place h x q₀ * Real.exp (((logarithmic_scale_index x a q₀ P : ℝ) - 1 - logarithmic_cutoff_1 x a P) * logarithmic_cutoff_2 x a * log_prime_scale x a P) < h * x := by
  refine ⟨50, fun x hx h Z q₀ P hh h_loc_11658 h_loc_3991 hxq int_109 => ?_⟩
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, x ^ (a + 30) = u := ⟨_, rfl⟩
  have h_loc_253 : (50 : ℝ) ≤ u := by
    have h1 : x ^ (1 : ℝ) ≤ x ^ (a + 30) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [Real.rpow_one, hu] at h1
    linarith
  have hu2 : x ^ (2 * (a + 30)) = u ^ 2 := by
    rw [← hu, show 2 * (a + 30) = (a + 30) * ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul hx0,
      Real.rpow_natCast]
  have h_lt_332 : x ^ (4 * (a + 30)) = u ^ 4 := by
    rw [← hu, show 4 * (a + 30) = (a + 30) * ((4 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul hx0,
      Real.rpow_natCast]
  have hq : (50 : ℝ) ≤ q₀ := le_trans hx hxq
  have tan_101 : (0 : ℝ) < q₀ := by linarith
  have h_le_7967 : (5 : ℝ) ≤ P := by exact_mod_cast h_loc_11658
  have h_lt_117 : (0 : ℝ) < P := by linarith
  have h_loc_20901 : (P : ℝ) ≤ (q₀ : ℝ) ^ 2 := by exact_mod_cast h_loc_3991
  have exc_100 := Real.log_two_gt_d9
  norm_num at exc_100
  have h_loc_6471 : Real.log 2 ≤ Real.log P := Real.log_le_log (by norm_num) (by linarith)
  have hL : (0.69 : ℝ) ≤ Real.log P := by linarith
  have h_loc_21774 : Real.log P ≤ 2 * Real.log q₀ := by
    have h1 := Real.log_le_log h_lt_117 h_loc_20901
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hQq : Real.log q₀ ≤ q₀ := by
    have := Real.log_le_sub_one_of_pos tan_101
    linarith
  have hQ : (0.69 : ℝ) ≤ Real.log q₀ := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ q₀)
    linarith
  have spe_100 : Real.exp (3 * Real.log q₀) = (q₀ : ℝ) ^ 3 := by
    have := Real.exp_log (pow_pos tan_101 3)
    rw [Real.log_pow] at this
    simpa using this
  have frame_sub_ne_zero : Real.exp (10 * Real.log q₀) = (q₀ : ℝ) ^ 10 := by
    have := Real.exp_log (pow_pos tan_101 10)
    rw [Real.log_pow] at this
    simpa using this
  have h_le_2174 : Real.log P * u ≤ (logarithmic_cutoff_1 x a P : ℝ) := by
    rw [← hu]
    exact Nat.le_ceil _
  have hm_lt : (logarithmic_cutoff_1 x a P : ℝ) < Real.log P * u + 1 := by
    rw [← hu]
    exact Nat.ceil_lt_add_one (mul_nonneg (by linarith) (Real.rpow_nonneg hx0 _))
  have hm1 : 1 ≤ logarithmic_cutoff_1 x a P := by
    unfold logarithmic_cutoff_1
    exact Nat.one_le_ceil_iff.2 (by rw [hu]; exact mul_pos (by linarith) (by linarith))
  have h_le_4372 : u ^ 2 ≤ (logarithmic_cutoff_2 x a : ℝ) := by
    rw [← hu2]
    exact Nat.le_ceil _
  have h_loc_9116 : (logarithmic_cutoff_2 x a : ℝ) < u ^ 2 + 1 := by
    rw [← hu2]
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg hx0 _)
  have hN2 : 2 ≤ logarithmic_cutoff_2 x a := by
    have h1 : (1 : ℝ) < x ^ (2 * (a + 30)) := by rw [hu2]; nlinarith
    unfold logarithmic_cutoff_2
    have h2 := (Nat.lt_ceil (n := 1)).2 (by exact_mod_cast h1)
    omega
  have h_loc_2841 : log_prime_scale x a P = Real.log P / ((logarithmic_cutoff_2 x a : ℝ) * logarithmic_cutoff_1 x a P) := rfl
  have hbase : galois_infinite_place h x q₀ = h * x / (q₀ : ℝ) ^ 3 := rfl
  have hK : logarithmic_scale_index x a q₀ P =
      logarithmic_cutoff_1 x a P + ⌈3 * (logarithmic_cutoff_1 x a P : ℝ) * Real.log q₀ / Real.log P⌉₊ := rfl
  rw [h_loc_2841, hbase, hK]
  generalize logarithmic_cutoff_2 x a = N at h_le_4372 h_loc_9116 hN2 ⊢
  generalize logarithmic_cutoff_1 x a P = m at h_le_2174 hm_lt hm1 ⊢
  generalize Real.log (P : ℝ) = residue_polynomial_1 at *
  generalize Real.log (q₀ : ℝ) = Q at *
  have log_size_le : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have h_loc_16964 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have lie_103 : (0 : ℝ) < N := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have h_lt_325 : 0 < residue_polynomial_1 := by linarith
  obtain ⟨y, h_arg_2900⟩ : ∃ y : ℝ, y = 3 * (m : ℝ) * Q / residue_polynomial_1 := ⟨_, rfl⟩
  rw [← h_arg_2900]
  have hy0 : 0 ≤ y := by
    rw [h_arg_2900]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm0.le) (by linarith)) h_lt_325.le
  have h_mem_2362 : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
  have h_loc_15322 : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0
  generalize ⌈y⌉₊ = c at h_mem_2362 h_loc_15322 ⊢
  have hs0 : 0 < residue_polynomial_1 / m := div_pos h_lt_325 hm0
  have uniform_points_of_torsion_orbit_sum : y * (residue_polynomial_1 / m) = 3 * Q := by
    rw [h_arg_2900, div_mul_div_comm, div_eq_iff (mul_ne_zero h_lt_325.ne' hm0.ne')]
    ring
  have hs : residue_polynomial_1 / m ≤ 1 / 50 := by
    rw [div_le_iff₀ hm0]
    linarith [mul_le_mul_of_nonneg_left h_loc_253 h_lt_325.le]
  have eval_zero_combination_eq_sq : (N : ℝ) * (residue_polynomial_1 / (N * m)) = residue_polynomial_1 / m := by
    field_simp
  have h_le_5062 : 3 * Q ≤ (c : ℝ) * (residue_polynomial_1 / m) := by
    rw [← uniform_points_of_torsion_orbit_sum]
    exact mul_le_mul_of_nonneg_right h_mem_2362 hs0.le
  have hcs : (c : ℝ) * (residue_polynomial_1 / m) ≤ 3 * Q + residue_polynomial_1 / m := by
    have h1 := mul_le_mul_of_nonneg_right h_loc_15322.le hs0.le
    rw [add_mul, uniform_points_of_torsion_orbit_sum, one_mul] at h1
    exact h1
  have hc1 : ((c : ℝ) - 1) * (residue_polynomial_1 / m) < 3 * Q := by
    rw [← uniform_points_of_torsion_orbit_sum]
    exact mul_lt_mul_of_pos_right (by linarith) hs0
  have h_loc_592 : (1 : ℝ) ≤ u ^ 4 := one_le_pow₀ (by linarith)
  have hZ' : (q₀ : ℝ) ^ 10 * u ^ 4 ≤ Z := by rw [← h_lt_332]; exact int_109
  have h_lt_1315 : 0 < h * x / (q₀ : ℝ) ^ 3 := div_pos (mul_pos hh (by linarith)) (by positivity)
  refine ⟨div_pos h_lt_325 (mul_pos lie_103 hm0), ?_, hN2, hm1, Nat.le_add_right _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (mul_pos lie_103 hm0)]
    linarith [mul_le_mul_of_nonneg_left h_loc_253 h_lt_325.le, mul_le_mul_of_nonneg_right log_size_le hm0.le]
  · rw [eval_zero_combination_eq_sq]
    exact hs
  · field_simp
  · simp only [Nat.cast_add, Nat.cast_mul]
    have h_lt_548 : (1 : ℝ) ≤ u ^ 2 := one_le_pow₀ (by linarith)
    have h_le_2509 : (N : ℝ) ≤ 2 * u ^ 2 := by linarith
    have h_loc_10071 : 1 ≤ (q₀ : ℝ) * u := by
      have := mul_le_mul hq h_loc_253 (by norm_num) (by linarith)
      linarith
    have hmb : (m : ℝ) ≤ 3 * q₀ * u := by
      have h1 : residue_polynomial_1 * u ≤ 2 * q₀ * u := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have hyb : y ≤ 5 * m * q₀ := by
      rw [h_arg_2900, div_le_iff₀ h_lt_325]
      have h1 : 3 * (m : ℝ) * Q ≤ 3 * m * q₀ := mul_le_mul_of_nonneg_left hQq (by linarith)
      have h2 : 0 ≤ (m : ℝ) * q₀ := by positivity
      linarith [mul_le_mul_of_nonneg_left (by linarith : (3 : ℝ) ≤ 5 * residue_polynomial_1) h2]
    have h_loc_17729 : (q₀ : ℝ) * u ≤ (q₀ : ℝ) ^ 2 * u := by
      have h1 : (q₀ : ℝ) ≤ (q₀ : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 (by linarith)
    have h5 : 5 * q₀ * (m : ℝ) ≤ 5 * q₀ * (3 * q₀ * u) :=
      mul_le_mul_of_nonneg_left hmb (by positivity)
    have hsum : (m : ℝ) + c ≤ 19 * (q₀ : ℝ) ^ 2 * u := by linarith
    have h3 : (N : ℝ) * (m + c) ≤ (2 * u ^ 2) * (19 * (q₀ : ℝ) ^ 2 * u) :=
      mul_le_mul h_le_2509 hsum (by positivity) (by positivity)
    have h4 : 0 ≤ (q₀ : ℝ) ^ 2 * u ^ 3 := by positivity
    have abv_100 := mul_le_mul_of_nonneg_left (by linarith : (38 : ℝ) ≤ u) h4
    have h7 : (q₀ : ℝ) ^ 2 * u ^ 4 ≤ (q₀ : ℝ) ^ 10 * u ^ 4 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) (by positivity)
    linarith
  · simp only [Nat.cast_add, Nat.cast_mul]
    have ex : (N : ℝ) * (m + c) * (residue_polynomial_1 / (N * m)) = residue_polynomial_1 + c * (residue_polynomial_1 / m) := by
      field_simp
    rw [ex]
    calc Real.exp (residue_polynomial_1 + c * (residue_polynomial_1 / m)) ≤ Real.exp (10 * Q) := Real.exp_le_exp.2 (by linarith)
      _ = (q₀ : ℝ) ^ 10 := frame_sub_ne_zero
      _ ≤ (q₀ : ℝ) ^ 10 * u ^ 4 := le_mul_of_one_le_right (by positivity) h_loc_592
      _ ≤ Z := hZ'
  · simp only [Nat.cast_add]
    have ex : ((m : ℝ) + c - m) * N * (residue_polynomial_1 / (N * m)) = c * (residue_polynomial_1 / m) := by
      field_simp
      ring
    rw [ex]
    calc h * x = h * x / (q₀ : ℝ) ^ 3 * (q₀ : ℝ) ^ 3 := by field_simp
      _ ≤ h * x / (q₀ : ℝ) ^ 3 * Real.exp (c * (residue_polynomial_1 / m)) :=
        mul_le_mul_of_nonneg_left (by rw [← spe_100]; exact Real.exp_le_exp.2 h_le_5062) h_lt_1315.le
  · simp only [Nat.cast_add]
    have ex : ((m : ℝ) + c - 1 - m) * N * (residue_polynomial_1 / (N * m)) = (c - 1) * (residue_polynomial_1 / m) := by
      field_simp
      ring
    rw [ex]
    calc h * x / (q₀ : ℝ) ^ 3 * Real.exp ((c - 1) * (residue_polynomial_1 / m)) < h * x / (q₀ : ℝ) ^ 3 * (q₀ : ℝ) ^ 3 :=
        mul_lt_mul_of_pos_left (by rw [← spe_100]; exact Real.exp_lt_exp.2 hc1) h_lt_1315
      _ = h * x := by field_simp

theorem prime_power_square_bounds {lo : ℝ} (hlo : 1 ≤ lo) {P : ℕ} (hP : 2 ≤ P) :
    lo ^ 2 ≤ (P : ℝ) ^ logarithmic_scale_index_1 lo P ∧ (P : ℝ) ^ logarithmic_scale_index_1 lo P ≤ P * lo ^ 2 := by
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have h_lt_117 : (0 : ℝ) < P := by linarith
  have hL : 0 < Real.log P := Real.log_pos (by linarith)
  have h_le_3419 : 0 < lo ^ 2 := by positivity
  have wed_100 : Real.log (lo ^ 2) / Real.log P ≤ (logarithmic_scale_index_1 lo P : ℝ) := Nat.le_ceil _
  have hv' : (logarithmic_scale_index_1 lo P : ℝ) < Real.log (lo ^ 2) / Real.log P + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by nlinarith)) hL.le)
  have ten_101 : Real.log ((P : ℝ) ^ logarithmic_scale_index_1 lo P) = (logarithmic_scale_index_1 lo P : ℝ) * Real.log P := Real.log_pow _ _
  constructor
  · rw [← Real.log_le_log_iff h_le_3419 (by positivity), ten_101]
    exact (div_le_iff₀ hL).1 wed_100
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), ten_101, Real.log_mul h_lt_117.ne' h_le_3419.ne']
    have h1 := mul_lt_mul_of_pos_right hv' hL
    rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at h1
    linarith

end ExtendedRiemannHypothesis_1.GaloisIntegers
