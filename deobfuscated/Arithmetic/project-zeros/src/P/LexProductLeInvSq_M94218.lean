module
public import P.IndexedPresentationEstimate_M11065

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimeResidueMeasure_3

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem polynomial_cost_le_power {N m G e Λ : ℝ} (hN1 : 1 ≤ N) (hN : N ≤ 3 * G ^ 2) (hm1 : 1 ≤ m) (hm : m ≤ G)
    (h_loc_1208 : m * e ≤ 1) (hG : 100 ≤ G) (he0 : 0 < e) (he : e ≤ 1 / 100) (hΛ : (G / e) ^ 20 ≤ Λ) :
    8 * (N * (m * G + 2)) * N ^ 3 * (N * (m * G) + 2000 * N * (N * (m * G + 2)) *
      Real.log (2 * (N * (m * G + 2)) / (m * e))) / e ^ 3 ≤ Λ := by
  set S := N * (m * G + 2) with hS
  have hne_106 : 0 < G := by linarith
  have h_le_6811 : m * G ≤ G ^ 2 := by nlinarith
  have hS0 : 0 < S := by positivity
  have hS2 : 2 ≤ S := by
    have h0 : 0 ≤ m * G := by positivity
    rw [hS]; nlinarith
  have h_le_1860 : S ≤ 6 * G ^ 4 := by
    calc S = N * (m * G + 2) := rfl
      _ ≤ (3 * G ^ 2) * (2 * G ^ 2) := mul_le_mul hN (by nlinarith) (by positivity) (by positivity)
      _ = 6 * G ^ 4 := by ring
  have h_lt_757 : 0 < m * e := by positivity
  have h_lt_325 : 0 ≤ Real.log (2 * S / (m * e)) :=
    Real.log_nonneg (by rw [le_div_iff₀ h_lt_757]; linarith)
  have hL : Real.log (2 * S / (m * e)) ≤ 12 * G ^ 4 / e := by
    refine (Real.log_le_self (by positivity)).trans ?_
    calc 2 * S / (m * e) ≤ 2 * S / e :=
          div_le_div_of_nonneg_left (by positivity) he0 (by nlinarith)
      _ ≤ 12 * G ^ 4 / e := div_le_div_of_nonneg_right (by linarith) he0.le
  have integral_extension_eq : G ^ 4 ≤ G ^ 10 / e := by
    rw [le_div_iff₀ he0]
    have h1 : G ^ 4 ≤ G ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : G ^ 4 * e ≤ G ^ 4 * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have combine_arithmetic_bounds : N * (m * G) + 2000 * N * S * Real.log (2 * S / (m * e)) ≤ 432003 * G ^ 10 / e := by
    have h1 : N * (m * G) ≤ 3 * G ^ 4 := by
      calc N * (m * G) ≤ (3 * G ^ 2) * G ^ 2 := mul_le_mul hN h_le_6811 (by positivity) (by positivity)
        _ = 3 * G ^ 4 := by ring
    have h2 : 2000 * N * S * Real.log (2 * S / (m * e)) ≤ 2000 * (3 * G ^ 2) * (6 * G ^ 4) * (12 * G ^ 4 / e) := by
      have a1 : 2000 * N ≤ 2000 * (3 * G ^ 2) := by linarith
      have a2 : 2000 * N * S ≤ 2000 * (3 * G ^ 2) * (6 * G ^ 4) :=
        mul_le_mul a1 h_le_1860 hS0.le (by positivity)
      exact mul_le_mul a2 hL h_lt_325 (by positivity)
    have h3 : 2000 * (3 * G ^ 2) * (6 * G ^ 4) * (12 * G ^ 4 / e) = 432000 * G ^ 10 / e := by ring
    have h4 : 432003 * G ^ 10 / e = 3 * (G ^ 10 / e) + 432000 * G ^ 10 / e := by ring
    linarith
  have h_loc_2407 : 0 ≤ N * (m * G) + 2000 * N * S * Real.log (2 * S / (m * e)) := by positivity
  have h_le_3987 : 8 * S * N ^ 3 * (N * (m * G) + 2000 * N * S * Real.log (2 * S / (m * e))) ≤
      559875888 * G ^ 20 / e := by
    have evr_100 : 8 * S * N ^ 3 ≤ 8 * (6 * G ^ 4) * (3 * G ^ 2) ^ 3 := by
      have := pow_le_pow_left₀ (by linarith) hN 3
      have := mul_le_mul h_le_1860 this (by positivity) (by positivity)
      nlinarith
    calc 8 * S * N ^ 3 * (N * (m * G) + 2000 * N * S * Real.log (2 * S / (m * e)))
        ≤ 8 * (6 * G ^ 4) * (3 * G ^ 2) ^ 3 * (432003 * G ^ 10 / e) :=
          mul_le_mul evr_100 combine_arithmetic_bounds h_loc_2407 (by positivity)
      _ = 559875888 * G ^ 20 / e := by ring
  have h_le_5559 : 559875888 * e ^ 16 ≤ 1 := by
    have : e ^ 16 ≤ (1 / 100) ^ 16 := pow_le_pow_left₀ he0.le he 16
    have h2 : (559875888 : ℝ) * (1 / 100) ^ 16 ≤ 1 := by norm_num
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  refine h_le_3987.trans ?_
  have hk : (G / e) ^ 20 * e ^ 3 = G ^ 20 / e ^ 17 := by field_simp
  have hle : 559875888 * G ^ 20 / e ≤ G ^ 20 / e ^ 17 := by
    rw [div_le_div_iff₀ he0 (by positivity)]
    have h_le_6996 : 0 ≤ G ^ 20 := by positivity
    have : 559875888 * G ^ 20 * e ^ 17 = (559875888 * e ^ 16) * (G ^ 20 * e) := by ring
    rw [this]
    have : 0 ≤ G ^ 20 * e := by positivity
    nlinarith
  calc 559875888 * G ^ 20 / e ≤ G ^ 20 / e ^ 17 := hle
    _ = (G / e) ^ 20 * e ^ 3 := hk.symm
    _ ≤ Λ * e ^ 3 := mul_le_mul_of_nonneg_right hΛ (by positivity)

theorem lex_product_le_inv_sq {T : ℝ} (hT : 100 ≤ T) : int_to_lex_product (2 * (T ^ 40)⁻¹) T ≤ (T ^ 9)⁻¹ := by
  have adj_101 : 0 < T := by linarith
  set u : ℝ := T⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 100 := by rw [hu, one_div]; exact inv_anti₀ (by norm_num) hT
  have h_loc_1774 : u * T = 1 := inv_mul_cancel₀ adj_101.ne'
  have h_loc_24931 : (T ^ 40)⁻¹ = u ^ 40 := by rw [hu, inv_pow]
  have field_condition_of_matrix_valuation : (T ^ 9)⁻¹ = u ^ 9 := by rw [hu, inv_pow]
  rw [h_loc_24931, field_condition_of_matrix_valuation]
  unfold int_to_lex_product
  set x : ℝ := 2 * u ^ 40 with hx
  have hx0 : 0 < x := by positivity
  have h_le_7276 : x ≤ (u ^ 19) ^ 2 := by
    have : 2 * u ^ 2 ≤ 1 := by nlinarith
    have h : x = (2 * u ^ 2) * u ^ 38 := by rw [hx]; ring
    rw [h]
    have e : (u ^ 19) ^ 2 = u ^ 38 := by ring
    rw [e]
    have : 0 ≤ u ^ 38 := by positivity
    nlinarith
  have hx1 : x ≤ 1 := by
    have : (u ^ 19) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (pow_le_one₀ hu0.le (by linarith))
    linarith
  have neg_three_quarters_lt_im : x ^ ((3 : ℝ) / 4) ≤ u ^ 19 := by
    calc x ^ ((3 : ℝ) / 4) ≤ x ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by norm_num)
      _ = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
      _ ≤ Real.sqrt ((u ^ 19) ^ 2) := Real.sqrt_le_sqrt h_le_7276
      _ = u ^ 19 := Real.sqrt_sq (by positivity)
  have h_loc_6446 : x * T = 2 * u ^ 39 := by
    rw [hx]
    have : u ^ 40 * T = u ^ 39 * (u * T) := by ring
    rw [mul_assoc, this, h_loc_1774]; ring
  have combine_arithmetic_bounds : 3 * x ^ ((3 : ℝ) / 4) + x * T ≤ (u ^ 9) ^ 2 := by
    rw [h_loc_6446]
    have a : u ^ 39 ≤ u ^ 19 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have b : 5 * u ^ 19 ≤ (u ^ 9) ^ 2 := by
      have : (u ^ 9) ^ 2 = u ^ 18 := by ring
      rw [this]
      have : u ^ 19 = u * u ^ 18 := by ring
      rw [this]
      have : 0 ≤ u ^ 18 := by positivity
      nlinarith
    linarith
  calc Real.sqrt (3 * x ^ ((3 : ℝ) / 4) + x * T) ≤ Real.sqrt ((u ^ 9) ^ 2) := Real.sqrt_le_sqrt combine_arithmetic_bounds
    _ = u ^ 9 := Real.sqrt_sq (by positivity)

theorem map_to_residue_field_smul_1 (A : DenseRationalPlaceSystem) (P : Nat.Primes) (c : ℝ≥0) (y : A.M.F) :
    A.map_105 P (c • y) = c • A.map_105 P y := by
  unfold DenseRationalPlaceSystem.map_105
  exact Mri_100.filtration_map_smul_1 _ _ _ c y

theorem mul_tau_le_inv_pow {T e τ m : ℝ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he : e ≤ (T ^ 20)⁻¹) (h_le_4907 : 0 ≤ τ)
    (hτ : τ ≤ (e / T) ^ 4) (hm : m ≤ T) : (m + 4) * τ ≤ (T ^ 40)⁻¹ := by
  have adj_101 : 0 < T := by linarith
  set u : ℝ := T⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 100 := by rw [hu, one_div]; exact inv_anti₀ (by norm_num) hT
  have h_loc_1774 : u * T = 1 := inv_mul_cancel₀ adj_101.ne'
  have frame_endpoint_sub_ne_zero : (T ^ 20)⁻¹ = u ^ 20 := by rw [hu, inv_pow]
  have h_loc_24931 : (T ^ 40)⁻¹ = u ^ 40 := by rw [hu, inv_pow]
  rw [frame_endpoint_sub_ne_zero] at he
  rw [h_loc_24931]
  have h_loc_6344 : e / T ≤ u ^ 21 := by
    rw [div_eq_mul_inv, ← hu]
    have : u ^ 21 = u ^ 20 * u := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right he hu0.le
  have hτ' : τ ≤ u ^ 84 := by
    refine hτ.trans ?_
    have := pow_le_pow_left₀ (div_nonneg he0 adj_101.le) h_loc_6344 4
    calc (e / T) ^ 4 ≤ (u ^ 21) ^ 4 := this
      _ = u ^ 84 := by ring
  have h_le_1907 : m + 4 ≤ 2 * T := by linarith
  have h1 : (m + 4) * τ ≤ 2 * T * u ^ 84 := mul_le_mul h_le_1907 hτ' h_le_4907 (by positivity)
  have h2 : 2 * T * u ^ 84 = 2 * u ^ 83 := by
    have : T * u ^ 84 = (u * T) * u ^ 83 := by ring
    rw [mul_assoc, this, h_loc_1774]; ring
  have h3 : 2 * u ^ 83 ≤ u ^ 40 := by
    have : u ^ 83 = u ^ 43 * u ^ 40 := by ring
    rw [this]
    have a : u ^ 43 ≤ u := by
      have := pow_le_pow_of_le_one hu0.le (by linarith : u ≤ 1) (by norm_num : 1 ≤ 43)
      simpa using this
    have : 0 ≤ u ^ 40 := by positivity
    nlinarith
  linarith

theorem total_error_le_rpow_1 {T e N m k : ℝ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he : e ≤ (T ^ 20)⁻¹) 
    (hN : N ≤ 2 * T ^ 2) (hm0 : 0 ≤ m) (hm : m ≤ T) (matrix_comparison_of_local_data : 0 ≤ k) (hk : k ≤ (T ^ 9)⁻¹) :
    20 * (N + 1) * (m * e) + e + N * (m * (e + 4 * k)) ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have adj_101 : 0 < T := by linarith
  set u : ℝ := T⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 100 := by rw [hu, one_div]; exact inv_anti₀ (by norm_num) hT
  have h_loc_1774 : u * T = 1 := inv_mul_cancel₀ adj_101.ne'
  have frame_endpoint_sub_ne_zero : (T ^ 20)⁻¹ = u ^ 20 := by rw [hu, inv_pow]
  have field_condition_of_matrix_valuation : (T ^ 9)⁻¹ = u ^ 9 := by rw [hu, inv_pow]
  rw [frame_endpoint_sub_ne_zero] at he
  rw [field_condition_of_matrix_valuation] at hk
  have h_loc_4948 : N * m ≤ 2 * T ^ 3 := by
    calc N * m ≤ (2 * T ^ 2) * T := mul_le_mul hN hm hm0 (by positivity)
      _ = 2 * T ^ 3 := by ring
  have h_le_6848 : (N + 1) * m ≤ 3 * T ^ 3 := by
    have : T ^ 2 ≥ 1 := by nlinarith
    calc (N + 1) * m ≤ (3 * T ^ 2) * T := mul_le_mul (by linarith) hm hm0 (by positivity)
      _ = 3 * T ^ 3 := by ring
  have h_lt_260 : T ^ 3 * u ^ 20 = u ^ 17 := by
    have : T ^ 3 * u ^ 20 = (u * T) ^ 3 * u ^ 17 := by ring
    rw [this, h_loc_1774]; ring
  have polynomial_criterion_of_valuation_reduction : T ^ 3 * u ^ 9 = u ^ 6 := by
    have : T ^ 3 * u ^ 9 = (u * T) ^ 3 * u ^ 6 := by ring
    rw [this, h_loc_1774]; ring
  have a1 : 20 * (N + 1) * (m * e) ≤ 60 * u ^ 17 := by
    have : 20 * (N + 1) * (m * e) = 20 * (((N + 1) * m) * e) := by ring
    rw [this]
    have := mul_le_mul h_le_6848 he he0 (by positivity)
    nlinarith
  have a2 : N * (m * (e + 4 * k)) ≤ 2 * u ^ 17 + 8 * u ^ 6 := by
    have : N * (m * (e + 4 * k)) = (N * m) * (e + 4 * k) := by ring
    rw [this]
    have h := mul_le_mul h_loc_4948 (by linarith : e + 4 * k ≤ u ^ 20 + 4 * u ^ 9) (by positivity) (by positivity)
    have : 2 * T ^ 3 * (u ^ 20 + 4 * u ^ 9) = 2 * (T ^ 3 * u ^ 20) + 8 * (T ^ 3 * u ^ 9) := by ring
    rw [this, h_lt_260, polynomial_criterion_of_valuation_reduction] at h
    exact h
  have h_loc_18716 : 60 * u ^ 17 + u ^ 20 + (2 * u ^ 17 + 8 * u ^ 6) ≤ u := by
    have polynomial_matrix_data_1 : u ^ 6 ≤ u * (1 / 100) ^ 5 := by
      have : u ^ 6 = u * u ^ 5 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 5) hu0.le
    have h_le_5076 : u ^ 17 ≤ u ^ 6 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have h_le_6679 : u ^ 20 ≤ u ^ 6 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have : (1 / 100 : ℝ) ^ 5 = 1 / 10 ^ 10 := by norm_num
    rw [this] at polynomial_matrix_data_1
    nlinarith
  have hfin : u ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
    have : u = T ^ (-1 : ℝ) := by rw [hu, Real.rpow_neg_one]
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  linarith

end ExtendedRiemannHypothesis_1.PrimeResidueMeasure_3
