module
public import P.BinaryAffineValueEstimate_M04190
public import P.Count_M49389

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1
namespace MultivariatePolynomial_1
open MvPolynomial

theorem rpow_reconstruction_and_pow_comm (M : ℝ) (n : ℕ) (hM : 1 ≤ M) (hn : 1 ≤ n) :
    1 ≤ M ^ (1 / (48 * n : ℝ)) ∧ M ^ (1 / (48 * n : ℝ)) ≤ (M ^ (1 / (48 * n : ℝ))) ^ n ∧
      M = ((M ^ (1 / (48 * n : ℝ))) ^ n) ^ 48 ∧
      ∀ j : ℕ, (M ^ j) ^ (1 / (48 * n : ℝ)) = (M ^ (1 / (48 * n : ℝ))) ^ j := by
  have first_period_eq : 0 ≤ M := by linarith
  have form_nonneg_of_mem : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 1 ≤ M ^ (1 / (48 * n : ℝ)) := Real.one_le_rpow hM (by positivity)
  refine ⟨hr, ?_, ?_, fun j => ?_⟩
  · calc M ^ (1 / (48 * n : ℝ)) = (M ^ (1 / (48 * n : ℝ))) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hr hn
  · rw [← pow_mul, ← Real.rpow_natCast (M ^ _) (n * 48), ← Real.rpow_mul first_period_eq]
    have h : (1 / (48 * n : ℝ)) * ((n * 48 : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp
    rw [h, Real.rpow_one]
  · rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul first_period_eq, ← Real.rpow_mul first_period_eq,
      mul_comm]

theorem homogeneous_vanishing_bound_le (a κ B : ℝ) (z : ℤ × ℤ) (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1 / 4) (hB : 1 ≤ B)
    (h1 : B ≤ (z.2 : ℝ)) (h2 : (z.2 : ℝ) ≤ 2 * B) (h3 : |(z.1 : ℝ) - a * z.2| ≤ κ * z.2) :
    hom_100 z ≤ (2 * |a| + 4) * B := by
  have wed_100 : 0 ≤ (z.2 : ℝ) := by linarith
  have hu : |(z.1 : ℝ)| ≤ |(z.1 : ℝ) - a * z.2| + |a| * z.2 := by
    calc |(z.1 : ℝ)| = |((z.1 : ℝ) - a * z.2) + a * z.2| := by ring_nf
      _ ≤ |(z.1 : ℝ) - a * z.2| + |a * z.2| := abs_add_le _ _
      _ = |(z.1 : ℝ) - a * z.2| + |a| * z.2 := by rw [abs_mul, abs_of_nonneg wed_100]
  have ha : 0 ≤ |a| := abs_nonneg a
  unfold hom_100
  rw [abs_of_nonneg wed_100]
  nlinarith

theorem val_mul_3 (g h : BinaryPolynomial_1) (z : ℤ × ℤ) : val (g * h) z = val g z * val h z := by
  simp [val, ev]

theorem mem_rational_approximation_region_iff (a κ c : ℝ) (z : ℤ × ℤ) :
    ((z.1 : ℚ), (z.2 : ℚ)) ∈ rational_approximation_region 1 a κ c ↔
      |(z.1 : ℝ) - a * z.2| ≤ κ * z.2 ∧ c < (z.2 : ℝ) := by
  simp [rational_approximation_region]

end MultivariatePolynomial_1

open MultivariatePolynomial_1 in
theorem binary_value_density_condition_holds : binary_value_density_condition_1 := by
  intro h_loc_17609 h_arg_13352 h_arg_2224 h_loc_7044 h_loc_11661 f k a b ha exists_weighted_homogeneous_monic_relation hk h_loc_24000
  obtain ⟨F, a', b', eventually_det_norm_controls_sum, hF, hsupp, htop, -⟩ := id h_loc_24000
  set n : ℕ := (4 * k + 2) * k with hn
  have hn1 : 1 ≤ n := by rw [hn]; nlinarith
  set ε : ℝ := 1 / (48 * n : ℝ) with h_arg_9815
  have hε : 0 < ε := by positivity
  obtain ⟨H₁, C₁, hH₁, hC₁, hchain⟩ := h_loc_17609 f ε hε
  obtain ⟨H₂, h_arg_6552, hH₂, infinite_place_bounds_1, c₀, h_ne_zero_697, hc₀, hsize⟩ := h_loc_7044 f k a b ε hk hε h_loc_24000
  have hd : 0 < |a' - a| := abs_pos.mpr (sub_ne_zero.mpr eventually_det_norm_controls_sum)
  set κ : ℝ := min infinite_place_bounds_1 (min (1 / 4) (|a' - a| / 4)) with h_arg_9161
  have hκ : 0 < κ := lt_min h_ne_zero_697 (lt_min (by norm_num) (by positivity))
  have h_le_3856 : κ ≤ infinite_place_bounds_1 := min_le_left _ _
  have hκ₁ : κ ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h_loc_24204 : κ ≤ |a' - a| / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  set c : ℝ := max c₀ 1 with h_arg_3144
  set BoundedProjectionData : ℝ := max h_arg_6552 1 with h_arg_5283
  have h_le_3228 : 1 ≤ BoundedProjectionData := le_max_right _ _
  set A₀ : ℝ := (|a'| + 1) / |a' - a| * C₁ with hA₀
  have h_le_7926 : 0 ≤ A₀ := by positivity
  set c₂ : ℝ := 2 * |a| + 4 with hc₂
  have h_lt_742 : 0 < c₂ := by positivity
  set D₀ : ℝ := (c₂ * BoundedProjectionData) ^ ε with h_loc_8654
  have h_le_2370 : 0 ≤ D₀ := by positivity
  set Γ : ℝ := (A₀ * c₂ * D₀) ^ (k - 2) with hΓ
  obtain ⟨has_scaled_derivative_denominators, h_loc_18314⟩ := count_1 F k a b a' b' κ BoundedProjectionData Γ hk ha exists_weighted_homogeneous_monic_relation eventually_det_norm_controls_sum hκ hκ₁ h_loc_24204 hsupp htop h_loc_11661 h_arg_2224
  have hsub : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ rational_approximation_region 1 a κ c →
      ((z.1 : ℚ), (z.2 : ℚ)) ∈ rational_approximation_region 1 a infinite_place_bounds_1 c₀ := by
    intro z hz
    rw [mem_rational_approximation_region_iff] at hz ⊢
    have wed_100 : 0 ≤ (z.2 : ℝ) := by linarith [le_max_right c₀ 1, hz.2]
    exact ⟨le_trans hz.1 (mul_le_mul_of_nonneg_right h_le_3856 wed_100),
      lt_of_le_of_lt (le_max_left _ _) hz.2⟩
  refine ⟨κ, c, hκ, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  refine h_arg_13352 f (H₁ * H₂) (rational_approximation_region 1 a κ c) (1 / 8) (max BoundedProjectionData (2 * max has_scaled_derivative_denominators 0)) ((4 * k + 2 : ℕ) : ℝ)
    (mul_ne_zero hH₁ hH₂) (by norm_num) ?_ ?_ ?_
  · rintro ⟨p, q⟩ hz
    have h : c < (q : ℝ) := hz.2
    have h1 : (1 : ℝ) ≤ q := by linarith [le_max_right c₀ 1]
    exact_mod_cast h1
  · intro z hz hH
    rw [val_mul_3] at hH
    have h := (hsize z (hsub z hz) (right_ne_zero_of_mul hH)).1
    rw [Real.rpow_natCast]
    have h0 : 0 ≤ (1 + |(val f z : ℝ)|) ^ (4 * k + 2) := by positivity
    calc (z.2 : ℝ) ≤ h_arg_6552 * (1 + |(val f z : ℝ)|) ^ (4 * k + 2) := h
      _ ≤ max BoundedProjectionData (2 * max has_scaled_derivative_denominators 0) * (1 + |(val f z : ℝ)|) ^ (4 * k + 2) :=
        mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) h0
  · intro N B hN hB T hT
    have hM : 1 ≤ 2 * N := by linarith
    obtain ⟨hr, h_loc_23522, h_loc_24416, ten_101⟩ := rpow_reconstruction_and_pow_comm (2 * N) n hM hn1
    set r : ℝ := (2 * N) ^ (1 / (48 * n : ℝ)) with h_arg_1849
    set y : ℝ := r ^ n with h_arg_14383
    have hy : 1 ≤ y := le_trans hr h_loc_23522
    have hy0 : 0 ≤ y := by linarith
    have lie_103 : 0 ≤ N := by linarith
    have h_loc_6340 := h_loc_18314 y B T hy hB ?_
    · have h_le_7236 : y ^ 42 ≤ 2 * N ^ (7 / 8 : ℝ) := by
        have e1 : y ^ 42 = (2 * N) ^ (7 / 8 : ℝ) := by
          rw [h_loc_24416, ← Real.rpow_natCast y 48, ← Real.rpow_mul hy0, ← Real.rpow_natCast y 42]
          norm_num
        have e2 : (2 : ℝ) ^ (7 / 8 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (7 / 8 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        rw [e1, Real.mul_rpow (by norm_num) lie_103]
        exact mul_le_mul_of_nonneg_right e2 (by positivity)
      have h_loc_4856 : has_scaled_derivative_denominators * y ^ 42 ≤ max has_scaled_derivative_denominators 0 * y ^ 42 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h_le_1031 : 0 ≤ N ^ (7 / 8 : ℝ) := by positivity
      rw [show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num]
      have hm : 0 ≤ max has_scaled_derivative_denominators 0 := le_max_right _ _
      nlinarith [le_max_right BoundedProjectionData (2 * max has_scaled_derivative_denominators 0), mul_le_mul_of_nonneg_left h_le_7236 hm]
    · intro z hz
      obtain ⟨h_mem_158, hH, hfN, h1, h2⟩ := hT z hz
      rw [val_mul_3] at hH
      have hle_101 := left_ne_zero_of_mul hH
      have hle_122 := right_ne_zero_of_mul hH
      have ht := (mem_rational_approximation_region_iff a κ c z).1 h_mem_158
      obtain ⟨intermediate_field_valuation_condition_holds_3, hss⟩ := hsize z (hsub z h_mem_158) hle_122
      have period_pairing_add_left_1 : 0 ≤ |(val f z : ℝ)| := abs_nonneg _
      have hf1 : 1 + |(val f z : ℝ)| ≤ 2 * N := by linarith
      refine ⟨h1, h2, ht.1, ?_, ?_⟩
      · calc |(z.1 : ℝ) - a * z.2 - b| * z.2 ≤ h_arg_6552 * (1 + |(val f z : ℝ)|) ^ (1 + ε) := hss
          _ ≤ BoundedProjectionData * (2 * N) ^ (1 + ε) :=
            mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow (by positivity) hf1 (by positivity))
              (by positivity) (by positivity)
          _ = BoundedProjectionData * (2 * N * r) := by rw [Real.rpow_add (by positivity), Real.rpow_one]
          _ ≤ BoundedProjectionData * y ^ 49 := by
            rw [pow_succ, ← h_loc_24416]
            gcongr
      · have has_deriv_at_radial_eval := binary_affine_value_estimate f F a b a' b' eventually_det_norm_controls_sum hF C₁ ε (by linarith) z (hchain z hle_101) (k - 2)
        have log_height_le_of_size_bound := homogeneous_vanishing_bound_le a κ B z hκ.le hκ₁ hB h1 h2 ht.1
        have h_loc_20439 : 0 < hom_100 z := by unfold hom_100; positivity
        have hBC : B ≤ BoundedProjectionData * (2 * N) ^ (4 * k + 2) :=
          calc B ≤ (z.2 : ℝ) := h1
            _ ≤ h_arg_6552 * (1 + |(val f z : ℝ)|) ^ (4 * k + 2) := intermediate_field_valuation_condition_holds_3
            _ ≤ BoundedProjectionData * (2 * N) ^ (4 * k + 2) :=
              mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by positivity) hf1 _)
                (by positivity) (by positivity)
        have h_loc_12674 : c₂ * B ≤ c₂ * BoundedProjectionData * (2 * N) ^ (4 * k + 2) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hBC h_lt_742.le
        have h_le_347 : hom_100 z ^ ε ≤ D₀ * r ^ (4 * k + 2) := by
          calc hom_100 z ^ ε ≤ (c₂ * BoundedProjectionData * (2 * N) ^ (4 * k + 2)) ^ ε :=
                Real.rpow_le_rpow h_loc_20439.le (log_height_le_of_size_bound.trans h_loc_12674) hε.le
            _ = D₀ * r ^ (4 * k + 2) := by
              rw [Real.mul_rpow (by positivity) (by positivity), ten_101]
        have h_loc_11426 : hom_100 z ^ (1 + ε) ≤ c₂ * B * (D₀ * r ^ (4 * k + 2)) := by
          rw [Real.rpow_add h_loc_20439, Real.rpow_one]
          exact mul_le_mul log_height_le_of_size_bound h_le_347 (by positivity) (by positivity)
        have analytic_bound_of_normalizer_reduction : (4 * k + 2) * (k - 2) ≤ n := by
          rw [hn]
          exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        have hrk : r ^ ((4 * k + 2) * (k - 2)) ≤ y := pow_le_pow_right₀ hr analytic_bound_of_normalizer_reduction
        have h_le_6125 : 0 ≤ hom_100 z ^ (1 + ε) := by positivity
        calc |MvPolynomial.eval ![(z.1 : ℝ) - a * z.2 - b, (z.1 : ℝ) - a' * z.2 - b']
              ((MvPolynomial.pderiv 0)^[k - 2] F)|
            ≤ (A₀ * hom_100 z ^ (1 + ε)) ^ (k - 2) * |(val f z : ℝ)| := has_deriv_at_radial_eval
          _ ≤ (A₀ * (c₂ * B * (D₀ * r ^ (4 * k + 2)))) ^ (k - 2) * (2 * N) := by
            gcongr
            linarith
          _ = (A₀ * c₂ * D₀ * B * r ^ (4 * k + 2)) ^ (k - 2) * (2 * N) := by ring
          _ = Γ * B ^ (k - 2) * r ^ ((4 * k + 2) * (k - 2)) * (2 * N) := by
            rw [hΓ, pow_mul, mul_pow, mul_pow]
          _ ≤ Γ * B ^ (k - 2) * y * y ^ 48 := by
            rw [← h_loc_24416]
            gcongr
          _ = Γ * B ^ (k - 2) * y ^ 49 := by ring

end w_arith.Deduction_1.BinaryValues_1
