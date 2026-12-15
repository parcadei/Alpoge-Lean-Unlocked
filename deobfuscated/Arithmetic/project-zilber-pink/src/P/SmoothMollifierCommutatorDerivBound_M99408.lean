import Mathlib
import P.EllipticMinpolyCondition_M81185
import P.ExistsRingMapsWithNilpotentImages_M34819
import P.ExistsRingMapsWithNilpotentImages_M16059
import P.ContainsSpecialLinear_M29524
import P.ProjectiveImageCriterion_M12491

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ContinuousDifferentiability_1.bounded_complex_self_relation

noncomputable section

theorem two_pow_succ_le_of_scale_separation {V : ℝ} (hV : 2 ≤ V) (j : ℕ) : (2 : ℝ) ^ j ≤ V ^ j :=
  pow_le_pow_left₀ (by norm_num) hV j

theorem one_le_of_two_le {V : ℝ} (hV : 2 ≤ V) : 1 ≤ V := by linarith

theorem arithmetic_power_bound {V A c : ℝ} (hV : 2 ≤ V) (h_loc_752 : A ≤ V) (hc0 : 0 ≤ c) (j B : ℕ)
    (hc : c ≤ 2 ^ j) : 1024 * A * c ^ (B + 4) + 1 ≤ V ^ (12 + j * (B + 4)) := by
  have hV1 := one_le_of_two_le hV
  have hP : c ^ (B + 4) ≤ V ^ (j * (B + 4)) := by
    calc c ^ (B + 4) ≤ ((2 : ℝ) ^ j) ^ (B + 4) := pow_le_pow_left₀ hc0 hc _
      _ ≤ (V ^ j) ^ (B + 4) := pow_le_pow_left₀ (by positivity) (two_pow_succ_le_of_scale_separation hV j) _
      _ = V ^ (j * (B + 4)) := by rw [← pow_mul]
  set P := V ^ (j * (B + 4)) with h_loc_13041
  have hP1 : 1 ≤ P := one_le_pow₀ hV1
  have hcp : 0 ≤ c ^ (B + 4) := pow_nonneg hc0 _
  have h_loc_5274 : (2048 : ℝ) ≤ V ^ 11 := by
    have := two_pow_succ_le_of_scale_separation hV 11
    norm_num at this
    linarith
  have e : V ^ (12 + j * (B + 4)) = V ^ 11 * V * P := by
    rw [h_loc_13041, pow_add, show (12 : ℕ) = 11 + 1 from rfl, pow_succ]
  rw [e]
  have s1 : 1024 * A * c ^ (B + 4) ≤ 1024 * V * P := by
    have := mul_le_mul h_loc_752 hP hcp (by linarith)
    nlinarith
  have s2 : (1 : ℝ) ≤ V * P := by nlinarith
  have mul_vec_eq_zero_of_det_ne_zero : 1024 * V * P + 1 ≤ 2048 * (V * P) := by nlinarith
  have determinant_product_equations_of_pos : 2048 * (V * P) ≤ V ^ 11 * (V * P) := mul_le_mul_of_nonneg_right h_loc_5274 (by positivity)
  nlinarith

theorem weierstrass_bound_six {V A : ℝ} (hV : 2 ≤ V) (h_loc_752 : A ≤ V) (B : ℕ) :
    EllipticFunctionArithmetic.G.WeierstrassBounds.transfer_of_algebraic_independent_images A B 6 ≤ V ^ (12 + 6 * (B + 4)) := by
  unfold EllipticFunctionArithmetic.G.WeierstrassBounds.transfer_of_algebraic_independent_images
  exact arithmetic_power_bound hV h_loc_752 (by norm_num) 6 B (by norm_num)

theorem weierstrass_bound_seventy_two {V A : ℝ} (hV : 2 ≤ V) (h_loc_752 : A ≤ V) (B : ℕ) :
    EllipticFunctionArithmetic.G.WeierstrassBounds.transfer_of_algebraic_independent_images A B 72 ≤ V ^ (12 + 9 * (B + 4)) := by
  unfold EllipticFunctionArithmetic.G.WeierstrassBounds.transfer_of_algebraic_independent_images
  exact arithmetic_power_bound hV h_loc_752 (by norm_num) 9 B (by norm_num)

theorem weierstrass_transfer_bound {A : ℝ} (hA1 : 1 ≤ A) (B m : ℕ) : 1 ≤ EllipticFunctionArithmetic.G.WeierstrassBounds.transfer_of_algebraic_independent_images A B m := by
  unfold EllipticFunctionArithmetic.G.WeierstrassBounds.transfer_of_algebraic_independent_images
  have : 0 ≤ 1024 * A * (6 * (m : ℝ)) ^ (B + 4) := by positivity
  linarith

theorem modular_matrix_size_bound {V A : ℝ} (hV : 2 ≤ V) (hA1 : 1 ≤ A) (h_loc_752 : A ≤ V) (B : ℕ) :
    EllipticFunctionArithmetic.G.WeierstrassBounds.box_divisibility_of_separation A B ≤
      V ^ (3 + 14400 + 360 * (9 + (12 + 6 * (B + 4)) * (residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 2))) := by
  have hV1 := one_le_of_two_le hV
  unfold EllipticFunctionArithmetic.G.WeierstrassBounds.box_divisibility_of_separation
  have hk := weierstrass_bound_six hV h_loc_752 B
  have matrix_comparison_of_local_data : 0 ≤ EllipticFunctionArithmetic.G.WeierstrassBounds.transfer_of_algebraic_independent_images A B 6 := by linarith [weierstrass_transfer_bound hA1 B 6]
  have abv_100 : (6 : ℝ) ≤ V ^ 3 := by
    have := two_pow_succ_le_of_scale_separation hV 3
    norm_num at this
    linarith
  have hc : residue_matrix_condition_6.approximation_constant ^ 2 ≤ V ^ 14400 := by
    unfold residue_matrix_condition_6.approximation_constant
    have hlo_156 : (10 : ℝ) ≤ V ^ 4 := by
      have := two_pow_succ_le_of_scale_separation hV 4
      norm_num at this
      linarith
    calc ((10 : ℝ) ^ 1800) ^ 2 = (10 : ℝ) ^ 3600 := by rw [← pow_mul]
      _ ≤ (V ^ 4) ^ 3600 := pow_le_pow_left₀ (by norm_num) hlo_156 _
      _ = V ^ 14400 := by rw [← pow_mul]
  have h_loc_12490 : (360 : ℝ) ≤ V ^ 9 := by
    have := two_pow_succ_le_of_scale_separation hV 9
    norm_num at this
    linarith
  have hkp : EllipticFunctionArithmetic.G.WeierstrassBounds.transfer_of_algebraic_independent_images A B 6 ^ (residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 2) ≤
      V ^ ((12 + 6 * (B + 4)) * (residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 2)) := by
    calc EllipticFunctionArithmetic.G.WeierstrassBounds.transfer_of_algebraic_independent_images A B 6 ^ (residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 2) ≤ (V ^ (12 + 6 * (B + 4))) ^ (residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 2) :=
          pow_le_pow_left₀ matrix_comparison_of_local_data hk _
      _ = _ := by rw [← pow_mul]
  have combine_arithmetic_bounds : 360 * EllipticFunctionArithmetic.G.WeierstrassBounds.transfer_of_algebraic_independent_images A B 6 ^ (residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 2) ≤
      V ^ (9 + (12 + 6 * (B + 4)) * (residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 2)) := by
    rw [pow_add V 9 ((12 + 6 * (B + 4)) * (residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 2))]
    exact mul_le_mul h_loc_12490 hkp (pow_nonneg matrix_comparison_of_local_data _) (pow_nonneg (by linarith) _)
  have h_le_115 : (360 * EllipticFunctionArithmetic.G.WeierstrassBounds.transfer_of_algebraic_independent_images A B 6 ^ (residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 2)) ^ 360 ≤
      V ^ (360 * (9 + (12 + 6 * (B + 4)) * (residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 2))) := by
    calc (360 * EllipticFunctionArithmetic.G.WeierstrassBounds.transfer_of_algebraic_independent_images A B 6 ^ (residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 2)) ^ 360 ≤
          (V ^ (9 + (12 + 6 * (B + 4)) * (residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 2))) ^ 360 :=
          pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg matrix_comparison_of_local_data _)) combine_arithmetic_bounds _
      _ = _ := by rw [← pow_mul, mul_comm]
  rw [pow_add V (3 + 14400) (360 * (9 + (12 + 6 * (B + 4)) * (residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 2))), pow_add V 3 14400]
  have h_le_1617 : 0 ≤ residue_matrix_condition_6.approximation_constant ^ 2 := sq_nonneg _
  have t1 : 6 * residue_matrix_condition_6.approximation_constant ^ 2 ≤ V ^ 3 * V ^ 14400 :=
    mul_le_mul abv_100 hc h_le_1617 (pow_nonneg (by linarith) _)
  exact mul_le_mul t1 h_le_115 (pow_nonneg (mul_nonneg (by norm_num) (pow_nonneg matrix_comparison_of_local_data _)) _)
    (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))

theorem weierstrass_product_bound {V A : ℝ} (hV : 2 ≤ V) (hA1 : 1 ≤ A) (h_loc_752 : A ≤ V) (B : ℕ) :
    EllipticFunctionArithmetic.G.WeierstrassBounds.is_term_grouped_coefficients A B 15 ≤ V ^ (4 * (10 + (12 + 9 * (B + 4)) * residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero)) := by
  have hV1 := one_le_of_two_le hV
  unfold EllipticFunctionArithmetic.G.WeierstrassBounds.is_term_grouped_coefficients
  have hk := weierstrass_bound_seventy_two hV h_loc_752 B
  have val_151 := weierstrass_transfer_bound hA1 B 72
  have hkp : EllipticFunctionArithmetic.G.WeierstrassBounds.transfer_of_algebraic_independent_images A B 72 ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero ≤ V ^ ((12 + 9 * (B + 4)) * residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero) := by
    calc EllipticFunctionArithmetic.G.WeierstrassBounds.transfer_of_algebraic_independent_images A B 72 ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero ≤ (V ^ (12 + 9 * (B + 4))) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero :=
          pow_le_pow_left₀ (by linarith) hk _
      _ = _ := by rw [← pow_mul]
  have h_le_5747 : 1 ≤ EllipticFunctionArithmetic.G.WeierstrassBounds.transfer_of_algebraic_independent_images A B 72 ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero := one_le_pow₀ val_151
  have hlo_156 : (1024 : ℝ) ≤ V ^ 10 := by
    have := two_pow_succ_le_of_scale_separation hV 10
    norm_num at this
    linarith
  have combine_arithmetic_bounds : 576 * EllipticFunctionArithmetic.G.WeierstrassBounds.transfer_of_algebraic_independent_images A B 72 ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 15 ≤
      V ^ (10 + (12 + 9 * (B + 4)) * residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero) := by
    rw [pow_add V 10 ((12 + 9 * (B + 4)) * residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero)]
    have : 576 * EllipticFunctionArithmetic.G.WeierstrassBounds.transfer_of_algebraic_independent_images A B 72 ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 15 ≤
        1024 * EllipticFunctionArithmetic.G.WeierstrassBounds.transfer_of_algebraic_independent_images A B 72 ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero := by linarith
    refine this.trans ?_
    exact mul_le_mul hlo_156 hkp (by linarith) (pow_nonneg (by linarith) _)
  calc (576 * EllipticFunctionArithmetic.G.WeierstrassBounds.transfer_of_algebraic_independent_images A B 72 ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 15) ^ 4 ≤
        (V ^ (10 + (12 + 9 * (B + 4)) * residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero)) ^ 4 :=
        pow_le_pow_left₀ (by linarith) combine_arithmetic_bounds _
    _ = _ := by rw [← pow_mul, mul_comm]

theorem degree_exponent_le (B : ℕ) :
    3 + 14400 + 360 * (9 + (12 + 6 * (B + 4)) * (residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 2)) +
      2 * EllipticFunctionArithmetic.G.WeierstrassBounds.exists_integral_lift_of_integer B ≤ ContinuousDifferentiability_1.exists_integral_lift_of_integer B := by
  unfold EllipticFunctionArithmetic.G.WeierstrassBounds.exists_integral_lift_of_integer ContinuousDifferentiability_1.exists_integral_lift_of_integer residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero
  norm_num
  nlinarith

theorem height_exponent_le (B : ℕ) :
    4 * (10 + (12 + 9 * (B + 4)) * residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero) + EllipticFunctionArithmetic.G.WeierstrassBounds.exists_integral_lift_of_integer B ≤ ContinuousDifferentiability_1.exists_integral_lift_of_integer B := by
  unfold EllipticFunctionArithmetic.G.WeierstrassBounds.exists_integral_lift_of_integer ContinuousDifferentiability_1.exists_integral_lift_of_integer residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero
  norm_num
  nlinarith

theorem coordinate_degree_le_pow {A : ℝ} (hA1 : 1 ≤ A) (B d m : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m * m) :
    EllipticFunctionArithmetic.G.exists_minor_with_bounded_coordinates_1 A B d ≤ (2 * A * m) ^ ContinuousDifferentiability_1.exists_integral_lift_of_integer B := by
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; omega
    · exact h
  have h_loc_16964 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  set V : ℝ := 2 * A * m with h_mem_425
  have hV : 2 ≤ V := by nlinarith
  have hV1 := one_le_of_two_le hV
  have h_loc_752 : A ≤ V := by nlinarith
  have h_subset_68 : (m : ℝ) ≤ V := by nlinarith
  have h1 := EllipticFunctionArithmetic.G.WeierstrassBounds.box_divisibility_bound A (by linarith) B d hd
  have h2 := modular_matrix_size_bound hV hA1 h_loc_752 B
  have hdr : (d : ℝ) ≤ V ^ 2 := by
    have : (d : ℝ) ≤ (m : ℝ) * m := by exact_mod_cast hdm
    nlinarith
  have h3 : (d : ℝ) ^ EllipticFunctionArithmetic.G.WeierstrassBounds.exists_integral_lift_of_integer B ≤ V ^ (2 * EllipticFunctionArithmetic.G.WeierstrassBounds.exists_integral_lift_of_integer B) := by
    calc (d : ℝ) ^ EllipticFunctionArithmetic.G.WeierstrassBounds.exists_integral_lift_of_integer B ≤ (V ^ 2) ^ EllipticFunctionArithmetic.G.WeierstrassBounds.exists_integral_lift_of_integer B :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hdr _
      _ = _ := by rw [← pow_mul]
  refine h1.trans ?_
  refine (mul_le_mul h2 h3 (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by linarith) _)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ hV1 (degree_exponent_le B)

theorem coordinate_height_le_pow {A : ℝ} (hA1 : 1 ≤ A) (B d m : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m) :
    EllipticFunctionArithmetic.G.log_product_ratio_le_matrix_bound A B d 15 ≤ (2 * A * m) ^ ContinuousDifferentiability_1.exists_integral_lift_of_integer B := by
  have h_loc_16964 : (1 : ℝ) ≤ m := by exact_mod_cast hd.trans hdm
  set V : ℝ := 2 * A * m with h_mem_425
  have hV : 2 ≤ V := by nlinarith
  have hV1 := one_le_of_two_le hV
  have h_loc_752 : A ≤ V := by nlinarith
  have h_subset_68 : (m : ℝ) ≤ V := by nlinarith
  have h1 := EllipticFunctionArithmetic.G.WeierstrassBounds.grouped_coefficient_bound A (by linarith) B d hd 15 (by norm_num)
  have h2 := weierstrass_product_bound hV hA1 h_loc_752 B
  have hdr : (d : ℝ) ≤ V := le_trans (by exact_mod_cast hdm) h_subset_68
  have h3 : (d : ℝ) ^ EllipticFunctionArithmetic.G.WeierstrassBounds.exists_integral_lift_of_integer B ≤ V ^ EllipticFunctionArithmetic.G.WeierstrassBounds.exists_integral_lift_of_integer B :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hdr _
  refine h1.trans ?_
  refine (mul_le_mul h2 h3 (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by linarith) _)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ hV1 (height_exponent_le B)

end

end ContinuousDifferentiability_1.bounded_complex_self_relation

namespace ContinuousDifferentiability_1.bounded_complex_self_relation

open EllipticFunctionArithmetic

noncomputable section

theorem weierstrass_quadratic_specialization (hW : ContinuousDifferentiability_1.eventually_zero_of_wronskian_eq_zero) (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B)
    (fixed_subfield : IntermediateField ℚ ℂ) (hF0 : FiniteDimensional ℚ fixed_subfield) (h_lt_532 : ℂ) (b c : ℤ) (h_le_4907 : h_lt_532 ∈ matrix_point_compatibility)
    (hq : h_lt_532 ^ 2 + (b : ℂ) * h_lt_532 + (c : ℂ) = 0) (hj0 : complex_differential_factor h_lt_532 ∈ fixed_subfield)
    (hsq : ∃ r ∈ fixed_subfield, r ^ 2 = ((b ^ 2 - 4 * c : ℤ) : ℂ)) :
    ((|b ^ 2 - 4 * c| : ℤ) : ℝ) ≤
      (8 * (6 * (Module.finrank ℚ fixed_subfield : ℝ)) *
        (residue_matrix_condition_6.is_admissible_complex_vector A B (6 * Module.finrank ℚ fixed_subfield) : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 15) ^ 4 := by
  obtain ⟨r, h_arg_7994, rea_104⟩ := hsq
  have has_matrix_derivative_at_ratio : 1 ≤ Module.finrank ℚ fixed_subfield := Module.finrank_pos
  have h_le_7422 : (1 : ℝ) ≤ (residue_matrix_condition_6.is_admissible_complex_vector A B (6 * Module.finrank ℚ fixed_subfield) : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ residue_matrix_condition_6.is_admissible_complex_vector A B (6 * Module.finrank ℚ fixed_subfield) by
      have := residue_matrix_condition_6.admissible_bound_ge_thousand_twenty_four hA B (show 1 ≤ 6 * Module.finrank ℚ fixed_subfield by omega); omega))
  set K' : ℝ := (residue_matrix_condition_6.is_admissible_complex_vector A B (6 * Module.finrank ℚ fixed_subfield) : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero with hK'
  set d0 : ℝ := (Module.finrank ℚ fixed_subfield : ℝ) with h_loc_17356
  have h_le_3240 : (1 : ℝ) ≤ d0 := by rw [h_loc_17356]; exact_mod_cast has_matrix_derivative_at_ratio
  set Z : ℝ := 8 * (6 * d0) * K' + 15 with int_109
  have hZC : (15 : ℝ) ≤ Z := by nlinarith
  have hy : 0 < h_lt_532.im := h_le_4907
  have h_loc_4533 : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) = 4 * h_lt_532.im ^ 2 := by
    have twisted_real_part_cosine_bound := congrArg Complex.re hq
    have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im hq
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, pow_two,
      Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at
    have hb : (b : ℝ) = -2 * h_lt_532.re := by
      have e : ((b : ℝ) + 2 * h_lt_532.re) * h_lt_532.im = 0 := by linear_combination has_fderiv_at_im_of_has_deriv_at
      rcases mul_eq_zero.mp e with e | e
      · linarith
      · exact absurd e hy.ne'
    have hD : ((b ^ 2 - 4 * c : ℤ) : ℝ) = -4 * h_lt_532.im ^ 2 := by
      push_cast
      rw [hb] at twisted_real_part_cosine_bound ⊢
      linear_combination (-4) * twisted_real_part_cosine_bound
    rw [Int.cast_abs, hD, abs_of_nonpos (by nlinarith)]
    ring
  set X : ℝ := ((|b ^ 2 - 4 * c| : ℤ) : ℝ) with hX
  by_cases hY : (2 : ℝ) ≤ h_lt_532.im
  · have exh_100 := hW.1 h_lt_532 hY
    obtain ⟨d1, N, exists_normalized_moment_derivative, hN1, hNX, h_le_5481, h_mem_2233⟩ :=
      EllipticFunctionArithmetic.G.WeierstrassCoordinates_2.quadratic_root_height_bound A B hA hU fixed_subfield hF0 h_lt_532 b c h_le_4907 hq hj0 r h_arg_7994 rea_104
    have h_loc_16338 : (N : ℝ) ≤ X := by rw [hX]; exact_mod_cast hNX
    have h_loc_15806 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hX1 : 1 ≤ X := le_trans h_loc_15806 h_loc_16338
    have h_le_7632 : (residue_matrix_condition_6.is_admissible_complex_vector A B d1 : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero ≤ K' :=
      pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast EllipticFunctionArithmetic.G.WeierstrassCoordinates_2.admissible_vector_mono (by linarith) B exists_normalized_moment_derivative) _
    have hK0 : (0 : ℝ) ≤ (residue_matrix_condition_6.is_admissible_complex_vector A B d1 : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero := pow_nonneg (Nat.cast_nonneg _) _
    rcases h_mem_2233 with hc1 | nor_101
    · have h1 : (N : ℝ) ≤ (residue_matrix_condition_6.is_admissible_complex_vector A B d1 : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero := by exact_mod_cast hc1
      have h_le_8041 : X ≤ 4 * (N : ℝ) := by rw [hX]; exact_mod_cast              h_le_5481
      have map_zeta_ratio : 1 ≤ Z := by linarith
      have hXZ : X ≤ Z := by nlinarith
      calc X ≤ Z := hXZ
        _ ≤ Z ^ 4 := le_self_pow₀ map_zeta_ratio (by norm_num)
    · have h_le_5243 : Real.log (6 * N) ≤ Real.log (6 * X) :=
        Real.log_le_log (by positivity) (by linarith)
      have hq4 := EllipticFunctionArithmetic.G.weierstrass_evaluation_matrix_condition_holds X hX1
      have h_le_4231 : 0 ≤ (d1 : ℝ) * (residue_matrix_condition_6.is_admissible_complex_vector A B d1 : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero := mul_nonneg (Nat.cast_nonneg _) hK0
      have h_diff_20 : (d1 : ℝ) * (residue_matrix_condition_6.is_admissible_complex_vector A B d1 : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero ≤ 6 * d0 * K' :=
        mul_le_mul (by rw [h_loc_17356]; exact_mod_cast exists_normalized_moment_derivative) h_le_7632 hK0 (by positivity)
      have h2 : (d1 : ℝ) * ((residue_matrix_condition_6.is_admissible_complex_vector A B d1 : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero * Real.log (6 * N)) ≤
          (d1 : ℝ) * (residue_matrix_condition_6.is_admissible_complex_vector A B d1 : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero * (8 * X ^ ((1 : ℝ) / 4)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_trans h_le_5243 hq4) h_le_4231
      have h_loc_10335 : 2 * Real.pi * h_lt_532.im - 10 ≤
          8 * ((d1 : ℝ) * (residue_matrix_condition_6.is_admissible_complex_vector A B d1 : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero) * X ^ ((1 : ℝ) / 4) := by
        have := le_trans (le_trans exh_100 nor_101) h2
        linarith
      have h_loc_3635 : 8 * ((d1 : ℝ) * (residue_matrix_condition_6.is_admissible_complex_vector A B d1 : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero) + 15 ≤ Z := by
        rw [int_109]
        linarith
      exact EllipticFunctionArithmetic.G.WeierstrassCoordinates_2.fourth_power_bound X h_lt_532.im 10 _ Z 15 hy h_loc_4533 hX1 h_le_4231 h_loc_3635 (by norm_num)
        (by norm_num) h_loc_10335
  · push Not at hY
    have h1 : X ≤ (15 : ℝ) ^ 4 := by
      rw [h_loc_4533]
      nlinarith
    calc X ≤ (15 : ℝ) ^ 4 := h1
      _ ≤ Z ^ 4 := pow_le_pow_left₀ (by norm_num) hZC 4

theorem weierstrass_relation_bound (hW : ContinuousDifferentiability_1.eventually_zero_of_wronskian_eq_zero) (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B)
    (F : IntermediateField ℚ ℂ) (hF : FiniteDimensional ℚ F) (x : ℂ) (hx : x ∈ F) (commute_adjoin_of_commute_pow : IsCM_1 x) :
    ContinuousDifferentiability_1.complex_size_condition (EllipticFunctionArithmetic.G.log_product_ratio_le_matrix_bound A B (Module.finrank ℚ F) 15) x ∧
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ EllipticFunctionArithmetic.G.log_product_ratio_le_matrix_bound A B (Module.finrank ℚ F) 15 ∧ complex_polynomial_relation N x x := by
  obtain ⟨τ, a0, exi_122, c0, ha0, tan_101, rfl⟩ := commute_adjoin_of_commute_pow
  obtain ⟨a, b, c, ha, hp, hq⟩ := EllipticFunctionArithmetic.G.WeierstrassCoordinates_2.exists_primitive_quadratic_relation (τ : ℂ) a0 exi_122 c0 ha0 tan_101
  have hτ : (τ : ℂ) ∈ matrix_point_compatibility := τ.im_pos
  have h_loc_3099 : complex_differential_factor (τ : ℂ) ∈ F := by rw [complex_restrict_upper_half_plane]; exact hx
  obtain ⟨F', h_le_4701, h_arg_2353, exists_weighted_homogeneous_monic_relation, hj, r, h_loc_11683, rea_104⟩ :=
    EllipticFunctionArithmetic.G.weierstrass_intermediate_field_principle F hF τ a b c hτ ha hp hq h_loc_3099
  have h_mem_772 : (a : ℂ) * τ ∈ matrix_point_compatibility := by
    show 0 < ((a : ℂ) * τ).im
    have : ((a : ℂ) * (τ : ℂ)).im = (a : ℝ) * (τ : ℂ).im := by simp
    rw [this]
    exact mul_pos (by exact_mod_cast ha) τ.im_pos
  have hq' : ((a : ℂ) * τ) ^ 2 + (b : ℂ) * ((a : ℂ) * τ) + ((a * c : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (a : ℂ) * hq
  have hD : b ^ 2 - 4 * (a * c) = b ^ 2 - 4 * a * c := by ring
  have hsq : ∃ r ∈ F', r ^ 2 = ((b ^ 2 - 4 * (a * c) : ℤ) : ℂ) := ⟨r, h_loc_11683, by rw [rea_104, hD]⟩
  have noe_100 := weierstrass_quadratic_specialization hW A B hA hU F' h_arg_2353 ((a : ℂ) * τ) b (a * c) h_mem_772 hq' hj hsq
  rw [hD] at noe_100
  have hbd' : ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) ≤ EllipticFunctionArithmetic.G.log_product_ratio_le_matrix_bound A B (Module.finrank ℚ F) 15 :=
    le_trans noe_100 (EllipticFunctionArithmetic.G.WeierstrassCoordinates_2.discriminant_error_absorption (by linarith) B exists_weighted_homogeneous_monic_relation (by norm_num))
  refine ⟨⟨τ, a, b, c, ha.ne', hq, rfl, hbd'⟩, ?_⟩
  set κ : ℤ := (3 - b) / 2 with hκ
  have hκ' : 2 * κ + b = 2 ∨ 2 * κ + b = 3 := by omega
  obtain ⟨hM, hP, hlo, hhi⟩ := EllipticFunctionArithmetic.J.polynomial_matrix_condition_holds_2.2.2.2.1 τ a b c κ hτ ha.ne' hq hp hκ'
  have hrel := EllipticFunctionArithmetic.J.polynomial_matrix_condition_holds_2.2.1.1 (EllipticFunctionArithmetic.J.binary_integral_matrix a b c κ) τ τ hτ hM
  rw [EllipticFunctionArithmetic.J.ModularLinearIndependence.gram_factor_eq_one hP] at hrel
  simp only [Nat.cast_one, one_pow, Int.ediv_one] at hrel
  rw [complex_restrict_upper_half_plane] at hrel
  set g := (EllipticFunctionArithmetic.J.binary_integral_matrix a b c κ).det with hg
  have h2 : (2 : ℝ) ≤ (g : ℝ) := le_trans (le_max_left _ _) hlo
  have h2' : 2 ≤ g := by exact_mod_cast h2
  refine ⟨g.toNat, by omega, ?_, hrel⟩
  have h_loc_11898 : ((g.toNat : ℕ) : ℝ) = (g : ℝ) := by
    have : ((g.toNat : ℕ) : ℤ) = g := Int.toNat_of_nonneg (by omega)
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
  rw [h_loc_11898]
  have h_loc_4268 : (g : ℝ) ≤ ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) := by exact_mod_cast hhi
  exact le_trans h_loc_4268 hbd'

end

end ContinuousDifferentiability_1.bounded_complex_self_relation

namespace ContinuousDifferentiability_1.bounded_complex_self_relation

noncomputable section

theorem complex_size_condition_mono {X Y : ℝ} {x : ℂ} (h : ContinuousDifferentiability_1.complex_size_condition X x) (hXY : X ≤ Y) : ContinuousDifferentiability_1.complex_size_condition Y x := by
  obtain ⟨τ, a, b, c, ha, hq, hx, hb⟩ := h
  exact ⟨τ, a, b, c, ha, hq, hx, hb.trans hXY⟩

open Polynomial IntermediateField EllipticFunctionArithmetic EllipticFunctionArithmetic.C in
theorem algebraic_pair_minpoly_bound (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B) (r : ℕ) (t : Fin r → ℂ)
    (ht : AlgebraicIndependent ℚ t) (m : ℕ) (x y : ℂ) (N : ℕ) (hxa : IsAlgebraic (NoetherianSetSystem t) x)
    (hya : IsAlgebraic (NoetherianSetSystem t) y) (hdx : (minpoly (NoetherianSetSystem t) x).natDegree ≤ m)
    (hdy : (minpoly (NoetherianSetSystem t) y).natDegree ≤ m) (h_loc_16230 : ¬ IsCM_1 x) (orbit_height : complex_polynomial_relation N x y) :
    (N : ℝ) ≤ (2 * A * m) ^ ContinuousDifferentiability_1.exists_integral_lift_of_integer B := by
  classical
  have weight_le : pair_indexed_matrix := pair_matrix_of_galois_coordinate EllipticFunctionArithmetic.G.galois_coordinate_integrality
  have matrix_geometry_identity : vanishing_of_many_curve_points_2 := vanishing_of_many_curve_points
  have submodule_geometry_eq : exists_small_kernel_vector_3 := exists_small_kernel_vector
  have hne_106 : period_function_space := elliptic_period_function_space_1
  have h_loc_8091 : EllipticFunctionArithmetic.G.intermediate_field_bound_predicate := EllipticFunctionArithmetic.G.intermediate_field_linear_bound
  have h_loc_9880 : EllipticFunctionArithmetic.J.polynomial_matrix_condition_4 := EllipticFunctionArithmetic.J.polynomial_matrix_of_modular_independence
  have hfin := weight_le A B hA hU m
  let b : Polynomial ℚ := ∏ c' ∈ hfin.toFinset, minpoly ℚ c'
  have hbx : aeval x b ≠ 0 := by
    simp only [b, map_prod]
    rw [Finset.prod_ne_zero_iff]
    intro c' hc' h0
    rw [Set.Finite.mem_toFinset] at hc'
    exact h_loc_16230 (IntegralAdjunction.cm_of_minpoly_root hne_106 h_loc_8091 h_loc_9880 c' x hc'.1 (IntegralAdjunction.integral_of_mem_algebraic_closure c' hc'.2.1) h0)
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact absurd orbit_height (not_complex_relation_zero _ _)
    · exact h0
  obtain ⟨q, Ψ, hΨ⟩ := matrix_geometry_identity N hN
  have hxy := (hΨ x y).1 orbit_height
  obtain ⟨a, x', y', h_loc_9997, h_mem_663, h_mem_548, hP⟩ := submodule_geometry_eq r t ht m x y hxa hya hdx hdy b hbx
  have h_loc_19431 : complex_polynomial_relation N (x' : ℂ) (y' : ℂ) := by
    refine (hΨ (x' : ℂ) (y' : ℂ)).2 fun j => ?_
    have h1 := hP (IntegralAdjunction.lift_bivariate_polynomial_1 (Ψ j)) (by
      rw [IntegralAdjunction.eval_complexified_bivariate_polynomial]
      simpa using hxy j)
    rw [IntegralAdjunction.eval_complexified_bivariate_polynomial] at h1
    simpa using h1
  have h_loc_10350 : ¬ IsCM_1 (x' : ℂ) := by
    intro commute_adjoin_of_commute_pow
    apply h_loc_9997
    simp only [b, map_prod]
    refine Finset.prod_eq_zero (i := (x' : ℂ)) ?_ (minpoly.aeval ℚ (x' : ℂ))
    rw [Set.Finite.mem_toFinset]
    exact ⟨commute_adjoin_of_commute_pow, x'.2, h_mem_663⟩
  have hix := IntegralAdjunction.integral_of_mem_algebraic_closure (x' : ℂ) x'.2
  have h_lt_331 := IntegralAdjunction.integral_of_mem_algebraic_closure (y' : ℂ) y'.2
  have : FiniteDimensional ℚ ℚ⟮(x' : ℂ)⟯ := adjoin.finiteDimensional hix
  have : FiniteDimensional ℚ ℚ⟮(y' : ℂ)⟯ := adjoin.finiteDimensional h_lt_331
  have hfd : FiniteDimensional ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := inferInstance
  have hbound := EllipticFunctionArithmetic.G.complex_block_assembly_1 A B hA hU (ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) hfd (x' : ℂ) (y' : ℂ) N
      ((le_sup_left : ℚ⟮(x' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (x' : ℂ)))
      ((le_sup_right : ℚ⟮(y' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (y' : ℂ))) h_loc_10350 h_loc_19431
  have hfr : Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) ≤ m * m := by
    refine (finrank_sup_le _ _).trans ?_
    rw [adjoin.finrank hix, adjoin.finrank h_lt_331]
    exact Nat.mul_le_mul h_mem_663 h_mem_548
  have hpos : 0 < Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := Module.finrank_pos
  exact hbound.trans (coordinate_degree_le_pow hA B _ m hpos hfr)

open Polynomial IntermediateField EllipticFunctionArithmetic EllipticFunctionArithmetic.C in
theorem smooth_mollifier_commutator_deriv_bound (hW : ContinuousDifferentiability_1.eventually_zero_of_wronskian_eq_zero) (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B) (r : ℕ)
    (t : Fin r → ℂ) (ht : AlgebraicIndependent ℚ t) (m : ℕ) (x : ℂ)
    (hdx : (minpoly (NoetherianSetSystem t) x).natDegree ≤ m) (commute_adjoin_of_commute_pow : IsCM_1 x) :
    ContinuousDifferentiability_1.complex_size_condition ((2 * A * m) ^ ContinuousDifferentiability_1.exists_integral_lift_of_integer B) x ∧
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ (2 * A * m) ^ ContinuousDifferentiability_1.exists_integral_lift_of_integer B ∧ complex_polynomial_relation N x x := by
  obtain ⟨is_compatible_lie_extension, lie_103, hm0⟩ := (EllipticFunctionArithmetic.J.polynomial_matrix_of_modular_independence x).1 commute_adjoin_of_commute_pow
  have h_mem_2485 : x ∈ algebraicClosure ℚ ℂ := elliptic_function_field_property is_compatible_lie_extension lie_103 x hm0
  have hdi_100 := minpoly_condition_of_small_kernel exists_small_kernel_vector r t ht m x h_mem_2485 hdx
  have hix := IntegralAdjunction.integral_of_mem_algebraic_closure x h_mem_2485
  have hfd : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hix
  obtain ⟨hC, N, hN2, h_le_2509, hmN⟩ := weierstrass_relation_bound hW A B hA hU ℚ⟮x⟯ hfd x (mem_adjoin_simple_self ℚ x) commute_adjoin_of_commute_pow
  have exists_normalized_moment_derivative : 1 ≤ (minpoly ℚ x).natDegree := minpoly.natDegree_pos hix
  have hX := coordinate_height_le_pow hA B (Module.finrank ℚ ℚ⟮x⟯) m (by rw [adjoin.finrank hix]; exact exists_normalized_moment_derivative)
    (by rw [adjoin.finrank hix]; exact hdi_100)
  exact ⟨complex_size_condition_mono hC hX, N, hN2, h_le_2509.trans hX, hmN⟩

end

end ContinuousDifferentiability_1.bounded_complex_self_relation

namespace ContinuousDifferentiability_1

theorem derivative_condition_of_wronskian (hW : eventually_zero_of_wronskian_eq_zero) : bounded_complex_self_relation := by
  intro A B hA hU r t ht m
  refine ⟨fun x y N hxa hya hdx hdy h_loc_16230 orbit_height =>
    ContinuousDifferentiability_1.bounded_complex_self_relation.algebraic_pair_minpoly_bound A B hA hU r t ht m x y N hxa hya hdx hdy h_loc_16230 orbit_height, ?_⟩
  intro x _ hdx commute_adjoin_of_commute_pow
  exact ContinuousDifferentiability_1.bounded_complex_self_relation.smooth_mollifier_commutator_deriv_bound hW A B hA hU r t ht m x hdx commute_adjoin_of_commute_pow

end ContinuousDifferentiability_1
