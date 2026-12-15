module
public import P.IndexedCoefficients_M50044

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

theorem intermediate_field_bound_of_field_bound {A : ℕ → ℕ → ℕ → ℕ} (hL : abc_bound_condition_1 A) (hP : number_field_polynomial_condition_219) (hS : polynomial_height_estimate_4)
    (hM : univariate_height_condition) (hR : polynomial_degree_estimate_18) (hH : uniform_polynomial_bound_3) (h_loc_3615 : number_field_polynomial_property_14) (hB : form_and_integer_vector_height_bounds) :
    abc_radical_bound_condition (successor_index_growth_bound A) := by
  intro k d t F _ _ hd σ α P hP0 exists_weighted_homogeneous_monic_relation β hβ eva_108
  obtain ⟨hM1, h_loc_16179⟩ := hM k P hP0 exists_weighted_homogeneous_monic_relation
  set M := (P.map (Int.castRingHom ℂ)).mahlerMeasure with h_arg_5284
  have h_lt_1269 : 0 < M := by linarith
  obtain ⟨hα0, h_le_594⟩ := hB.1 F 1 ![α]
  set hh := field_tuple_height ![α] with h_arg_10915
  have h_le_3732 : 1 ≤ hh := by linarith
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have he1 : 1 / ((t : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith
  have h_ne_zero_861 : (0 : ℝ) ≤ A (k + 1) d t := Nat.cast_nonneg _
  have hcast : (successor_index_growth_bound A k d t : ℝ) = (A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1 := by
    simp only [successor_index_growth_bound]; push_cast; ring
  rw [hcast]
  have h_loc_5194 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h_le_4425 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_loc_10617 : M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) ≤ M ^ (-(k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  by_cases hPa : Polynomial.aeval (σ α) P = 0
  · have hsep := h_loc_3615 k P hP0 exists_weighted_homogeneous_monic_relation (σ α) β hPa hβ (Ne.symm eva_108)
    refine le_trans ?_ hsep
    apply mul_le_mul _ h_loc_10617 (by positivity) (by positivity)
    apply Real.exp_le_exp.mpr
    have : (k : ℝ) * (k + 2) ≤ ((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh := by
      have h1 : (k : ℝ) * (k + 2) ≤ (A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1 := by
        have : (0 : ℝ) ≤ (A (k + 1) d t : ℝ) * (k + 1) + k * d := by positivity
        nlinarith
      have h2 : (0 : ℝ) ≤ (A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1 := by positivity
      nlinarith
    linarith
  have hsum := hS F σ k α P exists_weighted_homogeneous_monic_relation
  have h_ne_zero_207 : ∑ j, σ (power_vector k α j) * (indexed_coefficients k P j : ℂ) ≠ 0 := hsum ▸ hPa
  have coefficient_linear_map_3 := hL (k + 1) d t F hd σ (power_vector k α) (indexed_coefficients k P) h_ne_zero_207
  rw [← hsum] at coefficient_linear_map_3
  have scaled_root_bound := hR k P exists_weighted_homogeneous_monic_relation (σ α) β hβ
  have h_le_1258 : indexed_coefficients k P ≠ 0 := by
    intro h; apply h_ne_zero_207; simp [h]
  have hs1 : 1 ≤ integer_vector_height (indexed_coefficients k P) := hB.2 _ _ h_le_1258
  obtain ⟨hp0, hph⟩ := hB.1 F (k + 1) (power_vector k α)
  have ten_101 := hP F k α
  have h_loc_4681 : field_tuple_height (power_vector k α) ≤ ((k : ℝ) + 1) * hh := by
    have e1 : field_tuple_height (power_vector k α) = hh + (formHeight_1 (power_vector k α) - formHeight_1 ![α]) := by
      simp only [h_arg_10915, field_tuple_height]; ring
    rw [e1]
    have : (k : ℝ) * formHeight_1 ![α] ≤ k * hh := mul_le_mul_of_nonneg_left (by linarith) matrix_comparison_of_local_data
    nlinarith
  have h_loc_2879 := hH F σ α
  rw [hd] at h_loc_2879
  set finite_place_sum := max 1 ‖σ α‖ with hHs
  have h_le_8636 : 1 ≤ finite_place_sum := le_max_left _ _
  set E : ℝ := ((k + 1 : ℕ) : ℝ) - 1 + 1 / ((t : ℝ) + 1) with hE
  have h_loc_8860 : E = (k : ℝ) + 1 / ((t : ℝ) + 1) := by rw [hE]; push_cast; ring
  have h_loc_1940 : 0 ≤ E := by rw [h_loc_8860]; positivity
  have hsup : (2 ^ k * M) ^ (-E) ≤ integer_vector_height (indexed_coefficients k P) ^ (-E) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) h_loc_16179 (by linarith)
  have h_loc_4741 : (0 : ℝ) < 2 ^ k := by positivity
  have hsplit : (2 ^ k * M) ^ (-E) = Real.exp (-(k * Real.log 2 * E)) * M ^ (-E) := by
    rw [Real.mul_rpow h_loc_4741.le h_lt_1269.le, Real.rpow_def_of_pos h_loc_4741, Real.log_pow]; ring_nf
  have hY : 0 < 2 ^ k * finite_place_sum ^ k * M := by positivity
  have key : Real.exp (-((A (k + 1) d t : ℝ) * field_tuple_height (power_vector k α))) * (Real.exp (-(k * Real.log 2 * E)) * M ^ (-E))
      ≤ ‖σ α - β‖ * (2 ^ k * finite_place_sum ^ k * M) := by
    calc _ = Real.exp (-((A (k + 1) d t : ℝ) * field_tuple_height (power_vector k α))) * (2 ^ k * M) ^ (-E) := by rw [hsplit]
      _ ≤ Real.exp (-((A (k + 1) d t : ℝ) * field_tuple_height (power_vector k α))) * integer_vector_height (indexed_coefficients k P) ^ (-E) :=
          mul_le_mul_of_nonneg_left hsup (by positivity)
      _ ≤ ‖Polynomial.aeval (σ α) P‖ := coefficient_linear_map_3
      _ ≤ ‖σ α - β‖ * 2 ^ k * finite_place_sum ^ k * M := scaled_root_bound
      _ = ‖σ α - β‖ * (2 ^ k * finite_place_sum ^ k * M) := by ring
  have h_loc_10984 : M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M = M ^ (-E) := by
    rw [h_loc_8860]
    conv_lhs => rw [show M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M =
      M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add h_lt_1269]; ring_nf
  have h_loc_2998 : finite_place_sum ^ k ≤ Real.exp ((k : ℝ) * (d * formHeight_1 ![α])) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by linarith) h_loc_2879 k
  have h_loc_21199 : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
    rw [← Real.exp_log h_loc_4741, Real.log_pow]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
      (2 ^ k * finite_place_sum ^ k) ≤
      Real.exp (-((A (k + 1) d t : ℝ) * field_tuple_height (power_vector k α))) * Real.exp (-(k * Real.log 2 * E)) := by
    calc _ ≤ Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
          (Real.exp (k * Real.log 2) * Real.exp ((k : ℝ) * (d * formHeight_1 ![α]))) := by
          rw [h_loc_21199]; gcongr
      _ = Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh) +
            (k * Real.log 2 + (k : ℝ) * (d * formHeight_1 ![α]))) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-((A (k + 1) d t : ℝ) * field_tuple_height (power_vector k α)) + -(k * Real.log 2 * E)) := by
          apply Real.exp_le_exp.mpr
          have h1 : (A (k + 1) d t : ℝ) * field_tuple_height (power_vector k α) ≤ (A (k + 1) d t : ℝ) * ((k + 1) * hh) :=
            mul_le_mul_of_nonneg_left h_loc_4681 h_ne_zero_861
          have h2 : (k : ℝ) * Real.log 2 * E ≤ k * 1 * (k + 1) := by
            rw [h_loc_8860]
            have ha : (k : ℝ) * Real.log 2 ≤ k * 1 := mul_le_mul_of_nonneg_left h_loc_5194 matrix_comparison_of_local_data
            have hb : (k : ℝ) + 1 / ((t : ℝ) + 1) ≤ k + 1 := by linarith
            exact mul_le_mul ha hb (by positivity) (by positivity)
          have h3 : (k : ℝ) * (d * formHeight_1 ![α]) ≤ k * d * hh := by
            have hc : (d : ℝ) * formHeight_1 ![α] ≤ d * hh := mul_le_mul_of_nonneg_left (by linarith) has_matrix_derivative_at_ratio
            have := mul_le_mul_of_nonneg_left hc matrix_comparison_of_local_data
            linarith
          have h4 : (k : ℝ) * Real.log 2 ≤ k := mul_le_of_le_one_right matrix_comparison_of_local_data h_loc_5194
          have h5 : (2 * (k : ℝ) * (k + 2) + 1) ≤ (2 * (k : ℝ) * (k + 2) + 1) * hh :=
            le_mul_of_one_le_right (by positivity) h_le_3732
          have abv_100 : (k : ℝ) * 1 * (k + 1) + k ≤ 2 * k * (k + 2) + 1 := by
            have := sq_nonneg ((k : ℝ) + 1)
            linarith only [this]
          linarith only [h1, h2, h3, h4, h5, abv_100]
      _ = Real.exp (-((A (k + 1) d t : ℝ) * field_tuple_height (power_vector k α))) * Real.exp (-(k * Real.log 2 * E)) := by
          rw [← Real.exp_add]
  have hfin : Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
      M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * (2 ^ k * finite_place_sum ^ k * M) ≤ ‖σ α - β‖ * (2 ^ k * finite_place_sum ^ k * M) := by
    calc _ = (Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
          (2 ^ k * finite_place_sum ^ k)) * (M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M) := by ring
      _ ≤ (Real.exp (-((A (k + 1) d t : ℝ) * field_tuple_height (power_vector k α))) * Real.exp (-(k * Real.log 2 * E))) *
          M ^ (-E) := by rw [h_loc_10984]; exact mul_le_mul_of_nonneg_right parabolic_lie_automorphism_exp_of_nilpotent_ad (by positivity)
      _ = Real.exp (-((A (k + 1) d t : ℝ) * field_tuple_height (power_vector k α))) * (Real.exp (-(k * Real.log 2 * E)) * M ^ (-E)) := by
          ring
      _ ≤ ‖σ α - β‖ * (2 ^ k * finite_place_sum ^ k * M) := key
  exact le_of_mul_le_mul_right hfin hY

end w_arith.Roth_1.Subspace_1
