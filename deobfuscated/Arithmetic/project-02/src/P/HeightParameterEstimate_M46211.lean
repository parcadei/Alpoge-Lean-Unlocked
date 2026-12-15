import P.ModelLiftingPrinciples_M90662

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Curves_1

open NumberField Height Module Polynomial
open DenseRationalPlaceSystem
open w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

namespace number_field_polynomial_condition_verified

theorem height_parameter_estimate_1 {x y S B₀ c e μ t : ℝ} (ht : 0 < t) (mem_base_of_mem_dvr_localizations : t ≤ 1) (hc : c = 1 - t)
    (he : e = μ * t / 4) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hy : 0 ≤ y) (hS : 0 ≤ S)
    (hx : x ≤ (1 + e) * (S + y) + B₀) (hyx : y ≤ c * x) :
    x - y ≤ (1 + 7 * μ / 12) * S + 2 * |B₀| := by
  have hc0 : 0 ≤ c := by linarith
  have hc1 : c ≤ 1 := by linarith
  have hB : B₀ ≤ |B₀| := le_abs_self B₀
  have hB0 : 0 ≤ |B₀| := abs_nonneg B₀
  have h1 : c * x ≤ c * ((1 + e) * (S + y) + B₀) := mul_le_mul_of_nonneg_left hx hc0
  have h2 : c * (1 + e) ≤ 1 - 3 * t / 4 := by
    rw [hc, he]; nlinarith [mul_pos hμ0 ht, mul_nonneg (mul_nonneg hμ0.le ht.le) ht.le]
  have h3 : c * B₀ ≤ |B₀| := by
    calc c * B₀ ≤ c * |B₀| := mul_le_mul_of_nonneg_left hB hc0
      _ ≤ 1 * |B₀| := mul_le_mul_of_nonneg_right hc1 hB0
      _ = |B₀| := one_mul _
  have h_loc_1176 : 0 ≤ S + y := by linarith
  have h4 : c * (1 + e) * (S + y) ≤ (1 - 3 * t / 4) * (S + y) :=
    mul_le_mul_of_nonneg_right h2 h_loc_1176
  have h5 : y ≤ (1 - 3 * t / 4) * (S + y) + |B₀| := by nlinarith
  have abv_100 : 3 * t / 4 * y ≤ S + |B₀| := by nlinarith [mul_nonneg ht.le hS]
  have h7 : e * y ≤ μ / 3 * (S + |B₀|) := by
    have : e * y = μ / 3 * (3 * t / 4 * y) := by rw [he]; ring
    rw [this]; exact mul_le_mul_of_nonneg_left abv_100 (by linarith)
  have h_loc_9582 : e ≤ μ / 4 := by rw [he]; nlinarith
  have h_loc_102 : e * S ≤ μ / 4 * S := mul_le_mul_of_nonneg_right h_loc_9582 hS
  have hlo_156 : μ / 3 * |B₀| ≤ |B₀| := by nlinarith
  nlinarith

end number_field_polynomial_condition_verified

theorem number_field_polynomial_condition_verified : number_field_polynomial_condition_30 := by
  intro h_loc_16543 hCB intermediate_field_matrix_2 hDiv d m r h_le_3771 hdm ε hε
  have hlo_173 : 3 ≤ d := by
    by_contra h
    have h' : d - 2 = 0 := by omega
    rw [h'] at hdm
    simp at hdm
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hdm
    · exact h
  have has_deriv_at_linear_mul_difference : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hlo_173
    linarith
  have h_loc_23855 : (0 : ℝ) < m := by exact_mod_cast hm
  have hlt : (d : ℝ) < m * ((d : ℝ) - 2) := by
    have h := (Nat.cast_lt (α := ℝ)).mpr hdm
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ d)] at h
    simpa using h
  set c : ℝ := (d : ℝ) / (m * ((d : ℝ) - 2)) with h_arg_3144
  have hc1 : c < 1 := by rw [h_arg_3144, div_lt_one (by positivity)]; exact hlt
  have hc0 : 0 ≤ c := by positivity
  set t : ℝ := 1 - c with h_arg_6956
  have ht : 0 < t := by linarith
  have mem_base_of_mem_dvr_localizations : t ≤ 1 := by linarith
  set μ : ℝ := min ε 1 with h_arg_5160
  have hμ0 : 0 < μ := lt_min hε one_pos
  have hμ1 : μ ≤ 1 := min_le_right _ _
  have h_le_7085 : μ ≤ ε := min_le_left _ _
  set e : ℝ := μ * t / 4 with h_arg_13085
  have he : 0 < e := by positivity
  obtain ⟨B₀, hB₀⟩ := hDiv d r e he
  refine ⟨2 * |B₀|, ?_⟩
  intro F E _ _ _ _ _ hr f α hinj is_unit_of_matrix_base_change
  have hD := hB₀ F E hr f α hinj is_unit_of_matrix_base_change
  have hL := intermediate_field_matrix_2 F E d m f α hlo_173 h_le_3771 hinj is_unit_of_matrix_base_change
  obtain ⟨hiso, -, hk⟩ := hCB E d α hlo_173 hinj
  have matrix_comparison_of_local_data : 0 ≤ submodule_le_of_prime_scale α := finsum_nonneg fun w => Real.log_nonneg (hiso w)
  have hQ := (h_loc_16543.1 F {w | ¬finite_place_polynomial_condition m f w} {w | ¬finite_place_polynomial_condition m f w}).1
  have h_le_7493 : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  have hB0 : 0 ≤ |B₀| := abs_nonneg B₀
  rcases (Nat.cast_nonneg (finrank F E) : (0 : ℝ) ≤ _).eq_or_lt with hn | hn
  · rw [← hn, div_zero]
    have : 0 ≤ (1 + ε) *
        (finite_place_set_weight {w | ¬finite_place_polynomial_condition m f w} + Real.log |(NumberField.discr F : ℝ)|) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · set n : ℝ := (finrank F E : ℝ) with h_arg_13580
    set S : ℝ := finite_place_set_weight {w | ¬finite_place_polynomial_condition m f w} + Real.log |(NumberField.discr F : ℝ)|
      with h_arg_6805
    have hS : 0 ≤ S := by linarith
    have hy : 0 ≤ submodule_le_of_prime_scale α / m / n := by positivity
    have hx : vector_height α / n ≤ (1 + e) * (S + submodule_le_of_prime_scale α / m / n) + B₀ := by
      have : finite_place_set_weight {w | ¬iterated_derivative_bound f w} + Real.log |(NumberField.discr F : ℝ)| ≤
          S + submodule_le_of_prime_scale α / m / n := by rw [h_arg_6805]; linarith
      have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 1 + e)
      linarith
    have hyx : submodule_le_of_prime_scale α / m / n ≤ c * (vector_height α / n) := by
      have h1 : submodule_le_of_prime_scale α ≤ d * vector_height α / ((d : ℝ) - 2) := by
        rw [le_div_iff₀ has_deriv_at_linear_mul_difference]; linarith
      have h2 : submodule_le_of_prime_scale α / m / n ≤ d * vector_height α / ((d : ℝ) - 2) / m / n :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1 h_loc_23855.le) hn.le
      calc submodule_le_of_prime_scale α / m / n ≤ d * vector_height α / ((d : ℝ) - 2) / m / n := h2
        _ = c * (vector_height α / n) := by
          rw [h_arg_3144]; field_simp
    have key := number_field_polynomial_condition_verified.height_parameter_estimate_1 ht mem_base_of_mem_dvr_localizations (by rw [h_arg_6956]; ring) h_arg_13085 hμ0 hμ1 hy hS
      hx hyx
    have hfin : (1 + 7 * μ / 12) * S ≤ (1 + ε) * S :=
      mul_le_mul_of_nonneg_right (by linarith) hS
    rw [sub_div]
    linarith

end w_arith.PolynomialLinearAlgebra_1.Curves_1
