module
public import P.DedekindIdealOfUniformBounds_M20550
public import P.LogHeightNatCastLeFinrankMulLog_M52724

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points.ExplicitInequalities_1

open w_arith.uniform_boundedness_of_preperiodic_points w_arith.uniform_boundedness_of_preperiodic_points.determinant_congruence NumberField Height Real Module

namespace number_field_bound_of_power_basis_discriminant

theorem degree_log_estimate (d J : ℝ) (hd : 1 ≤ d) (blo_104 : 0 ≤ J) :
    2 * (d - 1) * (d + 1) * (d ^ 2 + d ^ 4 + d) * J + d ^ 2 * log 2 * J ≤
      (2 * d ^ 2 * (d ^ 4 + d ^ 2 + d) + d ^ 2) * J := by
  have hX : 0 ≤ (d ^ 2 + d ^ 4 + d) * J := mul_nonneg (by positivity) blo_104
  have h_loc_5194 : log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h1 : 2 * (d - 1) * (d + 1) * ((d ^ 2 + d ^ 4 + d) * J) ≤ 2 * d ^ 2 * ((d ^ 2 + d ^ 4 + d) * J) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hX
  have h2 : d ^ 2 * J * log 2 ≤ d ^ 2 * J * 1 :=
    mul_le_mul_of_nonneg_left h_loc_5194 (mul_nonneg (by positivity) blo_104)
  nlinarith

end number_field_bound_of_power_basis_discriminant

open number_field_bound_of_power_basis_discriminant in
theorem primitive_recursive_bound_5 : number_field_bound_of_power_basis_discriminant := by
  intro hFG h_loc_13446 hDL h_loc_19178 d F _ _ hd S J blo_104 hS hgen
  obtain ⟨T, hTS, hTcard, h_arg_9139⟩ := hFG F S hgen
  obtain ⟨c, hc, h_loc_10461⟩ := h_loc_13446 F T h_arg_9139
  obtain ⟨n, hn, hnle, h_loc_15297⟩ := exists_nat_le_mulHeight₁ (∑ t ∈ T, (c t : F) * t)
  have hθ := log_height_integer_sum F T c J blo_104 (fun t ht => hS t (hTS ht)) hc hTcard
  have hα := log_height_nat_mul F _ n hn hnle
  have h1 := hDL F _ h_loc_15297 (adjoin_nat_mul_eq_top F _ n hn h_loc_10461)
  have h2 := h_loc_19178 F ((n : F) * ∑ t ∈ T, (c t : F) * t)
  have hdisc : 0 < |(discr F : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero F))
  have exh_100 := (log_le_log hdisc h1).trans h2
  subst hd
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_loc_16021 : (0 : ℝ) ≤ J := zero_le_one.trans blo_104
  have hA : 2 * ((finrank ℚ F : ℝ) - 1) * logHeight₁ ((n : F) * ∑ t ∈ T, (c t : F) * t) ≤
      2 * ((finrank ℚ F : ℝ) - 1) * ((finrank ℚ F : ℝ) + 1) *
        ((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) * J := by
    have h3 : 0 ≤ 2 * ((finrank ℚ F : ℝ) - 1) := by linarith
    calc _ ≤ 2 * ((finrank ℚ F : ℝ) - 1) * (((finrank ℚ F : ℝ) + 1) *
          logHeight₁ (∑ t ∈ T, (c t : F) * t)) := mul_le_mul_of_nonneg_left hα h3
      _ ≤ 2 * ((finrank ℚ F : ℝ) - 1) * (((finrank ℚ F : ℝ) + 1) *
          (((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) * J)) := by gcongr
      _ = _ := by ring
  have hB : (finrank ℚ F : ℝ) ^ 2 * log 2 ≤ (finrank ℚ F : ℝ) ^ 2 * log 2 * J :=
    le_mul_of_one_le_right (by positivity) blo_104
  have hC := degree_log_estimate (finrank ℚ F : ℝ) J exists_normalized_moment_derivative h_loc_16021
  have hD : ((primitive_recursive_degree_bound (finrank ℚ F) : ℕ) : ℝ) =
      2 * (finrank ℚ F : ℝ) ^ 2 * ((finrank ℚ F : ℝ) ^ 4 + (finrank ℚ F : ℝ) ^ 2 + finrank ℚ F) +
        (finrank ℚ F : ℝ) ^ 2 := by
    unfold primitive_recursive_degree_bound; push_cast; ring
  rw [hD]
  linarith

end w_arith.uniform_boundedness_of_preperiodic_points.ExplicitInequalities_1
