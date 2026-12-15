module
public import P.NumberFieldSpecializationCondition_M13085

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.cone_tangent_specialization_condition
open w_arith.V.EffectiveForm_1

private theorem shifted_power_bounds {s : ℝ} (hs : 0 ≤ s) : s + 1 ≤ (s + 1) ^ 2 ∧ 1 ≤ (s + 1) ^ 3 ∧ s + 1 ≤ (s + 1) ^ 3 ∧
    s ^ 2 ≤ (s + 1) ^ 3 ∧ s ^ 3 ≤ (s + 1) ^ 3 := by
  have h1 : 1 ≤ s + 1 := by linarith
  have h2 : s ^ 2 ≤ (s + 1) ^ 2 := pow_le_pow_left₀ hs (by linarith) 2
  have h3 : (s + 1) ^ 2 ≤ (s + 1) ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
  exact ⟨le_self_pow₀ h1 (by norm_num), one_le_pow₀ h1, le_self_pow₀ h1 (by norm_num), h2.trans h3,
    pow_le_pow_left₀ hs (by linarith) 3⟩

private theorem quadratic_and_cubic_bounds {g k s : ℝ} (hk : 0 ≤ k) (h_lt_130 : k ≤ g) (hgs : g ≤ s) :
    g * k ≤ (s + 1) ^ 2 ∧ g * s ≤ (s + 1) ^ 2 ∧ g ≤ (s + 1) ^ 2 ∧ g * (1 + g - k) ≤ (g + 1) ^ 2 ∧
      g ≤ (g + 1) ^ 2 ∧ g + 2 ≤ 2 * (g + 1) ^ 2 ∧ g * s ^ 2 ≤ s ^ 3 := by
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

set_option maxHeartbeats 1600000 in
public theorem number_field_polynomial_condition_7 : twice_x_le_transcendence_data_bound := by
  intro s extend_matrix_subspace g n k k₁ m c e d' X BoundedTranscendenceData h_arg_9959 hπ hG hD hW h_lt_130 hgs hns hsK hc he hd hX h_loc_19869 h1 h2 h3 h4 h5 abv_100
  have h_loc_811 : (k : ℝ) ≤ g := by exact_mod_cast h_lt_130
  have hgs' : (g : ℝ) ≤ s := by exact_mod_cast hgs
  have h_loc_21802 : (n : ℝ) ≤ s := by exact_mod_cast hns
  have h_loc_12440 : 8 * ((s : ℝ) + 1) ^ 3 ≤ extend_matrix_subspace := by exact_mod_cast hsK
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  set ε : ℝ := 1 / (height_margin_inequality g n + 1 : ℝ) with hε
  set u : ℝ := 1 / (n + 1 : ℝ) with hu
  have hε0 : 0 < ε := by positivity
  have hu0 : 0 < u := by positivity
  set δ : ℝ := 1 / (extend_matrix_subspace + 1 : ℝ) with hδ
  have prime_bound_le : 0 < δ := by positivity
  obtain ⟨hgk, h_arg_2982, hg2, hgg, hgg', h_arg_4919, polynomial_matrix_data_1⟩ := quadratic_and_cubic_bounds matrix_comparison_of_local_data h_loc_811 hgs'
  obtain ⟨hsq, ideal_polynomial_data, hlo_149, blm_100, def_100⟩ := shifted_power_bounds (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
  have h_loc_14761 : ε * (100 * (g + 1) ^ 2 * (n + 1) + 1) = 1 := by
    rw [hε]; unfold height_margin_inequality; push_cast; field_simp
  have h_loc_18390 : δ * (extend_matrix_subspace + 1) = 1 := by rw [hδ]; field_simp
  have hum : u * (n + 1) = 1 := by rw [hu]; field_simp
  have h2' : hD + (g - k) * hW ≤ hπ + (g - k) * (k₁ + 1) * (e * X) + (hπ + e * X + h_arg_9959) * δ + c := by
    rw [hδ, mul_one_div]; exact h2
  have h_loc_24669 : hG ≤ ((m + 1 + δ) * X + BoundedTranscendenceData + c) * e := (div_le_iff₀ (by linarith)).1 h3
  have h_le_2735 : ε * (g + 1) ^ 2 * (n + 1) ≤ 1 / 100 := by
    have e2 : ε * (100 * (g + 1) ^ 2 * (n + 1) + 1) = 100 * (ε * (g + 1) ^ 2 * (n + 1)) + ε := by ring
    linarith
  have h_le_3494 : ε * (g + 1) ^ 2 ≤ u / 100 := by
    have := mul_le_mul_of_nonneg_right h_le_2735 hu0.le
    have e1 : ε * (g + 1) ^ 2 * (n + 1) * u = ε * (g + 1) ^ 2 := by
      rw [mul_assoc, mul_comm (n + 1 : ℝ) u, hum, mul_one]
    linarith
  have hu1 : u ≤ 1 := by rw [hu, div_le_one (by positivity)]; linarith
  have h_loc_7887 : δ * (8 * ((s : ℝ) + 1) ^ 3) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h_loc_12440 prime_bound_le.le
    linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hs1 : (1 : ℝ) ≤ s + 1 := by linarith
  have h_loc_11366 : δ * ((s : ℝ) + 1) ^ 2 ≤ u / 8 := by
    have a : δ * ((s : ℝ) + 1) ^ 2 * (n + 1) ≤ 1 / 8 := by
      have b : δ * ((s : ℝ) + 1) ^ 2 * (n + 1) ≤ δ * ((s : ℝ) + 1) ^ 2 * (s + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e2 : δ * ((s : ℝ) + 1) ^ 2 * (s + 1) = δ * (8 * ((s : ℝ) + 1) ^ 3) / 8 := by ring
      linarith
    have := mul_le_mul_of_nonneg_right a hu0.le
    have e1 : δ * ((s : ℝ) + 1) ^ 2 * (n + 1) * u = δ * ((s : ℝ) + 1) ^ 2 := by
      rw [mul_assoc, mul_comm (n + 1 : ℝ) u, hum, mul_one]
    linarith
  have h_loc_11405 : δ * ((s : ℝ) + 1) ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left hsq prime_bound_le.le
    linarith
  have hδ1 : δ ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left hs1 prime_bound_le.le
    linarith
  have h_loc_24580 : (s : ℝ) * δ ≤ δ * ((s : ℝ) + 1) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) prime_bound_le.le
  have hsδ : (s : ℝ) * δ ≤ 1 / 8 := by linarith
  have h_loc_19044 : (k : ℝ) * δ ≤ s * δ := mul_le_mul_of_nonneg_right (h_loc_811.trans hgs') prime_bound_le.le
  have h_le_3415 : (k : ℝ) * δ ≤ 1 / 8 := by linarith
  have congruent_one_pow : ε * (g + 2) ≤ 1 / 50 := by
    have := mul_le_mul_of_nonneg_left h_arg_4919 hε0.le
    linarith
  have h_le_8451 : ε * (1 + g - k) ≤ 1 / 50 := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) + g - k ≤ g + 2) hε0.le
    linarith
  have hε2 : ε ≤ 1 / 50 := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ g + 2) hε0.le
    linarith
  have s1 : 2 * hπ ≤ e * X * (2 * k + k * δ + ε) + k * e * BoundedTranscendenceData + k * e * c + c * d' := by
    have := mul_le_mul_of_nonneg_left h_loc_24669 matrix_comparison_of_local_data
    linarith
  have s2 : (k + 2 - ε * (1 + g - k)) * (e * X) ≤ hπ + (hπ + e * X + h_arg_9959) * δ + c + (1 + g - k) * s * d' := by
    have := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ g - k)
    linarith
  have mul_vec_eq_zero_of_det_ne_zero : (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) * X ≤ ((1 + δ) * k + 2 * δ * s) * BoundedTranscendenceData + ((1 + δ) * (k * c + c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s) := by
    have a := mul_le_mul_of_nonneg_left s1 (by linarith : (0 : ℝ) ≤ 1 + δ)
    have b := mul_le_mul_of_nonneg_left abv_100 prime_bound_le.le
    have hcd : c * d' ≤ c * s := mul_le_mul_of_nonneg_left hd hc
    have h_le_2114 : (1 + δ) * (c * d') ≤ (1 + δ) * (c * s) := mul_le_mul_of_nonneg_left hcd (by linarith)
    have module_condition_of_valuation_and_aut : (1 + g - k) * s * d' ≤ (1 + g) * s * s := by
      have : (1 + g - k) * s * d' ≤ (1 + g - k) * s * s :=
        mul_le_mul_of_nonneg_left hd (mul_nonneg (by linarith) (Nat.cast_nonneg s))
      have h2 : ((1 : ℝ) + g - k) * s * s ≤ (1 + g) * s * s := by
        have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) + g - k ≤ 1 + g) (by positivity : (0 : ℝ) ≤ s * s)
        linarith
      linarith
    have key : e * ((4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) * X) ≤ e * (((1 + δ) * k + 2 * δ * s) * BoundedTranscendenceData + ((1 + δ) * (k * c + c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s)) := by
      have residue_coordinate_1 : 2 * δ * s * X ≤ 2 * δ * s * (e * X) := by
        have : X ≤ e * X := by have := mul_le_mul_of_nonneg_right he hX; linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have lie_derivation_defects : 2 * δ * s * BoundedTranscendenceData ≤ 2 * δ * s * (e * BoundedTranscendenceData) := by
        have : BoundedTranscendenceData ≤ e * BoundedTranscendenceData := by have := mul_le_mul_of_nonneg_right he h_loc_19869; linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have h_le_1750 : (1 + δ) * (c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s ≤
          e * ((1 + δ) * (c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s) := by
        have : 0 ≤ (1 + δ) * (c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s := by positivity
        have := mul_le_mul_of_nonneg_right he this
        linarith
      linarith
    exact le_of_mul_le_mul_left key (by linarith)
  have height_bound_prod : (1 + δ) * (k * δ + ε) ≤ 9 / 8 * (1 / 8 + 1 / 50) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  have h_le_785 : 3 ≤ (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) := by linarith
  have f1 : (g : ℝ) * (ε * (1 + g - k)) ≤ u / 100 := by
    have := mul_le_mul_of_nonneg_left hgg hε0.le
    linarith
  have bracket_eq_zero_of_fixed : (g : ℝ) * ε ≤ u / 100 := by
    have := mul_le_mul_of_nonneg_left hgg' hε0.le
    linarith
  have f2 : (g : ℝ) * (k * δ) ≤ δ * ((s : ℝ) + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hgk prime_bound_le.le
    linarith
  have map_ring_bifiltration_exp_mul_exp : (g : ℝ) * δ ≤ δ * ((s : ℝ) + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hg2 prime_bound_le.le
    linarith
  have lie_bracket_matrix_intertwine : (g : ℝ) * (δ * s) ≤ δ * ((s : ℝ) + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h_arg_2982 prime_bound_le.le
    linarith
  have bracket_map_of_fixed_vector : (g : ℝ) * ((1 + δ) * (k * δ + ε)) ≤ 9 / 8 * (g * (k * δ) + g * ε) := by
    have := mul_le_mul_of_nonneg_right (by linarith : 1 + δ ≤ 9 / 8)
      (by positivity : (0 : ℝ) ≤ g * (k * δ + ε))
    linarith
  have measure_bound_at_eight : (s : ℝ) * δ ≤ δ * ((s : ℝ) + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq prime_bound_le.le
    linarith
  have measure_condition_nine := mul_le_mul_of_nonneg_left h_le_785 hu0.le
  have h_le_5717 : 2 * ((1 + δ) * k + 2 * δ * s) ≤ ((g : ℝ) / 2 + u) * (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) := by
    linarith only [h_loc_811, f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed, bracket_map_of_fixed_vector, measure_bound_at_eight, measure_condition_nine, h_loc_11366, h_loc_19044, hu0]
  have hK1 : 0 ≤ (10 * ((s : ℝ) + 1) ^ 3 * (c + 1)) := by positivity
  have hRK : 2 * ((1 + δ) * (k * c + c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s) ≤ (10 * ((s : ℝ) + 1) ^ 3 * (c + 1)) * (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) := by
    have a : ((1 + δ) * (k * c + c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s) ≤ (10 * ((s : ℝ) + 1) ^ 3 * (c + 1)) := by
      have exi_122 : (k : ℝ) * c ≤ s * c := mul_le_mul_of_nonneg_right (h_loc_811.trans hgs') hc
      have evr_100 : (1 + δ) * (k * c + c * s) ≤ 9 / 8 * (2 * (s * c)) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
      have par_102 : (s : ℝ) * c ≤ ((s : ℝ) + 1) ^ 3 * c := mul_le_mul_of_nonneg_right (by linarith [hlo_149]) hc
      have auxiliary_height_bound : c ≤ ((s : ℝ) + 1) ^ 3 * c := by
        have := mul_le_mul_of_nonneg_right ideal_polynomial_data hc; linarith
      have assemble_block_matrix : δ * s ≤ 1 / 8 := by linarith
      linarith only [exi_122, evr_100, blm_100, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1, ideal_polynomial_data, assemble_block_matrix, hc]
    have := mul_le_mul_of_nonneg_left h_le_785 hK1
    linarith only [a, this, hK1]
  have hP0 : 0 < (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) := by linarith
  have fin : (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) * (2 * X) ≤ (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) * (((g : ℝ) / 2 + u) * BoundedTranscendenceData + (10 * ((s : ℝ) + 1) ^ 3 * (c + 1))) := by
    have := mul_le_mul_of_nonneg_right h_le_5717 h_loc_19869
    linarith only [mul_vec_eq_zero_of_det_ne_zero, this, hRK]
  exact le_of_mul_le_mul_left fin hP0

end w_arith.AbelianHeights_1.GradedOperatorExpansion.cone_tangent_specialization_condition
