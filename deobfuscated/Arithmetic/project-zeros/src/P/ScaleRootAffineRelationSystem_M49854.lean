module
public import P.MeasureErrorCoordinate_M52928

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

namespace FiniteWeights_7

theorem exponential_index_window_bounds (hN : FiniteScaleParameters h η β r k₀) {k : ℤ} (hk : interval_index_condition h η β k) :
    (0 ≤ k ∧ k < integer_threshold η) ∧ matrix_family_prime_weight_condition.scale_index_condition η β k := by
  have hh := hN.h_pos; have hη := hN.inv_sq_pos; have hβ := hN.beta_condition; have hβ' := hN.beta_le_one_twentieth
  obtain ⟨h1, h2⟩ := hk
  unfold scale_by_seven_fifths at h1 h2
  unfold is_term_mul at h2
  have e0 : Real.exp (k * η) < Real.exp ((k + 1) * η) := Real.exp_lt_exp.2 (by linarith)
  have e1 : 7 / 5 * (1 - β) ≤ Real.exp (k * η) := by
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_left hc hh
    linarith
  have e2 : Real.exp ((k + 1) * η) ≤ 7 / 5 * (1 + β) := by
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_left hc hh
    linarith
  refine ⟨⟨?_, ?_⟩, ⟨by linarith, by linarith⟩⟩
  · by_contra hc
    push_neg at hc
    have hk : (k : ℝ) ≤ 0 := by exact_mod_cast hc.le
    have : Real.exp (k * η) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.2 (mul_nonpos_of_nonpos_of_nonneg hk hη.le)
    linarith
  · have h3 : (k + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).2 (by linarith)
    have h4 : (k : ℝ) + 1 < Real.log 2 / η := by rw [lt_div_iff₀ hη]; exact h3
    unfold integer_threshold
    rw [Int.lt_ceil]
    linarith

theorem scale_term_error_le_iterated_bound (hN : FiniteScaleParameters h η β r k₀) {k : ℤ} (hk : ¬interval_index_condition h η β k) {l : ℕ} {b : ℝ} (analytic_polynomial_condition_of_special_linear : 0 ≤ b)
    (hb1 : b ≤ 1) : measure_error_bound h β r b (r * b) l (is_term_mul h η k) ≤ iterated_measure_bound β r := by
  have hh := hN.h_pos; have hr := hN.one_le_rank; have hβ := hN.beta_condition; have hβ' := hN.beta_le_one_twentieth
  have hη := hN.inv_sq_pos; have complex_coordinates := hN.scale_eq_4
  have ha := scale_by_seven_fifths_pos hh
  have hρ := scale_threshold_pos (β := β) hr
  have hD : 0 < 3 * scale_by_seven_fifths h * (scale_threshold β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) hρ
  have hlo_118 : (0 : ℝ) ≤ coordinates_of_weight_operator β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hlo_200 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have h_loc_15205 : 60 * (r : ℝ) ≤ β * coordinates_of_weight_operator β r := by
    have := Nat.le_ceil (60 * (r : ℝ) / β)
    rw [div_le_iff₀ hβ] at this
    unfold coordinates_of_weight_operator
    linarith
  have hab : scale_by_seven_fifths h * b ≤ scale_by_seven_fifths h := mul_le_of_le_one_right ha.le hb1
  have hm1 := min_le_left (scale_by_seven_fifths h * b) (is_term_mul h η k)
  have par_101 := min_le_right (scale_by_seven_fifths h * b) (is_term_mul h η k)
  have h_mem_2233 : 6 * min (scale_by_seven_fifths h * b) (is_term_mul h η k) - 2 * is_term_mul h η k ≤ 4 * scale_by_seven_fifths h - 2 * scale_by_seven_fifths h * β := by
    unfold interval_index_condition at hk
    rcases not_and_or.1 hk with hei_109 | h_loc_13721
    · push_neg at hei_109
      have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp η ≤ 1 + 2 * η := by
        have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; linarith)
        rw [abs_of_pos hη] at this
        linarith [le_abs_self (Real.exp η - 1)]
      have hμ1 : is_term_mul h η k ≤ h * Real.exp (k * η) * (1 + 2 * η) := by
        unfold is_term_mul
        rw [show ((k : ℝ) + 1) * η = k * η + η by ring, Real.exp_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left parabolic_lie_automorphism_exp_of_nilpotent_ad (mul_pos hh (Real.exp_pos _)).le
      have h_le_8774 : h * Real.exp (k * η) * (1 + 2 * η) ≤ scale_by_seven_fifths h * (1 - β) * (1 + 2 * η) :=
        mul_le_mul_of_nonneg_right hei_109.le (by linarith)
      have e1 := mul_le_mul_of_nonneg_left complex_coordinates ha.le
      have e2 : 0 ≤ scale_by_seven_fifths h * β * η := mul_nonneg (mul_nonneg ha.le hβ.le) hη.le
      nlinarith [mul_nonneg ha.le hβ.le]
    · push_neg at h_loc_13721
      linarith
  have hlo_102 : 3 * scale_by_seven_fifths h * b + max 0 (6 * min (scale_by_seven_fifths h * b) (is_term_mul h η k) - 3 * scale_by_seven_fifths h * b - 2 * is_term_mul h η k) ≤
      4 * scale_by_seven_fifths h - 2 * scale_by_seven_fifths h * β := by
    have := mul_le_mul_of_nonneg_left hβ' ha.le
    rcases le_total 0 (6 * min (scale_by_seven_fifths h * b) (is_term_mul h η k) - 3 * scale_by_seven_fifths h * b - 2 * is_term_mul h η k) with hc | hc
    · rw [max_eq_right hc]; linarith
    · rw [max_eq_left hc]; linarith
  have adj_101 := le_max_left (0 : ℝ) (6 * min (scale_by_seven_fifths h * b) (is_term_mul h η k) - 3 * scale_by_seven_fifths h * b - 2 * is_term_mul h η k)
  unfold measure_error_bound iterated_measure_bound
  rw [div_le_div_iff₀ hD (by linarith)]
  generalize max 0 (6 * min (scale_by_seven_fifths h * b) (is_term_mul h η k) - 3 * scale_by_seven_fifths h * b - 2 * is_term_mul h η k) = T at hlo_102 adj_101 ⊢
  have e1 : T * ((coordinates_of_weight_operator β r : ℝ) / 2 - l) ≤ T * ((coordinates_of_weight_operator β r : ℝ) / 2) := mul_le_mul_of_nonneg_left (by linarith) adj_101
  have e2 : (coordinates_of_weight_operator β r : ℝ) / 2 * (3 * scale_by_seven_fifths h * b + T) ≤ (coordinates_of_weight_operator β r : ℝ) / 2 * (4 * scale_by_seven_fifths h - 2 * scale_by_seven_fifths h * β) :=
    mul_le_mul_of_nonneg_left hlo_102 (by linarith)
  have spe_100 : scale_by_seven_fifths h * r * b ≤ scale_by_seven_fifths h * r := mul_le_of_le_one_right (mul_nonneg ha.le hr0) hb1
  have finite_prime_condition_of_max_valuation_diff : scale_by_seven_fifths h * (60 * r) ≤ scale_by_seven_fifths h * (β * coordinates_of_weight_operator β r) := mul_le_mul_of_nonneg_left h_loc_15205 ha.le
  have integral_polynomial_hypothesis_of_aux_conditions : 0 ≤ scale_by_seven_fifths h * β * coordinates_of_weight_operator β r := mul_nonneg (mul_nonneg ha.le hβ.le) hlo_118
  have hN' : 3 * scale_by_seven_fifths h * (r * b + coordinates_of_weight_operator β r * b / 2) + T * ((coordinates_of_weight_operator β r : ℝ) / 2 - l) ≤
      (2 - β / 2) * coordinates_of_weight_operator β r * scale_by_seven_fifths h := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hN' (by positivity : (0 : ℝ) ≤ 3 * scale_threshold β r)]

theorem exp_weight_ratio_le_one (hN : FiniteScaleParameters h η β r k₀) :
    Real.toNNReal ((2 - 4 / 5 * β) * coordinates_of_weight_operator β r / (3 * scale_threshold β r)) ≤ 1 := by
  have hρ := scale_threshold_pos (β := β) hN.one_le_rank
  have h_loc_4956 : (scale_threshold β r : ℝ) = coordinates_of_weight_operator β r + 2 * r := by unfold scale_threshold; push_cast; ring
  have hlo_118 : (0 : ℝ) ≤ coordinates_of_weight_operator β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h_mem_1689 := mul_nonneg hN.beta_condition.le hlo_118
  calc _ ≤ Real.toNNReal 1 :=
        Real.toNNReal_le_toNNReal ((div_le_one (by linarith)).2 (by rw [h_loc_4956]; linarith))
    _ = 1 := Real.toNNReal_one

theorem weight_ratio_le_iterated_bound (hN : FiniteScaleParameters h η β r k₀) :
    (2 - 4 / 5 * β) * coordinates_of_weight_operator β r / (3 * scale_threshold β r) ≤ iterated_measure_bound β r := by
  have h_mem_1689 := mul_nonneg hN.beta_condition.le (Nat.cast_nonneg (α := ℝ) (coordinates_of_weight_operator β r))
  unfold iterated_measure_bound
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem scale_root_affine_relation_system (hN : FiniteScaleParameters h η β r k₀) (i : ℕ) : (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i).AffineRelationSystem r k₀ (integer_threshold η) := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by have := hN.one_le_rank; omega)
  have hE : (0 : ℤ) ≤ integer_threshold η := by
    unfold integer_threshold
    exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hN.inv_sq_pos.le)
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k eva_108 => ?_⟩
  · have hj' : (j₁ : ℝ) ≤ j₂ := by exact_mod_cast hj
    simp only [matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1, matrix_family_prime_weight_condition.exists_integral_adjoint_separator]
    split_ifs <;> first
      | exact le_rfl
      | exact zero_le _
      | exact zero_le_one
      | (exfalso; omega)
      | (apply Real.toNNReal_le_toNNReal; gcongr)
      | norm_num
  · simp only [matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1, matrix_family_prime_weight_condition.exists_integral_adjoint_separator]
    split_ifs <;> first
      | exact zero_le_one
      | exact le_rfl
      | (calc _ ≤ Real.toNNReal 1 := Real.toNNReal_le_toNNReal
                (by have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
                    linarith)
            _ = 1 := Real.toNNReal_one)
  · have h_loc_17545 : (r : ℝ) ≤ j := by exact_mod_cast hj
    have mul_vec_mem_kernel : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    simp only [matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1, matrix_family_prime_weight_condition.exists_integral_adjoint_separator]
    split_ifs <;> first
      | (rw [Real.toNNReal_eq_zero,   sub_nonpos, one_le_div hr0]; linarith)
      | (exfalso; omega)
      | rfl
  · simp only [matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1] at eva_108
    split_ifs at eva_108 with h1 h2 h3
    all_goals first
      | exact absurd rfl eva_108
      | exact ⟨le_trans hN.initial_index_nonpos h1.1, h1.2⟩
      | exact ⟨h2.1, lt_of_lt_of_le h2.2 hE⟩

theorem shifted_coordinate_scale_bound (hh : 0 < h) (hr : 1 ≤ r) (b μ : ℝ) :
    ∑ l : Fin (coordinates_of_weight_operator β r + 1), measure_error_bound h β r b (r * b) l μ =
      ∑ l : Fin (coordinates_of_weight_operator β r + 1), ((coordinates_of_weight_operator β r : ℝ) - (l : ℕ) + r) / scale_threshold β r * b := by
  have ha := (scale_by_seven_fifths_pos hh).ne'
  have hρ := (scale_threshold_pos (β := β) hr).ne'
  have hs : ∑ l : Fin (coordinates_of_weight_operator β r + 1), ((coordinates_of_weight_operator β r : ℝ) / 2 - (l : ℕ)) = 0 := by
    have hG := Finset.sum_range_id_mul_two (coordinates_of_weight_operator β r + 1)
    rw [Nat.add_sub_cancel] at hG
    have hF := Fin.sum_univ_eq_sum_range (fun l => (l : ℝ)) (coordinates_of_weight_operator β r + 1)
    have hG' : (∑ l : Fin (coordinates_of_weight_operator β r + 1), ((l : ℕ) : ℝ)) * 2 = ((coordinates_of_weight_operator β r : ℝ) + 1) * coordinates_of_weight_operator β r := by
      rw [hF]
      have hc := congrArg (Nat.cast (R := ℝ)) hG
      push_cast at hc
      linear_combination hc
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  simp only [measure_error_bound]
  generalize max 0 (6 * min (scale_by_seven_fifths h * b) μ - 3 * scale_by_seven_fifths h * b - 2 * μ) = T
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  calc _ = ∑ l : Fin (coordinates_of_weight_operator β r + 1),
        (T / (3 * scale_by_seven_fifths h * scale_threshold β r) - b / scale_threshold β r) * ((coordinates_of_weight_operator β r : ℝ) / 2 - (l : ℕ)) :=
        Finset.sum_congr rfl fun l _ => by field_simp; ring
    _ = 0 := by rw [← Finset.mul_sum, hs, mul_zero]

end FiniteWeights_7

end ExtendedRiemannHypothesis_1.CutOutInWeight_1

