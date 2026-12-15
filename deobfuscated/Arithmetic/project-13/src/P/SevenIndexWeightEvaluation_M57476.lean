import P.PoleBoundData_M70210

section

noncomputable section
namespace w_arith.ridout_form_condition
open w_arith.translated_modular_norm

private theorem scale_gap_estimate {T q s u r l K' h o A N : ℝ} (hT : 8 ≤ T) (hq : 3 ≤ q) (hs : 0 ≤ s)
    (hu : 1 ≤ u)
    (hr : r = 6 * q * u) (hl : l = 6 * u * (q + 1) * (s + 1)) (hK : 4 * q ≤ K') (hh : 0 < h)
    (ho : 0 ≤ o)
    (h_le_5712 : 3 * (K' * (T * (l - (2 * s + 1)))) * o ≤ h) (hA : A ≤ q * h + o)
    (hN : N ≤ (q - 2 - 1 / u) * h) :
    (K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o)
        - T * ((r - 1) * l - (s + 1) * r) / r * (q * h - A + o) + h ≤
      T * (l - (2 * s + 1)) * (K' * (h - o) + (1 - 2 / r) * A - N - o) := by
  have hu0 : 0 < u := by linarith
  replace hK : 12 ≤ K' := by linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  have rea_104 : 2 ≤ r := by rw [hr]; nlinarith
  have h4 : 4 ≤ u * (q + 1) := by nlinarith
  have h_le_7641 : 24 * (s + 1) ≤ l := by
    rw [hl]; nlinarith [mul_le_mul_of_nonneg_right h4 (by linarith : (0:ℝ) ≤ s + 1)]
  have adj_101 : 0 ≤ T := by linarith
  set G := T * (l - (2 * s + 1)) with hG
  have hne_106 : 0 ≤ G := mul_nonneg adj_101 (by linarith)
  set c := T * s + T * (l - 4 * s - 2) / r with hc
  have hc0 : 0 ≤ c := add_nonneg (mul_nonneg adj_101 hs)
      (div_nonneg (mul_nonneg adj_101 (by linarith)) hr0.le)
  have hA' : c * A ≤ c * (q * h + o) := mul_le_mul_of_nonneg_left hA hc0
  have hN' : G * N ≤ G * ((q - 2 - 1 / u) * h) := mul_le_mul_of_nonneg_left hN hne_106
  have h3 : G * (1 - 2 / r) * (q * h + o) - G * ((q - 2 - 1 / u) * h) - G * o =
      G * (2 + 2 / (3 * u)) * h - 2 * G * o / r := by
    rw [hr]; field_simp; ring
  have h5 : G * (2 / (3 * u)) = T * (4 * (q + 1) * (s + 1)) - T * (2 * (2 * s + 1)) / (3 * u) := by
    rw [hG, hl]; field_simp; ring
  have abv_100 : T * (2 * (2 * s + 1)) / (3 * u) ≤ T * (2 * (2 * s + 1)) / 3 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have h7 : 13 * T ≤ G * (2 + 2 / (3 * u)) - 2 * T * (l + s) := by
    have e : G * (2 + 2 / (3 * u)) = 2 * G + G * (2 / (3 * u)) := by ring
    rw [e, h5, hG]
    nlinarith [mul_nonneg (mul_nonneg adj_101 (by linarith : (0:ℝ) ≤ q - 3))
        (by linarith : (0:ℝ) ≤ s + 1),
      mul_nonneg adj_101 hs]
  have h_loc_9582 : 13 * T * h ≤ (G * (2 + 2 / (3 * u)) - 2 * T * (l + s)) * h :=
    mul_le_mul_of_nonneg_right h7 hh.le
  have h_loc_102 : 2 * G * o / r ≤ G * o := by
    rw [div_le_iff₀ hr0]; nlinarith [mul_nonneg hne_106 ho]
  have hlo_156 : 2 * T * (l + s) * o ≤ 3 * G * o := by
    apply mul_le_mul_of_nonneg_right _ ho; rw [hG]; nlinarith
  have h_loc_5274 : 12 * G * o ≤ K' * G * o := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hne_106) ho
  have e : G * (K' * (h - o) + (1 - 2 / r) * A - N - o) -
      ((K' * G + 2 * T * (l + s)) * (h + o)
        - (T * (l - (s + 1)) - T * l / r) * (q * h - A + o) + h) =
      (c * (q * h + o) - c * A) + (G * ((q - 2 - 1 / u) * h) - G * N) +
      (G * (1 - 2 / r) * (q * h + o) - G * ((q - 2 - 1 / u) * h) - G * o) - 2 * K' * G * o
        - 2 * T * (l + s) * (h + o) - h := by
    rw [hc, hG]; ring
  have hgr : T * ((r - 1) * l - (s + 1) * r) / r = T * (l - (s + 1)) - T * l / r := by
    field_simp; ring
  rw [hgr]
  rw [h3] at e
  have h_loc_2794 : 8 * h ≤ T * h := mul_le_mul_of_nonneg_right hT hh.le
  linarith

private theorem weighted_difference_nonneg {K D g q h o A : ℝ} (hg : 0 ≤ g)
    (h_loc_8429 : g * (q * h + o) ≤ K * (h + o))
    (hD : 0 ≤ D) (h_loc_2362 : 0 ≤ h + o) (h_ne_zero_861 : 0 ≤ A) :
    0 ≤ (K + D) * (h + o) - g * (q * h - A + o) := by
  have h1 : g * (q * h - A + o) ≤ g * (q * h + o) := mul_le_mul_of_nonneg_left (by linarith) hg
  nlinarith [mul_nonneg hD h_loc_2362]

private theorem seven_index_weight_evaluation {q r : ℕ} {h o A J : ℝ} (w : SevenIndexConstraint r → ℝ) (hq : 2 ≤ q)
    (hr : 0 < r)
    (blo_104 : 0 < J) (ho : 0 ≤ o) : family_evaluation q r (seven_index_weight q r h o A J w) = (h + o) / J := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have e1 : seven_index_weight q r h o A J w SevenIndexConstraint.auxiliary_variable_polynomial_transform = (h + o) / J := by simp [seven_index_weight]
  have e2 : seven_index_weight q r h o A J w SevenIndexConstraint.exists_common_polynomial_denominator = (h + o) / J := by simp [seven_index_weight]
  have spe_100 : seven_index_weight q r h o A J w SevenIndexConstraint.beta = (q * h - A + o) / (r * J) := by simp [seven_index_weight]
  have finite_prime_condition_of_max_valuation_diff : seven_index_weight q r h o A J w SevenIndexConstraint.exists_quartic_duplication_matrix = (A + o) / J := by simp [seven_index_weight]
  have hb : ((r : ℝ) * ((q * h - A + o) / (r * J)) + (A + o) / J) / q ≤ (h + o) / J := by
    rw [show (r : ℝ) * ((q * h - A + o) / (r * J)) + (A + o) / J = (q * h + 2 * o) / J by
      field_simp; ring]
    rw [div_div, div_le_div_iff₀ (by positivity) blo_104]
    nlinarith [mul_nonneg ho blo_104.le]
  rw [family_evaluation, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, max_eq_left hb, max_self]

theorem arithmetic_degree_estimate : initial_weight_margin_bound := by
  intro d q t s m κ h o A N w hd hq hh ho h_le_5712 h_ne_zero_861 hA hN
  have hr0 : 0 < marked_ideal_order q t := by unfold marked_ideal_order; positivity
  have rea_104 : 2 ≤ marked_ideal_order q t := by unfold marked_ideal_order; nlinarith
  have h_le_5368 : 6 * (s + 1) ≤ six_mul_shifted_parameter_product s q t := by
    have : 6 * 1 * 1 * (s + 1) ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega
    unfold six_mul_shifted_parameter_product; omega
  have exists_bounded_automorphy_factor_1 : 2 * s + 1 ≤ six_mul_shifted_parameter_product s q t := by omega
  have h_loc_14562 : (s + 1) * marked_ideal_order q t ≤ (marked_ideal_order q t - 1) * six_mul_shifted_parameter_product s q t := by
    calc (s + 1) * marked_ideal_order q t ≤ six_mul_shifted_parameter_product s q t := by
          unfold marked_ideal_order six_mul_shifted_parameter_product
          calc (s + 1) * (6 * q * (t + 1)) = 6 * (t + 1) * q * (s + 1) := by ring
            _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr; omega
      _ ≤ (marked_ideal_order q t - 1) * six_mul_shifted_parameter_product s q t := Nat.le_mul_of_pos_left _ (by omega)
  have hP : 4 * q ≤ arithmetic_growth_bound q m := by unfold arithmetic_growth_bound; nlinarith
  have hk : 10 * (2 * arithmetic_growth_bound q m + 9 * d * q) ≤ combined_polynomial_complexity_bound s m κ d q t := by
    have hdi_100 : 1 ≤ d * q := by nlinarith
    have h1 : 100 * d * q * arithmetic_growth_bound q m ≤ combined_polynomial_complexity_bound s m κ d q t := by
      unfold combined_polynomial_complexity_bound theta_table_size
      calc 100 * d * q * arithmetic_growth_bound q m = 100 * d * q * 1 * (arithmetic_growth_bound q m + 0 + 0 + 0) := by ring
        _ ≤ _ := by gcongr <;> first | exact Nat.one_le_pow _ _ hr0 | exact Nat.zero_le _
    nlinarith [Nat.mul_le_mul hdi_100 (show 12 ≤ arithmetic_growth_bound q m by omega)]
  set l := six_mul_shifted_parameter_product s q t with hl
  set T : ℝ := (cross_ratios_in_subfield m : ℝ) with hT
  set K' : ℝ := (arithmetic_growth_bound q m : ℝ) with hK'
  have h_loc_20097 : 8 ≤ T := by rw [hT, cross_ratios_in_subfield]; push_cast; nlinarith
                               [sq_nonneg (m : ℝ), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hrR : (marked_ideal_order q t : ℝ) = 6 * q * ((t : ℝ) + 1) := by rw [marked_ideal_order]; push_cast; ring
  have h_loc_16046 : (l : ℝ) = 6 * ((t : ℝ) + 1) * (q + 1) * (s + 1) := by
    rw [hl, six_mul_shifted_parameter_product]; push_cast; ring
  have hG : (number_field_size_bound_1 s l m : ℝ) = T * (l - (2 * s + 1)) := by
    rw [number_field_size_bound_1, Nat.cast_mul, Nat.cast_sub exists_bounded_automorphy_factor_1]; push_cast; ring
  have hg : (scaled_arithmetic_degree_difference (marked_ideal_order q t) s l m : ℝ) =
      T * ((marked_ideal_order q t - 1) * l - (s + 1) * marked_ideal_order q t) := by
    rw [scaled_arithmetic_degree_difference, Nat.cast_mul, Nat.cast_sub h_loc_14562, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ marked_ideal_order q t)]
    push_cast; ring
  have hK : (lifting_degree_bound q s l m : ℝ) = K' * (T * (l - (2 * s + 1))) := by rw [lifting_degree_bound, Nat.cast_mul, hG]
  have hD : (polynomial_index_count s l m : ℝ) = 2 * T * (l + s) := by rw [polynomial_index_count]; push_cast; ring
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hr' : (0 : ℝ) < marked_ideal_order q t := by exact_mod_cast hr0
  have blo_104 : 0 < binary_monomial_value d q m h := by unfold binary_monomial_value; positivity
  have hW := seven_index_weight_evaluation (h := h) (A := A) w (by omega : 2 ≤ q) hr0 blo_104 ho
  have hS : recursive_weight_bound_1 d q (marked_ideal_order q t) s l m κ
      (seven_index_weight q (marked_ideal_order q t) h o A (binary_monomial_value d q m h) w) 0 =
      d / binary_monomial_value d q m h * ((lifting_degree_bound q s l m + polynomial_index_count s l m) * (h + o)
        - scaled_arithmetic_degree_difference (marked_ideal_order q t) s l m / (marked_ideal_order q t : ℝ) * (q * h - A + o)) := by
    rw [recursive_weight_bound_1, hW]; simp only [seven_index_weight]; simp
    field_simp
  have h_lt_43 : (l : ℝ) ≤ 4 * (l - (2 * s + 1)) := by
    have : ((6 * (s + 1) : ℕ) : ℝ) ≤ l := by exact_mod_cast h_le_5368
    push_cast at this; linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have adj_101 : (0 : ℝ) ≤ T := by linarith
  have hne_106 : 0 ≤ T * ((l : ℝ) - (2 * s + 1)) := mul_nonneg adj_101 (by linarith)
  have hP' : 4 * (q : ℝ) ≤ K' := by rw [hK']; exact_mod_cast hP
  have hgl : (scaled_arithmetic_degree_difference (marked_ideal_order q t) s l m : ℝ) / marked_ideal_order q t ≤ T * l := by
    rw [div_le_iff₀ hr']
    have : scaled_arithmetic_degree_difference (marked_ideal_order q t) s l m ≤ cross_ratios_in_subfield m * (l * marked_ideal_order q t) := by
      unfold scaled_arithmetic_degree_difference
      exact Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans
          (by rw [Nat.mul_comm l]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
    have : (scaled_arithmetic_degree_difference (marked_ideal_order q t) s l m : ℝ) ≤ cross_ratios_in_subfield m * (l * marked_ideal_order q t) := by exact_mod_cast this
    rw [hT]; linarith
  have h_le_4839 : 0 ≤ (q : ℝ) * h + o := by positivity
  have hX : 0 ≤ ((lifting_degree_bound q s l m : ℝ) + polynomial_index_count s l m) * (h + o)
      - scaled_arithmetic_degree_difference (marked_ideal_order q t) s l m / (marked_ideal_order q t : ℝ) * (q * h - A + o) := by
    apply weighted_difference_nonneg (by positivity) _ (by positivity) (by positivity) h_ne_zero_861
    rw [hK]
    have e1 := mul_le_mul_of_nonneg_right hgl h_le_4839
    have e2 := mul_le_mul_of_nonneg_right h_lt_43 adj_101
    have spe_100 := mul_le_mul_of_nonneg_right hP' (mul_nonneg hne_106 hh.le)
    have finite_prime_condition_of_max_valuation_diff := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ K' by linarith) (mul_nonneg hne_106 ho)
    have integral_polynomial_hypothesis_of_aux_conditions := mul_le_mul_of_nonneg_right e2 h_le_4839
    linarith only [e1, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions]
  refine ⟨by rw [hS]; exact mul_nonneg (by positivity) hX, ?_⟩
  have h_loc_23798 : (10 * (2 * K' + 9 * d * q) : ℝ) ≤ combined_polynomial_complexity_bound s m κ d q t := by
    rw [hK']; exact_mod_cast hk
  have h_loc_12961 : 1 / (combined_polynomial_complexity_bound s m κ d q t : ℝ) ≤ d / binary_monomial_value d q m h * h := by
    rw [show (d : ℝ) / binary_monomial_value d q m h * h = 1 / (10 * (2 * K' + 9 * d * q)) by
      unfold binary_monomial_value; rw [hK']; field_simp]
    exact one_div_le_one_div_of_le (by positivity) h_loc_23798
  have h_le_2816 : 3 * (K' * (T * (l - (2 * s + 1)))) * o ≤ h := by
    rw [hK] at h_le_5712; linarith only [h_le_5712, mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) ho]
  have key := scale_gap_estimate (u := (t : ℝ) + 1) h_loc_20097 hq' hs0
      (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
    hrR h_loc_16046 hP' hh ho h_le_2816 hA hN
  have h_loc_5449 : 0 ≤ (d : ℝ) / binary_monomial_value d q m h := by positivity
  have commutator_of_weight_vector := mul_le_mul_of_nonneg_left key h_loc_5449
  rw [hS, hK, hD, hG, hg]
  calc _ ≤ (d : ℝ) / binary_monomial_value d q m h * ((K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o) -
          T * ((marked_ideal_order q t - 1) * l - (s + 1) * marked_ideal_order q t) / marked_ideal_order q t * (q * h - A + o)) +
          d / binary_monomial_value d q m h * h := by gcongr
    _ = (d : ℝ) / binary_monomial_value d q m h * ((K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o) -
          T * ((marked_ideal_order q t - 1) * l - (s + 1) * marked_ideal_order q t) / marked_ideal_order q t *
              (q * h - A + o) + h) := by ring
    _ ≤ _ := commutator_of_weight_vector
    _ = _ := by ring

end w_arith.ridout_form_condition
