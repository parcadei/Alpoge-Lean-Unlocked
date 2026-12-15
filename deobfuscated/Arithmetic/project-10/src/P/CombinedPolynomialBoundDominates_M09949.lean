import P.PolynomialBoundTransform_M43338

namespace w_arith.D

theorem combined_polynomial_bound_dominates (c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds : ℕ → ℕ → ℕ → ℕ) (a N d J₀ Q : ℕ) :
    J₀ + 1 ≤ combined_polynomial_bound_1 c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds a N d * (J₀ + Q + 1) ∧
    Q ≤ combined_polynomial_bound_1 c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds a N d * (J₀ + Q + 1) ∧
    c1 a N d * Q ≤ combined_polynomial_bound_1 c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds a N d * (J₀ + Q + 1) ∧
    c1 a N d + 1 ≤ combined_polynomial_bound_1 c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds a N d * (J₀ + Q + 1) ∧
    (curve_point_vanishing_of_fiber_hypotheses a N d + curve_point_bound_of_auxiliary_bounds a N d) * (c1 a N d + 1) ≤ combined_polynomial_bound_1 c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds a N d * (J₀ + Q + 1) ∧
    2 * (2 * degree_sum_le_cubic_bound a N + 1) * c1 a N d ≤ combined_polynomial_bound_1 c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds a N d * (J₀ + Q + 1) := by
  unfold combined_polynomial_bound_1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc J₀ + 1 ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc Q ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d * Q ≤ (c1 a N d + 1) * (J₀ + Q + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (c1 a N d + 1) * 1 * 1 * (J₀ + Q + 1) := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d + 1 = (c1 a N d + 1) * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc (curve_point_vanishing_of_fiber_hypotheses a N d + curve_point_bound_of_auxiliary_bounds a N d) * (c1 a N d + 1) ≤ (curve_point_vanishing_of_fiber_hypotheses a N d + curve_point_bound_of_auxiliary_bounds a N d + 1) * (c1 a N d + 1) :=
          Nat.mul_le_mul (by omega) le_rfl
      _ = (c1 a N d + 1) * (curve_point_vanishing_of_fiber_hypotheses a N d + curve_point_bound_of_auxiliary_bounds a N d + 1) * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc 2 * (2 * degree_sum_le_cubic_bound a N + 1) * c1 a N d ≤ (c1 a N d + 1) * (4 * degree_sum_le_cubic_bound a N + 4) := by nlinarith
      _ = (c1 a N d + 1) * 1 * (4 * degree_sum_le_cubic_bound a N + 4) * 1 := by ring
      _ ≤ _ := by gcongr <;> omega

theorem quadratic_pairing_bound {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) (hd : 1 ≤ d) :
    2 * (10 * max a d) ≤ d * self_pairing_eq_one_of_not_isomorphic a N d ∧ 1 + 4 * d * (a * N ^ 2 + 1) ≤ 10 * max a d * self_pairing_eq_one_of_not_isomorphic a N d := by
  unfold self_pairing_eq_one_of_not_isomorphic polynomial_degree_bound_1
  have hu : a * N ^ 2 ≤ a ^ 2 * N ^ 4 :=
    Nat.mul_le_mul (Nat.le_self_pow two_ne_zero a) (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hau : a ≤ a * N ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hP : 100 * (a * N ^ 2) + 5 ≤ degree_sum_le_cubic_bound a N + 100 * a ^ 2 * N ^ 4 + 5 := by nlinarith
  have hmax : max a d ≤ a + d := max_le (by omega) (by omega)
  have h_le_3456 : 1 ≤ max a d := le_trans ha (le_max_left a d)
  have hda : d ≤ a * d := Nat.le_mul_of_pos_left d ha
  constructor
  · calc 2 * (10 * max a d) ≤ 2 * (d + 1) * (100 * a + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (degree_sum_le_cubic_bound a N + 100 * a ^ 2 * N ^ 4 + 5) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ d * (2 * (d + 1) * (degree_sum_le_cubic_bound a N + 100 * a ^ 2 * N ^ 4 + 5)) := Nat.le_mul_of_pos_left _ hd
  · calc 1 + 4 * d * (a * N ^ 2 + 1) ≤ 2 * (d + 1) * (100 * (a * N ^ 2) + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (degree_sum_le_cubic_bound a N + 100 * a ^ 2 * N ^ 4 + 5) := Nat.mul_le_mul_left _ hP
      _ ≤ 10 * max a d * (2 * (d + 1) * (degree_sum_le_cubic_bound a N + 100 * a ^ 2 * N ^ 4 + 5)) :=
          Nat.le_mul_of_pos_left _ (by omega)

theorem polynomial_bound_of_fiber_reduction (c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds : ℕ → ℕ → ℕ → ℕ) : joint_polynomial_bounds c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds := by
  intro a N d J₀ Q ha hN hd X h lx lE hX h_loc_15676 hlo height_linear_forms_le h_loc_1640
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, card_orthogonal_set_le⟩ := combined_polynomial_bound_dominates c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds a N d J₀ Q
  obtain ⟨s1, s2⟩ := quadratic_pairing_bound ha hN hd
  have h_loc_24386 : (0 : ℝ) ≤ X := by linarith
  have below : ∀ u : ℕ, u ≤ combined_polynomial_bound_1 c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds a N d * (J₀ + Q + 1) → (u : ℝ) * X < h := fun u hu =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) h_loc_24386) h_loc_15676
  have e1 := below _ shifted_commutator_sandwich_eq_zero
  have e2 := below _ mul_106
  have spe_100 := below _ ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have finite_prime_condition_of_max_valuation_diff := below _ scaled_product_le_scaled_sq
  have integral_polynomial_hypothesis_of_aux_conditions := below _ connected_invariant_open_comparison
  have eval_zero_combination_eq_sq := below _ card_orthogonal_set_le
  push_cast at e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions eval_zero_combination_eq_sq
  have parabolic_automorphism_of_scale : 10 * a ≤ 10 * max a d := by have := le_max_left a d; omega
  have h_le_3771 : 10 * d ≤ 10 * max a d := by have := le_max_right a d; omega
  have h_lt_380 : 0 < self_pairing_eq_one_of_not_isomorphic a N d := by unfold self_pairing_eq_one_of_not_isomorphic polynomial_degree_bound_1; positivity
  have r1 : (2 : ℝ) * ((10 * max a d : ℕ) : ℝ) ≤ (d : ℝ) * (self_pairing_eq_one_of_not_isomorphic a N d : ℝ) := by exact_mod_cast s1
  have r2 : (1 : ℝ) + 4 * d * (a * N ^ 2 + 1) ≤ ((10 * max a d : ℕ) : ℝ) * (self_pairing_eq_one_of_not_isomorphic a N d : ℝ) := by
    exact_mod_cast s2
  have h_loc_21610 : (10 : ℝ) * a ≤ ((10 * max a d : ℕ) : ℝ) := by exact_mod_cast parabolic_automorphism_of_scale
  have h_loc_11717 : (10 : ℝ) * d ≤ ((10 * max a d : ℕ) : ℝ) := by exact_mod_cast h_le_3771
  have bounded_relation_complexity_of_section_coordinate : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have pow_100 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have matrix_comparison_of_local_data : (0 : ℝ) < (self_pairing_eq_one_of_not_isomorphic a N d : ℝ) := by exact_mod_cast h_lt_380
  have hn1 : ((degree_sum_le_cubic_bound a N + 1 : ℕ) : ℝ) = (degree_sum_le_cubic_bound a N : ℝ) + 1 := by push_cast; ring
  rw [hn1]
  set m : ℝ := ((10 * max a d : ℕ) : ℝ)
  set c : ℝ := (c1 a N d : ℝ)
  set k : ℝ := (self_pairing_eq_one_of_not_isomorphic a N d : ℝ)
  set n : ℝ := (degree_sum_le_cubic_bound a N : ℝ)
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have form_nonneg_of_mem : 0 ≤ n := Nat.cast_nonneg _
  have h_le_199 : 0 ≤ c * X := mul_nonneg hc0 h_loc_24386
  have h_subset_83 : c * X + X < h := by linarith
  have log_height_linear_family : 0 < h := by linarith
  have h_le_4050 : 10 ≤ m := by linarith
  have blo_104 : 0 < m * h := mul_pos (by linarith) log_height_linear_family
  have h_le_3312 : 10 * h ≤ m * h := mul_le_mul_of_nonneg_right h_le_4050 log_height_linear_family.le
  have h2h : h + c * X ≤ 2 * h := by linarith
  refine ⟨blo_104, ?_, ?_, ?_, div_nonneg (by linarith) blo_104.le, div_mul_cancel₀ _ blo_104.ne', ?_, ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)
    linarith
  · linarith
  · linarith
  · rw [div_le_iff₀ blo_104]
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ blo_104]
    have := mul_le_mul_of_nonneg_right h2h (by linarith : (0 : ℝ) ≤ a)
    have := mul_le_mul_of_nonneg_right h_loc_21610 log_height_linear_family.le
    linarith
  · have := mul_le_mul_of_nonneg_left h2h (by linarith : (0 : ℝ) ≤ d)
    have := mul_le_mul_of_nonneg_right h_loc_11717 log_height_linear_family.le
    linarith
  · have g1 : (n + 1) * (d * (h - c * X)) ≤ (n + 1) * lx := mul_le_mul_of_nonneg_left hlo (by linarith)
    have g2 : (d : ℝ) * (2 * (2 * n + 1) * c * X) ≤ d * h := mul_le_mul_of_nonneg_left eval_zero_combination_eq_sq.le (by linarith)
    have key : d * h / 2 ≤ (n + 1) * lx - d * n * (h + c * X) := by linarith
    have grading_compatibility_of_conjugation : 1 / k ≤ ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by
      rw [div_le_div_iff₀ matrix_comparison_of_local_data blo_104]
      have := mul_le_mul_of_nonneg_right key matrix_comparison_of_local_data.le
      have := mul_le_mul_of_nonneg_right r1 log_height_linear_family.le
      linarith
    calc (d : ℝ) * n * ((h + c * X) / (m * h)) + 1 / k
        ≤ d * n * ((h + c * X) / (m * h)) + ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by linarith
      _ = (n + 1) * (lx / (m * h)) := by ring
  · have f1 : ((curve_point_vanishing_of_fiber_hypotheses a N d : ℝ) + curve_point_bound_of_auxiliary_bounds a N d) * (1 + c * X) ≤ ((curve_point_vanishing_of_fiber_hypotheses a N d : ℝ) + curve_point_bound_of_auxiliary_bounds a N d) * ((c + 1) * X) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have f2 : (2 * d * (a * N ^ 2 + 1) : ℝ) * (h + c * X) ≤ (2 * d * (a * N ^ 2 + 1) : ℝ) * (2 * h) :=
      mul_le_mul_of_nonneg_left h2h (by positivity)
    have map_ring_bifiltration_exp_mul_exp := mul_le_mul_of_nonneg_right r2 log_height_linear_family.le
    linarith

end w_arith.D
