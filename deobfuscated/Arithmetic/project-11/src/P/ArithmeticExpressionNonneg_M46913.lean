import P.Kappa26_M78830
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
theorem recursive_packing_step (N q d t u j : ℕ) :
    recursive_kappa_bound N q d t u (j + 1) = 4 * (recursive_packing_bound N q d t u (j + 1) + kappa16_1 N q d
        t) + 2 + kappa17_1 N q d t u := rfl

theorem recursive_kappa_step (N q d t u j : ℕ) :
    recursive_packing_bound N q d t u (j + 2) = recursive_packing_bound N q d t u (j + 1) + kappa16_1 N q d t + (d - 1) * recursive_kappa_bound N q d t u (j
        + 1) := rfl

theorem kappa_nested_estimate (N q d t u : ℕ) (hd : 1 ≤ d) :
    (kappa17_1 N q d t u : ℝ) = 2 * N * ((u : ℝ) + 1) * ((d : ℝ) * (kappa12_1 N q d t * ((2 * kappa11_1 N q d t +
      1 / (2 * kappa13_1 N q d t)) * kappa13_1 N q d t + 2 * kappa11_1 N q d t) + kappa16_1 N q d t * N)) := by
  have he : 0 < kappa13_1 N q d t := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have lie_bracket_eq_zero_of_ne : (kappa13_1 N q d t : ℝ) ≠ 0 := by positivity
  simp only [kappa17_1]; push_cast; field_simp; ring

theorem recursive_height_bound_succ (N q d t u j : ℕ) (h' : ℝ) :
    recursive_height_bound_1 N q d t u h' (j + 1) = (d : ℝ) * (kappa12_1 N q d t * ((2 * kappa11_1 N q d t + 1 / (2 * kappa13_1 N q d
        t)) *
      kappa13_1 N q d t + 2 * kappa11_1 N q d t) + kappa16_1 N q d t * N) + (1 + 1 / (4 *
              d)) * h' * recursive_packing_bound N q d t u (j + 2) :=
  rfl

theorem arithmetic_expression_nonneg (d T A e κ N : ℕ) :
    (0 : ℝ) ≤ (d : ℝ) * (T * ((2 * A + 1 / (2 * e)) * e + 2 * A) + κ * N) := by
  positivity

theorem scaled_dimension_le_kappa (N q d t u : ℕ) : (u + 1) * N ≤ kappa22_1 N q d t u := by
  unfold kappa22_1
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by norm_num : 2 ≤ 8))
  rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)

theorem height_parameter_estimate_2 {d N u h' X γ E κ G K : ℝ} (hd : 1 ≤ d) (h_ne_zero_669 : 0 ≤ γ) (h_loc_1940 : 0 ≤ E + κ)
    (hG : G = 4 * (E + κ) + 2 + 2 * N * (u + 1) * γ) (h_le_634 : 1 ≤ N * (u + 1) * h') (h_le_4577 : 1 / K ≤ h')
    (log_height_linear_family : 0 < h') (hX : (d - 1 / 4) * h' ≤ X) :
    γ + (1 + 1 / (4 * d)) * h' * (E + κ + (d - 1) * G) + 1 / K ≤ G * X := by
  have hne_106 : 0 ≤ G := by rw [hG]; nlinarith
  have hw : (1 + 1 / (4 * d)) * (d - 1) = d - 1 / 4 - 1 / 2 - 1 / (4 * d) := by
    field_simp; ring
  have hc : 1 + 1 / (4 * d) ≤ 2 := by
    have : 1 / (4 * d) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have e1 : (1 + 1 / (4 * d)) * h' * (E + κ + (d - 1) * G) =
      (1 + 1 / (4 * d)) * (h' * (E + κ)) + (d - 1 / 4 - 1 / 2 - 1 / (4 * d)) * (h' * G) := by
    rw [← hw]; ring
  have e2 : h' * G = 4 * (h' * (E + κ)) + 2 * h' + 2 * (N * (u + 1) * h') * γ := by rw [hG]; ring
  have spe_100 : γ ≤ (N * (u + 1) * h') * γ := le_mul_of_one_le_left h_ne_zero_669 h_le_634
  have finite_prime_condition_of_max_valuation_diff : (1 + 1 / (4 * d)) * (h' * (E + κ)) ≤ 2 * (h' * (E + κ)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have integral_polynomial_hypothesis_of_aux_conditions : 0 ≤ 1 / (4 * d) * (h' * G) := by
    have : 0 ≤ h' * G := by positivity
    positivity
  have eval_zero_combination_eq_sq : G * ((d - 1 / 4) * h') ≤ G * X := mul_le_mul_of_nonneg_left hX hne_106
  rw [e1]
  nlinarith [e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq, h_le_4577]

theorem pairing_polynomial_classification_holds : pairing_polynomial_classification := by
  intro N q d t u h' x J hN hd blo_104 hh _ hx j hj1 _
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hP : (0 : ℝ) < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have log_height_linear_family : 0 < h' := by nlinarith
  have h_le_634 : 1 ≤ (N : ℝ) * ((u : ℝ) + 1) * h' := by nlinarith
  have hK : ((u : ℝ) + 1) * N ≤ kappa22_1 N q d t u := by exact_mod_cast scaled_dimension_le_kappa N q d t u
  have h_loc_8746 : (0 : ℝ) < kappa22_1 N q d t u := by nlinarith
  have h_le_4577 : 1 / (kappa22_1 N q d t u : ℝ) ≤ h' := by
    rw [div_le_iff₀ h_loc_8746]; nlinarith [mul_le_mul_of_nonneg_left hK log_height_linear_family.le]
  have hxJ : ((d : ℝ) - 1 / 4) * h' ≤ x / J := by rw [le_div_iff₀ blo_104]; exact hx
  have h_loc_23715 : (recursive_packing_bound N q d t u (j + 2) : ℝ) =
      recursive_packing_bound N q d t u (j + 1) + kappa16_1 N q d t + ((d : ℝ) - 1) * recursive_kappa_bound N q d t u (j + 1) := by
    rw [recursive_kappa_step]; push_cast [Nat.cast_sub hd]; ring
  have h_mem_2016 : (recursive_kappa_bound N q d t u (j + 1) : ℝ) =
      4 * ((recursive_packing_bound N q d t u (j + 1) : ℝ) + kappa16_1 N q d t) + 2 + kappa17_1 N q d t u := by
    rw [recursive_packing_step]; push_cast; ring
  rw [kappa_nested_estimate N q d t u hd] at h_mem_2016
  refine ⟨?_, ?_⟩
  · rw [recursive_height_bound_succ]
    exact add_nonneg (arithmetic_expression_nonneg _ _ _ _ _ _) (mul_nonneg (mul_nonneg (by positivity) log_height_linear_family.le)
        (Nat.cast_nonneg _))
  · rw [recursive_height_bound_succ, h_loc_23715]
    exact height_parameter_estimate_2 hd' (arithmetic_expression_nonneg _ _ _ _ _ _) (add_nonneg (Nat.cast_nonneg _)
        (Nat.cast_nonneg _))
      (h_mem_2016.trans (by ring)) h_le_634 h_le_4577 log_height_linear_family hxJ

end ExplicitBounds_1.EffectiveSubspace_1
