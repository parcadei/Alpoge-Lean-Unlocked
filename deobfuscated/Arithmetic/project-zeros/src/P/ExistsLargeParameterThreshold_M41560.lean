module

public import P.TwoPowQuarticCoordinateLe_M97598

@[expose] public section

open scoped NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.local_sum_add_base_le_bound

open ExtendedRiemannHypothesis_1 ExtendedRiemannHypothesis_1.DiscreteScaleBounds com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem exists_large_parameter_threshold (w₀ : FlatUltrafilterModel L) (ϖ : 𝓞 L) {β₀ : ℝ} (hβ₀ : 0 < β₀) (h_loc_4690 : β₀ ≤ 1 / 100) (C : ℝ)
    {ϑ δ : ℝ} (theta_pos_1 : 0 < ϑ) (hδ : 0 < δ) {A aQ c₀ : ℝ} (hA : 0 ≤ A) (hc₀ : 2 * A + |aQ| + 20 ≤ c₀) :
    ∃ x₂ : ℝ, ∀ x : ℝ, x₂ ≤ x → ∀ n : ℕ, 1 ≤ n → x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∀ N M : ℕ, 1 ≤ N → 1 ≤ M → ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ →
    ∀ W complex_parameter_condition_1 K₀ : ℝ, 0 ≤ W → W ≤ ((N * n * M : ℕ) : ℝ) * n →
    ((N * n * M * ((commute_or_bounded_common_multiple n + 1) * 2 ^ quartic_coordinate A x) : ℕ) : ℝ) ≤ 61 * K₀ →
    (2 : ℝ) ^ quartic_coordinate A x / (64 * n) * extension_degree_bound_in_two_parameters (Fintype.card (L ≃ₐ[ℚ] L)) n * W -
        Fintype.card (L ≃ₐ[ℚ] L) * ((N * n * M : ℕ) : ℝ) * (commute_or_bounded_common_multiple n + 1) * (4 * n) ≤ complex_parameter_condition_1 →
    ∀ h : ℝ, 1 ≤ h → (x ^ c₀) ^ 50 ≤ h → ∀ lq h_arg_60 : ℝ, x ^ 2 ≤ lq → lq ≤ 2 * x ^ 2 → x ^ 2 ≤ h_arg_60 →
    h_arg_60 ≤ lq + smooth_mollifier_commutator_deriv_bound w₀ ϖ * n + Real.log x ^ 3 → ∀ ν : ℝ, 0 ≤ ν →
    ν ^ 2 ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 → ∀ eL : ℝ, 0 ≤ eL → eL ≤ 1 →
      height_bound (quartic_coordinate A x) (64 * n) (eventual_branched_fiber_bound N n M)
          (auxiliary_error_bound (Fintype.card (L ≃ₐ[ℚ] L)) n (eventual_branched_fiber_bound N n M)
            (h * W * h_arg_60 + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
              (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x))
            (x ^ c₀) h ν (ultrafilter_element_weight w₀ ϖ) eL) (x ^ c₀) ≤
        h * complex_parameter_condition_1 * lq + K₀ * h * n ^ 2 *
          (1000 * Fintype.card (L ≃ₐ[ℚ] L) * (|C| + smooth_mollifier_commutator_deriv_bound w₀ ϖ + |ultrafilter_element_weight w₀ ϖ| + 1) * Real.log n +
            δ * Real.log x) := by
  classical
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) := by exact_mod_cast Fintype.card_pos
  have commute_adjoin_of_commute_pow : 0 ≤ smooth_mollifier_commutator_deriv_bound w₀ ϖ := by
    unfold smooth_mollifier_commutator_deriv_bound
    have : 0 ≤ Real.log (max (algebraic_integer_scale w₀ ϖ) 4) :=
      Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
    linarith
  have hc0 : 0 < 32 * (δ / 488) / (13 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ)) := by positivity
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1
    ((isLittleO_log_rpow_rpow_atTop (3 : ℝ) theta_pos_1).bound hc0)
  refine ⟨max (max x₁ 3) (max (max (Real.exp (1 / ϑ))
    ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) / (128 * (δ / 488))))
    (max ((4 * A + 28) / (δ / 488)) (5 * |ultrafilter_element_weight w₀ ϖ| / (δ / 488)))), ?_⟩
  intro x hx n hn1 hxn h_arg_8296 N M hN hM hPa W complex_parameter_condition_1 K₀ h_ne_zero_699 h_le_5096 hK h_cont_42 h h_le_3732 h_mem_2369 lq h_arg_60 h_loc_10040 h_le_5399
    h_arg_7864 h_arg_13972 ν h_loc_5653 h_le_6071 eL h_le_261 h_le_4183
  have hxa := le_trans (le_max_left _ _) hx
  have hxb := le_trans (le_max_right _ _) hx
  have h_le_5878 : x₁ ≤ x := le_trans (le_max_left _ _) hxa
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hxa
  have hxc := le_trans (le_max_left _ _) hxb
  have hxd := le_trans (le_max_right _ _) hxb
  have hxe : Real.exp (1 / ϑ) ≤ x := le_trans (le_max_left _ _) hxc
  have h_loc_18594 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) / (128 * (δ / 488)) ≤ x :=
    le_trans (le_max_right _ _) hxc
  have hxA : (4 * A + 28) / (δ / 488) ≤ x := le_trans (le_max_left _ _) hxd
  have h_le_7665 : 5 * |ultrafilter_element_weight w₀ ϖ| / (δ / 488) ≤ x := le_trans (le_max_right _ _) hxd
  rw [div_le_iff₀ (by positivity)] at h_loc_18594 hxA h_le_7665
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have h_loc_23286 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have h_le_3136 : 1 / ϑ ≤ Real.log x := by
    rw [← Real.log_exp (1 / ϑ)]; exact Real.log_le_log (Real.exp_pos _) hxe
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have form_nonneg_of_mem : (0 : ℝ) < n := by linarith
  have h_le_4945 : 1 ≤ Real.log n := by
    have h1 : Real.log (x ^ ϑ) ≤ Real.log n := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hxn
    rw [Real.log_rpow hx0] at h1
    have h2 : ϑ * (1 / ϑ) ≤ ϑ * Real.log x := mul_le_mul_of_nonneg_left h_le_3136 theta_pos_1.le
    rw [mul_one_div_cancel theta_pos_1.ne'] at h2
    linarith
  have hlo : 13 / 32 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log x ^ 3 ≤ δ / 488 * n := by
    have h1 := hx₁ x h_le_5878
    have spe_100 : Real.log x ^ (3 : ℝ) = Real.log x ^ (3 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (Real.log x) 3
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _), spe_100] at h1
    have h2 : Real.log x ^ 3 ≤ 32 * (δ / 488) / (13 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ)) * n :=
      (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left hxn hc0.le))
    calc 13 / 32 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log x ^ 3
        ≤ 13 / 32 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
          (32 * (δ / 488) / (13 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ)) * n) := by gcongr
      _ = δ / 488 * n := by field_simp
  have hP1 : (1 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul (Nat.mul_le_mul hN hn1) hM : 1 * 1 * 1 ≤ N * n * M)
  have h_loc_14536 : ((N * n * M : ℕ) : ℝ) ≤ x ^ c₀ := by
    refine hPa.trans (Real.rpow_le_rpow_of_exponent_le hx1 ?_)
    linarith [le_abs_self aQ]
  have hxS : x ≤ x ^ c₀ := by
    conv_lhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [abs_nonneg aQ])
  have h_le_1057 : 1024 * x ^ 7 ≤ (2 : ℝ) ^ quartic_coordinate A x := by
    have h1 := polynomial_le_two_pow_quartic hA hx1
    have h2 : x ^ (7 : ℝ) ≤ x ^ (2 * A + 7) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h3 : x ^ (7 : ℝ) = x ^ (7 : ℕ) := by exact_mod_cast Real.rpow_natCast x 7
    rw [h3] at h2; linarith
  have hg : (quartic_coordinate A x : ℝ) ≤ (4 * A + 25) * x := by
    have h1 := quartic_coordinate_le_log hA hx1
    have h2 : Real.logb 2 x ≤ 2 * x := by
      rw [Real.logb]
      have exc_100 : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h_le_2154 : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
      rw [div_le_iff₀ (by linarith)]
      have h4 := mul_lt_mul_of_pos_left exc_100 (by linarith : (0 : ℝ) < 2 * x)
      linarith only [h4, h_le_2154]
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 2 * A + 7)
    linarith only [h1, h3, hx1]
  have hg0 : (0 : ℝ) ≤ (quartic_coordinate A x : ℝ) := Nat.cast_nonneg _
  have hnp : ((extension_degree_bound_in_two_parameters (Fintype.card (L ≃ₐ[ℚ] L)) n : ℕ) : ℝ) =
      26 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * n * (50 * n + 1) := by
    have h2 : commute_or_bounded_common_multiple n * (commute_or_bounded_common_multiple n + 1) / 2 = 25 * n * (50 * n + 1) := by
      unfold commute_or_bounded_common_multiple; exact Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
    unfold extension_degree_bound_in_two_parameters; rw [h2]; unfold commute_or_bounded_common_multiple; push_cast; ring
  have h_loc_12586 : ((eventual_branched_fiber_bound N n M : NNReal) : ℝ) = (Real.sqrt ((N * n * M : ℕ) : ℝ))⁻¹ := by
    unfold eventual_branched_fiber_bound
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (by linarith) _), Real.rpow_neg (by linarith),
      Real.sqrt_eq_rpow]
  unfold height_bound auxiliary_error_bound
  rw [h_loc_12586, hnp]
  rw [hnp] at h_cont_42
  simp only [div_inv_eq_mul]
  simp only [commute_or_bounded_common_multiple, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_pow]
    at h_cont_42 hK hP1 h_loc_14536 h_le_5096 ⊢
  have hss : Real.sqrt ((N : ℝ) * n * M) * Real.sqrt ((N : ℝ) * n * M) = (N : ℝ) * n * M :=
    Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ Real.sqrt ((N : ℝ) * n * M) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hP1
  generalize hcc : ultrafilter_element_weight w₀ ϖ = cc at *
  generalize h_arg_7454 : smooth_mollifier_commutator_deriv_bound w₀ ϖ = valuation_comap_is_equiv at *
  generalize hsg : Real.sqrt ((N : ℝ) * n * M) = s at *
  generalize h_le_6047 : (N : ℝ) * n * M = P at *
  generalize con_105 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = d at *
  generalize h_le_1198 : (2 : ℝ) ^ quartic_coordinate A x = T at *
  generalize h_mem_2392 : x ^ c₀ = S at *
  generalize hgg : (quartic_coordinate A x : ℝ) = g at *
  generalize exists_homogeneous_specialization : (n : ℝ) = m at *
  clear hx hxa hxb hxc hxd hx₁ hc0 h_loc_12586 hxe h_le_3136 h_le_5878 h_arg_8296
  have hm : (1 : ℝ) ≤ m := hn
  have hm0 : (0 : ℝ) < m := by linarith only [hm]
  have hs0 : (0 : ℝ) < s := by linarith only [hs1]
  have hP0 : (0 : ℝ) < P := by linarith only [hP1]
  have has_matrix_derivative_at_ratio : (0 : ℝ) < d := by linarith only [exists_normalized_moment_derivative]
  have adj_101 : (0 : ℝ) < T := by have := pow_pos hx0 7; linarith only [this, h_le_1057]
  have hS1 : (1 : ℝ) ≤ S := by linarith only [hxS, hx1]
  have hS0 : (0 : ℝ) < S := by linarith only [hS1]
  have log_height_linear_family : (0 : ℝ) < h := by linarith only [h_le_3732]
  have h_lt_1202 : (0 : ℝ) ≤ lq := by have := pow_pos hx0 2; linarith only [this, h_loc_10040]
  have h_le_1153 : 0 ≤ Real.log m := by linarith only [h_le_4945]
  have hsP : s ≤ P := by
    have := mul_le_mul_of_nonneg_left hs1 hs0.le; linarith only [this, hss]
  have hε : (0 : ℝ) < δ / 488 := by positivity
  have evr_100 : h * lq * (d * P * (50 * m + 1) * (4 * m)) ≤
      P * (50 * m + 1) * T * h * m ^ 2 * (δ / 488) := by
    have h_loc_6051 : x ≤ x ^ 5 := le_self_pow₀ hx1 (by norm_num)
    have com_109 : d ≤ 128 * (δ / 488) * x ^ 5 := by
      have := mul_le_mul_of_nonneg_right h_loc_6051 (by positivity : (0 : ℝ) ≤ 128 * (δ / 488))
      linarith only [this, h_loc_18594]
    have differential_norm_bound : 8 * x ^ 2 * d ≤ 8 * x ^ 2 * (128 * (δ / 488) * x ^ 5) :=
      mul_le_mul_of_nonneg_left com_109 (by positivity)
    have h_le_300 : 1024 * x ^ 7 * (δ / 488) ≤ T * (δ / 488) := mul_le_mul_of_nonneg_right h_le_1057 hε.le
    have h_loc_19926 : 8 * x ^ 2 * (128 * (δ / 488) * x ^ 5) = 1024 * x ^ 7 * (δ / 488) := by ring
    have ring_differentiability : lq * d ≤ 2 * x ^ 2 * d := mul_le_mul_of_nonneg_right h_le_5399 has_matrix_derivative_at_ratio.le
    have h_le_1758 : T * (δ / 488) ≤ T * (δ / 488) * m := le_mul_of_one_le_right (by positivity) hm
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : lq * d * 4 ≤ T * (δ / 488) * m := by linarith only [differential_norm_bound, h_le_300, h_loc_19926, ring_differentiability, h_le_1758]
    calc h * lq * (d * P * (50 * m + 1) * (4 * m))
        = (h * P * (50 * m + 1) * m) * (lq * d * 4) := by ring
      _ ≤ (h * P * (50 * m + 1) * m) * (T * (δ / 488) * m) :=
          mul_le_mul_of_nonneg_left ad_mul_vec_eq_inclusion_mul_ad_mul_projection (by positivity)
      _ = P * (50 * m + 1) * T * h * m ^ 2 * (δ / 488) := by ring
  have h_loc_1940 : 0 ≤ valuation_comap_is_equiv * m + Real.log x ^ 3 :=
    add_nonneg (mul_nonneg commute_adjoin_of_commute_pow hm0.le) (pow_nonneg (by linarith only [h_loc_23286]) 3)
  have blm_100 : 13 / 32 * d * (50 * m + 1) * T * h * W * (valuation_comap_is_equiv * m + Real.log x ^ 3) ≤
      P * (50 * m + 1) * T * h * m ^ 2 * (13 / 32 * d * valuation_comap_is_equiv + δ / 488) := by
    have tez_100 : 13 / 32 * d * (50 * m + 1) * T * h * W * (valuation_comap_is_equiv * m + Real.log x ^ 3) ≤
        13 / 32 * d * (50 * m + 1) * T * h * (P * m) * (valuation_comap_is_equiv * m + Real.log x ^ 3) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_le_5096 (by positivity)) h_loc_1940
    have twm_100 := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ P * (50 * m + 1) * T * h * m)
    linarith only [tez_100, twm_100]
  have hTs : T / (64 * m) * s ≤ P * (50 * m + 1) * T * m ^ 2 := by
    have t1 : T / (64 * m) ≤ T := div_le_self adj_101.le (by linarith only [hm])
    have t2 : 1 ≤ (50 * m + 1) * m ^ 2 :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hm]) (one_le_pow₀ hm)
    calc T / (64 * m) * s ≤ T * P := mul_le_mul t1 hsP hs0.le adj_101.le
      _ ≤ T * P * ((50 * m + 1) * m ^ 2) := le_mul_of_one_le_right (by positivity) t2
      _ = P * (50 * m + 1) * T * m ^ 2 := by ring
  have hY : S ^ 30 + S ^ 31 + S ^ 40 + g * S ^ 46 ≤ δ / 488 * h := by
    have p1 : S ^ 30 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have p2 : S ^ 31 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have projection_eq_of_bracket_eq_zero : S ^ 40 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have transpose_mul_form_eq_form_mul : S ^ 48 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
    have bracket_quadratic_form_le : g * S ^ 46 ≤ (4 * A + 25) * S * S ^ 46 :=
      mul_le_mul_of_nonneg_right (hg.trans (mul_le_mul_of_nonneg_left hxS (by linarith only [hA])))
        (by positivity)
    have q0 : x * (δ / 488) ≤ δ / 488 * S := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hxS hε.le
    have definable_formula_exists_arrays : (4 * A + 28) * S ^ 47 ≤ δ / 488 * S * S ^ 47 :=
      mul_le_mul_of_nonneg_right (hxA.trans q0) (by positivity)
    have e1 : (4 * A + 25) * S * S ^ 46 = (4 * A + 25) * S ^ 47 := by ring
    have e2 : δ / 488 * S * S ^ 47 = δ / 488 * S ^ 48 := by ring
    have eva_104 : δ / 488 * S ^ 48 ≤ δ / 488 * h := mul_le_mul_of_nonneg_left (transpose_mul_form_eq_form_mul.trans h_mem_2369) hε.le
    linarith only [p1, p2, projection_eq_of_bracket_eq_zero, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, e1, e2]
  have h_mem_1528 : 0 ≤ S ^ 30 + S ^ 31 + S ^ 40 + g * S ^ 46 := by positivity
  have par_102 : T / (64 * m) * s * (S ^ 30 + S ^ 31 + S ^ 40 + g * S ^ 46) ≤
      P * (50 * m + 1) * T * h * m ^ 2 * (δ / 488) := by
    calc _ ≤ (P * (50 * m + 1) * T * m ^ 2) * (δ / 488 * h) :=
          mul_le_mul hTs hY h_mem_1528 (by positivity)
      _ = _ := by ring
  have hy1 : 1 ≤ 2 * h * S ^ 5 * s := by
    have h0 : 1 ≤ S ^ 5 := one_le_pow₀ hS1
    have h1 : 1 ≤ h * S ^ 5 := one_le_mul_of_one_le_of_one_le h_le_3732 h0
    have h2 : 1 ≤ h * S ^ 5 * s := one_le_mul_of_one_le_of_one_le h1 hs1
    linarith only [h2]
  have h_loc_24386 : 0 ≤ h * s * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 * s) :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) (Real.log_nonneg hy1))
  have hq : (ν + 3 * eL + 2) ^ 2 ≤ 4050 * d * m ^ 4 := by
    have hdm : 1 ≤ d * m ^ 4 := one_le_mul_of_one_le_of_one_le exists_normalized_moment_derivative (one_le_pow₀ hm)
    nlinarith only [sq_nonneg (ν - (3 * eL + 2)), mul_nonneg h_le_261 (by linarith only [h_le_4183] : (0 : ℝ) ≤ 1 - eL), h_le_4183, h_le_261, h_le_6071, hdm]
  have hr : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt log_height_linear_family.le
  have h_le_718 : S ^ 25 ≤ Real.sqrt h := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ S ^ 25)]
    exact Real.sqrt_le_sqrt (by calc (S ^ 25) ^ 2 = S ^ 50 := by ring
                                   _ ≤ h := h_mem_2369)
  have h_loc_7344 : Real.log (2 * h * S ^ 5 * s) ≤ 2 * (Real.sqrt h * S ^ 4) := by
    have hy0 : 0 < 2 * h * S ^ 5 * s := by linarith only [hy1]
    have l1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hy0)
    rw [Real.log_sqrt hy0.le] at l1
    have exists_square_decomposition_of_quartic : Real.sqrt (2 * h * S ^ 5 * s) ≤ Real.sqrt h * S ^ 4 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt h * S ^ 4)]
      apply Real.sqrt_le_sqrt
      have e : (Real.sqrt h * S ^ 4) ^ 2 = h * S ^ 8 := by
        rw [mul_pow, Real.sq_sqrt log_height_linear_family.le]; ring
      rw [e]
      have u0 : 2 * s ≤ S * S := mul_le_mul (by linarith only [hxS, hx3] : (2 : ℝ) ≤ S) (hsP.trans h_loc_14536) hs0.le hS0.le
      have u1 := mul_le_mul_of_nonneg_left u0 (by positivity : (0 : ℝ) ≤ S ^ 5)
      have mem_subfield_of_algebraic_sequence : S ^ 7 ≤ S ^ 8 := pow_le_pow_right₀ hS1 (by norm_num)
      have triple_sub_one_mul_eq_zero : S ^ 5 * (S * S) = S ^ 7 := by ring
      have u4 := mul_le_mul_of_nonneg_left (show S ^ 5 * (2 * s) ≤ S ^ 8 by linarith only [u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero]) log_height_linear_family.le
      linarith only [u4]
    linarith only [l1, exists_square_decomposition_of_quartic]
  have h_le_7784 : |cc| * (S ^ 5 * Real.log (2 * h * S ^ 5 * s)) ≤ δ / 488 * h := by
    have v1 : |cc| * (S ^ 5 * Real.log (2 * h * S ^ 5 * s)) ≤
        |cc| * (S ^ 5 * (2 * (Real.sqrt h * S ^ 4))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_loc_7344 (by positivity)) (abs_nonneg _)
    have v2 : 2 * |cc| ≤ δ / 488 * S := by
      have := mul_le_mul_of_nonneg_right hxS hε.le
      linarith only [this, h_le_7665, abs_nonneg cc]
    have v3 : S ^ 10 ≤ Real.sqrt h := (pow_le_pow_right₀ hS1 (by norm_num)).trans h_le_718
    have le_mul_pow_succ_of_div_le : 2 * |cc| * S ^ 9 ≤ δ / 488 * S ^ 10 := by
      have := mul_le_mul_of_nonneg_right v2 (by positivity : (0 : ℝ) ≤ S ^ 9)
      calc 2 * |cc| * S ^ 9 ≤ δ / 488 * S * S ^ 9 := this
        _ = δ / 488 * S ^ 10 := by ring
    have integer_height_one_prime : δ / 488 * S ^ 10 * Real.sqrt h ≤ δ / 488 * Real.sqrt h * Real.sqrt h :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v3 hε.le) (Real.sqrt_nonneg h)
    have v6 := mul_le_mul_of_nonneg_right le_mul_pow_succ_of_div_le (Real.sqrt_nonneg h)
    have hr' : δ / 488 * Real.sqrt h * Real.sqrt h = δ / 488 * h := by rw [mul_assoc, hr]
    have field_condition_of_matrix_valuation : |cc| * (S ^ 5 * (2 * (Real.sqrt h * S ^ 4))) = 2 * |cc| * S ^ 9 * Real.sqrt h := by ring
    linarith only [v1, integer_height_one_prime, v6, hr', field_condition_of_matrix_valuation]
  have h_loc_2741 : T / (64 * m) * s * (|cc| * (S ^ 5 * Real.log (2 * h * S ^ 5 * s))) ≤
      P * (50 * m + 1) * T * m ^ 2 * (δ / 488 * h) :=
    mul_le_mul hTs h_le_7784 (mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (Real.log_nonneg hy1)))
      (by positivity)
  have h_loc_24290 : T / (64 * m) * s * (|cc| * (h * s * (ν + 3 * eL + 2) ^ 2)) ≤
      P * (50 * m + 1) * T * h * m ^ 2 * (81 / 64 * d * |cc|) := by
    have map_zeta_ratio_inv_action : T / (64 * m) * s * (|cc| * (h * s * (ν + 3 * eL + 2) ^ 2)) =
        T * P * |cc| * h * (ν + 3 * eL + 2) ^ 2 / (64 * m) := by rw [← hss]; ring
    have determinant_product_equations_of_fintype : T * P * |cc| * h * (ν + 3 * eL + 2) ^ 2 / (64 * m) ≤
        T * P * |cc| * h * (4050 * d * m ^ 4) / (64 * m) := by gcongr
    have unit_equation_ratio_height_le : T * P * |cc| * h * (4050 * d * m ^ 4) / (64 * m) =
        4050 / 64 * (T * P * |cc| * h * d * m ^ 3) := by field_simp
    have four_tuple_coordinates : 0 ≤ T * P * |cc| * h * d * m ^ 2 := by positivity
    rw [map_zeta_ratio_inv_action]; linarith only [determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates]
  have h_le_205 : 13 / 32 * d * (50 * m + 1) * T * W ≤ complex_parameter_condition_1 + d * P * (50 * m + 1) * (4 * m) := by
    have e : T / (64 * m) * (26 * d * m * (50 * m + 1)) * W = 13 / 32 * d * (50 * m + 1) * T * W := by
      field_simp; ring
    linarith only [h_cont_42, e]
  have m1 := mul_le_mul_of_nonneg_left h_le_205 (by positivity : (0 : ℝ) ≤ h * lq)
  have dot_product_singleton_words := mul_le_mul_of_nonneg_left h_arg_13972
    (by positivity : (0 : ℝ) ≤ 13 / 32 * d * (50 * m + 1) * T * h * W)
  have h_loc_20400 := mul_le_mul_of_nonneg_right (le_abs_self cc) h_loc_24386
  have h_loc_4503 := mul_le_mul_of_nonneg_left h_loc_20400 (by positivity : (0 : ℝ) ≤ T / (64 * m) * s)
  have f1 := mul_le_mul_of_nonneg_left h_le_4945 (by positivity : (0 : ℝ) ≤ d * valuation_comap_is_equiv)
  have f2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C) h_le_1153) has_matrix_derivative_at_ratio.le
  have map_ring_bifiltration_exp_mul_exp := mul_le_mul_of_nonneg_left h_le_4945 (by positivity : (0 : ℝ) ≤ d * |cc|)
  have lie_bracket_matrix_intertwine := mul_le_mul_of_nonneg_left h_loc_23286 hε.le
  have g1 : 0 ≤ d * valuation_comap_is_equiv * Real.log m := mul_nonneg (by positivity) h_le_1153
  have g2 : 0 ≤ d * |C| * Real.log m := mul_nonneg (by positivity) h_le_1153
  have lift_compatibility_of_intertwining : 0 ≤ d * |cc| * Real.log m := mul_nonneg (by positivity) h_le_1153
  have level_subgroup_of_matrix_and_polynomial : 0 ≤ d * Real.log m := mul_nonneg has_matrix_derivative_at_ratio.le h_le_1153
  have polynomial_bound_of_joint_filtration : 0 ≤ δ * Real.log x := mul_nonneg hδ.le (by linarith)
  have int_109 : 13 / 32 * d * valuation_comap_is_equiv + 13 / 32 * d * C * Real.log m + 81 / 64 * d * |cc| +
      13 / 32000 * δ * Real.log x + 4 * (δ / 488) ≤
      (1000 * d * (|C| + valuation_comap_is_equiv + |cc| + 1) * Real.log m + δ * Real.log x) / 61 := by
    linarith only [f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration]
  have hWp : 0 ≤ 1000 * d * (|C| + valuation_comap_is_equiv + |cc| + 1) * Real.log m + δ * Real.log x :=
    add_nonneg (mul_nonneg (by positivity) h_le_1153) polynomial_bound_of_joint_filtration
  have finite_log_norm_support := mul_le_mul_of_nonneg_left int_109 (by positivity : (0 : ℝ) ≤ P * (50 * m + 1) * T * h * m ^ 2)
  have hB : P * (50 * m + 1) * T * h * m ^ 2 / 61 ≤ K₀ * h * m ^ 2 := by
    have := mul_le_mul_of_nonneg_right hK (by positivity : (0 : ℝ) ≤ h * m ^ 2)
    linarith only [this]
  have iterate_growth_of_polynomial_relation := mul_le_mul_of_nonneg_right hB hWp
  have spe_100 : 13 / 32 * d * (50 * m + 1) * T *
      (P * h * m ^ 2 * (C * Real.log m + δ / (1000 * d) * Real.log x)) =
      P * (50 * m + 1) * T * h * m ^ 2 *
        (13 / 32 * d * C * Real.log m + 13 / 32000 * δ * Real.log x) := by
    field_simp; ring
  have h_ne_zero_1215 : s ≠ 0 := hs0.ne'
  have h_loc_24250 : m ≠ 0 := hm0.ne'
  calc _ = 13 / 32 * d * (50 * m + 1) * T * (h * W * h_arg_60) +
        13 / 32 * d * (50 * m + 1) * T *
          (P * h * m ^ 2 * (C * Real.log m + δ / (1000 * d) * Real.log x)) +
        T / (64 * m) * s * (S ^ 30 + S ^ 31 + S ^ 40 + g * S ^ 46) +
        T / (64 * m) * s * (cc * (h * s * (ν + 3 * eL + 2) ^ 2 +
          S ^ 5 * Real.log (2 * h * S ^ 5 * s))) := by
        field_simp; ring
    _ ≤ _ := by
        linarith only [m1, dot_product_singleton_words, evr_100, blm_100, spe_100, par_102, h_loc_4503, h_loc_24290, h_loc_2741, finite_log_norm_support, iterate_growth_of_polynomial_relation]

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.local_sum_add_base_le_bound
