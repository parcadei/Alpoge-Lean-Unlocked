module

public import P.EqZeroOfGridVanishing_M91130
public import P.AuxiliaryProductPowLeExp_M68864
public import P.UltrascalePowerBoundsMono_M20950

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.FiniteLogSums

open com_125 ComplexLogarithm

theorem log_scale_bounds_1 {ce c : ℕ} {B x h : ℝ} {sc : RationalUltrascale} (hx : 1 ≤ x) (hc : c ≠ 0)
    (hS : FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h) :
    1 ≤ sc.T ∧ x ≤ sc.T ∧ sc.T ≤ h ∧ 1 ≤ h * sc.T ∧ 0 ≤ Real.log sc.Y ∧
      c * Real.log (h * sc.T) ≤ Real.log sc.Y ∧ Real.log sc.T ≤ Real.log (h * sc.T) ∧
      c * Real.log x ≤ Real.log sc.T ∧ (sc.n : ℝ) ≤ x + 1 := by
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_6446 : x ≤ sc.T := (le_self_pow₀ hx hc).trans hS.hundred_le_thirtieth_power
  have h_loc_2794 : sc.T ≤ h := (le_self_pow₀ pol_110 hc).trans hS.scale_pow_le_2
  have h_loc_7722 : 1 ≤ h * sc.T := by nlinarith
  have h_le_6472 : sc.lo ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have := sc.ω.sum_fiber_eq_sum_sigma
      rw [h0, Finset.sum_empty] at this
      norm_num at this
    exact (sc.exists_computable_growth_exponent P hP).1.trans (sc.exists_computable_growth_exponent P hP).2
  have h_le_1780 : 1 ≤ sc.lo := (one_le_pow₀ h_loc_7722).trans hS.lower_scale_ge
  have hx0 : 0 < x := by linarith
  refine ⟨pol_110, h_loc_6446, h_loc_2794, h_loc_7722, Real.log_nonneg (by linarith), ?_, Real.log_le_log adj_101 (by nlinarith), ?_, ?_⟩
  · rw [← Real.log_pow]; exact Real.log_le_log (pow_pos (by linarith) _) (hS.lower_scale_ge.trans h_le_6472)
  · rw [← Real.log_pow]; exact Real.log_le_log (pow_pos hx0 _) hS.hundred_le_thirtieth_power
  · have h2 : (sc.n : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast hS.scale_error_le_fourth_pow
    linarith [Nat.ceil_lt_add_one hx0.le]

theorem finite_ball_admissible_scale_and_beta_bounds {ce c c₀ : ℕ} {B x h η h_arg_1937 h_arg_4863 M a : ℝ} {sc : RationalUltrascale} (hS : FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h)
    (hh : 0 < h) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 50) (hx : 16 ≤ x) (h_le_2899 : 1 ≤ Real.log x) (h_lt_236 : 0 < h_arg_4863)
    (h_le_8848 : h_arg_4863 ≤ M) (integral_polynomial_hypothesis_of_aux_conditions : M * Real.log x + 3 ≤ x) (h_le_1717 : η⁻¹ ≤ x ^ |a|) (h_arg_4158 : 0 ≤ h_arg_1937)
    (h_loc_20308 : h_arg_1937 ≤ h_arg_4863 * Real.log x) (h_arg_13485 : c₀ ≤ c) (h_loc_17041 : (c₀ : ℝ) + h_arg_4863 + 1 ≤ c) (hme_107 : |a| + 1 ≤ c) :
    AdmissibleScale c₀ sc (finite_ball_parameters h η hh hη complex_coordinates ⌈h_arg_1937 / η⌉₊ ⌈Real.log 2 / η⌉₊) sc.T ∧
      (finite_ball_parameters h η hh hη complex_coordinates ⌈h_arg_1937 / η⌉₊ ⌈Real.log 2 / η⌉₊).β⁻¹ ≤ sc.τ ∧
      ((finite_ball_parameters h η hh hη complex_coordinates ⌈h_arg_1937 / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ c₀ ≤ sc.G := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h_le_5496 := Nat.cast_nonneg (α := ℝ) c₀
  have hc0 : c ≠ 0 := by
    rintro rfl
    norm_num at h_loc_17041
    linarith
  have hS0 := ExtendedRiemannHypothesis_1.CutOutInWeight_1.LatticeSpanningWitness.ultrascale_power_bounds_mono_1 hx1 h_arg_13485 hS
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_6446 : x ≤ sc.T := (le_self_pow₀ hx1 hc0).trans hS.hundred_le_thirtieth_power
  have h_loc_15969 : x ^ (c : ℝ) ≤ sc.T := by rw [Real.rpow_natCast]; exact hS.hundred_le_thirtieth_power
  have hrp : ∀ {y z : ℝ}, y ≤ z → x ^ y ≤ x ^ z := fun h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_loc_12180 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
  have h_le_7183 : 0 ≤ Real.log x := by linarith
  set kl : ℕ := ⌈h_arg_1937 / η⌉₊ with exists_compatible_local_transform
  set linear_approximation_filter : ℕ := ⌈Real.log 2 / η⌉₊ with h_loc_10353
  have h_ne_223 : (kl : ℝ) ≤ h_arg_1937 / η + 1 := (Nat.ceil_lt_add_one (div_nonneg h_arg_4158 hη.le)).le
  have h_loc_19720 : (linear_approximation_filter : ℝ) ≤ Real.log 2 / η + 1 := (Nat.ceil_lt_add_one (div_nonneg hL2.le hη.le)).le
  have h_loc_8209 : (kl : ℝ) * η ≤ h_arg_4863 * Real.log x + 1 / 50 := by
    have h2 := mul_le_mul_of_nonneg_right h_ne_223 hη.le
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h2
    linarith
  have h_loc_22944 : (linear_approximation_filter : ℝ) * η ≤ Real.log 2 + 1 / 50 := by
    have h2 := mul_le_mul_of_nonneg_right h_loc_19720 hη.le
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h2
    linarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ t : ℝ, t ≤ h_arg_4863 * Real.log x + 1 → Real.exp t ≤ x ^ (h_arg_4863 + 1) := by
    intro t ht
    calc Real.exp t ≤ Real.exp (h_arg_4863 * Real.log x + 1) := Real.exp_le_exp.2 ht
      _ = x ^ h_arg_4863 * Real.exp 1 := by rw [Real.exp_add, Real.rpow_def_of_pos hx0, mul_comm (Real.log x)]
      _ ≤ x ^ h_arg_4863 * x :=
        mul_le_mul_of_nonneg_left (by linarith [Real.exp_one_lt_d9]) (Real.rpow_pos_of_pos hx0 _).le
      _ = x ^ (h_arg_4863 + 1) := (Real.rpow_add_one hx0.ne' h_arg_4863).symm
  have h_le_118 : x ^ (h_arg_4863 + 1) ≤ sc.T := (hrp (by linarith)).trans h_loc_15969
  have h_le_7393 : x ^ (h_arg_4863 + 1) ≤ sc.T ^ (c - c₀) := by
    have h1 : x ^ (h_arg_4863 + 1) ≤ x ^ ((c - c₀ : ℕ) : ℝ) := hrp (by push_cast [Nat.cast_sub h_arg_13485]; linarith)
    rw [Real.rpow_natCast] at h1
    exact h1.trans (pow_le_pow_left₀ hx0.le h_loc_6446 _)
  have h_le_8178 : Real.exp (kl * η) ≤ x ^ (h_arg_4863 + 1) := parabolic_lie_automorphism_exp_of_nilpotent_ad _ (by linarith)
  have h_loc_1360 : h * Real.exp (-(kl * η)) ≤ h := by
    have : Real.exp (-((kl : ℝ) * η)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) kl) hη.le; linarith)
    nlinarith
  have h_ne_zero_1056 : 0 < h * Real.exp (-(kl * η)) := mul_pos hh (Real.exp_pos _)
  have h_loc_22088 : sc.T ^ c₀ ≤ h * Real.exp (-(kl * η)) := by
    have h1 : sc.T ^ c₀ * sc.T ^ (c - c₀) = sc.T ^ c := by rw [← pow_add, Nat.add_sub_cancel' h_arg_13485]
    have h2 : sc.T ^ c₀ * Real.exp (kl * η) ≤ h :=
      calc sc.T ^ c₀ * Real.exp (kl * η) ≤ sc.T ^ c₀ * sc.T ^ (c - c₀) :=
            mul_le_mul_of_nonneg_left (h_le_8178.trans h_le_7393) (pow_nonneg adj_101.le _)
        _ = sc.T ^ c := h1
        _ ≤ h := hS.scale_pow_le_2
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact h2
  have h_mem_2083 : (h * Real.exp (-(kl * η)) * sc.T) ^ c₀ ≤ (h * sc.T) ^ c₀ :=
    pow_le_pow_left₀ (mul_pos h_ne_zero_1056 adj_101).le (mul_le_mul_of_nonneg_right h_loc_1360 adj_101.le) _
  have h_le_363 : (((kl + linear_approximation_filter : ℕ) : ℝ)) ≤ sc.T := by
    have h3 : h_arg_1937 / η ≤ h_arg_4863 * Real.log x * x ^ |a| := by
      rw [div_eq_mul_inv]
      exact mul_le_mul h_loc_20308 h_le_1717 (inv_nonneg.2 hη.le) (mul_nonneg h_lt_236.le h_le_7183)
    have h4 : Real.log 2 / η ≤ x ^ |a| := by
      rw [div_eq_mul_inv]
      have hi := inv_nonneg.2 hη.le
      have := mul_le_mul_of_nonneg_right h_loc_12180.le hi
      linarith
    have h_le_6105 : 1 ≤ x ^ |a| := Real.one_le_rpow hx1 (abs_nonneg a)
    have h5 : x ^ |a| * x ≤ sc.T := by
      rw [← Real.rpow_add_one hx0.ne']; exact (hrp (by linarith)).trans h_loc_15969
    have abv_100 : h_arg_4863 * Real.log x * x ^ |a| ≤ M * Real.log x * x ^ |a| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_le_8848 h_le_7183) (by linarith)
    have h7 : (M * Real.log x + 3) * x ^ |a| ≤ x * x ^ |a| := mul_le_mul_of_nonneg_right integral_polynomial_hypothesis_of_aux_conditions (by linarith)
    push_cast
    linarith
  have h_loc_12435 : Real.exp (((kl + linear_approximation_filter : ℕ) : ℝ) * η) ≤ sc.T := (parabolic_lie_automorphism_exp_of_nilpotent_ad _ (by push_cast; linarith)).trans h_le_118
  have h_mem_1684 : (h * Real.exp (-(kl * η)))⁻¹ ≤ sc.τ := by
    rw [mul_inv, Real.exp_neg, inv_inv]
    calc h⁻¹ * Real.exp (kl * η) ≤ h⁻¹ * sc.T :=
          mul_le_mul_of_nonneg_left (h_le_8178.trans h_le_118) (inv_nonneg.2 hh.le)
      _ = sc.T * h⁻¹ := mul_comm _ _
      _ ≤ sc.τ := hS.scale_mul_inv_le_tau
  refine ⟨?_, h_mem_1684, h_mem_2083.trans hS0.bound_eq_trans⟩
  unfold AdmissibleScale
  exact ⟨h_le_363, h_loc_12435, h_loc_22088, h_mem_2083.trans hS0.lower_scale_ge, h_mem_2083.trans hS0.bound_trans_eq, hS0.valuation_identity, hS0.thin, hS0.scale_bounds_1⟩

theorem derivation_vanishes_on_generated_field {A h_arg_4863 CartierOperator ℓ scaled_corrections_mem_valuation_subring BinaryPolynomial_1 has_maximal_galois_displacement weighted_value_condition adjoint_relation_of_local_coordinates ValuationIdeal_1 : ℝ} {k₁ u : ℕ} (hA : A = |CartierOperator| + 2 * h_arg_4863 + 4) (h_lt_236 : 0 < h_arg_4863)
    (h_ne_zero_134 : 0 ≤ ℓ) (h_le_6428 : (A + 5) * Real.log 2 ≤ ℓ) (val_151 : A ≤ k₁) (valuation_condition_of_analytic_hypotheses : (k₁ : ℝ) ≤ A + 1)
    (hu1 : ℓ ≤ u * Real.log 2) (hu2 : (u : ℝ) * Real.log 2 ≤ ℓ + Real.log 2)
    (hP1 : scaled_corrections_mem_valuation_subring ≤ Real.exp ((1 + h_arg_4863) * ℓ)) (hP2 : BinaryPolynomial_1 ≤ Real.exp ((2 + 2 * h_arg_4863) * ℓ))
    (h_loc_3705 : has_maximal_galois_displacement ≤ Real.exp (ℓ / 8)) (h_le_3344 : weighted_value_condition ≤ Real.exp (ℓ / 8)) (adj_101 : adjoint_relation_of_local_coordinates ≤ Real.exp (ℓ / 8))
    (h_ne_zero_1243 : ValuationIdeal_1 ≤ Real.exp (ℓ / 8)) (h_arg_10642 : 0 ≤ BinaryPolynomial_1) (h_le_5239 : 0 ≤ has_maximal_galois_displacement) (h_loc_20573 : 0 ≤ weighted_value_condition) (h_arg_13899 : 0 ≤ adjoint_relation_of_local_coordinates) :
    ((k₁ : ℝ) + 3) * (u * Real.log 2) ≤ (A + 7) * ℓ ∧
      ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) = Real.exp (((k₁ : ℝ) + 3) * (u * Real.log 2)) ∧
      BinaryPolynomial_1 * weighted_value_condition * adjoint_relation_of_local_coordinates ≤ ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) ∧
      scaled_corrections_mem_valuation_subring * adjoint_relation_of_local_coordinates ≤ ((2 ^ (k₁ * u) : ℕ) : ℝ) ∧
      ((2 ^ (k₁ * u) : ℕ) : ℝ) * ValuationIdeal_1 ≤ ((2 ^ (k₁ * u + u) : ℕ) : ℝ) ∧
      ((2 ^ (k₁ * u + u) : ℕ) : ℝ) * ValuationIdeal_1 ≤ ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) ∧
      ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) * has_maximal_galois_displacement * weighted_value_condition * adjoint_relation_of_local_coordinates ≤ ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) := by
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_le_8281 : 0 ≤ (u : ℝ) * Real.log 2 := by positivity
  have ten_101 : ∀ j : ℕ, ((2 ^ j : ℕ) : ℝ) = Real.exp (j * Real.log 2) := fun j => by
    push_cast; exact two_pow_eq_exp_log j
  have h_ne_zero_861 : 0 ≤ A := by rw [hA]; linarith [abs_nonneg CartierOperator]
  have h_loc_24641 : A * ℓ ≤ k₁ * (u * Real.log 2) := mul_le_mul val_151 hu1 h_ne_zero_134 (Nat.cast_nonneg _)
  have h_loc_4664 : ((k₁ : ℝ) + 3) * (u * Real.log 2) ≤ (A + 7) * ℓ := by
    have h1 : ((k₁ : ℝ) + 3) * (u * Real.log 2) ≤ (A + 4) * (ℓ + Real.log 2) :=
      mul_le_mul (by linarith) hu2 h_le_8281 (by linarith)
    nlinarith
  have log_size_le : ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) = Real.exp (((k₁ : ℝ) + 3) * (u * Real.log 2)) := by
    rw [ten_101]; congr 1; push_cast; ring
  have hE : ∀ (j : ℕ) (t : ℝ), t ≤ u * Real.log 2 →
      ((2 ^ j : ℕ) : ℝ) * Real.exp t ≤ ((2 ^ (j + u) : ℕ) : ℝ) := by
    intro j t ht
    rw [ten_101, ten_101, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  refine ⟨h_loc_4664, log_size_le, ?_, ?_, ?_, ?_, ?_⟩
  · rw [log_size_le]
    have h1 : (2 + 2 * h_arg_4863) * ℓ + ℓ / 8 + ℓ / 8 ≤ (A + 3) * ℓ := by rw [hA]; nlinarith [abs_nonneg CartierOperator]
    have h2 : (A + 3) * ℓ ≤ ((k₁ : ℝ) + 3) * (u * Real.log 2) := mul_le_mul (by linarith) hu1 h_ne_zero_134 (by linarith)
    calc BinaryPolynomial_1 * weighted_value_condition * adjoint_relation_of_local_coordinates ≤ Real.exp ((2 + 2 * h_arg_4863) * ℓ) * Real.exp (ℓ / 8) * Real.exp (ℓ / 8) :=
          mul_le_mul (mul_le_mul hP2 h_le_3344 h_loc_20573 (Real.exp_pos _).le) adj_101 h_arg_13899 (by positivity)
      _ = Real.exp ((2 + 2 * h_arg_4863) * ℓ + ℓ / 8 + ℓ / 8) := by simp only [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  · rw [ten_101]
    have h1 : (1 + h_arg_4863) * ℓ + ℓ / 8 ≤ A * ℓ := by rw [hA]; nlinarith [abs_nonneg CartierOperator]
    calc scaled_corrections_mem_valuation_subring * adjoint_relation_of_local_coordinates ≤ Real.exp ((1 + h_arg_4863) * ℓ) * Real.exp (ℓ / 8) :=
          mul_le_mul hP1 adj_101 h_arg_13899 (Real.exp_pos _).le
      _ = Real.exp ((1 + h_arg_4863) * ℓ + ℓ / 8) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by push_cast; linarith)
  · exact (mul_le_mul_of_nonneg_left h_ne_zero_1243 (by positivity)).trans (hE _ _ (by linarith))
  · exact (mul_le_mul_of_nonneg_left h_ne_zero_1243 (by positivity)).trans (hE _ _ (by linarith))
  · have e : k₁ * u + u + 2 * u = (k₁ * u + u + u) + u := by ring
    rw [e]
    have h2 : has_maximal_galois_displacement * weighted_value_condition * adjoint_relation_of_local_coordinates ≤ Real.exp (ℓ / 8 + ℓ / 8 + ℓ / 8) := by
      rw [Real.exp_add, Real.exp_add]
      exact mul_le_mul (mul_le_mul h_loc_3705 h_le_3344 h_loc_20573 (Real.exp_pos _).le) adj_101 h_arg_13899 (by positivity)
    calc ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) * has_maximal_galois_displacement * weighted_value_condition * adjoint_relation_of_local_coordinates =
          ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) * (has_maximal_galois_displacement * weighted_value_condition * adjoint_relation_of_local_coordinates) := by ring
      _ ≤ ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) * Real.exp (ℓ / 8 + ℓ / 8 + ℓ / 8) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := hE _ _ (by linarith)

theorem exponential_parameter_bound_1 {A ℓ rational_matrix_point_condition has_maximal_galois_displacement weighted_value_condition H s h_loc_8211 : ℝ} (h_ne_zero_861 : 0 ≤ A) (h_ne_zero_134 : 0 ≤ ℓ) (log_size_le : rational_matrix_point_condition ≤ Real.exp ((A + 7) * ℓ))
    (h_loc_3705 : has_maximal_galois_displacement ≤ Real.exp (ℓ / 8)) (h_le_3344 : weighted_value_condition ≤ Real.exp (ℓ / 8)) (hH : H ≤ Real.exp h_loc_8211)
    (h_le_5239 : 0 ≤ has_maximal_galois_displacement) (h_loc_20573 : 0 ≤ weighted_value_condition) (h_ne_zero_173 : 0 ≤ H) (hs : (A + 8) * ℓ ≤ s * h_loc_8211) (h_loc_10063 : h_loc_8211 ≤ s * h_loc_8211) :
    rational_matrix_point_condition * has_maximal_galois_displacement * weighted_value_condition * H ≤ Real.exp (3 * s * h_loc_8211) := by
  have h1 : rational_matrix_point_condition * has_maximal_galois_displacement * weighted_value_condition * H ≤ Real.exp ((A + 7) * ℓ) * Real.exp (ℓ / 8) * Real.exp (ℓ / 8) * Real.exp h_loc_8211 :=
    mul_le_mul (mul_le_mul (mul_le_mul log_size_le h_loc_3705 h_le_5239 (Real.exp_pos _).le) h_le_3344 h_loc_20573 (by positivity)) hH h_ne_zero_173
      (by positivity)
  refine h1.trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith)

end ExtendedRiemannHypothesis_1.Base.FiniteLogSums
