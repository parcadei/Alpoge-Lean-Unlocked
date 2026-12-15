module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.GaloisAction.ExponentialBounds_1

theorem one_sub_exp_neg_bounds {η AnalyticActionHypotheses : ℝ} (hlt_103 : 0 < η) (hη : η ≤ 1 / 50) (h_mem_30 : η⁻¹ ≤ AnalyticActionHypotheses) :
    0 < 1 - Real.exp (-η) ∧ 1 ≤ 2 * AnalyticActionHypotheses * (1 - Real.exp (-η)) := by
  have intertwine_transformed_operator : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have h_loc_4200 : Real.exp (-η) * (1 + η) ≤ 1 := by
    have h1 : Real.exp (-η) * Real.exp η = 1 := by rw [← Real.exp_add]; simp
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp η) (Real.exp_pos (-η)).le
    linarith
  have h_lt_1240 : (1 : ℝ) / 2 ≤ Real.exp (-η) := by linarith
  have h5 := mul_le_mul_of_nonneg_left h_lt_1240 hlt_103.le
  have h_ne_zero_737 : η ≤ 2 * (1 - Real.exp (-η)) := by linarith
  have h_le_4027 : 1 ≤ AnalyticActionHypotheses * η := by
    have := mul_le_mul_of_nonneg_right h_mem_30 hlt_103.le
    rwa [inv_mul_cancel₀ hlt_103.ne'] at this
  have h_le_2765 : 0 ≤ AnalyticActionHypotheses := le_trans (inv_pos.mpr hlt_103).le h_mem_30
  have abv_100 := mul_le_mul_of_nonneg_left h_ne_zero_737 h_le_2765
  exact ⟨by linarith [mul_pos (Real.exp_pos (-η)) hlt_103], by linarith⟩

theorem le_of_sq_le_of_one_le {x Z : ℝ} (hx : 0 ≤ x) (int_109 : 1 ≤ Z) (h : x ^ 2 ≤ Z) : x ≤ Z := by
  nlinarith

theorem analytic_action_product_estimate {β fin_100 AnalyticActionHypotheses k Or X U w : ℝ} (hβ : 0 < β) (h_measurable_7 : β ≤ fin_100) (h_le_452 : 1 ≤ AnalyticActionHypotheses) (hk : 0 ≤ k)
    (hU : 0 < U) (h_loc_14296 : w ^ 8 = U) (h_loc_24386 : 0 ≤ X) (h_loc_20584 : X ≤ β * AnalyticActionHypotheses * U)
    (hOr : Or = k * fin_100 * X) :
    0 ≤ Or / (k * fin_100) ∧ Or / (k * fin_100) ≤ β * AnalyticActionHypotheses * U ∧
      0 ≤ β * Or / (k * fin_100 ^ 2) ∧ β * Or / (k * fin_100 ^ 2) ≤ β * AnalyticActionHypotheses * U ∧
      0 ≤ √(2 * Or / k) / fin_100 ∧ √(2 * Or / k) / fin_100 ≤ 2 * AnalyticActionHypotheses * w ^ 4 := by
  have h_le_7560 : 0 < fin_100 := by linarith
  have h_le_2765 : 0 < AnalyticActionHypotheses := by linarith
  rcases hk.eq_or_lt with h0 | hkp
  · subst h0
    simp only [zero_mul, div_zero, Real.sqrt_zero, zero_div]
    exact ⟨le_rfl, by positivity, le_rfl, by positivity, le_rfl, by positivity⟩
  · have matrix_comparison_of_local_data : k ≠ 0 := hkp.ne'
    have h_loc_7228 : fin_100 ≠ 0 := h_le_7560.ne'
    have bracket_quadratic_form_le : Or / (k * fin_100) = X := by rw [hOr]; field_simp
    have definable_formula_exists_arrays : β * Or / (k * fin_100 ^ 2) = β * X / fin_100 := by rw [hOr]; field_simp
    have eva_104 : 2 * Or / k = 2 * fin_100 * X := by rw [hOr]; field_simp
    rw [bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104]
    refine ⟨h_loc_24386, h_loc_20584, by positivity, ?_, by positivity, ?_⟩
    · rw [div_le_iff₀ h_le_7560]
      have h1 := mul_le_mul_of_nonneg_left h_measurable_7 h_loc_24386
      have h2 := mul_le_mul_of_nonneg_right h_loc_20584 h_le_7560.le
      linarith
    · rw [div_le_iff₀ h_le_7560, Real.sqrt_le_left (by positivity)]
      have e : (2 * AnalyticActionHypotheses * w ^ 4 * fin_100) ^ 2 = 4 * AnalyticActionHypotheses ^ 2 * fin_100 ^ 2 * U := by rw [← h_loc_14296]; ring
      rw [e]
      have h1 : β * AnalyticActionHypotheses * U ≤ fin_100 * AnalyticActionHypotheses * U :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_measurable_7 h_le_2765.le) hU.le
      have h2 : AnalyticActionHypotheses ≤ AnalyticActionHypotheses ^ 2 := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ fin_100 ^ 2 * U)
      have h4 := mul_le_mul_of_nonneg_left (h_loc_20584.trans h1) (by positivity : (0 : ℝ) ≤ 2 * fin_100)
      have h5 : 0 ≤ fin_100 ^ 2 * U * AnalyticActionHypotheses ^ 2 := by positivity
      linarith

theorem measure_parameter_perturbation_bound {β AnalyticActionHypotheses s measure_parameter w t Int_100 h_arg_10600 lo ny h_loc_20774 h_loc_4098 ε AnalyticPolynomials_1 DedekindArithmetic_10 AnalyticDerivatives_5 : ℝ}
    (hβ : 0 < β) (h_le_452 : 1 ≤ AnalyticActionHypotheses) (hs0 : 0 < s) (hθ₀ : 0 ≤ measure_parameter) (dedekind_valuation : measure_parameter + s < 1)
    (hw0 : 0 ≤ w) (huw : measure_parameter + s ≤ w ^ 4) (h_ne_zero_401 : w ^ 4 ≤ w ^ 2) (exists_norm_reduction : w ^ 2 ≤ w)
    (hε0 : 0 < ε) (h_le_7267 : β ≤ 2 * AnalyticActionHypotheses * ε) (exc_101 : 0 ≤ t) (ht : t ≤ β * AnalyticActionHypotheses)
    (hPb : Int_100 ≤ AnalyticActionHypotheses ^ 3) (h_loc_11322 : h_arg_10600 ≤ AnalyticActionHypotheses ^ 3)
    (hlo : h_arg_10600 * lo ≤ β * AnalyticActionHypotheses) (h_loc_2109 : 0 ≤ ny) (hny : ny ≤ AnalyticActionHypotheses) (h_le_5248 : 0 ≤ h_loc_20774) (h_loc_12245 : h_loc_20774 ≤ AnalyticActionHypotheses)
    (h_lt_868 : h_loc_4098 ≤ 2 * AnalyticActionHypotheses) (h_arg_626 : 0 ≤ AnalyticPolynomials_1) (h_loc_9927 : AnalyticPolynomials_1 ≤ β * AnalyticActionHypotheses * (measure_parameter + s))
    (h_le_2499 : DedekindArithmetic_10 ≤ β * AnalyticActionHypotheses * (measure_parameter + s)) (h_arg_14008 : 0 ≤ AnalyticDerivatives_5) (h_arg_2685 : AnalyticDerivatives_5 ≤ 2 * AnalyticActionHypotheses * w ^ 4) :
    t * measure_parameter + Int_100 * (20 * β * s ^ 20) + 4 * s ^ 9 * (t * h_loc_20774 + ε * ny) +
        h_loc_4098 * √(ε ^ 2 * ((ny + 1) * s ^ 8) +
          2 * ε * (h_arg_10600 * (lo * measure_parameter + 20 * β * s ^ 20 + AnalyticPolynomials_1) + β * (ny + 1) * s ^ 8 + DedekindArithmetic_10 +
            t * h_loc_20774 * (4 * s ^ 9 + AnalyticDerivatives_5))) ≤
      ε * (100 * AnalyticActionHypotheses ^ 6 * w) := by
  have h_le_2765 : 0 < AnalyticActionHypotheses := by linarith
  have hs1 : s ≤ 1 := by linarith
  have finite_family_of_valuation_bound : s ≤ measure_parameter + s := by linarith
  have h_le_3231 : measure_parameter ≤ measure_parameter + s := by linarith
  have ten_101 : ∀ n : ℕ, n ≠ 0 → s ^ n ≤ measure_parameter + s := fun n hn =>
    (pow_le_of_le_one hs0.le hs1 hn).trans finite_family_of_valuation_bound
  have int_109 : ∀ m n : ℕ, m ≤ n → AnalyticActionHypotheses ^ m ≤ AnalyticActionHypotheses ^ n := fun m n h => pow_le_pow_right₀ h_le_452 h
  have h_loc_10578 : 0 ≤ β * (measure_parameter + s) := by positivity
  have h_loc_20672 : measure_parameter + s ≤ w := huw.trans (h_ne_zero_401.trans exists_norm_reduction)
  have evr_100 : t * measure_parameter ≤ 2 * AnalyticActionHypotheses ^ 2 * ε * (measure_parameter + s) := by
    have a := mul_le_mul ht h_le_3231 hθ₀ (by positivity : 0 ≤ β * AnalyticActionHypotheses)
    have b := mul_le_mul_of_nonneg_right h_le_7267 (by positivity : 0 ≤ AnalyticActionHypotheses * (measure_parameter + s))
    linarith
  have h_loc_23206 : 20 * β * s ^ 20 ≤ 20 * β * (measure_parameter + s) :=
    mul_le_mul_of_nonneg_left (ten_101 20 (by norm_num)) (by positivity)
  have blm_100 : Int_100 * (20 * β * s ^ 20) ≤ 40 * AnalyticActionHypotheses ^ 4 * ε * (measure_parameter + s) := by
    have b := mul_le_mul hPb h_loc_23206 (by positivity) (by positivity)
    have c := mul_le_mul_of_nonneg_right h_le_7267 (by positivity : 0 ≤ 20 * AnalyticActionHypotheses ^ 3 * (measure_parameter + s))
    linarith
  have h_le_1827 : t * h_loc_20774 ≤ 2 * AnalyticActionHypotheses ^ 3 * ε := by
    have a := mul_le_mul ht h_loc_12245 h_le_5248 (by positivity)
    have b := mul_le_mul_of_nonneg_right h_le_7267 (by positivity : 0 ≤ AnalyticActionHypotheses * AnalyticActionHypotheses)
    linarith
  have def_100 : 4 * s ^ 9 * (t * h_loc_20774 + ε * ny) ≤ 12 * AnalyticActionHypotheses ^ 3 * ε * (measure_parameter + s) := by
    have c := mul_le_mul_of_nonneg_left hny hε0.le
    have d := mul_le_mul_of_nonneg_left (int_109 1 3 (by norm_num)) hε0.le
    have e : t * h_loc_20774 + ε * ny ≤ 3 * AnalyticActionHypotheses ^ 3 * ε := by linarith
    have f := mul_le_mul (show 4 * s ^ 9 ≤ 4 * (measure_parameter + s) by linarith [ten_101 9 (by norm_num)]) e
      (by positivity) (by positivity)
    linarith
  have mem_of_compatible_ring_lift : h_arg_10600 * (lo * measure_parameter + 20 * β * s ^ 20 + AnalyticPolynomials_1) + β * (ny + 1) * s ^ 8 + DedekindArithmetic_10 ≤
      50 * AnalyticActionHypotheses ^ 5 * ε * w ^ 4 := by
    have a1 := mul_le_mul hlo h_le_3231 hθ₀ (by positivity : 0 ≤ β * AnalyticActionHypotheses)
    have a2 := mul_le_mul h_loc_11322 h_loc_23206 (by positivity) (by positivity)
    have a3 := mul_le_mul h_loc_11322 h_loc_9927 h_arg_626 (by positivity)
    have le_one_sub_inv_mul := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : ny + 1 ≤ AnalyticActionHypotheses + 1) hβ.le)
      (ten_101 8 (by norm_num)) (by positivity) (by positivity)
    have map_zeta_ratio_inv_action := mul_le_mul_of_nonneg_right (int_109 1 4 (by norm_num)) h_loc_10578
    have unit_equation_ratio_height_le := mul_le_mul_of_nonneg_right (int_109 3 4 (by norm_num)) h_loc_10578
    have z0 := mul_le_mul_of_nonneg_right (int_109 0 4 (by norm_num)) h_loc_10578
    have h_loc_10886 : h_arg_10600 * (lo * measure_parameter + 20 * β * s ^ 20 + AnalyticPolynomials_1) + β * (ny + 1) * s ^ 8 + DedekindArithmetic_10 ≤
        25 * AnalyticActionHypotheses ^ 4 * (β * (measure_parameter + s)) := by simp only [pow_zero, pow_one] at z0 map_zeta_ratio_inv_action; linarith
    have c := mul_le_mul_of_nonneg_right h_le_7267 (by positivity : 0 ≤ 25 * AnalyticActionHypotheses ^ 4 * (measure_parameter + s))
    have d := mul_le_mul_of_nonneg_left huw (by positivity : 0 ≤ 50 * AnalyticActionHypotheses ^ 5 * ε)
    linarith
  have add_le_mul_add_div : t * h_loc_20774 * (4 * s ^ 9 + AnalyticDerivatives_5) ≤ 12 * AnalyticActionHypotheses ^ 4 * ε * w ^ 4 := by
    have a : 4 * s ^ 9 + AnalyticDerivatives_5 ≤ 6 * AnalyticActionHypotheses * w ^ 4 := by
      have := ten_101 9 (by norm_num)
      have := mul_le_mul_of_nonneg_right h_le_452 (by positivity : 0 ≤ w ^ 4)
      linarith
    have b := mul_le_mul h_le_1827 a (by positivity) (by positivity)
    linarith
  have r1 : ε ^ 2 * ((ny + 1) * s ^ 8) ≤ ε ^ 2 * (2 * AnalyticActionHypotheses * w ^ 4) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg ε)
    have a := mul_le_mul (by linarith : ny + 1 ≤ AnalyticActionHypotheses + 1) (ten_101 8 (by norm_num)) (by positivity)
      (by positivity)
    have b := mul_le_mul_of_nonneg_right h_le_452 (by positivity : 0 ≤ measure_parameter + s)
    have c := mul_le_mul_of_nonneg_left huw (by positivity : 0 ≤ 2 * AnalyticActionHypotheses)
    linarith
  have hR : ε ^ 2 * ((ny + 1) * s ^ 8) +
      2 * ε * (h_arg_10600 * (lo * measure_parameter + 20 * β * s ^ 20 + AnalyticPolynomials_1) + β * (ny + 1) * s ^ 8 + DedekindArithmetic_10 +
        t * h_loc_20774 * (4 * s ^ 9 + AnalyticDerivatives_5)) ≤ (12 * AnalyticActionHypotheses ^ 3 * ε * w ^ 2) ^ 2 := by
    have a := mul_le_mul_of_nonneg_left (add_le_add mem_of_compatible_ring_lift add_le_mul_add_div) (by positivity : 0 ≤ 2 * ε)
    have p : 0 ≤ ε ^ 2 * w ^ 4 := by positivity
    have map_zeta_ratio_inv_action := mul_le_mul_of_nonneg_right (int_109 1 6 (by norm_num)) p
    have four_tuple_coordinates := mul_le_mul_of_nonneg_right (int_109 4 6 (by norm_num)) p
    have h_loc_6351 := mul_le_mul_of_nonneg_right (int_109 5 6 (by norm_num)) p
    have h_le_5733 : 0 ≤ AnalyticActionHypotheses ^ 6 * (ε ^ 2 * w ^ 4) := by positivity
    simp only [pow_one] at map_zeta_ratio_inv_action
    linarith
  have hsq : √(ε ^ 2 * ((ny + 1) * s ^ 8) +
      2 * ε * (h_arg_10600 * (lo * measure_parameter + 20 * β * s ^ 20 + AnalyticPolynomials_1) + β * (ny + 1) * s ^ 8 + DedekindArithmetic_10 +
        t * h_loc_20774 * (4 * s ^ 9 + AnalyticDerivatives_5))) ≤ 12 * AnalyticActionHypotheses ^ 3 * ε * w ^ 2 :=
    (Real.sqrt_le_left (by positivity)).mpr hR
  have par_102 := mul_le_mul h_lt_868 hsq (Real.sqrt_nonneg _) (by positivity)
  have q : ε * (measure_parameter + s) ≤ ε * w := mul_le_mul_of_nonneg_left h_loc_20672 hε0.le
  have definable_formula_exists_arrays : ε * w ^ 2 ≤ ε * w := mul_le_mul_of_nonneg_left exists_norm_reduction hε0.le
  have p2 : 0 ≤ ε * (measure_parameter + s) := by positivity
  have projection_eq_of_bracket_eq_zero : 0 ≤ ε * w ^ 2 := by positivity
  have c2 := mul_le_mul (int_109 2 6 (by norm_num)) q p2 (by positivity)
  have curve_point_vanishing_of_fiber_hypotheses := mul_le_mul (int_109 3 6 (by norm_num)) q p2 (by positivity)
  have integer_ring_criterion_of_saturation := mul_le_mul (int_109 4 6 (by norm_num)) q p2 (by positivity)
  have curve_point_bound_of_auxiliary_bounds := mul_le_mul (int_109 4 6 (by norm_num)) definable_formula_exists_arrays projection_eq_of_bracket_eq_zero (by positivity)
  have mul_vec_mem : 0 ≤ AnalyticActionHypotheses ^ 6 * (ε * w) := by positivity
  linarith

end ExtendedRiemannHypothesis_1.GaloisAction.ExponentialBounds_1
