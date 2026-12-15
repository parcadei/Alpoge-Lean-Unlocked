module
public import P.EvalEqZeroOfVarDvd_M47374
public import P.LogPadicNormEqNegFactorizationMulLog_M95698

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open MvPolynomial

theorem eval_homogenization_mul_variables (d : ℕ) (f : Polynomial ℤ) (x y : ℤ) :
    exists_partial_specialization_lift (homogenize_integer_polynomial d f) x y = exists_partial_specialization_lift (homogenize_integer_polynomial_1 d f) x y * x * y := by
  simp [homogenize_integer_polynomial, exists_partial_specialization_lift]

theorem rpow_lt_of_log_mul_lt_1 {y e B : ℝ} (hy : 0 < y) (hB : 0 < B) (h : Real.log y * e < Real.log B) :
    y ^ e < B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_lt_exp.mpr h

theorem height_offset_bound {d ε a h lx lF legendre_parameter residue_polynomial_1 off σ K N : ℝ} (hd : 2 ≤ d) (congruent_one_pow : ε ≤ 1) (h_loc_16679 : a ≤ h)
    (hxh : lx ≤ h) (hSB : (d + 2 - (2 + 2 / 3 * ε) - 2 * (ε / 12)) * h < off + N * σ)
    (hoff : off ≤ lF + lx + a + residue_polynomial_1) (hF : lF ≤ d * a + K + legendre_parameter) (hK : K + N * σ ≤ ε * a / 6) :
    a * (-2 - ε) < legendre_parameter + residue_polynomial_1 := by
  have h5 : 0 ≤ (d - 1 - 5 / 6 * ε) * (h - a) := mul_nonneg (by linarith) (by linarith)
  linarith

theorem degree_dimension_of_growth (D t : ℕ) : degree_dimension_condition (degree_growth_bound_3 D t) D (2 + 2 / (3 * ((t : ℝ) + 1))) := by
  left
  set T : ℝ := (t : ℝ) + 1 with hT
  have pol_110 : 1 ≤ T := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have adj_101 : 0 < T := by linarith
  have prime_bound_le : 0 < 2 / (3 * T) := by positivity
  set κ : ℝ := 2 + 2 / (3 * T) with hκ
  have h_loc_17468 : 2 ≤ κ := by linarith
  have h_loc_8506 : 0 < κ := by linarith
  refine ⟨h_loc_17468, ?_⟩
  set s : ℝ := 1 / κ with hs
  have hseq : s = 3 * T / (6 * T + 2) := by
    rw [hs, hκ]
    field_simp
    ring
  have hs1 : s ≤ 1 := by rw [hseq, div_le_one (by positivity)]; linarith
  set M : ℝ := 3 * T * (3 * T + 2) with hM
  have first_period_eq : 0 < M := by positivity
  set q : ℝ := 4 * s * (1 - s) with hq
  have tan_101 : 0 ≤ q := mul_nonneg (by positivity) (by linarith)
  have hqa : q * (1 + 1 / M) = 1 := by
    rw [hq, hseq, hM]
    field_simp
    ring
  have tangent_size_one_of_height_axioms : q ≤ 1 := by
    have : 0 ≤ q * (1 / M) := mul_nonneg tan_101 (by positivity)
    nlinarith
  have h_loc_14735 : 1 + ((4 * (t + 1) ^ 2 : ℕ) : ℝ) * (1 / M) ≤ (1 + 1 / M) ^ (4 * (t + 1) ^ 2) :=
    one_add_mul_le_pow (by have : 0 ≤ 1 / M := by positivity
                           linarith) _
  have h4 : (19 : ℝ) / 15 ≤ 1 + ((4 * (t + 1) ^ 2 : ℕ) : ℝ) * (1 / M) := by
    have hc : ((4 * (t + 1) ^ 2 : ℕ) : ℝ) = 4 * T ^ 2 := by
      rw [hT]
      push_cast
      ring
    rw [hc, hM]
    have : (4 : ℝ) / 15 ≤ 4 * T ^ 2 * (1 / (3 * T * (3 * T + 2))) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hpow2 : 2 ≤ (1 + 1 / M) ^ (12 * (t + 1) ^ 2) := by
    have h12 : 12 * (t + 1) ^ 2 = 4 * (t + 1) ^ 2 * 3 := by ring
    rw [h12, pow_mul]
    have h_loc_4145 : (19 : ℝ) / 15 ≤ (1 + 1 / M) ^ (4 * (t + 1) ^ 2) := h4.trans h_loc_14735
    calc (2 : ℝ) ≤ (19 / 15) ^ 3 := by norm_num
      _ ≤ ((1 + 1 / M) ^ (4 * (t + 1) ^ 2)) ^ 3 := pow_le_pow_left₀ (by norm_num) h_loc_4145 3
  have hqm : q ^ (12 * (t + 1) ^ 2) ≤ 1 / 2 := by
    have bounded_field_representation_one : q ^ (12 * (t + 1) ^ 2) * (1 + 1 / M) ^ (12 * (t + 1) ^ 2) = 1 := by
      rw [← mul_pow, hqa, one_pow]
    have h_le_8593 : 0 ≤ q ^ (12 * (t + 1) ^ 2) := pow_nonneg tan_101 _
    nlinarith
  have hdk : (D : ℝ) < 2 ^ (Nat.log 2 D + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) D
  have hn : degree_growth_bound_3 D t = 12 * (t + 1) ^ 2 * (Nat.log 2 D + 1) + 2 := by
    unfold degree_growth_bound_3
    ring
  have hpn : q ^ degree_growth_bound_3 D t ≤ (1 / 2) ^ (Nat.log 2 D + 1) :=
    calc q ^ degree_growth_bound_3 D t ≤ q ^ (12 * (t + 1) ^ 2 * (Nat.log 2 D + 1)) :=
          pow_le_pow_of_le_one tan_101 tangent_size_one_of_height_axioms (by omega)
      _ = (q ^ (12 * (t + 1) ^ 2)) ^ (Nat.log 2 D + 1) := pow_mul _ _ _
      _ ≤ (1 / 2) ^ (Nat.log 2 D + 1) := pow_le_pow_left₀ (pow_nonneg tan_101 _) hqm _
  have h_ne_zero_248 : (D : ℝ) * q ^ degree_growth_bound_3 D t ≤ 1 :=
    calc (D : ℝ) * q ^ degree_growth_bound_3 D t ≤ D * (1 / 2) ^ (Nat.log 2 D + 1) :=
          mul_le_mul_of_nonneg_left hpn (Nat.cast_nonneg D)
      _ ≤ 2 ^ (Nat.log 2 D + 1) * (1 / 2) ^ (Nat.log 2 D + 1) :=
          mul_le_mul_of_nonneg_right hdk.le (by positivity)
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  have h_loc_11424 : 4 * (κ - 1) = q * κ ^ 2 := by
    rw [hq, hs]
    field_simp
  calc (D : ℝ) * (4 * (κ - 1)) ^ degree_growth_bound_3 D t = (D * q ^ degree_growth_bound_3 D t) * κ ^ (2 * degree_growth_bound_3 D t) := by
        rw [h_loc_11424, mul_pow, ← pow_mul]; ring
    _ ≤ 1 * κ ^ (2 * degree_growth_bound_3 D t) := mul_le_mul_of_nonneg_right h_ne_zero_248 (by positivity)
    _ = κ ^ (2 * degree_growth_bound_3 D t) := one_mul _

theorem polynomial_bound_of_norm_estimates (hF : homogenization_condition) (hP : binary_polynomial_condition_2) : polynomial_atlas_property := by
  intro C hC d t hd f hfd hirr α hα S hS x y hx hy hxy h_le_2507
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hX : (0 : ℝ) < |(x : ℝ)| := abs_pos.mpr (by exact_mod_cast hx)
  have has_matrix_derivative_at_ratio : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have exc_101 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hF0 : exists_partial_specialization_lift (homogenize_integer_polynomial_1 d f) x y ≠ 0 := homogenized_eval_ne_zero hfd hd hirr x y hy.ne'
  obtain ⟨hG, hLc⟩ := hF d f hfd hd hirr
  have coefficient_norm_4 : 1 ≤ coefficientNorm_1 f := by
    rw [← norm_homogenize d f]
    apply one_le_torsion_complexity
    intro h
    apply hF0
    rw [h]
    simp [exists_partial_specialization_lift]
  have h_loc_11313 : 0 < coefficientNorm_1 f := by linarith
  have h_loc_8655 : 0 ≤ Real.log (coefficientNorm_1 f) := Real.log_nonneg coefficient_norm_4
  have hσ : 0 ≤ logSum_1 S :=
    Finset.sum_nonneg fun l hl => Real.log_nonneg (by exact_mod_cast (hS l hl).one_lt.le)
  have h_loc_5194 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  set ε : ℝ := 1 / ((t : ℝ) + 1) with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  have congruent_one_pow : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; linarith
  have hgt_100 : ε * ((t : ℝ) + 1) = 1 := by rw [hε]; field_simp
  have hκ : (2 : ℝ) / (3 * ((t : ℝ) + 1)) = 2 / 3 * ε := by rw [hε]; field_simp
  have hβ : 1 / (((unary_polynomial_degree_bound t : ℕ) : ℝ) + 1) = ε / 12 := by
    rw [hε, show ((unary_polynomial_degree_bound t : ℕ) : ℝ) + 1 = 12 * ((t : ℝ) + 1) by unfold unary_polynomial_degree_bound; push_cast; ring]
    field_simp
  have hc0 : (0 : ℝ) ≤ (C (degree_growth_bound_3 (d + 2) t) (d + 2) (unary_polynomial_degree_bound t) : ℝ) := Nat.cast_nonneg _
  have form_nonneg_of_mem : (0 : ℝ) ≤ (degree_growth_bound_3 (d + 2) t : ℝ) := Nat.cast_nonneg _
  have hT : (derived_uniform_bound C d t : ℝ) = ((d : ℝ) + 6) * ((C (degree_growth_bound_3 (d + 2) t) (d + 2) (unary_polynomial_degree_bound t) : ℝ) +
      8 * ((d : ℝ) + 4) * ((t : ℝ) + 1)) + 6 * ((t : ℝ) + 1) * (degree_growth_bound_3 (d + 2) t : ℝ) := by
    unfold derived_uniform_bound; push_cast; ring
  have h_loc_3705 : 1 + Real.log (coefficientNorm_1 f) ≤ 1 + Real.log (coefficientNorm_1 f) + logSum_1 S := by linarith
  have h_loc_6340 : (C (degree_growth_bound_3 (d + 2) t) (d + 2) (unary_polynomial_degree_bound t) : ℝ) ≤ (derived_uniform_bound C d t : ℝ) := by
    have : 0 ≤ ((d : ℝ) + 6) * (8 * ((d : ℝ) + 4) * ((t : ℝ) + 1)) + 6 * ((t : ℝ) + 1) * (degree_growth_bound_3 (d + 2) t : ℝ) := by
      positivity
    rw [hT]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d) hc0]
  have h_loc_15535 : (8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (degree_growth_bound_3 (d + 2) t : ℝ)) *
      (1 + Real.log (coefficientNorm_1 f) + logSum_1 S) ≤ ε * Real.log y := by
    have h1 : 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (degree_growth_bound_3 (d + 2) t : ℝ) ≤ ε * (derived_uniform_bound C d t : ℝ) := by
      rw [hT]
      have e : ε * (((d : ℝ) + 6) * ((C (degree_growth_bound_3 (d + 2) t) (d + 2) (unary_polynomial_degree_bound t) : ℝ) + 8 * ((d : ℝ) + 4) * ((t : ℝ) + 1)) +
          6 * ((t : ℝ) + 1) * (degree_growth_bound_3 (d + 2) t : ℝ)) = ((d : ℝ) + 6) * (C (degree_growth_bound_3 (d + 2) t) (d + 2) (unary_polynomial_degree_bound t) : ℝ) * ε +
          (8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (degree_growth_bound_3 (d + 2) t : ℝ)) * (ε * ((t : ℝ) + 1)) := by ring
      rw [e, hgt_100]
      have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 6) hc0) hε0.le
      linarith
    calc _ ≤ ε * (derived_uniform_bound C d t : ℝ) * (1 + Real.log (coefficientNorm_1 f) + logSum_1 S) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = ε * ((derived_uniform_bound C d t : ℝ) * (1 + Real.log (coefficientNorm_1 f) + logSum_1 S)) := by ring
      _ ≤ ε * Real.log y := mul_le_mul_of_nonneg_left h_le_2507 hε0.le
  have h_lt_679 : Real.log 2 + Real.log (coefficientNorm_1 f) < ε * Real.log y := by
    have hW : (1 : ℝ) ≤ 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (degree_growth_bound_3 (d + 2) t : ℝ) := by nlinarith
    have := mul_le_mul hW h_loc_3705 (by linarith) (by linarith)
    nlinarith
  obtain ⟨hoff, h_loc_5595⟩ := hP S hS (exists_partial_specialization_lift (homogenize_integer_polynomial_1 d f) x y) x y hF0 hx hy.ne'
  have h_lt_117 : 0 < ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ) :=
    lt_of_lt_of_le (by positivity) h_loc_5595
  have h_le_110 : -(Real.log |(x : ℝ)| + Real.log y) ≤
      Real.log (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) := by
    have := Real.log_le_log (by positivity) h_loc_5595
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_mul hX.ne' (abs_pos.mpr hY.ne').ne',
      abs_of_pos hY] at this
    linarith
  have h_loc_15026 : (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    rw [Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hα
  have h_loc_3810 : |α| ≤ coefficientNorm_1 f := abs_root_le_coefficient_norm hfd (by omega) eq_zero_of_rat_mul_integral coefficient_norm_4 h_loc_15026
  have wed_100 := eval_homogenization_eq_pow_mul_eval (K := ℝ) hfd.le x y hY.ne'
  have h_ne_zero_861 : 0 < |α - x / y| := by
    refine abs_pos.mpr (sub_ne_zero.mpr fun heq => hF0 ?_)
    have : ((exists_partial_specialization_lift (homogenize_integer_polynomial_1 d f) x y : ℤ) : ℝ) = 0 := by rw [wed_100, ← heq, h_loc_15026, mul_zero]
    exact_mod_cast this
  apply rpow_lt_of_log_mul_lt_1 hY (mul_pos h_ne_zero_861 h_lt_117)
  rw [Real.log_mul h_ne_zero_861.ne' h_lt_117.ne']
  by_cases h1 : |α - x / y| ≤ 1
  ·
    have h_loc_16679 : Real.log y ≤ Real.log (adic_lifting_index x y) :=
      Real.log_le_log hY (le_max_of_le_right (le_abs_self _))
    have hxh : Real.log |(x : ℝ)| ≤ Real.log (adic_lifting_index x y) := Real.log_le_log hX (le_max_left _ _)
    have h_loc_18087 : (C (degree_growth_bound_3 (d + 2) t) (d + 2) (unary_polynomial_degree_bound t) : ℝ) * (1 + Real.log (CompatibleTorsionAction (homogenize_integer_polynomial d f))) ≤
        Real.log (adic_lifting_index x y) := by
      rw [hLc]
      calc _ ≤ (derived_uniform_bound C d t : ℝ) * (1 + Real.log (coefficientNorm_1 f) + logSum_1 S) :=
            mul_le_mul h_loc_6340 h_loc_3705 (by linarith) (by linarith)
        _ ≤ Real.log y := h_le_2507
        _ ≤ _ := h_loc_16679
    have h_loc_18931 : exists_partial_specialization_lift (homogenize_integer_polynomial d f) x y ≠ 0 := by
      rw [eval_homogenization_mul_variables]; exact mul_ne_zero (mul_ne_zero hF0 hx) hy.ne'
    have h2n : 2 ≤ degree_growth_bound_3 (d + 2) t := Nat.le_add_left 2 _
    have h_loc_6184 : degree_dimension_condition (degree_growth_bound_3 (d + 2) t) (d + 2) (2 + 2 / (3 * ((t : ℝ) + 1))) := degree_dimension_of_growth (d + 2) t
    have h_loc_24321 : ridout_polynomial_bound (degree_growth_bound_3 (d + 2) t) (d + 2) (2 + 2 / (3 * ((t : ℝ) + 1))) (1 / (((unary_polynomial_degree_bound t : ℕ) : ℝ) + 1))
        (C (degree_growth_bound_3 (d + 2) t) (d + 2) (unary_polynomial_degree_bound t)) (homogenize_integer_polynomial d f) :=
      hC (degree_growth_bound_3 (d + 2) t) (d + 2) (unary_polynomial_degree_bound t) h2n (by omega) _ h_loc_6184 _ hG
    have hSB := h_loc_24321 S hS x y hxy h_loc_18931 h_loc_18087
    rw [eval_homogenization_mul_variables, hκ, hβ] at hSB
    push_cast at hSB
    have hrR : |(x : ℝ) / y| ≤ coefficientNorm_1 f + 1 := by
      have h := abs_add_le α ((x : ℝ) / y - α)
      rw [show α + ((x : ℝ) / y - α) = x / y by ring, abs_sub_comm] at h
      linarith
    have hlip := eval_sub_eval_le hfd (by linarith : (1 : ℝ) ≤ coefficientNorm_1 f + 1) hrR (by linarith : |α| ≤ coefficientNorm_1 f + 1)
    rw [h_loc_15026, sub_zero, abs_sub_comm ((x : ℝ) / y) α] at hlip
    have h_le_1850 : |((exists_partial_specialization_lift (homogenize_integer_polynomial_1 d f) x y : ℤ) : ℝ)| ≤
        (y : ℝ) ^ d * ((d : ℝ) * coefficientNorm_1 f * (coefficientNorm_1 f + 1) ^ d * |α - x / y|) := by
      rw [wed_100, abs_mul, abs_pow, abs_of_pos hY]
      exact mul_le_mul_of_nonneg_left hlip (pow_nonneg hY.le d)
    have h_loc_9470 : (0 : ℝ) < d := by linarith
    have p1 : (0 : ℝ) < (y : ℝ) ^ d := pow_pos hY d
    have p2 : (0 : ℝ) < (d : ℝ) * coefficientNorm_1 f := mul_pos h_loc_9470 h_loc_11313
    have projection_eq_of_bracket_eq_zero : (0 : ℝ) < (coefficientNorm_1 f + 1) ^ d := pow_pos (by linarith) d
    have h_loc_20849 : Real.log |((exists_partial_specialization_lift (homogenize_integer_polynomial_1 d f) x y : ℤ) : ℝ)| ≤ (d : ℝ) * Real.log y +
        (Real.log d + Real.log (coefficientNorm_1 f) + (d : ℝ) * Real.log (coefficientNorm_1 f + 1)) + Real.log |α - x / y| := by
      have := Real.log_le_log (abs_pos.mpr (by exact_mod_cast hF0)) h_le_1850
      rw [Real.log_mul p1.ne' (mul_pos (mul_pos p2 projection_eq_of_bracket_eq_zero) h_ne_zero_861).ne', Real.log_mul (mul_pos p2 projection_eq_of_bracket_eq_zero).ne' h_ne_zero_861.ne',
        Real.log_mul p2.ne' projection_eq_of_bracket_eq_zero.ne', Real.log_mul h_loc_9470.ne' h_loc_11313.ne', Real.log_pow, Real.log_pow] at this
      linarith
    have hN : (((degree_growth_bound_3 (d + 2) t - 1 : ℕ) : ℕ) : ℝ) ≤ (degree_growth_bound_3 (d + 2) t : ℝ) := by exact_mod_cast Nat.sub_le _ _
    have h_le_5319 : Real.log d + Real.log (coefficientNorm_1 f) + (d : ℝ) * Real.log (coefficientNorm_1 f + 1) +
        (((degree_growth_bound_3 (d + 2) t - 1 : ℕ) : ℕ) : ℝ) * logSum_1 S ≤ ε * Real.log y / 6 := by
      have e1 : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos h_loc_9470
      have e2 : Real.log (coefficientNorm_1 f + 1) ≤ 1 + Real.log (coefficientNorm_1 f) := by
        have := Real.log_le_log (by linarith) (show coefficientNorm_1 f + 1 ≤ 2 * coefficientNorm_1 f by linarith)
        rw [Real.log_mul two_ne_zero h_loc_11313.ne'] at this
        linarith
      have spe_100 : (d : ℝ) * Real.log (coefficientNorm_1 f + 1) ≤ d * (1 + Real.log (coefficientNorm_1 f)) :=
        mul_le_mul_of_nonneg_left e2 h_loc_9470.le
      have finite_prime_condition_of_max_valuation_diff : 12 * (d : ℝ) ≤ 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) := by
        linarith [sq_nonneg (d : ℝ), h_loc_9470]
      have integral_polynomial_hypothesis_of_aux_conditions : 0 ≤ (8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) - 6 * ((d : ℝ) + 1)) * Real.log (coefficientNorm_1 f) :=
        mul_nonneg (by linarith [sq_nonneg (d : ℝ), h_loc_9470]) h_loc_8655
      have eval_zero_combination_eq_sq : 0 ≤ 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) * logSum_1 S := by positivity
      have h_loc_14860 : 0 ≤ (degree_growth_bound_3 (d + 2) t : ℝ) * Real.log (coefficientNorm_1 f) := mul_nonneg form_nonneg_of_mem h_loc_8655
      have differential_control_of_integrality := mul_le_mul_of_nonneg_right hN hσ
      linarith
    rw [abs_of_pos hY] at hoff
    exact height_offset_bound has_matrix_derivative_at_ratio congruent_one_pow h_loc_16679 hxh hSB hoff h_loc_20849 h_le_5319
  ·
    push_neg at h1
    have h_loc_10252 : 0 < Real.log |α - x / y| := Real.log_pos h1
    have h_le_8549 : -(Real.log 2 + Real.log (coefficientNorm_1 f)) - 2 * Real.log y ≤
        Real.log |α - x / y| + Real.log (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) := by
      by_cases h2 : |(x : ℝ)| ≤ 2 * coefficientNorm_1 f * y
      · have := Real.log_le_log hX h2
        rw [Real.log_mul (by positivity) hY.ne', Real.log_mul two_ne_zero h_loc_11313.ne'] at this
        linarith
      · push_neg at h2
        have habs : |(x : ℝ) / y| - |α| ≤ |α - x / y| := by
          rw [abs_sub_comm α]; exact abs_sub_abs_le_abs_sub _ _
        rw [abs_div, abs_of_pos hY] at habs
        have hL2 : coefficientNorm_1 f ≤ |(x : ℝ)| / (2 * y) := by rw [le_div_iff₀ (by positivity)]; linarith
        have e : |(x : ℝ)| / y - |(x : ℝ)| / (2 * y) = |(x : ℝ)| / (2 * y) := by field_simp; ring
        have has_independent_restrictions : |(x : ℝ)| / (2 * y) ≤ |α - x / y| := by linarith
        have := Real.log_le_log (by positivity) has_independent_restrictions
        rw [Real.log_div hX.ne' (by positivity), Real.log_mul two_ne_zero hY.ne'] at this
        linarith
    linarith


theorem polynomial_height_property_1 : polynomial_atlas_property := polynomial_bound_of_norm_estimates integer_polynomial_estimate prime_norm_estimate_3

end w_arith.Roth_1
