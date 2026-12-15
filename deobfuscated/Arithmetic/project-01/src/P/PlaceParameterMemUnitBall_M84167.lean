import Mathlib
import P.CompatibleValuationFamily_M90262

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.H.JacobianMatrix

open Metric

theorem place_parameter_mem_unit_ball {u : ℂ} (hu : 0 < u.im) : EllipticFunctionArithmetic.eval_product_coeff_relation u ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, EllipticFunctionArithmetic.norm_q_param_1]
  have := Real.pi_pos
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp 0 := Real.exp_lt_exp.2 (by nlinarith)
    _ = 1 := Real.exp_zero

theorem beta_re {n : ℕ} (P : EllipticFunctionArithmetic.FinitePadicDifferentialData n) (u : ℂ) (k : Fin n) :
    (P.β u k).re = (P.e k : ℝ) * u.re + (P.φ k (EllipticFunctionArithmetic.eval_product_coeff_relation u)).re := by
  simp [EllipticFunctionArithmetic.FinitePadicDifferentialData.β]

theorem imaginary_part_period_formula {n : ℕ} (P : EllipticFunctionArithmetic.FinitePadicDifferentialData n) (u : ℂ) (k : Fin n) :
    (P.β u k).im = (P.e k : ℝ) * u.im + (P.φ k (EllipticFunctionArithmetic.eval_product_coeff_relation u)).im := by
  simp [EllipticFunctionArithmetic.FinitePadicDifferentialData.β]

theorem product_relation_embedding_bound {n : ℕ} (P : EllipticFunctionArithmetic.FinitePadicDifferentialData n) {u : ℂ} (hu : 0 < u.im) (k : Fin n) :
    ‖P.φ k (EllipticFunctionArithmetic.eval_product_coeff_relation u)‖ ≤ |P.B| :=
  (P.bound k _ (place_parameter_mem_unit_ball hu)).trans (le_abs_self _)

theorem frame_imaginary_bounds {n : ℕ} (P : EllipticFunctionArithmetic.FinitePadicDifferentialData n) {u : ℂ} (hu : u ∈ EllipticFunctionArithmetic.R) (k : Fin n) :
    |(P.β u k).re| ≤ (∑ j, (P.e j : ℝ)) + |P.B| ∧
      (P.e k : ℝ) * u.im + P.frame_residual ≤ (P.β u k).im := by
  obtain ⟨h0, h1, h2⟩ := hu
  have hpos : 0 < u.im := by linarith
  have hφ := product_relation_embedding_bound P hpos k
  have h_le_7055 : (P.e k : ℝ) ≤ ∑ j, (P.e j : ℝ) :=
    Finset.single_le_sum (f := fun j => (P.e j : ℝ)) (fun j _ => Nat.cast_nonneg _)
      (Finset.mem_univ k)
  have he0 : (0 : ℝ) ≤ P.e k := Nat.cast_nonneg _
  constructor
  · rw [beta_re]
    have h3 := Complex.abs_re_le_norm (P.φ k (EllipticFunctionArithmetic.eval_product_coeff_relation u))
    have h4 : |(P.e k : ℝ) * u.re| ≤ P.e k := by
      rw [abs_mul, abs_of_nonneg he0, abs_of_nonneg h0]
      nlinarith
    calc |(P.e k : ℝ) * u.re + (P.φ k (EllipticFunctionArithmetic.eval_product_coeff_relation u)).re|
        ≤ |(P.e k : ℝ) * u.re| + |(P.φ k (EllipticFunctionArithmetic.eval_product_coeff_relation u)).re| := abs_add_le _ _
      _ ≤ (∑ j, (P.e j : ℝ)) + |P.B| := by linarith
  · rw [imaginary_part_period_formula]
    have := P.residual_le_im k _ (place_parameter_mem_unit_ball hpos)
    linarith

theorem mobius_relation_coordinates {g : Matrix (Fin 2) (Fin 2) ℤ} {z w : ℂ} (h : EllipticFunctionArithmetic.mobius_relation g z w) :
    (g 0 0 : ℝ) * z.re + g 0 1 = w.re * ((g 1 0 : ℝ) * z.re + g 1 1) - w.im * ((g 1 0 : ℝ) * z.im) ∧
      (g 0 0 : ℝ) * z.im = w.im * ((g 1 0 : ℝ) * z.re + g 1 1) + w.re * ((g 1 0 : ℝ) * z.im) := by
  have h2 := h.2
  constructor
  · have := congrArg Complex.re h2
    simp [Complex.mul_re, Complex.mul_im] at this
    linarith
  · have := congrArg Complex.im h2
    simp [Complex.mul_re, Complex.mul_im] at this
    linarith

theorem int_cast_zero_or_abs_ge_one (m : ℤ) : (m : ℝ) = 0 ∨ 1 ≤ |(m : ℝ)| := by
  rcases eq_or_ne m 0 with h | h
  · left; simp [h]
  · right
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs h
    rw [← Int.cast_abs]
    exact_mod_cast this

theorem imaginary_part_transform_identity (a b c d x1 mixed_anticommutator_eq_scaled_delta deformed_anticommutator y2 : ℝ)
    (twisted_real_part_cosine_bound : a * x1 + b = deformed_anticommutator * (c * x1 + d) - y2 * (c * mixed_anticommutator_eq_scaled_delta))
    (has_fderiv_at_im_of_has_deriv_at : a * mixed_anticommutator_eq_scaled_delta = y2 * (c * x1 + d) + deformed_anticommutator * (c * mixed_anticommutator_eq_scaled_delta)) :
    y2 * ((c * x1 + d) ^ 2 + (c * mixed_anticommutator_eq_scaled_delta) ^ 2) = (a * d - b * c) * mixed_anticommutator_eq_scaled_delta := by
  linear_combination (-(c * x1 + d)) * has_fderiv_at_im_of_has_deriv_at + (c * mixed_anticommutator_eq_scaled_delta) * twisted_real_part_cosine_bound

theorem auxiliary_polynomial_bounds (A X : ℝ) (hA : 1 ≤ A) (hX : 1 ≤ X) :
    A * X + A ^ 2 * X * A ≤ 2 * A ^ 3 * X ^ 2 ∧ A * X * (A * X) + A * (A * X) ≤ 2 * A ^ 2 * X ^ 2 ∧
      A * (A * X) + X + 2 * A ^ 3 * X ^ 2 * A ≤ 4 * A ^ 4 * X ^ 2 ∧
        2 * A ^ 3 * X ^ 2 ≤ 4 * A ^ 4 * X ^ 2 ∧ A ^ 2 * X ≤ 4 * A ^ 4 * X ^ 2 ∧
          X ≤ 4 * A ^ 4 * X ^ 2 ∧ 2 * A * X ≤ 4 * A ^ 4 * X ^ 2 := by
  have h_loc_12064 : X ≤ X ^ 2 := by nlinarith
  have hA2 : A ≤ A ^ 2 := by nlinarith
  have complex_derivative_eq : A ^ 2 ≤ A ^ 3 := by nlinarith
  have h_le_1774 : A ^ 3 ≤ A ^ 4 := by nlinarith
  have hX2 : 1 ≤ X ^ 2 := by nlinarith
  have matrix_differential_eq : 1 ≤ A ^ 4 := by nlinarith
  have e1 : A * X ≤ A ^ 3 * X ^ 2 := by nlinarith
  have e2 : A ^ 2 * X * A = A ^ 3 * X := by ring
  have spe_100 : A ^ 3 * X ≤ A ^ 3 * X ^ 2 := by nlinarith
  have finite_prime_condition_of_max_valuation_diff : A * X * (A * X) = A ^ 2 * X ^ 2 := by ring
  have integral_polynomial_hypothesis_of_aux_conditions : A * (A * X) ≤ A ^ 2 * X ^ 2 := by nlinarith
  have eval_zero_combination_eq_sq : A ^ 2 * X ^ 2 ≤ A ^ 4 * X ^ 2 := by nlinarith
  have h_loc_14860 : X ≤ A ^ 4 * X ^ 2 := by nlinarith
  have differential_control_of_integrality : 2 * A ^ 3 * X ^ 2 * A = 2 * A ^ 4 * X ^ 2 := by ring
  have field_condition_of_matrix_valuation : A ^ 3 * X ^ 2 ≤ A ^ 4 * X ^ 2 := by nlinarith
  have frame_sub_ne_zero : A ^ 2 * X ≤ A ^ 4 * X ^ 2 := by nlinarith
  have h_loc_8636 : A * X ≤ A ^ 4 * X ^ 2 := by nlinarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem frame_residual_bound (a b c d x1 mixed_anticommutator_eq_scaled_delta deformed_anticommutator y2 K frame_residual X A : ℝ)
    (ha : a = 0 ∨ 1 ≤ |a|) (hc : c = 0 ∨ 1 ≤ |c|) (hd : d = 0 ∨ 1 ≤ |d|)
    (hx1 : |x1| ≤ K) (hx2 : |deformed_anticommutator| ≤ K) (hy0 : 0 < frame_residual) (hy1 : frame_residual ≤ mixed_anticommutator_eq_scaled_delta) (hy2 : frame_residual ≤ y2)
    (hN : 0 < a * d - b * c) (hNX : a * d - b * c ≤ X) (hX : 1 ≤ X)
    (hA1 : 1 ≤ A) (hKA : K ≤ A) (hyA : frame_residual⁻¹ ≤ A)
    (twisted_real_part_cosine_bound : a * x1 + b = deformed_anticommutator * (c * x1 + d) - y2 * (c * mixed_anticommutator_eq_scaled_delta))
    (has_fderiv_at_im_of_has_deriv_at : a * mixed_anticommutator_eq_scaled_delta = y2 * (c * x1 + d) + deformed_anticommutator * (c * mixed_anticommutator_eq_scaled_delta)) :
    |a| ≤ 4 * A ^ 4 * X ^ 2 ∧ |b| ≤ 4 * A ^ 4 * X ^ 2 ∧ |c| ≤ 4 * A ^ 4 * X ^ 2 ∧
      |d| ≤ 4 * A ^ 4 * X ^ 2 := by
  obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed, bracket_map_of_fixed_vector, trace_matrix_mul_vec_eq_zero⟩ := auxiliary_polynomial_bounds A X hA1 hX
  have hK0 : 0 ≤ K := (abs_nonneg _).trans hx1
  have h_ne_zero_861 : 0 ≤ A := by linarith
  have h_loc_19519 : 1 ≤ A * frame_residual := by
    have := mul_le_mul_of_nonneg_right hyA hy0.le
    rwa [inv_mul_cancel₀ hy0.ne'] at this
  have h_loc_24386 : 0 ≤ X := by linarith
  have h_le_1551 : 0 ≤ A * X := mul_nonneg h_ne_zero_861 h_loc_24386
  have h_lt_595 : 0 < mixed_anticommutator_eq_scaled_delta := by linarith
  have h_lt_857 : 0 < y2 := by linarith
  have h_loc_2439 : ∀ t M : ℝ, 0 ≤ t → t * frame_residual ≤ M → t ≤ A * M := by
    intro t M ht h
    calc t = t * 1 := by ring
      _ ≤ t * (A * frame_residual) := mul_le_mul_of_nonneg_left h_loc_19519 ht
      _ = A * (t * frame_residual) := by ring
      _ ≤ A * M := mul_le_mul_of_nonneg_left h h_ne_zero_861
  have key := imaginary_part_transform_identity a b c d x1 mixed_anticommutator_eq_scaled_delta deformed_anticommutator y2 twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at
  rcases hc with hc0 | hc1
  ·
    subst hc0
    have eventually_det_norm_controls_sum : 0 < a * d := by linarith
    have harnack_imaginary_part : 1 ≤ |a| := by
      rcases ha with h | h
      · simp [h] at eventually_det_norm_controls_sum
      · exact h
    have exists_normalized_moment_derivative : 1 ≤ |d| := by
      rcases hd with h | h
      · simp [h] at eventually_det_norm_controls_sum
      · exact h
    have h_loc_18265 : |a| * |d| ≤ X := by
      rw [← abs_mul, abs_of_pos eventually_det_norm_controls_sum]; linarith
    have h_loc_23074 : |a| ≤ X :=
      (le_mul_of_one_le_right (abs_nonneg a) exists_normalized_moment_derivative).trans h_loc_18265
    have h_mem_828 : |d| ≤ X :=
      (le_mul_of_one_le_left (abs_nonneg d) harnack_imaginary_part).trans h_loc_18265
    have hb : b = deformed_anticommutator * d - a * x1 := by linarith
    have h_le_7290 : |b| ≤ 2 * A * X := by
      rw [hb]
      calc |deformed_anticommutator * d - a * x1| ≤ |deformed_anticommutator * d| + |a * x1| := abs_sub _ _
        _ = |deformed_anticommutator| * |d| + |a| * |x1| := by rw [abs_mul, abs_mul]
        _ ≤ A * X + X * A := by
            apply add_le_add
            · exact mul_le_mul (hx2.trans hKA) h_mem_828 (abs_nonneg _) h_ne_zero_861
            · exact mul_le_mul h_loc_23074 (hx1.trans hKA) (abs_nonneg _) h_loc_24386
        _ = 2 * A * X := by ring
    have hlo_110 : |(0 : ℝ)| ≤ 4 * A ^ 4 * X ^ 2 := by
      rw [abs_zero]; linarith
    exact ⟨by linarith, by linarith, hlo_110, by linarith⟩
  ·
    have nor_101 : 1 ≤ c ^ 2 := by
      have := one_le_pow₀ (n := 2) hc1
      rwa [sq_abs] at this
    have hcc : |c| ≤ c ^ 2 := by
      have : |c| * 1 ≤ |c| * |c| := mul_le_mul_of_nonneg_left hc1 (abs_nonneg c)
      rw [mul_one, abs_mul_abs_self] at this
      rwa [sq]
    generalize hp : c * x1 + d = p at twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at key
    generalize h_loc_1758 : a * d - b * c = N at hN hNX key
    have hq : mixed_anticommutator_eq_scaled_delta * (c ^ 2 * mixed_anticommutator_eq_scaled_delta * y2) ≤ mixed_anticommutator_eq_scaled_delta * N := by
      have : y2 * (c * mixed_anticommutator_eq_scaled_delta) ^ 2 ≤ y2 * (p ^ 2 + (c * mixed_anticommutator_eq_scaled_delta) ^ 2) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg p)) h_lt_857.le
      calc mixed_anticommutator_eq_scaled_delta * (c ^ 2 * mixed_anticommutator_eq_scaled_delta * y2) = y2 * (c * mixed_anticommutator_eq_scaled_delta) ^ 2 := by ring
        _ ≤ y2 * (p ^ 2 + (c * mixed_anticommutator_eq_scaled_delta) ^ 2) := this
        _ = mixed_anticommutator_eq_scaled_delta * N := by rw [key]; ring
    have h_loc_18689 : c ^ 2 * mixed_anticommutator_eq_scaled_delta * y2 ≤ N := le_of_mul_le_mul_left hq h_lt_595
    have h_le_871 : c ^ 2 * mixed_anticommutator_eq_scaled_delta * y2 ≤ X := h_loc_18689.trans hNX
    have h1 : mixed_anticommutator_eq_scaled_delta * frame_residual ≤ X := by
      have : 1 * mixed_anticommutator_eq_scaled_delta * frame_residual ≤ c ^ 2 * mixed_anticommutator_eq_scaled_delta * y2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right nor_101 h_lt_595.le) hy2 hy0.le (by positivity)
      linarith
    have h2 : y2 * frame_residual ≤ X := by
      have : 1 * frame_residual * y2 ≤ c ^ 2 * mixed_anticommutator_eq_scaled_delta * y2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul nor_101 hy1 hy0.le (by positivity)) h_lt_857.le
      linarith
    have h_le_3402 : mixed_anticommutator_eq_scaled_delta ≤ A * X := h_loc_2439 mixed_anticommutator_eq_scaled_delta X h_lt_595.le h1
    have h_le_4815 : y2 ≤ A * X := h_loc_2439 y2 X h_lt_857.le h2
    have h_le_3325 : |c| * mixed_anticommutator_eq_scaled_delta ≤ A * X := by
      apply h_loc_2439 _ _ (by positivity)
      have h5 : |c| * mixed_anticommutator_eq_scaled_delta * frame_residual ≤ c ^ 2 * mixed_anticommutator_eq_scaled_delta * frame_residual :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc h_lt_595.le) hy0.le
      have abv_100 : c ^ 2 * mixed_anticommutator_eq_scaled_delta * frame_residual ≤ c ^ 2 * mixed_anticommutator_eq_scaled_delta * y2 :=
        mul_le_mul_of_nonneg_left hy2 (by positivity)
      linarith
    have h_subset_83 : |c| ≤ A ^ 2 * X := by
      have h_loc_9582 : frame_residual * frame_residual ≤ mixed_anticommutator_eq_scaled_delta * y2 := mul_le_mul hy1 hy2 hy0.le h_lt_595.le
      have h7 : c ^ 2 * frame_residual ≤ A * X := by
        apply h_loc_2439 _ _ (by positivity)
        have : c ^ 2 * (frame_residual * frame_residual) ≤ c ^ 2 * (mixed_anticommutator_eq_scaled_delta * y2) := mul_le_mul_of_nonneg_left h_loc_9582 (sq_nonneg c)
        calc c ^ 2 * frame_residual * frame_residual = c ^ 2 * (frame_residual * frame_residual) := by ring
          _ ≤ c ^ 2 * (mixed_anticommutator_eq_scaled_delta * y2) := this
          _ = c ^ 2 * mixed_anticommutator_eq_scaled_delta * y2 := by ring
          _ ≤ X := h_le_871
      have h_loc_102 : c ^ 2 ≤ A * (A * X) := h_loc_2439 _ _ (sq_nonneg c) h7
      calc |c| ≤ c ^ 2 := hcc
        _ ≤ A * (A * X) := h_loc_102
        _ = A ^ 2 * X := by ring
    have hp2 : p ^ 2 * frame_residual ≤ A * X * X := by
      have hlo_156 : y2 * p ^ 2 ≤ N * mixed_anticommutator_eq_scaled_delta := by
        rw [← key]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) h_lt_857.le
      have h_loc_5274 : N * mixed_anticommutator_eq_scaled_delta ≤ X * (A * X) := mul_le_mul hNX h_le_3402 h_lt_595.le h_loc_24386
      have h12 : frame_residual * p ^ 2 ≤ y2 * p ^ 2 := mul_le_mul_of_nonneg_right hy2 (sq_nonneg p)
      calc p ^ 2 * frame_residual = frame_residual * p ^ 2 := by ring
        _ ≤ X * (A * X) := by linarith
        _ = A * X * X := by ring
    have hpX : |p| ≤ A * X := by
      have h13 : p ^ 2 ≤ A * (A * X * X) := h_loc_2439 _ _ (sq_nonneg p) hp2
      have h_le_3817 : p ^ 2 ≤ (A * X) ^ 2 := by
        calc p ^ 2 ≤ A * (A * X * X) := h13
          _ = (A * X) ^ 2 := by ring
      exact abs_le_of_sq_le_sq h_le_3817 h_le_1551
    have h_mem_828 : |d| ≤ 2 * A ^ 3 * X ^ 2 := by
      have hd' : d = p - c * x1 := by rw [← hp]; ring
      rw [hd']
      calc |p - c * x1| ≤ |p| + |c * x1| := abs_sub _ _
        _ = |p| + |c| * |x1| := by rw [abs_mul]
        _ ≤ A * X + A ^ 2 * X * A := by
            apply add_le_add hpX
            exact mul_le_mul h_subset_83 (hx1.trans hKA) (abs_nonneg _) (by positivity)
        _ ≤ 2 * A ^ 3 * X ^ 2 := f1
    have h_loc_23074 : |a| ≤ 2 * A ^ 3 * X ^ 2 := by
      have h_lt_190 : |a| * mixed_anticommutator_eq_scaled_delta ≤ 2 * A ^ 2 * X ^ 2 := by
        have : |a| * mixed_anticommutator_eq_scaled_delta = |y2 * p + deformed_anticommutator * (c * mixed_anticommutator_eq_scaled_delta)| := by
          rw [← has_fderiv_at_im_of_has_deriv_at, abs_mul, abs_of_pos h_lt_595]
        rw [this]
        calc |y2 * p + deformed_anticommutator * (c * mixed_anticommutator_eq_scaled_delta)| ≤ |y2 * p| + |deformed_anticommutator * (c * mixed_anticommutator_eq_scaled_delta)| := abs_add_le _ _
          _ = y2 * |p| + |deformed_anticommutator| * (|c| * mixed_anticommutator_eq_scaled_delta) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos h_lt_857, abs_of_pos h_lt_595]
          _ ≤ A * X * (A * X) + A * (A * X) := by
              apply add_le_add
              · exact mul_le_mul h_le_4815 hpX (abs_nonneg _) h_le_1551
              · exact mul_le_mul (hx2.trans hKA) h_le_3325 (by positivity) h_ne_zero_861
          _ ≤ 2 * A ^ 2 * X ^ 2 := f2
      have h_lt_382 : |a| * frame_residual ≤ 2 * A ^ 2 * X ^ 2 := by
        have := mul_le_mul_of_nonneg_left hy1 (abs_nonneg a)
        linarith
      have h_loc_7572 : |a| ≤ A * (2 * A ^ 2 * X ^ 2) := h_loc_2439 _ _ (abs_nonneg a) h_lt_382
      calc |a| ≤ A * (2 * A ^ 2 * X ^ 2) := h_loc_7572
        _ = 2 * A ^ 3 * X ^ 2 := by ring
    have h_le_7290 : |b| ≤ 4 * A ^ 4 * X ^ 2 := by
      have hb' : b = deformed_anticommutator * p - y2 * (c * mixed_anticommutator_eq_scaled_delta) - a * x1 := by linarith
      have h_le_5742 : y2 * (|c| * mixed_anticommutator_eq_scaled_delta) ≤ X := by
        have : y2 * (|c| * mixed_anticommutator_eq_scaled_delta) ≤ y2 * (c ^ 2 * mixed_anticommutator_eq_scaled_delta) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcc h_lt_595.le) h_lt_857.le
        calc y2 * (|c| * mixed_anticommutator_eq_scaled_delta) ≤ y2 * (c ^ 2 * mixed_anticommutator_eq_scaled_delta) := this
          _ = c ^ 2 * mixed_anticommutator_eq_scaled_delta * y2 := by ring
          _ ≤ X := h_le_871
      rw [hb']
      calc |deformed_anticommutator * p - y2 * (c * mixed_anticommutator_eq_scaled_delta) - a * x1| ≤ |deformed_anticommutator * p - y2 * (c * mixed_anticommutator_eq_scaled_delta)| + |a * x1| := abs_sub _ _
        _ ≤ |deformed_anticommutator * p| + |y2 * (c * mixed_anticommutator_eq_scaled_delta)| + |a * x1| := by
            have := abs_sub (deformed_anticommutator * p) (y2 * (c * mixed_anticommutator_eq_scaled_delta)); linarith
        _ = |deformed_anticommutator| * |p| + y2 * (|c| * mixed_anticommutator_eq_scaled_delta) + |a| * |x1| := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos h_lt_857, abs_of_pos h_lt_595]
        _ ≤ A * (A * X) + X + 2 * A ^ 3 * X ^ 2 * A := by
            apply add_le_add (add_le_add ?_ h_le_5742)
            · exact mul_le_mul h_loc_23074 (hx1.trans hKA) (abs_nonneg _) (by positivity)
            · exact mul_le_mul (hx2.trans hKA) hpX (abs_nonneg _) h_ne_zero_861
        _ ≤ 4 * A ^ 4 * X ^ 2 := map_ring_bifiltration_exp_mul_exp
    exact ⟨by linarith, h_le_7290, by linarith, by linarith⟩

end EllipticFunctionArithmetic.H.JacobianMatrix

namespace EllipticFunctionArithmetic.H

open EllipticFunctionArithmetic.H.JacobianMatrix in
theorem finite_matrix_estimate_5 : polynomial_differential_condition_17 := by
  intro n P
  refine ⟨4 * (1 + ((∑ j, (P.e j : ℝ)) + |P.B|) + P.frame_residual⁻¹) ^ 4, ?_⟩
  intro X u g i k hX hu hrel dif_105
  have pri_105 := frame_imaginary_bounds P hu i
  have h_loc_1268 := frame_imaginary_bounds P hu k
  have he0 : ∀ j, (0 : ℝ) ≤ (P.e j : ℝ) * u.im := fun j =>
    mul_nonneg (Nat.cast_nonneg _) (by linarith [hu.2.2])
  obtain ⟨twisted_real_part_cosine_bound, has_fderiv_at_im_of_has_deriv_at⟩ := mobius_relation_coordinates hrel
  have hdet' : (g.det : ℝ) = (g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0 := by
    rw [Matrix.det_fin_two]; push_cast; ring
  have hpos : (0 : ℝ) < g.det := by exact_mod_cast hrel.1
  have hK0 : (0 : ℝ) ≤ (∑ j, (P.e j : ℝ)) + |P.B| := (abs_nonneg _).trans pri_105.1
  have hy : 0 < P.frame_residual := P.frame_residual_pos
  have hs := frame_residual_bound (g 0 0) (g 0 1) (g 1 0) (g 1 1) (P.β u i).re (P.β u i).im
    (P.β u k).re (P.β u k).im ((∑ j, (P.e j : ℝ)) + |P.B|) P.frame_residual X
    (1 + ((∑ j, (P.e j : ℝ)) + |P.B|) + P.frame_residual⁻¹)
    (int_cast_zero_or_abs_ge_one _) (int_cast_zero_or_abs_ge_one _) (int_cast_zero_or_abs_ge_one _) pri_105.1 h_loc_1268.1 hy
    (by linarith [pri_105.2, he0 i]) (by linarith [h_loc_1268.2, he0 k]) (by rw [← hdet']; exact hpos)
    (by rw [← hdet']; exact dif_105) hX (by have := inv_pos.2 hy; linarith)
    (by have := inv_pos.2 hy; linarith) (by linarith) twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at
  intro a b
  fin_cases a <;> fin_cases b
  · exact hs.1
  · exact hs.2.1
  · exact hs.2.2.1
  · exact hs.2.2.2

end EllipticFunctionArithmetic.H
