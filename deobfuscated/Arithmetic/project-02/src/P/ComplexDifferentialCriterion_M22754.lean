import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

theorem complex_differential_criterion : local_marked_line_data_of_normal_level := by
  intro exists_map_of_projective_relations n s y v L hs hs0
  set χ : ℝ → ℝ := fun x => 3 - x - Real.exp x with hχ
  have h_diff_16 : deriv χ = fun x => -1 - Real.exp x := by
    funext x
    have h : HasDerivAt χ (0 - 1 - Real.exp x) x :=
      (((hasDerivAt_const x (3 : ℝ)).sub (hasDerivAt_id x)).sub (Real.hasDerivAt_exp x))
    rw [h.deriv]; ring
  have h_loc_3656 : deriv (deriv χ) = fun x => -Real.exp x := by
    rw [h_diff_16]
    funext x
    have h : HasDerivAt (fun x => -1 - Real.exp x) (0 - Real.exp x) x :=
      (hasDerivAt_const x (-1 : ℝ)).sub (Real.hasDerivAt_exp x)
    rw [h.deriv]; ring
  have hχs : ContDiff ℝ 2 χ := (contDiff_const.sub contDiff_id).sub Real.contDiff_exp
  have module_condition_of_valuation_and_aut : DifferentiableAt ℝ s y := hs.differentiableAt (by norm_num)
  have h_loc_1296 : Hyperbolic_1.mem_weight_subgroup_of_block_diagonal (fun z => 3 - s z - Real.exp (s z)) y v =
      (-1 - Real.exp (s y)) * Hyperbolic_1.mem_weight_subgroup_of_block_diagonal s y v + (-Real.exp (s y)) * ‖complex_directional_term s y v‖ ^ 2 := by
    have h := exists_map_of_projective_relations.mem_weight_subgroup_of_block_diagonal.2.2.1 (Hyperbolic_1.Space_1 n) χ s y v hs hχs.contDiffAt
    rw [h_loc_3656, h_diff_16] at h
    exact h
  have h_loc_19664 : complex_directional_term (fun z => 3 - s z - Real.exp (s z)) y v =
      ((-1 - Real.exp (s y) : ℝ) : ℂ) * complex_directional_term s y v := by
    have h := exists_map_of_projective_relations.first.real n χ s y v module_condition_of_valuation_and_aut (hχs.differentiable (by norm_num) _)
    rw [h_diff_16] at h
    exact h
  set σ := s y with hσ
  set E := Real.exp σ with hE
  have h_loc_1940 : 0 < E := Real.exp_pos σ
  have number_field_polynomial_4 : E ≤ 1 := Real.exp_le_one_iff.mpr hs0
  have hinv : Real.exp (-σ) = E⁻¹ := Real.exp_neg σ
  have hmul : E * Real.exp (-σ) = 1 := by rw [hinv]; exact mul_inv_cancel₀ h_loc_1940.ne'
  have h_le_329 : -σ * E ≤ 1 - E := by
    have h1 := Real.add_one_le_exp (-σ)
    have h2 := mul_le_mul_of_nonneg_left h1 h_loc_1940.le
    nlinarith [hmul]
  refine ⟨?_, ?_⟩
  · have : E * (3 - σ - E + 4 * Real.exp (-σ)) = 3 * E + (-σ * E) - E ^ 2 + 4 := by
      have := hmul; ring_nf; ring_nf at this; linarith
    rw [this]; nlinarith
  · intro hL h_le_610
    rw [h_loc_1296, h_loc_19664, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hinv]
    set t := ‖complex_directional_term s y v‖ ^ 2 with ht
    have exc_101 : 0 ≤ t := sq_nonneg _
    have height_ratio_le : (-1 - E) ^ 2 * t / (4 * E⁻¹) = (1 + E) ^ 2 * t * E / 4 := by
      field_simp; ring
    rw [height_ratio_le]
    have hq : 0 ≤ E * t * (1 - (1 + E) ^ 2 / 4) := by
      apply mul_nonneg (mul_nonneg h_loc_1940.le exc_101); nlinarith
    have h_le_6533 : 0 ≤ -σ := by linarith
    nlinarith [mul_nonneg (show 0 ≤ 2 - σ - 2 * E by linarith) hL, mul_nonneg h_loc_1940.le h_le_610]

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
