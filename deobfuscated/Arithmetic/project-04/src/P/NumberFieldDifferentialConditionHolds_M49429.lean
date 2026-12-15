import Mathlib
import P.NormComplexSinSq_M15326

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.ComplexDifferentiation_2

open Complex Set Filter Topology Metric

theorem weierstrass_differentiability : residue_matrix_condition_6.WeierstrassPolynomials_1.A.number_field_differential_condition_15 := by
  intro φ Y M ε n hodd h_loc_24771 hε hd hper hM ind_103 t ht
  obtain ⟨p, hp⟩ := hodd
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) h_loc_24771
  have first_period_eq : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp; linarith))
  have h_loc_21381 : closure (im ⁻¹' Ioo (-Y) Y) = {t : ℂ | |t.im| ≤ Y} := by
    rw [Complex.closure_preimage_im, closure_Ioo (by linarith)]
    ext z; simp [abs_le]
  have hUo : IsOpen (im ⁻¹' Ioo (-Y) Y) := isOpen_Ioo.preimage continuous_im
  have hUS : im ⁻¹' Ioo (-Y) Y ⊆ {t : ℂ | |t.im| ≤ Y} := by rw [← h_loc_21381]; exact subset_closure
  have h_loc_7783 : Differentiable ℂ (iterated_function_value φ p n) := by unfold iterated_function_value complex_prime_term; fun_prop
  have module_condition_of_valuation_and_aut : Differentiable ℂ (complex_power_sum n) := fun z => (has_deriv_at_complex_sine n z).differentiableAt
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun w => φ w - iterated_function_value φ p n w := ⟨_, rfl⟩
  have hgd : DifferentiableOn ℂ g (im ⁻¹' Ioo (-Y) Y) := by
    rw [hg]; exact (hd.mono hUS).sub h_loc_7783.differentiableOn
  have mem_bot_of_is_algebraic : ContinuousOn g (closure (im ⁻¹' Ioo (-Y) Y)) := by
    rw [h_loc_21381, hg]; exact hd.continuousOn.sub h_loc_7783.continuous.continuousOn
  have h_loc_20651 : ∀ w : ℂ, |w.im| ≤ Y → g (w + 1) = g w := by
    intro w hw; rw [hg]; simp only [weighted_sum_add_one, hper w hw]
  have h_loc_13054 : ∀ z, complex_power_sum n z = 0 → g z = 0 := by
    intro z hz; rw [hg]; exact (interpolation_error_zero_and_real φ hp hY.le hper hz).1
  have h_loc_11508 : ∀ z, complex_power_sum n z = 0 → z ∈ im ⁻¹' Ioo (-Y) Y := by
    intro z hz
    have := (interpolation_error_zero_and_real φ hp hY.le hper hz).2
    simp only [mem_preimage, mem_Ioo, this]; constructor <;> linarith
  have house_zero_2 : ∀ z ∈ im ⁻¹' Ioo (-Y) Y, complex_power_sum n z = 0 → g z = 0 ∧ deriv (complex_power_sum n) z ≠ 0 :=
    fun z _ hz => ⟨h_loc_13054 z hz, deriv_ne_zero_of_complex_power_sum_eq_zero hn hz⟩
  have hout : ∀ z ∈ closure (im ⁻¹' Ioo (-Y) Y), z ∉ im ⁻¹' Ioo (-Y) Y → complex_power_sum n z ≠ 0 :=
    fun z _ hz h0 => hz (h_loc_11508 z h0)
  have h_le_1179 := quotient_bound_of_simple_zeros hUo hgd module_condition_of_valuation_and_aut mem_bot_of_is_algebraic house_zero_2 hout
  have hcont : ContinuousOn (valuation_eval_degree_bound g (complex_power_sum n)) {t : ℂ | |t.im| ≤ Y} := h_loc_21381 ▸ h_le_1179.continuousOn
  have hanti : ∀ u : ℂ, |u.im| ≤ Y → valuation_eval_degree_bound g (complex_power_sum n) (u + 1) = - valuation_eval_degree_bound g (complex_power_sum n) u := by
    intro u hu
    by_cases hs0 : complex_power_sum n u = 0
    · have h_loc_11646 := h_loc_11508 u hs0
      have hs1 : complex_power_sum n (u + 1) = 0 := by rw [complex_component_sum hp, hs0, neg_zero]
      rw [evaluation_at_zero_eq_deriv_ratio hs1, evaluation_at_zero_eq_deriv_ratio hs0]
      have con_105 : deriv g (u + 1) = deriv g u := by
        rw [← deriv_comp_add_const]
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [hUo.mem_nhds h_loc_11646] with x hx
        exact h_loc_20651 x (hUS hx)
      rw [con_105, deriv_complex_power_sum_add_one hp, div_neg]
    · have hs1 : complex_power_sum n (u + 1) ≠ 0 := by rw [complex_component_sum hp]; exact neg_ne_zero.2 hs0
      rw [eval_eq_div_of_ne_zero hs1, eval_eq_div_of_ne_zero hs0,           h_loc_20651 u hu, complex_component_sum hp, div_neg]
  have h_loc_19115 : ∀ m : ℕ, ∀ u : ℂ, |u.im| ≤ Y → ‖valuation_eval_degree_bound g (complex_power_sum n) (u + m)‖ = ‖valuation_eval_degree_bound g (complex_power_sum n) u‖ := by
    intro m
    induction m with
    | zero => intro u _; simp
    | succ k ih =>
      intro u hu
      have hk : |(u + (k : ℂ)).im| ≤ Y := by simpa using hu
      rw [Nat.cast_succ, ← add_assoc, hanti _ hk, norm_neg, ih u hu]

  obtain ⟨padic_matrix_set_transform, h_le_5319⟩ : ∃ padic_matrix_set_transform : ℝ, ∀ z ∈ (re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y), ‖valuation_eval_degree_bound g (complex_power_sum n) z‖ ≤ padic_matrix_set_transform := by
    have h_subset_38 : re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y ⊆ {t : ℂ | |t.im| ≤ Y} := by
      intro z hz; simp only [mem_inter_iff, mem_preimage, mem_Icc] at hz
      show |z.im| ≤ Y
      exact abs_le.2 hz.2
    have h_loc_1432 : IsCompact (re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y) := by
      refine Metric.isCompact_of_isClosed_isBounded
        ((isClosed_Icc.preimage continuous_re).inter (isClosed_Icc.preimage continuous_im)) ?_
      refine (isBounded_closedBall (x := (0 : ℂ)) (r := 1 + Y)).subset ?_
      intro z hz
      simp only [mem_inter_iff, mem_preimage, mem_Icc] at hz
      rw [mem_closedBall, dist_zero_right]
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      have h1 : |z.re| ≤ 1 := abs_le.2 ⟨by linarith, hz.1.2⟩
      have h2 : |z.im| ≤ Y := abs_le.2 hz.2
      linarith
    exact h_loc_1432.exists_bound_of_continuousOn (hcont.mono h_subset_38)
  have hbound : ∀ z : ℂ, |z.im| ≤ Y → ‖valuation_eval_degree_bound g (complex_power_sum n) z‖ ≤ padic_matrix_set_transform := by
    intro z hz
    have h_loc_8439 : z - (⌊z.re⌋ : ℂ) ∈ re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y := by
      have h1 := Int.floor_le z.re
      have h2 := Int.lt_floor_add_one z.re
      simp only [mem_inter_iff, mem_preimage, mem_Icc, Complex.sub_re, Complex.sub_im,
        Complex.intCast_re, Complex.intCast_im, sub_zero]
      exact ⟨⟨by linarith, by linarith⟩, abs_le.1 hz⟩
    have h_loc_19315 : |(z - (⌊z.re⌋ : ℂ)).im| ≤ Y := by simpa using hz
    obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg ⌊z.re⌋
    · have : z = (z - (⌊z.re⌋ : ℂ)) + (m : ℂ) := by rw [hm]; push_cast; ring
      rw [this, h_loc_19115 m _ h_loc_19315]; exact h_le_5319 _ h_loc_8439
    · have : z - (⌊z.re⌋ : ℂ) = z + (m : ℂ) := by rw [hm]; push_cast; ring
      rw [← h_loc_19115 m z hz, ← this]; exact h_le_5319 _ h_loc_8439
  have h_loc_20222 : 0 < Real.sinh (Real.pi * n * Y) := Real.sinh_pos_iff.2 (by positivity)
  have h_loc_8609 : ∀ z : ℂ, |z.im| = Y →
      ‖valuation_eval_degree_bound g (complex_power_sum n) z‖ ≤ (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y) := by
    intro z hz
    have hei_109 := abs_sinh_le_norm_complex_power_sum n z
    have habs : |Real.sinh (Real.pi * n * z.im)| = Real.sinh (Real.pi * n * Y) := by
      rcases abs_eq (hY.le) |>.1 hz with h | h
      · rw [h, abs_of_pos h_loc_20222]
      · rw [h, mul_neg, Real.sinh_neg, abs_neg, abs_of_pos h_loc_20222]
    rw [habs] at hei_109
    have hs0 : complex_power_sum n z ≠ 0 := by intro h0; rw [h0, norm_zero] at hei_109; linarith
    rw [eval_eq_div_of_ne_zero hs0, norm_div]
    have h_ne_zero_105 : ‖g z‖ ≤ M + n * ε * Real.exp (Real.pi * n * Y) := by
      rw [hg]
      have h1 := norm_sub_le (φ z) (iterated_function_value φ p n z)
      have h2 := hM z (le_of_eq hz)
      have h3 := norm_trigonometric_interpolant_le φ hp ind_103 z
      have h4 : Real.exp (2 * Real.pi * p * |z.im|) ≤ Real.exp (Real.pi * n * Y) := by
        apply Real.exp_le_exp.2
        rw [hz]
        have : (n : ℝ) = 2 * p + 1 := by rw [hp]; push_cast; ring
        rw [this]; nlinarith [Real.pi_pos]
      have h5 : n * ε * Real.exp (2 * Real.pi * p * |z.im|) ≤ n * ε * Real.exp (Real.pi * n * Y) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      simp only
      linarith
    have hA : 0 ≤ M + n * ε * Real.exp (Real.pi * n * Y) := le_trans (norm_nonneg _) h_ne_zero_105
    rw [div_le_div_iff₀ (by linarith) h_loc_20222]
    nlinarith [norm_nonneg (g z), mul_le_mul_of_nonneg_left hei_109 hA]
  have hPL : ∀ z : ℂ, |z.im| ≤ Y →
      ‖valuation_eval_degree_bound g (complex_power_sum n) z‖ ≤ (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y) := by
    intro z hz
    have hz' := abs_le.1 hz
    refine PhragmenLindelof.horizontal_strip (a := -Y) (b := Y) h_le_1179 ?_ ?_ ?_ hz'.1 hz'.2
    · refine ⟨0, div_pos Real.pi_pos (by linarith), 0, ?_⟩
      simp only [zero_mul, Real.exp_zero]
      refine Asymptotics.IsBigO.of_bound padic_matrix_set_transform ?_
      filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with w hw
      rw [norm_one, mul_one]; exact hbound w (hUS hw)
    · intro w hw; exact h_loc_8609 w (by rw [hw, abs_neg, abs_of_pos hY])
    · intro w hw; exact h_loc_8609 w (by rw [hw, abs_of_pos hY])

  have htS : |t.im| ≤ Y := ht.trans h_loc_24771
  have hnt : (n : ℝ) * |t.im| ≤ 1 := by
    have := (le_div_iff₀ hnR).1 ht; linarith
  have h_loc_10914 : φ t = iterated_function_value φ p n t + complex_power_sum n t * valuation_eval_degree_bound g (complex_power_sum n) t := by
    rw [mul_regularized_quotient (h_loc_13054 t), hg]; ring
  have h_loc_18107 : ‖iterated_function_value φ p n t‖ ≤ 24 * n * ε := by
    refine (norm_trigonometric_interpolant_le φ hp ind_103 t).trans ?_
    have h1 : Real.exp (2 * Real.pi * p * |t.im|) ≤ Real.exp Real.pi := by
      apply Real.exp_le_exp.2
      have hnn : (n : ℝ) = 2 * p + 1 := by rw [hp]; push_cast; ring
      have : (2 * p : ℝ) * |t.im| ≤ 1 := by rw [hnn] at hnt; nlinarith [abs_nonneg t.im]
      nlinarith [Real.pi_pos]
    have h2 := exp_pi_lt_twenty_three_and_half
    calc n * ε * Real.exp (2 * Real.pi * p * |t.im|) ≤ n * ε * 24 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 24 * n * ε := by ring
  have hst : ‖complex_power_sum n t‖ ≤ 12 := by
    refine (norm_complex_power_sum_le_cosh n t).trans (le_trans (Real.cosh_le_cosh.2 ?_) cosh_pi_le_twelve)
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hnR]
    nlinarith [Real.pi_pos]
  have h_loc_19600 := hPL t htS
  rw [h_loc_10914]
  calc ‖iterated_function_value φ p n t + complex_power_sum n t * valuation_eval_degree_bound g (complex_power_sum n) t‖
      ≤ ‖iterated_function_value φ p n t‖ + ‖complex_power_sum n t‖ * ‖valuation_eval_degree_bound g (complex_power_sum n) t‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ 24 * n * ε + 12 * ((M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y)) :=
        add_le_add h_loc_18107 (mul_le_mul hst h_loc_19600 (norm_nonneg _) (by norm_num))
    _ = 24 * n * ε + 12 * (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y) := by
        rw [mul_div_assoc]

end residue_matrix_condition_6.WeierstrassPolynomials_1.ComplexDifferentiation_2

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

theorem number_field_differential_condition_holds_3 : residue_matrix_condition_6.WeierstrassPolynomials_1.A.number_field_differential_condition_15 := residue_matrix_condition_6.WeierstrassPolynomials_1.ComplexDifferentiation_2.weierstrass_differentiability

end residue_matrix_condition_6.WeierstrassPolynomials_1
