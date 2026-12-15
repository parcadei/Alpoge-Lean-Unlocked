import Mathlib
import P.EvalZeroOrEventuallyNeZero_M97975
import P.ExistsWeightedHomogeneousMonicRelation_M11087
import P.EvalAddEqMul_M36421

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.P.PolynomialDifferentials_1

open Filter Topology UpperHalfPlane Metric
open scoped MatrixGroups

noncomputable section

theorem eval_imaginary_shift (u : ℂ) (y : ℝ) :
    eval_product_coeff_relation (u + Complex.I * y) = (Real.exp (-2 * Real.pi * y) : ℂ) * eval_product_coeff_relation u := by
  unfold eval_product_coeff_relation
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (2 * (Real.pi : ℂ) * (y : ℂ)) * Complex.I_mul_I

theorem exponential_decay_estimate {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℝ, 0 ≤ Y ∧ ∀ y : ℝ, Y ≤ y → Real.exp (-2 * Real.pi * y) < ε := by
  obtain ⟨Y, h_mem_1528, hY⟩ := product_relation_small_at_infinity hε
  refine ⟨Y, h_mem_1528, fun y hy => ?_⟩
  have h := hY (Complex.I * y) (by simpa using hy)
  rwa [norm_q_param_1, show (Complex.I * (y : ℂ)).im = y by simp] at h

theorem exp_log_nome (q : ℂ) (hq : q ≠ 0) (c : ℕ) :
    eval_product_coeff_relation (((q.arg / (2 * Real.pi) + c : ℝ) : ℂ) +
      Complex.I * ((-Real.log ‖q‖ / (2 * Real.pi) : ℝ) : ℂ)) = q := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have exh_100 : Complex.log q = (Real.log ‖q‖ : ℂ) + (q.arg : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
  have key : 2 * (Real.pi : ℂ) * Complex.I * (((q.arg / (2 * Real.pi) + c : ℝ) : ℂ) +
      Complex.I * ((-Real.log ‖q‖ / (2 * Real.pi) : ℝ) : ℂ)) =
      Complex.log q + (c : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [exh_100]
    push_cast
    field_simp
    linear_combination (-(Real.log ‖q‖ : ℂ)) * Complex.I_mul_I
  unfold eval_product_coeff_relation
  rw [key, Complex.exp_add, Complex.exp_log hq, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem exists_q_param_preimage_strip {q : ℂ} (hq : q ≠ 0) :
    ∃ u : ℂ, eval_product_coeff_relation u = q ∧ 0 ≤ u.re ∧ u.re ≤ 1 ∧ u.im = -Real.log ‖q‖ / (2 * Real.pi) := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have h1 := Complex.neg_pi_lt_arg q
  have h2 := Complex.arg_le_pi q
  by_cases ha : q.arg < 0
  · refine ⟨_, exp_log_nome q hq 1, ?_, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
      Complex.mul_im] <;> push_cast
    · have : -(1 / 2 : ℝ) < q.arg / (2 * Real.pi) := by
        rw [lt_div_iff₀ hπ]; linarith
      linarith
    · have : q.arg / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos ha hπ
      linarith
    · ring
  · refine ⟨_, exp_log_nome q hq 0, ?_, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
      Complex.mul_im] <;> push_cast
    · have : 0 ≤ q.arg / (2 * Real.pi) := div_nonneg (not_lt.mp ha) hπ.le
      linarith
    · have : q.arg / (2 * Real.pi) ≤ 1 / 2 := by
        rw [div_le_iff₀ hπ]; linarith
      linarith
    · ring

theorem integral_specialization_ne_zero (e : ℕ+) {f : Pol_101} (hf : f ≠ 0) : exists_integral_tuple_nonvanishing e f ≠ 0 := by
  intro h
  obtain ⟨g, hg, hfg, -⟩ := ComplexAnalyticFunctions.differential_cover_transform f
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), fif_100 f (s ^ (e : ℕ)) = 0 := by
    have h0 := ComplexAnalyticFunctions.eventually_eq_comp_pow e f
    rw [h] at h0
    filter_upwards [h0.symm.trans eventually_zero_at_origin] with s hs using hs
  have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), g (s ^ (e : ℕ)) = 0 := by
    filter_upwards [h1, (ComplexAnalyticFunctions.tendsto_complex_pow_zero e (PNat.ne_zero e)).eventually hfg] with s h1 h2
    rw [← h2]
    exact h1
  rcases hg.eventually_eq_zero_or_eventually_ne_zero with h3 | h3
  · exact hf (ComplexAnalyticFunctions.germ_eq_zero_of_eventually_zero f (hfg.trans h3))
  · have h4 := (ComplexAnalyticFunctions.tendsto_pow_punctured_zero_1 e (PNat.ne_zero e)).eventually h3
    obtain ⟨s, hs1, det_eq_weight_two_minor⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and h4).exists
    exact det_eq_weight_two_minor hs1

theorem exists_uniform_norm_imaginary_bounds {n : ℕ} (φ : Fin n → ℂ → ℂ)
    (hB : ∀ k, ∃ B : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B)
    (hY : ∀ k, ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ (φ k q).im) :
    ∃ B y : ℝ, 0 < y ∧ ∀ k, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B ∧ y ≤ (φ k q).im := by
  classical
  choose matrix_reindex_condition h_le_3745 using hB
  choose arithmetic_analytic_parametrization_base_change h_loc_1789 h_loc_24255 using hY
  obtain ⟨B, hB⟩ := exists_upper_bound_finset Finset.univ matrix_reindex_condition
  let s : Finset ℝ := insert 1 (Finset.univ.image arithmetic_analytic_parametrization_base_change)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  refine ⟨B, s.min' hs, ?_, fun k q hq =>
    ⟨(h_le_3745 k q hq).trans (hB k (Finset.mem_univ _)), ?_⟩⟩
  · rcases Finset.mem_insert.mp (s.min'_mem hs) with h | h
    · rw [h]
      exact one_pos
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h
      rw [← hk]
      exact h_loc_1789 k
  · exact (s.min'_le _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ k)))).trans (h_loc_24255 k q hq)

def finite_differential_data {n : ℕ} (e : Fin n → ℕ) (φ : Fin n → ℂ → ℂ)
    (hd : ∀ k, DifferentiableOn ℂ (φ k) (ball 0 1))
    (hb : ∃ B y : ℝ, 0 < y ∧ ∀ k, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B ∧ y ≤ (φ k q).im) :
    FinitePadicDifferentialData n where
  e := e
  φ := φ
  B := Classical.choose hb
  frame_residual := Classical.choose (Classical.choose_spec hb)
  diff := hd
  bound := fun k q hq => ((Classical.choose_spec (Classical.choose_spec hb)).2 k q hq).1
  frame_residual_pos := (Classical.choose_spec (Classical.choose_spec hb)).1
  residual_le_im := fun k q hq => ((Classical.choose_spec (Classical.choose_spec hb)).2 k q hq).2

theorem exponential_scaling_identity (φ : Pol_101) (e' : ℕ) (h : 0 < e' ∨ 0 < (ev φ).im) :
    ∃ h_arg_3475 : ℝ, ∀ mixed_anticommutator_eq_scaled_delta : ℝ, h_arg_3475 ≤ mixed_anticommutator_eq_scaled_delta →
      DifferentiableOn ℂ (fun q => (e' : ℂ) * (Complex.I * mixed_anticommutator_eq_scaled_delta) +
        fif_100 φ ((Real.exp (-2 * Real.pi * mixed_anticommutator_eq_scaled_delta) : ℂ) * q)) (ball 0 1) ∧
      (∃ B : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖(e' : ℂ) * (Complex.I * mixed_anticommutator_eq_scaled_delta) +
        fif_100 φ ((Real.exp (-2 * Real.pi * mixed_anticommutator_eq_scaled_delta) : ℂ) * q)‖ ≤ B) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ ((e' : ℂ) * (Complex.I * mixed_anticommutator_eq_scaled_delta) +
        fif_100 φ ((Real.exp (-2 * Real.pi * mixed_anticommutator_eq_scaled_delta) : ℂ) * q)).im := by
  obtain ⟨g, hg, hfg, -⟩ := ComplexAnalyticFunctions.differential_cover_transform φ
  set wei_121 := fif_100 φ 0 with h_arg_11149
  have hw0 : wei_121 = ev φ := (ComplexAnalyticFunctions.ev_eq_representative_zero φ).symm
  set δ : ℝ := if e' = 0 then wei_121.im / 2 else 1 with hδ
  have h_lt_109 : 0 < δ := by
    simp only [hδ]
    split_ifs with he
    · rcases h with h | h
      · omega
      · rw [hw0]
        linarith
    · exact one_pos
  have hdiff : ∀ᶠ x in 𝓝 (0 : ℂ), DifferentiableAt ℂ (fif_100 φ) x := by
    filter_upwards [hfg.eventuallyEq_nhds, hg.eventually_analyticAt] with x h1 h2
    exact h2.differentiableAt.congr_of_eventuallyEq h1
  have hcont : ∀ᶠ x in 𝓝 (0 : ℂ), ‖fif_100 φ x - wei_121‖ < δ := by
    have hc0 : ContinuousAt (fif_100 φ) 0 := hdiff.self_of_nhds.continuousAt
    filter_upwards [hc0.eventually (Metric.ball_mem_nhds wei_121 h_lt_109)] with x hx
    rwa [dist_eq_norm] at hx
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hdiff.and hcont)
  obtain ⟨h_arg_2844, -, h_loc_23723⟩ := exponential_decay_estimate (lt_min hr one_pos)
  refine ⟨max h_arg_2844 (|wei_121.im| + 2), fun mixed_anticommutator_eq_scaled_delta hy1 => ?_⟩
  set h_loc_7310 := Real.exp (-2 * Real.pi * mixed_anticommutator_eq_scaled_delta) with h_arg_2579
  have h_le_5827 : h_loc_7310 < min r 1 := h_loc_23723 mixed_anticommutator_eq_scaled_delta (le_trans (le_max_left _ _) hy1)
  have h_lt_505 : 0 < h_loc_7310 := Real.exp_pos _
  have hmem : ∀ q ∈ ball (0 : ℂ) 1, dist ((h_loc_7310 : ℂ) * q) 0 < r := by
    intro q hq
    rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_lt_505]
    rw [mem_ball, dist_zero_right] at hq
    have : h_loc_7310 * ‖q‖ ≤ h_loc_7310 * 1 := mul_le_mul_of_nonneg_left hq.le h_lt_505.le
    linarith [min_le_left r 1]
  refine ⟨?_, ⟨‖(e' : ℂ) * (Complex.I * mixed_anticommutator_eq_scaled_delta)‖ + ‖wei_121‖ + δ, fun q hq => ?_⟩, ⟨δ, h_lt_109, fun q hq => ?_⟩⟩
  · intro q hq
    have h1 := (hball (hmem q hq)).1
    exact ((differentiableAt_const _).add
      (h1.comp q (differentiableAt_id.const_mul _))).differentiableWithinAt
  · have h2 := (hball (hmem q hq)).2
    have h3 : ‖fif_100 φ ((h_loc_7310 : ℂ) * q)‖ ≤ ‖wei_121‖ + ‖fif_100 φ ((h_loc_7310 : ℂ) * q) - wei_121‖ := norm_le_insert' _ _
    calc ‖(e' : ℂ) * (Complex.I * mixed_anticommutator_eq_scaled_delta) + fif_100 φ ((h_loc_7310 : ℂ) * q)‖
        ≤ ‖(e' : ℂ) * (Complex.I * mixed_anticommutator_eq_scaled_delta)‖ + ‖fif_100 φ ((h_loc_7310 : ℂ) * q)‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  · have h2 := (hball (hmem q hq)).2
    have h3 : |(fif_100 φ ((h_loc_7310 : ℂ) * q) - wei_121).im| ≤ ‖fif_100 φ ((h_loc_7310 : ℂ) * q) - wei_121‖ :=
      Complex.abs_im_le_norm _
    have has_fderiv_at_im_of_has_deriv_at : ((e' : ℂ) * (Complex.I * mixed_anticommutator_eq_scaled_delta) + fif_100 φ ((h_loc_7310 : ℂ) * q)).im =
        e' * mixed_anticommutator_eq_scaled_delta + (fif_100 φ ((h_loc_7310 : ℂ) * q)).im := by simp
    rw [has_fderiv_at_im_of_has_deriv_at]
    have h4 : wei_121.im - δ ≤ (fif_100 φ ((h_loc_7310 : ℂ) * q)).im := by
      have h5 := neg_abs_le (fif_100 φ ((h_loc_7310 : ℂ) * q) - wei_121).im
      rw [Complex.sub_im] at h5 h3
      linarith
    by_cases he : e' = 0
    · have prime_measure_eq_3 : δ = wei_121.im / 2 := by simp only [hδ, if_pos he]
      rw [prime_measure_eq_3] at h4 ⊢
      rw [he]
      simp only [Nat.cast_zero, zero_mul,      zero_add]
      linarith
    · have prime_measure_eq_3 : δ = 1 := by simp only [hδ, if_neg he]
      rw [prime_measure_eq_3] at h4 ⊢
      have he1 : (1 : ℝ) ≤ e'     := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
      have hy : |wei_121.im| + 2 ≤ mixed_anticommutator_eq_scaled_delta := le_trans (le_max_right _ _) hy1
      have hy0 : 0 ≤ mixed_anticommutator_eq_scaled_delta := by linarith [abs_nonneg wei_121.im]
      nlinarith [neg_abs_le wei_121.im, mul_le_mul_of_nonneg_right he1 hy0]

end

end EllipticFunctionArithmetic.P.PolynomialDifferentials_1
