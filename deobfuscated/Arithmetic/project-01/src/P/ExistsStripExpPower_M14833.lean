import Mathlib
import P.ExistsQuarticDuplicationMatrix_M91851

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.P.PolynomialDifferentials_1

open Filter Topology UpperHalfPlane Metric Polynomial
open scoped MatrixGroups

noncomputable section

theorem exists_nonzero_root_norm_lt {t : ℂ} (ht : t ≠ 0) {M : ℕ} (hM : M ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (htc : ‖t‖ < c ^ M) : ∃ s : ℂ, s ^ M = t ∧ s ≠ 0 ∧ ‖s‖ < c := by
  refine ⟨t ^ ((M : ℂ)⁻¹), Complex.cpow_nat_inv_pow t hM, ?_, ?_⟩
  · intro h
    apply ht
    rw [← Complex.cpow_nat_inv_pow t hM, h, zero_pow hM]
  · by_contra h
    push_neg at h
    have h2 := pow_le_pow_left₀ hc h M
    rw [← norm_pow, Complex.cpow_nat_inv_pow t hM] at h2
    linarith

theorem exists_strip_exp_power {h_loc_7310 : ℝ} (hρ : 0 < h_loc_7310) {M : ℕ} (hM : M ≠ 0) (Y : ℝ) {t : ℂ} (ht : t ≠ 0)
    (htc : ‖t‖ < (h_loc_7310 * Real.exp (-2 * Real.pi * Y)) ^ M) :
    ∃ u : ℂ, ((h_loc_7310 : ℂ) * eval_product_coeff_relation u) ^ M = t ∧ 0 ≤ u.re ∧ u.re ≤ 1 ∧ Y < u.im := by
  obtain ⟨s, hs, hs0, aev_102⟩ := exists_nonzero_root_norm_lt ht hM (by positivity) htc
  have h_loc_19504 : (h_loc_7310 : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hq : s / h_loc_7310 ≠ 0 := div_ne_zero hs0 h_loc_19504
  obtain ⟨u, hu, h_loc_4746, h_loc_16212, has_fderiv_at_im_of_has_deriv_at⟩ := exists_q_param_preimage_strip hq
  refine ⟨u, ?_, h_loc_4746, h_loc_16212, ?_⟩
  · rw [hu, mul_div_cancel₀ _ h_loc_19504, hs]
  · rw [has_fderiv_at_im_of_has_deriv_at]
    have h1 : ‖s / h_loc_7310‖ < Real.exp (-2 * Real.pi * Y) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, div_lt_iff₀ hρ, mul_comm]
      exact aev_102
    have h2 : Real.log ‖s / h_loc_7310‖ < -2 * Real.pi * Y := by
      rw [Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hq)]
      exact h1
    rw [lt_div_iff₀ (by positivity)]
    linarith

theorem norm_scaled_pow_le {h_loc_7310 : ℝ} (h0 : 0 < h_loc_7310) (h1 : h_loc_7310 ≤ 1) {M : ℕ} (hM : M ≠ 0) {q : ℂ}
    (hq : ‖q‖ ≤ 1) : ‖((h_loc_7310 : ℂ) * q) ^ M‖ ≤ h_loc_7310 := by
  have hn : ‖(h_loc_7310 : ℂ) * q‖ ≤ h_loc_7310 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    calc h_loc_7310 * ‖q‖ ≤ h_loc_7310 * 1 := mul_le_mul_of_nonneg_left hq h0.le
      _ = h_loc_7310 := mul_one _
  rw [norm_pow]
  exact (pow_le_of_le_one (norm_nonneg _) (hn.trans h1) hM).trans hn

theorem analytic_at_translated_factor {z0 : ℂ} (h_loc_8439 : z0 ∈ matrix_point_compatibility) : AnalyticAt ℂ (fun t => complex_differential_factor (z0 + t)) 0 := by
  have h : AnalyticAt ℂ complex_differential_factor (z0 + 0) := by
    rw [add_zero]
    exact EllipticFunctionArithmetic.J.elliptic_complex_sequence_estimate.1.1.analyticAt (EllipticFunctionArithmetic.A.LogarithmicDerivative.is_open_matrix_compatibility.mem_nhds h_loc_8439)
  exact h.comp (analyticAt_const.add analyticAt_id)

theorem ball_subset_upper_half_plane {z0 : ℂ} {r : ℝ} (hr : r ≤ z0.im) : ball z0 r ⊆ matrix_point_compatibility := by
  intro w hw
  rw [mem_ball, dist_eq_norm] at hw
  have h := Complex.abs_im_le_norm (w - z0)
  rw [Complex.sub_im] at h
  show 0 < w.im
  linarith [neg_abs_le (w.im - z0.im)]

theorem differential_factor_local_estimate {z0 : ℂ} (h_loc_8439 : z0 ∈ matrix_point_compatibility) :
    polynomial_witness_bound (ComplexAnalyticFunctions.analytic_atlas (fun t => complex_differential_factor (z0 + t)) (analytic_at_translated_factor h_loc_8439)) 1 := by
  intro p hp exi_115
  have hfA := ComplexAnalyticFunctions.analytic_representative_eventually_eq (fun t => complex_differential_factor (z0 + t)) (analytic_at_translated_factor h_loc_8439)
  have hf1 : fif_100 (1 : Pol_101) =ᶠ[𝓝 0] 1 := eventually_eq_of_germ_eq_1 _ _ rfl
  have h2 : ∀ᶠ t in 𝓝 (0 : ℂ), p.eval (complex_differential_factor (z0 + t)) = 0 := by
    filter_upwards [exi_115, hfA, hf1] with t h1 h2 h3
    have h2' : fif_100 (ComplexAnalyticFunctions.analytic_atlas (fun t => complex_differential_factor (z0 + t)) (analytic_at_translated_factor h_loc_8439)) t =
      complex_differential_factor (z0 + t) := h2
    have h_loc_24669 : fif_100 (1 : Pol_101) t = 1 := h3
    rw [h2', h_loc_24669] at h1
    simpa using h1
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp h2
  have hr : 0 < min ε z0.im := lt_min hε h_loc_8439
  refine infinite_image_complex_differential_factor EllipticFunctionArithmetic.J.elliptic_complex_sequence_estimate isOpen_ball (ball_subset_upper_half_plane (min_le_right _ _))
    ⟨z0, mem_ball_self hr⟩ ((Polynomial.finite_setOf_isRoot hp).subset ?_)
  rintro _ ⟨w, hw, rfl⟩
  have h := hb (show dist (w - z0) 0 < ε by
    rw [dist_zero_right, ← dist_eq_norm]
    exact lt_of_lt_of_le hw (min_le_left _ _))
  rw [add_sub_cancel] at h
  exact h

theorem mobius_one_apply (w : ℂ) : exists_polynomial_mobius_transform 1 w = w := by simp [exists_polynomial_mobius_transform]

theorem number_field_of_analytic_condition (h_arg_2010 : analytic_derivative_bound_4) : exists_reverse_compatibility_same_weight := by
  classical
  intro n V i hi z0 h_loc_8439
  have hJ1 := EllipticFunctionArithmetic.J.elliptic_complex_sequence_estimate
  set A := ComplexAnalyticFunctions.analytic_atlas (fun t => complex_differential_factor (z0 + t)) (analytic_at_translated_factor h_loc_8439) with h_arg_14139
  obtain ⟨M, h_arg_3475, -, h_loc_9143⟩ := exists_quartic_duplication_matrix h_arg_2010 V i hi A 1 (differential_factor_local_estimate h_loc_8439)
  have first_period_eq : (M : ℕ) ≠ 0 := PNat.ne_zero M
  have hfA := ComplexAnalyticFunctions.analytic_representative_eventually_eq (fun t => complex_differential_factor (z0 + t)) (analytic_at_translated_factor h_loc_8439)
  have hf1 : fif_100 (1 : Pol_101) =ᶠ[𝓝 0] 1 := eventually_eq_of_germ_eq_1 _ _ rfl
  obtain ⟨h_loc_22067, congruent_one_pow, hb1⟩ := Metric.eventually_nhds_iff.mp (hfA.and hf1)
  obtain ⟨DedekindArithmetic_10, -, h_le_5311⟩ := exponential_decay_estimate (lt_min one_pos (half_pos h_loc_8439))
  set mixed_anticommutator_eq_scaled_delta := max h_arg_3475 DedekindArithmetic_10 with h_arg_5765
  set h_loc_7310 := Real.exp (-2 * Real.pi * mixed_anticommutator_eq_scaled_delta) with h_arg_2579
  have h_le_5827 : h_loc_7310 < min 1 (z0.im / 2) := h_le_5311 mixed_anticommutator_eq_scaled_delta (le_max_right _ _)
  have h_lt_505 : 0 < h_loc_7310 := Real.exp_pos _
  have h_le_6050 : h_loc_7310 ≤ 1 := (lt_of_lt_of_le h_le_5827 (min_le_left _ _)).le
  have h_lt_884 : h_loc_7310 < z0.im / 2 := lt_of_lt_of_le h_le_5827 (min_le_right _ _)
  set h_inj_147 : ℂ → ℂ := fun q => z0 + ((h_loc_7310 : ℂ) * q) ^ (M : ℕ) with h_arg_8530
  have h_diff_31 : DifferentiableOn ℂ h_inj_147 (ball 0 1) :=
    ((differentiable_const _).add (((differentiable_const _).mul differentiable_id).pow _)).differentiableOn
  have eval2_smul_of_is_homogeneous : ∀ q ∈ ball (0 : ℂ) 1, ‖((h_loc_7310 : ℂ) * q) ^ (M : ℕ)‖ ≤ h_loc_7310 := fun q hq =>
    norm_scaled_pow_le h_lt_505 h_le_6050 first_period_eq (by rw [mem_ball, dist_zero_right] at hq; exact hq.le)
  obtain ⟨transpose_pair_matrix_mul_self, h_arg_12934, h_arg_12007⟩ := h_loc_9143 mixed_anticommutator_eq_scaled_delta (le_max_left _ _) 0 h_inj_147 h_diff_31
    ⟨‖z0‖ + 1, fun q hq => (norm_add_le _ _).trans (by linarith [eval2_smul_of_is_homogeneous q hq])⟩
    ⟨z0.im / 2, half_pos h_loc_8439, fun q hq => by
      have h1 := Complex.abs_im_le_norm (((h_loc_7310 : ℂ) * q) ^ (M : ℕ))
      have h2 := neg_abs_le (((h_loc_7310 : ℂ) * q) ^ (M : ℕ)).im
      simp only [h_arg_8530, Complex.add_im]
      linarith [eval2_smul_of_is_homogeneous q hq]⟩
  obtain ⟨period_representation_condition_1, h_loc_17860⟩ := complex_coordinate_mem_of_estimate hJ1 transpose_pair_matrix_mul_self V.G
  set signed_indices := max period_representation_condition_1 1 with h_arg_6181
  set ρ := min h_loc_22067 ((h_loc_7310 * Real.exp (-2 * Real.pi * signed_indices)) ^ (M : ℕ)) with h_loc_19799
  have h_lt_112 : 0 < ρ := lt_min congruent_one_pow (by positivity)
  have h_le_1071 : ρ ≤ (h_loc_7310 * Real.exp (-2 * Real.pi * signed_indices)) ^ (M : ℕ) := min_le_right _ _
  have h_loc_5392 : ∀ β ∈ transpose_pair_matrix_mul_self, ∀ u : ℂ, β.β u i = z0 + ((h_loc_7310 : ℂ) * eval_product_coeff_relation u) ^ (M : ℕ) := by
    intro β hβ u
    obtain ⟨he, hφ, -⟩ := h_arg_12934 β hβ
    simp [FinitePadicDifferentialData.β, he, hφ, h_arg_8530]
  have h_mem_822 : ∀ β ∈ transpose_pair_matrix_mul_self, ∀ w : ℂ, 0 < ‖w - z0‖ → ‖w - z0‖ < ρ → ∃ u ∈ matrix_point_compatibility, β.β u i = w := by
    intro β hβ w hw0 hw
    obtain ⟨u, hu, -, -, has_fderiv_at_im_of_has_deriv_at⟩ := exists_strip_exp_power h_lt_505 first_period_eq signed_indices (norm_pos_iff.mp hw0) (lt_of_lt_of_le hw h_le_1071)
    refine ⟨u, show 0 < u.im by linarith [le_max_right period_representation_condition_1 1], ?_⟩
    rw [h_loc_5392 β hβ u, hu]
    ring
  have over_object : ∀ β ∈ transpose_pair_matrix_mul_self, ∀ u : ℂ, signed_indices ≤ u.im → complex_coordinate_transform_1 (β.β u) ∈ V.V → Over β V := by
    intro β hβ u hu hV
    refine meromorphic_coordinate_criterion V β i (fun k hk => ?_) ?_ (h_loc_17860 β hβ u (le_trans (le_max_left _ _) hu) hV)
    · obtain ⟨-, -, hc⟩ := h_arg_12934 β hβ
      obtain ⟨he, w, hw⟩ := hc k hk
      exact ⟨he, w, fun u _ => by simp [FinitePadicDifferentialData.β, he, hw]⟩
    · let U : Set ℂ := ball z0 ρ ∩ {z0}ᶜ
      have hUo : IsOpen U := isOpen_ball.inter isOpen_compl_singleton
      have h_subset_144 : U ⊆ matrix_point_compatibility := fun w hw => ball_subset_upper_half_plane (r := ρ) (by
        have h1 : (h_loc_7310 * Real.exp (-2 * Real.pi * signed_indices)) ^ (M : ℕ) ≤ h_loc_7310 * Real.exp (-2 * Real.pi * signed_indices) :=
          pow_le_of_le_one (by positivity) (by
            have : Real.exp (-2 * Real.pi * signed_indices) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              nlinarith [Real.pi_pos, le_max_right period_representation_condition_1 1]
            nlinarith) first_period_eq
        have h2 : h_loc_7310 * Real.exp (-2 * Real.pi * signed_indices) ≤ h_loc_7310 := by
          have : Real.exp (-2 * Real.pi * signed_indices) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            nlinarith [Real.pi_pos, le_max_right period_representation_condition_1 1]
          nlinarith
        linarith) hw.1
      have hUne : U.Nonempty := by
        refine ⟨z0 + ((ρ / 2 : ℝ) : ℂ), ?_, ?_⟩
        · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (half_pos h_lt_112)]
          linarith
        · intro h
          have h' : ((ρ / 2 : ℝ) : ℂ) = 0 := by
            have := congrArg (fun x => x - z0) (Set.mem_singleton_iff.mp h)
            simpa using this
          have : ρ / 2 = 0 := by exact_mod_cast h'
          linarith
      refine (infinite_image_complex_differential_factor hJ1 hUo h_subset_144 hUne).mono (Set.image_mono ?_)
      intro w hw
      have hw1 : ‖w - z0‖ < ρ := by rw [← dist_eq_norm]; exact hw.1
      have hw0 : 0 < ‖w - z0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw.2)
      obtain ⟨u, hu, h_mem_1330⟩ := h_mem_822 β hβ w hw0 hw1
      exact ⟨u, hu, h_mem_1330⟩
  refine ⟨ρ, h_lt_112, ↑(transpose_pair_matrix_mul_self.filter (fun β => Over β V)), Finset.finite_toSet _,
    fun β hβ => (Finset.mem_filter.mp hβ).2, ?_, fun β hβ => h_mem_822 β (Finset.mem_filter.mp hβ).1⟩
  intro z hz hV h_loc_4238 hzi
  obtain ⟨u, hu, h_loc_4746, h_loc_16212, has_fderiv_at_im_of_has_deriv_at⟩ :=
    exists_strip_exp_power h_lt_505 first_period_eq signed_indices (norm_pos_iff.mp h_loc_4238) (lt_of_lt_of_le hzi h_le_1071)
  have h_mem_55 : u ∈ R := ⟨h_loc_4746, h_loc_16212, by linarith [le_max_right period_representation_condition_1 1]⟩
  have hu0 : 0 < u.im := by linarith [le_max_right period_representation_condition_1 1]
  have hq : eval_product_coeff_relation (u + Complex.I * mixed_anticommutator_eq_scaled_delta) ^ (M : ℕ) = z i - z0 := by rw [eval_imaginary_shift, ← h_arg_2579, hu]
  have ht : dist (z i - z0) 0 < h_loc_22067 := by
    rw [dist_zero_right]
    exact lt_of_lt_of_le hzi (min_le_left _ _)
  obtain ⟨hA1, hB1⟩ := hb1 ht
  have h_loc_22436 : fif_100 A (z i - z0) = complex_differential_factor (z0 + (z i - z0)) := hA1
  have h_loc_20682 : fif_100 (1 : Pol_101) (z i - z0) = 1 := hB1
  obtain ⟨β, hβ, hg⟩ := h_arg_12007 z hz hV u hu0 (by rw [hq, h_loc_20682]; exact one_ne_zero)
    (by rw [hq, h_loc_22436, h_loc_20682, div_one, add_sub_cancel])
  choose g hg' using hg
  let γ : Fin n → SL(2, ℤ) := fun k => if h : k = i then 1 else g k h
  have normalized_height_eq_log_height_div_degree : z = arithmeticAction_1 γ (β.β u) := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [arithmeticAction_1, γ, dif_pos rfl, mobius_one_apply]
      rw [h_loc_5392 β hβ u, hu]
      ring
    · simp only [arithmeticAction_1, γ, dif_neg hk]
      exact hg' k hk
  have h_mem_2388 : complex_coordinate_transform_1 (β.β u) ∈ V.V := by
    rw [← complex_transform_action_invariant hJ1 γ (fun k => beta_mem_compatible_points β hu0 k), ← normalized_height_eq_log_height_div_degree]
    exact hV
  refine ⟨β, Finset.mem_filter.mpr ⟨hβ, over_object β hβ u has_fderiv_at_im_of_has_deriv_at.le h_mem_2388⟩, u, h_mem_55, γ, by simp [γ], normalized_height_eq_log_height_div_degree⟩

end

end EllipticFunctionArithmetic.P.PolynomialDifferentials_1
