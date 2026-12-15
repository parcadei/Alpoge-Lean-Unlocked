import Mathlib
import P.ExistsStripExpPower_M14833

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.P.PolynomialDifferentials_1

open Filter Topology UpperHalfPlane Metric Polynomial
open scoped MatrixGroups

noncomputable section

theorem eval_product_coeff_sub_int (x : ℂ) (k : ℤ) : eval_product_coeff_relation (x - k) = eval_product_coeff_relation x := by
  unfold eval_product_coeff_relation
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x - k) =
      2 * Real.pi * Complex.I * x + (-k : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem mobius_translation_pow (k : ℤ) {w : ℂ} (hw : w ∈ matrix_point_compatibility) : exists_polynomial_mobius_transform (ModularGroup.T ^ k) w = w + k := by
  have h := mobius_transform_eq_smul (ModularGroup.T ^ k) ⟨w, hw⟩
  rw [ModularGroup.coe_T_zpow_smul_eq] at h
  exact h

theorem complex_coordinate_reconstruction (M : ℕ+) (mixed_anticommutator_eq_scaled_delta : ℝ) (w : ℂ) (a : ℝ) (ha : a * M = w.re) :
    (M : ℂ) * (((a : ℝ) : ℂ) + Complex.I * ((w.im / M - mixed_anticommutator_eq_scaled_delta : ℝ) : ℂ)) +
      Complex.I * ((M : ℂ) * mixed_anticommutator_eq_scaled_delta) = w := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast PNat.ne_zero M
  apply Complex.ext
  · simp
    linarith [mul_comm a (M : ℝ)]
  · simp
    field_simp
    ring

theorem polynomial_witness_bound_one : polynomial_witness_bound 1 (ComplexAnalyticFunctions.analytic_atlas finite_point_modification EllipticFunctionArithmetic.J.elliptic_complex_sequence_estimate.2.2.2.1) := by
  intro p hp exi_115
  have hJ1 := EllipticFunctionArithmetic.J.elliptic_complex_sequence_estimate
  obtain ⟨pol_105, C, h_mem_1528⟩ := hJ1.2.2.2.2.2
  have hfB := ComplexAnalyticFunctions.analytic_representative_eventually_eq finite_point_modification hJ1.2.2.2.1
  have hf1 : fif_100 (1 : Pol_101) =ᶠ[𝓝 0] 1 := eventually_eq_of_germ_eq_1 _ _ rfl
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp (exi_115.and (hfB.and hf1))
  obtain ⟨h_arg_6584, h_arg_1525, h_le_7430⟩ := product_relation_small_at_infinity hε
  set Y' := max (max h_arg_6584 pol_105) 0 with hY'
  have scaled_root_bound : ∀ z : ℂ, Y' < z.im → p.eval (complex_differential_factor z) = 0 := by
    intro z hz
    have h1 : h_arg_6584 ≤ z.im := by linarith [le_max_left h_arg_6584 pol_105, le_max_left (max h_arg_6584 pol_105) 0]
    have h2 : pol_105 ≤ z.im := by linarith [le_max_right h_arg_6584 pol_105, le_max_left (max h_arg_6584 pol_105) 0]
    obtain ⟨hn, hB, h_loc_21736⟩ := hb (show dist (eval_product_coeff_relation z) 0 < ε by rw [dist_zero_right]; exact h_le_7430 z h1)
    have hB' : fif_100 (ComplexAnalyticFunctions.analytic_atlas finite_point_modification hJ1.2.2.2.1) (eval_product_coeff_relation z) = finite_point_modification (eval_product_coeff_relation z) := hB
    have h_loc_7385 : fif_100 (1 : Pol_101) (eval_product_coeff_relation z) = 1 := h_loc_21736
    have hj := (h_mem_1528 z h2).1
    have eva_108 : finite_point_modification (eval_product_coeff_relation z) ≠ 0 := fun h => by rw [h, mul_zero] at hj; exact zero_ne_one hj
    have hn2 : ¬(fif_100 (ComplexAnalyticFunctions.analytic_atlas finite_point_modification hJ1.2.2.2.1) (eval_product_coeff_relation z) ≠ 0 ∧
        p.eval (fif_100 (1 : Pol_101) (eval_product_coeff_relation z) / fif_100 (ComplexAnalyticFunctions.analytic_atlas finite_point_modification hJ1.2.2.2.1) (eval_product_coeff_relation z)) ≠ 0) := hn
    rw [hB', h_loc_7385] at hn2
    have com_102 : 1 / finite_point_modification (eval_product_coeff_relation z) = complex_differential_factor z := by
      rw [one_div]
      exact (eq_inv_of_mul_eq_one_left hj).symm
    rw [com_102] at hn2
    by_contra hc
    exact hn2 ⟨eva_108, hc⟩
  have hUo : IsOpen {z : ℂ | Y' < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h_subset_144 : {z : ℂ | Y' < z.im} ⊆ matrix_point_compatibility := fun z hz => by
    show 0 < z.im
    have : (0 : ℝ) ≤ Y' := le_max_right _ _
    exact lt_of_le_of_lt this hz
  have hUne : ({z : ℂ | Y' < z.im}).Nonempty := ⟨Complex.I * ((Y' + 1 : ℝ) : ℂ), by simp⟩
  refine infinite_image_complex_differential_factor hJ1 hUo h_subset_144 hUne ((Polynomial.finite_setOf_isRoot hp).subset ?_)
  rintro _ ⟨z, hz, rfl⟩
  exact scaled_root_bound z hz

theorem number_field_result_of_analytic_condition (h_arg_2010 : analytic_derivative_bound_4) : local_evaluation_statistic_eq_zero := by
  classical
  intro n V i hi
  have hJ1 := EllipticFunctionArithmetic.J.elliptic_complex_sequence_estimate
  obtain ⟨pol_105, C, h_mem_1528⟩ := hJ1.2.2.2.2.2
  set h_loc_6597 := ComplexAnalyticFunctions.analytic_atlas finite_point_modification hJ1.2.2.2.1 with h_arg_2510
  obtain ⟨M, h_arg_3475, -, h_loc_9143⟩ := exists_quartic_duplication_matrix h_arg_2010 V i hi 1 h_loc_6597 polynomial_witness_bound_one
  have first_period_eq : (M : ℕ) ≠ 0 := PNat.ne_zero M
  have hMr : (0 : ℝ) < M := by exact_mod_cast PNat.pos M
  have hfB := ComplexAnalyticFunctions.analytic_representative_eventually_eq finite_point_modification hJ1.2.2.2.1
  have hf1 : fif_100 (1 : Pol_101) =ᶠ[𝓝 0] 1 := eventually_eq_of_germ_eq_1 _ _ rfl
  obtain ⟨h_loc_22067, congruent_one_pow, hb1⟩ := Metric.eventually_nhds_iff.mp (hfB.and hf1)
  obtain ⟨h_arg_6584, -, h_le_7430⟩ := product_relation_small_at_infinity congruent_one_pow
  set mixed_anticommutator_eq_scaled_delta := max h_arg_3475 1 with h_arg_5765
  have h_le_3442 : 1 ≤ mixed_anticommutator_eq_scaled_delta := le_max_right _ _
  set h_inj_147 : ℂ → ℂ := fun _ => Complex.I * ((M : ℂ) * mixed_anticommutator_eq_scaled_delta) with h_arg_8530
  have h_loc_17343 : ∀ q, (h_inj_147 q).im = M * mixed_anticommutator_eq_scaled_delta := fun q => by simp [h_arg_8530]
  obtain ⟨transpose_pair_matrix_mul_self, h_arg_12934, h_arg_12007⟩ := h_loc_9143 mixed_anticommutator_eq_scaled_delta (le_max_left _ _) M h_inj_147 (differentiableOn_const _)
    ⟨‖Complex.I * ((M : ℂ) * mixed_anticommutator_eq_scaled_delta)‖, fun _ _ => le_rfl⟩
    ⟨M * mixed_anticommutator_eq_scaled_delta, by positivity, fun q _ => (h_loc_17343 q).ge⟩
  obtain ⟨period_representation_condition_1, h_loc_17860⟩ := complex_coordinate_mem_of_estimate hJ1 transpose_pair_matrix_mul_self V.G
  set signed_indices := max period_representation_condition_1 1 with h_arg_6181
  have h_le_4516 : 1 ≤ signed_indices := le_max_right _ _
  set Y := max (M * (signed_indices + mixed_anticommutator_eq_scaled_delta)) (max h_arg_6584 pol_105) with h_loc_21456
  have h_loc_5392 : ∀ β ∈ transpose_pair_matrix_mul_self, ∀ u : ℂ, β.β u i = (M : ℂ) * u + Complex.I * ((M : ℂ) * mixed_anticommutator_eq_scaled_delta) := by
    intro β hβ u
    obtain ⟨he, hφ, -⟩ := h_arg_12934 β hβ
    simp [FinitePadicDifferentialData.β, he, hφ, h_arg_8530]
  have h_mem_822 : ∀ β ∈ transpose_pair_matrix_mul_self, ∀ w : ℂ, M * mixed_anticommutator_eq_scaled_delta < w.im → ∃ u ∈ matrix_point_compatibility, β.β u i = w := by
    intro β hβ w hw
    refine ⟨((w.re / M : ℝ) : ℂ) + Complex.I * ((w.im / M - mixed_anticommutator_eq_scaled_delta : ℝ) : ℂ), ?_, ?_⟩
    · show 0 < (((w.re / M : ℝ) : ℂ) + Complex.I * ((w.im / M - mixed_anticommutator_eq_scaled_delta : ℝ) : ℂ)).im
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add]
      rw [sub_pos, lt_div_iff₀ hMr]
      linarith
    · rw [h_loc_5392 β hβ]
      exact complex_coordinate_reconstruction M mixed_anticommutator_eq_scaled_delta w _ (by field_simp)
  have over_object : ∀ β ∈ transpose_pair_matrix_mul_self, ∀ u : ℂ, signed_indices ≤ u.im → complex_coordinate_transform_1 (β.β u) ∈ V.V → Over β V := by
    intro β hβ u hu hV
    refine meromorphic_coordinate_criterion V β i (fun k hk => ?_) ?_ (h_loc_17860 β hβ u (le_trans (le_max_left _ _) hu) hV)
    · obtain ⟨-, -, hc⟩ := h_arg_12934 β hβ
      obtain ⟨he, w, hw⟩ := hc k hk
      exact ⟨he, w, fun u _ => by simp [FinitePadicDifferentialData.β, he, hw]⟩
    · have hUo : IsOpen {w : ℂ | M * mixed_anticommutator_eq_scaled_delta < w.im} := isOpen_lt continuous_const Complex.continuous_im
      have h_subset_144 : {w : ℂ | M * mixed_anticommutator_eq_scaled_delta < w.im} ⊆ matrix_point_compatibility := fun w hw => by
        show 0 < w.im
        have : (0 : ℝ) ≤ M * mixed_anticommutator_eq_scaled_delta := by positivity
        exact lt_of_le_of_lt this hw
      have hUne : ({w : ℂ | M * mixed_anticommutator_eq_scaled_delta < w.im}).Nonempty :=
        ⟨Complex.I * ((M * mixed_anticommutator_eq_scaled_delta + 1 : ℝ) : ℂ), by simp⟩
      refine (infinite_image_complex_differential_factor hJ1 hUo h_subset_144 hUne).mono (Set.image_mono ?_)
      intro w hw
      obtain ⟨u, hu, h_mem_1330⟩ := h_mem_822 β hβ w hw
      exact ⟨u, hu, h_mem_1330⟩
  have h_le_1457 : M * (signed_indices + mixed_anticommutator_eq_scaled_delta) ≤ Y := le_max_left _ _
  refine ⟨Y, ↑(transpose_pair_matrix_mul_self.filter (fun β => Over β V)), Finset.finite_toSet _, fun β hβ => ?_, ?_,
    fun β hβ w hw => h_mem_822 β (Finset.mem_filter.mp hβ).1 w ?_⟩
  · obtain ⟨h_le_7586, hO⟩ := Finset.mem_filter.mp hβ
    refine ⟨hO, ?_⟩
    rw [(h_arg_12934 β h_le_7586).1]
    exact PNat.pos M
  · intro z hz hV hzi
    have h_le_7723 : pol_105 ≤ (z i).im := by linarith [le_max_right h_arg_6584 pol_105, le_max_right (M * (signed_indices + mixed_anticommutator_eq_scaled_delta)) (max h_arg_6584 pol_105)]
    have h_le_6412 : h_arg_6584 ≤ (z i).im := by linarith [le_max_left h_arg_6584 pol_105, le_max_right (M * (signed_indices + mixed_anticommutator_eq_scaled_delta)) (max h_arg_6584 pol_105)]
    set x := (z i).re / M with h_arg_1444
    set transfer_of_algebraic_independent_images : ℤ := ⌊x⌋ * ((M : ℕ) : ℤ) with h_arg_4732
    set u : ℂ := ((Int.fract x : ℝ) : ℂ) + Complex.I * (((z i).im / M - mixed_anticommutator_eq_scaled_delta : ℝ) : ℂ) with h_arg_9824
    have hfr : Int.fract x * M = (z i - transfer_of_algebraic_independent_images).re := by
      rw [Complex.sub_re, Complex.intCast_re, h_arg_4732]
      push_cast
      rw [← Int.self_sub_floor, h_arg_1444]
      field_simp
    have hzu : (M : ℂ) * u + Complex.I * ((M : ℂ) * mixed_anticommutator_eq_scaled_delta) = z i - transfer_of_algebraic_independent_images := by
      have h := complex_coordinate_reconstruction M mixed_anticommutator_eq_scaled_delta (z i - transfer_of_algebraic_independent_images) (Int.fract x) hfr
      rw [Complex.sub_im, Complex.intCast_im, sub_zero] at h
      exact h
    have h_loc_24750 : u.im = (z i).im / M - mixed_anticommutator_eq_scaled_delta := by simp [h_arg_9824]
    have h_le_2871 : signed_indices ≤ u.im := by
      rw [h_loc_24750, le_sub_iff_add_le, le_div_iff₀ hMr]
      linarith
    have hu0 : 0 < u.im := by linarith
    have h_mem_55 : u ∈ R := ⟨by simp [h_arg_9824, Int.fract_nonneg], by
      have h := (Int.fract_lt_one x).le
      simpa [h_arg_9824] using h, by linarith⟩
    have hq : eval_product_coeff_relation (u + Complex.I * mixed_anticommutator_eq_scaled_delta) ^ (M : ℕ) = eval_product_coeff_relation (z i) := by
      rw [← eval_product_coeff_sub_int (z i) transfer_of_algebraic_independent_images, ← hzu, ← add_zero ((M : ℂ) * u + _), show
        (M : ℂ) * u + Complex.I * ((M : ℂ) * mixed_anticommutator_eq_scaled_delta) + 0 = ((M : ℕ) : ℂ) * (u + Complex.I * mixed_anticommutator_eq_scaled_delta) + 0 by
          push_cast
          ring, exponential_nat_mul_add]
      simp [eval_product_coeff_relation]
    have ht : dist (eval_product_coeff_relation (z i)) 0 < h_loc_22067 := by
      rw [dist_zero_right]
      exact h_le_7430 _ h_le_6412
    obtain ⟨hB1, h_loc_5274⟩ := hb1 ht
    have h_loc_20682 : fif_100 h_loc_6597 (eval_product_coeff_relation (z i)) = finite_point_modification (eval_product_coeff_relation (z i)) := hB1
    have h_loc_4044 : fif_100 (1 : Pol_101) (eval_product_coeff_relation (z i)) = 1 := h_loc_5274
    have hj := (h_mem_1528 (z i) h_le_7723).1
    have eva_108 : finite_point_modification (eval_product_coeff_relation (z i)) ≠ 0 := fun h => by rw [h, mul_zero] at hj; exact zero_ne_one hj
    obtain ⟨β, hβ, hg⟩ := h_arg_12007 z hz hV u hu0 (by rw [hq, h_loc_20682]; exact eva_108)
      (by rw [hq, h_loc_20682, h_loc_4044, one_div]; exact eq_inv_of_mul_eq_one_left hj)
    choose g hg' using hg
    let γ : Fin n → SL(2, ℤ) := fun k => if h : k = i then ModularGroup.T ^ transfer_of_algebraic_independent_images else g k h
    have normalized_height_eq_log_height_div_degree : z = arithmeticAction_1 γ (β.β u) := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp only [arithmeticAction_1, γ, dif_pos rfl]
        rw [mobius_translation_pow transfer_of_algebraic_independent_images (beta_mem_compatible_points β hu0 _), h_loc_5392 β hβ u, hzu]
        ring
      · simp only [arithmeticAction_1, γ, dif_neg hk]
        exact hg' k hk
    have h_mem_2388 : complex_coordinate_transform_1 (β.β u) ∈ V.V := by
      rw [← complex_transform_action_invariant hJ1 γ (fun k => beta_mem_compatible_points β hu0 k), ← normalized_height_eq_log_height_div_degree]
      exact hV
    refine ⟨β, Finset.mem_filter.mpr ⟨hβ, over_object β hβ u h_le_2871 h_mem_2388⟩, u, h_mem_55, γ, ?_, normalized_height_eq_log_height_div_degree⟩
    simp only [γ, dif_pos rfl]
    exact Subgroup.zpow_mem_zpowers _ _
  · have : (0 : ℝ) ≤ M * signed_indices := by positivity
    nlinarith

end

end EllipticFunctionArithmetic.P.PolynomialDifferentials_1

namespace EllipticFunctionArithmetic.P

theorem zilber_pink_height_of_derivative_bound (complex_real_data : continuous_derivative_bound_3) : height_condition_finitely_generated_subfield :=
  ⟨PolynomialDifferentials_1.number_field_of_analytic_condition complex_real_data.2.2, PolynomialDifferentials_1.number_field_result_of_analytic_condition complex_real_data.2.2⟩

end EllipticFunctionArithmetic.P
