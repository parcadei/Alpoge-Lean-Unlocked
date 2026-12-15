import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal

namespace w_arith.Hyperbolic_1.DifferentialIntegration.measure_bound_of_analytic_estimates_1.MeasureIntegral

open w_arith.Hyperbolic_1

variable {n : ℕ}

private def weighted_mixed_space_map (n : ℕ) (ζ : ℂ) : Space_1 n →ₗ[ℝ] Space_1 n :=
  ((ζ • LinearMap.id : Space_1 n →ₗ[ℂ] Space_1 n)).restrictScalars ℝ

private lemma weighted_mixed_space_map_apply (ζ : ℂ) (x : Space_1 n) : weighted_mixed_space_map n ζ x = ζ • x := rfl

private lemma det_weighted_mixed_space_map (ζ : ℂ) : LinearMap.det (weighted_mixed_space_map n ζ) = Complex.normSq ζ ^ n := by
  rw [weighted_mixed_space_map, LinearMap.det_restrictScalars, LinearMap.det_smul, LinearMap.det_id, mul_one, map_pow,
    Algebra.norm_complex_eq]
  simp

private lemma lintegral_ball_le_smul {F : Space_1 n → ℝ≥0∞} (hF : Measurable F) {ζ : ℂ}
    (h1 : 1 / 2 < ‖ζ‖) (h2 : ‖ζ‖ < 1) :
    ∫⁻ y in ball (0 : Space_1 n) 1, F y ≤ ∫⁻ x in ball (0 : Space_1 n) 2, F (ζ • x) := by
  have hζ : ζ ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; norm_num at h1
  have hpos : 0 < Complex.normSq ζ := Complex.normSq_pos.mpr hζ
  have dif_105 : LinearMap.det (weighted_mixed_space_map n ζ) ≠ 0 := by
    rw [det_weighted_mixed_space_map]; positivity
  have is_unit_of_matrix_base_change := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Space_1 n)) dif_105
  have hmeas : Measurable (weighted_mixed_space_map n ζ) :=
    (LinearMap.continuous_of_finiteDimensional (weighted_mixed_space_map n ζ)).measurable
  have key : ∫⁻ x, (ball (0 : Space_1 n) 1).indicator F (weighted_mixed_space_map n ζ x) =
      ENNReal.ofReal |(LinearMap.det (weighted_mixed_space_map n ζ))⁻¹| * ∫⁻ y in ball (0 : Space_1 n) 1, F y := by
    rw [← lintegral_map (hF.indicator measurableSet_ball) hmeas, is_unit_of_matrix_base_change, lintegral_smul_measure,
      lintegral_indicator measurableSet_ball, smul_eq_mul]
  rw [det_weighted_mixed_space_map] at key
  set d : ℝ := Complex.normSq ζ ^ n with hd
  have has_matrix_derivative_at_ratio : 0 < d := by positivity
  have exists_normalized_moment_derivative : d ≤ 1 := by
    rw [hd]
    apply pow_le_one₀ hpos.le
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg ζ]
  have blo_104 : ∫⁻ x, (ball (0 : Space_1 n) 1).indicator F (weighted_mixed_space_map n ζ x) ≤
      ∫⁻ x in ball (0 : Space_1 n) 2, F (ζ • x) := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun x => ?_
    by_cases hx : ζ • x ∈ ball (0 : Space_1 n) 1
    · have hx2 : x ∈ ball (0 : Space_1 n) 2 := by
        rw [mem_ball_zero_iff] at hx ⊢
        rw [norm_smul] at hx
        nlinarith [norm_nonneg x]
      rw [weighted_mixed_space_map_apply, indicator_of_mem hx, indicator_of_mem hx2]
    · rw [weighted_mixed_space_map_apply, indicator_of_notMem hx]
      exact bot_le
  have habs : |d⁻¹| = d⁻¹ := abs_of_pos (inv_pos.mpr has_matrix_derivative_at_ratio)
  rw [habs] at key
  calc ∫⁻ y in ball (0 : Space_1 n) 1, F y
      = ENNReal.ofReal d * (ENNReal.ofReal d⁻¹ * ∫⁻ y in ball (0 : Space_1 n) 1, F y) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul has_matrix_derivative_at_ratio.le, mul_inv_cancel₀ has_matrix_derivative_at_ratio.ne', ENNReal.ofReal_one,
          one_mul]
    _ ≤ 1 * ∫⁻ x in ball (0 : Space_1 n) 2, F (ζ • x) := by
        rw [← key]
        gcongr
        exact ENNReal.ofReal_le_one.mpr exists_normalized_moment_derivative
    _ = _ := one_mul _

theorem lintegral_le_of_dilation_average (n : ℕ) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (F : Space_1 n → ℝ≥0∞) (B : ℝ≥0∞),
    Measurable F → (∀ x ∈ ball (0 : Space_1 n) 2, ∫⁻ ζ in ball (0 : ℂ) 1, F (ζ • x) ≤ B) →
      ∫⁻ y in ball (0 : Space_1 n) 1, F y ≤ K * B := by
  set A : Set ℂ := ball (0 : ℂ) 1 ∩ (closedBall (0 : ℂ) (1 / 2))ᶜ with hA
  have h_loc_19119 : IsOpen A := isOpen_ball.inter isClosed_closedBall.isOpen_compl
  have h_measurable_7 : MeasurableSet A := h_loc_19119.measurableSet
  have h_subset_55 : A ⊆ ball (0 : ℂ) 1 := inter_subset_left
  have h_ne_zero_861 : volume A ≠ 0 := by
    refine h_loc_19119.measure_ne_zero volume ⟨(3 / 4 : ℂ), ?_, ?_⟩
    · rw [mem_ball_zero_iff]; norm_num
    · rw [mem_compl_iff, mem_closedBall_zero_iff]; norm_num
  have h_ne_13 : volume A ≠ ⊤ :=
    ((measure_mono h_subset_55).trans_lt measure_ball_lt_top).ne
  refine ⟨volume (ball (0 : Space_1 n) 2) / volume A, (ENNReal.div_lt_top measure_ball_lt_top.ne h_ne_zero_861).ne,
    fun F B hF hB => ?_⟩
  have hmeas : Measurable (Function.uncurry fun (ζ : ℂ) (x : Space_1 n) => F (ζ • x)) :=
    hF.comp (continuous_fst.smul continuous_snd).measurable
  have h1 : (∫⁻ y in ball (0 : Space_1 n) 1, F y) * volume A ≤ volume (ball (0 : Space_1 n) 2) * B := by
    calc (∫⁻ y in ball (0 : Space_1 n) 1, F y) * volume A
        = ∫⁻ _ in A, ∫⁻ y in ball (0 : Space_1 n) 1, F y := (setLIntegral_const A _).symm
      _ ≤ ∫⁻ ζ in A, ∫⁻ x in ball (0 : Space_1 n) 2, F (ζ • x) := by
          refine setLIntegral_mono' h_measurable_7 fun ζ hζ => lintegral_ball_le_smul hF ?_ ?_
          · have := hζ.2
            rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at this
            exact this
          · exact mem_ball_zero_iff.mp hζ.1
      _ = ∫⁻ x in ball (0 : Space_1 n) 2, ∫⁻ ζ in A, F (ζ • x) :=
          lintegral_lintegral_swap hmeas.aemeasurable
      _ ≤ ∫⁻ _ in ball (0 : Space_1 n) 2, B :=
          setLIntegral_mono' measurableSet_ball fun x hx => (lintegral_mono_set h_subset_55).trans (hB x hx)
      _ = volume (ball (0 : Space_1 n) 2) * B := by rw [setLIntegral_const, mul_comm]
  rw [← ENNReal.le_div_iff_mul_le (Or.inl h_ne_zero_861) (Or.inl h_ne_13)] at h1
  rwa [ENNReal.mul_div_right_comm] at h1

end w_arith.Hyperbolic_1.DifferentialIntegration.measure_bound_of_analytic_estimates_1.MeasureIntegral
