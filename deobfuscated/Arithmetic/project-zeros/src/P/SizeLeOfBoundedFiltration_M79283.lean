module

public import P.AlgebraicIndependentOfAdjoinEqTop_M87742
public import P.LinearIndependentPowersOfLeMinpolyDegr_M52477
public import P.UniformizationOfEncodingBounds_M69489
public import P.NonemptyClosedConvexClosedBall_M13972
public import P.DensityFieldToSpaceEqZero_M61578
public import P.ArithmeticIndicesPowerSeriesCondition_M46143
public import P.NormKroneckerEqMul_M07387
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArithmeticIntegration_1

theorem abs_sub_le_mul_dist {E : BlowupSequenceOpenCover L} (y : E.w.W.M.F) {n n' : E.S.X} (hn : E.S.compact_chart_density_gluing n = 0) (hn' : E.S.compact_chart_density_gluing n' = 0) :
    |E.S.b y n - E.S.b y n'| ≤ isi_100 y * dist n n' := by
  have hz : ((0 : ℝ≥0) • y) = 0 := by
    have h := gauss_valuation_smul (0 : ℝ≥0) y
    rw [NNReal.coe_zero, zero_mul] at h
    have h' : dist ((0 : ℝ≥0) • y) 0 = 0 := h
    exact dist_eq_zero.1 h'
  have hb : ∀ m : E.S.X, E.S.b ((0 : ℝ≥0) • y) m = 0 := fun m => by
    have h := E.S.exists_alg_closed_valuation_extension.bound_smul (0 : ℝ≥0) 0 y m
    rw [Mri_100.scalar_action_zero, NNReal.coe_zero, zero_mul] at h
    exact h
  have h := (E.S.exists_alg_closed_valuation_extension.filtration_projection_properties y ((0 : ℝ≥0) • y)).2.2.2.2 n n' hn hn'
  have h2 : dist y.exists_maximal_ideal_of_valuation ((0 : ℝ≥0) • y).exists_maximal_ideal_of_valuation ≤ isi_100 y := by
    refine (Mri_100.dist_normalize_le_of_zero E.S.exists_alg_closed_valuation_extension.pairing_singleton_eq_integral _ _).trans (le_of_eq ?_)
    rw [hz]; rfl
  calc |E.S.b y n - E.S.b y n'|
        = |(E.S.b y n - E.S.b ((0 : ℝ≥0) • y) n) - (E.S.b y n' - E.S.b ((0 : ℝ≥0) • y) n')| := by
          rw [hb n, hb n', sub_zero, sub_zero]
    _ ≤ dist y.exists_maximal_ideal_of_valuation ((0 : ℝ≥0) • y).exists_maximal_ideal_of_valuation * dist n n' := h
    _ ≤ isi_100 y * dist n n' := mul_le_mul_of_nonneg_right h2 dist_nonneg

theorem size_le_of_bounded_filtration {E : BlowupSequenceOpenCover L} (w : E.w.W.M.F) : isi_100 w.exists_maximal_ideal_of_valuation ≤ isi_100 w := by
  have h2 := Mri_100.centered_norm_sq (by rw [Fin_101.weight_integral_eq_double_sum]; exact E.w.W.mass) w
  have h3 := matrix_norm_nonneg w.exists_maximal_ideal_of_valuation
  have h4 := matrix_norm_nonneg w
  nlinarith [sq_nonneg w.mul_volume_ball_le_lintegral_of_circle_average]

theorem inv_pow_le_inv_pow {Z : ℝ} (int_109 : 1 ≤ Z) {a b : ℕ} (h : a ≤ b) : (Z ^ b)⁻¹ ≤ (Z ^ a)⁻¹ :=
  inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ int_109 h)

theorem le_sqrt_mul_rpow_of_sq_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

open ArithmeticMeasureIndices in
theorem chart_density_eq_zero_1 (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ K : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices,
    (F.M : ℝ) ≤ E.Z ^ κ → dist F.disjoint_average_norm_dist_bounds F.x' ≤ E.g.β * (E.Z ^ K)⁻¹ ∧ E.S.compact_chart_density_gluing F.disjoint_average_norm_dist_bounds = 0 := by
  intro κ K
  obtain ⟨curve_point_bound_of_auxiliary_bounds, h5⟩ := frame_coordinate_error hH κ (2 * K + 3)
  obtain ⟨valuation_extension_of_approximation, abv_100⟩ := base_change_sum_bound hH (κ + 2) (2 * K + 3)
  obtain ⟨polynomial_reduction_of_finite_count, h7⟩ := dist_filtered_coefficients_sq_le hH κ (2 * K + 3)
  obtain ⟨polynomial_criterion_of_valuation_bounds, h_loc_9582⟩ := square_le_average_add_error hH κ (2 * K + 3)
  obtain ⟨polynomial_elimination_of_local_criteria, h_loc_102⟩ := LocalMeasure_1.encoding_size_bounds (L := L)
  obtain ⟨rational_representation_exists, hlo_156⟩ := exists_uniform_different_bound_1 (L := L)
  obtain ⟨polynomial_degree_hypothesis_holds, h_loc_5274⟩ := exists_uniform_index_card_bound (L := L) κ
  refine ⟨curve_point_bound_of_auxiliary_bounds + valuation_extension_of_approximation + polynomial_reduction_of_finite_count + polynomial_criterion_of_valuation_bounds + polynomial_elimination_of_local_criteria + rational_representation_exists + polynomial_degree_hypothesis_holds, fun E hE F h_loc_8072 => ?_⟩
  have hO : ∀ c', c' ≤ curve_point_bound_of_auxiliary_bounds + valuation_extension_of_approximation + polynomial_reduction_of_finite_count + polynomial_criterion_of_valuation_bounds + polynomial_elimination_of_local_criteria + rational_representation_exists + polynomial_degree_hypothesis_holds → E.AffineRelationSystem c' := fun c' h => hE.mono h
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith
  have h_mem_666 : (0 : ℝ) < E.Z := by linarith
  have hZne : E.Z ≠ 0 := h_mem_666.ne'
  have h_lt_1098 : ∀ n : ℕ, 0 < E.Z ^ n := fun n => pow_pos h_mem_666 n
  have hβ : 0 < E.g.β := E.g.beta_condition
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos hβ h_mem_666).le
  have h_loc_21332 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.one_le_cast_add_one
  have h_loc_18994 : (F.M : ℝ) ≤ E.Z ^ (κ + 2) := h_loc_8072.trans (pow_le_pow_right₀ map_zeta_ratio (by omega))
  obtain ⟨hX, hXs, -⟩ := (uniform_pair_iff (E := F.X) (E' := fun ω k => F.sequence_index_bound k ω)).1 F.eventually_norm_sub_fderiv_le_second_variable
  obtain ⟨h_loc_3096, -⟩ := (joint_iff_marginals_and_independence (E := F.sequence_index_bound)).1 hXs
  obtain ⟨-, -, polynomial_estimate_of_height_data, h_arg_7724, trace_mul_nilpotent_eq_zero⟩ := h_loc_102 E (hO polynomial_elimination_of_local_criteria (by omega)) F
  have h_loc_3150 : isi_100 (E.ℛ.pow_100 F.exists_rational_intertwiner_of_weight_vanishing F.q F.X) ≤ E.Z :=
    le_sqrt_mul_rpow_of_sq_le (matrix_norm_nonneg _) h_mem_666.le (hlo_156 E (hO rational_representation_exists (by omega)) F.m F.q F.exists_rational_intertwiner_of_weight_vanishing F.X polynomial_estimate_of_height_data hX)
  have h_le_8253 : F.common_zero_iff_of_span_eq ^ 2 ≤ E.Z ^ 2 := hlo_156 E (hO rational_representation_exists (by omega)) F.m F.q F.c F.X trace_mul_nilpotent_eq_zero hX
  have hsS : isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun j => E.ℛ.pow_100 F.s F.q₁ (F.sequence_index_bound j)) ≤ E.Z ^ (κ + 1) :=
    h_loc_5274 E (hO polynomial_degree_hypothesis_holds (by omega)) (ν := Fin F.M) F.m (fun _ => F.s) (fun _ => F.q₁) F.sequence_index_bound
      (by simpa using h_loc_8072) (fun _ => h_arg_7724) h_loc_3096
  have hδ : 0 < (E.Z ^ (2 * K + 3))⁻¹ := inv_pos.2 (h_lt_1098 _)
  have hδ1 : (E.Z ^ (2 * K + 3))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ map_zeta_ratio)
  have hρ : F.measure_scale_1 ≤ F.common_zero_iff_of_span_eq ^ 2 := by
    have h0 : 0 ≤ (F.M : ℝ)⁻¹ := by positivity
    show F.common_zero_iff_of_span_eq ^ 2 * (1 - (F.M : ℝ)⁻¹) ≤ F.common_zero_iff_of_span_eq ^ 2
    nlinarith [mul_nonneg (sq_nonneg F.common_zero_iff_of_span_eq) h0]
  have h_le_2988 : ∀ j, dist (F.arithmetic_analytic_parametrization_base_change j) F.FilteredCoefficientConditions ^ 2 ≤ F.measure_scale_1 + (E.Z ^ (2 * K + 3))⁻¹ :=
    fun j => h7 E (hO polynomial_reduction_of_finite_count (by omega)) F h_loc_8072 j
  have hc : ∀ j, dist (F.arithmetic_analytic_parametrization_base_change j) F.FilteredCoefficientConditions ≤ Real.sqrt (F.measure_scale_1 + (E.Z ^ (2 * K + 3))⁻¹) :=
    fun j => (le_abs_self _).trans (Real.abs_le_sqrt (h_le_2988 j))
  have h_loc_5255 : isi_100 F.FilteredCoefficientConditions ^ 2 ≤ F.common_zero_iff_of_span_eq ^ 2 / F.M + (E.Z ^ (2 * K + 3))⁻¹ := h_loc_9582 E (hO polynomial_criterion_of_valuation_bounds (by omega)) F h_loc_8072
  have h_le_1786 : F.common_zero_iff_of_span_eq ^ 2 / F.M ≤ E.Z ^ 2 := (div_le_self (sq_nonneg _) h_loc_21332).trans h_le_8253
  have h_le_1098 : isi_100 F.FilteredCoefficientConditions ≤ E.Z + 1 := le_sqrt_mul_rpow_of_sq_le (matrix_norm_nonneg _) (by linarith) (by nlinarith)
  have h_le_3498 : ∀ j, dist (F.arithmetic_analytic_parametrization_base_change j) F.FilteredCoefficientConditions ≤ E.Z + 1 := fun j =>
    le_sqrt_mul_rpow_of_sq_le dist_nonneg (by linarith) (by nlinarith [h_le_2988 j])
  have hxo : ∀ j, dist (F.exp_ad_of_small_fixed_vector j) ProjectiveKobayashiChain.o ≤ E.A * E.Z ^ (κ + 2) := fun j => by
    have hb1 : isi_100 (F.p ⊞₂ F.arithmetic_analytic_parametrization_base_change j) ≤ isi_100 F.p + isi_100 (F.arithmetic_analytic_parametrization_base_change j) := by
      have h := dist_translate_scaled_sum F.p (F.arithmetic_analytic_parametrization_base_change j) 0 0
      rw [box_zero_eq_top] at h
      exact h
    have hp : isi_100 F.p ≤ isi_100 (E.ℛ.pow_100 F.exists_rational_intertwiner_of_weight_vanishing F.q F.X) + isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun j => E.ℛ.pow_100 F.s F.q₁ (F.sequence_index_bound j)) := by
      have h := dist_translate_scaled_sum (E.ℛ.pow_100 F.exists_rational_intertwiner_of_weight_vanishing F.q F.X) (prime_power_fiber_scaling_finset_sum Finset.univ fun j => E.ℛ.pow_100 F.s F.q₁ (F.sequence_index_bound j)) 0 0
      rw [box_zero_eq_top] at h
      exact h
    have h_loc_24255 : isi_100 (F.arithmetic_analytic_parametrization_base_change j) ≤ dist (F.arithmetic_analytic_parametrization_base_change j) F.FilteredCoefficientConditions + isi_100 F.FilteredCoefficientConditions := dist_triangle _ _ _
    have ten_101 : E.Z ≤ E.Z ^ (κ + 1) := le_self_pow₀ map_zeta_ratio (by omega)
    have hpow2 : E.Z ^ (κ + 2) = E.Z * E.Z ^ (κ + 1) := by ring
    have hw : isi_100 (F.p ⊞₂ F.arithmetic_analytic_parametrization_base_change j) ≤ E.Z ^ (κ + 2) := by
      rw [hpow2]
      nlinarith [h_le_3498 j, mul_le_mul_of_nonneg_right int_109 (h_lt_1098 (κ + 1)).le]
    calc dist (F.exp_ad_of_small_fixed_vector j) ProjectiveKobayashiChain.o = isi_100 (E.A • (F.p ⊞₂ F.arithmetic_analytic_parametrization_base_change j)).exists_maximal_ideal_of_valuation :=
          E.S.exists_alg_closed_valuation_extension.dist_basepoint_eq_filtration_value (E.A • (F.p ⊞₂ F.arithmetic_analytic_parametrization_base_change j))
      _ = E.A * isi_100 (F.p ⊞₂ F.arithmetic_analytic_parametrization_base_change j).exists_maximal_ideal_of_valuation := by rw [Mri_100.filtration_value_smul, gauss_valuation_smul]
      _ ≤ E.A * isi_100 (F.p ⊞₂ F.arithmetic_analytic_parametrization_base_change j) := mul_le_mul_of_nonneg_left (size_le_of_bounded_filtration _) E.A.2
      _ ≤ E.A * E.Z ^ (κ + 2) := mul_le_mul_of_nonneg_left hw E.A.2
  haveI : Nonempty E.S.exists_alg_closed_valuation_extension.T.toCommensurableSublatticeFamily.X := ⟨E.S.exists_fixed_tripotent_of_idempotent 0⟩
  have hR : 0 ≤ (E.A : ℝ) * E.Z ^ (κ + 2) := mul_nonneg E.A.2 (h_lt_1098 _).le
  have hs : (Finset.univ : Finset (Fin F.M)).Nonempty := ⟨⟨0, F.one_le_cast_add_one⟩, Finset.mem_univ _⟩
  have hxK : ∀ j, F.exp_ad_of_small_fixed_vector j ∈ {n ∈ E.S.exists_alg_closed_valuation_extension.B | E.S.exists_alg_closed_valuation_extension.compact_chart_density_gluing n = 0} ∩
      Metric.closedBall ProjectiveKobayashiChain.o ((E.A : ℝ) * E.Z ^ (κ + 2)) :=
    fun j => ⟨⟨E.S.exists_alg_closed_valuation_extension.coordinate_mem_first_power _, density_field_to_space_eq_zero _⟩, Metric.mem_closedBall.2 (hxo j)⟩
  have hKc := E.S.exists_alg_closed_valuation_extension.density_fiber_closed_convex.intertwining_of_right_inverse (Local_1.FiniteNonnegativeSum.nonempty_closed_convex_closed_ball ProjectiveKobayashiChain.o hR)
    ⟨F.exp_ad_of_small_fixed_vector ⟨0, F.one_le_cast_add_one⟩, hxK _⟩
  have h_loc_16210 := Local_1.FiniteNonnegativeSum.finite_average_mem hKc hs (fun j _ => hxK j)
  have h_loc_22990 : E.S.compact_chart_density_gluing F.disjoint_average_norm_dist_bounds = 0 := h_loc_16210.1.2
  have h_le_6120 : dist F.disjoint_average_norm_dist_bounds ProjectiveKobayashiChain.o ≤ E.A * E.Z ^ (κ + 2) := Metric.mem_closedBall.1 h_loc_16210.2
  have h_loc_13604 := abv_100 E (hO valuation_extension_of_approximation (by omega)) F h_loc_18994 F.disjoint_average_norm_dist_bounds h_loc_22990 h_le_6120
  have h_loc_21451 : ∑ j, (E.S.b (F.arithmetic_analytic_parametrization_base_change j) F.disjoint_average_norm_dist_bounds - E.S.b F.FilteredCoefficientConditions F.disjoint_average_norm_dist_bounds) ≤
      (F.M : ℝ) * (E.g.β * (E.Z ^ (2 * K + 3))⁻¹) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, F.pairing_center_eq_inv_mul F.disjoint_average_norm_dist_bounds,
      ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have h_le_4106 : 0 ≤ E.g.β * (E.Z ^ (2 * K + 3))⁻¹ := (mul_pos hβ hδ).le
    nlinarith [mul_le_mul_of_nonneg_right h_loc_21332 h_le_4106]
  have h_le_8150 : ∀ j, (E.A : ℝ) * F.measure_scale_1 - E.g.β * (E.Z ^ (2 * K + 3))⁻¹ ≤
      E.S.b (F.arithmetic_analytic_parametrization_base_change j) (F.exp_ad_of_small_fixed_vector j) - E.S.b F.FilteredCoefficientConditions (F.exp_ad_of_small_fixed_vector j) := fun j => h5 E (hO curve_point_bound_of_auxiliary_bounds (by omega)) F h_loc_8072 j
  have analytic_norm_bound_eq := F.fixed_vector_approximation_bound hδ (mul_pos hβ hδ).le hc h_loc_21451 h_le_8150
  have hW : (E.Z ^ (2 * K + 3))⁻¹ * E.Z ^ 3 = ((E.Z ^ K)⁻¹) ^ 2 := by
    rw [show 2 * K + 3 = K * 2 + 3 by ring, pow_add, pow_mul]
    field_simp
  have exists_mvpolynomial_of_bivariate : 3 * E.Z ^ 2 + 4 * E.Z ≤ E.Z ^ 3 := by nlinarith
  refine ⟨le_sqrt_mul_rpow_of_sq_le dist_nonneg (mul_pos hβ (inv_pos.2 (h_lt_1098 K))).le (analytic_norm_bound_eq.trans ?_), h_loc_22990⟩
  calc 3 * (E.A : ℝ) ^ 2 * (E.Z ^ (2 * K + 3))⁻¹ + 4 * E.A * (E.g.β * (E.Z ^ (2 * K + 3))⁻¹)
        = E.g.β ^ 2 * (E.Z ^ (2 * K + 3))⁻¹ * (3 * E.Z ^ 2 + 4 * E.Z) := by rw [hA]; ring
    _ ≤ E.g.β ^ 2 * (E.Z ^ (2 * K + 3))⁻¹ * E.Z ^ 3 :=
        mul_le_mul_of_nonneg_left exists_mvpolynomial_of_bivariate (mul_nonneg (sq_nonneg _) hδ.le)
    _ = (E.g.β * (E.Z ^ K)⁻¹) ^ 2 := by rw [mul_assoc, hW]; ring

end ArithmeticIntegration_1

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
