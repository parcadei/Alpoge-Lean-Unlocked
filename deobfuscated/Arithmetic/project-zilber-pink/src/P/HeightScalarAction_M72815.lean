module
public import P.DistLeOfRareResidueError_M33057
public import P.EventuallyAndOfFieldExtensions_M51302
public import P.SmulStepBounds_M76334
public import P.ResidueMapEqOfPrime_M34081
import P.DistNormalizeLeOfZero_M88122
import P.ExistsUniformWeightPowerBound_M00188

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1.ArithmeticMeasure_5

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace PrimeMeasure_9

theorem height_scalar_action (w : FlatUltrafilterModel L) (y : w.W.M.F) (c : ℝ) : w.height_1 (y.represents_ultralimit_scalar_action c) = w.height_1 y := by
  simp only [Ext.height_1, Mri_100.shift_step]
  rw [MeasureTheory.integral_sub_right_eq_self (fun a => w.finite_model_statistic (y.step a)) c]

theorem exists_parity_approximation_1 (w : FlatUltrafilterModel L) {y : w.W.M.F} {R B δ : ℝ} (hy : w.IsRat y R B) (hδ : 0 < δ) :
    ∃ y', w.type_a_weight_parity_condition y' ∧ scale_radius_condition_1 y' δ (R + 2 * δ) ∧ w.height_1 y' ≤ B ∧ dist y' y ≤ 2 * δ ∧ |y'.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * δ ∧
      y.represents_ultralimit_scalar_action (-(2 * δ)) ≤ y' ∧ y' ≤ y := by
  have hm : paired_integrals_eq_diagonal (w.W.M.Sub Unit) = 1 := diagonal_mass_eq_one w
  obtain ⟨θ, hθ, hD⟩ := Ext.exists_agreeing_functional (h := w.toExt) hy.fin hδ
  have hdist : dist ((y.modular_transition δ θ hδ).represents_ultralimit_scalar_action (-θ)) y ≤ 2 * δ := by
    have h1 := Mri_100.dist_scalar_action hm (y.modular_transition δ θ hδ) (-θ)
    have h2 := Mri_100.dist_discretization_le (θ := θ) hδ y
    rw [hm, Real.sqrt_one, mul_one] at h2
    have h3 := dist_triangle ((y.modular_transition δ θ hδ).represents_ultralimit_scalar_action (-θ)) (y.modular_transition δ θ hδ) y
    rw [dist_comm (y.modular_transition δ θ hδ) y] at h3
    rw [h1, abs_neg, abs_of_nonneg hθ.1] at h3
    linarith [hθ.2]
  refine ⟨(y.modular_transition δ θ hδ).represents_ultralimit_scalar_action (-θ), weight_parity_scalar_action w (Ext.parity_modular_transition (h := w.toExt) hδ hy.fin) _,
    ?_, ?_, hdist, ?_, ?_, ?_⟩
  · refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
    · simp only [Mri_100.shift_step, Mri_100.rounded_filtration_step, sub_neg_eq_add, add_sub_cancel_right]
      rw [mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
    · simp only [Mri_100.shift_step, Mri_100.rounded_filtration_step, sub_neg_eq_add, add_sub_cancel_right]
      refine top_le_iff.1 ?_
      calc (⊤ : w.W.M.Sub Unit) = y.step (-R) := hy.range.1.symm
        _ ≤ _ := y.anti ?_
      have h := Int.ceil_lt_add_one (-(R + 2 * δ) / δ)
      have h' : δ * ⌈-(R + 2 * δ) / δ⌉ < δ * (-(R + 2 * δ) / δ + 1) := mul_lt_mul_of_pos_left h hδ
      rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at h'
      linarith [hθ.2]
    · simp only [Mri_100.shift_step, Mri_100.rounded_filtration_step, sub_neg_eq_add, add_sub_cancel_right]
      apply hy.range.2
      have h := Int.le_ceil (a / δ)
      have h' : δ * (a / δ) ≤ δ * ⌈a / δ⌉ := mul_le_mul_of_nonneg_left h hδ.le
      rw [mul_div_cancel₀ _ hδ.ne'] at h'
      linarith [hθ.1]
  · rw [height_scalar_action]; exact hD.trans hy.ht
  · exact ((PrimeLocalAnalysis.dist_normalize_le_of_zero hm _ hy.mean).2).trans hdist
  · intro a
    simp only [Mri_100.shift_step, Mri_100.rounded_filtration_step, sub_neg_eq_add, add_sub_cancel_right]
    apply y.anti
    have h := Int.ceil_lt_add_one (a / δ)
    have h' : δ * ⌈a / δ⌉ < δ * (a / δ + 1) := mul_lt_mul_of_pos_left h hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at h'
    linarith [hθ.2]
  · intro a
    simp only [Mri_100.shift_step, Mri_100.rounded_filtration_step, sub_neg_eq_add, add_sub_cancel_right]
    apply y.anti
    have h := Int.le_ceil (a / δ)
    have h' : δ * (a / δ) ≤ δ * ⌈a / δ⌉ := mul_le_mul_of_nonneg_left h hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at h'
    linarith [hθ.1]

theorem scale_ratio_le_delta_of_log_bound {S δ ρ B B' L c d Λ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (h_lt_505 : 0 < ρ)
    (h_mem_1920 : ρ ≤ 2 * S) (hB0 : 0 ≤ B) (h_ne_155 : 0 ≤ B') (hB : B ≤ S) (hB' : B' ≤ S) (h_lt_325 : 0 ≤ L)
    (hL : L ≤ 3 * Real.log S) (hc0 : 0 ≤ c) (hc : c ≤ S) (has_matrix_derivative_at_ratio : 0 ≤ d) (hd : d ≤ S) (hΛ : S ^ 10 ≤ Λ) :
    d * (B + B' + c * ρ * L) / (δ ^ 2 / (32 * ρ) * Λ) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have prime_bound_le : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have h_le_3902 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_mem_1551 : Real.log S ≤ S := (Real.log_le_sub_one_of_pos hS0).trans (by linarith)
  have h_le_4880 : c * ρ ≤ S * (2 * S) := mul_le_mul hc h_mem_1920 h_lt_505.le hS0.le
  have h_le_2481 : c * ρ * L ≤ S * (2 * S) * (3 * S) :=
    mul_le_mul h_le_4880 (hL.trans (by linarith)) h_lt_325 (by positivity)
  have analytic_condition_12 : S ≤ S ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have eval_zero_combination_eq_sq : S * (2 * S) * (3 * S) = 6 * S ^ 3 := by ring
  have hN : B + B' + c * ρ * L ≤ 8 * S ^ 3 := by linarith
  have lie_103 : 0 ≤ B + B' + c * ρ * L := by positivity
  have h_le_4383 : d * (B + B' + c * ρ * L) ≤ S * (8 * S ^ 3) := mul_le_mul hd hN lie_103 hS0.le
  have h_le_2738 : 0 ≤ d * (B + B' + c * ρ * L) := mul_nonneg has_matrix_derivative_at_ratio lie_103
  have a1 : 32 * ρ * (d * (B + B' + c * ρ * L)) ≤ 32 * (2 * S) * (S * (8 * S ^ 3)) :=
    mul_le_mul (by linarith) h_le_4383 h_le_2738 (by positivity)
  have h2 : (100 : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by norm_num) hS 2
  have h3 : 1 ≤ (S * δ) ^ 3 := one_le_pow₀ hSd
  have a3 : 512 * S ^ 5 ≤ S ^ 7 := by
    calc 512 * S ^ 5 ≤ S ^ 2 * S ^ 5 := mul_le_mul_of_nonneg_right (by norm_num at h2; linarith) (by positivity)
      _ = S ^ 7 := by ring
  have le_one_sub_inv_mul : S ^ 7 ≤ δ ^ 3 * Λ := by
    calc S ^ 7 = S ^ 7 * 1 := by ring
      _ ≤ S ^ 7 * (S * δ) ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = S ^ 10 * δ ^ 3 := by ring
      _ ≤ Λ * δ ^ 3 := mul_le_mul_of_nonneg_right hΛ (by positivity)
      _ = δ ^ 3 * Λ := by ring
  have iterate_two_pow_le_ack : 32 * (2 * S) * (S * (8 * S ^ 3)) = 512 * S ^ 5 := by ring
  have iterate_ack_le_higher_ack : d * (B + B' + c * ρ * L) * (32 * ρ) = 32 * ρ * (d * (B + B' + c * ρ * L)) := by ring
  rw [div_le_iff₀ (by positivity)]
  rw [show δ * (δ ^ 2 / (32 * ρ) * Λ) = δ ^ 3 * Λ / (32 * ρ) by field_simp, le_div_iff₀ (by positivity)]
  linarith

end PrimeMeasure_9

open PrimeMeasure_9 in
set_option maxHeartbeats 400000 in
theorem rational_pair_estimate (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (hω : w.GeneratedFunctionAlgebra ω) {S δ : ℝ} (hS : 100 ≤ S)
    (hc : w.extension_set_of_finset ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ} (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S)
    (hB' : B' ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) {y z : w.W.M.F} (hy : w.IsRat y R B) (hz : w.IsRat z R' B') :
    ∃ v, w.IsRat v (R + R' + δ) (B + B' + 10 * w.extension_set_of_finset * (R + R' + 1) * Real.log S) ∧ dist v (y ⊞₂ z) ≤ δ ∧
      filtration_comparison (R' + δ) v y ∧
      ω.hol_101 δ fun P => dist (w.dist_le_of_rare_residue_error P v) (w.dist_le_of_rare_residue_error P y ⊞₂ w.dist_le_of_rare_residue_error P z) ≤ δ ∧
        dist y z ≤ dist (w.dist_le_of_rare_residue_error P y) (w.dist_le_of_rare_residue_error P z) + δ := by
  classical
  have hS0 : 0 < S := by linarith
  have prime_bound_le : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hm : paired_integrals_eq_diagonal (w.W.M.Sub Unit) = 1 := diagonal_mass_eq_one w
  have hlo_118 : 0 ≤ R := hy.range.nonneg_of_filtration_level hm
  have h_loc_22411 : 0 ≤ R' := hz.range.nonneg_of_filtration_level hm
  have hB0 : 0 ≤ B := (Ext.lie_word_height_nonneg (h := w.toExt) hy.fin).trans hy.ht
  have h_ne_155 : 0 ≤ B' := (Ext.lie_word_height_nonneg (h := w.toExt) hz.fin).trans hz.ht
  have hc0 : 0 ≤ w.extension_set_of_finset := le_trans (by norm_num) w.radial_contraction.hundred
  have hdc : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.radial_contraction.finite_conjugates_of_integral_tuple
  obtain ⟨h_le_5827, h_mem_1920, exh_100⟩ := max_add_margin_bounds hS hδ hδ₁ hlo_118 h_loc_22411 hR hR'
  have has_matrix_derivative_at_ratio : 0 < δ / 40 := by positivity
  obtain ⟨y', exists_map_of_commuting_action, my, derivation_y_eq, exists_gl_of_dyadic_inverse, specialize_coefficients, ly, uy⟩ := exists_parity_approximation_1 w hy has_matrix_derivative_at_ratio
  obtain ⟨z', finite_of_separating_valuations, prime_ideal_matrix_lift, ReductionBounds, derivation_eq_on_transcendence_basis, specialize_integer_variables, mem_span_bounded_kernel_vectors, valuation_map_eq_one_1⟩ := exists_parity_approximation_1 w hz has_matrix_derivative_at_ratio
  have h_loc_23855 := le_max_left R R'
  have h_loc_16714 := le_max_right R R'
  generalize h_loc_19799 : max R R' + 2 * (δ / 40) = ρ at h_le_5827 h_mem_1920 exh_100
  have h_loc_20286 : scale_radius_condition_1 y' (δ / 40) ρ := ⟨my.1, top_le_iff.1 (my.2.1.symm.trans_le (y'.anti (by linarith))),
    fun a ha => my.2.2 a (by linarith)⟩
  have h_loc_3177 : scale_radius_condition_1 z' (δ / 40) ρ := ⟨prime_ideal_matrix_lift.1, top_le_iff.1 (prime_ideal_matrix_lift.2.1.symm.trans_le (z'.anti (by linarith))),
    fun a ha => prime_ideal_matrix_lift.2.2 a (by linarith)⟩
  have hyr : filtration_level_condition y' (R + 2 * (δ / 40)) := ⟨my.2.1, my.2.2⟩
  have hzr : filtration_level_condition z' (R' + 2 * (δ / 40)) := ⟨prime_ideal_matrix_lift.2.1, prime_ideal_matrix_lift.2.2⟩
  have h_le_6006 : δ / 40 ≤ ρ := by linarith
  have h_lt_112 : 0 < ρ := lt_of_lt_of_le has_matrix_derivative_at_ratio h_le_6006
  have fb : w.type_a_weight_parity_condition (y' ⊞₂ z') := Ext.estimate_add_pairing_le (h := w.toExt) exists_map_of_commuting_action finite_of_separating_valuations
  have key : ∀ s : Finset (PadicComplexValuation L), w.height_1 (y' ⊞₂ z') + ∑ q ∈ s, w.log_place_weight q * w.local_pair_estimate q y' z' ρ ≤
      B + B' + w.extension_set_of_finset * ρ * Real.log (2 * ρ / (δ / 40)) := by
    intro s
    have k := w.radial_contraction.box y' z' (δ / 40) ρ has_matrix_derivative_at_ratio h_le_6006 exists_map_of_commuting_action finite_of_separating_valuations h_loc_20286 h_loc_3177 (local_divisor_spaces w) s
      (by intro _ _ _ hq; simp [local_divisor_spaces] at hq)
    simp only [model_divisor_weight_eq_height] at k
    linarith
  have hD0 := Ext.lie_word_height_nonneg (h := w.toExt) fb
  have h_le_6265 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_lt_325 : 0 ≤ Real.log (2 * ρ / (δ / 40)) := Real.log_nonneg (by rw [le_div_iff₀ has_matrix_derivative_at_ratio]; linarith)
  have h_le_2409 : ρ * Real.log (2 * ρ / (δ / 40)) ≤ (R + R' + 1) * (3 * Real.log S) :=
    (mul_le_mul_of_nonneg_left exh_100 h_lt_112.le).trans (mul_le_mul_of_nonneg_right h_le_5827 (by positivity))
  have h_le_6130 : w.extension_set_of_finset * ρ * Real.log (2 * ρ / (δ / 40)) ≤ w.extension_set_of_finset * ((R + R' + 1) * (3 * Real.log S)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h_le_2409 hc0
  have h_loc_21451 : (y ⊞₂ z).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.filtration_sum_projection, hy.mean, hz.mean]; ring
  have h_ne_zero_1195 : dist (y' ⊞₂ z') (y ⊞₂ z) ≤ 4 * (δ / 40) := by
    have := MetricCone.dist_translate_scaled_sum y' z' y z; linarith
  have hwq : dist (y' ⊞₂ z').exists_maximal_ideal_of_valuation (y ⊞₂ z) ≤ 4 * (δ / 40) :=
    ((PrimeLocalAnalysis.dist_normalize_le_of_zero hm (y' ⊞₂ z') h_loc_21451).1).trans h_ne_zero_1195
  have h_loc_9668 : |(y' ⊞₂ z').mul_volume_ball_le_lintegral_of_circle_average| ≤ 4 * (δ / 40) := by
    rw [Mri_100.filtration_sum_projection]; have := abs_add_le y'.mul_volume_ball_le_lintegral_of_circle_average z'.mul_volume_ball_le_lintegral_of_circle_average; linarith
  have finite_family_condition_holds_5 : z' ≤ Mri_100.const (R' + 2 * (δ / 40)) := le_const_of_filtration_level hzr
  have h_le_6872 : Mri_100.const (-(R' + 2 * (δ / 40))) ≤ z' := neg_const_le_of_filtration_level hzr
  have h_mem_2130 : (y' ⊞₂ z').exists_maximal_ideal_of_valuation = (y' ⊞₂ z').represents_ultralimit_scalar_action (-(y' ⊞₂ z').mul_volume_ball_le_lintegral_of_circle_average) := rfl
  have parabolic_automorphism_of_scale := abs_le.1 h_loc_9668
  have hlo : y.represents_ultralimit_scalar_action (-(R' + δ)) ≤ (y' ⊞₂ z').exists_maximal_ideal_of_valuation := by
    rw [h_mem_2130]; intro a
    have h1 : y'.represents_ultralimit_scalar_action (-(R' + 2 * (δ / 40))) ≤ y' ⊞₂ z' := by
      rw [← Mri_100.add_const_eq_scalar_action]; exact Mri_100.box_mono_2 le_rfl h_le_6872
    have e1 := h1 (a + (y' ⊞₂ z').mul_volume_ball_le_lintegral_of_circle_average)
    have e2 := ly (a + (y' ⊞₂ z').mul_volume_ball_le_lintegral_of_circle_average + (R' + 2 * (δ / 40)))
    simp only [Mri_100.shift_step, sub_neg_eq_add] at e1 e2 ⊢
    calc y.step (a + (R' + δ))
        ≤ y.step (a + (y' ⊞₂ z').mul_volume_ball_le_lintegral_of_circle_average + (R' + 2 * (δ / 40)) + 2 * (δ / 40)) := y.anti (by linarith)
      _ ≤ y'.step (a + (y' ⊞₂ z').mul_volume_ball_le_lintegral_of_circle_average + (R' + 2 * (δ / 40))) := e2
      _ ≤ (y' ⊞₂ z').step (a + (y' ⊞₂ z').mul_volume_ball_le_lintegral_of_circle_average) := e1
  have hhi : (y' ⊞₂ z').exists_maximal_ideal_of_valuation ≤ y.represents_ultralimit_scalar_action (R' + δ) := by
    rw [h_mem_2130]; intro a
    have h1 : y' ⊞₂ z' ≤ y'.represents_ultralimit_scalar_action (R' + 2 * (δ / 40)) := by
      rw [← Mri_100.add_const_eq_scalar_action]; exact Mri_100.box_mono_2 le_rfl finite_family_condition_holds_5
    have e1 := h1 (a + (y' ⊞₂ z').mul_volume_ball_le_lintegral_of_circle_average)
    have e2 := uy (a + (y' ⊞₂ z').mul_volume_ball_le_lintegral_of_circle_average - (R' + 2 * (δ / 40)))
    simp only [Mri_100.shift_step, sub_neg_eq_add] at e1 e2 ⊢
    calc (y' ⊞₂ z').step (a + (y' ⊞₂ z').mul_volume_ball_le_lintegral_of_circle_average)
        ≤ y'.step (a + (y' ⊞₂ z').mul_volume_ball_le_lintegral_of_circle_average - (R' + 2 * (δ / 40))) := e1
      _ ≤ y.step (a + (y' ⊞₂ z').mul_volume_ball_le_lintegral_of_circle_average - (R' + 2 * (δ / 40))) := e2
      _ ≤ y.step (a - (R' + δ)) := y.anti (by linarith)
  refine ⟨(y' ⊞₂ z').exists_maximal_ideal_of_valuation, ?_, by linarith, fun a => ⟨?_, ?_⟩, ?_⟩
  · have k := key ∅
    rw [Finset.sum_empty, add_zero] at k
    refine (Ext.IsRat.exists_maximal_ideal_of_valuation (h := w.toExt) fb (hyr.box hzr)).mono ?_ ?_
    · linarith
    · have height_bound_prod : 0 ≤ w.extension_set_of_finset * ((R + R' + 1) * Real.log S) := by positivity
      linarith
  · have h := hlo a
    simp only [Mri_100.shift_step, sub_neg_eq_add] at h
    exact h
  · have h := hhi a
    simp only [Mri_100.shift_step] at h
    exact h
  have h_loc_13761 : 0 < δ ^ 2 / (32 * ρ) := by positivity
  set f : Nat.Primes → ℝ := fun P => if hP : P ∈ w.GermExpressionBound then w.local_pair_estimate (w.pair_of_node_eq_some P hP) y' z' ρ else 0 with hf
  have eq_zero_of_rat_mul_integral : ∀ P, 0 ≤ f P := by
    intro P
    simp only [hf]
    split_ifs with hP
    · exact (residue_pair_dist_estimate w _ exists_map_of_commuting_action finite_of_separating_valuations h_lt_112).1
    · exact le_rfl
  have hSp : ∀ P ∈ ω.S, P ∈ w.GermExpressionBound := fun P hP => hω (Finset.mem_coe.2 hP)
  have hfP : ∀ P (hP : P ∈ w.GermExpressionBound), f P = w.local_pair_estimate (w.pair_of_node_eq_some P hP) y' z' ρ := by
    intro P hP; simp only [hf, dif_pos hP]
  have hcard0 : (0 : ℝ) < Fintype.card w.D := by
    have : 0 < Fintype.card w.D := Fintype.card_pos_iff.2 w.b.index_nonempty
    exact_mod_cast this
  let s : Finset (PadicComplexValuation L) := ω.S.attach.image fun P => w.pair_of_node_eq_some P.1 (hSp P.1 P.2)
  have hinj : ∀ a ∈ ω.S.attach, ∀ b ∈ ω.S.attach,
      w.pair_of_node_eq_some a.1 (hSp a.1 a.2) = w.pair_of_node_eq_some b.1 (hSp b.1 b.2) → a = b :=
    fun a _ b _ hab => Subtype.ext (congrArg (fun q : PadicComplexValuation L => q.1.P) hab)
  have h_loc_13135 : ∑ P ∈ ω.S, f P * Real.log P =
      (Fintype.card w.D : ℝ) * ∑ q ∈ s, w.log_place_weight q * w.local_pair_estimate q y' z' ρ := by
    calc ∑ P ∈ ω.S, f P * Real.log P = ∑ P ∈ ω.S.attach, f P.1 * Real.log P.1 :=
          (Finset.sum_attach ω.S (fun P => f P * Real.log P)).symm
      _ = ∑ P ∈ ω.S.attach, (Fintype.card w.D : ℝ) *
            (w.log_place_weight (w.pair_of_node_eq_some P.1 (hSp P.1 P.2)) * w.local_pair_estimate (w.pair_of_node_eq_some P.1 (hSp P.1 P.2)) y' z' ρ) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [hfP P.1 (hSp P.1 P.2)]
          have hw : w.log_place_weight (w.pair_of_node_eq_some P.1 (hSp P.1 P.2)) = Real.log ((P.1 : ℕ) : ℝ) / Fintype.card w.D := rfl
          rw [hw]
          field_simp
      _ = (Fintype.card w.D : ℝ) * ∑ q ∈ s, w.log_place_weight q * w.local_pair_estimate q y' z' ρ := by
          rw [Finset.sum_image hinj, Finset.mul_sum]
  have h_loc_5342 : ∑ P ∈ ω.S, f P * Real.log P ≤
      (Fintype.card w.D : ℝ) * (B + B' + w.extension_set_of_finset * ρ * Real.log (2 * ρ / (δ / 40))) := by
    rw [h_loc_13135]
    have k := key s
    exact mul_le_mul_of_nonneg_left (by linarith) hcard0.le
  have uniform_intermediate_valuation_condition_1 := ω.weighted_markov_bound f eq_zero_of_rat_mul_integral h_loc_13761 h_loc_5342
  have hε := scale_ratio_le_delta_of_log_bound hS hδ h_lt_112 h_mem_1920 hB0 h_ne_155 hB hB' h_lt_325 exh_100 hc0 hc hcard0.le (hdc.trans hc) hΛ
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω uniform_intermediate_valuation_condition_1 hε fun P h_loc_14536 hP => ?_
  have h_loc_11934 := hSp P h_loc_14536
  have hP' : f P < δ ^ 2 / (32 * ρ) := hP
  rw [hfP P h_loc_11934] at hP'
  obtain ⟨-, hb1, hb2⟩ := residue_pair_dist_estimate w (w.pair_of_node_eq_some P h_loc_11934) exists_map_of_commuting_action finite_of_separating_valuations h_lt_112
  simp only [residue_map_eq_of_prime w h_loc_11934]
  have hfK : 8 * ρ * w.local_pair_estimate (w.pair_of_node_eq_some P h_loc_11934) y' z' ρ < δ ^ 2 / 4 := by
    have h1 := mul_lt_mul_of_pos_left hP' (by positivity : (0 : ℝ) < 8 * ρ)
    have h2 : 8 * ρ * (δ ^ 2 / (32 * ρ)) = δ ^ 2 / 4 := by field_simp; ring
    linarith
  have h_loc_23522 : dist (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) y') (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) y) ≤ 2 * (δ / 40) :=
    (MaskedCoefficientBounds.dist_map_to_residue_field_le (h := w.toMaskedCoefficientBounds) (p := w.pair_of_node_eq_some P h_loc_11934) y' y).trans exists_gl_of_dyadic_inverse
  have h_ne_zero_640 : dist (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) z') (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) z) ≤ 2 * (δ / 40) :=
    (MaskedCoefficientBounds.dist_map_to_residue_field_le (h := w.toMaskedCoefficientBounds) (p := w.pair_of_node_eq_some P h_loc_11934) z' z).trans derivation_eq_on_transcendence_basis
  constructor
  · have h1 : dist (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) (y' ⊞₂ z').exists_maximal_ideal_of_valuation) (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) (y' ⊞₂ z')) ≤
        8 * (δ / 40) := by
      refine (MaskedCoefficientBounds.dist_map_to_residue_field_le (h := w.toMaskedCoefficientBounds) (p := w.pair_of_node_eq_some P h_loc_11934) _ _).trans ?_
      have := dist_triangle (y' ⊞₂ z').exists_maximal_ideal_of_valuation (y ⊞₂ z) (y' ⊞₂ z')
      have := dist_comm (y ⊞₂ z) (y' ⊞₂ z')
      linarith
    have h2 : dist (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) (y' ⊞₂ z'))
        (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) y' ⊞₂ w.map_105 (w.pair_of_node_eq_some P h_loc_11934) z') < δ / 2 := by
      have hsq : dist (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) (y' ⊞₂ z'))
          (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) y' ⊞₂ w.map_105 (w.pair_of_node_eq_some P h_loc_11934) z') ^ 2 < (δ / 2) ^ 2 := by
        nlinarith [hb1]
      exact (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have h3 := MetricCone.dist_translate_scaled_sum (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) y') (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) z')
      (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) y) (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) z)
    have := dist_triangle4 (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) (y' ⊞₂ z').exists_maximal_ideal_of_valuation) (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) (y' ⊞₂ z'))
      (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) y' ⊞₂ w.map_105 (w.pair_of_node_eq_some P h_loc_11934) z')
      (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) y ⊞₂ w.map_105 (w.pair_of_node_eq_some P h_loc_11934) z)
    have h_loc_24669 : dist (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) y' ⊞₂ w.map_105 (w.pair_of_node_eq_some P h_loc_11934) z')
        (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) y ⊞₂ w.map_105 (w.pair_of_node_eq_some P h_loc_11934) z) ≤
        dist (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) y') (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) y) +
          dist (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) z') (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) z) := h3
    show dist (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) (y' ⊞₂ z').exists_maximal_ideal_of_valuation)
      (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) y ⊞₂ w.map_105 (w.pair_of_node_eq_some P h_loc_11934) z) ≤ δ
    linarith
  · have hD := dist_nonneg (x := w.map_105 (w.pair_of_node_eq_some P h_loc_11934) y') (y := w.map_105 (w.pair_of_node_eq_some P h_loc_11934) z')
    have hsq : dist y' z' ^ 2 < (dist (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) y') (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) z') + δ / 2) ^ 2 := by
      nlinarith [hb2]
    have hle : dist y' z' < dist (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) y') (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) z') + δ / 2 :=
      (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have t1 := dist_triangle4 y y' z' z
    have t2 := dist_triangle4 (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) y') (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) y)
      (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) z) (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) z')
    have c1 := dist_comm y y'
    have c2 := dist_comm z' z
    have curve_point_vanishing_of_fiber_hypotheses := dist_comm (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) z) (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) z')
    show dist y z ≤ dist (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) y) (w.map_105 (w.pair_of_node_eq_some P h_loc_11934) z) + δ
    linarith

end com_125.Field.Quantitative_1
