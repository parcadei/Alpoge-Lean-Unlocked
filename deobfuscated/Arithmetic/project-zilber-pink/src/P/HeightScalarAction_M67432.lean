module
public import P.FlatUltrafilterModel_M04735
public import P.EventuallyAndOfFieldExtensions_M51302
public import P.SmulStepBounds_M76334
import P.ExistsUniformWeightPowerBound_M00188

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A}

namespace PrimeMeasure_9

theorem le_const_of_filtration_level {L : Type} [CompleteValuedLattice L] {x : Mri_100 L} {R : ℝ} (h : filtration_level_condition x R) : x ≤ Mri_100.const R := by
  intro a
  rw [Mri_100.const_step]
  split_ifs with ha
  · exact le_top
  · exact le_of_eq (h.2 a (not_le.mp ha))

theorem neg_const_le_of_filtration_level {L : Type} [CompleteValuedLattice L] {x : Mri_100 L} {R : ℝ} (h : filtration_level_condition x R) : Mri_100.const (-R) ≤ x := by
  intro a
  rw [Mri_100.const_step]
  split_ifs with ha
  · calc (⊤ : L) = x.step (-R) := h.1.symm
      _ ≤ x.step a := x.anti ha
  · exact bot_le

theorem height_scalar_action (y : A.M.F) (c : ℝ) : d.D (y.represents_ultralimit_scalar_action c) = d.D y := by
  simp only [SubspaceDegree.D, Mri_100.shift_step]
  rw [MeasureTheory.integral_sub_right_eq_self (fun a => d.deg (y.step a)) c]

theorem exists_parity_approximation_1 (hA : d.UniformBoxBounds 2000) {y : A.M.F} {R B δ : ℝ} (hy : IsRat d y R B) (hδ : 0 < δ) :
    ∃ y', A.type_a_weight_parity_condition y' ∧ scale_radius_condition_1 y' δ (R + 2 * δ) ∧ d.D y' ≤ B ∧ dist y' y ≤ 2 * δ ∧ |y'.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * δ ∧
      y.represents_ultralimit_scalar_action (-(2 * δ)) ≤ y' ∧ y' ≤ y := by
  have hm : paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := paired_integrals_unit A
  obtain ⟨θ, hθ, hD⟩ := d.exists_agreeing_functional hy.fin hδ
  have hdist : dist ((y.modular_transition δ θ hδ).represents_ultralimit_scalar_action (-θ)) y ≤ 2 * δ := by
    have h1 := Mri_100.dist_scalar_action hm (y.modular_transition δ θ hδ) (-θ)
    have h2 := Mri_100.dist_discretization_le (θ := θ) hδ y
    rw [hm, Real.sqrt_one, mul_one] at h2
    have h3 := dist_triangle ((y.modular_transition δ θ hδ).represents_ultralimit_scalar_action (-θ)) (y.modular_transition δ θ hδ) y
    rw [dist_comm (y.modular_transition δ θ hδ) y] at h3
    rw [h1, abs_neg, abs_of_nonneg hθ.1] at h3
    linarith [hθ.2]
  refine ⟨(y.modular_transition δ θ hδ).represents_ultralimit_scalar_action (-θ), (hy.fin.modular_transition θ hδ).represents_ultralimit_scalar_action _,
    ?_, ?_, hdist, ?_, ?_, ?_⟩
  · refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
    · simp only [Mri_100.shift_step, Mri_100.rounded_filtration_step, sub_neg_eq_add, add_sub_cancel_right]
      rw [mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
    · simp only [Mri_100.shift_step, Mri_100.rounded_filtration_step, sub_neg_eq_add, add_sub_cancel_right]
      refine top_le_iff.1 ?_
      calc (⊤ : A.M.Sub Unit) = y.step (-R) := hy.range.1.symm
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

theorem max_add_margin_bounds {S δ R R' : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (hlo_118 : 0 ≤ R) (h_loc_22411 : 0 ≤ R')
    (hR : R ≤ S) (hR' : R' ≤ S) :
    max R R' + 2 * (δ / 40) ≤ R + R' + 1 ∧ max R R' + 2 * (δ / 40) ≤ 2 * S ∧
      Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ 3 * Real.log S := by
  have hS0 : 0 < S := by linarith
  have prime_bound_le : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hmax : max R R' ≤ R + R' := max_le (by linarith) (by linarith)
  have h_le_2710 : max R R' ≤ S := max_le hR hR'
  have hm0 : 0 ≤ max R R' := le_trans hlo_118 (le_max_left R R')
  refine ⟨by linarith, by linarith, ?_⟩
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have h2 : 2 * (max R R' + 2 * (δ / 40)) / (δ / 40) ≤ S ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : 80 * S * 1 ≤ 80 * S * (S * δ) := mul_le_mul_of_nonneg_left hSd (by positivity)
    have h4 : S ^ 3 * (δ / 40) = S * (S * δ) * (S / 40) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hSd (by positivity : (0 : ℝ) ≤ S * (S / 40))]
  calc Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ Real.log (S ^ 3) :=
        Real.log_le_log (by positivity) h2
    _ = 3 * Real.log S := by rw [Real.log_pow]; norm_num


theorem large_scale_log_error_bound {S δ ρ B B' L Λ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (h_lt_505 : 0 < ρ) (h_mem_1920 : ρ ≤ 2 * S)
    (hB0 : 0 ≤ B) (h_ne_155 : 0 ≤ B') (hB : B ≤ S) (hB' : B' ≤ S) (h_lt_325 : 0 ≤ L) (hL : L ≤ 3 * Real.log S)
    (hΛ : S ^ 10 ≤ Λ) : (B + B' + 2000 * ρ * L) / (δ ^ 2 / (32 * ρ) * Λ) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have prime_bound_le : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have h_le_3902 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_mem_1551 : Real.log S ≤ S := (Real.log_le_sub_one_of_pos hS0).trans (by linarith)
  have abv_100 : ρ * L ≤ 2 * S * (3 * S) := mul_le_mul h_mem_1920 (hL.trans (by linarith)) h_lt_325 (by positivity)
  have analytic_condition_12 : S ≤ S ^ 2 := by nlinarith
  have hN : B + B' + 2000 * ρ * L ≤ 13000 * S ^ 2 := by nlinarith
  have h3 : 1 ≤ (S * δ) ^ 3 := one_le_pow₀ hSd
  have h4 : (100 : ℝ) ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) hS 4
  have a1 : 32 * ρ * (B + B' + 2000 * ρ * L) ≤ 32 * (2 * S) * (13000 * S ^ 2) :=
    mul_le_mul (by linarith) hN (by positivity) (by positivity)
  have a3 : 832000 * S ^ 3 ≤ S ^ 7 := by
    calc 832000 * S ^ 3 ≤ S ^ 4 * S ^ 3 := mul_le_mul_of_nonneg_right (by norm_num at h4; linarith) (by positivity)
      _ = S ^ 7 := by ring
  have le_one_sub_inv_mul : S ^ 7 ≤ δ ^ 3 * Λ := by
    calc S ^ 7 = S ^ 7 * 1 := by ring
      _ ≤ S ^ 7 * (S * δ) ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = S ^ 10 * δ ^ 3 := by ring
      _ ≤ Λ * δ ^ 3 := mul_le_mul_of_nonneg_right hΛ (by positivity)
      _ = δ ^ 3 * Λ := by ring
  rw [div_le_iff₀ (by positivity)]
  rw [show δ * (δ ^ 2 / (32 * ρ) * Λ) = δ ^ 3 * Λ / (32 * ρ) by field_simp, le_div_iff₀ (by positivity)]
  nlinarith

end PrimeMeasure_9

open PrimeMeasure_9 in
set_option maxHeartbeats 400000 in
theorem rational_pair_estimate (hA : d.UniformBoxBounds 2000) (ω : indexed_polynomial_family_parameter_condition) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ}
    (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S) (hB' : B' ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) {y z : A.M.F}
    (hy : IsRat d y R B) (hz : IsRat d z R' B') :
    ∃ w, IsRat d w (R + R' + δ) (B + B' + 10 ^ 4 * (R + R' + 1) * Real.log S) ∧ dist w (y ⊞₂ z) ≤ δ ∧
      filtration_comparison (R' + δ) w y ∧
      ω.hol_101 δ fun P => dist (A.map_105 P w) (A.map_105 P y ⊞₂ A.map_105 P z) ≤ δ ∧
        dist y z ≤ dist (A.map_105 P y) (A.map_105 P z) + δ := by
  classical
  have hS0 : 0 < S := by linarith
  have prime_bound_le : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hm : paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := paired_integrals_unit A
  have hlo_118 : 0 ≤ R := hy.range.nonneg_of_filtration_level hm
  have h_loc_22411 : 0 ≤ R' := hz.range.nonneg_of_filtration_level hm
  have hB0 : 0 ≤ B := (d.degree_nonneg_of_rank_zero hy.fin).trans hy.ht
  have h_ne_155 : 0 ≤ B' := (d.degree_nonneg_of_rank_zero hz.fin).trans hz.ht
  obtain ⟨h_le_5827, h_mem_1920, exh_100⟩ := max_add_margin_bounds hS hδ hδ₁ hlo_118 h_loc_22411 hR hR'
  have has_matrix_derivative_at_ratio : 0 < δ / 40 := by positivity
  obtain ⟨y', exists_map_of_commuting_action, my, derivation_y_eq, exists_gl_of_dyadic_inverse, specialize_coefficients, ly, uy⟩ := exists_parity_approximation_1 hA hy has_matrix_derivative_at_ratio
  obtain ⟨z', finite_of_separating_valuations, prime_ideal_matrix_lift, ReductionBounds, derivation_eq_on_transcendence_basis, specialize_integer_variables, mem_span_bounded_kernel_vectors, valuation_map_eq_one_1⟩ := exists_parity_approximation_1 hA hz has_matrix_derivative_at_ratio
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
  have height_bound_scaled_monomial := hA.box y' z' (δ / 40) ρ has_matrix_derivative_at_ratio h_le_6006 exists_map_of_commuting_action finite_of_separating_valuations h_loc_20286 h_loc_3177
  have hsum := d.summable_log_prime_weights has_matrix_derivative_at_ratio exists_map_of_commuting_action finite_of_separating_valuations h_loc_20286 h_loc_3177
  have h_le_99 : ∀ P : Nat.Primes, 0 ≤ A.homogeneous_gradient_estimate P y' z' := fun P => DenseRationalPlaceSystem.scale_expression_nonneg P y' z'
  have h_le_110 : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have h_le_3120 : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.homogeneous_gradient_estimate ℓ y' z' :=
    tsum_nonneg fun ℓ => mul_nonneg (h_le_110 ℓ) (h_le_99 ℓ)
  have hD0 := d.degree_nonneg_of_rank_zero (exists_map_of_commuting_action.box finite_of_separating_valuations)
  have key : d.D (y' ⊞₂ z') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.homogeneous_gradient_estimate ℓ y' z' ≤
      B + B' + 2000 * ρ * Real.log (2 * ρ / (δ / 40)) := by
    unfold SubspaceDegree.profile_distance at height_bound_scaled_monomial; linarith
  have h_le_6265 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_lt_325 : 0 ≤ Real.log (2 * ρ / (δ / 40)) := Real.log_nonneg (by rw [le_div_iff₀ has_matrix_derivative_at_ratio]; linarith)
  have h_le_2409 : ρ * Real.log (2 * ρ / (δ / 40)) ≤ (R + R' + 1) * (3 * Real.log S) :=
    (mul_le_mul_of_nonneg_left exh_100 h_lt_112.le).trans (mul_le_mul_of_nonneg_right h_le_5827 (by positivity))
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
  · refine (IsRat.exists_maximal_ideal_of_valuation hA (exists_map_of_commuting_action.box finite_of_separating_valuations) (hyr.box hzr)).mono ?_ ?_
    · linarith
    · nlinarith
  · have h := hlo a
    simp only [Mri_100.shift_step, sub_neg_eq_add] at h
    exact h
  · have h := hhi a
    simp only [Mri_100.shift_step] at h
    exact h
  have h_loc_13761 : 0 < δ ^ 2 / (32 * ρ) := by positivity
  have h_loc_5342 : ∑ P ∈ ω.S, A.homogeneous_gradient_estimate P y' z' * Real.log P ≤ B + B' + 2000 * ρ * Real.log (2 * ρ / (δ / 40)) := by
    have hs : Summable fun P : Nat.Primes => A.homogeneous_gradient_estimate P y' z' * Real.log P :=
      hsum.congr fun P => mul_comm _ _
    calc ∑ P ∈ ω.S, A.homogeneous_gradient_estimate P y' z' * Real.log P ≤ ∑' P : Nat.Primes, A.homogeneous_gradient_estimate P y' z' * Real.log P :=
          hs.sum_le_tsum ω.S fun P _ => mul_nonneg (h_le_99 P) (h_le_110 P)
      _ = ∑' ℓ : Nat.Primes, Real.log ℓ * A.homogeneous_gradient_estimate ℓ y' z' := tsum_congr fun P => mul_comm _ _
      _ ≤ _ := by linarith
  have uniform_intermediate_valuation_condition_1 := ω.weighted_markov_bound (fun P => A.homogeneous_gradient_estimate P y' z') h_le_99 h_loc_13761 h_loc_5342
  have hε := large_scale_log_error_bound hS hδ h_lt_112 h_mem_1920 hB0 h_ne_155 hB hB' h_lt_325 exh_100 hΛ
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω uniform_intermediate_valuation_condition_1 hε fun P _ hP => ?_
  have hP' : A.homogeneous_gradient_estimate P y' z' < δ ^ 2 / (32 * ρ) := hP
  have hb := d.gradient_square_bound has_matrix_derivative_at_ratio exists_map_of_commuting_action finite_of_separating_valuations h_loc_20286 h_loc_3177 P
  have hfK : 8 * ρ * A.homogeneous_gradient_estimate P y' z' < δ ^ 2 / 4 := by
    have h1 := mul_lt_mul_of_pos_left hP' (by positivity : (0 : ℝ) < 8 * ρ)
    have h2 : 8 * ρ * (δ ^ 2 / (32 * ρ)) = δ ^ 2 / 4 := by field_simp; ring
    linarith
  have h_loc_23522 : dist (A.map_105 P y') (A.map_105 P y) ≤ 2 * (δ / 40) := (dist_map_to_residue_field_le P y' y).trans exists_gl_of_dyadic_inverse
  have h_ne_zero_640 : dist (A.map_105 P z') (A.map_105 P z) ≤ 2 * (δ / 40) := (dist_map_to_residue_field_le P z' z).trans derivation_eq_on_transcendence_basis
  constructor
  · have h1 : dist (A.map_105 P (y' ⊞₂ z').exists_maximal_ideal_of_valuation) (A.map_105 P (y' ⊞₂ z')) ≤ 8 * (δ / 40) := by
      refine (dist_map_to_residue_field_le P _ _).trans ?_
      have := dist_triangle (y' ⊞₂ z').exists_maximal_ideal_of_valuation (y ⊞₂ z) (y' ⊞₂ z')
      have := dist_comm (y ⊞₂ z) (y' ⊞₂ z')
      linarith
    have h2 : dist (A.map_105 P (y' ⊞₂ z')) (A.map_105 P y' ⊞₂ A.map_105 P z') < δ / 2 := by
      have hsq : dist (A.map_105 P (y' ⊞₂ z')) (A.map_105 P y' ⊞₂ A.map_105 P z') ^ 2 < (δ / 2) ^ 2 := by
        nlinarith [hb.1]
      exact (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have h3 := MetricCone.dist_translate_scaled_sum (A.map_105 P y') (A.map_105 P z') (A.map_105 P y) (A.map_105 P z)
    have := dist_triangle4 (A.map_105 P (y' ⊞₂ z').exists_maximal_ideal_of_valuation) (A.map_105 P (y' ⊞₂ z')) (A.map_105 P y' ⊞₂ A.map_105 P z')
      (A.map_105 P y ⊞₂ A.map_105 P z)
    linarith
  · have e1 := MetricCone.dist_sq_eq_symm_integral y' z'
    have e2 := MetricCone.dist_sq_eq_symm_integral (A.map_105 P y') (A.map_105 P z')
    rw [DenseRationalPlaceSystem.integrality_test_map_residue, DenseRationalPlaceSystem.integrality_test_map_residue] at e2
    have hD := dist_nonneg (x := A.map_105 P y') (y := A.map_105 P z')
    have hsq : dist y' z' ^ 2 < (dist (A.map_105 P y') (A.map_105 P z') + δ / 2) ^ 2 := by
      nlinarith [hb.2]
    have hle : dist y' z' < dist (A.map_105 P y') (A.map_105 P z') + δ / 2 :=
      (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have t1 := dist_triangle4 y y' z' z
    have t2 := dist_triangle4 (A.map_105 P y') (A.map_105 P y) (A.map_105 P z) (A.map_105 P z')
    have c1 := dist_comm y y'
    have c2 := dist_comm z' z
    have curve_point_vanishing_of_fiber_hypotheses := dist_comm (A.map_105 P z) (A.map_105 P z')
    linarith

end com_125
