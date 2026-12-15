module
public import P.DistLeOfRareResidueError_M33057
public import P.ExistsRatOfHeightBound_M64312

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem exists_logarithmic_moment_cutoff {σ δ : ℝ} (hσ : 1 ≤ σ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ (a : ℝ) (k : ℕ), 0 < a ∧ 1 ≤ k ∧ a ^ 2 * (2 * k * σ ^ 2 / a ^ 2) ^ k ≤ (δ / 2) ^ 2 ∧
      a + 1 ≤ 20 * σ * (1 + Real.log (σ / δ)) := by
  obtain ⟨L, h_loc_13903⟩ : ∃ L, L = Real.log (σ / δ) := ⟨_, rfl⟩
  obtain ⟨k, entry_bound_and_exists_pullback⟩ : ∃ k : ℕ, k = ⌈2 * L⌉₊ + 20 := ⟨_, rfl⟩
  obtain ⟨a, eventually_det_norm_controls_sum⟩ : ∃ a : ℝ, a = Real.exp 1 * σ * Real.sqrt (2 * k) := ⟨_, rfl⟩
  refine ⟨a, k, ?_⟩
  rw [← h_loc_13903]
  have h_le_6533 : 0 < σ := by linarith
  have mem_base_of_mem_dvr_localizations : 1 ≤ σ / δ := by rw [le_div_iff₀ hδ]; linarith
  have h_lt_325 : 0 ≤ L := h_loc_13903 ▸ Real.log_nonneg mem_base_of_mem_dvr_localizations
  have h_loc_6165 : Real.exp L = σ / δ := h_loc_13903 ▸ Real.exp_log (by positivity)
  have val_151 : 1 ≤ k := by omega
  have h_le_3510 : 2 * L + 20 ≤ (k : ℝ) := by
    have := Nat.le_ceil (2 * L)
    rw [entry_bound_and_exists_pullback]; push_cast; linarith
  have h_mem_1392 : (k : ℝ) ≤ 2 * L + 21 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 2 * L)
    rw [entry_bound_and_exists_pullback]; push_cast; linarith
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast val_151
  have ha0 : 0 < a := by rw [eventually_det_norm_controls_sum]; positivity
  have polynomial_differentiation : a ^ 2 = Real.exp 1 ^ 2 * σ ^ 2 * (2 * k) := by
    rw [eventually_det_norm_controls_sum, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  refine ⟨ha0, val_151, ?_, ?_⟩
  · have hr : 2 * k * σ ^ 2 / a ^ 2 = (Real.exp 1 ^ 2)⁻¹ := by
      rw [polynomial_differentiation]; field_simp
    rw [hr, inv_pow, ← pow_mul]
    have hE : Real.exp 1 ^ (2 * k) = Real.exp (2 * k) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [hE, polynomial_differentiation]
    have hlo_146 : 2 * L + 1 ≤ (σ / δ) ^ 2 := by
      have := Real.add_one_le_exp (2 * L)
      rw [show 2 * L = L + L by ring, Real.exp_add, h_loc_6165] at this
      nlinarith
    have prime_condition_of_integral_matrix : (k : ℝ) ≤ 21 * (σ / δ) ^ 2 := by nlinarith
    have h_le_7416 : (σ / δ) ^ 4 * Real.exp 40 ≤ Real.exp (2 * k) := by
      have h1 : Real.exp (4 * L + 40) ≤ Real.exp (2 * k) := Real.exp_le_exp.2 (by linarith)
      have h2 : Real.exp (4 * L + 40) = (σ / δ) ^ 4 * Real.exp 40 := by
        rw [Real.exp_add, show 4 * L = L + L + L + L by ring, Real.exp_add, Real.exp_add, Real.exp_add, h_loc_6165]
        ring
      linarith
    have h_le_8507 : (168 : ℝ) ≤ Real.exp 38 := by
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 38 by norm_num)
      nlinarith
    have hlo_139 : 168 * Real.exp 1 ^ 2 ≤ Real.exp 40 := by
      have : Real.exp 40 = Real.exp 1 ^ 2 * Real.exp 38 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
      rw [this]; nlinarith [sq_nonneg (Real.exp 1)]
    have hpos : 0 < Real.exp (2 * (k : ℝ)) := Real.exp_pos _
    have h_le_6374 : σ = δ * (σ / δ) := by field_simp
    rw [show Real.exp 1 ^ 2 * σ ^ 2 * (2 * (k : ℝ)) * (Real.exp (2 * k))⁻¹ =
      Real.exp 1 ^ 2 * σ ^ 2 * (2 * k) / Real.exp (2 * k) by ring, div_le_iff₀ hpos]
    set t := σ / δ with ht
    have exc_101 : 0 < t := by positivity
    have h_loc_20095 : σ ^ 2 = δ ^ 2 * t ^ 2 := by rw [h_le_6374]; ring
    rw [h_loc_20095]
    have double_block_equiv_1 : 0 ≤ Real.exp 1 ^ 2 := by positivity
    calc Real.exp 1 ^ 2 * (δ ^ 2 * t ^ 2) * (2 * k)
        ≤ Real.exp 1 ^ 2 * (δ ^ 2 * t ^ 2) * (2 * (21 * t ^ 2)) := by gcongr
      _ = δ ^ 2 * t ^ 4 * (168 * Real.exp 1 ^ 2) / 4 := by ring
      _ ≤ δ ^ 2 * t ^ 4 * Real.exp 40 / 4 := by gcongr
      _ = (δ / 2) ^ 2 * (t ^ 4 * Real.exp 40) := by ring
      _ ≤ (δ / 2) ^ 2 * Real.exp (2 * k) := by gcongr
  · have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hsq : Real.sqrt (2 * k) ≤ (19 / Real.exp 1) * (1 + L) := by
      rw [Real.sqrt_le_left (by positivity)]
      rw [div_mul_eq_mul_div, div_pow, le_div_iff₀ (by positivity)]
      have intertwine_transformed_operator : Real.exp 1 ^ 2 ≤ 7.39 := by nlinarith
      have h1 : 2 * (k : ℝ) * Real.exp 1 ^ 2 ≤ 2 * (2 * L + 21) * 7.39 := by gcongr
      nlinarith [sq_nonneg L]
    have : a ≤ 19 * σ * (1 + L) := by
      rw [eventually_det_norm_controls_sum]
      calc Real.exp 1 * σ * Real.sqrt (2 * k) ≤ Real.exp 1 * σ * ((19 / Real.exp 1) * (1 + L)) := by gcongr
        _ = 19 * σ * (1 + L) := by field_simp
    have : 1 ≤ σ * (1 + L) := by nlinarith
    linarith


theorem exists_rat_approx_of_uniform_box_bounds (w : FlatUltrafilterModel L) {x : configuration_space prime_measure_index} (hx : x.EventualResidueModel) {σ δ : ℝ} (hσ : 1 ≤ σ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hn : isi_100 (w.W.F x) ≤ σ) :
    ∃ y, w.IsRat y (20 * σ * (1 + Real.log (σ / δ))) (w.extension_set_of_finset * (σ + 1)) ∧ dist y (w.W.F x) ≤ δ ∧
      ∀ P ∈ w.GermExpressionBound, dist (w.dist_le_of_rare_residue_error P y) ((w.A.res P).F x) ≤ δ := by
  obtain ⟨a, k, ha0, val_151, nonvanishing_on_closed_ball_of_frequently, hra⟩ := exists_logarithmic_moment_cutoff hσ hδ hδ₁
  have h_loc_15926 : 0 ≤ w.extension_set_of_finset := by have := w.radial_contraction.hundred; linarith
  have hm : paired_integrals_eq_diagonal (w.W.M.Sub Unit) = 1 := w.W.mass
  have h_loc_21451 : (w.W.F x).mul_volume_ball_le_lintegral_of_circle_average = 0 := mem_polar_cone_1.mul_volume_ball_le_lintegral_of_circle_average (mem_polar_cone_of_eventual_residue_model hx)
  have h_le_1512 : 0 < δ / 3 := by positivity
  set a' : ℝ≥0 := ⟨a, ha0.le⟩ with ha'
  have h_le_970 : (a' : ℝ) = a := rfl
  have h_lt_1251 : 0 < a' := by rw [← NNReal.coe_pos, h_le_970]; exact ha0
  obtain ⟨hfin, hD⟩ := w.radial_contraction.differential_height_data_of_coordinates_2 x (δ / 3) 0 h_le_1512 a' hx
  set z := ((w.W.F x).modular_transition (δ / 3) 0 h_le_1512).prime_weight_bound_of_uniform_estimate a' with hz
  have hR : filtration_level_condition z (a' : ℝ) := filtration_level_of_weight_bound a' _
  have log_height_rat_cast_le_1 := com_125.Field.Ext.IsRat.exists_maximal_ideal_of_valuation hfin hR
  have h_le_3629 : dist (w.W.F x) ((w.W.F x).prime_weight_bound_of_uniform_estimate a') ≤ δ / 2 := by
    have h := filtration_integrability_condition.dist_sq_approx_le_pow (integrable_of_eventual_residue_model hx) hn h_lt_1251 val_151
    rw [h_le_970] at h
    have h2 : dist (w.W.F x) ((w.W.F x).prime_weight_bound_of_uniform_estimate a') ^ 2 ≤ (δ / 2) ^ 2 := le_trans h nonvanishing_on_closed_ball_of_frequently
    nlinarith [dist_nonneg (x := w.W.F x) (y := (w.W.F x).prime_weight_bound_of_uniform_estimate a')]
  have h_loc_19368 : dist ((w.W.F x).modular_transition (δ / 3) 0 h_le_1512) (w.W.F x) ≤ δ / 3 := by
    rw [dist_comm]
    have := Mri_100.dist_discretization_le (θ := 0) h_le_1512 (w.W.F x)
    rwa [hm, Real.sqrt_one, mul_one] at this
  have hzx : dist z (w.W.F x) ≤ 5 * δ / 6 := by
    have h1 : dist z ((w.W.F x).prime_weight_bound_of_uniform_estimate a') ≤ δ / 3 := by
      have := (Mri_100.lipschitz_scaled_projection a').dist_le_mul ((w.W.F x).modular_transition (δ / 3) 0 h_le_1512) (w.W.F x)
      simp only [NNReal.coe_one, one_mul] at this
      exact this.trans h_loc_19368
    have h2 := dist_triangle z ((w.W.F x).prime_weight_bound_of_uniform_estimate a') (w.W.F x)
    rw [dist_comm ((w.W.F x).prime_weight_bound_of_uniform_estimate a')] at h2
    linarith
  obtain ⟨hc1, nor_101⟩ := PrimeLocalAnalysis.dist_normalize_le_of_zero hm z h_loc_21451
  have hyx : dist z.exists_maximal_ideal_of_valuation (w.W.F x) ≤ δ := by linarith
  refine ⟨z.exists_maximal_ideal_of_valuation, log_height_rat_cast_le_1.mono ?_ ?_, hyx, fun P hP => ?_⟩
  · rw [h_le_970]; linarith
  · have : isi_100 (w.W.F x) + δ / 3 ≤ σ + 1 := by linarith
    exact hD.trans (mul_le_mul_of_nonneg_left this  h_loc_15926)
  · have h1 : w.dist_le_of_rare_residue_error P z.exists_maximal_ideal_of_valuation = w.toMaskedCoefficientBounds.map_105 (w.pair_of_node_eq_some P hP) z.exists_maximal_ideal_of_valuation := by
      rw [FlatUltrafilterModel.dist_le_of_rare_residue_error, dif_pos hP] <;> rfl
    have h2 : w.toMaskedCoefficientBounds.map_105 (w.pair_of_node_eq_some P hP) (w.W.F x) = (w.A.res P).F x :=
      com_125.Field.MaskedCoefficientBounds.map_to_residue_field_apply_of_eventual_model w.toMaskedCoefficientBounds (w.pair_of_node_eq_some P hP) x hx
    rw [h1, ← h2]
    exact (com_125.Field.MaskedCoefficientBounds.dist_map_to_residue_field_le w.toMaskedCoefficientBounds _ _ _).trans hyx

theorem exists_rat_of_height_bound (w : FlatUltrafilterModel L) {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) {σ δ : ℝ} (hσ : 1 ≤ σ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hH : Ari_102.PrimeLocalAnalysis.H Z ≤ σ ^ 2) :
    ∃ y, w.IsRat y (20 * σ * (1 + Real.log (σ / δ))) (w.extension_set_of_finset * (σ + 1)) ∧ dist y (witt_lift_matrix_condition w.W Z) ≤ δ ∧
      ∀ P ∈ w.GermExpressionBound, dist (w.dist_le_of_rare_residue_error P y) (witt_lift_matrix_condition (w.A.res P) Z) ≤ δ := by
  have hn : isi_100 (witt_lift_matrix_condition w.W Z) ≤ σ := by
    have h2 : isi_100 (witt_lift_matrix_condition w.W Z) ^ 2 ≤ σ ^ 2 := by rw [local_value_sq_eq int_109]; exact hH
    have h3 := sq_le_sq.mp h2
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ σ)] at h3
    exact (le_abs_self _).trans h3
  exact exists_rat_approx_of_uniform_box_bounds w (eventual_residue_model_of_local int_109) hσ hδ hδ₁ hn

theorem exists_rat_approximation (w : FlatUltrafilterModel L) (I : Finset prime_measure_index) {σ δ : ℝ} (hσ : 1 ≤ σ) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hn : isi_100 (finite_coordinate_element w.W I) ≤ σ) :
    ∃ y, w.IsRat y (20 * σ * (1 + Real.log (σ / δ))) (w.extension_set_of_finset * (σ + 1)) ∧ dist y (finite_coordinate_element w.W I) ≤ δ ∧
      ∀ P ∈ w.GermExpressionBound, dist (w.dist_le_of_rare_residue_error P y) (finite_coordinate_element (w.A.res P) I) ≤ δ := by
  exact exists_rat_approx_of_uniform_box_bounds w (eventual_residue_model_top I) hσ hδ hδ₁ hn

end com_125.Field.Quantitative_1
