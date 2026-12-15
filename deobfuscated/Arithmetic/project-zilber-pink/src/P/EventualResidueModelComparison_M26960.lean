module
public import P.ExistsFiltrationApproximation_M82896
public import P.BaseChangeCompatibility_M95510
import P.HeightScalarAction_M72815
import P.ExistsRatOfHeightBound_M88502

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GlobalMeasureBounds

theorem mul_pow_le_pow_of_lt {S C : ℝ} (hS : 100 ≤ S) {k m : ℕ} (global_bound_of_local_estimates_1 : k ≤ m) (hC : C ≤ 100 ^ (m - k)) :
    C * S ^ k ≤ S ^ m := by
  have hS0 : 0 ≤ S := by linarith
  calc C * S ^ k ≤ 100 ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right hC (pow_nonneg hS0 k)
    _ ≤ S ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hS _) (pow_nonneg hS0 k)
    _ = S ^ m := by rw [← pow_add, Nat.sub_add_cancel global_bound_of_local_estimates_1]

end GlobalMeasureBounds

open GlobalMeasureBounds

theorem FlatUltrafilterModel.eventual_residue_model_comparison (w : FlatUltrafilterModel L) {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {k : ℕ}
    (hk : (k : ℝ) ≤ G) {σ : ℝ} (hσ : 1 ≤ σ) (h_loc_10511 : σ ≤ S) (π π' : Fin k → configuration_space prime_measure_index)
    (hπ : ∀ v, (π v).EventualResidueModel ∧ (π' v).EventualResidueModel) (hn : ∀ v, isi_100 (w.W.F (π v)) ≤ σ ∧ isi_100 (w.W.F (π' v)) ≤ σ)
    {u : w.W.M.F} {R B : ℝ} (hu : w.IsRat u R B) (hR : R ≤ S ^ 3) (hB : B ≤ G) :
    ∃ y : Fin k → w.W.M.F,
      (∀ v, w.IsRat (y v) (R + (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4))
          (B + 2 * w.extension_set_of_finset * (σ + 1) + 40 * w.extension_set_of_finset * (R + (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4) + 1) *
            Real.log G) ∧
        filtration_comparison (40 * σ * (1 + Real.log (σ * G ^ 2)) + 3) (y v) u) ∧
      ω.hol_101 (2 * k * G⁻¹ ^ 2) fun P => ∀ v,
        dist (w.dist_le_of_rare_residue_error P (y v)) ((w.dist_le_of_rare_residue_error P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v)) ≤ 4 * G⁻¹ ^ 2 := by
  obtain ⟨⟨hS, h_loc_22808, h_le_7296, hΛ⟩, hω, h_le_4032⟩ := hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_mem_621 : w.extension_set_of_finset ≤ S := by
    rcases le_or_gt w.extension_set_of_finset 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num : (10 : ℕ) ≠ 0)).trans h_le_4032
  have hc0 : 0 ≤ w.extension_set_of_finset := by linarith [w.radial_contraction.hundred]
  have continuous_matrix_eq : (1 : ℝ) ≤ G := le_trans (one_le_pow₀ hS1) h_loc_22808
  have hne_106 : (0 : ℝ) < G := by linarith
  have differential_eq : G ≤ G ^ 2 := le_self_pow₀ continuous_matrix_eq (by norm_num)
  have hle_124 : 0 ≤ Real.log G := Real.log_nonneg continuous_matrix_eq
  have h_le_6265 : Real.log S ≤ S := (Real.log_le_sub_one_of_pos hS0).trans (by linarith)
  have h_le_6533 : (0 : ℝ) < σ := by linarith
  have h_loc_15676 : 10 ^ 7 * S ^ 6 ≤ G := (mul_pow_le_pow_of_lt (C := 10 ^ 7) hS (k := 6) (m := 50) (by norm_num)
    (by norm_num)).trans h_loc_22808
  have hS2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS1
  have root_relations : S ^ 2 ≤ S ^ 3 := pow_le_pow_right₀ hS1 (by norm_num)
  have integral_polynomial_data_1 : S ^ 3 ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
  have polynomial_field_data : S ^ 4 ≤ S ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
  have analytic_condition_12 : S ≤ S ^ 2 := le_self_pow₀ hS1 (by norm_num)
  set δ : ℝ := G⁻¹ ^ 2 with h_arg_13908
  have prime_bound_le : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := pow_le_one₀ (inv_nonneg.2 hne_106.le) (inv_le_one_of_one_le₀ continuous_matrix_eq)
  have h_le_337 : 1 / G ^ 2 ≤ δ := by rw [h_arg_13908, inv_pow, one_div]
  have h_le_50 : 100 ≤ G ^ 2 := by nlinarith [h_loc_15676, differential_eq]
  have h_le_8214 : (G ^ 2) ^ 10 ≤ ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ continuous_matrix_eq (by norm_num)).trans hΛ
  set iterated_ratio_closure : ℝ := Real.log (σ * G ^ 2) with h_le_610
  have h_loc_2546 : Real.log (σ / δ) = iterated_ratio_closure := by rw [h_arg_13908, inv_pow, div_inv_eq_mul]
  have h_le_1516 : 1 ≤ σ * G ^ 2 := one_le_mul_of_one_le_of_one_le hσ (one_le_pow₀ continuous_matrix_eq)
  have h_lt_325 : 0 ≤ iterated_ratio_closure := Real.log_nonneg h_le_1516
  have h_loc_3728 : iterated_ratio_closure ≤ 3 * S := by
    rw [h_le_610, Real.log_mul h_le_6533.ne' (by positivity), Real.log_pow]
    have : Real.log σ ≤ Real.log S := Real.log_le_log h_le_6533 h_loc_10511
    push_cast
    linarith
  set r : ℝ := 20 * σ * (1 + iterated_ratio_closure) with hr
  have hr0 : 0 ≤ r := by positivity
  have hrS : r ≤ 80 * S ^ 2 := by
    have hm : σ * (1 + iterated_ratio_closure) ≤ S * (1 + 3 * S) := mul_le_mul h_loc_10511 (by linarith) (by linarith) hS0.le
    have he : r = 20 * (σ * (1 + iterated_ratio_closure)) := by rw [hr]; ring
    have lie_bracket_eq_zero_of_ne : S * (1 + 3 * S) = S + 3 * S ^ 2 := by ring
    linarith
  have h_loc_5194 : Real.log (G ^ 2) = 2 * Real.log G := by rw [Real.log_pow]; push_cast; ring
  choose p hp using fun v => exists_rat_approx_of_uniform_box_bounds w (hπ v).1 hσ prime_bound_le hδ1 (hn v).1
  choose p' hp' using fun v => exists_rat_approx_of_uniform_box_bounds w (hπ v).2 hσ prime_bound_le hδ1 (hn v).2
  simp only [h_loc_2546] at hp hp'
  have h_loc_22470 : R ≤ G ^ 2 := by linarith
  have h_le_6827 : r ≤ G ^ 2 := by linarith
  have h_lt_646 : B ≤ G ^ 2 := hB.trans differential_eq
  have h_loc_986 : w.extension_set_of_finset * (σ + 1) ≤ G := by
    have h1 : w.extension_set_of_finset * (σ + 1) ≤ S * (σ + 1) := mul_le_mul_of_nonneg_right h_mem_621 (by linarith)
    have h2 : S * (σ + 1) ≤ 2 * S ^ 2 := by nlinarith
    linarith
  have h_loc_6258 : w.extension_set_of_finset * (σ + 1) ≤ G ^ 2 := h_loc_986.trans differential_eq
  have h_le_651 : w.extension_set_of_finset ≤ G ^ 2 := by linarith
  choose w₁ hw₁ using fun v =>
    rational_pair_estimate w ω hω h_le_50 h_le_651 h_le_337 hδ1 h_loc_22470 h_le_6827 h_lt_646 h_loc_6258 h_le_8214 hu (hp v).1
  have hR₁ : R + r + δ ≤ G ^ 2 := by linarith
  have hB₁ : B + w.extension_set_of_finset * (σ + 1) + 10 * w.extension_set_of_finset * (R + r + 1) * Real.log (G ^ 2) ≤ G ^ 2 := by
    rw [h_loc_5194]
    have nonvanishing_on_closed_ball_of_frequently : 0 ≤ w.extension_set_of_finset * Real.log G := mul_nonneg hc0 hle_124
    have h0 : w.extension_set_of_finset * Real.log G ≤ S * S := mul_le_mul h_mem_621 h_le_7296 hle_124 hS0.le
    have h1 : w.extension_set_of_finset * Real.log G * (R + r + 1) ≤ w.extension_set_of_finset * Real.log G * (82 * S ^ 6) :=
      mul_le_mul_of_nonneg_left (by linarith) nonvanishing_on_closed_ball_of_frequently
    have h_loc_21736 : w.extension_set_of_finset * Real.log G * (82 * S ^ 6) ≤ S * S * (82 * S ^ 6) :=
      mul_le_mul_of_nonneg_right h0 (by positivity)
    have h2 : 20 * (S * S * (82 * S ^ 6)) ≤ G := by
      have e : 20 * (S * S * (82 * S ^ 6)) = 1640 * S ^ 8 := by ring
      rw [e]
      exact (mul_pow_le_pow_of_lt (C := 1640) hS (k := 8) (m := 50) (by norm_num) (by norm_num)).trans h_loc_22808
    have e : 10 * w.extension_set_of_finset * (R + r + 1) * (2 * Real.log G) = 20 * (w.extension_set_of_finset * Real.log G * (R + r + 1)) := by ring
    have lift_compatibility_1 : 3 * G ≤ G ^ 2 := by nlinarith
    linarith
  choose w₂ hw₂ using fun v =>
    rational_pair_estimate w ω hω h_le_50 h_le_651 h_le_337 hδ1 hR₁ h_le_6827 hB₁ h_loc_6258 h_le_8214 (hw₁ v).1 (hp' v).1
  refine ⟨w₂, fun v => ⟨(hw₂ v).1.mono ?_ ?_, ((hw₂ v).2.2.1.trans (hw₁ v).2.2.1).mono ?_⟩, ?_⟩
  · linarith
  · rw [h_loc_5194]
    have e : B + 2 * w.extension_set_of_finset * (σ + 1) + 40 * w.extension_set_of_finset * (R + (40 * σ * (1 + iterated_ratio_closure) + 4) + 1) * Real.log G -
        (B + w.extension_set_of_finset * (σ + 1) + 10 * w.extension_set_of_finset * (R + r + 1) * (2 * Real.log G) + w.extension_set_of_finset * (σ + 1) +
          10 * w.extension_set_of_finset * (R + r + δ + r + 1) * (2 * Real.log G)) =
          20 * (w.extension_set_of_finset * Real.log G * (r + 8 - δ)) := by
      rw [hr]; ring
    have := mul_nonneg (mul_nonneg hc0 hle_124) (show 0 ≤ r + 8 - δ by linarith)
    linarith
  · linarith
  · have wed_100 : ∀ v, ω.hol_101 (δ + δ) fun P =>
        (dist (w.dist_le_of_rare_residue_error P (w₂ v)) (w.dist_le_of_rare_residue_error P (w₁ v) ⊞₂ w.dist_le_of_rare_residue_error P (p' v)) ≤ δ ∧
          dist (w₁ v) (p' v) ≤ dist (w.dist_le_of_rare_residue_error P (w₁ v)) (w.dist_le_of_rare_residue_error P (p' v)) + δ) ∧
        (dist (w.dist_le_of_rare_residue_error P (w₁ v)) (w.dist_le_of_rare_residue_error P u ⊞₂ w.dist_le_of_rare_residue_error P (p v)) ≤ δ ∧
          dist u (p v) ≤ dist (w.dist_le_of_rare_residue_error P u) (w.dist_le_of_rare_residue_error P (p v)) + δ) :=
      fun v => indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω (hw₂ v).2.2.2 (hw₁ v).2.2.2
    have szp_100 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset ω Finset.univ (fun _ => δ + δ) _ fun v _ => wed_100 v
    refine indexed_polynomial_family_parameter_condition.hol_101.mono ω szp_100 ?_ fun P h_loc_14536 hQ v => ?_
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by rw [h_arg_13908]; ring)
    · obtain ⟨⟨h₂, -⟩, ⟨h₁, -⟩⟩ := hQ v (Finset.mem_univ v)
      have h_mem_368 : P ∈ w.GermExpressionBound := hω (Finset.mem_coe.2 h_loc_14536)
      have hpP := (hp v).2.2 P h_mem_368
      have h_loc_25123 := (hp' v).2.2 P h_mem_368
      have hmid : dist (w.dist_le_of_rare_residue_error P u ⊞₂ w.dist_le_of_rare_residue_error P (p v)) (w.dist_le_of_rare_residue_error P u ⊞₂ (w.A.res P).F (π v)) ≤ δ := by
        have := MetricCone.dist_translate_scaled_sum (w.dist_le_of_rare_residue_error P u) (w.dist_le_of_rare_residue_error P (p v)) (w.dist_le_of_rare_residue_error P u) ((w.A.res P).F (π v))
        rw [dist_self, zero_add] at this
        exact this.trans hpP
      calc dist (w.dist_le_of_rare_residue_error P (w₂ v)) ((w.dist_le_of_rare_residue_error P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v))
          ≤ dist (w.dist_le_of_rare_residue_error P (w₂ v)) (w.dist_le_of_rare_residue_error P (w₁ v) ⊞₂ w.dist_le_of_rare_residue_error P (p' v)) +
              dist (w.dist_le_of_rare_residue_error P (w₁ v) ⊞₂ w.dist_le_of_rare_residue_error P (p' v))
                ((w.dist_le_of_rare_residue_error P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v)) := dist_triangle _ _ _
        _ ≤ δ + (dist (w.dist_le_of_rare_residue_error P (w₁ v)) (w.dist_le_of_rare_residue_error P u ⊞₂ (w.A.res P).F (π v)) +
              dist (w.dist_le_of_rare_residue_error P (p' v)) ((w.A.res P).F (π' v))) := add_le_add h₂ (MetricCone.dist_translate_scaled_sum _ _ _ _)
        _ ≤ δ + ((δ + δ) + δ) := by
            gcongr
            exact (dist_triangle _ _ _).trans (add_le_add h₁ hmid)
        _ = 4 * G⁻¹ ^ 2 := by rw [h_arg_13908]; ring

end com_125.Field.Quantitative_1
