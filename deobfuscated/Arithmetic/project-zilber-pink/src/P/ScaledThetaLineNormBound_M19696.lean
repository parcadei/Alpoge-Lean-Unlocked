module
public import P.BoundedPrimeProjection_M21044

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} {m : ℕ}

theorem scaled_theta_line_norm_bound (hW : pri_102) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (hm : m < n)
    (hk : 3 ≤ N.card) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (s : OnePoint (ZMod p)) :
    isi_100 ((N.card : ℝ≥0) • theta_line_value S n m (N.card : ℝ≥0)⁻¹ (recursive_weight_bound U) E₁ E₂ s) ^ 2 ≤
      matrix_family_bilinear_form (real_place_factor p N (theta_direction_element S n m (recursive_weight_bound U) E₁ E₂) s) ((N.card : ℝ≥0) • theta_line_value S n m (N.card : ℝ≥0)⁻¹ (recursive_weight_bound U) E₁ E₂ s) := by
  have h3 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have matrix_comparison_of_local_data : (0 : ℝ) < (N.card : ℝ≥0) := by push_cast; linarith
  have hε2 : (N.card : ℝ≥0)⁻¹ + (N.card : ℝ≥0)⁻¹ ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [← two_mul, mul_inv_le_iff₀ (by linarith)]
    linarith
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := le_tsub_of_add_le_left hε2
  have congruent_one_pow : (N.card : ℝ≥0)⁻¹ ≤ 1 := le_trans le_self_add hε2
  have hε0 : (0 : ℝ) < ((N.card : ℝ≥0)⁻¹ : ℝ≥0) := by
    rw [NNReal.coe_inv]; exact inv_pos.mpr matrix_comparison_of_local_data
  have ha : (0 : ℝ) < ((1 - (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) :=
    lt_of_lt_of_le hε0 (NNReal.coe_le_coe.mpr hε)
  set k : ℝ≥0 := (N.card : ℝ≥0)
  set ε : ℝ≥0 := k⁻¹
  set c : ℝ := 2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2
  have hc : 0 < c := by
    have h1 := sq_pos_of_pos ha
    have h2 : (0 : ℝ) ≤ 2 * m := by positivity
    have h4 := sq_nonneg (ε : ℝ)
    linarith
  have h_loc_6669 : MeasurableSet U := hU.measurableSet
  have h_loc_16544 : bounded_measurable_supported_weight p (recursive_weight_bound U) := recursive_weight_prime_condition hW h_loc_6669 hUI
  set ξ := real_place_factor p N (theta_direction_element S n m (recursive_weight_bound U) E₁ E₂) s with hξ
  set A : ℝ := 12 * isi_100 ξ + 8 with hA
  apply PrimeResidueMeasure_1.bilinear_bound_transfer (max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)))
  intro t exc_101 mem_base_of_mem_dvr_localizations
  obtain ⟨η, Λ, hη, h_integrable_60, hsub, h_arg_12768⟩ := exists_window_approximation_on_cone S.meromorphic_data hU hUI (pow_pos exc_101 2)
  have hI : ∀ l ∈ Λ, exists_group_factorization η l ⊆ ima_100 p := fun l hl => (hsub l hl).trans hUI
  have hPl : ∀ l ∈ Λ, bounded_measurable_supported_weight p (PrimeResidueMeasure_1.tendsto_centered_value_log η l) := fun l hl => prime_weight_scaled_window (hI l hl)
  have h_loc_1950 : bounded_measurable_supported_weight p (∑ l ∈ Λ, PrimeResidueMeasure_1.tendsto_centered_value_log η l) := bounded_measurable_supported_weight.pol_100 (t := Λ) hPl
  have h_lt_420 : summable_on_cone_of_polynomial_bound p (recursive_weight_bound U) (∑ l ∈ Λ, PrimeResidueMeasure_1.tendsto_centered_value_log η l) < t ^ 2 := h_arg_12768
  have hP0 : ∀ l, 0 ≤ pri_101 p (PrimeResidueMeasure_1.tendsto_centered_value_log η l) (PrimeResidueMeasure_1.tendsto_centered_value_log η l) := fun l =>
    integral_nonneg fun μ => by positivity
  have h_iff_20 : ∀ l ∈ Λ, (k : ℝ) ^ 2 * c * pri_101 p (PrimeResidueMeasure_1.tendsto_centered_value_log η l) (PrimeResidueMeasure_1.tendsto_centered_value_log η l) -
      A * t * pri_101 p (PrimeResidueMeasure_1.tendsto_centered_value_log η l) (PrimeResidueMeasure_1.tendsto_centered_value_log η l) ≤
      matrix_family_bilinear_form ξ (k • theta_line_value S n m ε (PrimeResidueMeasure_1.tendsto_centered_value_log η l) E₁ E₂ s) := by
    intro l hl
    have to_homogeneous_elimination_data := h_integrable_60.par l hl
    have hle : PrimeResidueMeasure_1.tendsto_centered_value_log η l ≤ recursive_weight_bound U := PrimeResidueMeasure_1.centered_profile_le_recursive_bound (hsub l hl)
    have h_le_7967 : bounded_measurable_supported_weight p (recursive_weight_bound U - PrimeResidueMeasure_1.tendsto_centered_value_log η l) := bounded_measurable_supported_weight.fg_adjoin_and_is_transcendence_basis h_loc_16544 (hPl l hl).1
    have hsplit : theta_direction_element S n m (recursive_weight_bound U) E₁ E₂ = fun v =>
        theta_direction_element S n m (PrimeResidueMeasure_1.tendsto_centered_value_log η l) E₁ E₂ v ⊞₂ theta_direction_element S n m (recursive_weight_bound U - PrimeResidueMeasure_1.tendsto_centered_value_log η l) E₁ E₂ v := by
      funext v
      rw [← theta_direction_add S (hPl l hl) h_le_7967 hm hE v, add_tsub_cancel_of_le hle]
    have h_loc_3318 := real_place_factor_pairing N (theta_direction_element S n m (PrimeResidueMeasure_1.tendsto_centered_value_log η l) E₁ E₂)
      (theta_direction_element S n m (recursive_weight_bound U - PrimeResidueMeasure_1.tendsto_centered_value_log η l) E₁ E₂) s
    rw [← hsplit, ← hξ] at h_loc_3318
    have h_loc_544 : 0 ≤ ∑ v ∈ N, ∑ w ∈ N,
        matrix_family_bilinear_form (theta_direction_element S n m (PrimeResidueMeasure_1.tendsto_centered_value_log η l) E₁ E₂ w) (theta_direction_element S n m (recursive_weight_bound U - PrimeResidueMeasure_1.tendsto_centered_value_log η l) E₁ E₂ v) :=
      Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => theta_direction_self_nonneg S (hPl l hl) h_le_7967 hm hE w v
    have h_loc_19040 : dist (real_place_factor p N (theta_direction_element S n m (PrimeResidueMeasure_1.tendsto_centered_value_log η l) E₁ E₂) s)
        (k • theta_line_value S n m ε (PrimeResidueMeasure_1.tendsto_centered_value_log η l) E₁ E₂ s) ≤ lo η l * (η * √(2 * det_scaled_evaluations_eq_smul η)) :=
      theta_place_distance_bound S to_homogeneous_elimination_data (hI l hl) hm hk hE s
    have key := PrimeResidueMeasure_1.bilinear_form_lower_bound (u := ξ) (by linarith) h_loc_19040
    have hlo_101 := PrimeResidueMeasure_1.linear_coefficient_le_profile_pairing to_homogeneous_elimination_data exc_101 mem_base_of_mem_dvr_localizations hη.le
    have h_loc_18223 : 0 ≤ det_scaled_evaluations_eq_smul η := by
      rw [← to_homogeneous_elimination_data.window_indicator_moments.1]
      exact integral_nonneg fun μ => by positivity
    have hle_130 : 0 ≤ lo η l := by
      unfold lo
      exact mul_nonneg (by linarith [to_homogeneous_elimination_data.exists_quartic_decomposition]) (by linarith [to_homogeneous_elimination_data.eta_lt_quarter])
    have h_le_3528 : lo η l ≤ l := by
      unfold lo
      nlinarith [to_homogeneous_elimination_data.exists_quartic_decomposition, to_homogeneous_elimination_data.eta_pos]
    have prime_bound_le : 0 ≤ lo η l * (η * √(2 * det_scaled_evaluations_eq_smul η)) :=
      mul_nonneg hle_130 (mul_nonneg to_homogeneous_elimination_data.eta_pos.le (Real.sqrt_nonneg _))
    have h_le_3419 : lo η l ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ hle_130 h_le_3528 2
    have h_le_7904 : (lo η l * (η * √(2 * det_scaled_evaluations_eq_smul η))) ^ 2 ≤ 2 * (η * l) ^ 2 * det_scaled_evaluations_eq_smul η := by
      calc (lo η l * (η * √(2 * det_scaled_evaluations_eq_smul η))) ^ 2 = lo η l ^ 2 * (η ^ 2 * (2 * det_scaled_evaluations_eq_smul η)) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
        _ ≤ l ^ 2 * (η ^ 2 * (2 * det_scaled_evaluations_eq_smul η)) :=
            mul_le_mul_of_nonneg_right h_le_3419 (mul_nonneg (sq_nonneg _) (by linarith))
        _ = 2 * (η * l) ^ 2 * det_scaled_evaluations_eq_smul η := by ring
    have hδ : lo η l * (η * √(2 * det_scaled_evaluations_eq_smul η)) ≤ 4 * t * pri_101 p (PrimeResidueMeasure_1.tendsto_centered_value_log η l) (PrimeResidueMeasure_1.tendsto_centered_value_log η l) :=
      ((le_abs_self _).trans (Real.abs_le_sqrt h_le_7904)).trans hlo_101.1
    have hδ2 := h_le_7904.trans hlo_101.2
    have h1 := mul_le_mul_of_nonneg_left hδ (matrix_norm_nonneg ξ)
    have h_loc_6445 : isi_100 (k • theta_line_value S n m ε (PrimeResidueMeasure_1.tendsto_centered_value_log η l) E₁ E₂ s) ^ 2 =
        (k : ℝ) ^ 2 * c * pri_101 p (PrimeResidueMeasure_1.tendsto_centered_value_log η l) (PrimeResidueMeasure_1.tendsto_centered_value_log η l) := by
      rw [gauss_valuation_smul, mul_pow, ← pairing_self_eq_norm_sq, theta_line_pairing S (hPl l hl) (hPl l hl) hm hε hE s]
      ring
    rw [hA]
    linarith
  have h_loc_15213 : ∑ l ∈ Λ, matrix_family_bilinear_form ξ (k • theta_line_value S n m ε (PrimeResidueMeasure_1.tendsto_centered_value_log η l) E₁ E₂ s) ≤
      matrix_family_bilinear_form ξ (k • theta_line_value S n m ε (∑ l ∈ Λ, PrimeResidueMeasure_1.tendsto_centered_value_log η l) E₁ E₂ s) := by
    simp_rw [matrix_family_bilinear_form_smul_right]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_theta_line_pairing S Λ (γ := fun l => PrimeResidueMeasure_1.tendsto_centered_value_log η l) hPl hm congruent_one_pow hE ξ s) (NNReal.coe_nonneg k)
  have h_mem_2235 : isi_100 (k • theta_line_value S n m ε (∑ l ∈ Λ, PrimeResidueMeasure_1.tendsto_centered_value_log η l) E₁ E₂ s) ^ 2 =
      (k : ℝ) ^ 2 * c * ∑ l ∈ Λ, pri_101 p (PrimeResidueMeasure_1.tendsto_centered_value_log η l) (PrimeResidueMeasure_1.tendsto_centered_value_log η l) := by
    rw [gauss_valuation_smul, mul_pow, ← pairing_self_eq_norm_sq, theta_line_pairing S h_loc_1950 h_loc_1950 hm hε hE s, PrimeResidueMeasure_1.pairing_sum_eq_sum_self_pairings h_integrable_60 hI]
    ring
  have hei_109 : ((k : ℝ) ^ 2 * c - A * t) * ∑ l ∈ Λ, pri_101 p (PrimeResidueMeasure_1.tendsto_centered_value_log η l) (PrimeResidueMeasure_1.tendsto_centered_value_log η l) ≤
      matrix_family_bilinear_form ξ (k • theta_line_value S n m ε (∑ l ∈ Λ, PrimeResidueMeasure_1.tendsto_centered_value_log η l) E₁ E₂ s) := by
    refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum h_iff_20).trans h_loc_15213)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hS0 : 0 ≤ ∑ l ∈ Λ, pri_101 p (PrimeResidueMeasure_1.tendsto_centered_value_log η l) (PrimeResidueMeasure_1.tendsto_centered_value_log η l) :=
    Finset.sum_nonneg fun l _ => hP0 l
  refine ⟨k • theta_line_value S n m ε (∑ l ∈ Λ, PrimeResidueMeasure_1.tendsto_centered_value_log η l) E₁ E₂ s, ?_, ?_⟩
  ·
    rw [MetricCone.dist_smul_smul]
    have has_deriv_at_linear_mul_difference := theta_line_dist_sq S h_loc_16544 h_loc_1950 hm congruent_one_pow hE s
    have hsq := Real.sq_sqrt hc.le
    have hs0 := Real.sqrt_nonneg c
    have hd : dist (theta_line_value S n m ε (∑ l ∈ Λ, PrimeResidueMeasure_1.tendsto_centered_value_log η l) E₁ E₂ s)
        (theta_line_value S n m ε (recursive_weight_bound U) E₁ E₂ s) ≤ √c * t := by
      rw [dist_comm]
      by_contra hlt
      push_neg at hlt
      have hst : 0 ≤ √c * t := mul_nonneg hs0 exc_101.le
      have hmul := mul_lt_mul'' hlt hlt hst hst
      have hct : c * summable_on_cone_of_polynomial_bound p (recursive_weight_bound U) (∑ l ∈ Λ, PrimeResidueMeasure_1.tendsto_centered_value_log η l) < c * t ^ 2 :=
        mul_lt_mul_of_pos_left h_lt_420 hc
      nlinarith
    calc (k : ℝ) * dist (theta_line_value S n m ε (∑ l ∈ Λ, PrimeResidueMeasure_1.tendsto_centered_value_log η l) E₁ E₂ s)
          (theta_line_value S n m ε (recursive_weight_bound U) E₁ E₂ s) ≤ k * (√c * t) := mul_le_mul_of_nonneg_left hd (NNReal.coe_nonneg k)
      _ = (k * √c) * t := by ring
      _ ≤ max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)) * t := mul_le_mul_of_nonneg_right (le_max_left _ _) exc_101.le
  ·
    rw [h_mem_2235]
    refine le_trans ?_ hei_109
    have h_cont_126 : 0 < (k : ℝ) ^ 2 * c := by positivity
    have hC : A / ((k : ℝ) ^ 2 * c) ≤ max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)) := le_max_right _ _
    rw [div_le_iff₀ h_cont_126] at hC
    have h_le_350 := mul_le_mul_of_nonneg_right hC exc_101.le
    have hCS := mul_le_mul_of_nonneg_right h_le_350 hS0
    nlinarith

end com_125.Cone
