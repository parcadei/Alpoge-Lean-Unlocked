module
public import P.FgAdjoinAndIsTranscendenceBasis_M25545
public import P.ScaledWindowBoundsAndSupport_M25393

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

theorem bounded_prime_projection {j : ℕ} (hj : j ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {B : ℝ≥0}
    (hB : ∀ μ, γ μ ≤ B) : nonnegative_function_family_bound n (pri_103 j γ) := by
  refine ⟨fun i => ?_, ⟨B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold pri_103; split_ifs
    · exact hγ
    · exact measurable_const
  · unfold pri_103; split_ifs
    · exact hB μ
    · exact zero_le
  · unfold pri_103; split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · exact zero_le
    · exact le_rfl
  · unfold pri_103; funext μ; simp [show ¬ i < j by omega]

theorem bounded_family_smul_3 {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (t : ℝ≥0) : nonnegative_function_family_bound n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  · rw [Pi.smul_apply, hz i hi, _root_.smul_zero]

theorem filtration_sum_projection_succ {η l : ℝ} (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (h_mem_156 : exists_group_factorization η l ⊆ ima_100 p) (L : FiltrationBreakpoints D η l)
    (hm : m < n) {w : characteristic_locus → ZMod (p ^ n)} (hw : siegel_uniformization_1 w) :
    sum_filtration_increments S n (pri_103 (m + 1) ((lo η l).toNNReal • window_indicator η l)) w =
      (lo η l).toNNReal • L.G (m + 1) (dist_le_of_rare_residue_error p (m + 1) ∘ w) := by
  obtain ⟨hmeas, noe_100, h_mem_816⟩ := scaled_window_bounds_and_support h_mem_156
  rw [projection_filtration_eq S hmeas ⟨_, noe_100⟩ hm hw, tendsto_zero_of_supported h_mem_816, S.eisenstein_series_scale (residue_comparison_of_window_subset h_mem_156) _ hm hw]
  congr 1
  show S.Z (window_indicator η l) (m + 1) (dist_le_of_rare_residue_error p (m + 1) ∘ w) = _
  rw [S.link η l h h_mem_156 L (m + 1) _ (weighted_witt_coordinate_set_inclusion.uniform_reduce_prime_power hm hw)]

theorem filtration_sum_projection_1 {η l : ℝ} (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (h_mem_156 : exists_group_factorization η l ⊆ ima_100 p) (L : FiltrationBreakpoints D η l)
    (hm : m < n) {w : characteristic_locus → ZMod (p ^ n)} (hw : siegel_uniformization_1 w) :
    sum_filtration_increments S n (pri_103 m ((lo η l).toNNReal • window_indicator η l)) w =
      (lo η l).toNNReal • (L.G m).up (m + 1) (dist_le_of_rare_residue_error p (m + 1) ∘ w) := by
  obtain ⟨hmeas, noe_100, h_mem_816⟩ := scaled_window_bounds_and_support h_mem_156
  rw [projection_filtration_eq S hmeas ⟨_, noe_100⟩ hm.le hw, tendsto_zero_of_supported h_mem_816, S.eisenstein_series_scale (residue_comparison_of_window_subset h_mem_156) _ hm.le hw]
  congr 1
  show S.Z (window_indicator η l) m (dist_le_of_rare_residue_error p m ∘ w) = L.G m (dist_le_of_rare_residue_error p m ∘ (dist_le_of_rare_residue_error p (m + 1) ∘ w))
  rw [S.link η l h h_mem_156 L m _ (weighted_witt_coordinate_set_inclusion.uniform_reduce_prime_power hm.le hw)]
  congr 1
  funext ω
  exact (residue_residue (Nat.le_succ m) hm _).symm

theorem scaled_projection_sum_bound {η l : ℝ} (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (h_mem_156 : exists_group_factorization η l ⊆ ima_100 p) (L : FiltrationBreakpoints D η l)
    (hm : m < n) {w : characteristic_locus → ZMod (p ^ n)} (hw : siegel_uniformization_1 w) (ε ε' : ℝ≥0) :
    sum_filtration_increments S n (ε • pri_103 m ((lo η l).toNNReal • window_indicator η l) + ε' • pri_103 (m + 1) ((lo η l).toNNReal • window_indicator η l)) w =
      (lo η l).toNNReal • (ε • (L.G m).up (m + 1) (dist_le_of_rare_residue_error p (m + 1) ∘ w) ⊞₂ ε' • L.G (m + 1) (dist_le_of_rare_residue_error p (m + 1) ∘ w)) := by
  obtain ⟨hmeas, noe_100, -⟩ := scaled_window_bounds_and_support h_mem_156
  have hb := bounded_prime_projection (n := n) hm.le hmeas noe_100
  have hb' := bounded_prime_projection (n := n) (j := m + 1) hm hmeas noe_100
  rw [add_head_shift S (bounded_family_smul_3 hb ε) (bounded_family_smul_3 hb' ε') hw, sum_filtration_increments_smul S hb ε hw, sum_filtration_increments_smul S hb' ε' hw,
    filtration_sum_projection_1 S h h_mem_156 L hm hw, filtration_sum_projection_succ S h h_mem_156 L hm hw, smul_metric_cone_box, smul_smul, smul_smul,
    smul_smul, smul_smul, mul_comm ε, mul_comm ε']

theorem theta_place_distance_bound {η l : ℝ} (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (h_mem_156 : exists_group_factorization η l ⊆ ima_100 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (s : OnePoint (ZMod p)) :
    dist (real_place_factor p N (theta_direction_element S n m ((lo η l).toNNReal • window_indicator η l) E₁ E₂) s)
        ((N.card : ℝ≥0) • theta_line_value S n m (N.card : ℝ≥0)⁻¹ ((lo η l).toNNReal • window_indicator η l) E₁ E₂ s) ≤
      lo η l * (η * √(2 * det_scaled_evaluations_eq_smul η)) := by
  obtain ⟨L⟩ := exists_additive_lp_isometry (D := D) h
  obtain ⟨O, coefficient_norm_4, -, -⟩ := L.step m
  have hle_121 : siegel_uniformization_1 (exi_114 (dist_le_of_rare_residue_error p (m + 1) ∘ E₁) (dist_le_of_rare_residue_error p (m + 1) ∘ E₂)) := weighted_witt_coordinate_set_inclusion.uniformization_truncate_pair hm hm hE
  have hlo : 0 < lo η l := by
    unfold lo
    have := h.exists_quartic_decomposition; have := h.eta_lt_quarter
    nlinarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 2 * Real.exp (det_scaled_evaluations_eq_smul η) ≤ (N.card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
    have h0 := h.eta_pos
    have h4 := h.eta_lt_quarter
    have hpos : 0 < (1 + η / 2) / (1 - η / 4) := div_pos (by linarith) (by linarith)
    have hle : (1 + η / 2) / (1 - η / 4) ≤ 3 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
    unfold det_scaled_evaluations_eq_smul
    rw [Real.exp_log hpos, NNReal.coe_one, mul_one]
    linarith
  have key := PrimeLinearModel.Lift.scaled_reduction_bound h (L.good m) hle_121 N coefficient_norm_4 (α := 1) le_rfl parabolic_lie_automorphism_exp_of_nilpotent_ad s
  have h_le_516 : dist (((N.card : ℝ≥0) * (lo η l).toNNReal)⁻¹ • real_place_factor p N (fun v => (lo η l).toNNReal •
        scaled_pair_sum (fun E => (1 - 1 : ℝ≥0) • (L.G m).up (m + 1) E ⊞₂ (1 : ℝ≥0) • L.G (m + 1) E) ((L.G m).up (m + 1))
          (dist_le_of_rare_residue_error p (m + 1) ∘ E₁) (dist_le_of_rare_residue_error p (m + 1) ∘ E₂) v) s)
        (scaled_pair_sum (fun E => (1 - (1 - (N.card : ℝ≥0)⁻¹)) • (L.G m).up (m + 1) E ⊞₂ (1 - (N.card : ℝ≥0)⁻¹) • L.G (m + 1) E)
          (fun E => (1 - (N.card : ℝ≥0)⁻¹) • (L.G m).up (m + 1) E ⊞₂ (N.card : ℝ≥0)⁻¹ • L.G (m + 1) E)
          (dist_le_of_rare_residue_error p (m + 1) ∘ E₁) (dist_le_of_rare_residue_error p (m + 1) ∘ E₂) s) ≤ η * √(2 * det_scaled_evaluations_eq_smul η) / N.card := key.2.2
  have continuous_matrix_eq : (fun E => (1 - 1 : ℝ≥0) • (L.G m).up (m + 1) E ⊞₂ (1 : ℝ≥0) • L.G (m + 1) E) = L.G (m + 1) := by
    funext E
    simp [MetricCone.zero_smul']
  rw [continuous_matrix_eq] at h_le_516
  have congruent_one_pow : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N.card))
  rw [tsub_tsub_cancel_of_le congruent_one_pow] at h_le_516
  have outside_exceptional_primes : theta_direction_element S n m ((lo η l).toNNReal • window_indicator η l) E₁ E₂ = fun v => (lo η l).toNNReal •
      scaled_pair_sum (L.G (m + 1)) ((L.G m).up (m + 1)) (dist_le_of_rare_residue_error p (m + 1) ∘ E₁) (dist_le_of_rare_residue_error p (m + 1) ∘ E₂) v := by
    funext v
    exact projective_weight_projection_succ S h h_mem_156 L hm hE v
  have hU := (uniformization_projective_transform (p := p) hE s).1
  have h_loc_176 : theta_line_value S n m (N.card : ℝ≥0)⁻¹ ((lo η l).toNNReal • window_indicator η l) E₁ E₂ s =
      (lo η l).toNNReal • scaled_pair_sum (fun E => (N.card : ℝ≥0)⁻¹ • (L.G m).up (m + 1) E ⊞₂ (1 - (N.card : ℝ≥0)⁻¹) • L.G (m + 1) E)
          (fun E => (1 - (N.card : ℝ≥0)⁻¹) • (L.G m).up (m + 1) E ⊞₂ (N.card : ℝ≥0)⁻¹ • L.G (m + 1) E)
          (dist_le_of_rare_residue_error p (m + 1) ∘ E₁) (dist_le_of_rare_residue_error p (m + 1) ∘ E₂) s := by
    unfold theta_line_value projective_residue_weight scaled_pair_sum
    rw [scaled_projection_sum_bound S h h_mem_156 L hm (siegel_uniformization_1.exists_level_three_translate hU), scaled_projection_sum_bound S h h_mem_156 L hm (siegel_uniformization_1.snd hU), ← smul_metric_cone_box,
      projective_combination_comp hm, residue_projection_comp_cases]
  rw [outside_exceptional_primes, h_loc_176, smul_smul]
  set X := real_place_factor p N (fun v => (lo η l).toNNReal •
    scaled_pair_sum (L.G (m + 1)) ((L.G m).up (m + 1)) (dist_le_of_rare_residue_error p (m + 1) ∘ E₁) (dist_le_of_rare_residue_error p (m + 1) ∘ E₂) v) s
  set c : ℝ≥0 := (N.card : ℝ≥0) * (lo η l).toNNReal with hc
  have hcpos : 0 < c := mul_pos (by exact_mod_cast (by omega : 0 < N.card)) (Real.toNNReal_pos.mpr hlo)
  have hX : X = c • (c⁻¹ • X) := by rw [smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
  rw [hX, MetricCone.dist_smul_smul_1]
  have h_loc_16502 : (c : ℝ) = N.card * lo η l := by
    rw [hc, NNReal.coe_mul, Real.coe_toNNReal _ hlo.le, NNReal.coe_natCast]
  have h_lt_380 : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  calc (c : ℝ) * dist (c⁻¹ • X) _ ≤ c * (η * √(2 * det_scaled_evaluations_eq_smul η) / N.card) :=
        mul_le_mul_of_nonneg_left h_le_516 c.coe_nonneg
    _ = lo η l * (η * √(2 * det_scaled_evaluations_eq_smul η)) := by
        rw [h_loc_16502, div_eq_mul_inv]
        have hinv : (N.card : ℝ) * (N.card : ℝ)⁻¹ = 1 := mul_inv_cancel₀ h_lt_380.ne'
        linear_combination (lo η l * (η * √(2 * det_scaled_evaluations_eq_smul η))) * hinv

end com_125.Cone
