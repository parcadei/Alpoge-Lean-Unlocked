module
public import P.BilinearFormLowerBound_M35417

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125.Field.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem swap (s w : OnePoint K) (ε : ℝ≥0) {g o₁ o₂ β β' : ℝ} {z₀ n' y y' : M.F} {ζ ω : scalar_extension_condition_1 p M}
    (h_loc_8599 : Mri_100.compatible_ring_filtrations z₀ n') (hk : Mri_100.weighted_witt_matrix_condition z₀ n' y)
    (h_loc_4271 : ε * isi_100 y ^ 2 - g ≤ TranscendentalParameter.estimate_of_single_depth_weight s (z₀ ⊞₂ ε • y) ζ - TranscendentalParameter.estimate_of_single_depth_weight s z₀ ζ)
    (hζ : isi_100 ζ ^ 2 ≤ isi_100 y ^ 2 + o₁) (hω : ω.transcendental_parameter_condition) (hβ : β ≤ TranscendentalParameter.estimate_of_single_depth_weight s z₀ ω - ω.coefficient_bound_of_algebraic_independence)
    (hlo_133 : dist (ω.exi_113 w) y' ≤ o₂) (hβ' : -β' ≤ matrix_family_bilinear_form y' n') :
    ε * matrix_family_bilinear_form ζ ω ≤ ε * matrix_family_bilinear_form y' y + β' - β + o₂ * (isi_100 z₀ + ε * isi_100 y) +
      isi_100 ω * √(ε ^ 2 * o₁ + 2 * ε * g) := by
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : M.F, z₁ = z₀ ⊞₂ ε • y := ⟨_, rfl⟩
  rw [← hz₁] at h_loc_4271
  have hε : (0 : ℝ) ≤ ε := ε.2
  have hdist : dist z₀ z₁ = ε * isi_100 y := by rw [hz₁, dist_add_right_1, gauss_valuation_smul]
  have h_mem_2089 := TranscendentalParameter.single_depth_weight_difference_ge (ξ := ε • ζ) (η := ω) (s := s) (z := z₀) (z' := z₁)
  rw [TranscendentalParameter.single_depth_weight_smul, TranscendentalParameter.single_depth_weight_smul, gauss_valuation_smul, bilinear_form_smul_left, hdist] at h_mem_2089
  have hsq : (ε * isi_100 y) ^ 2 + (ε * isi_100 ζ) ^ 2 - 2 * (ε * TranscendentalParameter.estimate_of_single_depth_weight s z₁ ζ - ε * TranscendentalParameter.estimate_of_single_depth_weight s z₀ ζ) ≤
      ε ^ 2 * o₁ + 2 * ε * g := by
    have h1 := mul_le_mul_of_nonneg_left hζ (sq_nonneg (ε : ℝ))
    have h2 := mul_le_mul_of_nonneg_left h_loc_4271 hε
    nlinarith
  have scaled_root_bound := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsq) (matrix_norm_nonneg ω)
  have ind_103 := bilinear_form_lower_bound_2 p s w z₁ hω
  have ho₂ : 0 ≤ o₂ := dist_nonneg.trans hlo_133
  have hfy : matrix_family_bilinear_form (ω.exi_113 w) z₁ - matrix_family_bilinear_form y' z₁ ≤ isi_100 z₁ * o₂ := by
    have h := pairing_sub_le_dist_mul_norm z₁ (ω.exi_113 w) y'
    rw [matrix_family_pairing_comm z₁, matrix_family_pairing_comm z₁] at h
    exact h.trans (mul_le_mul_of_nonneg_left hlo_133 (matrix_norm_nonneg _))
  have hnz : isi_100 z₁ ≤ isi_100 z₀ + ε * isi_100 y := by
    have hs := norm_add_sq_1 z₀ (ε • y)
    have hcs := (abs_le.mp (abs_bilinear_form_le_1 z₀ (ε • y))).2
    rw [← hz₁] at hs
    rw [gauss_valuation_smul] at hs hcs
    nlinarith [matrix_norm_nonneg z₀, matrix_norm_nonneg y, matrix_norm_nonneg z₁, mul_nonneg hε (matrix_norm_nonneg y)]
  have hfo : isi_100 z₁ * o₂ ≤ o₂ * (isi_100 z₀ + ε * isi_100 y) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hnz ho₂
  have local_valuation_transfer_of_variable_family : z₁ ⊞₂ n' = ε • y := by
    rw [hz₁, binary_sum_comm z₀, Mri_100.compatible_ring_filtrations.double_translate_eq_self h_loc_8599 (Mri_100.compatible_ring_filtrations.weighted_matrix_condition_smul_2 h_loc_8599 hk ε)]
  have height_bound_scaled_monomial := pairing_box_add_of_opposite y' z₁ n'
  rw [local_valuation_transfer_of_variable_family, matrix_family_bilinear_form_smul_right] at height_bound_scaled_monomial
  have hc : √(ε ^ 2 * o₁ + 2 * ε * g) * isi_100 ω = isi_100 ω * √(ε ^ 2 * o₁ + 2 * ε * g) := mul_comm _ _
  linarith

end com_125.Field.subspace_bound_condition
