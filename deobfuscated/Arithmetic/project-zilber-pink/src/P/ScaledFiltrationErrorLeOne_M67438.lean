module
public import P.ScaledFiltrationErrorLeOne_M28257
public import P.IntegralSizeLeOfBounded_M14222

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

variable {𝔽 : Type} [Field 𝔽] [Infinite 𝔽] {M : Fin_101.{0} 𝔽}

theorem scaled_filtration_error_le_one (hM : M.paired_integrals_eq_diagonal = 1) {h : M.F} {arithmetic_compatibility_of_three_comparisons R₀ k : ℕ} (hk : 1 ≤ k) (hh : is_bounded_integral_filtration h arithmetic_compatibility_of_three_comparisons)
    (h_loc_4634 : arithmetic_compatibility_of_three_comparisons ≤ k * R₀) : dist (filtration_eq_self_of_bounded (R₀ + 1) ((k : ℝ≥0)⁻¹ • h)) ((k : ℝ≥0)⁻¹ • h) ≤ 1 := by
  have hm : paired_integrals_eq_diagonal (M.Sub Unit) = 1 := by rw [Fin_101.weight_integral_eq_double_sum]; exact hM
  have matrix_comparison_of_local_data : ((k : ℝ≥0)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast (show k ≠ 0 by omega))
  have h_loc_23798 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_loc_10317 : (arithmetic_compatibility_of_three_comparisons : ℝ) ≤ k * R₀ := by exact_mod_cast h_loc_4634
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_le_3629 : ((k : ℝ≥0)⁻¹ • h).prime_weight_bound_of_uniform_estimate ((R₀ + 1 : ℕ) : ℝ≥0) = (k : ℝ≥0)⁻¹ • h := by
    apply Mri_100.ext
    funext a
    rw [Mri_100.truncated_filtration_step]
    have hs : ((k : ℝ≥0)⁻¹ • h).step a = h.step (a * k) := by
      rw [Mri_100.smul_step_bounds matrix_comparison_of_local_data]
      congr 1
      simp [div_eq_mul_inv]
    split_ifs with h1 h2
    · rw [hs]
      refine (top_le_iff.1 ?_).symm
      rw [← hh.2.1]
      apply h.anti
      have : a ≤ -((R₀ : ℝ) + 1) := by have h_loc_21736 := h1; push_cast at h_loc_21736; linarith
      nlinarith
    · rfl
    · rw [hs]
      refine (le_bot_iff.1 ?_).symm
      rw [← hh.2.2]
      apply h.anti
      have : ((R₀ : ℝ) + 1) < a := by have h2' := h2; push Not at h2'; push_cast at h2'; linarith
      nlinarith
  unfold filtration_eq_self_of_bounded
  rw [h_le_3629, dist_comm]
  refine (Mri_100.dist_discretization_le one_pos _).trans ?_
  rw [hm]
  simp

theorem integral_of_nonzero_pairs (hM : M.paired_integrals_eq_diagonal = 1) {k : ℕ} (D : Data_1 M k) {p p' : 𝔽 × 𝔽} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    isi_100 (D.exi_107.exi_113 p).exists_maximal_ideal_of_valuation = isi_100 (D.exi_107.exi_113 p').exists_maximal_ideal_of_valuation := by
  have hm : paired_integrals_eq_diagonal (M.Sub Unit) = 1 := by rw [Fin_101.weight_integral_eq_double_sum]; exact hM
  have h1 := Mri_100.centered_norm_sq hm (D.exi_107.exi_113 p)
  have h2 := Mri_100.centered_norm_sq hm (D.exi_107.exi_113 p')
  rw [D.exi_107.fib_105 hp, D.projection_weight_eq_sum_1 hp] at h1
  rw [D.exi_107.fib_105 hp', D.projection_weight_eq_sum_1 hp'] at h2
  exact (pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1 (h1.trans h2.symm)

theorem maximal_ideal_valuation_le (hM : M.paired_integrals_eq_diagonal = 1) {k : ℕ} (D : Data_1 M k) {p : 𝔽 × 𝔽} (hp : p ≠ 0) :
    isi_100 (D.exi_107.exi_113 p).exists_maximal_ideal_of_valuation ≤ D.arithmetic_compatibility_of_three_comparisons :=
  norm_le_of_bounded_filtration hM (D.integral_filtration_at_infty hp)

theorem valuation_bound_le_mul {k : ℕ} (D : Data_1 M k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) : D.arithmetic_compatibility_of_three_comparisons ≤ k * R₀ := by
  unfold Data_1.arithmetic_compatibility_of_three_comparisons
  calc ∑ v, D.R v ≤ ∑ _v : Fin k, R₀ := Finset.sum_le_sum fun v _ => hR v
    _ = k * R₀ := by simp

end com_125.Field
