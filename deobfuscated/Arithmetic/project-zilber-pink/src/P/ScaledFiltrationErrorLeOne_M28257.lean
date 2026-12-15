module

public import P.SumModelLevelIntegralLe_M30969
public import P.DistNormalizeLeOfZero_M88122
public import P.ResidueWeightEqSucc_M71103
public import P.FiberConstantEqSqrt_M11857
public import P.MatrixActionMemOfMapsLe_M07785

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone weighted_atlas_transform

theorem maximal_ideal_projection_smul {L : Type*} [CompleteValuedLattice L] {t : ℝ≥0} (ht : t ≠ 0) (x : Mri_100 L) : (t • x).exists_maximal_ideal_of_valuation = t • x.exists_maximal_ideal_of_valuation := by
  apply Mri_100.ext
  funext a
  simp only [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.shift_step, Mri_100.smul_step_bounds ht, Mri_100.residue_weight_eq_succ]
  congr 1
  field_simp

variable {A : DenseRationalPlaceSystem}

theorem scaled_filtration_error_le_one {h : A.M.F} {arithmetic_compatibility_of_three_comparisons R₀ k : ℕ} (hk : 1 ≤ k) (hh : is_bounded_integral_filtration h arithmetic_compatibility_of_three_comparisons) (h_loc_4634 : arithmetic_compatibility_of_three_comparisons ≤ k * R₀) :
    dist (filtration_eq_self_of_bounded (R₀ + 1) ((k : ℝ≥0)⁻¹ • h)) ((k : ℝ≥0)⁻¹ • h) ≤ 1 := by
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
      have : ((R₀ : ℝ) + 1) < a := by have h2' := h2; push_neg at h2'; push_cast at h2'; linarith
      nlinarith
  unfold filtration_eq_self_of_bounded
  rw [h_le_3629, dist_comm]
  refine (Mri_100.dist_discretization_le one_pos _).trans ?_
  rw [PrimeLocalAnalysis.paired_integrals_unit A]
  simp

theorem integral_of_nonzero_pairs {k : ℕ} (D : Data_1 A.M k) {p p' : ℚ × ℚ} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    isi_100 (D.exi_107.exi_113 p).exists_maximal_ideal_of_valuation = isi_100 (D.exi_107.exi_113 p').exists_maximal_ideal_of_valuation := by
  have hm : paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := PrimeLocalAnalysis.paired_integrals_unit A
  have h1 := Mri_100.centered_norm_sq hm (D.exi_107.exi_113 p)
  have h2 := Mri_100.centered_norm_sq hm (D.exi_107.exi_113 p')
  rw [D.exi_107.fib_105 hp, D.projection_weight_eq_sum_1 hp] at h1
  rw [D.exi_107.fib_105 hp', D.projection_weight_eq_sum_1 hp'] at h2
  exact (pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1 (h1.trans h2.symm)

theorem maximal_ideal_valuation_le {k : ℕ} (D : Data_1 A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) : isi_100 (D.exi_107.exi_113 p).exists_maximal_ideal_of_valuation ≤ D.arithmetic_compatibility_of_three_comparisons :=
  PrimeMatrixConstructions.size_le_of_bounded_filtration (D.integral_filtration_at_infty hp)

theorem valuation_bound_le_mul {k : ℕ} (D : Data_1 A.M k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) : D.arithmetic_compatibility_of_three_comparisons ≤ k * R₀ := by
  unfold Data_1.arithmetic_compatibility_of_three_comparisons
  calc ∑ v, D.R v ≤ ∑ _v : Fin k, R₀ := Finset.sum_le_sum fun v _ => hR v
    _ = k * R₀ := by simp

theorem step_eq_const_top_of_le_neg_bound {k : ℕ} (D : Data_1 A.M k) {a : ℝ} (ha : a ≤ -(D.arithmetic_compatibility_of_three_comparisons : ℝ)) : D.exi_107.step a = SaturatedSiegelFamilyData.const ⊤ := by
  show D.model_at_level (D.exists_common_coordinate_indexing a) = SaturatedSiegelFamilyData.const ⊤
  have hc : ⌈a⌉ ≤ -(D.arithmetic_compatibility_of_three_comparisons : ℤ) := Int.ceil_le.2 (by exact_mod_cast ha)
  have hi : 2 * D.arithmetic_compatibility_of_three_comparisons < D.exists_common_coordinate_indexing a := by unfold Data_1.exists_common_coordinate_indexing; omega
  apply SaturatedSiegelFamilyData.ext
  funext e'
  rw [SaturatedSiegelFamilyData.const_top_apply]
  exact D.degree_map_eq_top hi e'

theorem step_eq_bot_of_gt {k : ℕ} (D : Data_1 A.M k) {a : ℝ} (ha : (D.arithmetic_compatibility_of_three_comparisons : ℝ) < a) : D.exi_107.step a = SaturatedSiegelFamilyData.const ⊥ := by
  show D.model_at_level (D.exists_common_coordinate_indexing a) = SaturatedSiegelFamilyData.const ⊥
  have hc : (D.arithmetic_compatibility_of_three_comparisons : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  have hi : D.exists_common_coordinate_indexing a = 0 := by unfold Data_1.exists_common_coordinate_indexing; omega
  rw [hi]
  apply SaturatedSiegelFamilyData.ext
  funext e'
  rw [SaturatedSiegelFamilyData.const_bot_apply]
  exact D.filtered_piece_zero_eq_bot e'

theorem model_statistic_le_one (𝔟 : SaturatedSiegelFamilyData A.M) : 𝔟.exi_111 ≤ 1 := by
  rw [← 𝔟.fiber_rank_eq (p := ((1 : ℚ), (0 : ℚ))) (by simp)]
  calc Fin_101.eta_100 (𝔟.exi_113 (1, 0)) ≤ Fin_101.eta_100 (⊤ : A.M.Sub Unit) := Fin_101.subspace_measure_strict_mono.monotone le_top
    _ = 1 := by rw [Fin_101.rank_top_eq_card, A.mass]; simp

end com_125
