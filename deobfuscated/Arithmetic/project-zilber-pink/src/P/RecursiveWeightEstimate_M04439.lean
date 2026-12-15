module
public import P.RealPlaceFactorProjectiveProjection_M41135
public import P.ProjectiveLineMapCondition_M33943
public import P.IntervalWeightSequenceApply_M47051
public import P.MatrixFamilyPairingComm_M50574

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.PrimeMeasure_13
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {U : Set ℝ} {N : Finset (OnePoint (ZMod p))}

theorem inv_card_mul_card (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ * N.card = 1 :=
  inv_mul_cancel₀ (by exact_mod_cast (show N.card ≠ 0 by omega))

theorem one_div_succ_le_one (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ ≤ 1 := by
  have h1 : (1 : ℝ≥0) ≤ N.card := by exact_mod_cast (show 1 ≤ N.card by omega)
  calc (N.card : ℝ≥0)⁻¹ = (N.card : ℝ≥0)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (N.card : ℝ≥0)⁻¹ * N.card := by gcongr
    _ = 1 := inv_card_mul_card hk

theorem inv_card_le_one_sub_inv_card (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := by
  have h3 : (3 : ℝ≥0) ≤ N.card := by exact_mod_cast hk
  have h : (N.card : ℝ≥0)⁻¹ * 3 ≤ 1 := by
    calc (N.card : ℝ≥0)⁻¹ * 3 ≤ (N.card : ℝ≥0)⁻¹ * N.card := by gcongr
      _ = 1 := inv_card_mul_card hk
  apply le_tsub_of_add_le_right
  calc (N.card : ℝ≥0)⁻¹ + (N.card : ℝ≥0)⁻¹ ≤ (N.card : ℝ≥0)⁻¹ * 3 := by
        rw [mul_comm, show (3 : ℝ≥0) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
        exact le_add_of_nonneg_right zero_le'
    _ ≤ 1 := h

theorem recursive_weight_estimate_1 {m : ℕ} {f g : ℕ → ℝ → ℝ≥0} {x₀ x₁ y₀ y₁ : ℝ≥0}
    (hf : ∀ i, f i = (if i < m then x₀ else if i = m then x₁ else 0 : ℝ≥0) • recursive_weight_bound U)
    (hg : ∀ i, g i = (if i < m then y₀ else if i = m then y₁ else 0 : ℝ≥0) • recursive_weight_bound U) (h₀ : x₀ ≤ y₀) (h₁ : x₁ ≤ y₁) :
    ∀ i μ, f i μ ≤ g i μ := by
  intro i μ
  rw [hf, hg, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  split_ifs
  · exact h₀
  · exact h₁
  · exact le_rfl

variable {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n m : ℕ} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

theorem prime_projection_pairing_1 (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (v : OnePoint (ZMod p)) :
    matrix_family_bilinear_form (projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v)
             (projective_residue_weight S n (interval_weight_sequence U m (N.card : ℝ≥0)⁻¹) (scale_weight_1 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v) =
      (2 * m + 1 - (N.card : ℝ)⁻¹) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := by
  have congruent_one_pow := one_div_succ_le_one hk
  have hb := nonnegative_family_of_weight_decomposition hU hUI hm 1 le_rfl (recursive_weight_closed_cutoff (U := U) m)
  have he := nonnegative_family_of_weight_decomposition hU hUI hm 0 (zero_le') (recursive_weight_open_cutoff (U := U) m)
  have hB := nonnegative_family_of_weight_decomposition hU hUI hm (1 - (N.card : ℝ≥0)⁻¹) tsub_le_self (interval_weight_sequence_apply_1 (U := U) m _)
  have hle_121 := nonnegative_family_of_weight_decomposition hU hUI hm (N.card : ℝ≥0)⁻¹ congruent_one_pow (scale_weight_apply_1 (U := U) m _)
  have h1 := recursive_weight_estimate_1 (recursive_weight_open_cutoff (U := U) m) (recursive_weight_closed_cutoff (U := U) m) le_rfl (zero_le')
  have h2 := recursive_weight_estimate_1 (scale_weight_apply_1 (U := U) m (N.card : ℝ≥0)⁻¹) (interval_weight_sequence_apply_1 (U := U) m _) le_rfl (inv_card_le_one_sub_inv_card hk)
  rw [modular_estimate_of_domination S hb hB he hle_121 (fun i μ _ => h1 i μ) (fun i μ _ => h2 i μ) hE,
    pairing_rescale hUI n _ _ (recursive_weight_closed_cutoff m) (interval_weight_sequence_apply_1 m _), pairing_rescale hUI n _ _ (recursive_weight_open_cutoff m) (scale_weight_apply_1 m _),
    sum_truncated_product hm, sum_truncated_product hm, NNReal.coe_sub congruent_one_pow]
  push_cast
  ring

theorem single_depth_weight_pairing (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (s : OnePoint (ZMod p)) :
    isi_100 (projective_residue_weight S n (interval_weight_sequence U m (N.card : ℝ≥0)⁻¹) (scale_weight_1 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) ^ 2 =
      (2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := by
  have congruent_one_pow := one_div_succ_le_one hk
  have hB := nonnegative_family_of_weight_decomposition hU hUI hm (1 - (N.card : ℝ≥0)⁻¹) tsub_le_self (interval_weight_sequence_apply_1 (U := U) m _)
  have hle_121 := nonnegative_family_of_weight_decomposition hU hUI hm (N.card : ℝ≥0)⁻¹ congruent_one_pow (scale_weight_apply_1 (U := U) m _)
  have h2 := recursive_weight_estimate_1 (scale_weight_apply_1 (U := U) m (N.card : ℝ≥0)⁻¹) (interval_weight_sequence_apply_1 (U := U) m _) le_rfl (inv_card_le_one_sub_inv_card hk)
  rw [← pairing_self_eq_norm_sq, modular_estimate_of_domination S hB hB hle_121 hle_121 (fun i μ _ => h2 i μ) (fun i μ _ => h2 i μ) hE,
    pairing_rescale hUI n _ _ (interval_weight_sequence_apply_1 m _) (interval_weight_sequence_apply_1 m _), pairing_rescale hUI n _ _ (scale_weight_apply_1 m _) (scale_weight_apply_1 m _),
    sum_truncated_product hm, sum_truncated_product hm, NNReal.coe_sub congruent_one_pow]
  push_cast
  ring

theorem successive_projection_pairing (hW : pri_102) (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (v : OnePoint (ZMod p)) :
    (projective_scalar_extension N fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v).exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) = (N.card : ℝ≥0) • projective_residue_weight S n (interval_weight_sequence U m (N.card : ℝ≥0)⁻¹) (scale_weight_1 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v := by
  rw [projective_family_fiber, real_place_factor_projective_projection S hW hU hUI hm hk hE v]

theorem projected_weight_pairing (hW : pri_102) (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) :
    isi_100 (projective_scalar_extension N fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v) ^ 2 = (N.card : ℝ) ^ 2 *
      ((2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)) := by
  rw [← TranscendentalParameter.integrality_invariant_under_modification_1 _ (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((0 : ZMod p) : OnePoint (ZMod p))), successive_projection_pairing S hW hU hUI hm hk hE,
    gauss_valuation_smul, mul_pow, single_depth_weight_pairing S hU hUI hm hk hE]
  push_cast
  ring

theorem recursive_depth_estimate (hW : pri_102) (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (v : OnePoint (ZMod p)) :
    TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v) (projective_scalar_extension N fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v) ≤
      (N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)) := by
  refine (TranscendentalParameter.depth_weight_le_pairing _ _ _).trans (le_of_eq ?_)
  rw [successive_projection_pairing S hW hU hUI hm hk hE, matrix_family_bilinear_form_smul_right, prime_projection_pairing_1 S hU hUI hm hk hE]
  push_cast
  ring

theorem representative_depth_estimate :
    (projective_scalar_extension N fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v).coefficient_bound_of_algebraic_independence = ∑ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v) (projective_scalar_extension N fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v) - isi_100 (projective_scalar_extension N fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v) ^ 2 := by
  have h := (projective_line_map_condition N fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v).eq
  unfold TranscendentalParameter.PolynomialGrowthFiltration at h
  rw [Finset.sum_map] at h
  simp only [ContinuousMeasureTheory_1.inv_fun_apply_projective_lift] at h
  linarith

end com_125.Cone.PrimeMeasure_13
