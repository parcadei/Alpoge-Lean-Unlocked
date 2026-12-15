module
public import P.RealPlaceFactorNormBound_M89507
public import P.ExtendedPairNormBound_M31533

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {T pair_indexed_matrix h_le_7469 τ h_arg_6757 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {scaled_pair_sum : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → characteristic_locus → 𝓞 L}
  {cN : Fin k → ℤ} {D : weighted_atlas_transform.Data_1 w.W.M k}

open Classical in
theorem galois_scale_uniform_estimate (hI : GaloisScaleData w ω n T pair_indexed_matrix h_le_7469 τ h_arg_6757 ε e₁ R B j scaled_pair_sum b k V cN D)
    (h3 : 3 * τ ≤ h_arg_6757)
    {t : ℝ} (mem_base_of_mem_dvr_localizations : 1 ≤ t) (ht : t ≤ pair_indexed_matrix) {Θ : Type} [Fintype Θ] (Z : characteristic_locus → Θ) (int_109 : siegel_uniformization_1 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : thi_100 (fun o => κ (Z o) ≠ V (some (.inr j)) o) ≤ h_arg_6757 / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (h_inj_43 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, observable_relation (V (some γ)) Z) :
    ∃ y : w.W.M.F, is_bounded_integral_filtration y (ceil_sq_mul_sq pair_indexed_matrix T) ∧ dist y (t.toNNReal • witt_lift_matrix_condition w.W Z) ≤ 3 ∧
      k * galois_weight_sum n b j scaled_pair_sum A₀ t - 2 * residue_count_bound pair_indexed_matrix T h_arg_6757 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
        D.exi_107.matrix_action_weight (weighted_atlas_transform.projective_point_matrix (OnePoint.infty : OnePoint L)) y (ceil_sq_mul_sq pair_indexed_matrix T) := by
  obtain ⟨y, hyI, h_loc_14963, h_loc_7254, h_loc_4271⟩ := GaloisAutomorphism_1.real_place_factor_norm_bound hI h3 mem_base_of_mem_dvr_localizations ht Z int_109 hΘ κ hκ A₀ h_inj_43 hA
  refine ⟨y, hyI, h_loc_14963, ?_⟩
  have hap : ∀ v, D.g v 0 0 * weighted_atlas_transform.projective_point_matrix (OnePoint.infty : OnePoint L) 0 1 ≠
      D.g v 0 1 * weighted_atlas_transform.projective_point_matrix (OnePoint.infty : OnePoint L) 0 0 := by
    intro v
    simp [hI.hg v, toF, weighted_incidence_operator, weighted_atlas_transform.projective_point_matrix, Matrix.map_apply]
  let h_loc_3007 : weighted_atlas_transform.Data_1 w.W.M (k + 1) :=
    { g := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) L) D.g (weighted_atlas_transform.projective_point_matrix OnePoint.infty)
      det := fun v => by
        induction v using Fin.lastCases with
        | last => simp [weighted_atlas_transform.projective_point_matrix, Matrix.det_fin_two]
        | cast v => simpa using D.det v
      exists_uniform_weight_relation := fun v u hvu => by
        induction v using Fin.lastCases with
        | last =>
          induction u using Fin.lastCases with
          | last => exact absurd rfl hvu
          | cast u =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            intro h
            exact hap u (by linear_combination -h)
        | cast v =>
          induction u using Fin.lastCases with
          | last => simpa using hap v
          | cast u =>
            simp only [Fin.snoc_castSucc]
            exact D.exists_uniform_weight_relation fun h => hvu (by rw [h])
      z := Fin.snoc (α := fun _ => w.W.M.F) D.z y
      R := Fin.snoc (α := fun _ => ℕ) D.R (ceil_sq_mul_sq pair_indexed_matrix T)
      int := fun v => by
        induction v using Fin.lastCases with
        | last => simpa using hyI
        | cast v => simpa using D.int v }
  have hp : ((0 : L), (1 : L)) ≠ 0 := by simp
  have hci := extended_pair_norm_bound D h_loc_3007 (fun v => by simp [h_loc_3007]) (fun v => by simp [h_loc_3007])
    (fun v => by simp [h_loc_3007]) hp
  have hg := h_loc_4271 h_loc_3007 (fun v => by simp [h_loc_3007]) (fun v => by simp [h_loc_3007]) (fun v => by simp [h_loc_3007])
    (by simp [h_loc_3007]) (by simp [h_loc_3007]) (by simp [h_loc_3007])
  have hgl : h_loc_3007.g (Fin.last k) = weighted_atlas_transform.projective_point_matrix OnePoint.infty := by simp [h_loc_3007]
  have h_le_1280 : h_loc_3007.z (Fin.last k) = y := by simp [h_loc_3007]
  have h_loc_10868 : h_loc_3007.R (Fin.last k) = ceil_sq_mul_sq pair_indexed_matrix T := by simp [h_loc_3007]
  rw [hgl, h_le_1280, h_loc_10868] at hci
  have hy0 : 0 ≤ isi_100 y ^ 2 := sq_nonneg _
  linarith

end com_125.Field.Quantitative_1
