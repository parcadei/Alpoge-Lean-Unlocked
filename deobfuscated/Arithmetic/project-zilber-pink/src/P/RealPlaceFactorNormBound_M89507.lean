module
public import P.GaloisScaleData_M64671
public import P.HouseIntCast_M62200
public import P.UniformObservableScaleBound_M80005
public import P.PrimeCoordinateEstimate_M52582
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.EventuallyAndOfFieldExtensions_M51302

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1.GaloisAutomorphism_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.GaloisInvariance

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {T pair_indexed_matrix h_le_7469 τ h_arg_6757 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {scaled_pair_sum : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → characteristic_locus → 𝓞 L}
  {cN : Fin k → ℤ} {D : weighted_atlas_transform.Data_1 w.W.M k}

theorem transform_data_ext {K : Type} [Field K] {M : Fin_101.{0} K} {m : ℕ} (D₁ D₂ : weighted_atlas_transform.Data_1 M m) (hg : D₁.g = D₂.g)
    (hz : D₁.z = D₂.z) (hR : D₁.R = D₂.R) : D₁ = D₂ := by
  cases D₁; cases D₂; cases hg; cases hz; cases hR; rfl

open Classical in
theorem real_place_factor_norm_bound (hI : GaloisScaleData w ω n T pair_indexed_matrix h_le_7469 τ h_arg_6757 ε e₁ R B j scaled_pair_sum b k V cN D)
    (h3 : 3 * τ ≤ h_arg_6757)
    {t : ℝ} (mem_base_of_mem_dvr_localizations : 1 ≤ t) (ht : t ≤ pair_indexed_matrix) {Θ : Type} [Fintype Θ] (Z : characteristic_locus → Θ) (int_109 : siegel_uniformization_1 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : thi_100 (fun o => κ (Z o) ≠ V (some (.inr j)) o) ≤ h_arg_6757 / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (h_inj_43 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, observable_relation (V (some γ)) Z) :
    ∃ y : w.W.M.F, is_bounded_integral_filtration y (ceil_sq_mul_sq pair_indexed_matrix T) ∧ dist y (t.toNNReal • witt_lift_matrix_condition w.W Z) ≤ 3 ∧
      isi_100 y ^ 2 ≤ residue_count_bound pair_indexed_matrix T h_arg_6757 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ∧
      ∀ h_loc_3007 : weighted_atlas_transform.Data_1 w.W.M (k + 1), (∀ v : Fin k, h_loc_3007.g v.castSucc = D.g v) →
        (∀ v : Fin k, h_loc_3007.z v.castSucc = D.z v) → (∀ v : Fin k, h_loc_3007.R v.castSucc = D.R v) →
        h_loc_3007.g (Fin.last k) = weighted_atlas_transform.projective_point_matrix (OnePoint.infty : OnePoint L) → h_loc_3007.z (Fin.last k) = y →
        h_loc_3007.R (Fin.last k) = ceil_sq_mul_sq pair_indexed_matrix T →
        2 * k * galois_weight_sum n b j scaled_pair_sum A₀ t -
            residue_count_bound pair_indexed_matrix T h_arg_6757 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
          isi_100 (h_loc_3007.exi_107.exi_113 (0, 1)) ^ 2 - isi_100 (D.exi_107.exi_113 (0, 1)) ^ 2 := by
  classical
  have hT := hI.hT
  have matrix_comparison_of_local_data : 0 < k := by have := hI.hk; omega
  have h_loc_23798 : (3 : ℝ) ≤ k := by exact_mod_cast hI.hk
  have congruent_one_pow : ε < 1 := by
    by_contra h
    push_neg at h
    have h1 := hI.hε
    nlinarith
  have h_le_3985 : 0 ≤ e₁ := by
    obtain ⟨P, hP, hQ⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists ω (hI.outside_exceptional_primes ⟨0, matrix_comparison_of_local_data⟩) congruent_one_pow
    obtain ⟨E, hE⟩ := hI.exists_residue_coordinates P hP
    exact dist_nonneg.trans (hQ E hE)
  obtain ⟨y, hyf, hyI, hyh, hdy, h_loc_15097, hny⟩ := uniform_observable_scale_bound w hI.hT hI.hundred_le_matrix_index hI.extension_size_le mem_base_of_mem_dvr_localizations ht Z int_109 hΘ
  have h_le_3592 : 0 ≤ residue_error_bound pair_indexed_matrix T h_arg_6757 (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold residue_error_bound exists_uniform_approximation_exponent; positivity
  have h_le_3142 : 0 ≤ pair_indexed_matrix := by linarith [hI.hundred_le_matrix_index]
  refine ⟨y, hyI, hdy, ?_, ?_⟩
  · unfold residue_count_bound
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * pair_indexed_matrix * T := by
      have : 0 ≤ e₁ + 3 := by linarith
      have : (0 : ℝ) ≤ T := by linarith
      positivity
    linarith
  intro h_loc_3007 h_mem_12 h_loc_5154 h_loc_13804 hgl h_le_1280 h_loc_10868
  have quadratic_scale_le_radius := hI.quadratic_scale_le_radius
  have hR1 : 1 ≤ R := by nlinarith [sq_nonneg (pair_indexed_matrix * T)]
  have hB0 : 0 ≤ B := (com_125.Field.Ext.lie_word_height_nonneg _ (hI.hfin ⟨0, matrix_comparison_of_local_data⟩)).trans (hI.hD ⟨0, matrix_comparison_of_local_data⟩)
  have h_ne_zero_817 : (Fintype.card w.D : ℝ) ≤ T := by
    have h1 := hI.hcard
    have h2 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
      exact_mod_cast Fintype.card_pos (α := Option (σ₀ ⊕ σ₁))
    have h3 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  have hR₁ : (ceil_sq_mul_sq pair_indexed_matrix T : ℝ) ≤ R := by
    unfold ceil_sq_mul_sq
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ pair_indexed_matrix ^ 2 * T ^ 2 by positivity)
    linarith
  have h_le_3114 : w.height_1 y ≤ R := by linarith
  obtain ⟨E₁, h_arg_12029, h_arg_12466, h_arg_14420, h_arg_8122, h_arg_12824, h_arg_11500, h_loc_16384⟩ :=
    flat_model_parameter_bound w cN D hI.hg hI.hfin hI.hT hI.hk hR1 hB0 hI.hR hI.hD hI.exh_100 hI.extension_size_le h_ne_zero_817 hI.hΛ y hyf hyI hR₁ h_le_3114
  obtain ⟨-, trace_bound_of_entry_bounds⟩ := vanishing_of_ratio_condition w ω hI.hω E₁
  have szp_100 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset ω Finset.univ (fun _ => ε) _ fun v _ => hI.outside_exceptional_primes v
  have hc := indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω hI.residue_injective_outside_exception szp_100) trace_bound_of_entry_bounds
  have hsum : (∑ _v : Fin k, ε) = k * ε := by simp
  obtain ⟨P, h_loc_14536, ⟨h_arg_7282, h_arg_8653⟩, h_arg_1036⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists ω hc (by
    rw [hsum]
    have h1 := hI.hε
    have hε0 : 0 ≤ ε := by
      have h := hI.residue_injective_outside_exception
      unfold indexed_polynomial_family_parameter_condition.hol_101 at h
      exact (Finset.sum_nonneg fun P _ => ω.nonneg P).trans h
    nlinarith)
  have h_mem_368 : P ∈ w.GermExpressionBound := hI.hω h_loc_14536
  obtain ⟨h_loc_18442, h_loc_13119⟩ := hI.exists_residue_coordinates P h_loc_14536
  have key := prime_coordinate_estimate_1 hI h3 h_loc_14536 h_loc_18442 h_loc_13119 h_arg_7282 (fun v => h_arg_8653 v (Finset.mem_univ v) h_loc_18442 h_loc_13119) mem_base_of_mem_dvr_localizations ht Z
    int_109 hΘ κ hκ A₀ h_inj_43 hA E₁ h_arg_12029 h_arg_12466 h_arg_14420 (by rw [h_arg_12824]; exact h_loc_15097 P h_mem_368)
    (fun hP nd hnd height_bihomogeneous_le z hz s p hp => h_arg_1036 hP nd hnd height_bihomogeneous_le z hz s p hp)
  have h_loc_5482 : E₁.toData_1 = h_loc_3007 := by
    apply transform_data_ext
    · funext v
      induction v using Fin.lastCases with
      | last => rw [E₁.cast, h_arg_12466, hgl, integral_galois_matrix_to_field]
      | cast v => rw [E₁.cast, h_arg_12029, h_mem_12, hI.hg]
    · funext v
      induction v using Fin.lastCases with
      | last => rw [h_arg_12824, h_le_1280]
      | cast v => rw [h_arg_14420, h_loc_5154]
    · funext v
      induction v using Fin.lastCases with
      | last => rw [h_arg_11500, h_loc_10868]
      | cast v => rw [h_arg_8122, h_loc_13804]
  have hh : E₁.h w.W.mass = h_loc_3007.exi_107 := by rw [← h_loc_5482]
  rw [hh] at key
  exact key

end com_125.Field.Quantitative_1.GaloisAutomorphism_1
