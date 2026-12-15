module
public import P.ProjectiveResidueFormBound_M04298
public import P.ObservableWeightNonneg_M94598
public import P.SumFiltrationIncrementsCongr_M91076
public import P.UniformizationOfBasisImages_M73033
public import P.UniformizationOfPairTransform_M93284
public import P.ZeroFamilyBound_M11425

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform
open com_125.Cone.PrimeMeasures_2

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

theorem theta_interval_estimate (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {lo hi : ℝ} (hlo : 0 < lo)
    (h_arg_13891 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    {v : OnePoint (ZMod p)} (wed_100 : v ∉ N) {L L' : characteristic_locus → ZMod (p ^ n)} (hF : projective_direction_relation E₁ E₂ v L L') {r : ℝ → ℝ≥0} (hr : Measurable r) (computability_principle_3 : ∃ B : ℝ≥0, ∀ μ, r μ ≤ B) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ hi) (trace_bound_of_entry_bounds : ∀ μ ∈ U, t ≤ r μ) :
    m * pri_101 p (com_125.mat_100 p r) (recursive_weight_bound U) + t * prime_profile_value p (recursive_weight_bound U) * (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (sum_filtration_increments S n (pri_103 n r) L) (theta_scalar_extension S n N U m E₁ E₂) := by
  exact prime_indicator_pair_bound S hW hU hUI hlo h_arg_13891 hm hk hE wed_100 hF hr computability_principle_3 ht trace_bound_of_entry_bounds

theorem projective_direction_estimate (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {lo hi : ℝ} (hlo : 0 < lo)
    (h_arg_13891 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    {v : OnePoint (ZMod p)} (wed_100 : v ∉ N) {L L' : characteristic_locus → ZMod (p ^ n)} (hF : projective_direction_relation E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c)
    (hac : ∀ i, ∀ μ ∈ ima_100 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {θ : ℝ≥0} (hθ : θ ≤ 1)
    (h_le_2048 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    sum_100 p n a (pri_103 m (recursive_weight_bound U)) + sum_100 p n c (pri_103 (m + 1) (recursive_weight_bound U)) +
        θ * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) * (1 - (2 * n + 2) * (N.card : ℝ)⁻¹) ≤
      TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (sum_filtration_increments S n a L ⊞₂ sum_filtration_increments S n c L') (theta_scalar_extension S n N U m E₁ E₂) := by
  classical
  set ξ := theta_scalar_extension S n N U m E₁ E₂ with h_arg_10529
  set κ := pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) with h_loc_12486
  set Φ := fun w => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ w with h_arg_2180
  set u := projective_residue_weight S n (interval_weight_sequence U m (N.card : ℝ≥0)⁻¹) (scale_weight_1 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v with h_arg_9824
  set com_108 := sum_filtration_increments S n (fun i μ => a i μ - θ * pri_103 (m + 1) (recursive_weight_bound U) i μ) L ⊞₂
    sum_filtration_increments S n (fun i μ => c i μ - θ * pri_103 m (recursive_weight_bound U) i μ) L' with h_arg_12819
  set G := sum_100 p n a (pri_103 m (recursive_weight_bound U)) + sum_100 p n c (pri_103 (m + 1) (recursive_weight_bound U)) with h_loc_7129
  have h_le_1119 : 0 < N.card := by omega
  have lie_103 : (0 : ℝ) < N.card := by exact_mod_cast h_le_1119
  have hε0 : (0 : ℝ) < (N.card : ℝ)⁻¹ := inv_pos.mpr lie_103
  have congruent_one_pow : (N.card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have h_loc_8506 : 0 ≤ κ := by
    rw [h_loc_12486]
    exact integral_nonneg fun μ => by positivity
  have hsplit := interlaced_weight_estimate S hW hU hUI hm hk hE hF ha hc hac hθ h_le_2048
  have height_bound_scaled_monomial := TranscendentalParameter.estimate_add_limit_le_translate (ξ := ξ) (s := exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (z := θ • Φ v) (z' := com_108)
  have hlip := TranscendentalParameter.weight_sub_le_dist_mul_sqrt (ξ := ξ) (s := exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (z := θ • u) (z' := θ • Φ v)
  have hlo_133 := scaled_projective_weight_bound S hW hU hUI hm hk hE wed_100 θ hθ
  have hgen := projective_residue_form_bound S hW hU hUI hm hk hE com_108
  have h_loc_6445 := scalar_extension_sq S hW hU hUI hm hk hE
  have h_le_1809 := dist_projective_interval_weight_le S hW hU hUI hm hk hE v
  have hdist : dist (θ • u) (θ • Φ v) ≤ θ * (2 * (N.card : ℝ)⁻¹ * √κ) := by
    rw [MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left h_le_1809 θ.2
  have hsum : (N.card : ℝ) * (G - 2 * θ * m * κ) ≤ ∑ w ∈ N, matrix_family_bilinear_form com_108 (Φ w) := by
    have h := Finset.card_nsmul_le_sum N (fun w => matrix_family_bilinear_form com_108 (Φ w)) (G - 2 * θ * m * κ)
      (fun w hw => projective_direction_relation_comparison S hW hU hUI hm hk hE hF ha hc hac hθ h_le_2048 (fun h => wed_100 (h ▸ hw)))
    simpa [nsmul_eq_mul] using h
  have h_loc_18392 : G - 2 * θ * m * κ ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ com_108) ξ := by
    have : (N.card : ℝ)⁻¹ * ((N.card : ℝ) * (G - 2 * θ * m * κ)) ≤ (N.card : ℝ)⁻¹ * ∑ w ∈ N, matrix_family_bilinear_form com_108 (Φ w) :=
      mul_le_mul_of_nonneg_left hsum hε0.le
    rw [← mul_assoc, inv_mul_cancel₀ lie_103.ne', one_mul] at this
    exact this.trans hgen
  set r := isi_100 ξ with h_arg_5195
  have hr0 : 0 ≤ r := dist_nonneg
  set s := √κ with h_arg_579
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = κ := Real.sq_sqrt h_loc_8506
  have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  set ε := (N.card : ℝ)⁻¹ with h_arg_3884
  have hX : (2 * m + 1 - 2 * ε + 2 * ε ^ 2) ≤ ((n : ℝ) + ε) ^ 2 := by nlinarith
  have hr : r ≤ ((n : ℝ) + ε) * s := by
    have h2 : r ^ 2 ≤ (((n : ℝ) + ε) * s) ^ 2 := by
      rw [h_loc_6445, mul_pow, hss]
      exact mul_le_mul_of_nonneg_right hX h_loc_8506
    have h3 := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq hr0, Real.sqrt_sq (mul_nonneg (by positivity) hs0)] at h3
  have h_ne_zero_1249 : (0 : ℝ) ≤ θ := θ.2
  have h_loc_3471 : G + θ * κ * (1 - (2 * n + 2) * ε) ≤
      θ * r ^ 2 - θ * (2 * ε * s) * r + (G - 2 * θ * m * κ) := by
    rw [h_loc_6445]
    have key : (θ : ℝ) * (2 * ε * s) * (((n : ℝ) + ε) * s) = θ * κ * (2 * ε * n + 2 * ε ^ 2) := by
      rw [← hss]; ring
    have : θ * (2 * ε * s) * r ≤ θ * (2 * ε * s) * (((n : ℝ) + ε) * s) :=
      mul_le_mul_of_nonneg_left hr (mul_nonneg h_ne_zero_1249 (mul_nonneg (mul_nonneg (by norm_num) hε0.le) hs0))
    linarith [key, this]
  rw [hsplit]
  have hdr := mul_le_mul_of_nonneg_right hdist hr0
  linarith [height_bound_scaled_monomial, hlip, hlo_133, h_loc_18392, h_loc_3471, hdr]

end com_125.Cone
