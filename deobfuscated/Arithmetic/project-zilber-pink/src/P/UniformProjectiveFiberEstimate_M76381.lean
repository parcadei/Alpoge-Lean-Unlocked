module
public import P.ThetaIntervalEstimate_M67300
public import P.UniformizationOfBasisImages_M73033
public import P.UniformizationOfPairTransform_M93284
public import P.NonnegativePrimeProjectionConst_M98249

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.PrimeIntegrals_2
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

theorem uniform_projective_fiber_estimate (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {lo hi : ℝ} (hlo : 0 < lo)
    (h_arg_13891 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    {v : OnePoint (ZMod p)} (wed_100 : v ∉ N) {L L' : characteristic_locus → ZMod (p ^ n)} (hF : projective_direction_relation E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) {r : ℝ≥0}
    (hr : (r : ℝ) ≤ hi) (hra : ∀ μ ∈ ima_100 p, r ≤ a (n - 1) μ) (h_loc_16502 : ∀ μ ∈ U, c m μ + r ≤ a m μ) :
    sum_100 p n (a + c) (pri_103 m (recursive_weight_bound U)) + pri_101 p (com_125.mat_100 p (c m)) (recursive_weight_bound U) +
        r * prime_profile_value p (recursive_weight_bound U) * (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (sum_filtration_increments S n a L ⊞₂ sum_filtration_increments S n c L') (theta_scalar_extension S n N U m E₁ E₂) := by
  classical
  have h_le_2234 := PrimeMeasures_2.projective_direction_relation.uniformization_of_pair_transform hE hF
  have hL : siegel_uniformization_1 L := siegel_uniformization_1.exists_level_three_translate h_le_2234
  have hL' : siegel_uniformization_1 L' := siegel_uniformization_1.snd h_le_2234
  have hi : Indep L L' := siegel_uniformization_1.alg_100 h_le_2234
  have hβ := PrimeDensity_2.nonnegative_prime_projection_const n r
  have ha' := PrimeDensity_2.nonnegative_rescale_family ha r
  have hb := PrimeMeasures_2.prime_projection_bound (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := PrimeMeasures_2.prime_projection_bound (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ ima_100 p, pri_103 m (recursive_weight_bound U) i μ ≤ pri_103 (m + 1) (recursive_weight_bound U) i μ ∧
      pri_103 (m + 1) (recursive_weight_bound U) (i + 1) μ ≤ pri_103 m (recursive_weight_bound U) i μ := by
    intro i μ _
    simp only [pri_103]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have hA : sum_filtration_increments S n a L = sum_filtration_increments S n (pri_103 n (fun _ : ℝ => r)) L ⊞₂ sum_filtration_increments S n (PrimeDensity_2.rescale_measure_family n r a) L := by
    rw [← add_head_shift S hβ ha' hL]
    exact congrFun (sum_filtration_increments_congr_1 S fun i μ hμ => PrimeDensity_2.prime_component_rescale_decomposition ha hra i μ hμ) L
  have h_loc_8439 : nonnegative_function_family_bound n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have fx := (S.cone_additive_and_bounded hL).2 _ (cone_of_nonnegative_family S hβ (E := L))
  have fx' := (S.cone_additive_and_bounded hL).2 _ (cone_of_nonnegative_family S ha' (E := L))
  have h_loc_887 := (S.cone_additive_and_bounded hL).2 _ (cone_of_nonnegative_family S ha (E := L))
  have exists_map_of_commuting_action := (S.cone_additive_and_bounded hL').2 _ (cone_of_nonnegative_family S h_loc_8439 (E := L'))
  have h_loc_5030 := (S.cone_additive_and_bounded hL').2 _ (cone_of_nonnegative_family S hc (E := L'))
  rw [hA] at h_loc_887
  have h_loc_20502 := (polar_cone_of_indep hi fx.1 fx'.1 h_loc_887.1 fx.2 fx'.2 exists_map_of_commuting_action.2 h_loc_5030.2).2.2
  rw [sum_filtration_increments_zero_1 S hL', box_zero_eq_top, zero_box_add_1] at h_loc_20502
  have hsplit : sum_filtration_increments S n a L ⊞₂ sum_filtration_increments S n c L' = sum_filtration_increments S n (pri_103 n (fun _ : ℝ => r)) L ⊞₂
      (sum_filtration_increments S n (PrimeDensity_2.rescale_measure_family n r a) L ⊞₂ sum_filtration_increments S n c L') := by
    rw [hA, h_loc_20502]
  have height_bound_scaled_monomial := TranscendentalParameter.estimate_add_limit_le_translate (ξ := theta_scalar_extension S n N U m E₁ E₂) (s := exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v)
    (z := sum_filtration_increments S n (pri_103 n (fun _ : ℝ => r)) L) (z' := sum_filtration_increments S n (PrimeDensity_2.rescale_measure_family n r a) L ⊞₂ sum_filtration_increments S n c L')
  have h_loc_11788 := theta_interval_estimate S hW hU hUI hlo h_arg_13891 hm hk hE wed_100 hF (r := fun _ : ℝ => r) measurable_const
    ⟨r, fun _ => le_rfl⟩ (t := r) hr (fun _ _ => le_rfl)
  have hgen := projective_residue_form_bound S hW hU hUI hm hk hE (sum_filtration_increments S n (PrimeDensity_2.rescale_measure_family n r a) L ⊞₂ sum_filtration_increments S n c L')
  have h_le_1119 : 0 < N.card := by omega
  have lie_103 : (0 : ℝ) < N.card := by exact_mod_cast h_le_1119
  have hsum : (N.card : ℝ) * (sum_100 p n (PrimeDensity_2.rescale_measure_family n r a + c) (pri_103 m (recursive_weight_bound U)) +
      ∑ i ∈ Finset.range n, pri_101 p (com_125.mat_100 p (PrimeDensity_2.rescale_measure_family n r a i ⊓ c i))
        (com_125.mat_100 p (pri_103 (m + 1) (recursive_weight_bound U) i - pri_103 m (recursive_weight_bound U) i))) ≤
      ∑ w ∈ N, matrix_family_bilinear_form (sum_filtration_increments S n (PrimeDensity_2.rescale_measure_family n r a) L ⊞₂ sum_filtration_increments S n c L')
        (projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ w) := by
    have h := Finset.card_nsmul_le_sum N (fun w => matrix_family_bilinear_form (sum_filtration_increments S n (PrimeDensity_2.rescale_measure_family n r a) L ⊞₂ sum_filtration_increments S n c L')
        (projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ w)) _
      (fun w _ => one_point_weight_bound S ha' hc hb he hint hE hF w)
    rw [nsmul_eq_mul] at h
    exact h
  have h_loc_18392 := mul_le_mul_of_nonneg_left hsum (inv_pos.mpr lie_103).le
  rw [← mul_assoc, inv_mul_cancel₀ lie_103.ne', one_mul] at h_loc_18392
  have h_loc_10909 := PrimeDensity_2.profile_gap_estimate hW hU hUI ha hc hm hra h_loc_16502
  rw [hsplit]
  linarith [height_bound_scaled_monomial, h_loc_11788, hgen, h_loc_18392, h_loc_10909]


theorem uniform_projective_weight_estimate (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {lo hi : ℝ} (hlo : 0 < lo)
    (h_arg_13891 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    {v : OnePoint (ZMod p)} (wed_100 : v ∉ N) {L L' : characteristic_locus → ZMod (p ^ n)} (hF : projective_direction_relation E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c)
    (hac : ∀ i, ∀ μ ∈ ima_100 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {θ : ℝ≥0} (hθ : θ ≤ 1)
    (h_le_2048 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    sum_100 p n (a + c) (pri_103 m (recursive_weight_bound U)) + pri_101 p (com_125.mat_100 p (c m)) (recursive_weight_bound U) +
        θ * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) * (1 - (2 * n + 2) * (N.card : ℝ)⁻¹) ≤
      TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (sum_filtration_increments S n a L ⊞₂ sum_filtration_increments S n c L') (theta_scalar_extension S n N U m E₁ E₂) := by
  rw [PrimeDensity_2.prime_pairing_decomposition hW hU hUI ha hc hm]
  exact projective_direction_estimate S hW hU hUI hlo h_arg_13891 hm hk hE wed_100 hF ha hc hac hθ h_le_2048


end com_125.Cone.PrimeIntegrals_2
