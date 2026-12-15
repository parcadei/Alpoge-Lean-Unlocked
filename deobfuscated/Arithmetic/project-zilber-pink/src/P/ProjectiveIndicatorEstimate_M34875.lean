module
public import P.ResidueSmulAdd_M02367

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.PrimeMeasureEstimates_2
open com_125.Cone Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone.PrimeMeasures_2

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}


theorem projective_indicator_estimate (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {lo hi : ℝ}
    (hlo : 0 < lo) (h_arg_13891 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    {v : OnePoint (ZMod p)} (wed_100 : v ∉ N) {L L' : characteristic_locus → ZMod (p ^ n)} (hF : projective_direction_relation E₁ E₂ v L L') {t : ℝ≥0}
    (ht : (t : ℝ) ≤ hi) :
    t * prime_profile_value p (recursive_weight_bound U) * (m + 1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (t • sum_filtration_increments S n (pri_103 n (U.indicator 1)) L) (theta_scalar_extension S n N U m E₁ E₂) := by
  classical
  rcases eq_or_ne t 0 with rfl | exc_101
  · simp [TranscendentalParameter.estimate_zero]
  have h_lt_269 : (0 : ℝ) < t := by exact_mod_cast pos_iff_ne_zero.mpr exc_101
  have hhi : 0 < hi := h_lt_269.trans_le ht
  set ξ := theta_scalar_extension S n N U m E₁ E₂ with h_arg_10529
  set ε : ℝ := (N.card : ℝ)⁻¹ with h_arg_3884
  set ℓ := prime_profile_value p (recursive_weight_bound U) with h_arg_12439
  set κ := pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) with h_loc_12486
  have lie_103 : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have hε0 : 0 < ε := inv_pos.mpr lie_103
  have congruent_one_pow : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hgm : Measurable (recursive_weight_bound U) := (measurable_real_toNNReal).indicator hU
  have h_le_472 : ∀ μ, (recursive_weight_bound U μ : ℝ) ≤ hi := fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [recursive_weight_bound, Set.indicator_of_mem hμ, Real.coe_toNNReal']
      exact max_le (h_arg_13891 hμ).2 hhi.le
    · simp [recursive_weight_bound, Set.indicator_of_notMem hμ, hhi.le]
  have hgb : ∃ B : ℝ≥0, ∀ μ, recursive_weight_bound U μ ≤ B := ⟨hi.toNNReal, fun μ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hhi.le]; exact h_le_472 μ⟩
  have h_loc_5630 : measurable_bounded_on_fundamental_interval p (recursive_weight_bound U) := by
    have h := (residue_comparison_of_measurable_bounded (p := p) hgm hgb).1
    rwa [recursive_weight_fixed hUI] at h
  have h_loc_5473 : ∀ μ, lo * (recursive_weight_bound U μ : ℝ) ≤ (recursive_weight_bound U μ : ℝ) * recursive_weight_bound U μ := fun μ => by
    by_cases hμ : μ ∈ U
    · have h1 : (recursive_weight_bound U μ : ℝ) = μ := by
        simp only [recursive_weight_bound, Set.indicator_of_mem hμ, Real.coe_toNNReal']
        exact max_eq_left (hlo.le.trans (h_arg_13891 hμ).1)
      rw [h1]
      exact mul_le_mul_of_nonneg_right (h_arg_13891 hμ).1 (hlo.le.trans (h_arg_13891 hμ).1)
    · simp [recursive_weight_bound, Set.indicator_of_notMem hμ]
  have h_le_8458 : κ ≤ hi * ℓ := by
    rw [h_loc_12486, h_arg_12439]
    unfold pri_101 prime_profile_value
    rw [← integral_const_mul]
    exact integral_mono (den_mul_matrix_eq_one h_loc_5630 h_loc_5630) ((section_lifting_of_interpolation h_loc_5630).const_mul hi) fun μ =>
      mul_le_mul_of_nonneg_right (h_le_472 μ) (NNReal.coe_nonneg _)
  have h_loc_5101 : lo * ℓ ≤ κ := by
    rw [h_loc_12486, h_arg_12439]
    unfold pri_101 prime_profile_value
    rw [← integral_const_mul]
    exact integral_mono ((section_lifting_of_interpolation h_loc_5630).const_mul lo) (den_mul_matrix_eq_one h_loc_5630 h_loc_5630) h_loc_5473
  have h_ne_zero_134 : 0 ≤ ℓ := by
    rw [h_arg_12439]
    unfold prime_profile_value
    exact integral_nonneg fun μ => NNReal.coe_nonneg _
  set θ : ℝ≥0 := t / hi.toNNReal with h_arg_9025
  have h_loc_19977 : (hi.toNNReal : ℝ) = hi := Real.coe_toNNReal _ hhi.le
  have h_le_2273 : (θ : ℝ) = t / hi := by rw [h_arg_9025, NNReal.coe_div, h_loc_19977]
  have h_loc_9489 : (θ : ℝ) * hi = t := by rw [h_le_2273]; field_simp
  have h_le_5931 : θ ≤ 1 := by
    have h : (θ : ℝ) ≤ 1 := by rw [h_le_2273, div_le_one hhi]; exact ht
    exact_mod_cast h
  have h_ne_zero_1249 : (0 : ℝ) ≤ θ := θ.2
  have h_loc_19534 := scale_weight_family_bound hW hU hUI hm congruent_one_pow (n := n)
  obtain ⟨I, hI⟩ := hE.1
  have h_le_2234 := projective_direction_relation.uniformization_of_pair_transform hE hF
  have hL' : siegel_uniformization_1 L' := siegel_uniformization_1.snd h_le_2234
  have h_loc_24996 := common_trace_observable hF
  have h_loc_18941 : com_125.Cone.paired_integrals_eq_diagonal p n (scale_weight_1 U m (N.card : ℝ≥0)⁻¹) = (m + ε) * ℓ := by
    unfold com_125.Cone.paired_integrals_eq_diagonal
    rw [com_125.PrimeProfilePairing.sum_range_step hm _ ℓ (ε * ℓ)]
    · ring
    · intro i
      simp only [scale_weight_1]
      split_ifs with h1 h2
      · rw [recursive_weight_fixed hUI]
      · rw [recursive_weight_smul_fixed hUI, profile_value_smul_recursive, h_arg_3884, h_arg_12439]
        push_cast
        ring
      · rw [local_mean_square_zero]
        unfold prime_profile_value
        simp
  set y' := θ • sum_filtration_increments S n (scale_weight_1 U m (N.card : ℝ≥0)⁻¹) L' with h_arg_1939
  set z := t • sum_filtration_increments S n (pri_103 n (U.indicator 1)) L with h_arg_1171
  have h_loc_3226 : (hi.toNNReal : ℝ) * matrix_family_bilinear_form (witt_lift_matrix_condition W L') y' = t * ((m + ε) * ℓ) := by
    rw [h_arg_1939, matrix_family_bilinear_form_smul_right, filtration_pairing_eq_diagonal_1 S h_loc_19534 hL', h_loc_18941, h_loc_19977, ← h_loc_9489]
    ring
  have h_loc_6445 := scalar_extension_sq S hW hU hUI hm hk hE
  have key : ∀ M : ℕ, 1 ≤ M → θ * isi_100 ξ ^ 2 - t * ((m + ε) * ℓ) - isi_100 y' * isi_100 ξ / √(M : ℝ) ≤
      TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) z ξ := by
    intro M hM
    obtain ⟨Z, J, hIJ, h_loc_8499, h_loc_19782⟩ := finsupp_dual_coordinate_relation (Fin M → ZMod (p ^ n)) I
    have h_loc_20359 := FiniteMeasureModels.depends_on_of_finite_support h_loc_19782
    have hind : Indep (exi_114 E₁ E₂) Z := indep_of_disjoint_supports hI h_loc_20359 hIJ
    have hT : siegel_uniformization_1 (exi_114 (exi_114 E₁ E₂) Z) := uniform_pair_iff.2 ⟨hE, h_loc_8499, hind⟩
    set h_loc_14195 := paired_residue_condition_1 S n N U m E₁ E₂ hi.toNNReal Z with h_arg_1334
    have heq := projective_prime_family_estimate S hW hU hUI hm hk hE hi.toNNReal h_loc_8499 h_loc_19782 hI hIJ (N := N)
    have s0 : θ * isi_100 ξ ^ 2 ≤ TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v)
        (θ • projective_residue_weight S n (interval_weight_sequence U m (N.card : ℝ≥0)⁻¹) (scale_weight_1 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v) h_loc_14195 := by
      set u := projective_residue_weight S n (interval_weight_sequence U m (N.card : ℝ≥0)⁻¹) (scale_weight_1 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v with h_arg_9824
      set Φ' : OnePoint (padic_matrix_set_transform p) → W.M.F := fun w => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂
        (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) w) with h_analytic_55
      have h_loc_11991 : ξ = (N.card : ℝ≥0)⁻¹ • linear_relation_space p (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) Φ' := rfl
      have matrix_comparison_of_local_data : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
      have h2 : 2 ≤ (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)).card := by rw [Finset.card_map]; omega
      have hs : exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v ∉ N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) := by
        rw [Finset.mem_map' ]; exact wed_100
      have h_ne_zero_749 : θ ≠ 0 := by
        intro h0
        have : (θ : ℝ) * hi = 0 := by rw [h0]; simp
        rw [h_loc_9489] at this
        exact exc_101 (by exact_mod_cast this)
      have hle : (N.card : ℝ) ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_div]
        exact le_div_self (by positivity) (by positivity) (by exact_mod_cast h_le_5931)
      have h_loc_13114 : ((N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)).card : ℝ) - 2 ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
        rw [Finset.card_map]; linarith
      have h0 : (N.card : ℝ≥0) / θ ≠ 0 := div_ne_zero matrix_comparison_of_local_data h_ne_zero_749
      have hct := single_depth_scaled_estimate p (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) Φ' h2 hs ((N.card : ℝ≥0) / θ) h_loc_13114 h0 h_loc_14195
      have hlo_133 : finite_point_modification p (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) Φ' (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) =
          (N.card : ℝ≥0) • u := real_place_factor_projective_projection S hW hU hUI hm hk hE v
      have e1 : ((N.card : ℝ≥0) / θ)⁻¹ • ((N.card : ℝ≥0) • u) = θ • u := by
        rw [smul_smul, inv_div, div_mul_cancel₀ _ matrix_comparison_of_local_data]
      rw [hlo_133, e1] at hct
      refine le_trans ?_ hct
      have hb' := prime_projection_bound (n := n) hW hU hUI (j := m + 1) (by omega)
      have lie_bracket_eq_zero_of_ne := prime_projection_bound (n := n) hW hU hUI (j := m) (by omega)
      have hpos : 0 ≤ matrix_family_bilinear_form (theta_scalar_extension S n N U m E₁ E₂) (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (hi.toNNReal • witt_lift_matrix_condition W Z)) := by
        rw [matrix_family_pairing_comm]
        have hg := projective_residue_form_bound S hW hU hUI hm hk hE (hi.toNNReal • witt_lift_matrix_condition W Z)
        refine le_trans ?_ hg
        exact mul_nonneg (inv_pos.mpr lie_103).le
          (Finset.sum_nonneg fun w _ => scaled_residue_pairing_nonneg S h_loc_8499.1 _ hb' lie_bracket_eq_zero_of_ne hE w)
      have height_bound_scaled_monomial := pairing_box_add_of_opposite (theta_scalar_extension S n N U m E₁ E₂) (theta_scalar_extension S n N U m E₁ E₂)
        (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (hi.toNNReal • witt_lift_matrix_condition W Z))
      rw [pairing_self_eq_norm_sq, ← heq] at height_bound_scaled_monomial
      have hei_109 : isi_100 ξ ^ 2 ≤ matrix_family_bilinear_form ξ h_loc_14195 := by
        have h := height_bound_scaled_monomial
        linarith
      have hip : matrix_family_bilinear_form (linear_relation_space p (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) Φ') h_loc_14195 = N.card * matrix_family_bilinear_form ξ h_loc_14195 := by
        rw [h_loc_11991, bilinear_form_smul_left]
        push_cast
        field_simp
      rw [hip]
      have h_loc_24589 : (0 : ℝ) < θ := by exact_mod_cast pos_iff_ne_zero.mpr h_ne_zero_749
      have hd : (((N.card : ℝ≥0) / θ : ℝ≥0) : ℝ) = (N.card : ℝ) / (θ : ℝ) := by
        rw [NNReal.coe_div]
        norm_cast
      rw [hd, show (N.card : ℝ) * matrix_family_bilinear_form ξ h_loc_14195 / ((N.card : ℝ) / (θ : ℝ)) = θ * matrix_family_bilinear_form ξ h_loc_14195 by
        field_simp]
      exact mul_le_mul_of_nonneg_left hei_109 h_loc_24589.le
    have s1 := theta_projective_comparison S hW hU hUI h_arg_13891 hm hk hE hF h_loc_9489 hT.1
      (fun ω ω' h => h_loc_24996.1 ω ω' (congrArg Prod.fst h)) (fun ω ω' h => h_loc_24996.2 ω ω' (congrArg Prod.fst h)) h_loc_14195
      (uniform_trace_extension S hW hU hUI hm hE hi.toNNReal hT)
    have s2 := projective_card_bound S hW hU hUI hlo h_arg_13891 hm hk hE hF t θ hM h_loc_8499 h_loc_19782 hI hIJ
    have mul_vec_eq_zero_of_det_ne_zero := theta_comparison_off_finset S hW hU hUI hm hk hE wed_100 hF hi.toNNReal t h_loc_8499 h_loc_19782 hI hIJ
    have hdist : dist h_loc_14195 (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (hi.toNNReal • witt_lift_matrix_condition W Z)) ≤ isi_100 ξ := by
      rw [h_arg_1334, heq]
      have h := MetricCone.dist_translate_scaled_sum ξ (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (hi.toNNReal • witt_lift_matrix_condition W Z)) 0 (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (hi.toNNReal • witt_lift_matrix_condition W Z))
      rw [zero_box_add_1, dist_self, add_zero] at h
      exact h.trans (le_of_eq rfl)
    have hsq : (0 : ℝ) < √(M : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hM)
    have hd : isi_100 y' * dist h_loc_14195 (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (hi.toNNReal • witt_lift_matrix_condition W Z)) / √(M : ℝ) ≤ isi_100 y' * isi_100 ξ / √(M : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdist (matrix_norm_nonneg _)) hsq.le
    rw [← h_loc_3226]
    linarith
  have hA : θ * isi_100 ξ ^ 2 - t * ((m + ε) * ℓ) ≤ TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) z ξ := by
    have analytic_geometry : 0 ≤ isi_100 y' * isi_100 ξ := mul_nonneg (matrix_norm_nonneg _) (matrix_norm_nonneg _)
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨M, hM⟩ := exists_nat_gt ((isi_100 y' * isi_100 ξ / δ) ^ 2)
    have h := key (M + 1) (by omega)
    have hsq : isi_100 y' * isi_100 ξ / δ < √(((M + 1 : ℕ)) : ℝ) := by
      rw [Real.lt_sqrt (div_nonneg analytic_geometry hδ.le)]
      push_cast
      linarith
    have hs0 : 0 < √(((M + 1 : ℕ)) : ℝ) := lt_of_le_of_lt (div_nonneg analytic_geometry hδ.le) hsq
    have h_loc_18716 : isi_100 y' * isi_100 ξ / √(((M + 1 : ℕ)) : ℝ) ≤ δ := by
      rw [div_le_iff₀ hs0]
      rw [div_lt_iff₀ hδ] at hsq
      linarith
    linarith
  refine le_trans ?_ hA
  have hn2 : isi_100 ξ ^ 2 = (2 * m + 1 - 2 * ε + 2 * ε ^ 2) * κ := h_loc_6445
  rw [hn2]
  have h_loc_11567 : (t : ℝ) * (lo / hi) * ℓ ≤ θ * κ := by
    have h := mul_le_mul_of_nonneg_left h_loc_5101 h_ne_zero_1249
    have e : (θ : ℝ) * (lo * ℓ) = t * (lo / hi) * ℓ := by
      rw [h_le_2273]; field_simp
    linarith
  have h_loc_24448 : (θ : ℝ) * κ ≤ t * ℓ := by
    have h := mul_le_mul_of_nonneg_left h_le_8458 h_ne_zero_1249
    have e : (θ : ℝ) * (hi * ℓ) = t * ℓ := by
      rw [← h_loc_9489]; ring
    linarith
  have h_loc_8506 : 0 ≤ κ := (mul_nonneg hlo.le h_ne_zero_134).trans h_loc_5101
  have f1 : 0 ≤ (2 * (m : ℝ) + 1) * (θ * κ - t * (lo / hi) * ℓ) :=
    mul_nonneg (by positivity) (by linarith)
  have f2 : 0 ≤ ε * (t * ℓ - θ * κ) := mul_nonneg hε0.le (by linarith)
  have map_ring_bifiltration_exp_mul_exp : 0 ≤ ε ^ 2 * (θ * κ) := mul_nonneg (sq_nonneg _) (mul_nonneg h_ne_zero_1249 h_loc_8506)
  nlinarith [f1, f2, map_ring_bifiltration_exp_mul_exp]

end com_125.PrimeMeasureEstimates_2
