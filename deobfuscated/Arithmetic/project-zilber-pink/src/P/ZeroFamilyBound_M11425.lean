module
public import P.UniformizationOfPairTransform_M93284
public import P.DenMulMatrixEqOne_M29024
public import P.ProjectiveIndicatorEstimate_M34875

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone.PrimeMeasures_2 com_125.PrimeMeasureEstimates_2

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

private theorem zero_family_bound : nonnegative_function_family_bound n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

omit [W.IsDense] in
private theorem profile_pairing_mono_lower {f x y : ℝ → ℝ≥0} (θ : ℝ≥0) (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hx : Measurable x) (hxb : ∃ B : ℝ≥0, ∀ μ, x μ ≤ B) (hy : Measurable y) (hyb : ∃ B : ℝ≥0, ∀ μ, y μ ≤ B)
    (hle : ∀ μ, θ * x μ ≤ f μ) :
    pri_101 p (com_125.mat_100 p (f - θ • x)) (com_125.mat_100 p y) + θ * pri_101 p (com_125.mat_100 p x) (com_125.mat_100 p y) =
      pri_101 p (com_125.mat_100 p f) (com_125.mat_100 p y) := by
  have hd : Measurable (f - θ • x) := hf.sub (hx.const_smul θ)
  have hdb : ∃ B : ℝ≥0, ∀ μ, (f - θ • x) μ ≤ B := by
    obtain ⟨B, hB⟩ := hfb
    exact ⟨B, fun μ => tsub_le_self.trans (hB μ)⟩
  have ist_101 := den_mul_matrix_eq_one (p := p) (residue_comparison_of_measurable_bounded (p := p) hd hdb).1 (residue_comparison_of_measurable_bounded (p := p) hy hyb).1
  have ite_101 := den_mul_matrix_eq_one (p := p) (residue_comparison_of_measurable_bounded (p := p) hx hxb).1 (residue_comparison_of_measurable_bounded (p := p) hy hyb).1
  unfold pri_101
  rw [← integral_const_mul, ← integral_add ist_101 (ite_101.const_mul _)]
  congr 1
  funext μ
  by_cases hμ : μ ∈ ima_100 p
  · simp only [com_125.mat_100, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [NNReal.coe_sub (hle μ)]
    push_cast
    ring
  · simp [com_125.mat_100, Set.indicator_of_notMem hμ]

omit [W.IsDense] in
private theorem indicator_pairing_self {U : Set ℝ} (hUI : U ⊆ ima_100 p) :
    pri_101 p (com_125.mat_100 p (U.indicator 1)) (com_125.mat_100 p (recursive_weight_bound U)) = prime_profile_value p (recursive_weight_bound U) := by
  unfold pri_101 prime_profile_value
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ U
  · simp [com_125.mat_100, recursive_weight_bound, Set.indicator_of_mem (hUI hμ), Set.indicator_of_mem hμ]
  · simp [com_125.mat_100, recursive_weight_bound, Set.indicator_of_notMem hμ]


theorem prime_indicator_pair_bound (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {lo hi : ℝ} (hlo : 0 < lo)
    (h_arg_13891 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    {v : OnePoint (ZMod p)} (wed_100 : v ∉ N) {L L' : characteristic_locus → ZMod (p ^ n)} (hF : projective_direction_relation E₁ E₂ v L L') {r : ℝ → ℝ≥0} (hr : Measurable r) (computability_principle_3 : ∃ B : ℝ≥0, ∀ μ, r μ ≤ B) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ hi) (trace_bound_of_entry_bounds : ∀ μ ∈ U, t ≤ r μ) :
    m * pri_101 p (com_125.mat_100 p r) (recursive_weight_bound U) + t * prime_profile_value p (recursive_weight_bound U) * (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (sum_filtration_increments S n (pri_103 n r) L) (theta_scalar_extension S n N U m E₁ E₂) := by
  classical
  have h_le_2234 := projective_direction_relation.uniformization_of_pair_transform hE hF
  have hL : siegel_uniformization_1 L := siegel_uniformization_1.exists_level_three_translate h_le_2234
  have hL' : siegel_uniformization_1 L' := siegel_uniformization_1.snd h_le_2234
  have hgm : Measurable (recursive_weight_bound U) := (measurable_real_toNNReal).indicator hU
  have hgb : ∃ B : ℝ≥0, ∀ μ, recursive_weight_bound U μ ≤ B := ⟨hi.toNNReal, fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [recursive_weight_bound, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (h_arg_13891 hμ).2
    · simp [recursive_weight_bound, Set.indicator_of_notMem hμ]⟩
  have h_loc_10182 : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := measurable_const.indicator hU
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ => by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have hle : ∀ μ, t * U.indicator (1 : ℝ → ℝ≥0) μ ≤ r μ := fun μ => by
    by_cases hμ : μ ∈ U
    · simpa [hμ] using trace_bound_of_entry_bounds μ hμ
    · simp [hμ]
  set d : ℝ → ℝ≥0 := r - t • U.indicator 1 with h_arg_3825
  have hdm : Measurable d := hr.sub (h_loc_10182.const_smul t)
  have hdb : ∃ B : ℝ≥0, ∀ μ, d μ ≤ B := by
    obtain ⟨B, hB⟩ := computability_principle_3
    exact ⟨B, fun μ => tsub_le_self.trans (hB μ)⟩
  have hx := prime_projection_bounded (n := n) h_loc_10182 h1b
  have hxt : nonnegative_function_family_bound n (t • pri_103 n (U.indicator (1 : ℝ → ℝ≥0))) := by
    obtain ⟨hm', ⟨B, hB⟩, hd', hz⟩ := hx
    refine ⟨fun i => (hm' i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hd' i μ) zero_le
    · simp [hz i hi]
  have hd := prime_projection_bounded (n := n) hdm hdb
  have hsplit : pri_103 n r = t • pri_103 n (U.indicator 1) + pri_103 n d := by
    funext i μ
    simp only [pri_103, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · simp only [h_arg_3825, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [add_tsub_cancel_of_le (hle μ)]
    · simp
  have hb := prime_projection_bound (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := prime_projection_bound (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ ima_100 p, pri_103 m (recursive_weight_bound U) i μ ≤ pri_103 (m + 1) (recursive_weight_bound U) i μ ∧
      pri_103 (m + 1) (recursive_weight_bound U) (i + 1) μ ≤ pri_103 m (recursive_weight_bound U) i μ := by
    intro i μ _
    simp only [pri_103]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have h_mem_588 : ∀ w, (m : ℝ) * (pri_101 p (com_125.mat_100 p r) (recursive_weight_bound U) - t * prime_profile_value p (recursive_weight_bound U)) ≤
      matrix_family_bilinear_form (sum_filtration_increments S n (pri_103 n d) L)
        (projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ w) := by
    intro w
    have h := one_point_weight_bound S hd zero_family_bound hb he hint hE hF w
    rw [sum_filtration_increments_zero_1 S hL', box_zero_eq_top, add_zero] at h
    have hz : ∀ i ∈ Finset.range n, pri_101 p (com_125.mat_100 p (pri_103 n d i ⊓ (0 : ℕ → ℝ → ℝ≥0) i))
        (com_125.mat_100 p (pri_103 (m + 1) (recursive_weight_bound U) i - pri_103 m (recursive_weight_bound U) i)) = 0 := by
      intro i _
      have h0 : pri_103 n d i ⊓ (0 : ℕ → ℝ → ℝ≥0) i = 0 := by
        funext μ
        simp
      rw [h0, local_mean_square_zero, prime_profile_pairing_comm_1, prime_profile_pairing_zero_1]
    rw [Finset.sum_eq_zero hz, add_zero] at h
    refine le_trans (le_of_eq ?_) h
    have hsub := profile_pairing_mono_lower (p := p) t hr computability_principle_3 h_loc_10182 h1b hgm hgb hle
    rw [indicator_pairing_self hUI, recursive_weight_fixed hUI] at hsub
    unfold sum_100
    have hs : ∀ i ∈ Finset.range n, pri_101 p (com_125.mat_100 p (pri_103 n d i)) (com_125.mat_100 p (pri_103 m (recursive_weight_bound U) i)) =
        if i < m then pri_101 p (com_125.mat_100 p d) (recursive_weight_bound U) else 0 := by
      intro i hi
      have combine_arithmetic_bounds : i < n := Finset.mem_range.1 hi
      simp only [pri_103, combine_arithmetic_bounds, ite_true]
      split_ifs
      · rw [recursive_weight_fixed hUI]
      · rw [local_mean_square_zero, prime_profile_pairing_zero_1]
    rw [Finset.sum_congr rfl hs, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hf : (Finset.range n).filter (fun i => i < m) = Finset.range m := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf, Finset.card_range, h_arg_3825]
    rw [← hsub]
    ring
  set ξ := theta_scalar_extension S n N U m E₁ E₂ with h_arg_10529
  have h_le_1119 : 0 < N.card := by omega
  have lie_103 : (0 : ℝ) < N.card := by exact_mod_cast h_le_1119
  have hsum : (N.card : ℝ) * ((m : ℝ) * (pri_101 p (com_125.mat_100 p r) (recursive_weight_bound U) - t * prime_profile_value p (recursive_weight_bound U))) ≤
      ∑ w ∈ N, matrix_family_bilinear_form (sum_filtration_increments S n (pri_103 n d) L)
        (projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ w) := by
    have h := Finset.card_nsmul_le_sum N (fun w => matrix_family_bilinear_form (sum_filtration_increments S n (pri_103 n d) L)
        (projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ w)) _ (fun w _ => h_mem_588 w)
    simpa [nsmul_eq_mul] using h
  have hgen := projective_residue_form_bound S hW hU hUI hm hk hE (sum_filtration_increments S n (pri_103 n d) L)
  have h_loc_18392 : (m : ℝ) * (pri_101 p (com_125.mat_100 p r) (recursive_weight_bound U) - t * prime_profile_value p (recursive_weight_bound U)) ≤
      matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (sum_filtration_increments S n (pri_103 n d) L)) ξ := by
    have h2 : (N.card : ℝ)⁻¹ * ((N.card : ℝ) * ((m : ℝ) * (pri_101 p (com_125.mat_100 p r) (recursive_weight_bound U) - t * prime_profile_value p (recursive_weight_bound U)))) ≤
        (N.card : ℝ)⁻¹ * ∑ w ∈ N, matrix_family_bilinear_form (sum_filtration_increments S n (pri_103 n d) L)
          (projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ w) :=
      mul_le_mul_of_nonneg_left hsum (inv_pos.mpr lie_103).le
    rw [← mul_assoc, inv_mul_cancel₀ lie_103.ne', one_mul] at h2
    exact h2.trans hgen
  have h_loc_9143 := com_125.PrimeMeasureEstimates_2.projective_indicator_estimate S hW hU hUI hlo h_arg_13891 hm hk hE wed_100 hF ht
  have height_bound_scaled_monomial := TranscendentalParameter.estimate_add_limit_le_translate ξ (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (t • sum_filtration_increments S n (pri_103 n (U.indicator 1)) L)
    (sum_filtration_increments S n (pri_103 n d) L)
  rw [hsplit, add_head_shift S hxt hd hL, sum_filtration_increments_smul S hx t hL]
  nlinarith [height_bound_scaled_monomial, h_loc_18392, h_loc_9143]

end com_125.Cone
