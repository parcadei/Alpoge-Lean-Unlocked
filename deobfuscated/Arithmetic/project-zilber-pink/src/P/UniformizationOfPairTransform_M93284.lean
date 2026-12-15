module
public import P.ProjectiveResidueFormBound_M04298
public import P.ObservableWeightNonneg_M94598
public import P.SumFiltrationIncrementsCongr_M91076
public import P.UniformizationOfBasisImages_M73033
public import P.EventuallyNormSubFderivLeSecondVariabl_M49789
public import P.FinitePolynomialSystemEstimate_M25480
public import P.WeightLeOfValuationLe_M06871

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.PrimeMeasures_2
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} {a c : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

omit [W.IsDense] in
theorem projective_direction_relation.uniformization_of_pair_transform {v : OnePoint (ZMod p)} {L L' : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (hF : projective_direction_relation E₁ E₂ v L L') : siegel_uniformization_1 (exi_114 L L') := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  refine siegel_uniformization_1.siegel_uniformization_of_ker_eq hE fun ω ω' => ?_
  constructor
  · intro h
    simp only [exi_114, Prod.mk.injEq] at h ⊢
    simp [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two, h.1, h.2]
  · intro h
    simp only [exi_114, polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two, Prod.mk.injEq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] at h ⊢
    have hx : g.mulVec ![E₁ ω, E₂ ω] = g.mulVec ![E₁ ω', E₂ ω'] := by
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h.1, h.2]
    have h2 := congrArg (fun x => g⁻¹.mulVec x) hx
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul g hg, Matrix.one_mulVec] at h2
    exact ⟨by simpa using congrFun h2 0, by simpa using congrFun h2 1⟩

theorem scaled_projective_weight_bound (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {v : OnePoint (ZMod p)} (wed_100 : v ∉ N) (θ : ℝ≥0) (hθ : θ ≤ 1) :
    θ * isi_100 (theta_scalar_extension S n N U m E₁ E₂) ^ 2 ≤
      TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v)
        (θ • projective_residue_weight S n (interval_weight_sequence U m (N.card : ℝ≥0)⁻¹) (scale_weight_1 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v)
        (theta_scalar_extension S n N U m E₁ E₂) := by
  classical
  rcases eq_or_ne θ 0 with rfl | h_ne_zero_1249
  · simp [TranscendentalParameter.estimate_zero]
  set u := projective_residue_weight S n (interval_weight_sequence U m (N.card : ℝ≥0)⁻¹) (scale_weight_1 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v with h_arg_9824
  set Φ' : OnePoint (padic_matrix_set_transform p) → W.M.F := fun w => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂
    (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) w) with h_analytic_55
  set H := linear_relation_space p (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) Φ' with h_arg_11003
  have hξ : theta_scalar_extension S n N U m E₁ E₂ = (N.card : ℝ≥0)⁻¹ • H := rfl
  have matrix_comparison_of_local_data : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  have h2 : 2 ≤ (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)).card := by rw [Finset.card_map]; omega
  have hs : exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v ∉ N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) := by
    rw [Finset.mem_map' ]; exact wed_100
  have hle : (N.card : ℝ) ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_div]
    exact le_div_self (by positivity) (by positivity) (by exact_mod_cast hθ)
  have h_loc_11991 : ((N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)).card : ℝ) - 2 ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
    rw [Finset.card_map]; linarith
  have h0 : (N.card : ℝ≥0) / θ ≠ 0 := div_ne_zero matrix_comparison_of_local_data h_ne_zero_1249
  have hct := single_depth_scaled_estimate p (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) Φ' h2 hs ((N.card : ℝ≥0) / θ) h_loc_11991 h0
    (theta_scalar_extension S n N U m E₁ E₂)
  have hlo_133 : finite_point_modification p (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) Φ' (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) =
      (N.card : ℝ≥0) • u := real_place_factor_projective_projection S hW hU hUI hm hk hE v
  have e1 : ((N.card : ℝ≥0) / θ)⁻¹ • ((N.card : ℝ≥0) • u) = θ • u := by
    rw [smul_smul, inv_div, div_mul_cancel₀ _ matrix_comparison_of_local_data]
  rw [hlo_133, e1] at hct
  refine le_trans (le_of_eq ?_) hct
  rw [hξ, matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq, gauss_valuation_smul]
  have h_le_3296 : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have h_le_2273 : (0 : ℝ) < θ := by exact_mod_cast pos_iff_ne_zero.mpr h_ne_zero_1249
  push_cast
  field_simp
  ring

theorem dist_projective_interval_weight_le (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (projective_residue_weight S n (interval_weight_sequence U m (N.card : ℝ≥0)⁻¹) (scale_weight_1 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v)
        (projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v) ≤
      2 * (N.card : ℝ)⁻¹ * √(pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)) := by
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hb := prime_projection_bound (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := prime_projection_bound (n := n) hW hU hUI (j := m) (by omega)
  have h_monic_25 := interval_weight_sequence_bound_1 hW hU hUI hm (N.card : ℝ≥0)⁻¹
  have h_loc_19534 := scale_weight_family_bound hW hU hUI hm hε
  have hl := (uniformization_projective_transform (p := p) hE v).1
  have h1 : siegel_uniformization_1 (projective_linear_combination E₁ E₂ v) := siegel_uniformization_1.exists_level_three_translate hl
  have h2 : siegel_uniformization_1 (projective_cases E₁ E₂ v) := siegel_uniformization_1.snd hl
  have h_loc_8506 : 0 ≤ pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := integral_nonneg fun μ => by positivity
  have hε0 : (0 : ℝ) ≤ ((N.card : ℝ≥0)⁻¹ : ℝ≥0) := NNReal.coe_nonneg _
  have key : ∀ {x y : W.M.F}, dist x y ^ 2 = (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) →
      dist x y ≤ (N.card : ℝ)⁻¹ * √(pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)) := by
    intro x y h
    rw [← Real.sqrt_sq dist_nonneg, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε0]
    push_cast
    exact le_rfl
  unfold projective_residue_weight scaled_pair_sum
  refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
  have d1 := key (by rw [dist_sq_filtration_sums S h_monic_25 hb h1, interval_weight_comparison hUI hm hε])
  have d2 := key (by rw [dist_sq_filtration_sums S h_loc_19534 he h2, scale_weight_comparison hUI hm])
  linarith


theorem interlaced_weight_estimate (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : characteristic_locus → ZMod (p ^ n)} (hF : projective_direction_relation E₁ E₂ v L L')
    (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (hac : ∀ i, ∀ μ ∈ ima_100 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hθ : θ ≤ 1) (h_le_2048 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    sum_filtration_increments S n a L ⊞₂ sum_filtration_increments S n c L' =
      θ • projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v ⊞₂
        (sum_filtration_increments S n (fun i μ => a i μ - θ * pri_103 (m + 1) (recursive_weight_bound U) i μ) L ⊞₂
          sum_filtration_increments S n (fun i μ => c i μ - θ * pri_103 m (recursive_weight_bound U) i μ) L') := by
  classical
  have h_le_2234 := projective_direction_relation.uniformization_of_pair_transform hE hF
  have hL : siegel_uniformization_1 L := siegel_uniformization_1.exists_level_three_translate h_le_2234
  have hL' : siegel_uniformization_1 L' := siegel_uniformization_1.snd h_le_2234
  have hi : Indep L L' := siegel_uniformization_1.alg_100 h_le_2234
  have hb := prime_projection_bound (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := prime_projection_bound (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ ima_100 p, pri_103 m (recursive_weight_bound U) i μ ≤ pri_103 (m + 1) (recursive_weight_bound U) i μ ∧
      pri_103 (m + 1) (recursive_weight_bound U) (i + 1) μ ≤ pri_103 m (recursive_weight_bound U) i μ := by
    intro i μ _
    simp only [pri_103]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have ha' := interlaced_upper_weight_estimate hW hU hUI hm ha hac h_le_2048
  have hc' := interlaced_lower_weight_estimate hW hU hUI hm hc hac h_le_2048
  have eval2_smul_of_is_homogeneous : ∀ {j : ℕ}, nonnegative_function_family_bound n (pri_103 j (recursive_weight_bound U)) → nonnegative_function_family_bound n (θ • pri_103 j (recursive_weight_bound U)) := by
    intro j h
    obtain ⟨B, hB⟩ := h.2.1
    refine ⟨fun i => (h.1 i).const_smul θ, ⟨θ * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
    · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (h.2.2.1 i μ) zero_le
    · rw [Pi.smul_apply, h.2.2.2 i hi, _root_.smul_zero]
  have h_ne_zero_1175 := eval2_smul_of_is_homogeneous hb
  have h_loc_2184 := eval2_smul_of_is_homogeneous he
  have hanti : ∀ μ, Antitone fun k => a k μ := fun μ => antitone_nat_of_succ_le fun k => ha.2.2.1 k μ
  have hA : sum_filtration_increments S n a L = sum_filtration_increments S n (θ • pri_103 (m + 1) (recursive_weight_bound U)) L ⊞₂
      sum_filtration_increments S n (fun i μ => a i μ - θ * pri_103 (m + 1) (recursive_weight_bound U) i μ) L := by
    rw [← add_head_shift S h_ne_zero_1175 ha' hL]
    refine congrFun (sum_filtration_increments_congr_1 S fun i μ hμ => ?_) L
    show a i μ = θ * pri_103 (m + 1) (recursive_weight_bound U) i μ + (a i μ - θ * pri_103 (m + 1) (recursive_weight_bound U) i μ)
    rw [add_tsub_cancel_of_le]
    simp only [pri_103]
    split_ifs with h
    · by_cases hμU : μ ∈ U
      · rw [show recursive_weight_bound U μ = μ.toNNReal from Set.indicator_of_mem hμU _]
        exact (h_le_2048 μ hμU).trans (tsub_le_self.trans (hanti μ (by omega : i ≤ m)))
      · rw [show recursive_weight_bound U μ = 0 from Set.indicator_of_notMem hμU _, mul_zero]; exact zero_le
    · rw [Pi.zero_apply, mul_zero]; exact zero_le
  have hC : sum_filtration_increments S n c L' = sum_filtration_increments S n (θ • pri_103 m (recursive_weight_bound U)) L' ⊞₂
      sum_filtration_increments S n (fun i μ => c i μ - θ * pri_103 m (recursive_weight_bound U) i μ) L' := by
    rw [← add_head_shift S h_loc_2184 hc' hL']
    refine congrFun (sum_filtration_increments_congr_1 S fun i μ hμ => ?_) L'
    show c i μ = θ * pri_103 m (recursive_weight_bound U) i μ + (c i μ - θ * pri_103 m (recursive_weight_bound U) i μ)
    rw [add_tsub_cancel_of_le]
    simp only [pri_103]
    split_ifs with h
    · by_cases hμU : μ ∈ U
      · rw [show recursive_weight_bound U μ = μ.toNNReal from Set.indicator_of_mem hμU _]
        exact (h_le_2048 μ hμU).trans (tsub_le_self.trans ((hanti μ (by omega : i + 1 ≤ m)).trans (hac i μ hμ).2))
      · rw [show recursive_weight_bound U μ = 0 from Set.indicator_of_notMem hμU _, mul_zero]; exact zero_le
    · rw [Pi.zero_apply, mul_zero]; exact zero_le
  have fx := (S.cone_additive_and_bounded hL).2 _ (cone_of_nonnegative_family S h_ne_zero_1175 (E := L))
  have fx' := (S.cone_additive_and_bounded hL).2 _ (cone_of_nonnegative_family S ha' (E := L))
  have h_loc_887 := (S.cone_additive_and_bounded hL).2 _ (cone_of_nonnegative_family S ha (E := L))
  have exists_map_of_commuting_action := (S.cone_additive_and_bounded hL').2 _ (cone_of_nonnegative_family S h_loc_2184 (E := L'))
  have h_loc_5030 := (S.cone_additive_and_bounded hL').2 _ (cone_of_nonnegative_family S hc' (E := L'))
  rw [uniformized_line_comparison S hb he hint hE hF, smul_metric_cone_box, ← sum_filtration_increments_smul S hb θ hL, ← sum_filtration_increments_smul S he θ hL', hA, hC]
  rw [hA] at h_loc_887
  exact (polar_cone_of_indep hi fx.1 fx'.1 h_loc_887.1 fx.2 fx'.2 exists_map_of_commuting_action.2 h_loc_5030.2).2.2.symm

theorem projective_direction_relation_comparison (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : characteristic_locus → ZMod (p ^ n)} (hF : projective_direction_relation E₁ E₂ v L L')
    (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (hac : ∀ i, ∀ μ ∈ ima_100 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hθ : θ ≤ 1) (h_le_2048 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) {w : OnePoint (ZMod p)} (hw : w ≠ v) :
    sum_100 p n a (pri_103 m (recursive_weight_bound U)) + sum_100 p n c (pri_103 (m + 1) (recursive_weight_bound U)) - 2 * θ * m * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) ≤
      matrix_family_bilinear_form (sum_filtration_increments S n (fun i μ => a i μ - θ * pri_103 (m + 1) (recursive_weight_bound U) i μ) L ⊞₂
               sum_filtration_increments S n (fun i μ => c i μ - θ * pri_103 m (recursive_weight_bound U) i μ) L')
        (projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ w) := by
  classical
  have hb := prime_projection_bound (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := prime_projection_bound (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ ima_100 p, pri_103 m (recursive_weight_bound U) i μ ≤ pri_103 (m + 1) (recursive_weight_bound U) i μ ∧
      pri_103 (m + 1) (recursive_weight_bound U) (i + 1) μ ≤ pri_103 m (recursive_weight_bound U) i μ := by
    intro i μ _
    simp only [pri_103]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have ha' := interlaced_upper_weight_estimate hW hU hUI hm ha hac h_le_2048
  have hc' := interlaced_lower_weight_estimate hW hU hUI hm hc hac h_le_2048
  refine le_trans (le_of_eq ?_) (one_point_weight_bound S ha' hc' hb he hint hE hF w)
  have h_loc_10909 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.range n) => interlaced_profile_estimate_2 hW hU hUI hm ha hc hac h_le_2048 i
  have hs : ∑ i ∈ Finset.range n, (if i < m then 2 * (θ : ℝ) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) else 0) =
      2 * θ * m * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.range n).filter (fun i => i < m) = Finset.range m := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]; ring
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs] at h_loc_10909
  unfold sum_100
  exact h_loc_10909.symm

end com_125.Cone.PrimeMeasures_2
