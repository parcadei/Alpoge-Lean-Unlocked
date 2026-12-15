module
public import P.RealPlaceFactorProjectiveProjection_M41135
public import P.ProjectiveLineMapCondition_M33943
public import P.AggregateProfileBound_M90746
public import P.RecursiveWeightEstimate_M04439
public import P.MatrixFamilyPairingComm_M50574
public import P.PrimeProfilePairingComm_M79343
public import P.PairingRecursiveCongrLeft_M88540

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.PrimeWeights_5

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

theorem theta_scalar_extension_condition (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) : (theta_scalar_extension S n N U m E₁ E₂).transcendental_parameter_condition := by
  unfold theta_scalar_extension projective_scalar_extension
  exact (transcendental_submodule_condition p _ _).fin.smul _

theorem finite_fibre_representative_estimate (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (s : OnePoint (ZMod p)) :
    (theta_scalar_extension S n N U m E₁ E₂).exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) =
      projective_residue_weight S n (interval_weight_sequence U m (N.card : ℝ≥0)⁻¹) (scale_weight_1 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s := by
  have matrix_comparison_of_local_data : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  unfold theta_scalar_extension
  rw [TranscendentalParameter.polynomial_criterion_smul, projective_family_fiber, real_place_factor_projective_projection S hW hU hUI hm hk hE s, smul_smul, inv_mul_cancel₀ matrix_comparison_of_local_data, one_smul]

theorem scalar_extension_sq (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) :
    isi_100 (theta_scalar_extension S n N U m E₁ E₂) ^ 2 = (2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := by
  rw [← TranscendentalParameter.integrality_invariant_under_modification_1 _ (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((0 : ZMod p) : OnePoint (ZMod p))), finite_fibre_representative_estimate S hW hU hUI hm hk hE,
    PrimeMeasure_13.single_depth_weight_pairing S hU hUI hm hk hE]

theorem projective_residue_form_bound (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (r : W.M.F) :
    (N.card : ℝ)⁻¹ * ∑ w ∈ N, matrix_family_bilinear_form r (projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ w) ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ r) (theta_scalar_extension S n N U m E₁ E₂) := by
  unfold theta_scalar_extension
  rw [matrix_family_bilinear_form_smul_right]
  have h := sum_bilinear_le_extension N (fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v) r
  have h' : ∑ w ∈ N, matrix_family_bilinear_form r (projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ w) =
      ∑ w ∈ N, matrix_family_bilinear_form (projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ w) r :=
    Finset.sum_congr rfl fun w _ => matrix_family_pairing_comm _ _
  rw [h']
  push_cast
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem prime_pairing_contraction (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) : (theta_scalar_extension S n N U m E₁ E₂).coefficient_bound_of_algebraic_independence ≤ (1 - 2 * (N.card : ℝ)⁻¹) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := by
  have hK : (N.card : ℝ) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  have hε : 0 ≤ (N.card : ℝ)⁻¹ := by positivity
  have con_105 := PrimeMeasure_13.representative_depth_estimate S (N := N) (U := U) (m := m) (E₁ := E₁) (E₂ := E₂)
  have hn := PrimeMeasure_13.projected_weight_pairing S hW hU hUI hm hk hE
  have eval2_smul_of_is_homogeneous : (theta_scalar_extension S n N U m E₁ E₂).coefficient_bound_of_algebraic_independence = (N.card : ℝ)⁻¹ * (projective_scalar_extension N (fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v)).coefficient_bound_of_algebraic_independence := by
    simp [theta_scalar_extension, TranscendentalParameter.coefficient_bound_of_algebraic_independence, TranscendentalParameter.differential_operator_smul, ENNReal.toReal_mul]
  have hc : ∑ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) ((fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v) v) (projective_scalar_extension N (fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v)) ≤
      ∑ _v ∈ N, (N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)) :=
    Finset.sum_le_sum fun v _ => PrimeMeasure_13.recursive_depth_estimate S hW hU hUI hm hk hE v
  rw [Finset.sum_const, nsmul_eq_mul] at hc
  rw [eval2_smul_of_is_homogeneous, con_105, hn]
  calc (N.card : ℝ)⁻¹ * (∑ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) ((fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v) v) (projective_scalar_extension N (fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v)) -
        (N.card : ℝ) ^ 2 * ((2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)))
      ≤ (N.card : ℝ)⁻¹ * ((N.card : ℝ) * ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))) -
        (N.card : ℝ) ^ 2 * ((2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))) := by
        gcongr
    _ = (1 - 2 * (N.card : ℝ)⁻¹) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := by
        field_simp
        ring

theorem projective_weight_sum_bound (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (θ : OnePoint (ZMod p) → ℝ≥0) (hθ : ∀ v ∈ N, θ v ≤ 1) :
    (∑ v ∈ N, (θ v : ℝ)) * (2 * m + 1 - (N.card : ℝ)⁻¹) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) - (1 - 2 * (N.card : ℝ)⁻¹) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) ≤
      ∑ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (θ v • projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v) (theta_scalar_extension S n N U m E₁ E₂) - (theta_scalar_extension S n N U m E₁ E₂).coefficient_bound_of_algebraic_independence := by
  have hK : (N.card : ℝ) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  have hε : 0 ≤ (N.card : ℝ)⁻¹ := by positivity
  have con_105 := PrimeMeasure_13.representative_depth_estimate S (N := N) (U := U) (m := m) (E₁ := E₁) (E₂ := E₂)
  have hn := PrimeMeasure_13.projected_weight_pairing S hW hU hUI hm hk hE
  have eval2_smul_of_is_homogeneous : (theta_scalar_extension S n N U m E₁ E₂).coefficient_bound_of_algebraic_independence = (N.card : ℝ)⁻¹ * (projective_scalar_extension N (fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v)).coefficient_bound_of_algebraic_independence := by
    simp [theta_scalar_extension, TranscendentalParameter.coefficient_bound_of_algebraic_independence, TranscendentalParameter.differential_operator_smul, ENNReal.toReal_mul]
  have hcon : ∀ v, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (θ v • (fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v) v) (theta_scalar_extension S n N U m E₁ E₂) =
      (N.card : ℝ)⁻¹ * TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (θ v • (fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v) v) (projective_scalar_extension N (fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v)) := by
    intro v
    unfold theta_scalar_extension
    rw [TranscendentalParameter.single_depth_weight_smul]
    push_cast
    rfl
  have key : ∀ v ∈ N, (θ v : ℝ) * ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))) -
      ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)) - TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) ((fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v) v) (projective_scalar_extension N (fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v))) ≤
      TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (θ v • (fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v) v) (projective_scalar_extension N (fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v)) := by
    intro v wed_100
    have hc := PrimeMeasure_13.recursive_depth_estimate S hW hU hUI hm hk hE v
    have h_le_5931 : (θ v : ℝ) ≤ 1 := by exact_mod_cast hθ v wed_100
    have h_ne_zero_1249 : (0 : ℝ) ≤ θ v := (θ v).2
    have h_loc_21646 := TranscendentalParameter.depth_weight_measure_condition (projective_scalar_extension N (fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v)) (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) 0 ((fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v) v) (θ v) ⟨h_ne_zero_1249, h_le_5931⟩
    beta_reduce at h_loc_21646
    rw [TranscendentalParameter.estimate_zero, MetricCone.ContinuousWeights.zero_iterate_eq_smul _ (hθ v wed_100)] at h_loc_21646
    nlinarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at hsum
  simp only [hcon, ← Finset.mul_sum]
  rw [eval2_smul_of_is_homogeneous, con_105, hn]
  have e1 : (N.card : ℝ)⁻¹ * ((∑ v ∈ N, (θ v : ℝ)) * ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)))) = (∑ v ∈ N, (θ v : ℝ)) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)) := by
    field_simp
  have e2 : (N.card : ℝ)⁻¹ * ((N.card : ℝ) * ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)))) - (N.card : ℝ)⁻¹ * ((N.card : ℝ) ^ 2 * ((2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))) =
      (1 - 2 * (N.card : ℝ)⁻¹) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := by
    field_simp
    ring
  have hm' := mul_le_mul_of_nonneg_left hsum hε
  nlinarith [e1, e2, hm']

theorem projective_family_pairing_bound (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, nonnegative_function_family_bound n (a v))
    (hc : ∀ v, nonnegative_function_family_bound n (c v)) (hac : ∀ v i, ∀ μ ∈ ima_100 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (ω : OnePoint (ZMod p) → ℝ≥0) (hω : ∀ v ∈ N, ∀ μ ∈ U, a v m μ - c v m μ = ω v * μ.toNNReal)
    (hg : ∀ μ ∈ U, 0 < projective_family_weight N (a - c) m μ) {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : Indep (exi_114 E₁ E₂) Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, bou_100 Z (y v)) (s : OnePoint (ZMod p)) :
    matrix_family_bilinear_form (projective_residue_weight S n (combine_point_weights N a c) (aggregate_projective_profiles N a c) E₁ E₂ s)
             (projective_residue_weight S n (interval_weight_sequence U m (N.card : ℝ≥0)⁻¹) (scale_weight_1 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      TranscendentalParameter.PolynomialGrowthFiltration (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v => projective_residue_weight S n (a (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v))
        (c (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) E₁ E₂ (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v) ⊞₂
          y (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (theta_scalar_extension S n N U m E₁ E₂) := by
  classical
  have matrix_comparison_of_local_data : (N.card : ℝ) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  have h_le_8451 : (N.card : ℝ)⁻¹ * N.card = 1 := inv_mul_cancel₀ matrix_comparison_of_local_data
  have congruent_one_pow := PrimeMeasure_13.one_div_succ_le_one hk
  have hb := PrimeMeasure_13.nonnegative_family_of_weight_decomposition hU hUI hm 1 le_rfl (PrimeMeasure_13.recursive_weight_closed_cutoff (U := U) m)
  have he := PrimeMeasure_13.nonnegative_family_of_weight_decomposition hU hUI hm 0 zero_le (PrimeMeasure_13.recursive_weight_open_cutoff (U := U) m)
  have h_loc_19195 := PrimeMeasure_13.recursive_weight_estimate_1 (PrimeMeasure_13.recursive_weight_open_cutoff (U := U) m) (PrimeMeasure_13.recursive_weight_closed_cutoff (U := U) m)
    le_rfl zero_le
  have hmeas := PrimeMeasure_13.recursive_weight_measurable_and_le hU hUI
  set κ := pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) with hκ
  have ind_103 : ∀ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (min (ω v) 1 • projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U))
        (pri_103 m (recursive_weight_bound U)) E₁ E₂ v) (theta_scalar_extension S n N U m E₁ E₂) +
      ((∑ i ∈ Finset.range m, (pri_101 p (com_125.mat_100 p (a v i)) (recursive_weight_bound U) + pri_101 p (com_125.mat_100 p (c v i)) (recursive_weight_bound U))) -
        2 * m * ((min (ω v) 1 : ℝ≥0) : ℝ) * κ +
        (N.card : ℝ)⁻¹ * (pri_101 p (com_125.mat_100 p (a v m)) (recursive_weight_bound U) - ((min (ω v) 1 : ℝ≥0) : ℝ) * κ) +
        (1 - (N.card : ℝ)⁻¹) * pri_101 p (com_125.mat_100 p (c v m)) (recursive_weight_bound U)) ≤
      TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (projective_residue_weight S n (a v) (c v) E₁ E₂ v ⊞₂ y v) (theta_scalar_extension S n N U m E₁ E₂) := by
    intro v wed_100
    obtain ⟨ha', hc', h_loc_11813, hsa, aev_102⟩ := interlaced_weight_estimate hU hUI hm (ha v) (hc v) (hac v) (hω v wed_100)
    set θ := min (ω v) 1 with hθ
    set a' := a v - θ • pri_103 (m + 1) (recursive_weight_bound U) with h_arg_2625
    set c' := c v - θ • pri_103 m (recursive_weight_bound U) with h_arg_2002
    have h_le_5931 : θ ≤ 1 := min_le_right _ _
    have h_loc_12994 : nonnegative_function_family_bound n (θ • pri_103 (m + 1) (recursive_weight_bound U)) := scaled_component_bound hU hUI hm h_le_5931
    have h_loc_4871 : nonnegative_function_family_bound n (θ • pri_103 m (recursive_weight_bound U)) := scaled_component_bound hU hUI hm.le h_le_5931
    have hx : projective_residue_weight S n (a v) (c v) E₁ E₂ v =
        θ • projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v ⊞₂ projective_residue_weight S n a' c' E₁ E₂ v := by
      conv_lhs => rw [← hsa, ← aev_102]
      rw [projective_residue_weight_add S h_loc_12994 ha' h_loc_4871 hc' hE, projective_residue_weight_smul S hb he θ hE]
    have hy0 : 0 ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (y v)) (theta_scalar_extension S n N U m E₁ E₂) := by
      have h := projective_residue_form_bound S hW hU hUI hm hk hE (y v)
      have h0 : ∑ w ∈ N, matrix_family_bilinear_form (y v) (projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ w) = 0 :=
        Finset.sum_eq_zero fun w _ => by
          rw [matrix_family_pairing_comm]
          exact bilinear_form_eq_zero_of_indep int_109 (projective_residue_trace_estimate S hb he hE w).1 (projective_residue_trace_estimate S hb he hE w).2 (hy v wed_100)
      rw [h0, mul_zero] at h
      exact h
    have hX := projective_residue_form_bound S hW hU hUI hm hk hE (projective_residue_weight S n a' c' E₁ E₂ v)
    have hP := modular_estimate_of_domination S ha' hb hc' he h_loc_11813 (fun i μ _ => h_loc_19195 i μ) hE v
    have hQ : ∀ w, w ≠ v → matrix_family_bilinear_form (projective_residue_weight S n a' c' E₁ E₂ v) (projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ w) =
        sum_100 p n a' (pri_103 m (recursive_weight_bound U)) + sum_100 p n c' (pri_103 (m + 1) (recursive_weight_bound U)) :=
      fun w hw => uniformized_weight_comparison S ha' hb hc' he h_loc_11813 (fun i μ _ => h_loc_19195 i μ) hE (Ne.symm hw)
    have hsum : ∑ w ∈ N, matrix_family_bilinear_form (projective_residue_weight S n a' c' E₁ E₂ v) (projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ w) =
        (sum_100 p n a' (pri_103 (m + 1) (recursive_weight_bound U)) + sum_100 p n c' (pri_103 m (recursive_weight_bound U))) +
          ((N.card : ℝ) - 1) * (sum_100 p n a' (pri_103 m (recursive_weight_bound U)) + sum_100 p n c' (pri_103 (m + 1) (recursive_weight_bound U))) := by
      have hsplit : ∀ w ∈ N, matrix_family_bilinear_form (projective_residue_weight S n a' c' E₁ E₂ v) (projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ w) =
          (sum_100 p n a' (pri_103 m (recursive_weight_bound U)) + sum_100 p n c' (pri_103 (m + 1) (recursive_weight_bound U))) +
            (if w = v then (sum_100 p n a' (pri_103 (m + 1) (recursive_weight_bound U)) + sum_100 p n c' (pri_103 m (recursive_weight_bound U))) -
              (sum_100 p n a' (pri_103 m (recursive_weight_bound U)) + sum_100 p n c' (pri_103 (m + 1) (recursive_weight_bound U))) else 0) := by
        intro w _
        by_cases hwv : w = v
        · subst hwv; rw [if_pos rfl, hP]; ring
        · rw [if_neg hwv, hQ w hwv, add_zero]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_ite_eq' N v, if_pos wed_100]
      ring
    have core_data_1 := inner_product_eq_sum hUI hm a' 1 (PrimeMeasure_13.recursive_weight_closed_cutoff (U := U) m)
    have h_loc_3088 := inner_product_eq_sum hUI hm a' 0 (PrimeMeasure_13.recursive_weight_open_cutoff (U := U) m)
    have h_loc_2102 := inner_product_eq_sum hUI hm c' 1 (PrimeMeasure_13.recursive_weight_closed_cutoff (U := U) m)
    have h_loc_18724 := inner_product_eq_sum hUI hm c' 0 (PrimeMeasure_13.recursive_weight_open_cutoff (U := U) m)
    have h_le_7684 : ∀ i, a v i = (θ • pri_103 (m + 1) (recursive_weight_bound U)) i + a' i := fun i => by
      conv_lhs => rw [← hsa]
      rfl
    have h_ne_zero_706 : ∀ i, c v i = (θ • pri_103 m (recursive_weight_bound U)) i + c' i := fun i => by
      conv_lhs => rw [← aev_102]
      rfl
    have incidence_update : ∀ i, i ≤ m → pri_101 p (com_125.mat_100 p (a v i)) (recursive_weight_bound U) = pri_101 p (com_125.mat_100 p (a' i)) (recursive_weight_bound U) + θ * κ := by
      intro i hi
      refine recursive_weight_local_transform hU hUI (ha'.1 i) ⟨ha'.2.1.choose, fun μ => ha'.2.1.choose_spec i μ⟩ θ ?_
      rw [h_le_7684 i, Pi.smul_apply]
      unfold pri_103
      rw [if_pos (by omega)]
    have integral_coordinate_matrix_1 : ∀ i, i < m → pri_101 p (com_125.mat_100 p (c v i)) (recursive_weight_bound U) = pri_101 p (com_125.mat_100 p (c' i)) (recursive_weight_bound U) + θ * κ := by
      intro i hi
      refine recursive_weight_local_transform hU hUI (hc'.1 i) ⟨hc'.2.1.choose, fun μ => hc'.2.1.choose_spec i μ⟩ θ ?_
      rw [h_ne_zero_706 i, Pi.smul_apply]
      unfold pri_103
      rw [if_pos hi]
    have h_loc_14047 : c v m = c' m := by
      rw [h_ne_zero_706 m]
      simp [pri_103]
    have h_le_4924 : ∑ i ∈ Finset.range m, pri_101 p (com_125.mat_100 p (a' i)) (recursive_weight_bound U) =
        ∑ i ∈ Finset.range m, pri_101 p (com_125.mat_100 p (a v i)) (recursive_weight_bound U) - m * θ * κ := by
      rw [Finset.sum_congr rfl fun i hi => incidence_update i (Finset.mem_range.1 hi).le, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have hme_102 : ∑ i ∈ Finset.range m, pri_101 p (com_125.mat_100 p (c' i)) (recursive_weight_bound U) =
        ∑ i ∈ Finset.range m, pri_101 p (com_125.mat_100 p (c v i)) (recursive_weight_bound U) - m * θ * κ := by
      rw [Finset.sum_congr rfl fun i hi => integral_coordinate_matrix_1 i (Finset.mem_range.1 hi), Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have h_loc_21159 := incidence_update m le_rfl
    rw [h_loc_14047] at *
    have h1 := TranscendentalParameter.estimate_add_limit_le_translate (theta_scalar_extension S n N U m E₁ E₂) (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (projective_residue_weight S n (a v) (c v) E₁ E₂ v) (y v)
    have h2 := TranscendentalParameter.estimate_add_limit_le_translate (theta_scalar_extension S n N U m E₁ E₂) (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v)
      (θ • projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v) (projective_residue_weight S n a' c' E₁ E₂ v)
    rw [← hx] at h2
    rw [hsum, core_data_1, h_loc_3088, h_loc_2102, h_loc_18724, h_le_4924, hme_102] at hX
    rw [Finset.sum_add_distrib]
    push_cast at hX ⊢
    have key : (N.card : ℝ)⁻¹ * (((∑ i ∈ Finset.range m, pri_101 p (com_125.mat_100 p (a v i)) (recursive_weight_bound U) - m * θ * κ) +
        1 * pri_101 p (com_125.mat_100 p (a' m)) (recursive_weight_bound U) + (∑ i ∈ Finset.range m, pri_101 p (com_125.mat_100 p (c v i)) (recursive_weight_bound U) - m * θ * κ + 0 * pri_101 p (com_125.mat_100 p (c' m)) (recursive_weight_bound U))) +
        ((N.card : ℝ) - 1) * ((∑ i ∈ Finset.range m, pri_101 p (com_125.mat_100 p (a v i)) (recursive_weight_bound U) - m * θ * κ + 0 * pri_101 p (com_125.mat_100 p (a' m)) (recursive_weight_bound U)) +
          (∑ i ∈ Finset.range m, pri_101 p (com_125.mat_100 p (c v i)) (recursive_weight_bound U) - m * θ * κ + 1 * pri_101 p (com_125.mat_100 p (c' m)) (recursive_weight_bound U)))) =
        ∑ i ∈ Finset.range m, pri_101 p (com_125.mat_100 p (a v i)) (recursive_weight_bound U) + ∑ i ∈ Finset.range m, pri_101 p (com_125.mat_100 p (c v i)) (recursive_weight_bound U) -
          2 * m * θ * κ + (N.card : ℝ)⁻¹ * (pri_101 p (com_125.mat_100 p (a v m)) (recursive_weight_bound U) - θ * κ) +
          (1 - (N.card : ℝ)⁻¹) * pri_101 p (com_125.mat_100 p (c' m)) (recursive_weight_bound U) := by
      rw [h_loc_21159]
      linear_combination (∑ i ∈ Finset.range m, pri_101 p (com_125.mat_100 p (a v i)) (recursive_weight_bound U) +
        ∑ i ∈ Finset.range m, pri_101 p (com_125.mat_100 p (c v i)) (recursive_weight_bound U) - 2 * m * θ * κ + pri_101 p (com_125.mat_100 p (c' m)) (recursive_weight_bound U)) * h_le_8451
    linarith
  have exists_weighted_homogeneous_monic_relation : TranscendentalParameter.PolynomialGrowthFiltration (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v => projective_residue_weight S n (a (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v))
        (c (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) E₁ E₂ (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v) ⊞₂
          y (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (theta_scalar_extension S n N U m E₁ E₂) =
      ∑ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (projective_residue_weight S n (a v) (c v) E₁ E₂ v ⊞₂ y v) (theta_scalar_extension S n N U m E₁ E₂) -
        (theta_scalar_extension S n N U m E₁ E₂).coefficient_bound_of_algebraic_independence := by
    unfold TranscendentalParameter.PolynomialGrowthFiltration
    rw [Finset.sum_map]
    simp only [ContinuousMeasureTheory_1.inv_fun_apply_projective_lift]
  have hcon := projective_weight_sum_bound S hW hU hUI hm hk hE (fun v => min (ω v) 1) (fun v _ => min_le_right _ _)
  have h_loc_10209 := Finset.sum_le_sum ind_103
  rw [Finset.sum_add_distrib] at h_loc_10209
  have hA := nonnegative_bound_combine hW ha hc hac (N := N)
  have hC := aggregate_profile_bound hW ha hc hac (N := N)
  have hCA : ∀ i, ∀ μ ∈ ima_100 p, aggregate_projective_profiles N a c i μ ≤ combine_point_weights N a c i μ := fun i μ hμ => (aggregate_le_combined_weights hW ha hc hac i μ hμ).1
  have weight_le := PrimeMeasure_13.nonnegative_family_of_weight_decomposition hU hUI hm (1 - (N.card : ℝ≥0)⁻¹) tsub_le_self (PrimeMeasure_13.interval_weight_sequence_apply_1 (U := U) m _)
  have h_loc_3361 := PrimeMeasure_13.nonnegative_family_of_weight_decomposition hU hUI hm (N.card : ℝ≥0)⁻¹ congruent_one_pow (PrimeMeasure_13.scale_weight_apply_1 (U := U) m _)
  have h_loc_9518 := PrimeMeasure_13.recursive_weight_estimate_1 (PrimeMeasure_13.scale_weight_apply_1 (U := U) m (N.card : ℝ≥0)⁻¹) (PrimeMeasure_13.interval_weight_sequence_apply_1 (U := U) m _)
    le_rfl (PrimeMeasure_13.inv_card_le_one_sub_inv_card hk)
  rw [modular_estimate_of_domination S hA weight_le hC h_loc_3361 hCA (fun i μ _ => h_loc_9518 i μ) hE s,
    inner_product_eq_sum hUI hm _ _ (PrimeMeasure_13.interval_weight_sequence_apply_1 m _), inner_product_eq_sum hUI hm _ _ (PrimeMeasure_13.scale_weight_apply_1 m _), exists_weighted_homogeneous_monic_relation,
    NNReal.coe_sub congruent_one_pow]
  have htA : ∑ i ∈ Finset.range m, pri_101 p (com_125.mat_100 p (combine_point_weights N a c i)) (recursive_weight_bound U) +
      ∑ i ∈ Finset.range m, pri_101 p (com_125.mat_100 p (aggregate_projective_profiles N a c i)) (recursive_weight_bound U) =
      ∑ v ∈ N, ∑ i ∈ Finset.range m, (pri_101 p (com_125.mat_100 p (a v i)) (recursive_weight_bound U) + pri_101 p (com_125.mat_100 p (c v i)) (recursive_weight_bound U)) := by
    rw [← Finset.sum_add_distrib, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => interlaced_family_estimate hW hU hUI ha hc hac i
  have h_measurable_7 : pri_101 p (com_125.mat_100 p (combine_point_weights N a c m)) (recursive_weight_bound U) + pri_101 p (com_125.mat_100 p (aggregate_projective_profiles N a c m)) (recursive_weight_bound U) =
      ∑ v ∈ N, pri_101 p (com_125.mat_100 p (a v m)) (recursive_weight_bound U) + ∑ v ∈ N, pri_101 p (com_125.mat_100 p (c v m)) (recursive_weight_bound U) := by
    rw [interlaced_family_estimate (N := N) hW hU hUI ha hc hac m, Finset.sum_add_distrib]
  have h_loc_10909 := interlaced_family_estimate_1 hU hUI ha hc hac ω hω hg
  beta_reduce at hcon
  have hR : ∑ v ∈ N, ((∑ i ∈ Finset.range m, (pri_101 p (com_125.mat_100 p (a v i)) (recursive_weight_bound U) + pri_101 p (com_125.mat_100 p (c v i)) (recursive_weight_bound U))) -
        2 * m * ((min (ω v) 1 : ℝ≥0) : ℝ) * κ +
        (N.card : ℝ)⁻¹ * (pri_101 p (com_125.mat_100 p (a v m)) (recursive_weight_bound U) - ((min (ω v) 1 : ℝ≥0) : ℝ) * κ) +
        (1 - (N.card : ℝ)⁻¹) * pri_101 p (com_125.mat_100 p (c v m)) (recursive_weight_bound U)) =
      (∑ v ∈ N, ∑ i ∈ Finset.range m, (pri_101 p (com_125.mat_100 p (a v i)) (recursive_weight_bound U) + pri_101 p (com_125.mat_100 p (c v i)) (recursive_weight_bound U))) -
        2 * m * (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * κ +
        (N.card : ℝ)⁻¹ * ((∑ v ∈ N, pri_101 p (com_125.mat_100 p (a v m)) (recursive_weight_bound U)) - (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * κ) +
        (1 - (N.card : ℝ)⁻¹) * ∑ v ∈ N, pri_101 p (com_125.mat_100 p (c v m)) (recursive_weight_bound U) := by
    rw [eq_comm]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [hR] at h_loc_10209
  have hfin : (∑ i ∈ Finset.range m, pri_101 p (com_125.mat_100 p (combine_point_weights N a c i)) (recursive_weight_bound U) +
        (1 - (N.card : ℝ)⁻¹) * pri_101 p (com_125.mat_100 p (combine_point_weights N a c m)) (recursive_weight_bound U)) +
      (∑ i ∈ Finset.range m, pri_101 p (com_125.mat_100 p (aggregate_projective_profiles N a c i)) (recursive_weight_bound U) +
        (N.card : ℝ)⁻¹ * pri_101 p (com_125.mat_100 p (aggregate_projective_profiles N a c m)) (recursive_weight_bound U)) =
      ((∑ v ∈ N, ∑ i ∈ Finset.range m, (pri_101 p (com_125.mat_100 p (a v i)) (recursive_weight_bound U) + pri_101 p (com_125.mat_100 p (c v i)) (recursive_weight_bound U))) -
        2 * m * (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * κ +
        (N.card : ℝ)⁻¹ * ((∑ v ∈ N, pri_101 p (com_125.mat_100 p (a v m)) (recursive_weight_bound U)) - (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * κ) +
        (1 - (N.card : ℝ)⁻¹) * ∑ v ∈ N, pri_101 p (com_125.mat_100 p (c v m)) (recursive_weight_bound U)) +
      ((∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * (2 * m + 1 - (N.card : ℝ)⁻¹) * κ - (1 - 2 * (N.card : ℝ)⁻¹) * κ) := by
    linear_combination htA + (1 / 2 : ℝ) * h_measurable_7 + (1 / 2 - (N.card : ℝ)⁻¹) * h_loc_10909
  push_cast
  linarith [h_loc_10209, hcon, hfin]


end com_125.Cone
