module
public import P.PairedIntegralsEqDiagonal_M44762
import P.FiltrationSumTranslate_M92599
import P.UniformizationRowSum_M01645
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.AdjointRelationOfTraceSqEq_M88747
import P.BoundedParameterSetOfLoc_M68071
import P.FiniteCoordinateProjectionDependsOn_M61418
import P.PrimePowerLiftConditionReindex_M74183
import P.FinitePolynomialSystemEstimate_M25480
import P.MatrixBoundsOfEntrywiseApprox_M14974
import P.MatrixBoundsOfEntrywiseApprox_M79006
import P.MulVolumeBallLeLintegralOfCircleAverag_M17602
import P.MatrixFamilyPairingComm_M10674
import P.UniformCriterionIffCongruent_M26108

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (OrthogonalMatrixSplitting : Ari_102.Pri_101.DerivationEmbeddingInvariance D) {n : ℕ}
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem nonnegative_family_bound_min {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (θ : ℝ≥0) : nonnegative_function_family_bound n fun i μ => min (a i μ) θ := by
  refine ⟨fun m => (ha.1 m).min measurable_const, ⟨θ, fun m μ => min_le_right _ _⟩,
    fun m μ => min_le_min_right θ (ha.2.2.1 m μ), fun m hm => ?_⟩
  funext μ
  simp [ha.2.2.2 m hm]

theorem nonnegative_family_bound_tsub {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (θ : ℝ≥0) : nonnegative_function_family_bound n fun i μ => a i μ - θ := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => (ha.1 m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (ha.2.2.1 m μ) θ, fun m hm => ?_⟩
  funext μ
  simp [ha.2.2.2 m hm]

theorem dist_midpoint_le {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] (x x' y : X) :
    dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by
  simpa using dist_translate_scaled_sum x y x' y

theorem projection_weight_of_disjoint {J J' : Finset prime_measure_index} (hd : Disjoint J J') {z : W.M.F} (hz : supported_on_variables J' z) :
    Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition W (fin_110 J)) (finite_coordinate_element W J) z := by
  have htop : supported_on_variables J (witt_lift_matrix_condition W (fin_110 J)) := bou_100.supported_on_of_depends_on (bounded_parameter_set_of_loc (FiniteMeasureModels.loc_finite_coordinate_projection J)) (FiniteMeasureModels.finite_coordinate_projection_depends_on J)
  have hneg : mem_polar_cone_1 (finite_coordinate_element W J) := mem_polar_cone_of_eventual_residue_model (eventual_residue_model_top J)
  refine ((finite_coordinate_compatible_pair J).filtration_split_iff z).2 ?_
  rw [matrix_family_pairing_comm z, matrix_family_pairing_comm z, bilinear_eq_zero_of_disjoint_support hd (mem_polar_cone_of_local (FiniteMeasureModels.loc_finite_coordinate_projection J)) htop hz, bilinear_eq_zero_of_disjoint_support hd hneg (FiniteWeights_1.supported_on_finite_coordinates J) hz]
  simp

theorem weighted_coordinate_sum_bound_1 {I I' : Finset prime_measure_index} (hd : Disjoint I I') {x y : W.M.F} (hx : supported_on_variables I x)
    (hy : supported_on_variables I' y) (θ T : ℝ≥0) :
    (((x ⊞₂ T • witt_lift_matrix_condition W (fin_110 I)) ⊞₂ (y ⊞₂ θ • witt_lift_matrix_condition W (fin_110 I'))) ⊞₂ T • finite_coordinate_element W I) ⊞₂ θ • finite_coordinate_element W I' = x ⊞₂ y := by
  have h_mem_1482 : supported_on_variables I' (witt_lift_matrix_condition W (fin_110 I')) := bou_100.supported_on_of_depends_on (bounded_parameter_set_of_loc (FiniteMeasureModels.loc_finite_coordinate_projection I')) (FiniteMeasureModels.finite_coordinate_projection_depends_on I')
  have hu : supported_on_variables I' (y ⊞₂ θ • witt_lift_matrix_condition W (fin_110 I')) :=
    (supported_box_cone_and_closed I').1.box _ hy _ ((supported_box_cone_and_closed I').1.smul θ _ h_mem_1482)
  have ho := (finite_coordinate_compatible_pair (W := W) I).smul T
  have ho' := (finite_coordinate_compatible_pair (W := W) I').smul θ
  have admissible_of_bounded_matrix_tests : Mri_100.weighted_witt_matrix_condition (T • witt_lift_matrix_condition W (fin_110 I)) (T • finite_coordinate_element W I) x := (finite_coordinate_compatible_pair I).weighted_matrix_condition_smul_1 (supported_on_variables.the_104 hx) T
  have det_is_unit_1 : Mri_100.weighted_witt_matrix_condition (T • witt_lift_matrix_condition W (fin_110 I)) (T • finite_coordinate_element W I) (y ⊞₂ θ • witt_lift_matrix_condition W (fin_110 I')) :=
    (finite_coordinate_compatible_pair I).weighted_matrix_condition_smul_1 (projection_weight_of_disjoint hd hu) T
  have h_loc_19401 : Mri_100.weighted_witt_matrix_condition (θ • witt_lift_matrix_condition W (fin_110 I')) (θ • finite_coordinate_element W I') x :=
    (finite_coordinate_compatible_pair I').weighted_matrix_condition_smul_1 (projection_weight_of_disjoint hd.symm hx) θ
  have ky' : Mri_100.weighted_witt_matrix_condition (θ • witt_lift_matrix_condition W (fin_110 I')) (θ • finite_coordinate_element W I') y := (finite_coordinate_compatible_pair I').weighted_matrix_condition_smul_1 (supported_on_variables.the_104 hy) θ
  have h1 : (x ⊞₂ T • witt_lift_matrix_condition W (fin_110 I)) ⊞₂ (y ⊞₂ θ • witt_lift_matrix_condition W (fin_110 I')) =
      (x ⊞₂ (y ⊞₂ θ • witt_lift_matrix_condition W (fin_110 I'))) ⊞₂ T • witt_lift_matrix_condition W (fin_110 I) := by
    rw [binary_sum_comm (x ⊞₂ _) _, ← ho.independent_sum_assoc det_is_unit_1 admissible_of_bounded_matrix_tests, binary_sum_comm _ x]
  rw [h1, ho.double_translate_eq_self (ho.weighted_matrix_condition_add_2 admissible_of_bounded_matrix_tests det_is_unit_1), ← ho'.independent_sum_assoc h_loc_19401 ky', ho'.double_translate_eq_self (ho'.weighted_matrix_condition_add_2 h_loc_19401 ky')]


theorem paired_coordinate_comparison {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, nonnegative_function_family_bound n (A α)) {θ T : ℝ≥0}
    (hT : ∀ α, ∀ μ ∈ Ari_102.Pri_101.ima_100 p, A α 0 μ ≤ T) {Θ scale_eq_1 : Type} [Fintype Θ] [Fintype scale_eq_1]
    {F F' : characteristic_locus → σ → ZMod (p ^ n)} {Q : characteristic_locus → Θ} {Q' : characteristic_locus → scale_eq_1} (hU : siegel_uniformization_1 (exi_114 (exi_114 F Q) (exi_114 F' Q'))) :
    (Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n A (fun o => F o + F' o) ⊞₂ θ • witt_lift_matrix_condition W (exi_114 F' Q')) ⊞₂ T • witt_lift_matrix_condition W (exi_114 F Q) =
      (Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n (fun α i μ => min (A α i μ) θ) F ⊞₂ T • witt_lift_matrix_condition W (exi_114 F Q)) ⊞₂
        (Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n (fun α i μ => A α i μ - θ) F' ⊞₂ θ • witt_lift_matrix_condition W (exi_114 F' Q')) := by
  have h_loc_3372 : siegel_uniformization_1 (exi_114 F Q) := hU.exists_level_three_translate
  have h_loc_8313 : siegel_uniformization_1 (exi_114 F' Q') := hU.snd
  have hF : siegel_uniformization_1 F := h_loc_3372.exists_level_three_translate
  have hF' : siegel_uniformization_1 F' := h_loc_8313.exists_level_three_translate
  have hQ : siegel_uniformization_1 Q := h_loc_3372.snd
  have hQ' : siegel_uniformization_1 Q' := h_loc_8313.snd
  have hP : siegel_uniformization_1 (exi_114 (exi_114 F F') (exi_114 Q Q')) := by
    have := FiniteMeasureModels.siegel_uniformization_comp_equiv hU (Equiv.prodProdProdComm _ _ _ _)
    exact this
  have h_le_4701 : siegel_uniformization_1 (exi_114 F F') := hP.exists_level_three_translate
  have h_loc_1540 : Indep Q (exi_114 (exi_114 F F') Q') := by
    have := FiniteMeasureModels.siegel_uniformization_comp_equiv hU
      { toFun := fun x => (x.1.2, ((x.1.1, x.2.1), x.2.2))
        invFun := fun y => ((y.2.1.1, y.1), (y.2.1.2, y.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact siegel_uniformization_1.alg_100 this
  have h_loc_15946 : Indep Q' (exi_114 F F') := by
    have := FiniteMeasureModels.siegel_uniformization_comp_equiv hU
      { toFun := fun x => (x.2.2, ((x.1.1, x.2.1), x.1.2))
        invFun := fun y => ((y.2.1.1, y.2.2), (y.2.1.2, y.1))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h3 : Indep Q' (exi_114 (exi_114 F F') Q) := siegel_uniformization_1.alg_100 this
    exact h3.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  have h_loc_2372 : observable_relation F (exi_114 F F') := fun _ _ h => congrArg Prod.fst h
  have h_loc_18784 : observable_relation F' (exi_114 F F') := fun _ _ h => congrArg Prod.snd h
  have h_loc_12358 : observable_relation (exi_114 F F') (exi_114 (exi_114 F F') Q') := fun _ _ h => congrArg Prod.fst h
  have h_loc_14807 : observable_relation Q' (exi_114 (exi_114 F F') Q') := fun _ _ h => congrArg Prod.snd h
  have hsum : observable_relation (fun o => F o + F' o) (exi_114 F F') := fun ω ω' h => by
    simp only [exi_114, Prod.mk.injEq] at h
    simp only [h.1, h.2]
  rw [(independent_sum_and_orthogonality (siegel_uniformization_1.alg_100 h_loc_3372)).1, (independent_sum_and_orthogonality (siegel_uniformization_1.alg_100 h_loc_8313)).1, smul_metric_cone_box, smul_metric_cone_box]
  have h_loc_21358 : ∀ α, nonnegative_function_family_bound n (fun i μ => min (A α i μ) θ) := fun α => nonnegative_family_bound_min (hA α) θ
  have h_subset_55 : ∀ α, nonnegative_function_family_bound n (fun i μ => A α i μ - θ) := fun α => nonnegative_family_bound_tsub (hA α) θ
  have h_loc_16055 := Cone.weighted_sum_perturbation_bound OrthogonalMatrixSplitting hA hT h_le_4701 (θ := θ)
  set m := Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n A (fun o => F o + F' o) with hm
  set c := Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n (fun α i μ => min (A α i μ) θ) F with hc
  set l := Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n (fun α i μ => A α i μ - θ) F' with hl
  have exists_valuation_comparison_family : bou_100 (exi_114 F F') m := (Cone.bounded_parameter_of_uniform OrthogonalMatrixSplitting hA (ModularMeasures.uniformization_add_left h_le_4701)).mono hsum
  have trace_mul_nilpotent_eq_zero : bou_100 (exi_114 F F') c := (Cone.bounded_parameter_of_uniform OrthogonalMatrixSplitting h_loc_21358 hF).mono h_loc_2372
  have fl : bou_100 (exi_114 F F') l := (Cone.bounded_parameter_of_uniform OrthogonalMatrixSplitting h_subset_55 hF').mono h_loc_18784
  have h_loc_3538 : bou_100 (exi_114 F F') (T • witt_lift_matrix_condition W F) := (ModularMeasure_3.bounded_and_zero_smul (bounded_parameter_set_of_loc hF.1) T).mono h_loc_2372
  have h_loc_21349 : bou_100 (exi_114 F F') (θ • witt_lift_matrix_condition W F') := (ModularMeasure_3.bounded_and_zero_smul (bounded_parameter_set_of_loc hF'.1) θ).mono h_loc_18784
  have nonarchimedean_sum_le_one_mul : mem_polar_cone_1 (T • witt_lift_matrix_condition W Q) := (mem_polar_cone_of_local hQ.1).smul T
  have nb : mem_polar_cone_1 (θ • witt_lift_matrix_condition W Q') := (mem_polar_cone_of_local hQ'.1).smul θ
  have fa : bou_100 Q (T • witt_lift_matrix_condition W Q) := ModularMeasure_3.bounded_and_zero_smul (bounded_parameter_set_of_loc hQ.1) T
  have fb : bou_100 Q' (θ • witt_lift_matrix_condition W Q') := ModularMeasure_3.bounded_and_zero_smul (bounded_parameter_set_of_loc hQ'.1) θ
  have up : ∀ {x : W.M.F}, bou_100 (exi_114 F F') x → bou_100 (exi_114 (exi_114 F F') Q') x := fun h => h.mono h_loc_12358
  have h_loc_9257 : bou_100 (exi_114 (exi_114 F F') Q') (θ • witt_lift_matrix_condition W Q') := fb.mono h_loc_14807
  have L1 : m ⊞₂ (θ • witt_lift_matrix_condition W F' ⊞₂ θ • witt_lift_matrix_condition W Q') = θ • witt_lift_matrix_condition W Q' ⊞₂ (m ⊞₂ θ • witt_lift_matrix_condition W F') := by
    rw [binary_sum_comm (θ • witt_lift_matrix_condition W F') (θ • witt_lift_matrix_condition W Q')]
    exact (ModularMeasure_3.independent_parameter_bound h_loc_15946 nb fb exists_valuation_comparison_family h_loc_21349).symm
  have L2 : (θ • witt_lift_matrix_condition W Q' ⊞₂ (m ⊞₂ θ • witt_lift_matrix_condition W F')) ⊞₂ (T • witt_lift_matrix_condition W F ⊞₂ T • witt_lift_matrix_condition W Q) =
      T • witt_lift_matrix_condition W Q ⊞₂ ((θ • witt_lift_matrix_condition W Q' ⊞₂ (m ⊞₂ θ • witt_lift_matrix_condition W F')) ⊞₂ T • witt_lift_matrix_condition W F) := by
    rw [binary_sum_comm (T • witt_lift_matrix_condition W F) (T • witt_lift_matrix_condition W Q)]
    exact (ModularMeasure_3.independent_parameter_bound h_loc_1540 nonarchimedean_sum_le_one_mul fa
      (ModularMeasure_3.exists_uniform_witt_bound_1 h_loc_9257 (up (ModularMeasure_3.exists_uniform_witt_bound_1 exists_valuation_comparison_family h_loc_21349))) (up h_loc_3538)).symm
  have period_coordinate_list : (θ • witt_lift_matrix_condition W Q' ⊞₂ (m ⊞₂ θ • witt_lift_matrix_condition W F')) ⊞₂ T • witt_lift_matrix_condition W F =
      θ • witt_lift_matrix_condition W Q' ⊞₂ ((m ⊞₂ θ • witt_lift_matrix_condition W F') ⊞₂ T • witt_lift_matrix_condition W F) :=
    ((indep_dist_and_assoc h_loc_15946 nb fb (ModularMeasure_3.exists_uniform_witt_bound_1 exists_valuation_comparison_family h_loc_21349) h_loc_3538).2).symm
  have maximal_valuation_difference : c ⊞₂ (T • witt_lift_matrix_condition W F ⊞₂ T • witt_lift_matrix_condition W Q) = T • witt_lift_matrix_condition W Q ⊞₂ (c ⊞₂ T • witt_lift_matrix_condition W F) := by
    rw [binary_sum_comm (T • witt_lift_matrix_condition W F) (T • witt_lift_matrix_condition W Q)]
    exact (ModularMeasure_3.independent_parameter_bound h_loc_1540 nonarchimedean_sum_le_one_mul fa (up trace_mul_nilpotent_eq_zero) (up h_loc_3538)).symm
  have has_prescribed_valuation_weights_1 : l ⊞₂ (θ • witt_lift_matrix_condition W F' ⊞₂ θ • witt_lift_matrix_condition W Q') = θ • witt_lift_matrix_condition W Q' ⊞₂ (l ⊞₂ θ • witt_lift_matrix_condition W F') := by
    rw [binary_sum_comm (θ • witt_lift_matrix_condition W F') (θ • witt_lift_matrix_condition W Q')]
    exact (ModularMeasure_3.independent_parameter_bound h_loc_15946 nb fb fl h_loc_21349).symm
  have has_prime_valuation_power_bound : (T • witt_lift_matrix_condition W Q ⊞₂ (c ⊞₂ T • witt_lift_matrix_condition W F)) ⊞₂ (θ • witt_lift_matrix_condition W Q' ⊞₂ (l ⊞₂ θ • witt_lift_matrix_condition W F')) =
      T • witt_lift_matrix_condition W Q ⊞₂ ((c ⊞₂ T • witt_lift_matrix_condition W F) ⊞₂ (θ • witt_lift_matrix_condition W Q' ⊞₂ (l ⊞₂ θ • witt_lift_matrix_condition W F'))) :=
    ((indep_dist_and_assoc h_loc_1540 nonarchimedean_sum_le_one_mul fa (up (ModularMeasure_3.exists_uniform_witt_bound_1 trace_mul_nilpotent_eq_zero h_loc_3538))
      (ModularMeasure_3.exists_uniform_witt_bound_1 h_loc_9257 (up (ModularMeasure_3.exists_uniform_witt_bound_1 fl h_loc_21349)))).2).symm
  have coordinate_valuation_1 : (c ⊞₂ T • witt_lift_matrix_condition W F) ⊞₂ (θ • witt_lift_matrix_condition W Q' ⊞₂ (l ⊞₂ θ • witt_lift_matrix_condition W F')) =
      θ • witt_lift_matrix_condition W Q' ⊞₂ ((c ⊞₂ T • witt_lift_matrix_condition W F) ⊞₂ (l ⊞₂ θ • witt_lift_matrix_condition W F')) :=
    (ModularMeasure_3.independent_parameter_bound h_loc_15946 nb fb (ModularMeasure_3.exists_uniform_witt_bound_1 trace_mul_nilpotent_eq_zero h_loc_3538) (ModularMeasure_3.exists_uniform_witt_bound_1 fl h_loc_21349)).symm
  rw [L1, L2, period_coordinate_list, maximal_valuation_difference, has_prescribed_valuation_weights_1, has_prime_valuation_power_bound, coordinate_valuation_1, h_loc_16055]


theorem disjoint_coordinate_comparison {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, nonnegative_function_family_bound n (A α)) {θ T : ℝ≥0}
    (hT : ∀ α, ∀ μ ∈ Ari_102.Pri_101.ima_100 p, A α 0 μ ≤ T) {I I' : Finset prime_measure_index} (hd : Disjoint I I') {Γ Γ' : Type}
    {Z : characteristic_locus → Γ} {X' : characteristic_locus → Γ'} (int_109 : observable_relation Z (fin_110 I)) (hZ' : observable_relation (fin_110 I) Z) (hX : observable_relation X' (fin_110 I'))
    (hX' : observable_relation (fin_110 I') X') {Θ scale_eq_1 : Type} [Fintype Θ] [Fintype scale_eq_1] {F F' : characteristic_locus → σ → ZMod (p ^ n)}
    {Q : characteristic_locus → Θ} {Q' : characteristic_locus → scale_eq_1} (hU : siegel_uniformization_1 (exi_114 (exi_114 F Q) (exi_114 F' Q'))) {η₁ η₂ : ℝ}
    (h₁ : dist (witt_lift_matrix_condition W Z) (witt_lift_matrix_condition W (exi_114 F Q)) ≤ η₁) (h₁' : dist (witt_lift_matrix_condition W X') (witt_lift_matrix_condition W (exi_114 F' Q')) ≤ η₁)
    (h₂ : dist (Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n (fun α i μ => min (A α i μ) θ) F)
      (filtration_level_condition_bounded_filtration_map Z (Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n (fun α i μ => min (A α i μ) θ) F)) ≤ η₂)
    (h₂' : dist (Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n (fun α i μ => A α i μ - θ) F')
      (filtration_level_condition_bounded_filtration_map X' (Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n (fun α i μ => A α i μ - θ) F')) ≤ η₂) :
    dist ((((Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n A (fun o => F o + F' o) ⊞₂ θ • witt_lift_matrix_condition W X') ⊞₂ T • witt_lift_matrix_condition W Z) ⊞₂ T • finite_coordinate_element W I) ⊞₂
        θ • finite_coordinate_element W I')
      (Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n (fun α i μ => min (A α i μ) θ) F ⊞₂ Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n (fun α i μ => A α i μ - θ) F') ≤
      (2 * θ + 2 * T) * η₁ + 4 * η₂ := by
  have h_loc_16055 := paired_coordinate_comparison OrthogonalMatrixSplitting hA hT hU (θ := θ)
  set m := Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n A (fun o => F o + F' o) with hm
  set c := Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n (fun α i μ => min (A α i μ) θ) F with hc
  set l := Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n (fun α i μ => A α i μ - θ) F' with hl
  have h_loc_4560 : witt_lift_matrix_condition W Z = witt_lift_matrix_condition W (fin_110 I) := valuation_matrix_eq_of_same_fibers int_109 hZ'
  have h_loc_16121 : witt_lift_matrix_condition W X' = witt_lift_matrix_condition W (fin_110 I') := valuation_matrix_eq_of_same_fibers hX hX'
  have hpc : supported_on_variables I (filtration_level_condition_bounded_filtration_map Z c) :=
    bou_100.supported_on_of_depends_on (ModularMeasures.bounded_filtration_map_mem Z c) (FiniteSetMeasure.depends_on_of_relation int_109 (FiniteMeasureModels.finite_coordinate_projection_depends_on I))
  have mat_106 : supported_on_variables I' (filtration_level_condition_bounded_filtration_map X' l) :=
    bou_100.supported_on_of_depends_on (ModularMeasures.bounded_filtration_map_mem X' l) (FiniteSetMeasure.depends_on_of_relation hX (FiniteMeasureModels.finite_coordinate_projection_depends_on I'))
  have h_loc_16477 := weighted_coordinate_sum_bound_1 hd hpc mat_106 θ T
  rw [← h_loc_4560, ← h_loc_16121] at h_loc_16477
  have hθ : (0 : ℝ) ≤ θ := θ.2
  have adj_101 : (0 : ℝ) ≤ T := T.2
  have d1 : dist ((((m ⊞₂ θ • witt_lift_matrix_condition W X') ⊞₂ T • witt_lift_matrix_condition W Z) ⊞₂ T • finite_coordinate_element W I) ⊞₂ θ • finite_coordinate_element W I')
      ((((m ⊞₂ θ • witt_lift_matrix_condition W (exi_114 F' Q')) ⊞₂ T • witt_lift_matrix_condition W (exi_114 F Q)) ⊞₂ T • finite_coordinate_element W I) ⊞₂ θ • finite_coordinate_element W I') ≤
      θ * η₁ + T * η₁ := by
    refine (dist_midpoint_le _ _ _).trans ((dist_midpoint_le _ _ _).trans ((dist_translate_scaled_sum _ _ _ _).trans ?_))
    refine add_le_add ((dist_translate_scaled_sum _ _ _ _).trans ?_) ?_
    · rw [dist_self, zero_add, MetricCone.dist_smul_smul]
      exact mul_le_mul_of_nonneg_left h₁' hθ
    · rw [MetricCone.dist_smul_smul]
      exact mul_le_mul_of_nonneg_left h₁ adj_101
  have d2 : dist ((((c ⊞₂ T • witt_lift_matrix_condition W (exi_114 F Q)) ⊞₂ (l ⊞₂ θ • witt_lift_matrix_condition W (exi_114 F' Q'))) ⊞₂ T • finite_coordinate_element W I) ⊞₂ θ • finite_coordinate_element W I')
      ((((c ⊞₂ T • witt_lift_matrix_condition W Z) ⊞₂ (l ⊞₂ θ • witt_lift_matrix_condition W X')) ⊞₂ T • finite_coordinate_element W I) ⊞₂ θ • finite_coordinate_element W I') ≤
      T * η₁ + θ * η₁ := by
    refine (dist_midpoint_le _ _ _).trans ((dist_midpoint_le _ _ _).trans ((dist_translate_scaled_sum _ _ _ _).trans ?_))
    refine add_le_add ((dist_translate_scaled_sum _ _ _ _).trans ?_) ((dist_translate_scaled_sum _ _ _ _).trans ?_)
    · rw [dist_self, zero_add, MetricCone.dist_smul_smul, dist_comm]
      exact mul_le_mul_of_nonneg_left h₁ adj_101
    · rw [dist_self, zero_add, MetricCone.dist_smul_smul, dist_comm]
      exact mul_le_mul_of_nonneg_left h₁' hθ
  have d3 : dist ((((c ⊞₂ T • witt_lift_matrix_condition W Z) ⊞₂ (l ⊞₂ θ • witt_lift_matrix_condition W X')) ⊞₂ T • finite_coordinate_element W I) ⊞₂ θ • finite_coordinate_element W I')
      ((((filtration_level_condition_bounded_filtration_map Z c ⊞₂ T • witt_lift_matrix_condition W Z) ⊞₂ (filtration_level_condition_bounded_filtration_map X' l ⊞₂ θ • witt_lift_matrix_condition W X')) ⊞₂ T • finite_coordinate_element W I) ⊞₂ θ • finite_coordinate_element W I') ≤
      η₂ + η₂ := by
    refine (dist_midpoint_le _ _ _).trans ((dist_midpoint_le _ _ _).trans ((dist_translate_scaled_sum _ _ _ _).trans ?_))
    exact add_le_add ((dist_midpoint_le _ _ _).trans h₂) ((dist_midpoint_le _ _ _).trans h₂')
  have analytic_complexity_bound : dist (filtration_level_condition_bounded_filtration_map Z c ⊞₂ filtration_level_condition_bounded_filtration_map X' l) (c ⊞₂ l) ≤ η₂ + η₂ := by
    refine (dist_translate_scaled_sum _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [dist_comm]; exact h₂
    · rw [dist_comm]; exact h₂'
  rw [h_loc_16055] at d1
  rw [h_loc_16477] at d3
  have key := (dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add d1 d2) ((dist_triangle _ _ _).trans (add_le_add d3 analytic_complexity_bound)))
  refine key.trans (le_of_eq ?_)
  push_cast
  ring

end com_125
