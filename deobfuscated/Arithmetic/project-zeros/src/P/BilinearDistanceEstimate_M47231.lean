module

public import P.ExistsBoundedCounterexampleCondition_M79179
public import P.ExistsUniformTraceBound_M27058
public import P.IsIntegralOfPrimeLocalTests_M70436
import P.FinsetSumCharacterCongr_M50030
import P.ExistsUniformTraceBound_M30734
import P.ObservableRelationPrimePowerZeroOne_M31879
import P.PowMulMemOfSpanMulLe_M99325
import P.BoundedParameterSetOfLoc_M68071
import P.BilinearAddSmulRight_M26203

@[expose] public section

open scoped NNReal
noncomputable section
namespace ExtendedRiemannHypothesis_1.IsSaturated_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense] {Γ : Type}

private theorem valuation_add_complement_eq_zero {B : FilteredNilpotentGenerators} {X : characteristic_locus → Γ} (hB : B.Is X) : witt_lift_matrix_condition W X ⊞₂ B.exi_106 W = 0 := by
  rw [← FilteredNilpotentGenerators.Is.top (W := W) hB, binary_sum_comm]
  exact PrimeIndexedMeasures.boundary_add_top_eq_zero B

theorem homogeneous_estimate_of_bounded {B : FilteredNilpotentGenerators} {X : characteristic_locus → Γ} (hB : B.Is X) {y : W.M.F} (hy : bou_100 X y) :
    HomogeneousEliminationData (witt_lift_matrix_condition W X) (B.exi_106 W) y := by
  have h := PrimeIndexedMeasures.elimination_of_disjoint (W := W) (PrimeIndexedMeasures.evaluation_of_bounded_parameters hB hy)
  rwa [FilteredNilpotentGenerators.Is.top (W := W) hB] at h

theorem homogeneous_elimination_projection {B : FilteredNilpotentGenerators} {X : characteristic_locus → Γ} (hB : B.Is X) {y : W.M.F} (hy : B.uniform_polynomial_criterion W y) :
    HomogeneousEliminationData (witt_lift_matrix_condition W X) (B.exi_106 W) y := by
  have h := (Mri_100.compatible_ring_filtrations.weighted_condition_iff_elimination (FilteredNilpotentGenerators.adj_100 (W := W) B)).1 (FilteredNilpotentGenerators.local_affine_relation hy)
  rwa [FilteredNilpotentGenerators.Is.top (W := W) hB] at h

theorem bilinear_distance_estimate_1 {B : FilteredNilpotentGenerators} {X : characteristic_locus → Γ} (hB : B.Is X) (hX : Loc X) {α β : W.M.F}
    (hα : HomogeneousEliminationData (witt_lift_matrix_condition W X) (B.exi_106 W) α) (hβ : HomogeneousEliminationData (witt_lift_matrix_condition W X) (B.exi_106 W) β) :
    HomogeneousEliminationData (witt_lift_matrix_condition W X) (B.exi_106 W) (α ⊞₂ β) := by
  exact HomogeneousEliminationData.box (valuation_add_complement_eq_zero hB) hα hβ

theorem pairing_box_add_smul {B : FilteredNilpotentGenerators} {X : characteristic_locus → Γ} (hB : B.Is X) (hX : Loc X) {α β : W.M.F}
    (hα : HomogeneousEliminationData (witt_lift_matrix_condition W X) (B.exi_106 W) α) (hβ : HomogeneousEliminationData (witt_lift_matrix_condition W X) (B.exi_106 W) β) (t : ℝ≥0) :
    matrix_family_bilinear_form α (β ⊞₂ t • witt_lift_matrix_condition W X) = matrix_family_bilinear_form α β + t * matrix_family_bilinear_form α (witt_lift_matrix_condition W X) := by
  exact HomogeneousEliminationData.bilinear_add_smul_right (valuation_add_complement_eq_zero hB) hβ hα t

theorem dist_common_scaled_add {B : FilteredNilpotentGenerators} {X : characteristic_locus → Γ} (hB : B.Is X) (hX : Loc X) {α β : W.M.F}
    (hα : HomogeneousEliminationData (witt_lift_matrix_condition W X) (B.exi_106 W) α) (hβ : HomogeneousEliminationData (witt_lift_matrix_condition W X) (B.exi_106 W) β) (t : ℝ≥0) :
    dist (α ⊞₂ t • witt_lift_matrix_condition W X) (β ⊞₂ t • witt_lift_matrix_condition W X) = dist α β := by
  exact HomogeneousEliminationData.dist_translate_scaled_sum (compatible_pair_smul_1 (valuation_add_complement_eq_zero hB) t) (hα.bilinear_rat_smul_left t) (hβ.bilinear_rat_smul_left t)

end ExtendedRiemannHypothesis_1.IsSaturated_1
