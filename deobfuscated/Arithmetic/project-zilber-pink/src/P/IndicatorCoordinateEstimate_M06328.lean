module
public import P.ExistsAffineSectionOfDerivationNeZero_M10656
public import P.PolynomialPairIndexOneX_M45975
public import P.BinarySumComm_M19347

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.ContinuousPrimeMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1

variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} (B : NormalizedActionData p M)

theorem indicator_coordinate_estimate {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal)
    (N : Finset (OnePoint (ZMod p))) (ω β : OnePoint (ZMod p) → ℝ≥0) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, AlgebraicCoordinateData B γ (y v)) (s : OnePoint (ZMod p)) :
    real_place_factor p N (fun v => (ω v • ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B γ v ⊞₂ β v • ContinuousMeasureTheory_1.V B γ) ⊞₂ y v) s =
      (projective_weight_sum_2 N ω • change_box_modulus B γ (weighted_point_map N ω s) ⊞₂ real_place_factor p N y s) ⊞₂
        (∑ v ∈ N, (ω v * (1 / 2) + β v)) • ContinuousMeasureTheory_1.V B γ := by
  have hV : Mri_100.compatible_ring_filtrations (V B γ) (V' B γ) := compatible_vector_covector_pair B hγ
  have h_loc_1720 : ∀ (a : ℝ≥0) u, MetricCone.HomogeneousEliminationData (V B γ) (V' B γ) (a • change_box_modulus B γ u) := fun a u =>
    homogeneous_elimination_smul_2 (homogeneous_elimination_transforms B hγ hγ u).1 a
  have hA : ∀ v ∈ N, (ω v • ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B γ v ⊞₂ β v • ContinuousMeasureTheory_1.V B γ) ⊞₂ y v =
      (ω v • change_box_modulus B γ v ⊞₂ y v) ⊞₂ (ω v * (1 / 2) + β v) • ContinuousMeasureTheory_1.V B γ := by
    intro v wed_100
    rw [← (change_box_add_half B hγ v).1, smul_metric_cone_box, smul_smul, ContinuousWeights.add_smul_same_direction]
    exact add_smul_right_comm hV (h_loc_1720 _ v) (AlgebraicCoordinateData.homogeneous_elimination_transforms hγ (hy v wed_100)) _
  rw [real_place_factor_congr_1 N s hA,
    real_place_factor_reindex hV (fun v wed_100 => homogeneous_elimination_add hV (h_loc_1720 _ v) (AlgebraicCoordinateData.homogeneous_elimination_transforms hγ (hy v wed_100)))]
  congr 1
  unfold real_place_factor
  have h := projective_filtration_weight_bound p (pairing_singleton_eq_integral B) (measure_structure_of_indicator (B := B) hγ hI) N
    (fun u => y (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) u)) (fun v wed_100 => by simpa using AlgebraicCoordinateData.frame_representative_modulus_identity hγ (hy v wed_100)) ω
    (fun u => ω (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) u)) (fun v _ => by simp) s
  simpa using h

end com_125.Cone.ContinuousPrimeMeasures
