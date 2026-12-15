module

public import P.PairedIntegralsEqDiagonal_M44762
public import P.DistLeOfObservableFamilyClose_M80661
import P.UniformizationRowSum_M01645
import P.FiniteCoordinateProjectionDependsOn_M36749

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.IsSaturated_1.LocalResidueLowerBound
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem valuation_matrix_cone_translate (hW : com_125.pri_102) {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, com_125.nonnegative_function_family_bound n (a α))
    (t : ℝ≥0) {Z : characteristic_locus → σ → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) :
    mem_polar_cone_1 (com_125.Cone.homogeneous_mem_span_of_degree_gt S n a Z ⊞₂ t • witt_lift_matrix_condition W Z) := by
  have hx : mem_polar_cone_1 (com_125.Cone.homogeneous_mem_span_of_degree_gt S n a Z) := (com_125.Cone.equivariant_of_nonnegative_bounds S ha).2 Z int_109
  have hf : bou_100 Z (com_125.Cone.homogeneous_mem_span_of_degree_gt S n a Z) := com_125.Cone.bounded_parameter_of_uniform S ha int_109
  rcases eq_or_ne t 0 with rfl | ht
  · rw [MetricCone.nnreal_zero_smul, box_zero_eq_top]
    exact hx
  · have hd := PrimeMeasureTheory_1.admissible_polar_pair_of_bounded (W := W) int_109 ⟨hx.smul t⁻¹, (box_cone_and_is_closed_of_bounded_parameters Z).1.smul t⁻¹ _ hf⟩
    have h := hd.box.smul t
    rwa [smul_metric_cone_box, smul_smul, mul_inv_cancel₀ ht, one_smul] at h

end ExtendedRiemannHypothesis_1.IsSaturated_1.LocalResidueLowerBound
