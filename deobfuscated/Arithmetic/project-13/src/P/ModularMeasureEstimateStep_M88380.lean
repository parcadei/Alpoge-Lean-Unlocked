import P.CoprimeSumHypotheses_M25581
import P.ExLeExpMul_M88908
import P.NegMulErrorBound_M34694
import P.EvalAppendRenameRight_M50171
import P.EventuallySiegelFamilyEstimate_M71891
import P.TransferOfAlgebraicIndependentImages_M57946

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
variable [w_arith.Pri_100.Ari_100]
open MetricCone
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n C₀ : ℕ} (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀)
include hA h₀
set_option linter.unusedSectionVars false in
theorem _root_.w_arith.Pri_100.modular_measure_estimate_zero (C₁ : ℝ) (a : ℕ) :
    w_arith.Pri_100.modular_measure_estimate d n C₀ C₁ 0 a 0 := by
  filter_upwards [w_arith.Pri_100.eventually_pos_and_antitone,
    w_arith.Pri_100.eval_threshold_atom 0 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))] with s ⟨pos, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.exists_bounded_local_ideal_expansion hA).mono (by linarith) (by simp),
      hol_101.pri_100 (pos a).le fun p E hE => ?_⟩
  beta_reduce
  rw [(𝒮 p).T.residue_sum_zero_index E hE.1, EquivariantResidueModel.relation_at_zero]
  exact ((residue_map_preserves_invariants p.1 0).2.trans prime_local_map_zero).trans_le (pos a).le
end Ari_102.PrimeLocalAnalysis
