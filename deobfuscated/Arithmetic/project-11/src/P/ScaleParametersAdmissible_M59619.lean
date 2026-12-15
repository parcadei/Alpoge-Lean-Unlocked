import P.BoundedAdjointLattice_M66795
import P.WittCoordinateLift_M64596

noncomputable section
namespace w_arith.PrimeSumEstimates
open Ari_102 w_arith.E

variable {T : FiniteVariableData} {s : Pri_101.RationalUltrascale} {m : ℕ}

theorem scale_parameters_admissible (h : PrimeListAlgorithms.CubicSplittingHeightData T s m) : ExplicitBounds_1.determinant_system_condition.AdmissibleScaleParameters T s m :=
  ⟨h.wf, h.tau, h.k, h.A, h.e, h.N, h.index_mem⟩

def valued_lattice_realization {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : ExplicitBounds_1.determinant_system_condition.AlmostSuperadditiveObservable T s m dp w ε) : PrimeListAlgorithms.ValuedLatticeRealization T s m dp w ε where
  𝔏 := L.carrier
  rk := L.rank_eq_1
  val := L.value
  Ψ := L.slope
  io := L.input_output_data
  reindex_sigma_of_admissible := L.reindex_sigma
  pairing_eval_nonneg := L.lower_bound_eq
  reindexed_sum_le_depth_mul_rel := L.measure_bound_2
  reindexed_sum_triangle := L.auxiliary_measure_bound
  sup_le_add := L.measure_le
  inf_le_add := L.measure_bound_eq
  top := L.height_bound_of_mul_le
  configuration_mem_of_cases := L.matrix_bound_eq
  eq_zero_of_mem_kernel := L.matrix_eq_zero
  con := L.continuity
  bound_le_norm_mul_pow := L.liouville

def determinant_superadditive_observable {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : PrimeListAlgorithms.ValuedLatticeRealization T s m dp w ε) : ExplicitBounds_1.determinant_system_condition.AlmostSuperadditiveObservable T s m dp w ε where
  carrier := L.𝔏
  rank_eq_1 := L.rk
  value := L.val
  slope := L.Ψ
  input_output_data := L.io
  reindex_sigma := L.reindex_sigma_of_admissible
  lower_bound_eq := L.pairing_eval_nonneg
  measure_bound_2 := L.reindexed_sum_le_depth_mul_rel
  auxiliary_measure_bound := L.reindexed_sum_triangle
  measure_le := L.sup_le_add
  measure_bound_eq := L.inf_le_add
  height_bound_of_mul_le := L.top
  matrix_bound_eq := L.configuration_mem_of_cases
  matrix_eq_zero := L.eq_zero_of_mem_kernel
  continuity := L.con
  liouville := L.bound_le_norm_mul_pow

end w_arith.PrimeSumEstimates
