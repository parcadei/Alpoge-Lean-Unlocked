module
public import P.DedekindIntegralityCondition_M09629
public import P.ReducedPeriodEntry_M52602
public import P.ExistsGeometricBoundOfGenerators_M03009

@[expose] public section

noncomputable section

namespace Corollaries_1.Curves_1

open Polynomial Finset

theorem polynomial_algebra_condition_3 : exists_differential_model_for_period_entries := by
  intro k K _ _ _ _ 𝓑 ι _ P Y e
  refine ⟨{
    O := ideal_norm_condition_7.exists_lift_of_reduction Y e
    mat := ideal_norm_condition_7.reduction_matrix_representation Y e
    der_100 := fun j _ hf => ideal_norm_condition_7.partial_derivative_mem_lift j hf
    matrix_entry_eq := fun j f => ideal_norm_condition_7.derivative_matrix_eq_map_partial e j f
    adjoin_mem := fun p => ideal_norm_condition_7.kernel_mem_reduction_lift e p
    adjoin_matrix_mem := fun p a b => ideal_norm_condition_7.matrix_entry_mem_adjoin e p a b
    matrix_eq_1 := fun p => ideal_norm_condition_7.trace_matrix_eq_inv_sub e p }, fun p a b => ?_⟩
  have hmem := ideal_norm_condition_7.kernel_mem_reduction_lift (Y := Y) e p
  simp only [DifferentialMatrixModel.exists_local_integral_matrix, hmem, ↓reduceDIte]
  change ideal_norm_condition_7.reduction_matrix_representation Y e (ideal_norm_condition_7.lift_basis_coordinate Y e p) a b = _
  rw [ideal_norm_condition_7.matrix_expansion_dual, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, ideal_norm_condition_7.generator_matrix_entry]
  rw [reduced_period_entry, map_div₀, map_sum, map_sub, AlgHom.commutes, div_eq_inv_mul]
  congr 1
  · rw [← map_natCast (algebraMap k P.L)]
  · refine sum_congr rfl fun l _ => ?_
    rw [map_mul, AlgHom.commutes, ← map_natCast (algebraMap k P.L), aeval_algebraMap_apply_eq_algebraMap_eval]

end Corollaries_1.Curves_1
