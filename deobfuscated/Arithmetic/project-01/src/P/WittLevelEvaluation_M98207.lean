import P.MulMemOfAddWeights_M18128
import P.AdKernelStable_M60490
import P.ExistsJointModularModel_M21343
import P.ExistsUniformTraceBound_M57288

namespace NumberFieldEmbeddings_1

open Matrix MatrixSubmodules_4 Module

theorem witt_level_evaluation : SmallIntegerFamily := by
  refine ⟨trace_matrix_size_bound, by unfold trace_matrix_size_bound; fun_prop, fun κ _ _ j E N hN h hF T hT => ?_⟩
  obtain ⟨_, hs⟩ := h.exists_adjoint_star_ring
  let i : integral_matrix_subring j →ₗ[ℤ] Matrix κ κ ℤ := (integral_matrix_subring j).subtype.toAddMonoidHom.toIntLinearMap
  have hi : Function.Injective i := Subtype.val_injective
  have : Module.Finite ℤ (integral_matrix_subring j) := .of_injective i hi
  have : Module.IsTorsionFree ℤ (integral_matrix_subring j) := hi.moduleIsTorsionFree i (map_smul i)
  obtain ⟨n, hn, hx⟩ := (hF.uniform_integral_matrix_bound_1 h hs).exists_smul_mem_bounded_closure (h.integral_matrix_positive_trace hs) (by simpa using hN)
    ((LinearMap.finrank_le_finrank_of_injective hi).trans (by
      rw [finrank_matrix, finrank_self, mul_one, sq]
      exact Nat.mul_le_mul hN hN)) ⟨T, hT⟩
  refine ⟨n, hn, ?_⟩
  have := AddSubgroup.mem_map_of_mem (integral_matrix_subring j).subtype.toAddMonoidHom hx
  rw [AddMonoidHom.map_closure] at this
  refine AddSubgroup.closure_mono ?_ this
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨y.2, le_of_eq_of_le ?_ hy⟩
  change (y.1 * (E⁻¹ * y.1ᵀ * E)).trace = ((star y).1 * y.1).trace
  rw [mul_assoc, ← hs, nonsing_inv_mul_cancel_left _ _ h.matrix_sum_identity, trace_mul_comm]

end NumberFieldEmbeddings_1
