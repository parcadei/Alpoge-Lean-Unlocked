import P.IterateAckLeSucc_M12325

namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open w_arith.V.EffectiveForm_1

theorem iterate_jump_le_ack_3 (b : ℕ) : jump_1^[15] (jump_1^[8] (baseBound_1 E.constantZero_1 blockSize_1)) b ≤ ack 28 (b + 5) := by
  rw [← Function.iterate_add_apply, Nat.add_comm b]
  exact (iterate_jump_le_ack base_bound_le_ack_iterate 23 b).trans (iterate_ack_le_succ 27 5 b)

end w_arith.scalar_extension_condition_1.EffectiveForm_1
