import P.IterateAckLeSucc_M12325
import P.Jump_M35996

namespace w_arith.NatBounds.specialization_absolute_value_bounds
open w_arith.V.EffectiveForm_1

def exists_joint_modular_model (b : ℕ) : ℕ := (b + 2) ^ (b + 2)

theorem joint_model_prime_power_window : Num_100 exists_joint_modular_model := ⟨fun _ _ h => (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _).trans
  (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.add_le_add_right h 2)), fun _ => le_rfl⟩

theorem iterate_jump_le_add (i b : ℕ) : jump_1^[i] exists_joint_modular_model b ≤ _root_.ack (4 + i + 1) (b + 5) :=
  add_comm b 5 ▸ (iterate_jump_le_ack (fun b => (Nat.le_add_right _ _).trans (base_bound_le_ack_iterate b)) i b).trans
    (iterate_ack_le_succ _ 5 b)

end w_arith.NatBounds.specialization_absolute_value_bounds
