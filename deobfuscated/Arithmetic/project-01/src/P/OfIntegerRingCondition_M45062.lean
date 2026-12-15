import P.ExistsJointModularModel_M14127
import P.PowDvdOfMemSupSpan_M86864
import P.ExplicitInequalities_M86570

namespace AbelianSetting_1

open w_arith.V.EffectiveForm_1 w_arith.NatBounds NumberFieldEmbeddings_1

def lang_silverman_ackermann_bounds : Prop := height_representation_and_dense_point_condition ∧ (lang_silverman_height_bound fun g d => _root_.ack 9 (g + d + 5)) ∧
  (binary_growth_condition fun g d => _root_.ack 9 (g + d + 5)) ∧ uniform_lang_silverman_bound fun g d => _root_.ack 9 (g + d + 5)

theorem of_integer_ring_condition (h : exponential_integrability_flag_lifting.integer_ring_condition) : lang_silverman_ackermann_bounds := by
  obtain ⟨differential_membership_iff, named, sizes, mono⟩ := h
  have good := specialization_absolute_value_bounds.joint_model_prime_power_window
  have low := specialization_absolute_value_bounds.iterate_jump_le_add 4
  generalize specialization_absolute_value_bounds.exists_joint_modular_model = K at good low
  obtain ⟨a, b, c, -⟩ := named (fun t n => jump_1 K (n + t)) (fun t n => jump_1 K (n + t)) (NaturalNumber.pow_dvd_of_mem_sup_span good)
  have le (g d : ℕ) := ((sizes _ _).2 (jump_1 K) good.jump_1 (fun t n => (congrArg (jump_1 K) (add_comm n t)).le)
    (fun t n => (congrArg (jump_1 K) (add_comm n t)).le) g d).trans (low _)
  exact ⟨differential_membership_iff, (mono _ _ le).1 a, (mono _ _ le).2.1 b, (mono _ _ le).2.2.1 c⟩

end AbelianSetting_1
