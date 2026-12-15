module

public import P.FiniteGroupNormCondition_M55825

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open scoped Classical

open Module


theorem character_mul_induced_trivial {G : Type*} [Group G] [Fintype G] {V : Type*}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (H : Subgroup G) (g : G) :
    ρ.character g * subgroup_character_value_1 H 1 g = induced_function_condition H (fun h => ρ.character (h : G)) g := by
  have hc : ∀ x : G, ρ.character (x⁻¹ * g * x) = ρ.character g := by
    intro x; rw [mul_assoc, Representation.char_mul_comm, mul_inv_cancel_right]
  simp only [subgroup_character_value_1, induced_function_condition, MonoidHom.one_apply, Units.val_one]
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp [hc]

end ExtendedRiemannHypothesis_1
