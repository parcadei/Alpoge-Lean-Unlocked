import P.LevelOperatorEntry_M54061

open scoped NNReal
namespace w_arith.E.finsupp_integer_weight_compatibility
open w_arith.ConstantTuple_1

theorem fintype_property : paired_variable_tau_le_one := by
  intro ι κ φ _ _ _ n s k x _ l
  have hR : 2 ≤ constantSizeC_1 k := by
    unfold constantSizeC_1
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have hM : ∀ m : ι, paired_coordinate_weight x m ≤ 1 := fun m => by
    unfold paired_coordinate_weight
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast max_le hR (x.1 m).isLt.le
  show level_operator_weight x l ≤ 1
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
  · exact hM m
  · exact le_rfl
  · exact le_rfl
  · exact hM m
  · exact le_rfl

end w_arith.E.finsupp_integer_weight_compatibility
