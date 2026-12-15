import P.CardCommonZerosLeOfNotDvd_M61888

open scoped NNReal
namespace w_arith.ConstantTuple_1.PolynomialCoordinates_4
open w_arith.E w_arith.E.finsupp_integer_weight_compatibility

variable [Pol_100]

theorem fintype_property : paired_variable_tau_le_one := by
  intro ι κ φ _ _ _ n s k x _ l
  have hR : 2 ≤ Pol_100.sz k := by have := Pol_100.exi_138 k; omega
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

end w_arith.ConstantTuple_1.PolynomialCoordinates_4
