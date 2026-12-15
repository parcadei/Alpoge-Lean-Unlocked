import P.NumberFieldPolynomialProperty_M65210

open scoped NNReal
namespace ExplicitBounds_1.FinitePolynomialData

variable [Pol_100]

theorem finite_nonnegative_weight_bound : polynomial_relation_condition_52 := by
  intro ι κ φ _ _ _ n s k x _ l
  have hR : 2 ≤ Pol_100.sz k := by have := Pol_100.exi_138 k; omega
  have hM : ∀ m : ι, coordinate_norm x m ≤ 1 := fun m => by
    unfold coordinate_norm
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast max_le hR (x.1 m).isLt.le
  show prime_family_weight x l ≤ 1
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
  · exact hM m
  · exact le_rfl
  · exact le_rfl
  · exact hM m
  · exact le_rfl

end ExplicitBounds_1.FinitePolynomialData
