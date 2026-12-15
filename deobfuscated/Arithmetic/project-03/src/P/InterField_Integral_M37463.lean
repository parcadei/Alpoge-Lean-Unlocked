module
public import P.PlaneInterpolationBound_M82382

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

theorem PlaneFunctionFieldPresentation.irreducible {k L : Type} [Field k] [Field L] [Algebra k L] {x y : L} {G : k[X][Y]}
    (h : PlaneFunctionFieldPresentation x y G) : Irreducible G := by
  have := h.finite_dimensional_of_algebraic_subextension
  have hirr : Irreducible (minpoly k⟮x⟯ y) := minpoly.irreducible (IsIntegral.of_finite k⟮x⟯ y)
  rw [h.monic_relation_over_simple_extension] at hirr
  exact h.monic.irreducible_of_irreducible_map _ _ hirr

end w_arith.scalar_extension_condition_1
