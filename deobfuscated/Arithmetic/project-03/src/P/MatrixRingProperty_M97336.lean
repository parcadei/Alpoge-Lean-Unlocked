module

public import P.IsEtalePolynomialPresentation_M94985

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

open Matrix

theorem matrix_ring_property_1 : polynomial_transfer_principle := by
  intro g n n' r ι B S R K J L A _ _ _ _ _ _ _ 𝒟 μ y β γ u N
  simp only [ApproximateRootTranslations.TranslationTestFamily.principal_minor_matrix]
  set w : Fin r → L → A := fun b => μ.specialization_at_marked_point y (𝒟.translation_linear_map (μ.func (β b)))
  have h : (Matrix.of fun i j : Fin g ⊕ Fin r => Sum.elim (fun a => ∑ c, N c a • u c) w j (γ i)) =
      (Matrix.of fun i j : Fin g ⊕ Fin r => Sum.elim u w j (γ i)) * fromBlocks N 0 0 1 := by
    ext i (a | b)
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_apply, mul_comm]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  rw [h, det_mul, det_fromBlocks_zero₂₁, det_one, mul_one, mul_comm]

end w_arith.AbelianHeights_1.valuation_level_condition
