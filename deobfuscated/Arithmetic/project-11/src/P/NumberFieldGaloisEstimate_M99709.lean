import P.AbsoluteValueOfGaloisModel_M25305

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.bounded_directional_polynomial_tests
open IntermediateField

theorem number_field_galois_estimate : galois_target_enumerating_embeddings := by
  intro F _ _ d hd
  have : Nonempty (F →ₐ[ℚ] AlgebraicClosure ℚ) := ⟨IsAlgClosed.lift⟩
  let K := normalClosure ℚ F (AlgebraicClosure ℚ)
  have : NumberField K := ⟨⟩
  have hc : Fintype.card (F →ₐ[ℚ] K) = d :=
    hd ▸ AlgHom.card_of_splits ℚ F K IsNormalClosure.splits
  exact ⟨K, inferInstance, inferInstance, inferInstance, ⟨(Fintype.equivFinOfCardEq hc).symm⟩⟩

end ExplicitBounds_1.NumberFieldPolynomials_7.bounded_directional_polynomial_tests
