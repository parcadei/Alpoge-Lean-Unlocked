module
public import Mathlib

@[expose] public section
namespace w_arith.MonotoneChainCompleteness.valuation_support_bound_1

private theorem algebraic_independent_bot_iff_rat {K ι : Type} [Field K] [CharZero K] (y : ι → K) :
    AlgebraicIndependent (⊥ : IntermediateField ℚ K) y ↔ AlgebraicIndependent ℚ y :=
  algebraicIndependent_ringHom_iff_of_comp_eq (x := y)
    ((IntermediateField.botEquiv ℚ K).symm.toRingEquiv) (RingHom.id K) Function.injective_id
    (RingHom.ext_rat _ _)

theorem transcendence_basis_bot_iff {K ι : Type} [Field K] [CharZero K] (x : ι → K) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ K) x ↔ IsTranscendenceBasis ℚ x := by
  simp only [IsTranscendenceBasis, AlgebraicIndepOn, algebraic_independent_bot_iff_rat]

end w_arith.MonotoneChainCompleteness.valuation_support_bound_1
