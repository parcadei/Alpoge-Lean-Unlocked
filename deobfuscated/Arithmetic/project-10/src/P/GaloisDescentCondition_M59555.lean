module
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M98485

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.DifferentialExactness
open w_arith.exists_symplectic_action_with_shift.Core NumberField

def galois_descent_condition_2 : Prop := ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : IntegralFieldRealization L) (q : ℕ) (y : L),
  Over w q → (∀ h, preserves_valuation_subring w h → h y = y) → ∃ n : ℤ, exists_invariant_of_bounded_degree w q y = n

end w_arith.exists_symplectic_action_with_shift.DifferentialExactness
