import P.PolynomialSizeBounds_M58000
import P.IntermediateFieldPolynomialConditionHo_M17668
import P.EvalWeightedHomogeneousScale_M80816

section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Field
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V.ParametricPolynomialPresentation
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open Fintype (card)

structure Sized_1 (g : ℕ) (X : FieldWithFinitelyGeneratedSubfield) {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K)
    (w : ι → X.K) : Prop where
  indep : AlgebraicIndependent ℚ y
  base : X.κ = gen c
  top : gen (Sum.elim c w) = ⊤
  card_le : card τ + card γ + card ι + X.s ≤ g
  size : (∀ j, Alg_102 g y (c j)) ∧ (∀ l, Alg_102 g y (w l)) ∧ ∀ i, Alg_102 g y (X.T i)

variable (G : ℕ → ℕ)

end w_arith.V.EffectiveForm_1.Field
