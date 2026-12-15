import P.Core_M92971
import P.ExistsRingMapsWithNilpotentImages_M51845
import P.ProjectiveEndomorphismLowerBound_M01022
import P.ArithmeticAction_M38740
import P.PolynomialExpressionBoundMapOfMonomial_M44092
import P.Core_M10333
import P.ContDiffAtComplexLinearApply_M26042
import P.ExistsUniformLocalOscillationBound_M55993
import P.DerivationAevalChainRule_M73753
import P.IsIntegralOfPrimeLocalTests_M07877
import P.ExistsIntermediateFieldWithIndepGenera_M40590
import P.ExistsAlgClosedValuationExtension_M97280
import P.ArithmeticAction_M12807
import P.ErdosSzemerediConjecture_M99711
import P.BlockDiagonalAdjoint_M90961
import P.EmbeddingParameterCondition_M94429
import P.ExistsBoundedAnnihilatorOfAeval_M43443
import P.ArithmeticAction_M01580
import P.RationalFunctionDerivationIdentity_M40084
import P.ExistsFiniteDerivationFamily_M70940
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArithmeticPolynomials_5.B
open MvPolynomial IntermediateField Module ValuedFieldExtensions_6 E291425 AlgebraicCoordinates_1 ValuedPolynomial_5.ContainsSpecialLinear_1 IntegralPolynomials.EffectiveForm_1 IntegralPolynomials.IntegralPolynomialCoordinates Height
open Fintype (card)
noncomputable section

def siegel_family_number_field_valuation_condition : Prop := ∀ (γ ι κ : Type) [Fintype ι] [Fintype κ] (M g : ℕ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ M →
  (∀ i, Bounded_1 g (Y i)) → (∀ (Ω : Type) [Field Ω] [CharZero Ω] (c : γ → Ω), mv_polynomial_family_specialization Y c → ¬ AlgebraicIndependent ℚ c) →
  ∃ μ : MvPolynomial γ ℤ, μ ≠ 0 ∧ Bounded_1 (integrality_degree_bound_2 M g) μ ∧
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] (c : γ → Ω), mv_polynomial_family_specialization Y c → aeval c μ = 0
def number_field_valuation_condition_129 : Prop := ∀ (F τ : Type) [Field F] [CharZero F] (t : τ → F) (a : F) (k : ℕ), ¬ Exceptional_1 k t → Alg_102 k t a →
  ∃ ρ : MvPolynomial (Option τ) ℤ, Bounded_1 (2 ^ k * k) ρ ∧ aeval (fun o => o.elim a t) ρ = 0 ∧
    aeval (fun o : Option τ => o.elim a t) (pderiv none ρ) ≠ 0
def finite_valuation_condition_4 : Prop := ∀ (σ : Type) [Fintype σ] (e : ℕ), {H : MvPolynomial σ ℤ | Bounded_1 e H}.encard ≤ (T 8 (e + card σ) : ℕ)
def Inv_100 {L τ κ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L) : Prop :=
  AlgebraicIndependent ℚ y ∧ card τ + card κ ≤ g ∧ ∀ l, Alg_102 g y (w l)
def alg_of_size_of_invariant_siegel_quot : Prop := ∀ (L τ κ : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L) (a : L),
  Inv_100 g y w → Quo_100 g w a → Alg_102 (T 8 g) y a
def bounded_relation_of_valuation_cover : Prop := ∀ (L τ κ : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L), Inv_100 g y w →
  (∀ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) → ∃ l, 1 ≤ O.valuation (w l)) →
    ∃ R : MvPolynomial κ ℤ, Bounded_1 (T 20 g) R ∧ aeval w R = 0 ∧ R.coeff 0 ≠ 0

end
end ArithmeticPolynomials_5.B
