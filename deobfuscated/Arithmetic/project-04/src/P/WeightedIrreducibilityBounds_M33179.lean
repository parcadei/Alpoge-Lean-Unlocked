import P.Core_M92971
import P.ExplicitConstantsForm_M57616
import P.TransferInvariantValuationPredicate_M90883
import P.NumberFieldCoordinateConditions_M34253
import P.Core_M10333
import P.ContDiffAtComplexLinearApply_M26042
import P.ExistsUniformLocalOscillationBound_M55993
import P.DerivationAevalChainRule_M73753
import P.IsIntegralOfPrimeLocalTests_M07877
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField ValuedFieldExtensions_6 E291425 FieldCoordinates_2 IntegralPolynomials.EffectiveForm_1
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace IntegralPolynomialRelations_3

def ZeroFreePolydisc {σ : Type} (g : ℕ) (P : MvPolynomial σ base_field) : Prop := P.totalDegree ≤ g ∧ ∀ m, NormalizedWeightCoordinates g (P.coeff m)
def ideal_degree_condition {σ : Type} (g : ℕ) (I : Ideal (MvPolynomial σ base_field)) : Prop := I = Ideal.span {P ∈ I | ZeroFreePolydisc g P}
def bounded_ideal_complexity {σ k : Type} [Field k] (g : ℕ) (I : Ideal (MvPolynomial σ k)) : Prop := I = Ideal.span {P ∈ I | P.totalDegree ≤ g}
def ideal_tuple_condition {Ω τ : Type} [Field Ω] [Algebra base_field Ω] (y : τ → Ω) (g : ℕ) (a : Ω) : Prop :=
  ∃ P : MvPolynomial (Option τ) base_field, P ≠ 0 ∧ P.totalDegree ≤ g ∧ aeval (fun o => o.elim a y) P = 0
section
variable {σ K K' : Type} [Field K] [Algebra base_field K] [Field K'] [Algebra base_field K'] (g : ℕ)
def RelativelyClosedPullbackField [Fintype σ] (a : σ → K) : Prop := card σ ≤ g ∧ ideal_degree_condition g (eval_eq_zero_of_mapped_theta_vanishing base_field a)
def quadratic_form_smul_sub (w : σ → K) (a : K) : Prop := ∃ p q, ZeroFreePolydisc g p ∧ ZeroFreePolydisc g q ∧ aeval w q ≠ 0 ∧ aeval w q * a = aeval w p
def WeightedIrreducibilityBounds (z : σ → K) (z' : σ → K') : Prop := ∀ P, ZeroFreePolydisc g P → (aeval z P = 0 ↔ aeval z' P = 0)
def HasBoundedRelationComplexity (S : Set (σ → K)) : Prop := ∀ z z', WeightedIrreducibilityBounds g z z' → z ∈ S → z' ∈ S
def BoundedCentralizerWitness (p : Ideal (MvPolynomial σ base_field)) (z : σ → K) : Prop := p ≤ eval_eq_zero_of_mapped_theta_vanishing base_field z ∧ ∀ P, ZeroFreePolydisc g P → aeval z P = 0 → P ∈ p
end
def recursive_weight_bound {ι : Type} [Fintype ι] (a : ι → base_field) : ℝ≥0∞ := ENNReal.ofReal (affineHeight_1 a)
section
end

end IntegralPolynomialRelations_3
