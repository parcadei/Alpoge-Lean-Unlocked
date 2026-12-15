import P.Core_M92971
import P.Core_M10333
import P.ContDiffAtComplexLinearApply_M26042
import P.ExistsUniformLocalOscillationBound_M55993
import P.DerivationAevalChainRule_M73753
import P.IsIntegralOfPrimeLocalTests_M07877

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace AlgebraicCoordinates_1.arithmetic_valuation_hypothesis_3
open MvPolynomial NumberField Filter IntermediateField ValuedFieldExtensions_6 E291425
open IntegralPolynomials.EffectiveForm_1 (Bounded_1)
theorem sum_smul_pderiv_variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (x v : ι → F) (k : ι) (c : F) :
    ∑ l, v l * (aeval x (pderiv l (X k : MvPolynomial ι ℤ)) * c) = v k * c := by
  rw [Finset.sum_eq_single k (fun l _ h => by rw [pderiv_X_of_ne h.symm]; simp) (by simp), pderiv_X_self]; simp

section
open Module IntegralPolynomials.EffectiveForm_1
end

variable {Ω : Type} [Field Ω]
theorem value_direct_sum_ge_log_card {R τ : Type} [CommRing R] [Algebra R Ω] [Fintype τ] (D : Derivation R Ω Ω) (ξ : τ → Ω)
    (P : MvPolynomial τ ℤ) : D (aeval ξ P) = ∑ l, D (ξ l) * aeval ξ (pderiv l P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [algHom_C, eq_intCast (algebraMap ℤ Ω), Derivation.map_intCast]
    simp only [pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    have := sum_smul_pderiv_variable ξ (fun l => D (ξ l)) k (aeval ξ p)
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, map_add, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, mul_comm (aeval ξ p), this, mul_left_comm (ξ k)]
    exact add_comm _ _

end AlgebraicCoordinates_1.arithmetic_valuation_hypothesis_3
