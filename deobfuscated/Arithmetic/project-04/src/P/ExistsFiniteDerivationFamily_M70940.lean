import P.ClosedProjectiveEmbedding_M93602
import P.ExistsBoundedAnnihilatorOfAeval_M43443
import P.LinearCoeffOfDerivation_M28527
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedPolynomial_5.ContainsSpecialLinear_1
open AlgebraicCoordinates_1 MvPolynomial Module ValuedFieldExtensions_6
noncomputable section
variable {κ K : Type} [Field κ] [CharZero κ] [Field K] [Algebra κ K] {ν : ℕ} {y : Fin ν → K} {D : Fin ν → Derivation κ K K}

theorem exists_finite_derivation_family (hy : IsTranscendenceBasis κ y) (hD : ∀ a b, D a (y b) = if a = b then 1 else 0) (S₀ : Set K)
    (hS : S₀.Finite) (N j : ℕ) (hj : 0 < j) (x : Fin (ν + 1) → K) (hx : x = Fin.cons 1 y) : ∃ U : Finset (Fin ν → K),
    (∀ u ∈ U, eval_coordinate_pair D u ≠ 0) ∧ ∀ O : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ O) → ∀ c, (∀ a, x a / x c ∈ O) → ∃ u ∈ U,
      (∀ i, O.valuation (u i) = 1) ∧ ∃ T : K →+* ClosedProjectiveEmbedding ν K, (∀ a : κ, T (algebraMap κ K a) = MvPowerSeries.C (algebraMap κ K a)) ∧
        (∀ g, (T g).coeff 0 = g) ∧ (∀ a, has_normalized_inverse_data O N (T (x a / x c)) 1) ∧ (∀ g ∈ S₀, g ∈ O → has_normalized_inverse_data O N (T g) 1) ∧
        1 ≤ O.valuation (exists_theta_relation_polynomials fun a => T (x a / x c)).det ^ j * O.valuation (eval_coordinate_pair D u * x c ^ (ν + 1)) ^ (j + 2 * ν) :=
  ValuedLinearCoordinates.exists_finite_derivation_family hy hD S₀ hS N j hj x hx

end
end ValuedPolynomial_5.ContainsSpecialLinear_1
