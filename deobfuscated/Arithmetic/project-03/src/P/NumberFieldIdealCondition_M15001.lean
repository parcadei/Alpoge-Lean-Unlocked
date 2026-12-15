import P.ExistsNormalizedGenericPoint_M58505
import P.WittCoordinateLift_M77920

namespace NumberFieldEmbeddings_1

open NumberField Height Matrix Module Real Eff_100

def number_field_ideal_condition_6 : Prop := ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k : ℕ, k ≠ 0 → ∃ (D : ℕ) (C : ℝ),
  ∀ (K : Equ_100) [NumberField K] (X : Abe_100 K) (S : Finset (Pad_200 K)) (σ : K →+* ℂ) (U : _) (t : Fin (dim X) → _)
    (u : _ →+ WittCoordinateLift X σ) (Ω N : Matrix (Fin (dim X)) (Fin (dim X)) ℂ), finrank ℚ K ≤ d → dim X = g →
    (∀ w ∉ S, iterated_derivative_bound X w) → AbelianUniformizationCondition (U := U) t u → ComplexArithmetic.K.Adj_101 Ω → N.det ≠ 0 →
    (∀ v, u (N *ᵥ v) = 0 → ∃ m : _ ⊕ Fin (dim X) → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
    (∀ m : _ ⊕ Fin (dim X) → ℤ, k • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
    ∃ (L : Equ_100) (_ : NumberField L) (z : AlgebraicPeriodData (dim X) M L), z.Ω = Ω ∧ finrank ℚ L ≤ D ∧
      2 * (logHeight z.y / finrank ℚ L) ≤
        (g + ε) * ((∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)|) / finrank ℚ K) + C

end NumberFieldEmbeddings_1
