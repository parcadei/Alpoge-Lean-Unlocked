import P.ArithmeticAction_M12807
import P.AevalPderivPolynomialAeval_M68069
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedPolynomial_5.ContainsSpecialLinear_1
open AlgebraicCoordinates_1 MvPolynomial Module ValuedFieldExtensions_6
noncomputable section
variable {ν : ℕ} {L : Type} [Field L] (O : ValuationSubring L)

abbrev ClosedProjectiveEmbedding (ν : ℕ) (L : Type) : Type := MvPowerSeries (Fin ν) L
def has_normalized_inverse_data (K : ℕ) (p : ClosedProjectiveEmbedding ν L) (t : O.ValueGroup) : Prop := ∀ α : Fin ν →₀ ℕ, α.degree ≤ K → O.valuation (p.coeff α) ≤ t
def IndependentResidueFamily (P : EmbeddingParameters L ν) (t : O.ValueGroup) : Prop := ∀ α, O.valuation (P.coeff α) ≤ t
def exists_theta_relation_polynomials (ξ : Fin (ν + 1) → ClosedProjectiveEmbedding ν L) : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L :=
  .of fun a => Fin.cons ((ξ a).coeff 0) fun i => (ξ a).coeff (Finsupp.single i 1)
structure PowerSeriesFrobeniusLift (Φ : Fin (ν + 1) → EmbeddingParameters L ν) (K j : ℕ) (e : O.ValueGroup) (ξ : Fin (ν + 1) → ClosedProjectiveEmbedding ν L) (β : L) : Prop where
  ne : (exists_theta_relation_polynomials ξ).det ≠ 0
  beta_ne_zero_1 : β ≠ 0
  int : ∀ a, has_normalized_inverse_data O K (ξ a) 1
  phi : ∀ a, has_normalized_inverse_data O K (aeval ξ (Φ a)) (O.valuation β)
  one_le : 1 ≤ e
  integral_and_residue_independent : ∀ a, IndependentResidueFamily O (C β⁻¹ * Φ a) e
  high : ∀ (P : EmbeddingParameters L ν) (n : ℕ), IndependentResidueFamily O P (e ^ n) → ∀ α : Fin ν →₀ ℕ, n * j < α.degree → α.degree ≤ K →
    O.valuation ((aeval ξ P).coeff α) ≤ 1
  dual : ∀ (a : Fin (ν + 1)) (α : Fin ν →₀ ℕ), j < α.degree → α.degree ≤ K →
    O.valuation (∑ b, (exists_theta_relation_polynomials ξ)⁻¹ a b * (ξ b).coeff α) ≤ 1
section
open Classical
variable {n b : ℕ} (g : Basis (ExtendedLieSubalgebraData ν (8 * n + b)) L (homogeneousSubmodule (Fin (ν + 1)) L (8 * n + b)))
def FinitePlacePairing (a : ℕ) (ξ : Fin (ν + 1) → ClosedProjectiveEmbedding ν L) (β : L) : L :=
  (Matrix.of fun α γ : ExtendedLieSubalgebraData ν (8 * n + b) => β⁻¹ ^ a * (aeval ξ (g α : EmbeddingParameters L ν)).coeff γ.1).det
end

end
end ValuedPolynomial_5.ContainsSpecialLinear_1
