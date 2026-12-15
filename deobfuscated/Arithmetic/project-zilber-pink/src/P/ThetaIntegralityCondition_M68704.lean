import P.WittCoordinateLift_M25747

set_option autoImplicit false
namespace finite_scale_index.ClosedProjectiveEmbedding
open finite_scale_index.BinaryPolynomial_1
def theta_integrality_condition : Prop := ∀ (r q : ℕ) (a : ℂ) (O : ValuationSubring ℂ), IsAlgebraic ℚ a → a ≠ 0 → mem_and_fixed_by_compatible_automorphisms r a → q.Prime → ¬ q ∣ r →
  O.valuation (q : ℂ) < 1 → ∃ t : ℤ, O.valuation a = O.valuation (q : ℂ) ^ t
def theta_prime_valuation_condition : Prop := ∀ (S : DerivationEmbeddingInvariance) (D : IsHypersurfacePresentation) (g : ℕ) U ρ σ y u (τ : SiegelGeometry.WittCoordinateLift g) v, Real D U ρ y τ → (S.C D).GaloisLevelCompatibility σ y y u →
  SiegelGeometry.GaloisLevelCompatibility σ τ τ v → SiegelGeometry.congruent_at_prime 3 (v 3) 1 → FiltrationPairAgreement U ρ u v
end finite_scale_index.ClosedProjectiveEmbedding
