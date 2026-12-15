import P.InvariantSiegelFamily_M53115

namespace w_arith.HeightTransfer_1

open PolynomialLinearAlgebra_1 PolynomialLinearAlgebra_1.Cone PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition

def integrally_closed_of_smooth_domain : Prop := ∀ (B : Type) [CommRing B] [IsDomain B] [IsLocalRing B] [Algebra ℚ B]
  [Algebra.EssFiniteType ℚ B] [Algebra.FormallySmooth ℚ B], IsIntegrallyClosed B

def generic_zero_with_trdeg_bound : Prop := ∀ (K : Type) [Field K] (B : Subring K), IsNoetherianRing B → IsIntegrallyClosed B →
  IsFractionRing B K → ∀ x ∉ B, ∃ O : Subring K, B ≤ O ∧ (∀ y : K, y ∈ O ∨ y⁻¹ ∈ O) ∧
    (∀ y ∈ O, ∃ b ∈ B, ∃ s ∈ B, s ≠ 0 ∧ s⁻¹ ∈ O ∧ y = b * s⁻¹) ∧ x ∉ O

def mem_base_ring_of_valuation_tests : Prop := ∀ (n : ℕ) (X : Mie_100 n) (A : Subalgebra ℚ X.K), A.FG → Algebra.FormallySmooth ℚ A →
  IsFractionRing A X.K → (∀ i, X.τ i ∈ A) → (∀ i, ∀ w ∈ A, X.D i w ∈ A) → ∀ φ ∉ A, ∃ O : ValuationSubring X.K,
    IsDivisorial_1 n O ∧ (∀ w ∈ A, w ∈ O) ∧ φ ∉ O ∧ ∀ u, ((∀ l, O.valuation (u l) = 1) → derivation_height X.D u ∈ O) ∧
      ∀ π, O.valuation π < 1 → π * derivation_height X.D u ∈ O

def valuation_integrality_reduction_1 : Prop := integrally_closed_of_smooth_domain → generic_zero_with_trdeg_bound → divisorial_derivation_height_criteria → mem_base_ring_of_valuation_tests

end w_arith.HeightTransfer_1
