import P.IntegralBasisCoordinateBound_M74238

open ExplicitBounds_1.is_arithmetic_subgroup
namespace NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

def abelian_variety_of_constant_candidate : Prop := ∀ (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (K : faltings_data) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k,
    T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (basis_coordinates_to_algebraic β δ) →
      ∀ x ∈ explicit_constant_candidates T e C δ b, ∃ A : AbelianVariety_2 K, ThetaValueCompatibility b (basis_coordinates_to_algebraic β δ) A ∧
        CompatiblePolynomialPresentation (x.relative_differential_annulus_bound β) A

theorem integral_element_estimate_1 : abelian_variety_of_constant_candidate :=
  fun _ _ _ _ _ _ _ table _ b δ₀ int => (integral_basis_coordinate_bound table δ₀ int _ b).1

end NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle
