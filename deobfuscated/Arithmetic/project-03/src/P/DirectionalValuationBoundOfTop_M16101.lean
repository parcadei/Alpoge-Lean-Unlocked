module
public import P.Positivity_M36938
public import P.SquareZeroLiftAlgebraMap_M35192

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion
open MvPolynomial w_arith.V.EffectiveForm_1 Matrix

namespace ConePolynomialSystem
variable {𝒞 : Cone} {g : ℕ} (𝓗 : ConePolynomialSystem 𝒞 g) {S : Type} [CommRing S]

def sum_indexed_coordinate_pair_condition (x v : 𝒞.θ ⊕ 𝒞.η → S) : Prop :=
  ∀ a e e', 𝓗.conjugate_dual_list_criterion x a v e e' = 𝓗.conjugate_dual_list_criterion x a v e' e ∧
    (∀ b, x (.inl b) ^ 2 * 𝓗.conjugate_dual_list_criterion x a v e e' = x (.inl a) ^ 2 * 𝓗.conjugate_dual_list_criterion x b v e e') ∧
    ∀ E₀, aeval x (𝓗.D E₀) * 𝓗.conjugate_dual_list_criterion x a v e e' = ∑ j, 𝓗.exists_torsion_scalar_translate x E₀ e j * 𝓗.conjugate_dual_list_criterion x a v (E₀ j) e'

end ConePolynomialSystem

namespace equivariant_radial_contraction_condition

def grid_derivation_2 (g : ℕ) (t : polynomial_grid g) : Derivation ℂ (relative_polynomial g) (relative_polynomial g) :=
  w_arith.AnalyticHypotheses.Derivation.extend_derivation_1 (w_arith.AnalyticHypotheses.holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1))

def QuotientComplexityBound : Prop := cone_system_principle fun g _ _ T 𝓗 =>
  (∀ E₀ E : Fin g → 𝓗.E, 𝓗.D E₀ ^ g * 𝓗.D E -
      𝓗.D E₀ * (Matrix.of fun i j => 𝓗.D (Function.update E₀ j (E i))).det ∈ T.cone.I) ∧
  (∀ (E₀ : Fin g → 𝓗.E) i j, i ≠ j → 𝓗.D (Function.update E₀ j (E₀ i)) ∈ T.cone.I) ∧
  ∀ a e e', ∑ c, 𝓗.R a e e' c * X (.inl c) ∈ T.cone.I

def grid_derivation_coordinate_pair_condition : Prop := cone_system_principle fun g _ _ T 𝓗 => ∀ t : polynomial_grid g,
  𝓗.sum_indexed_coordinate_pair_condition (fun l => T.ρ (X l)) fun l => grid_derivation_2 g t (T.ρ (X l))

def homogeneous_opposite_map_criterion : Prop := cone_system_principle fun g _ _ T 𝓗 =>
  (∀ t : polynomial_grid g, 𝓗.sum_indexed_coordinate_pair_condition (fun l => T.ρ (X l)) fun l => grid_derivation_2 g t (T.ρ (X l))) →
  ∀ (F : Type) [Field F] [CharZero F] (x : T.cone.θ ⊕ T.cone.η → F), 𝓗.parameter_solution_condition x →
    ∀ v, ConePolynomialSystem.HomogeneousOppositeMap T.cone x v → 𝓗.sum_indexed_coordinate_pair_condition x v

theorem directional_valuation_bound_of_top (h₁ : QuotientComplexityBound) (h₂ : grid_derivation_coordinate_pair_condition) (h₃ : homogeneous_opposite_map_criterion) : equivariant_radial_contraction_condition := by
  intro g M s T R U hM hT hR hU
  obtain ⟨l₁, l₂, l₃⟩ := h₁ g M s T R U hM hT hR hU
  intro F _ _ x hx
  refine ⟨fun E₀ E => ?_, fun E₀ i j hij => ?_, fun a e e' => ?_, fun v wed_100 => ?_⟩
  · have h := hx.1 _ (l₁ E₀ E)
    rw [map_sub, sub_eq_zero, map_mul, map_pow, map_mul, AlgHom.map_det] at h
    exact h
  · exact hx.1 _ (l₂ E₀ i j hij)
  · have h := hx.1 _ (l₃ a e e')
    simpa [ConePolynomialSystem.conjugate_dual_list_criterion, map_sum] using h
  · exact h₃ g M s T R U hM hT hR hU (h₂ g M s T R U hM hT hR hU) F x hx v wed_100

end equivariant_radial_contraction_condition
end w_arith.AbelianHeights_1.GradedOperatorExpansion
