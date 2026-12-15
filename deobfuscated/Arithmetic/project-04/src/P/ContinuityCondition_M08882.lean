import P.NumberFieldCoordinateConditions_M81945

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1

def BoundaryClosedFlags.boundary_flag_weight_condition {X : Type} [TopologicalSpace X] {n k d : ℕ} (U : BoundaryClosedFlags X n) (y : X → GaloisEquivariantPlaneData k d)
    (ψ θ : X → ℝ) : Prop := ∀ σ, U.matrix_orbit_condition σ →
  (∃ N e u, GaloisEquivariantPlaneData.IntegralProjectiveFamily (y ∘ σ) N e u ∧ ¬GaloisEquivariantPlaneData.analytic_curve_condition_1 u ∧ complex_pullback_growth_condition σ ψ (e / N) ∧
    (e = 0 → (u 0).RelatedMatrixImages → complex_pullback_growth_condition σ θ 0)) ∧
  (complex_pullback_growth_condition σ θ 0 → ∃ N u, GaloisEquivariantPlaneData.IntegralProjectiveFamily (y ∘ σ) N 0 u ∧ ¬GaloisEquivariantPlaneData.analytic_curve_condition_1 u ∧ (u 0).RelatedMatrixImages)

def continuity_condition_2 : Prop := ∀ (n k d : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n)
  (y : X → GaloisEquivariantPlaneData k (d + 2)) (ψ θ : X → ℝ), 0 < k → k ≤ d + 2 → IsPreconnected U.Ω → Continuous y → (∀ x, (y x).Num_100) →
    U.boundary_flag_weight_condition y ψ θ → ∃ A : Tow_100 X, A.boundary_flag_condition U ψ ∧ A.bounded_polynomial_representation_1 U θ

end w_arith.PolynomialLinearAlgebra_1
