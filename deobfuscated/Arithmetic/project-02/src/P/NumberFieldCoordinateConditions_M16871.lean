import P.NumberFieldCoordinateConditions_M81945

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility

abbrev analytic_family_type (k d n : ℕ) : Type := GaloisEquivariantPlaneData k d × (Fin n → ℂ × ℂ)

namespace analytic_family_type
variable {k d n : ℕ} (u : analytic_family_type k d n)

def eval_weighted_homogeneous_scale (κ : ℂ) (u : analytic_family_type k d n) : analytic_family_type k d n :=
  (GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ u.1, fun i => (κ ^ k * (u.2 i).1, κ ^ (k + 1) * (u.2 i).2))

def RelatedMatrixImages : Prop := u.1.RelatedMatrixImages ∧ Function.Injective u.2

def Num_100 : Prop := u.1.Num_100 ∧ (∀ i, u.2 i ∈ u.1.has_100 univ) ∧ Function.Injective fun i => (u.2 i).1

def projective_valuation_matrix_condition : Prop := u.1.RelatedMatrixImages → ∀ i, (u.1.F (u.2 i).1).Separable

def analytic_curve_condition_1 (u : ℂ → analytic_family_type k d n) : Prop := GaloisEquivariantPlaneData.analytic_curve_condition_1 (fun s => (u s).1) ∧ ∀ i, ¬(u 0).1.leading_coordinate_condition_1 ((u 0).2 i).1

def IntegralProjectiveFamily (y : ℂ → analytic_family_type k d n) (N : ℕ) (e : ℤ) (u : ℂ → analytic_family_type k d n) : Prop := 0 < N ∧ AnalyticAt ℂ u 0 ∧
  (u 0).projective_valuation_matrix_condition ∧ ¬analytic_curve_condition_1 u ∧ ∃ H : ℂ × ℂ → analytic_family_type k d n, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
    (∀ l, ContinuousAt H (s, l) ∧ (H (s, l)).RelatedMatrixImages) ∧ {l | ¬(H (s, l)).Num_100}.Finite ∧ H (s, 0) = y (s ^ N) ∧
      H (s, 1) = eval_weighted_homogeneous_scale (s ^ e) (u s) ∧ (u s).Num_100

end analytic_family_type

def boundary_growth_condition {X : Type} [TopologicalSpace X] {m k d n : ℕ} (U : BoundaryClosedFlags X m) (y : X → analytic_family_type k d n)
    (ψ θ : X → ℝ) : Prop := ∀ σ, U.matrix_orbit_condition σ →
  (∃ N e u, analytic_family_type.IntegralProjectiveFamily (y ∘ σ) N e u ∧ complex_pullback_growth_condition σ ψ (e / N) ∧ (e = 0 → (u 0).RelatedMatrixImages → complex_pullback_growth_condition σ θ 0)) ∧
  (complex_pullback_growth_condition σ θ 0 → ∃ N u, analytic_family_type.IntegralProjectiveFamily (y ∘ σ) N 0 u ∧ (u 0).RelatedMatrixImages)

def tower_constants_of_boundary_growth : Prop := ∀ (m k d n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X m)
  (y : X → analytic_family_type k (d + 2) n) (ψ θ : X → ℝ), 0 < k → k ≤ d + 2 → IsPreconnected U.Ω → Continuous y →
  (∀ x, (y x).Num_100) → boundary_growth_condition U y ψ θ → ∃ A : Tow_100 X, A.boundary_flag_condition U ψ ∧ A.bounded_polynomial_representation_1 U θ

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility
