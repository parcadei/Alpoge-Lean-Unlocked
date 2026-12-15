import P.ContDiffClmApplyOfContDiff_M49245

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w_arith.PolynomialLinearAlgebra_1

abbrev PairedCoordinateIndices (k : ℕ) : Type := {p : Fin (k + 1) × Fin k // p.1 * k + p.2 * (k + 1) < k * (k + 1)}

abbrev GaloisEquivariantPlaneData (k d : ℕ) : Type := (PairedCoordinateIndices k → ℂ) × (Fin d → ℂ)

def monic_of_monic_specializations {d : ℕ} (b : Fin d → ℂ) : ℂ[X] := X ^ d + ∑ i : Fin d, C (b i) * X ^ (i : ℕ)

namespace GaloisEquivariantPlaneData
variable {k d : ℕ} (u : GaloisEquivariantPlaneData k d)

def F (T : ℂ) : ℂ[X] := X ^ k - C (T ^ (k + 1)) + ∑ p : PairedCoordinateIndices k, C (u.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)

def eval_weighted_homogeneous_scale (κ : ℂ) (u : GaloisEquivariantPlaneData k d) : GaloisEquivariantPlaneData k d :=
  (fun p => κ ^ (k * (k + 1) - (p.1.1 * k + p.1.2 * (k + 1))) * u.1 p, fun i => κ ^ (k * (d - i)) * u.2 i)

def has_100 (O : Set ℂ) : Set (ℂ × ℂ) := {z | z.1 ∈ O ∧ (u.F z.1).Separable ∧ (u.F z.1).IsRoot z.2}

def analytic_order_condition_2 (β : ℂ) (n : ℕ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), Nat.card (ConnectedComponents (u.has_100 (ball β r \ {β}))) = n

def leading_coordinate_condition_1 (β : ℂ) : Prop := ∃ n, u.analytic_order_condition_2 β n ∧ (monic_of_monic_specializations u.2).rootMultiplicity β + n = k

def RelatedMatrixImages : Prop := ∀ β, u.leading_coordinate_condition_1 β

def Num_100 : Prop := u.RelatedMatrixImages ∧ (monic_of_monic_specializations u.2).Separable

def IntegralDifferentialBasis (u : ℂ → GaloisEquivariantPlaneData k d) (β : ℂ) (b : ℂ × ℂ × ℂ → Fin k → ℂ) : Prop := ∃ χ : ℂ × ℂ → ℂ,
  ContinuousAt χ (0, β) ∧ χ (0, β) ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), (∀ z ∈ (u s).has_100 univ, AnalyticAt ℂ b (s, z)) ∧
    (∃ M, ∀ z ∈ (u s).has_100 (ball β 1), ‖b (s, z)‖ ≤ M) ∧ ∀ T, ((u s).F T).Separable →
      (Matrix.of fun a a' => (((u s).F T).roots.map fun Y => b (s, T, Y) a * b (s, T, Y) a').sum).det =
        (monic_of_monic_specializations (u s).2).eval T * χ (s, T) ^ 2

def analytic_curve_condition_1 (u : ℂ → GaloisEquivariantPlaneData k d) : Prop := ∃ β n, (∀ β' ≠ β, (u 0).leading_coordinate_condition_1 β') ∧ (u 0).analytic_order_condition_2 β n ∧
  (monic_of_monic_specializations (u 0).2).rootMultiplicity β + n = d + 1 ∧ ∀ b, IntegralDifferentialBasis u β b → ∃ c > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∀ z ∈ (u 0).has_100 (ball β r \ {β}), ∀ z' ∈ (u 0).has_100 (ball β r \ {β}), z'.1 = z.1 →
      z' ∉ connectedComponentIn ((u 0).has_100 (ball β r \ {β})) z → c ≤ ‖b (0, z') - b (0, z)‖

def IntegralProjectiveFamily (y : ℂ → GaloisEquivariantPlaneData k d) (N : ℕ) (e : ℤ) (u : ℂ → GaloisEquivariantPlaneData k d) : Prop := 0 < N ∧ AnalyticAt ℂ u 0 ∧
  ∃ H : ℂ × ℂ → GaloisEquivariantPlaneData k d, ∀ᶠ s in 𝓝[≠] (0 : ℂ), (∀ l, ContinuousAt H (s, l) ∧ (H (s, l)).RelatedMatrixImages) ∧
    {l | ¬(H (s, l)).Num_100}.Finite ∧ H (s, 0) = y (s ^ N) ∧ H (s, 1) = eval_weighted_homogeneous_scale (s ^ e) (u s) ∧ (u s).Num_100

end GaloisEquivariantPlaneData

def BoundaryClosedFlags.flag_plane_bound {X : Type} [TopologicalSpace X] {n k d : ℕ} (U : BoundaryClosedFlags X n) (y : X → GaloisEquivariantPlaneData k d) (ψ θ : X → ℝ) :
    Prop := ∀ σ, U.matrix_orbit_condition σ → ∃ N e u, GaloisEquivariantPlaneData.IntegralProjectiveFamily (y ∘ σ) N e u ∧ ¬GaloisEquivariantPlaneData.analytic_curve_condition_1 u ∧ complex_pullback_growth_condition σ ψ (e / N) ∧
      (complex_pullback_growth_condition σ θ 0 ↔ e = 0 ∧ (u 0).RelatedMatrixImages)

def analytic_order_by_discriminant_vanishing : Prop := ∀ (k d : ℕ) (u : GaloisEquivariantPlaneData k d) (X : Type) [TopologicalSpace X] (C : BoundaryClosedFlags X 1) (f : X → ℂ)
  (l : ℕ) (β : Fin l → Option ℂ) (e : Fin l → ℕ) (σ : Fin l → ℂ → X) (r : ℝ), 0 < k → C.radial_contraction_condition → C.boundary_chart_condition β e σ r →
  ContinuousOn f C.Ω → (∀ᶠ T in cofinite, BijOn f (C.exists_nearby_value_with_bounded_finset fun _ => T) ((u.F T).rootSet ℂ)) → ∀ b,
    u.analytic_order_condition_2 b (if MvPolynomial.eval (fun _ => b) C.Δ = 0 then Finset.card {i | β i = some b} else k)

def analytic_continuity_bound : Prop := ∀ (n k d : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (y : X → GaloisEquivariantPlaneData k (d + 2))
  (ψ θ : X → ℝ), 0 < k → k ≤ d + 2 → IsPreconnected U.Ω → Continuous y → (∀ x, (y x).Num_100) → U.flag_plane_bound y ψ θ →
    ∃ A : Tow_100 X, A.boundary_flag_condition U ψ ∧ A.bounded_polynomial_representation_1 U θ

end w_arith.PolynomialLinearAlgebra_1
