import P.ContDiffClmApplyOfContDiff_M49245

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace w_arith.PolynomialLinearAlgebra_1
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} {n : ℕ}

def BoundaryClosedFlags.exists_iterate_close_to_constant (U : BoundaryClosedFlags X n) (ψ κ : X → ℝ) (v : ℤ × ℤ × ℤ) : X → ℝ :=
  (v.1 : ℝ) • U.α + (v.2.1 : ℝ) • ψ + (v.2.2 : ℝ) • κ

variable [TopologicalSpace X]

def BoundaryClosedFlags.BlockNormalForm (U : BoundaryClosedFlags X n) (Λ : X → ℝ) (c : ℕ) : Prop := ∀ (k r : ℕ) (σ : Fin r → X → ℂ), 0 < k →
  (∀ i, σ i ∈ U.derivation_coordinate_valuation ((k : ℝ) • Λ)) → ∃ C : ℝ, ∀ x₀ ∈ U.Ω, ∃ f, U.DifferentiablePointGerm f ∧
    (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (Λ x + c * U.α x)) ∧ sq_le_sum_norm_pow_sq σ x₀ ^ (k : ℝ)⁻¹ * Real.exp (c * U.α x₀) ≤ ‖f x₀‖ ^ 2

structure Tow_100.BoundaryBundleData (A : Tow_100 X) (U : BoundaryClosedFlags X n) (ψ κ θ : X → ℝ) (m : ℕ) : Prop where
  matrix_bound_of_analytic_bound : U.radial_contraction_and_connected
  pos : 0 < m
  bound : A.derivation_scalar_integrality U ψ
  meromorphic_continuity : A.boundary_flag_condition_2 U
  derivation_estimate_of_squarefree : A.boundary_weight_condition U θ
  free : ∃ c : ℕ, U.SeparatedBasisData (κ + (c : ℝ) • U.α) ∧ U.SeparatedBasisData ((m : ℝ) • ψ + (c : ℝ) • U.α)
  boundary : U.regular_real_function θ ∧ U.Le 0 θ
  finite : ∀ ε > (0 : ℝ), U.paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤
  evaluation_at_injective_places : ∀ v, A.boundary_flag_growth_condition U κ (U.exists_iterate_close_to_constant ((m : ℝ) • ψ) κ v)
  exact : ∃ c : ℕ, ∀ v, U.BlockNormalForm (U.exists_iterate_close_to_constant ((m : ℝ) • ψ) κ v) c

def measure_condition_5 : Prop := ∀ (n m : ℕ) (X : Type) [TopologicalSpace X] (A : Tow_100 X) (U : BoundaryClosedFlags X (n + 1))
  (ψ κ θ : X → ℝ), A.BoundaryBundleData U ψ κ θ m → ∀ ε > (0 : ℝ), U.EffectiveForm_1 (κ - ψ + ε • U.α)

end w_arith.PolynomialLinearAlgebra_1
