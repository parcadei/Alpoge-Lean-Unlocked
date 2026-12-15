import P.ExistsRingMapsWithNilpotentImages_M58304
import P.DifferentialHeightData_M94773
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def polynomial_relation_hypothesis_1 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → Fintype.card κ ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ c' : ℝ, c'⁻¹ ≤ PolynomialMatrix_4.E 1 R₀ ∧
  0 < c' ∧
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ), DifferentialHeightData c Q χ → Q.PosDef ∧ DifferentialHeightData c' Q⁻¹ fun i => (χ i)⁻¹
def matrix_entry_bound_of_trace_bound : Prop := ∀ (κ : Type) [Fintype κ] (c : ℝ), 0 < c → ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → Fintype.card κ ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ C : ℝ, C ≤ PolynomialMatrix_4.E 2 R₀ ∧
 
  ∀ (Q : Matrix κ κ ℝ) (χ v : κ → ℝ) (T ν : ℝ), DifferentialHeightData c Q χ → 0 < T → v ⬝ᵥ Q *ᵥ v ≤ ν →
    (∀ i, T * χ i < 1 → (Q *ᵥ v) i = 0) → ∀ i, v i ^ 2 ≤ C * ν * T
def reduced_period_matrix_height_bounds : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ c' : ℝ, c'⁻¹ ≤ PolynomialMatrix_4.E 2 R₀ ∧
  0 < c' ∧ ∀ τ : WittCoordinateLift g, Med_100 c τ →
  DifferentialHeightData c' (finite_type_of_open_fiber_point τ) (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im) ∧
  ∀ i j, c' * |(complex_of_rooted_direction_system τ + aeval_zero_of_universal_vanishing (τ.map im)) i j| ≤ 1
def polynomial_specialization_condition_54 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → Fintype.card κ ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ C : ℝ, C ≤ PolynomialMatrix_4.E 5 R₀ ∧
 
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ) (ν : ℝ) (𝒜 : Set (Matrix κ κ ℤ)), DifferentialHeightData c Q χ → 0 < ν →
    (∀ A ∈ 𝒜, ((real_matrix_of_int A)ᵀ * Q * real_matrix_of_int A * Q⁻¹).trace ≤ ν) →
    ∀ A ∈ 𝒜, Q⁻¹ * (real_matrix_of_int A)ᵀ * Q ∈ Submodule.span ℝ (real_matrix_of_int '' 𝒜) → ∀ i j, |(A i j : ℝ)| ≤ C * ν

end SiegelGeometry
