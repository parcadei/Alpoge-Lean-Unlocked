import P.ExistsRingMapsWithNilpotentImages_M58304
import P.DistLeOfRareResidueError_M16618
set_option autoImplicit false
noncomputable section
namespace MatrixSubmoduleGeometry
open Matrix Complex

def intermediate_field_matrix_condition_9 : Prop := ∀ n : ℕ, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 1 R₀ ∧
  ∀ (d : ℕ) (η s : ℝ), 0 ≤ η → 0 < s → ∃ M : ℕ, 0 < M ∧
  2 * 2 ^ n * d * (Real.log (2 * M ^ n + 1) + η) + Real.log 3 < M ^ 2 / (90 * s) ∧
  (2 * M ^ n : ℝ) ≤ (d + η + s + 2) ^ c
def matrix_field_extension_condition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 2 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η : ℝ)
  (L : AddSubgroup (ι → ℤ)) (N' : ℕ) (ω : ι → ℤ) (W : Submodule ℝ (ι → ℝ)), EvenAutomorphicFunctionConditions E J θ → BoundedArithmeticTheta k θ η →
  0 < N' → (∀ a : ι → ℤ, N' • a ∈ L) → (∀ a ∈ L, ∃ b : ι → ℤ, a = 2 • b) → ω ∈ L → ω ≠ 0 →
  compatible_group_actions E θ k (fun _ u => ∀ a ∈ L, u *ᵥ a ∈ L) → IsLeast (FiberDegreeCompatibility J (mixed_monomial_coordinate ω)) W →
  ∃ δ : ℕ, 0 < δ ∧ (δ : ℝ) ≤ (Module.finrank ℚ k + η + exists_bounded_radical_certificate E J (mixed_monomial_coordinate ω) + 2) ^ c ∧
    ∀ w ∈ W, ∀ w' ∈ W, Dual E L w → Dual E L w' → ∃ z : ℤ, δ * exists_integral_adjoint_separator E w w' = z

end MatrixSubmoduleGeometry
