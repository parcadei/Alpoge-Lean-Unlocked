import P.ExistsRingMapsWithNilpotentImages_M58304
import P.ExistsUniformValuationBoundOfIsAlgebra_M74127
set_option autoImplicit false
noncomputable section
namespace MatrixSubmoduleGeometry
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def rational_matrix_subspace_polynomial_bounds : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 1 R₀ ∧
  ∀ (U : Submodule ℚ (Matrix ι ι ℚ)) (X : ℝ),
  0 ≤ X → projective_point_field_condition (U : Set (Matrix ι ι ℚ)) X → projective_point_field_condition (coordinate_eq_zero_of_single_mem_span (U : Set (Matrix ι ι ℚ))) ((X + 2) ^ c) ∧
    (rational_matrix_set_condition (U : Set (Matrix ι ι ℚ)) → ∃ N : ℕ, polynomial_ideal_point_set_condition (U : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (X + 2) ^ c)
def projective_field_bounds_for_matrix_subgroups : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 2 R₀ ∧
  ∀ X : ℝ, 0 ≤ X →
  (∀ (U : Set (Matrix ι ι ℚ)) Y, X ≤ Y → projective_point_field_condition U X → projective_point_field_condition U Y) ∧
  (∀ E : Matrix ι ι ℤ, Std E → projective_point_field_condition {x | upper_half_plane_condition_1 E x} ((X + 2) ^ c)) ∧
  ∀ U U' : Submodule ℚ (Matrix ι ι ℚ), projective_point_field_condition (U : Set (Matrix ι ι ℚ)) X → projective_point_field_condition (U' : Set (Matrix ι ι ℚ)) X →
    projective_point_field_condition ((U ⊔ U' : Submodule ℚ _) : Set (Matrix ι ι ℚ)) X ∧
    projective_point_field_condition ((U : Set (Matrix ι ι ℚ)) ∩ U') ((X + 2) ^ c) ∧ projective_point_field_condition (transcendental_div_of_algebraic_independent (U : Set (Matrix ι ι ℚ)) U') ((X + 2) ^ c)
def exists_bounded_rational_period_projection : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 1 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (W : Submodule ℝ (ι → ℝ)) (X : ℝ), GeneratedDegreeBound E J → Std E → (∀ i j, |J i j| ≤ X) → IsRat W → (∀ x ∈ W, J *ᵥ x ∈ W) →
  ∃ P : Matrix ι ι ℚ, (∀ x, exists_positive_trace_ratio P *ᵥ x ∈ W) ∧ (∀ x ∈ W, exists_positive_trace_ratio P *ᵥ x = x) ∧
    (∀ x y, exists_integral_adjoint_separator E (exists_positive_trace_ratio P *ᵥ x) y = exists_integral_adjoint_separator E x (exists_positive_trace_ratio P *ᵥ y)) ∧ P ∈ period_endomorphism_algebra J ∧ ∀ i j, |(P i j : ℝ)| ≤ (X + 2) ^ c
def matrix_descent_condition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 4 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ) (C : Subalgebra ℚ (Matrix ι ι ℚ))
  (𝒪 : AddSubgroup (Matrix ι ι ℤ)) (N' : ℕ), EvenAutomorphicFunctionConditions E J θ → BoundedArithmeticTheta k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  RationalMatrixAlgebraConditions J C → 0 < N' → (∀ z : Matrix ι ι ℤ, N' • z ∈ 𝒪) → 1 ∈ 𝒪 → compatible_group_actions E θ k (fun _ u => ∀ a ∈ 𝒪, u * a ∈ 𝒪) →
  ∃ δ : ℕ, 0 < δ ∧ (δ : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c ∧ ∀ w ∈ C, ∀ w' ∈ C,
    (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * pairing_condition_of_abs_det_le E * pairing_condition_of_abs_det_le a).trace = z) → (∀ a ∈ 𝒪, ∃ z : ℤ, (w'ᵀ * pairing_condition_of_abs_det_le E * pairing_condition_of_abs_det_le a).trace = z) →
    ∃ z : ℤ, δ * (wᵀ * pairing_condition_of_abs_det_le E * w').trace = z
def matrix_descent_condition_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 3 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (X : ℝ)
  (C : Subalgebra ℚ (Matrix ι ι ℚ)), GeneratedDegreeBound E J → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) → RationalMatrixAlgebraConditions J C →
  ∃ (pr : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ) (e : ℕ), 0 < e ∧ (∀ x, pr x ∈ C) ∧ (∀ x ∈ C, pr x = x) ∧
    (∀ x y, ((pr x)ᵀ * pairing_condition_of_abs_det_le E * y).trace = (xᵀ * pairing_condition_of_abs_det_le E * pr y).trace) ∧
    (∀ i j a b, |(pr (single i j 1) a b : ℝ)| ≤ (X + 2) ^ c) ∧ (∀ z, ∃ z', (e : ℚ) • pr (pairing_condition_of_abs_det_le z) = pairing_condition_of_abs_det_le z') ∧
    ∀ (N : ℤ) u, real_matrix_level_condition J (e * N) u → ∃ m : Matrix ι ι ℤ, pr (pairing_condition_of_abs_det_le u) = pairing_condition_of_abs_det_le (u + N • m)
def matrix_extension_condition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 5 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ)
  (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) (q : ℕ), EvenAutomorphicFunctionConditions E J θ → BoundedArithmeticTheta k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  rational_matrix_height_condition_1 (𝔫 : Set (Matrix ι ι ℚ)) → (∀ x ∈ 𝔫, rational_matrix_compatible J x) → polynomial_ideal_point_set_condition (𝔫 : Set (Matrix ι ι ℚ)) q →
  compatible_group_actions E θ k (fun N u => real_matrix_level_condition J N u ∧ integral_matrix_level_condition (𝔫 : Set (Matrix ι ι ℚ)) N u) →
  projective_point_field_condition (period_endomorphism_algebra J) ((Module.finrank ℚ k + η + X + 2) ^ c) ∧
    ∃ N : ℕ, polynomial_ideal_point_set_condition (𝔫 : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c

end MatrixSubmoduleGeometry
