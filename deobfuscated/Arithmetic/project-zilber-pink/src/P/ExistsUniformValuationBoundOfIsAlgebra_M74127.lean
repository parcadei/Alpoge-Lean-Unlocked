import P.DistLeOfRareResidueError_M16618

noncomputable section
namespace MatrixSubmoduleGeometry
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def polynomial_ideal_point_set_condition (U : Set (Matrix ι ι ℚ)) (N : ℕ) : Prop :=
  0 < N ∧ ∀ A : Matrix ι ι ℤ, ∃ B : Matrix ι ι ℤ, pairing_condition_of_abs_det_le B ∈ U ∧ ∀ Y ∈ U, (((N : ℚ) • pairing_condition_of_abs_det_le A - pairing_condition_of_abs_det_le B) * Y).trace = 0
def rational_matrix_set_condition (U : Set (Matrix ι ι ℚ)) : Prop := ∀ x ∈ U, (∀ y ∈ U, (x * y).trace = 0) → x = 0
def coordinate_eq_zero_of_single_mem_span (U : Set (Matrix ι ι ℚ)) : Set (Matrix ι ι ℚ) := {x | ∀ y ∈ U, (x * y).trace = 0}
def transcendental_div_of_algebraic_independent (U U' : Set (Matrix ι ι ℚ)) : Set (Matrix ι ι ℚ) := {x | ∀ y ∈ U, x * y - y * x ∈ U'}
def period_endomorphism_algebra (J : Matrix ι ι ℝ) : Set (Matrix ι ι ℚ) := {x | J * exists_positive_trace_ratio x = exists_positive_trace_ratio x * J}
def Std (E : Matrix ι ι ℤ) : Prop := E * E = -1 ∧ ∀ i j, |E i j| ≤ 1
def norm_sq_mul_pow_le_sum_of_squares {R : Type} [Zero R] (A : Matrix ι ι R) : Matrix (ι × ι) (ι × ι) R := blockDiagonal fun _ => A
def valuation_nat_eq_one_of_comap_eq {R : Type} (x : Matrix ι ι R) : ι × ι → R := fun p => x p.1 p.2
def exists_uniform_valuation_bound_of_is_algebraic (θ : (ι → ℝ) → ℂ) (x : ι × ι → ℝ) : ℂ := ∏ j, θ fun i => x (i, j)
structure RationalMatrixAlgebraConditions (J : Matrix ι ι ℝ) (C : Subalgebra ℚ (Matrix ι ι ℚ)) : Prop where
  mt : ∀ x, rational_matrix_compatible J x → x ∈ C
  exists_common_valuation_denominator : period_endomorphism_algebra J = transcendental_div_of_algebraic_independent C {0}
  nd : rational_matrix_set_condition (C : Set (Matrix ι ι ℚ))
  least : ∃ W, IsLeast (FiberDegreeCompatibility (norm_sq_mul_pow_le_sum_of_squares J) (mixed_monomial_coordinate (valuation_nat_eq_one_of_comap_eq (2 • (1 : Matrix ι ι ℤ))))) W ∧
    ∀ x, valuation_nat_eq_one_of_comap_eq x ∈ W ↔ x ∈ residue_pow (C : Set (Matrix ι ι ℚ))

def padic_field_derivation : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ)
  (s : ℂ), s ≠ 0 → (EvenAutomorphicFunctionConditions E J θ → EvenAutomorphicFunctionConditions E J (s • θ)) ∧ (∀ g, theta_transformation_law_3 g E θ → theta_transformation_law_3 g E (s • θ)) ∧
  ∀ k Q, compatible_group_actions E θ k Q → compatible_group_actions E (s • θ) k Q

def number_field_extension_property : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ)
  (g : ℕ) (k : IntermediateField ℚ ℂ) (η : ℝ), EvenAutomorphicFunctionConditions E J θ → theta_transformation_law_3 g E θ → I ∈ k → 0 ≤ η →
  (∀ c, θ (mat_110 c) ∈ k ∧ IsIntegral ℤ (θ (mat_110 c)) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (θ (mat_110 c))‖ ≤ Real.exp η) →
  BoundedArithmeticTheta k ((2 : ℂ) ^ g • θ) (η + g + Fintype.card ι)

def intermediate_field_property_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ),
  (∀ x y : Matrix ι ι ℝ, exists_integral_adjoint_separator (norm_sq_mul_pow_le_sum_of_squares E) (valuation_nat_eq_one_of_comap_eq x) (valuation_nat_eq_one_of_comap_eq y) = (xᵀ * exists_positive_trace_ratio (pairing_condition_of_abs_det_le E) * y).trace ∧ norm_sq_mul_pow_le_sum_of_squares x *ᵥ valuation_nat_eq_one_of_comap_eq y = valuation_nat_eq_one_of_comap_eq (x * y)) ∧
  (GeneratedDegreeBound E J → GeneratedDegreeBound (norm_sq_mul_pow_le_sum_of_squares E) (norm_sq_mul_pow_le_sum_of_squares J)) ∧ (Std E → Std (norm_sq_mul_pow_le_sum_of_squares E)) ∧ (EvenAutomorphicFunctionConditions E J θ → EvenAutomorphicFunctionConditions (norm_sq_mul_pow_le_sum_of_squares E) (norm_sq_mul_pow_le_sum_of_squares J) (exists_uniform_valuation_bound_of_is_algebraic θ)) ∧
  (∀ k η, BoundedArithmeticTheta k θ η → BoundedArithmeticTheta k (exists_uniform_valuation_bound_of_is_algebraic θ) (Fintype.card ι * η)) ∧
  ∀ N (σ : ℂ ≃+* ℂ) u, theta_transformation_law E θ N σ u → theta_transformation_law (norm_sq_mul_pow_le_sum_of_squares E) (exists_uniform_valuation_bound_of_is_algebraic θ) N σ (norm_sq_mul_pow_le_sum_of_squares u)

def maximal_valuation_difference : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (U : Submodule ℚ (Matrix ι ι ℚ)),
  coordinate_eq_zero_of_single_mem_span (coordinate_eq_zero_of_single_mem_span (U : Set (Matrix ι ι ℚ))) = U ∧ (∀ x, exists_positive_trace_ratio x ∈ residue_pow (U : Set (Matrix ι ι ℚ)) ↔ x ∈ U) ∧
  ∀ Y, Y ∈ residue_pow (U : Set (Matrix ι ι ℚ)) ↔ ∀ B ∈ coordinate_eq_zero_of_single_mem_span (U : Set (Matrix ι ι ℚ)), (exists_positive_trace_ratio B * Y).trace = 0

def rational_matrix_subspace_power_bounds : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (U : Submodule ℚ (Matrix ι ι ℚ)) (X : ℝ),
  0 ≤ X → projective_point_field_condition (U : Set (Matrix ι ι ℚ)) X → projective_point_field_condition (coordinate_eq_zero_of_single_mem_span (U : Set (Matrix ι ι ℚ))) ((X + 2) ^ c) ∧
    (rational_matrix_set_condition (U : Set (Matrix ι ι ℚ)) → ∃ N : ℕ, polynomial_ideal_point_set_condition (U : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (X + 2) ^ c)

def polynomial_identity_property_1 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ X : ℝ, 0 ≤ X →
  (∀ (U : Set (Matrix ι ι ℚ)) Y, X ≤ Y → projective_point_field_condition U X → projective_point_field_condition U Y) ∧
  (∀ E : Matrix ι ι ℤ, Std E → projective_point_field_condition {x | upper_half_plane_condition_1 E x} ((X + 2) ^ c)) ∧
  ∀ U U' : Submodule ℚ (Matrix ι ι ℚ), projective_point_field_condition (U : Set (Matrix ι ι ℚ)) X → projective_point_field_condition (U' : Set (Matrix ι ι ℚ)) X →
    projective_point_field_condition ((U ⊔ U' : Submodule ℚ _) : Set (Matrix ι ι ℚ)) X ∧
    projective_point_field_condition ((U : Set (Matrix ι ι ℚ)) ∩ U') ((X + 2) ^ c) ∧ projective_point_field_condition (transcendental_div_of_algebraic_independent (U : Set (Matrix ι ι ℚ)) U') ((X + 2) ^ c)

def matrix_submodule : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
  (∀ T : Finset (Matrix ι ι ℤ), ∃ e : ℕ, 0 < e ∧ ∀ (N : ℤ) (A : Matrix ι ι ℤ), (∀ B ∈ T, e * N ∣ (B * A).trace) →
    ∃ A₀, (∀ B ∈ T, (B * A₀).trace = 0) ∧ congruent_at_prime N A A₀) ∧
  ∀ (U : Submodule ℚ (Matrix ι ι ℚ)) (A : Matrix ι ι ℤ),
    (∀ N : ℕ, 0 < N → ∃ B, pairing_condition_of_abs_det_le B ∈ U ∧ congruent_at_prime N A B) → pairing_condition_of_abs_det_le A ∈ U

def number_field_subextension_property_1 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ))
  (q δ : ℕ) (𝒰 : Set (Matrix ι ι ℤ)), rational_matrix_height_condition_1 (𝔫 : Set (Matrix ι ι ℚ)) → 0 < q → 0 < δ →
  (∀ u ∈ 𝒰, IsCoprime u.det q ∧ integral_matrix_level_condition (𝔫 : Set (Matrix ι ι ℚ)) q u) →
  (∀ q' : ℕ, q' ∣ q → ∀ x, pairing_condition_of_abs_det_le x ∈ 𝔫 → (∀ u ∈ 𝒰, (q' : ℤ) ∣ (u * x).trace) → ∀ i j, (q' : ℤ) ∣ δ * x i j) →
  ∀ x, pairing_condition_of_abs_det_le x ∈ 𝔫 → (∀ y, pairing_condition_of_abs_det_le y ∈ 𝔫 → (q : ℤ) ∣ (x * y).trace) →
    ∀ i j, (q : ℤ) ∣ ((c.factorial * δ) ^ c : ℕ) * x i j

def decode_assignment : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (W : Submodule ℝ (ι → ℝ)) (X : ℝ), GeneratedDegreeBound E J → Std E → (∀ i j, |J i j| ≤ X) → IsRat W → (∀ x ∈ W, J *ᵥ x ∈ W) →
  ∃ P : Matrix ι ι ℚ, (∀ x, exists_positive_trace_ratio P *ᵥ x ∈ W) ∧ (∀ x ∈ W, exists_positive_trace_ratio P *ᵥ x = x) ∧
    (∀ x y, exists_integral_adjoint_separator E (exists_positive_trace_ratio P *ᵥ x) y = exists_integral_adjoint_separator E x (exists_positive_trace_ratio P *ᵥ y)) ∧ P ∈ period_endomorphism_algebra J ∧ ∀ i j, |(P i j : ℝ)| ≤ (X + 2) ^ c

def double_block_equiv : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ), GeneratedDegreeBound E J → ∃ C, RationalMatrixAlgebraConditions J C

def indexed_polynomial_row : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ) (C : Subalgebra ℚ (Matrix ι ι ℚ))
  (𝒪 : AddSubgroup (Matrix ι ι ℤ)) (N' : ℕ), EvenAutomorphicFunctionConditions E J θ → BoundedArithmeticTheta k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  RationalMatrixAlgebraConditions J C → 0 < N' → (∀ z : Matrix ι ι ℤ, N' • z ∈ 𝒪) → 1 ∈ 𝒪 → compatible_group_actions E θ k (fun _ u => ∀ a ∈ 𝒪, u * a ∈ 𝒪) →
  ∃ δ : ℕ, 0 < δ ∧ (δ : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c ∧ ∀ w ∈ C, ∀ w' ∈ C,
    (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * pairing_condition_of_abs_det_le E * pairing_condition_of_abs_det_le a).trace = z) → (∀ a ∈ 𝒪, ∃ z : ℤ, (w'ᵀ * pairing_condition_of_abs_det_le E * pairing_condition_of_abs_det_le a).trace = z) →
    ∃ z : ℤ, δ * (wᵀ * pairing_condition_of_abs_det_le E * w').trace = z

def finitary_prime_condition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (X : ℝ)
  (C : Subalgebra ℚ (Matrix ι ι ℚ)), GeneratedDegreeBound E J → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) → RationalMatrixAlgebraConditions J C →
  ∃ (pr : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ) (e : ℕ), 0 < e ∧ (∀ x, pr x ∈ C) ∧ (∀ x ∈ C, pr x = x) ∧
    (∀ x y, ((pr x)ᵀ * pairing_condition_of_abs_det_le E * y).trace = (xᵀ * pairing_condition_of_abs_det_le E * pr y).trace) ∧
    (∀ i j a b, |(pr (single i j 1) a b : ℝ)| ≤ (X + 2) ^ c) ∧ (∀ z, ∃ z', (e : ℚ) • pr (pairing_condition_of_abs_det_le z) = pairing_condition_of_abs_det_le z') ∧
    ∀ (N : ℤ) u, real_matrix_level_condition J (e * N) u → ∃ m : Matrix ι ι ℤ, pr (pairing_condition_of_abs_det_le u) = pairing_condition_of_abs_det_le (u + N • m)

def integral_polynomial_hypothesis : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ)
  (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) (q : ℕ), EvenAutomorphicFunctionConditions E J θ → BoundedArithmeticTheta k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  rational_matrix_height_condition_1 (𝔫 : Set (Matrix ι ι ℚ)) → (∀ x ∈ 𝔫, rational_matrix_compatible J x) → polynomial_ideal_point_set_condition (𝔫 : Set (Matrix ι ι ℚ)) q →
  compatible_group_actions E θ k (fun N u => real_matrix_level_condition J N u ∧ integral_matrix_level_condition (𝔫 : Set (Matrix ι ι ℚ)) N u) →
  projective_point_field_condition (period_endomorphism_algebra J) ((Module.finrank ℚ k + η + X + 2) ^ c) ∧
    ∃ N : ℕ, polynomial_ideal_point_set_condition (𝔫 : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c

def fixed_subfield : Prop := ∀ (A : Type) [AddCommGroup A] (B : A →+ A →+ ℤ) (ρ : A → A), (∀ x y, B x y = B y x) →
  (∀ x, x ≠ 0 → 0 < B x x) → (∀ x y, B (ρ x) (ρ y) = B x y) → (∀ x, ∃ y, ρ x - x = 4 • y) → ∀ x, ρ x = x

def constraint_indicator_product : Prop := ∀ (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (κ : Type) [Fintype κ] (x : κ → ℂ)
  (S : Finset (κ → ℂ)), (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → (fun i => σ (x i)) ∈ S) →
  ∃ k' : IntermediateField ℚ ℂ, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * S.card ∧ ∀ i, x i ∈ k'

def joint_observable_filtration : Prop := ∀ (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (x : ℂ) (η : ℝ), x ∈ k → x ≠ 0 → 0 ≤ η →
  IsIntegral ℤ x → (∀ σ : ℂ ≃+* ℂ, ‖σ x‖ ≤ Real.exp η) → Real.exp (-(Module.finrank ℚ k * η)) ≤ ‖x‖

def binary_cubic_value_1 : Prop := ∀ (L : Type) [Field L] [NumberField L] (κ : Type) [Fintype κ] (y : κ → L), y ≠ 0 →
  ∃ s : L, s ≠ 0 ∧ ∀ i, IsIntegral ℤ (s * y i) ∧ ∀ φ : L →+* ℂ, ‖φ (s * y i)‖ ≤ Real.exp (Height.logHeight y)

end MatrixSubmoduleGeometry
