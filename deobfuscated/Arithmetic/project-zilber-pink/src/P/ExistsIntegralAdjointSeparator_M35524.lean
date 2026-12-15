import Mathlib

noncomputable section
namespace MatrixSubmoduleGeometry
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def eval_product_coeff_relation (t : ℝ) : ℂ := exp (2 * Real.pi * I * t)
def exists_integral_adjoint_separator (E : Matrix ι ι ℤ) (x y : ι → ℝ) : ℝ := x ⬝ᵥ (E.map (Int.cast : ℤ → ℝ)) *ᵥ y
def exists_bounded_radical_certificate (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := exists_integral_adjoint_separator E (J *ᵥ x) x
def mixed_monomial_coordinate (a : ι → ℤ) : ι → ℝ := fun i => (a i : ℝ)
def exists_fraction_of_adjoin_eq (N : ℕ) (a : ι → ℤ) : ι → ℝ := fun i => (a i : ℝ) / N

structure GeneratedDegreeBound (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) : Prop where
  ad_kernel_stable : Eᵀ = -E
  exists_universal_support_polynomial : IsUnit E.det
  sq : J * J = -1
  sym : ∀ x y, exists_integral_adjoint_separator E (J *ᵥ x) y = exists_integral_adjoint_separator E (J *ᵥ y) x
  pos : ∀ x, x ≠ 0 → 0 < exists_bounded_radical_certificate E J x

def PeriodUniformization (E : Matrix ι ι ℤ) (y : ι → ℝ) (f : (ι → ℝ) → ℂ) : (ι → ℝ) → ℂ :=
  fun p => eval_product_coeff_relation (exists_integral_adjoint_separator E y p / 2) * f (p + y)
def exists_uniform_bound_of_small_sq_integral (J : Matrix ι ι ℝ) (t : ℂ) (w : ι → ℝ) : ι → ℝ := t.re • w + t.im • J *ᵥ w

structure DifferentiablePointGerm (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (f : (ι → ℝ) → ℂ) : Prop where
  cont : Continuous f
  exists_uniform_residue_bound : ∀ q w, Differentiable ℂ fun t : ℂ =>
    PeriodUniformization E q f (exists_uniform_bound_of_small_sq_integral J t w) * exp ((Real.pi * ‖t‖ ^ 2 * exists_bounded_radical_certificate E J w / 2 : ℝ) : ℂ)

structure EvenAutomorphicFunctionConditions (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ) : Prop where
  cont_diff_and_polynomial_of_linear_generators : GeneratedDegreeBound E J
  integral_of_derivation_valuation_bounds : DifferentiablePointGerm E J θ
  eve_101 : ∀ a : ι → ℤ, PeriodUniformization E (mixed_monomial_coordinate a) θ = θ ∨ PeriodUniformization E (mixed_monomial_coordinate a) θ = -θ
  even : ∀ x, θ (-x) = θ x
  ne : θ ≠ 0

def mat_110 (c : ι → Fin 2) : ι → ℝ := fun i => ((c i : ℕ) : ℝ) / 2

def theta_transformation_law_3 (g : ℕ) (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) : Prop :=
  ∃ s : (ι → Fin 2) → ℂ, (∀ c, s c = 1 ∨ s c = -1) ∧ ∀ x y z w : ι → ℝ,
    (2 : ℂ) ^ g * (θ x * θ y * θ z * θ w) = ∑ c, s c *
      (PeriodUniformization E (mat_110 c) θ ((1 / 2 : ℝ) • (x + y + z + w)) * PeriodUniformization E (mat_110 c) θ ((1 / 2 : ℝ) • (x + y - z - w)) *
        PeriodUniformization E (mat_110 c) θ ((1 / 2 : ℝ) • (x - y + z - w)) * PeriodUniformization E (mat_110 c) θ ((1 / 2 : ℝ) • (x - y - z + w)))

structure BoundedArithmeticTheta (k : IntermediateField ℚ ℂ) (θ : (ι → ℝ) → ℂ) (η : ℝ) : Prop where
  nonneg : 0 ≤ η
  int : ∀ N a, 0 < N → IsIntegral ℤ (θ (exists_fraction_of_adjoin_eq N a))
  conj : ∀ (σ : ℂ ≃+* ℂ) N a, 0 < N → ‖σ (θ (exists_fraction_of_adjoin_eq N a))‖ ≤ Real.exp η
  sup : ∀ x, ‖θ x‖ ≤ Real.exp η
  mem : ∀ a, θ (exists_fraction_of_adjoin_eq 2 a) ∈ k
  ne : ∃ a, θ (exists_fraction_of_adjoin_eq 2 a) ≠ 0

def theta_transformation_law (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (σ : ℂ → ℂ) (u : Matrix ι ι ℤ) : Prop :=
  (∃ (κ : ℂ) (e : ι → ℤ), ∀ a, σ (θ (exists_fraction_of_adjoin_eq N a)) = κ * PeriodUniformization E (exists_fraction_of_adjoin_eq 2 e) θ (exists_fraction_of_adjoin_eq N (u *ᵥ a))) ∧
  ∀ a b, σ (eval_product_coeff_relation (exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq N a) (exists_fraction_of_adjoin_eq N b) / 2)) = eval_product_coeff_relation (exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq N (u *ᵥ a)) (exists_fraction_of_adjoin_eq N (u *ᵥ b)) / 2)

def IsRat (W : Submodule ℝ (ι → ℝ)) : Prop := W ≤ Submodule.span ℝ {x | x ∈ W ∧ ∃ a, x = mixed_monomial_coordinate a}
def FiberDegreeCompatibility (J : Matrix ι ι ℝ) (ω : ι → ℝ) : Set (Submodule ℝ (ι → ℝ)) :=
  {W | IsRat W ∧ (∀ x ∈ W, J *ᵥ x ∈ W) ∧ ω ∈ W}
def Dual (E : Matrix ι ι ℤ) (L : AddSubgroup (ι → ℤ)) (y : ι → ℝ) : Prop :=
  ∀ a ∈ L, ∃ z : ℤ, exists_integral_adjoint_separator E y (mixed_monomial_coordinate a) = z

def pairing_condition_of_abs_det_le (z : Matrix ι ι ℤ) : Matrix ι ι ℚ := z.map (Int.cast : ℤ → ℚ)
def exists_positive_trace_ratio (x : Matrix ι ι ℚ) : Matrix ι ι ℝ := x.map (Rat.cast : ℚ → ℝ)
def residue_pow (U : Set (Matrix ι ι ℚ)) : Submodule ℝ (Matrix ι ι ℝ) := Submodule.span ℝ (exists_positive_trace_ratio '' U)
structure HomogeneousMetricData (U : Set (Matrix ι ι ℚ)) (p : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ) : Prop where
  mem : ∀ x, p x ∈ U
  fix : ∀ x ∈ U, p x = x
  ske_100 : ∀ x, ∀ y ∈ U, trace ((x - p x) * y) = 0
def subalgebra_compatibility (U : Set (Matrix ι ι ℚ)) (N : ℕ) : Prop :=
  0 < N ∧ ∃ p, HomogeneousMetricData U p ∧ ∀ z : Matrix ι ι ℤ, ∃ z', (N : ℚ) • p (pairing_condition_of_abs_det_le z) = pairing_condition_of_abs_det_le z'
def projective_point_field_condition (U : Set (Matrix ι ι ℚ)) (X : ℝ) : Prop :=
  U ⊆ Submodule.span ℚ {x | x ∈ U ∧ ∃ z : Matrix ι ι ℤ, x = pairing_condition_of_abs_det_le z ∧ ∀ i j, (|z i j| : ℝ) ≤ X}
def upper_half_plane_condition_1 (E : Matrix ι ι ℤ) (x : Matrix ι ι ℚ) : Prop := xᵀ * pairing_condition_of_abs_det_le E + pairing_condition_of_abs_det_le E * x = 0
def rational_matrix_height_condition (J : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℚ)) : Prop := ∀ x ∈ U, J * exists_positive_trace_ratio x - exists_positive_trace_ratio x * J ∈ residue_pow U
def rational_matrix_compatible (J : Matrix ι ι ℝ) (x : Matrix ι ι ℚ) : Prop :=
  ∀ 𝔪 : LieSubalgebra ℚ (Matrix ι ι ℚ), J ∈ residue_pow (𝔪 : Set (Matrix ι ι ℚ)) → x ∈ 𝔪
def rational_matrix_height_condition_1 (U : Set (Matrix ι ι ℚ)) : Prop :=
  U ⊆ Submodule.span ℚ {z | ∃ x ∈ U, ∃ y ∈ U, z = x * y - y * x}
structure SmallRangeSequence (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (𝔥 : LieSubalgebra ℚ (Matrix ι ι ℚ)) : Prop where
  sp : ∀ x ∈ 𝔥, upper_half_plane_condition_1 E x
  mem : J ∈ residue_pow (𝔥 : Set (Matrix ι ι ℚ))
  aev_100 : ∀ x ∈ 𝔥, ∀ y ∈ 𝔥, rational_matrix_compatible J (x * y - y * x)
def congruent_at_prime (N : ℤ) (x y : Matrix ι ι ℤ) : Prop := ∀ i j, N ∣ (x - y) i j
def real_matrix_level_condition (J : Matrix ι ι ℝ) (N : ℤ) (u : Matrix ι ι ℤ) : Prop :=
  ∀ ψ : Matrix ι ι ℤ, J * exists_positive_trace_ratio (pairing_condition_of_abs_det_le ψ) = exists_positive_trace_ratio (pairing_condition_of_abs_det_le ψ) * J → congruent_at_prime N (u * ψ) (ψ * u)
def integral_matrix_level_condition (U : Set (Matrix ι ι ℚ)) (N : ℤ) (u : Matrix ι ι ℤ) : Prop :=
  ∀ x : Matrix ι ι ℤ, pairing_condition_of_abs_det_le x ∈ U → ∃ x' : Matrix ι ι ℤ, pairing_condition_of_abs_det_le x' ∈ U ∧ congruent_at_prime N (u * x) (x' * u)
structure MatrixLieAlgebraCriterion (J : Matrix ι ι ℝ) (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) : Prop where
  eq_zero_of_orthogonal_brackets : rational_matrix_height_condition_1 (𝔫 : Set (Matrix ι ι ℚ))
  sub : ∀ x ∈ 𝔫, rational_matrix_compatible J x
  exists_integral_commutator_expansion : ∀ x y, rational_matrix_compatible J x → rational_matrix_compatible J y → x * y - y * x ∈ 𝔫

end MatrixSubmoduleGeometry
