import Mathlib
import P.ArithmeticAction_M22590
import P.PolynomialAtlasHypotheses_M98368
import P.WeierstrassDedekindValuationCondition_M52144
import P.WeierstrassMarkedValueRelation_M70814

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.J

open UpperHalfPlane ModularForm
open scoped MatrixGroups

noncomputable section

def satisfies_hypersurface_equations (g : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∀ d : ℤ, (∀ i j, d ∣ g i j) → IsUnit d

def continuous_at_gram_of_coordinates (g : Matrix (Fin 2) (Fin 2) ℤ) : ℕ :=
  Int.gcd (Int.gcd (g 0 0) (g 0 1) : ℤ) (Int.gcd (g 1 0) (g 1 1) : ℤ)

def coefficient_bound_of_algebraic_independence (N : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![N, 0; 0, 1]

def binary_integral_matrix (a b c κ : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![κ, -c; a, κ + b]

def alg_indep_matrix_polynomial_condition : Prop :=
  ∀ (m : ℕ) (f : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ)), ∃ P : Polynomial ℂ, P.natDegree ≤ m ∧
    ∀ τ : ℍ, f τ = discriminant τ ^ m * P.eval (modular_function τ)

def coefficient_bound_polynomial_matrix_condition : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ Φ : Polynomial (Polynomial ℂ), Φ ≠ 0 ∧
    ∀ x y : ℂ, Polynomial.evalEval x y Φ = 0 ↔ complex_polynomial_relation N x y

def orthogonal_projection_differential_condition : Prop := alg_indep_matrix_polynomial_condition ∧ coefficient_bound_polynomial_matrix_condition

def alg_indep_polynomial_matrix_condition : Prop :=
  ∀ g : Matrix (Fin 2) (Fin 2) ℤ, satisfies_hypersurface_equations g → 0 < g.det →
    ∃ γ γ' : SL(2, ℤ),
      g = (γ' : Matrix (Fin 2) (Fin 2) ℤ) * coefficient_bound_of_algebraic_independence g.det * (γ : Matrix (Fin 2) (Fin 2) ℤ)

def polynomial_matrix_property_2 : Prop :=
  ∀ (g : Matrix (Fin 2) (Fin 2) ℤ) (z w : ℂ), z ∈ matrix_point_compatibility → mobius_relation g z w →
    complex_polynomial_relation (g.det / (continuous_at_gram_of_coordinates g : ℤ) ^ 2).toNat (complex_differential_factor z) (complex_differential_factor w)

def polynomial_matrix_bound_1 : Prop :=
  ∀ (N : ℕ) (z w : ℂ), z ∈ matrix_point_compatibility → w ∈ matrix_point_compatibility → complex_polynomial_relation N (complex_differential_factor z) (complex_differential_factor w) →
    ∃ g : Matrix (Fin 2) (Fin 2) ℤ, satisfies_hypersurface_equations g ∧ g.det = (N : ℤ) ∧ mobius_relation g z w

def matrix_polynomial_relation_1 : Prop := polynomial_matrix_property_2 ∧ polynomial_matrix_bound_1

def complex_polynomial_relation_symm : Prop := ∀ (N : ℕ) (x y : ℂ), complex_polynomial_relation N x y → complex_polynomial_relation N y x

def polynomial_root_condition_3 : Prop :=
  ∀ (N M : ℕ) (x y w : ℂ), complex_polynomial_relation N x y → complex_polynomial_relation M y w → ∃ K : ℕ, complex_polynomial_relation K x w

def cm_invariance_under_polynomial_relation : Prop := ∀ (N : ℕ) (x y : ℂ), complex_polynomial_relation N x y → (IsCM_1 x ↔ IsCM_1 y)

def polynomial_symmetry_root_and_matrix_conditions : Prop := complex_polynomial_relation_symm ∧ polynomial_root_condition_3 ∧ cm_invariance_under_polynomial_relation

def polynomial_matrix_condition_2 : Prop :=
  ∀ (τ : ℂ) (a b c κ : ℤ), τ ∈ matrix_point_compatibility → a ≠ 0 →
    (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0 →
    (∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → IsUnit d) → (2 * κ + b = 2 ∨ 2 * κ + b = 3) →
      mobius_relation (binary_integral_matrix a b c κ) τ τ ∧ satisfies_hypersurface_equations (binary_integral_matrix a b c κ) ∧
        max 2 ((|b ^ 2 - 4 * a * c| : ℤ) / 4 : ℝ) ≤ ((binary_integral_matrix a b c κ).det : ℝ) ∧
          (binary_integral_matrix a b c κ).det ≤ |b ^ 2 - 4 * a * c|

def polynomial_matrix_condition_4 : Prop := ∀ x : ℂ, IsCM_1 x ↔ ∃ N : ℕ, 2 ≤ N ∧ complex_polynomial_relation N x x

def polynomial_transform_condition_1 : Prop :=
  ∀ x : ℂ, IsCM_1 x ↔ ∃ L : PeriodPair, EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L = x ∧
    ∃ β : ℂ, β ∉ Set.range (Int.cast : ℤ → ℂ) ∧ ∀ ω ∈ L.lattice, β * ω ∈ L.lattice

def polynomial_normalization_condition_2 : Prop := polynomial_matrix_condition_2 ∧ polynomial_matrix_condition_4 ∧ polynomial_transform_condition_1

def polynomial_matrix_identity_and_normalization : Prop := alg_indep_polynomial_matrix_condition ∧ matrix_polynomial_relation_1 ∧ polynomial_symmetry_root_and_matrix_conditions ∧ polynomial_normalization_condition_2

def polynomial_matrix_condition_28 : Prop := EllipticFunctionArithmetic.P.complex_sequence_estimate ∧ EllipticFunctionArithmetic.P.mutual_dependence_and_separation_1 ∧ EllipticFunctionArithmetic.P.continuous_derivative_bound_3 ∧ orthogonal_projection_differential_condition ∧ polynomial_matrix_identity_and_normalization

theorem identity_satisfies_hypersurface_equations : satisfies_hypersurface_equations (1 : Matrix (Fin 2) (Fin 2) ℤ) := fun d h =>
  isUnit_of_dvd_one (by simpa using h 0 0)

theorem gram_coordinates_one : continuous_at_gram_of_coordinates (1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  simp [continuous_at_gram_of_coordinates]

theorem det_eq_prod_eigenvalues_1 (N : ℤ) : (coefficient_bound_of_algebraic_independence N).det = N := by
  simp [coefficient_bound_of_algebraic_independence, Matrix.det_fin_two_of]

theorem det_binary_matrix (a b c κ : ℤ) : (binary_integral_matrix a b c κ).det = κ * (κ + b) + a * c := by
  simp [binary_integral_matrix, Matrix.det_fin_two_of]
  ring

theorem det_special_matrix_eq_two : (binary_integral_matrix 1 0 1 1).det = 2 := by
  rw [det_binary_matrix]; norm_num

theorem mobius_relation_at_imaginary_unit : mobius_relation (binary_integral_matrix 1 0 1 1) Complex.I Complex.I := by
  refine ⟨by rw [det_special_matrix_eq_two]; norm_num, ?_⟩
  simp [binary_integral_matrix]
  ring_nf
  simp [Complex.I_sq]
  ring

end

end EllipticFunctionArithmetic.J
