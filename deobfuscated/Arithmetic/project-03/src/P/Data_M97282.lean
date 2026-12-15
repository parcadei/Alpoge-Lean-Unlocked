module
public import Mathlib

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open MvPolynomial

def wt (a b : ℕ) : Fin 2 → ℕ := ![a, b]

def exists_partial_specialization_lift (Φ : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : ℤ := eval ![x, y] Φ

def CompatibleTorsionAction (Φ : MvPolynomial (Fin 2) ℤ) : ℝ := ∑ m ∈ Φ.support, |(Φ.coeff m : ℝ)|

def weighted_pair_height (a b : ℕ) (x y : ℤ) : ℝ := max (|(x : ℝ)| ^ ((1 : ℝ) / a)) (|(y : ℝ)| ^ ((1 : ℝ) / b))

def derivation_compatibility_transform (a b δ : ℕ) : ℝ := Real.sqrt (δ * (a + b))

structure Data_1 (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop where
  pos : 0 < a
  le : a ≤ b
  eventually_distance_bound_of_rationality : Nat.Coprime a b
  exi_138 : a + b < δ
  iso : IsWeightedHomogeneous (wt a b) Φ δ
  weierstrass_pole_criterion : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) Φ)
  linear_dependence_of_minpoly_degree_bound : (a = 1 ∧ b = 1) ∨ (¬ (X 0 : MvPolynomial (Fin 2) ℤ) ∣ Φ ∧ ¬ (X 1 : MvPolynomial (Fin 2) ℤ) ∣ Φ)

def derivation_scalar_integrality (a b δ : ℕ) (β C0 C1 : ℝ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, exists_partial_specialization_lift Φ x y ≠ 0 → C0 + C1 * Real.log (CompatibleTorsionAction Φ) ≤ Real.log (weighted_pair_height a b x y) →
    weighted_pair_height a b x y ^ ((δ : ℝ) - derivation_compatibility_transform a b δ - β) < |(exists_partial_specialization_lift Φ x y : ℝ)|

def derivation_scalar_integrality_criterion : Prop :=
  ∀ a b δ : ℕ, ∀ β : ℝ, 0 < β → β ≤ δ - derivation_compatibility_transform a b δ →
    ∃ C0 C1 : ℝ, ∀ Φ : MvPolynomial (Fin 2) ℤ, Data_1 a b δ Φ → derivation_scalar_integrality a b δ β C0 C1 Φ

def mv_polynomial_degree_condition_5 : Prop :=
  ∀ a b δ : ℕ, ∀ β : ℝ, 0 < β → β ≤ δ - derivation_compatibility_transform a b δ →
    ∀ Φ : MvPolynomial (Fin 2) ℤ, Data_1 a b δ Φ → ∃ C0 : ℝ, derivation_scalar_integrality a b δ β C0 0 Φ

def mv_polynomial_support_condition : Prop :=
  ∃ C0 C1 : ℕ × ℕ × ℕ × ℕ → ℕ, Computable C0 ∧ Computable C1 ∧
    ∀ a b δ n : ℕ, 1 / ((n : ℝ) + 1) ≤ δ - derivation_compatibility_transform a b δ →
      ∀ Φ : MvPolynomial (Fin 2) ℤ, Data_1 a b δ Φ →
        derivation_scalar_integrality a b δ (1 / ((n : ℝ) + 1)) (C0 (a, b, δ, n)) (C1 (a, b, δ, n)) Φ

def paired_bound_condition (C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ a b δ n : ℕ, 1 / ((n : ℝ) + 1) ≤ δ - derivation_compatibility_transform a b δ → ∀ Φ : MvPolynomial (Fin 2) ℤ, Data_1 a b δ Φ →
    derivation_scalar_integrality a b δ (1 / ((n : ℝ) + 1)) (C0 a b δ n) (C1 a b δ n) Φ

def polynomial_growth_condition_17 (d : ℕ) (β C0 C1 : ℝ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, F.IsHomogeneous d → Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ x y : ℤ, exists_partial_specialization_lift F x y ≠ 0 → C0 + C1 * Real.log (CompatibleTorsionAction F) ≤ Real.log (max |(x : ℝ)| |(y : ℝ)|) →
      max |(x : ℝ)| |(y : ℝ)| ^ ((d : ℝ) - Real.sqrt (2 * d) - β) < |(exists_partial_specialization_lift F x y : ℝ)|

def weighted_polynomial_hypothesis : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ d - Real.sqrt (2 * d) → ∃ C0 C1 : ℝ, polynomial_growth_condition_17 d β C0 C1

def coefficientNorm_1 (f : Polynomial ℤ) : ℝ := ∑ i ∈ f.support, |(f.coeff i : ℝ)|

def uniform_constant_condition (d : ℕ) (β C0 C1 : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → C0 + C1 * Real.log (coefficientNorm_1 f) ≤ Real.log y →
      (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) < |α - x / y|

def uniform_polynomial_estimate : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ d - Real.sqrt (2 * d) → ∃ C0 C1 : ℝ, uniform_constant_condition d β C0 C1

def mv_polynomial_coefficient_condition : Prop :=
  ∃ C0 C1 : ℕ × ℕ → ℕ, Computable C0 ∧ Computable C1 ∧
    ∀ d n : ℕ, 3 ≤ d → 1 / ((n : ℝ) + 1) ≤ d - Real.sqrt (2 * d) →
      polynomial_growth_condition_17 d (1 / ((n : ℝ) + 1)) (C0 (d, n)) (C1 (d, n)) ∧
      uniform_constant_condition d (1 / ((n : ℝ) + 1)) (C0 (d, n)) (C1 (d, n))

def bivariate_bounds_condition (C0 C1 : ℕ → ℕ → ℕ) : Prop :=
  ∀ d n : ℕ, 3 ≤ d → 1 / ((n : ℝ) + 1) ≤ d - Real.sqrt (2 * d) →
    polynomial_growth_condition_17 d (1 / ((n : ℝ) + 1)) (C0 d n) (C1 d n) ∧ uniform_constant_condition d (1 / ((n : ℝ) + 1)) (C0 d n) (C1 d n)

def weighted_cubic_square_gap (β first_variable_not_mem_ideal : ℝ) : Prop :=
  ∀ x y : ℤ,
    (x ^ 3 ≠ y ^ 2 → first_variable_not_mem_ideal ≤ weighted_pair_height 2 3 x y → weighted_pair_height 2 3 x y ^ (6 - Real.sqrt 30 - β) < |((x ^ 3 - y ^ 2 : ℤ) : ℝ)|) ∧
    (4 * x ^ 3 ≠ y ^ 2 → first_variable_not_mem_ideal ≤ weighted_pair_height 2 3 x y →
      weighted_pair_height 2 3 x y ^ (6 - Real.sqrt 30 - β) < |((4 * x ^ 3 - y ^ 2 : ℤ) : ℝ)|)

def weighted_polynomial_conclusion : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ first_variable_not_mem_ideal : ℝ, weighted_cubic_square_gap β first_variable_not_mem_ideal

def univariate_bound_condition (first_variable_not_mem_ideal : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 → weighted_cubic_square_gap (1 / ((n : ℝ) + 1)) (first_variable_not_mem_ideal n)

def binary_cubic_value_1 (c : Fin 4 → ℤ) (x y : ℤ) : ℤ := c 0 * x ^ 3 + c 1 * x ^ 2 * y + c 2 * x * y ^ 2 + c 3 * y ^ 3

def integer_four_form (c : Fin 4 → ℤ) : ℤ :=
  c 1 ^ 2 * c 2 ^ 2 - 4 * c 0 * c 2 ^ 3 - 4 * c 1 ^ 3 * c 3 - 27 * c 0 ^ 2 * c 3 ^ 2 + 18 * c 0 * c 1 * c 2 * c 3

def binary_cubic_covariant (c : Fin 4 → ℤ) (x y : ℤ) : ℤ :=
  (c 1 ^ 2 - 3 * c 0 * c 2) * x ^ 2 + (c 1 * c 2 - 9 * c 0 * c 3) * x * y + (c 2 ^ 2 - 3 * c 1 * c 3) * y ^ 2

def assemble_complex_blocks (c : Fin 4 → ℤ) (x y : ℤ) : ℤ :=
  (27 * c 0 ^ 2 * c 3 - 9 * c 0 * c 1 * c 2 + 2 * c 1 ^ 3) * x ^ 3
  + (27 * c 0 * c 1 * c 3 - 18 * c 0 * c 2 ^ 2 + 3 * c 1 ^ 2 * c 2) * x ^ 2 * y
  + (-27 * c 0 * c 2 * c 3 + 18 * c 1 ^ 2 * c 3 - 3 * c 1 * c 2 ^ 2) * x * y ^ 2
  + (-27 * c 0 * c 3 ^ 2 + 9 * c 1 * c 2 * c 3 - 2 * c 2 ^ 3) * y ^ 3

theorem binary_cubic_syzygy (c : Fin 4 → ℤ) (x y : ℤ) :
    4 * binary_cubic_covariant c x y ^ 3 - assemble_complex_blocks c x y ^ 2 = 27 * integer_four_form c * binary_cubic_value_1 c x y ^ 2 := by
  unfold binary_cubic_covariant assemble_complex_blocks integer_four_form binary_cubic_value_1; ring

def weight_threshold (β : ℝ) : ℝ := Real.sqrt (15 / 2) + β / 2

def real_pair_condition (β first_variable_not_mem_ideal : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (x y : ℤ), integer_four_form c ≠ 0 → binary_cubic_value_1 c x y ≠ 0 → first_variable_not_mem_ideal ≤ weighted_pair_height 2 3 (binary_cubic_covariant c x y) (assemble_complex_blocks c x y) →
    weighted_pair_height 2 3 (binary_cubic_covariant c x y) (assemble_complex_blocks c x y) ^ (6 - 2 * weight_threshold β) < 27 * |(integer_four_form c : ℝ)| * (binary_cubic_value_1 c x y : ℝ) ^ 2

def weighted_polynomial_reduction_1 : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ first_variable_not_mem_ideal : ℝ, real_pair_condition β first_variable_not_mem_ideal

def height_affine_pair_le (c : Fin 4 → ℤ) : ℝ := max (max |(c 0 : ℝ)| |(c 1 : ℝ)|) (max |(c 2 : ℝ)| |(c 3 : ℝ)|)

def weighted_exponent_condition (β first_variable_not_mem_ideal : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (α : ℝ) (x y : ℤ), c 0 ≠ 0 → (∀ u v : ℤ, v ≠ 0 → binary_cubic_value_1 c u v ≠ 0) →
    (c 0 : ℝ) * α ^ 3 + c 1 * α ^ 2 + c 2 * α + c 3 = 0 → |α| ≤ 1 → 0 < y → 30 * height_affine_pair_le c * max 1 first_variable_not_mem_ideal ≤ y →
      (2 * height_affine_pair_le c * y) ^ (-weight_threshold β) / 150 < |α - x / y|

def polynomial_family_growth_condition : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ first_variable_not_mem_ideal : ℝ, weighted_exponent_condition β first_variable_not_mem_ideal

def effective_independence_condition (first_variable_not_mem_ideal : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 →
    real_pair_condition (1 / ((n : ℝ) + 1)) (first_variable_not_mem_ideal n) ∧ weighted_exponent_condition (1 / ((n : ℝ) + 1)) (first_variable_not_mem_ideal n)

def multivariate_polynomial_bound_condition : Prop := derivation_scalar_integrality_criterion ∧ mv_polynomial_degree_condition_5 ∧ weighted_polynomial_hypothesis ∧ uniform_polynomial_estimate ∧ weighted_polynomial_conclusion ∧ weighted_polynomial_reduction_1 ∧ polynomial_family_growth_condition
def polynomial_matrix_condition_21 : Prop := mv_polynomial_support_condition ∧ mv_polynomial_coefficient_condition

end w_arith.Roth_1
