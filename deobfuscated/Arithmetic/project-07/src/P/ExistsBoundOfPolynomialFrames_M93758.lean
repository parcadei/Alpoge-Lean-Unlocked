module
public import P.NumberFieldTowerCondition_M35896
public import P.IntegralZeroSetBounds_M05040
public import Mathlib.NumberTheory.Divisors

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.Pair
open w_arith.PolynomialMeasure_10.MvPolynomialComposition_1 MvPolynomial

def exponent_lattice_slice (e z : Fin 4 → ℤ) : Set (Fin 4 → ℤ) :=
  {y | y ≠ 0 ∧ z - y ≠ 0 ∧ e ⬝ᵥ y = 0 ∧ e ⬝ᵥ (z - y) = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧
    complex_family_size (integer_vector_transform y) ≤ complex_family_size e ∧ complex_family_size (integer_vector_transform (z - y)) ≤ complex_family_size e}

def integer_four_pairing (e Y : Fin 4 → ℤ) : ℤ := Finset.univ.gcd fun p : Fin 4 × Fin 4 => e p.1 * Y p.2 - e p.2 * Y p.1

def iteration_bound (ε : ℝ) : ℝ := (1 + 2 / ε) ^ (2 : ℝ) ^ (1 / ε)

def is_dedekind_bound : Prop := ∀ ε > (0 : ℝ), ∀ N : ℕ, 0 < N → (N.divisors.card : ℝ) ≤ iteration_bound ε * (N : ℝ) ^ ε

def absolute_value_comparison_1 : Prop := ∀ e Y : Fin 4 → ℤ, integer_vector_weight_1 e = 1 → e ⬝ᵥ Y = 0 → Y ≠ 0 →
  0 < integer_four_pairing e Y ∧ ∃ (s : ℤ) (y₁ : Fin 4 → ℤ), Y = s • e + integer_four_pairing e Y • y₁ ∧ |s| ≤ integer_four_pairing e Y ∧
    ∀ j, |y₁ j| ≤ |Y j| + |e j|

def binary_polynomial_condition_3 : Prop := ∀ e z y : Fin 4 → ℤ, integer_vector_weight_1 e = 1 → y ∈ exponent_lattice_slice e z →
  0 < integer_four_pairing e (z - (2 : ℤ) • y) ∧ integer_four_pairing e (z - (2 : ℤ) • y) ∣ complex_family_size z

def binary_polynomial_bound_1 : Prop := ∀ (e Y u v : Fin 4 → ℤ) (g : ℤ), e ⬝ᵥ Y = 0 → e ⬝ᵥ u = 0 → e ⬝ᵥ v = 0 → Y ⬝ᵥ u = 0 →
  Y ⬝ᵥ v = 0 → (∃ i j, u i * v j ≠ u j * v i) → (∀ i j, integer_four_pairing e Y * g ∣ 4 * (u i * v j - u j * v i)) →
    g ^ 2 * complex_family_size e * complex_family_size Y ≤ 16 * (complex_family_size u * complex_family_size v - (u ⬝ᵥ v) ^ 2)

def binary_polynomial_estimate : Prop := ∀ (e e' w₁ w₂ v₁ v₂ : Fin 4 → ℤ) (g c α₁ α₂ β₁ β₂ : ℤ), integer_vector_weight_1 e = 1 → g ≠ 0 →
  (∀ q : ℕ, q.Prime → (q : ℤ) ∣ c → (α₁ = 0 ∨ padicValInt q g ≤ padicValInt q α₁) ∧
    (α₂ = 0 ∨ padicValInt q g ≤ padicValInt q α₂)) →
  (2 : ℤ) • (α₁ • e' + g • w₁) = β₁ • e + c • v₁ → (2 : ℤ) • (α₂ • e' + g • w₂) = β₂ • e + c • v₂ →
    ∀ i j, c * g ∣ 4 * ((α₁ * e' i + g * w₁ i) * (α₂ * e' j + g * w₂ j) -
      (α₁ * e' j + g * w₁ j) * (α₂ * e' i + g * w₂ i))

def number_field_place_extension_condition : Prop := ∀ (B : ℕ) (δ : ℝ), 0 < δ → 1 ≤ B → ∃ (N : ℕ) (cell : (Fin 4 → ℤ) → Fin N),
  (N : ℝ) ≤ (Real.logb 2 B + 2) * (8 * Real.exp (δ * Real.log B) + 2) ^ 4 ∧ ∀ y y' : Fin 4 → ℤ, y ≠ 0 → y' ≠ 0 →
    complex_family_size y ≤ B → complex_family_size y' ≤ B → cell y = cell y' →
      ∀ j, ((y j - y' j : ℤ) : ℝ) ^ 2 * Real.exp (2 * δ * Real.log B) ≤ complex_family_size y

def binary_polynomial_growth_1 : Prop := ∀ D : ℕ, ∀ ε > (0 : ℝ), ∃ K : ℝ, ∀ (e z : Fin 4 → ℤ) (j₁ j₂ m : Fin 4)
  (G : MvPolynomial (Fin 2) ℚ), z ≠ 0 → e m ≠ 0 → j₁ ≠ j₂ → m ≠ j₁ → m ≠ j₂ → G ≠ 0 → G.totalDegree ≤ D →
    ({y : Fin 4 → ℤ | e ⬝ᵥ y = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧ eval ![(y j₁ : ℚ), y j₂] G = 0}.ncard : ℝ) ≤
      K * (complex_family_size z : ℝ) ^ ε

def binary_polynomial_criterion : Prop := ∀ δ > (0 : ℝ), ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ (e z : Fin 4 → ℤ) (c : ℤ) (S : Finset (Fin 4 → ℤ)),
  integer_vector_weight_1 e = 1 → complex_family_size e ≤ B → complex_family_size z ≤ B → (∀ y ∈ S, y ∈ exponent_lattice_slice e z ∧ integer_four_pairing e (z - (2 : ℤ) • y) = c) →
    (∀ y ∈ S, ∀ y' ∈ S, ∀ j, ((y j - y' j : ℤ) : ℝ) ^ 2 * Real.exp (2 * δ * Real.log B) ≤ complex_family_size y) →
      (S.card : ℝ) ≤ Real.exp (δ * Real.log B)

def polynomial_divisor_condition : Prop := absolute_value_comparison_1 → binary_polynomial_condition_3
def polynomial_divisor_bound : Prop := exists_integral_zero_with_coordinate_control → binary_polynomial_growth_1 → absolute_value_comparison_1 → binary_polynomial_bound_1 → binary_polynomial_estimate → binary_polynomial_criterion
def polynomial_divisor_growth : Prop := number_field_place_extension_condition → is_dedekind_bound → binary_polynomial_condition_3 → binary_polynomial_criterion → ∃ C : ℝ → ℝ, admissible_support_index.real_bound_condition_1 C

theorem exists_bound_of_polynomial_frames (frames : exists_integral_zero_with_coordinate_control) (exists_bounded_integral_vectors : binary_polynomial_growth_1) (divisors : is_dedekind_bound)
    (decomposition : absolute_value_comparison_1) (wedge : binary_polynomial_bound_1) (h_arg_10589 : binary_polynomial_estimate) (cells : number_field_place_extension_condition)
    (content : polynomial_divisor_condition) (exists_solution_of_finitely_satisfiable : polynomial_divisor_bound) (pair : polynomial_divisor_growth) : ∃ C : ℝ → ℝ, admissible_support_index.real_bound_condition_1 C :=
  pair cells divisors (content decomposition) (exists_solution_of_finitely_satisfiable frames exists_bounded_integral_vectors decomposition wedge h_arg_10589)

end w_arith.PolynomialMeasure_10.Pair
