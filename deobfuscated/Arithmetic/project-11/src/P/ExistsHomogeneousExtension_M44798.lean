import P.ConstantH_M44363

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.polynomial_lifting_property
open MvPolynomial

abbrev tower_index (ι φ : Type) (s : ℕ) : Type := ι ⊕ (Unit ⊕ (Fin s × φ) × Fin 4)

abbrev homogeneous_extension_parameter_space (κ φ : Type) (s : ℕ) : Type := κ ⊕ (Fin s × φ) × Fin 2

section
variable {ι κ φ : Type} {s : ℕ}

def distinguished_tower_index : tower_index ι φ s := Sum.inr (Sum.inl ())

def block_coordinate_index_1 (j : Fin s) (f : φ) (a : Fin 4) : tower_index ι φ s :=
  Sum.inr (Sum.inr ((j, f), a))

def monomial_count_1 (n k : ℕ) : ℕ := 4 * (n + 1) * k ^ 2

def degree_constant_2 (k : ℕ) : ℝ := 1 / (40 * (k : ℝ) ^ 6)

def polynomial_degree_bound_12 (k : ℕ) : ℕ := 1000 * k ^ 8

def polynomial_index_bound_2 (k : ℕ) : ℕ := 4 * k

def weighted_coordinate_degree (n k : ℕ) (τ : ι → ℝ) (l : ι) : ℕ := ⌈(monomial_count_1 n k : ℝ) * τ l⌉₊

def weighted_degree_2 (w : ι → ℕ) (U : MvPolynomial ι ℤ) : ℕ := U.support.sup fun a => Finsupp.weight w a

def exists_homogeneous_extension (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) : MvPolynomial (tower_index ι φ s) ℤ :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a +
    Finsupp.single (distinguished_tower_index : tower_index ι φ s) (E - Finsupp.weight w a)) (U.coeff a)

def degree_weight_1 (n k : ℕ) : ℝ := (1 / (monomial_count_1 n k : ℝ) + degree_constant_2 k) / polynomial_index_bound_2 k

def tower_coordinate_data (n k : ℕ) (τ : ι → ℝ) (u : ℕ → φ → MvPolynomial ι ℤ) : tower_index ι φ s → ℝ
  | Sum.inl l => weighted_coordinate_degree n k τ l * degree_weight_1 n k
  | Sum.inr (Sum.inl _) => degree_weight_1 n k
  | Sum.inr (Sum.inr ((j, f), a)) => (![1 / (4 * (polynomial_index_bound_2 k : ℝ)),
      weighted_degree_2 (weighted_coordinate_degree n k τ) (u j f) * degree_weight_1 n k,
      (1 / 4 + degree_constant_2 k) / polynomial_index_bound_2 k,
      (1 / (monomial_count_1 n k : ℝ) + 2 * degree_constant_2 k) / polynomial_index_bound_2 k] : Fin 4 → ℝ) a

def weighted_coefficient (k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℝ := (γ j + 1 / (2 * (k : ℝ))) / polynomial_index_bound_2 k

def tower_generator_index (s : ℕ) (j : ℕ) (f : φ) : tower_index ι φ s :=
  if h : j < s then block_coordinate_index_1 ⟨j, h⟩ f 0 else distinguished_tower_index

def integer_polynomial_evaluation [Fintype φ] (s : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (M : ℤ) : ℤ :=
  M * ∏ j : Fin s, ∏ f, eval z (u j f)

def discretization_size (n k q : ℕ) (J : ℝ) : ℕ := ⌈J / ((monomial_count_1 n k : ℝ) * Real.log q)⌉₊

def polynomial_family_evaluation_bound_1 (q : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (j : ℕ) (f : φ) : ℕ :=
  Nat.log q (eval z (u j f)).toNat

def tower_coordinates (n k q : ℕ) (J : ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    tower_index ι φ s → ℤ
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, f), a)) =>
    (![eval z (u j f), (q : ℤ) ^ polynomial_family_evaluation_bound_1 q z u j f,
      ((q : ℤ) ^ discretization_size n k q J * (q : ℤ) ^ (polynomial_family_evaluation_bound_1 q z u j f + 1)) % eval z (u j f),
      ((q : ℤ) ^ discretization_size n k q J * (q : ℤ) ^ (polynomial_family_evaluation_bound_1 q z u j f + 1) -
        ((q : ℤ) ^ discretization_size n k q J * (q : ℤ) ^ (polynomial_family_evaluation_bound_1 q z u j f + 1)) %
          eval z (u j f)) / eval z (u j f)] : Fin 4 → ℤ) a

def auxiliary_index_weight (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    tower_index ι φ s → ℕ
  | Sum.inl l => discretization_size n k q J * weighted_coordinate_degree n k τ l
  | Sum.inr (Sum.inl _) => discretization_size n k q J
  | Sum.inr (Sum.inr ((j, f), a)) => (![polynomial_family_evaluation_bound_1 q z u j f,
      discretization_size n k q J * weighted_degree_2 (weighted_coordinate_degree n k τ) (u j f),
      polynomial_family_evaluation_bound_1 q z u j f + 1, discretization_size n k q J + 1] : Fin 4 → ℕ) a

def weighted_coordinate_polynomial (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) : homogeneous_extension_parameter_space κ φ s → MvPolynomial (tower_index ι φ s) ℤ
  | Sum.inl i => exists_homogeneous_extension (weighted_coordinate_degree n k τ) (weighted_degree_2 (weighted_coordinate_degree n k τ) (ρ i)) (ρ i)
  | Sum.inr ((j, f), a) =>
    (![exists_homogeneous_extension (weighted_coordinate_degree n k τ) (weighted_degree_2 (weighted_coordinate_degree n k τ) (u j f)) (u j f) -
        X (block_coordinate_index_1 j f 0) * X (block_coordinate_index_1 j f 1),
      X (block_coordinate_index_1 j f 2) * X distinguished_tower_index + X (block_coordinate_index_1 j f 3) * X (block_coordinate_index_1 j f 0) - 1] :
      Fin 2 → MvPolynomial (tower_index ι φ s) ℤ) a

end

end ExplicitBounds_1.polynomial_lifting_property
