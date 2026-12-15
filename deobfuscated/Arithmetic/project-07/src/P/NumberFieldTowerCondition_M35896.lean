module
public import P.LatticeWeightSum_M65594

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.admissible_support_index

def real_bound_condition_1 (C : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ (B : ℕ) (e z : Fin 4 → ℤ), 1 ≤ B → integer_vector_weight_1 e = 1 →
  complex_family_size e ≤ B → complex_family_size z ≤ B →
    ({y : Fin 4 → ℤ | y ≠ 0 ∧ z - y ≠ 0 ∧ e ⬝ᵥ y = 0 ∧ e ⬝ᵥ (z - y) = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧
      complex_family_size (integer_vector_transform y) ≤ complex_family_size e ∧ complex_family_size (integer_vector_transform (z - y)) ≤ complex_family_size e}.ncard : ℝ) ≤
      C ε * (B : ℝ) ^ ε

def real_function_bound_condition (K : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ), 1 ≤ n →
  lattice_weight_sum 4 n a ≤ K ε * (n : ℝ) ^ ε * lattice_coefficient_functional 4 n a ^ 2

def equal_norm_sum_pair_orthogonality : Prop := ∀ (d : ℕ) (m : ℤ) (x₁ x₂ x₃ x₄ : Fin d → ℤ), complex_family_size x₁ = m → complex_family_size x₂ = m →
  complex_family_size x₃ = m → complex_family_size x₄ = m → x₁ + x₂ = x₃ + x₄ →
    (x₁ + x₂) ⬝ᵥ (x₁ - x₃) = 0 ∧ (x₁ + x₂) ⬝ᵥ (x₁ - x₄) = 0 ∧ (x₁ - x₃) ⬝ᵥ (x₁ - x₄) = 0

def finite_index_condition_10 : Prop := ∀ (d : ℕ) (x y : Fin d → ℤ),
  0 ≤ integer_vector_weight_1 x ∧ (∀ i, integer_vector_weight_1 x ∣ x i) ∧ (x ≠ 0 → 0 < integer_vector_weight_1 x ∧ integer_vector_weight_1 (integer_vector_transform x) = 1) ∧
    x = integer_vector_weight_1 x • integer_vector_transform x ∧ complex_family_size (integer_vector_transform (-x)) = complex_family_size (integer_vector_transform x) ∧
    (x ⬝ᵥ y = 0 ↔ integer_vector_transform x ⬝ᵥ y = 0 ∨ x = 0) ∧ complex_family_size (integer_vector_transform x) ≤ complex_family_size x

def number_field_tower_condition : Prop := ∀ (d n : ℕ) (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop) (K : ℝ)
  (a : (Fin d → ℤ) → ℂ),
  (∀ p ∈ integer_box d n, ∀ q ∈ integer_box d n, ({derivation_residue_set : (Fin d → ℤ) × (Fin d → ℤ) |
    derivation_residue_set.1 ∈ integer_box d n ∧ derivation_residue_set.2 ∈ integer_box d n ∧ R p q derivation_residue_set.1 derivation_residue_set.2}.ncard : ℝ) ≤ K) →
  (∀ r ∈ integer_box d n, ∀ s ∈ integer_box d n, ({exists_coordinate_slice_degree_lt_three : (Fin d → ℤ) × (Fin d → ℤ) |
    exists_coordinate_slice_degree_lt_three.1 ∈ integer_box d n ∧ exists_coordinate_slice_degree_lt_three.2 ∈ integer_box d n ∧ R exists_coordinate_slice_degree_lt_three.1 exists_coordinate_slice_degree_lt_three.2 r s}.ncard : ℝ) ≤ K) →
  quartic_relation_sum d n R a ≤ K * lattice_coefficient_functional d n a ^ 2

def quadruple_weight_union_bound_and_swap : Prop := ∀ (d n : ℕ) (R S : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop)
  (a : (Fin d → ℤ) → ℂ),
  ((∀ x₁ x₂ x₃ x₄, R x₁ x₂ x₃ x₄ → S x₁ x₂ x₃ x₄) → quartic_relation_sum d n R a ≤ quartic_relation_sum d n S a) ∧
  quartic_relation_sum d n (fun x₁ x₂ x₃ x₄ => R x₁ x₂ x₃ x₄ ∨ S x₁ x₂ x₃ x₄) a ≤ quartic_relation_sum d n R a + quartic_relation_sum d n S a ∧
  quartic_relation_sum d n (fun x₁ x₂ x₃ x₄ => R x₁ x₃ x₂ x₄) a = quartic_relation_sum d n R a

def point_satisfies_system : Prop := ∀ (d n : ℕ) (a : (Fin d → ℤ) → ℂ),
  quartic_relation_sum d n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ (x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄)) a ≤
    3 * lattice_coefficient_functional d n a ^ 2

def absolute_value_measure_condition : Prop := ∀ (d : ℕ) (x₁ x₂ x₃ x₄ : Fin d → ℤ), x₁ + x₂ = x₃ + x₄ →
  (x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄) ∨ integral_vector_relation (x₁ + x₂) (x₁ - x₃) (x₁ - x₄) ∨
    integral_vector_relation (x₁ - x₃) (x₁ + x₂) (x₁ - x₄) ∨ integral_vector_relation (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)

def weighted_quadruple_bound : Prop := ∀ C : ℝ → ℝ, real_bound_condition_1 C → ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ), 1 ≤ n →
  quartic_relation_sum 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ integral_vector_relation (x₁ + x₂) (x₁ - x₃) (x₁ - x₄)) a ≤
    C ε * 4 ^ ε * (n : ℝ) ^ ε * lattice_coefficient_functional 4 n a ^ 2

def quartic_relation_sum_bound_fin_four : Prop := ∀ C : ℝ → ℝ, real_bound_condition_1 C → ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ), 1 ≤ n →
  quartic_relation_sum 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ integral_vector_relation (x₁ - x₃) (x₁ + x₂) (x₁ - x₄)) a ≤
    C ε * 4 ^ ε * (n : ℝ) ^ ε * lattice_coefficient_functional 4 n a ^ 2

def finite_tuple_condition : Prop := ∀ C : ℝ → ℝ, real_bound_condition_1 C → ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ),
  1 ≤ n → quartic_relation_sum 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ integral_vector_relation (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)) a ≤
    C ε * 4 ^ ε * (n : ℝ) ^ ε * lattice_coefficient_functional 4 n a ^ 2

end w_arith.PolynomialMeasure_10.admissible_support_index
