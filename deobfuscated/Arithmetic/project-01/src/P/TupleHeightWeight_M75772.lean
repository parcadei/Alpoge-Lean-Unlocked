import P.HomogeneousRelationOfDenseMultiples_M04686
import P.SeparatedBasisData_M64853
import P.WittLiftCompatibility_M51688
import P.TorsionBound_M63091
import P.ApproximateTranslationWeightBound_M48846

namespace NumberFieldEmbeddings_1

open NumberFieldPolynomials_6 NumberFieldPolynomials_2

def list_complexity_bound_1 (d : ℕ) : ℕ := (d + 1 + ((d ^ 2 + 1 + 2 + 2) * d + (d + 1) + (d ^ 2 + 1 + 2) * d)) * d * d

def tuple_height_weight (B : ℕ) : ℕ := ((integer_tuple_list ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1)).map List.length).sum

def list_size_bound (g N d : ℕ) : ℕ := d * (number_field_polynomial_degree_bound g N + list_complexity_bound_1 d) + 1

def degree_bound_of_parameters (g N d : ℕ) : ℕ := ((4 * N ^ 2) ^ (2 * g)).factorial * d * 16

def period_degree_bound_1 (g N d c : ℕ) : ℕ :=
  c + (1 + c) * polynomial_order_bound g N (1 + tuple_height_weight (3 ^ (1 + c * 2 + 4 ^ g * d + d))) ^ 2

variable (e C : ℕ → ℕ → ℕ) (g N d : ℕ)

def list_computation_bound : ℕ := list_size_bound g N d * (polynomial_order_bound g N ((List.range (d + 1)).map fun k =>
    polynomial_complexity_bound_of_sequence (e k) g N (list_size_bound g N d)).sum ^ 2 + (d * cardinality_bound g N + 4 ^ g + 1) * d + 1) +
  d * ((List.range (d + 1)).map fun k =>
    ((List.range (bound (e k) (separated_basis_degree_bound g N (list_size_bound g N d)) + 1)).map (C k)).sum).sum

def computation_limit : ℕ := period_degree_bound_1 g N d (list_computation_bound e C g N d)

def list_encoding_bound : ℕ := computation_limit e C g N (degree_bound_of_parameters g N d) + degree_bound_of_parameters g N d

def computable_list_condition_1 : Prop := ∀ e C : ℕ → ℕ → ℕ,
  (∀ g N d : ℕ, g ≠ 0 → 2 * matrix_dimension_bound_1 g ≤ N →
    (4 ∣ N → (∀ k ≤ d, degree_bound_condition_3 k (e k) (C k)) → integer_parameter_condition g N d (computation_limit e C g N d) fun _ => True) ∧
      (8 ∣ N → (∀ k ≤ degree_bound_of_parameters g N d, degree_bound_condition_3 k (e k) (C k)) →
        frame_degree_condition g N d (list_encoding_bound e C g N d))) ∧
  (Computable₂ e → Computable₂ C → (Computable fun x : ℕ × ℕ × ℕ => computation_limit e C x.1 x.2.1 x.2.2) ∧
    Computable fun x : ℕ × ℕ × ℕ => list_encoding_bound e C x.1 x.2.1 x.2.2)

end NumberFieldEmbeddings_1
