import P.PrescribedLocalFactors_M75553

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix

def matrix_index_size (g : ℕ) : ℕ := 4 * 4 ^ g

def matrix_dimension (g : ℕ) : ℕ := (g + 3) * matrix_index_size g + 1

abbrev matrix_level_data (g N M : ℕ) : Type :=
  FiniteRelationWitnesses (Fin g) M ⊕ FiniteRelationWitnesses (Fin g) M ⊕ (Option (Fin g) → FiniteRelationWitnesses (Fin g) N) × FiniteRelationWitnesses (Fin g) M

variable {g : ℕ}

noncomputable def PhasedCongruenceEquiv.phased_period_coordinate (γ : PhasedCongruenceEquiv (Fin g)) (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (j : Option (Fin g)) : ℂ :=
  γ.phase a * exists_glued_residue_data Ω (γ.map a) j

noncomputable def theta_coordinate_products (N M : ℕ) (a : V (Fin g)) (χ : FiniteRelationWitnesses (Fin g) 2 → FiniteRelationWitnesses (Fin g) M)
    (ρ : V (Fin g) → Option (Fin g) → ℂ) : matrix_level_data g N M → ℂ
  | .inl b => ρ (field_range_le_of_ratios_generate b) none ^ matrix_dimension g
  | .inr (.inl b) => (∏ c, ρ (field_range_le_of_ratios_generate (χ c)) none) ^ 4 * ρ (field_range_le_of_ratios_generate b) none ^ ((g + 2) * matrix_index_size g + 1)
  | .inr (.inr (I, b)) =>
    (M ^ g * (of fun i j => ex (sym (field_range_le_of_ratios_generate (I i)) a) * ρ (a + field_range_le_of_ratios_generate (I i)) j).det) ^ matrix_index_size g * ρ (field_range_le_of_ratios_generate b) none

def relation_map_condition {M : ℕ} (χ : FiniteRelationWitnesses (Fin g) 2 → FiniteRelationWitnesses (Fin g) M) : Prop :=
  ∀ q : V (Fin g), congruent_mod_valuation 4 q 0 → ∃ c, congruent_mod_valuation 2 (field_range_le_of_ratios_generate (χ c)) q

def matrix_level_bound (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M)) ^ (2 * M ^ (2 * g))

def matrix_dimension_bound_3 (g : ℕ) : ℕ := matrix_dimension g * ((g + 1).factorial + 10 * (g + 2) ^ 3)

def iterated_degree_bound (g M R : ℕ) : ℕ := ((g + 1).factorial * (M * (10 * R) ^ (g + 1)) ^ (g + 1)) ^ matrix_dimension g

def three_parameter_matrix_size_bound (g M R : ℕ) : ℕ := matrix_level_bound g M + matrix_dimension_bound_3 g + 2 ^ matrix_dimension g * iterated_degree_bound g M R +
  M ^ 2 * (2 * g + 2) * R + M ^ (2 * g * (g + 2)) + (g + 1) ^ 2

end NumberFieldEmbeddings_1
