import P.FlatGradedFrame_M65233
import P.ThetaConstant_M01788

namespace NumberFieldEmbeddings_1

open Matrix

def bounded_lattice_relations {g : ℕ} (H : ℕ) (R : List (List ℤ)) (Λ : AddSubgroup (Fin g → ℂ)) : Prop :=
  ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, ComplexArithmetic.K.Adj_101 Ω ∧ N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ period_subgroup_locus Ω) ∧
    (∀ z ∈ period_subgroup_locus Ω, H.factorial • N *ᵥ z ∈ Λ) ∧ period_matrix_height_condition H Ω ∧ period_matrix_relations R Ω

def matrix_computability_condition : Prop := ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ n, abelian_model_condition n (bounded_lattice_relations (H n) (R n))

def computable_matrix_condition : Prop := NumberFieldPolynomials_2.number_field_polynomial_condition_19 → matrix_computability_condition ∧ computable_lattice_family_card_bound

end NumberFieldEmbeddings_1
