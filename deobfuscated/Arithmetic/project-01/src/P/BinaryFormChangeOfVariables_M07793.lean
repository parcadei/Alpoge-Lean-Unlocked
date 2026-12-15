module
public import P.HomogeneousBinaryMap_M53531
public import P.PolynomialDependencyCondition_M08075

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def arithmetic_lift_condition : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g h : HomogeneousBinaryMap F δ) (M N : GL (Fin 2) F), f.FilteredMatrixExpansion g M → g.FilteredMatrixExpansion h N → f.FilteredMatrixExpansion h (N * M)

def binary_form_change_of_variables : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g : HomogeneousBinaryMap F δ) (M : GL (Fin 2) F), f.FilteredMatrixExpansion g M →
    ∀ x, g.projective_iterates_proportional ((M : Matrix (Fin 2) (Fin 2) F).mulVec x) ↔ f.projective_iterates_proportional x

def binary_map_bound_iff_of_matrix_expansion : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g : HomogeneousBinaryMap F δ) (M : GL (Fin 2) F) (B : ℕ), f.FilteredMatrixExpansion g M → (g.binary_map_bound_condition B ↔ f.binary_map_bound_condition B)

def ideal_condition_of_binary_form_change : Prop := binary_form_change_of_variables → polynomial_dependency_condition → binary_map_bound_iff_of_matrix_expansion

def exists_binary_map_matrix_expansion : Prop := ∀ (F : Type) [Field F] (δ : ℕ) (f : HomogeneousBinaryMap F δ) (M : GL (Fin 2) F), ∃ g : HomogeneousBinaryMap F δ, f.FilteredMatrixExpansion g M

def dedekind_residue_condition_5 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : HomogeneousBinaryMap F δ) (a b c : Fin 2 → F), f.projective_iterates_proportional a → f.projective_iterates_proportional b →
    f.projective_iterates_proportional c → derivation_expansion_comparison a b ≠ 0 → derivation_expansion_comparison a c ≠ 0 → derivation_expansion_comparison b c ≠ 0 →
      ∃ (g : HomogeneousBinaryMap F δ) (M : GL (Fin 2) F), f.FilteredMatrixExpansion g M ∧ g.MatrixNormConvexity

def number_field_prime_ideal_condition_1 : Prop := exists_binary_map_matrix_expansion → binary_form_change_of_variables → polynomial_dependency_condition → dedekind_residue_condition_5

end w_arith.uniform_boundedness_of_preperiodic_points
