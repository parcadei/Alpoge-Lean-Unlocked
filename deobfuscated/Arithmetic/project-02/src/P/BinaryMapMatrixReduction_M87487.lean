module
public import P.HomogeneousBinaryMap_M53531
public import P.PolynomialDependencyCondition_M08075
public import P.BinaryFormChangeOfVariables_M07793
public import P.BinaryMapArithmeticCondition_M31937

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def finite_bounded_sizes : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ : ℕ) (X : ℝ), {s : ℝ | s ≤ X ∧ ∃ g : HomogeneousBinaryMap F δ, g.size = s}.Finite

def binary_map_matrix_reduction : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ : ℕ) (f : HomogeneousBinaryMap F δ), ¬ f.binary_map_bound_condition 2 →
    ∃ (g : HomogeneousBinaryMap F δ) (M : GL (Fin 2) F), f.FilteredMatrixExpansion g M ∧ binary_map_arithmetic_condition g

def dedekind_height_condition_31 : Prop := finite_bounded_sizes → dedekind_residue_condition_5 → arithmetic_lift_condition → binary_map_matrix_reduction

def coordinate_derivation_of_ideal_conditions : Prop := binary_map_bound_iff_of_matrix_expansion → binary_map_matrix_reduction → coordinate_derivation_condition_2

end w_arith.uniform_boundedness_of_preperiodic_points
