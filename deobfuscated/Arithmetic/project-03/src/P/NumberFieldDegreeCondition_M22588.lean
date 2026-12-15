module
public import P.AugmentedMatrix_M31977
public import P.IndexedCoefficients_M50044
public import P.AugmentedCoordinateVector_M43861
public import P.ExtensionDegreeBudget_M35475
public import P.Kappa40_M96122

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

def number_field_degree_condition_18 : Prop :=
  ∀ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => recursive_independence_bound (fun n R d t => A (n, R, d, t)) p.1 p.2.1 p.2.2

def number_field_height_condition_24 : Prop :=
  ∀ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => augmented_matrix_bound_of_shifted_parameters (fun n R d t => A (n, R, d, t)) p.1 p.2.1 p.2.2

def number_field_basis_condition_1 : Prop :=
  ∀ A : ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => successor_index_growth_bound (fun n d t => A (n, d, t)) p.1 p.2.1 p.2.2

def number_field_embedding_condition_8 : Prop :=
  ∀ A : ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => kappa40_1 (fun n d t => A (n, d, t)) p.1 p.2.1 p.2.2

def number_field_discriminant_condition_3 : Prop :=
  ∀ A : ℕ × ℕ × ℕ → ℕ, Computable A →
    (Computable fun p : ℕ × ℕ => finite_family_degree_bound (fun n d t => A (n, d, t)) p.1 p.2) ∧
      Computable fun n : ℕ => augmented_coordinate_pair_bound (fun n d t => A (n, d, t)) n

def number_field_uniformity_condition : Prop :=
  ∀ (A : ℕ × ℕ × ℕ → ℕ) (extension_set_of_finset : ℕ → ℕ), Computable A → Computable extension_set_of_finset →
    Computable fun p : ℕ × ℕ × ℕ => extension_degree_budget (fun n d t => A (n, d, t)) extension_set_of_finset p.1 p.2.1 p.2.2

def arithmetic_field_condition_5 : Prop := ∀ A : ℕ → ℕ → ℕ → ℕ, uniform_independence_bound A → ratio_height_bound_of_power_sum_zero A

end w_arith.Roth_1.Subspace_1
