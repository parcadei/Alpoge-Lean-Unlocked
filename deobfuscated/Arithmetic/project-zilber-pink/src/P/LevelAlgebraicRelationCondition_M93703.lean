module
public import P.TorusApproximationOfLinearMaps_M92482
public import P.PolynomialIdentityCondition_M73240

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

def field_level_condition (g M : ℕ) : Prop :=
  ∃ s : Finset (polynomial_index_space_1 g), (rational_polynomial_subalgebra g M : Set (polynomial_index_space_1 g)) =
    Submodule.span (Algebra.adjoin ℚ (Set.range (theta_constant (g := g) M))) (s : Set (polynomial_index_space_1 g))

def level_algebraic_relation_condition (g M : ℕ) : Prop :=
  Algebra.trdeg ℚ (rational_polynomial_subalgebra g M) ≤ Fintype.card (polynomial_grid g)

def relative_polynomial_condition_2 (g M : ℕ) : Prop :=
  ∀ F ∈ rational_polynomial_subalgebra g M, ∃ (D : ℕ) (G : ℕ → polynomial_index_space_1 g),
    (∀ d, G d ∈ rational_polynomial_subalgebra g M ∧ period_degree_condition d (G d)) ∧ F = ∑ d ∈ Finset.range D, G d

def homogeneous_dependence_of_norm_bound (g M : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (k T : ℕ) (F : ι → polynomial_index_space_1 g) (P : polynomial_index_space_1 g),
    (∀ i, F i ∈ rational_polynomial_subalgebra g M ∧ period_degree_condition k (F i)) → 0 < k → P ∈ rational_polynomial_subalgebra g M →
    period_degree_condition (k * T) P → (∃ C : ℝ, ∀ x : complex_coordinate_domain g, ‖P.1 x‖ ≤ C * ‖fun i => (F i).1 x‖ ^ T) →
    ∃ (m : ℕ) (Q : ℕ → MvPolynomial ι ℚ), (∀ j, (Q j).IsHomogeneous (j * T)) ∧
      P ^ m + ∑ j ∈ Finset.range m, MvPolynomial.aeval F (Q (m - j)) * P ^ j = 0

def field_polynomial_bound (g M : ℕ) : Prop :=
  ∀ (ι : Type) (F : ι → polynomial_index_space_1 g), (∀ i, F i ∈ rational_polynomial_subalgebra g M) →
    LinearIndependent (IntermediateField.adjoin ℚ {residue_character_component M}) F → LinearIndependent ℂ F

def eventual_level_conditions_at_multiples_of_four : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M →
    field_level_condition g M ∧ level_algebraic_relation_condition g M ∧ relative_polynomial_condition_2 g M ∧ homogeneous_dependence_of_norm_bound g M ∧
      field_polynomial_bound g M

def derivation_rank_condition (g M : ℕ) : Prop :=
  field_level_condition g M ∧ level_algebraic_relation_condition g M ∧ relative_polynomial_condition_2 g M ∧ homogeneous_dependence_of_norm_bound g M ∧
    field_polynomial_bound g M

end w_arith.AbelianHeights_1
