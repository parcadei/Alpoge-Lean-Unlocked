module

public import P.ExistsIntegralAdjointSeparator_M34069
public import P.NumberFieldApproximationData_M04769

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteResidueWeights

open ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

abbrev witt_coordinate_bound_3 (m r : ℕ) (Λ : Type) : Type := {α : Λ × Fin (m + 1) // 1 ≤ (α.2 : ℕ) ∧ (α.2 : ℕ) + r < m}

def extend_configuration_weights {m r : ℕ} {Λ : Type} (f : Λ → ℤ → ℕ) : indexed_configuration m r Λ ⊕ witt_coordinate_bound_3 m r Λ → ℤ → ℕ :=
  Sum.elim (induced_integer_profile f) (fun i => shifted_multiplicity m f i.1)

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteResidueWeights
