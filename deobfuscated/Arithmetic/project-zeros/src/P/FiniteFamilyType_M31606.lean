module
public import P.CoordinatesOfWeightOperator_M75473
public import P.NumberFieldApproximationData_M04769

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate

open com_125 ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

open Classical

def dyadic_coordinate_index (η β : ℝ) (r h₀ : ℕ) (x : Fin (coordinates_of_weight_operator β r + 1) × Fin (2 ^ h₀)) (k : ℤ) : ℕ :=
  ((Finset.range r).filter fun ν =>
    ((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * projections_preserve_neg_eigenspace 1 η β r (x.1 : ℕ) ν k).card

def bounded_configuration_type (β : ℝ) (r h₀ : ℕ) : Type :=
  {x : Fin (coordinates_of_weight_operator β r + 1) × Fin (2 ^ h₀) //
    ((x.1 : ℕ) : ℝ) ≤ β * coordinates_of_weight_operator β r / 20 ∧ ((x.2 : ℕ) : ℝ) + 1 ≤ β * 2 ^ h₀ / 70}

instance (β : ℝ) (r h₀ : ℕ) : Fintype (bounded_configuration_type β r h₀) := by
  unfold bounded_configuration_type; infer_instance

instance (β : ℝ) (r h₀ : ℕ) : DecidableEq (bounded_configuration_type β r h₀) := by
  unfold bounded_configuration_type; infer_instance

abbrev finite_family_type_1 (Φ : Type) (β : ℝ) (r h₀ : ℕ) : Type := Φ × bounded_configuration_type β r h₀

def indexed_scale_count (η β : ℝ) (r h₀ : ℕ) {Φ : Type} (α : finite_family_type_1 Φ β r h₀) : ℤ → ℕ :=
  dyadic_coordinate_index η β r h₀ α.2.1

def finite_family_size_bound (K : ℝ) (n : ℕ) : ℕ := ⌈K * Real.logb 2 n⌉₊

def configuration_index_pair {Φ : Type} {β : ℝ} {r h₀ : ℕ} (φ : Φ) (i : Fin (r + 1)) (x : bounded_configuration_type β r h₀) :
    finite_family_type_1 Φ β r h₀ × Fin (r + 1) :=
  ((φ, x), ⟨r - i, by omega⟩)

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate
