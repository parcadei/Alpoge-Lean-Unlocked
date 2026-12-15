module

public import P.FiniteFamilyType_M31606

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.LatticeSpanningWitness

open com_125 ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate

def logarithmic_threshold_1 (β₀ : ℝ) : ℝ := min (β₀ / 3) (1 / 500)

def exists_finite_rational_representatives (β : ℝ) (r h₀ : ℕ) : ℕ := (coordinates_of_weight_operator β r + 1) * 2 ^ h₀

def representative_index_equiv (β : ℝ) (r h₀ : ℕ) : Fin (exists_finite_rational_representatives β r h₀) ≃ Fin (coordinates_of_weight_operator β r + 1) × Fin (2 ^ h₀) :=
  finProdFinEquiv.symm

def integer_scale_index (η β : ℝ) (r h₀ : ℕ) (t : Fin (exists_finite_rational_representatives β r h₀)) : ℤ → ℕ :=
  dyadic_coordinate_index η β r h₀ (representative_index_equiv β r h₀ t)

def logarithmic_offset (η β : ℝ) : ℤ := ⌈Real.log (7 / 5 * (1 - β)) / η⌉

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.LatticeSpanningWitness
