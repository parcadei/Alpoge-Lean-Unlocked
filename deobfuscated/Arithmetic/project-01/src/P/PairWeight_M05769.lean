import P.SubmodulePreorder_M78562

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def pair_weight {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  (if x.2 = j then 1 else 0) + if (x.2 : ℕ) + 1 = j then 1 else 0

def witt_row_transform {A : Type} (t : witt_vector_ring p) (w : Matrix Bool A (witt_vector_ring p)) : Matrix Bool A (witt_vector_ring p) :=
  paired_row_transform (fun _ : Unit => false) (fun _ => true) t w

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
