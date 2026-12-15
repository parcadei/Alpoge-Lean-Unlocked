import P.WittRowMatrix_M90041
import P.FiniteMatrixCondition_M49097

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)

def finite_modular_transfer : Prop := independent_sum_bound fun ζ ξ κ => SumPullbackCompatibility ζ ξ κ → ∀ l, local_index_bounded ξ l → local_measure_distance_bound ξ l

def residue_entropy_dist_bound : Prop := prime_measure_square_corner_bounds → independent_sum_bound fun {p} _ _ _ {n} ζ ξ κ => SumPullbackCompatibility ζ ξ κ →
  ∀ κ₁ l, IndependentSumAdditivity ζ κ κ₁ l → ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z Z' : A → characteristic_locus → ZMod (p ^ n)) (V : B → characteristic_locus → ZMod (p ^ n)),
    siegel_uniformization_1 (fun ω α => Sum.elim Z V α ω) → siegel_uniformization_1 (fun ω α => Sum.elim Z' V α ω) →
    (∀ b, ∃ N, level_set_compatibility ζ ξ (Sum.elim Z V) (.inr b) N ∧ level_set_compatibility ζ ξ (Sum.elim Z' V) (.inr b) N) →
    ∀ (b : B) (k : A) (c : ℕ) (t : PrimeLocalAnalysis.padic_matrix_set_transform p) (j : Fin n),
      dist (ξ (Sum.elim Z V) (witt_coordinate_row_1 b k c t) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) (witt_coordinate_row_1 b k c t) (Pi.single ((), j) 1)) ≤ 4 * l * √(PrimeLocalAnalysis.H fun ω => Z k ω - Z' k ω)

def finite_residue_condition_5 : Prop := prime_measure_square_corner_bounds → submodule_residue_condition → prime_residue_condition_4 → prime_congruence_condition_2 → prime_residue_hypothesis_7 → prime_measure_hypothesis →
  residue_entropy_dist_bound → independent_sum_bound fun ζ ξ κ => SumPullbackCompatibility ζ ξ κ →
  ∀ κ₁ l, IndependentSumAdditivity ζ κ κ₁ l → local_index_bounded ξ l

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
