import P.PrimeCongruenceCondition_M09817
import P.CoordinatePairWeight_M72494

open scoped NNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

open Classical in
def modular_prime_condition_8 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (n : ℕ) (ξ : local_measure_index W n) (κ : ℝ) (ζ : IndependentSum W n),
  SumPullbackCompatibility ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : witt_vector_ring p)
    (a : σ × Fin n → ℝ≥0) (β : B) (j : Fin n) (θ : ℝ≥0) (c : weighted_atlas_transform.TranscendentalParameter (weighted_atlas_transform.ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (PrimeLocalAnalysis.padic_matrix_set_transform p) p) W.M),
    siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → Function.Injective (Sum.elim top bot) →
    (∀ β', weight_vector_condition (fun i => a (top β', i)) fun i => a (bot β', i)) →
    PadicRowComparison ξ κ Z w (top β) (bot β) (coordinate_pair_weight (top β) (bot β) j)
      (insert ((s.coeff 0 : PrimeLocalAnalysis.padic_matrix_set_transform p)) (Finset.univ.image fun v => ((N v : witt_vector_ring p).coeff 0 : PrimeLocalAnalysis.padic_matrix_set_transform p))) c →
    WeightedRowPairData ξ κ Z w top bot N s a (θ • coordinate_pair_weight (top β) (bot β) j) (θ • c)

def prime_residue_of_modular_witnesses : Prop := has_root_mod_prime → residue_approximation_transfer → prime_congruence_condition_1 → modular_prime_congruence_condition → modular_prime_condition_8 →
  identity_matrix_witness → modular_matrix_witness → ExactFibreBounds.auxiliary_hypothesis → local_measure_of_independent_sum_conditions

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
