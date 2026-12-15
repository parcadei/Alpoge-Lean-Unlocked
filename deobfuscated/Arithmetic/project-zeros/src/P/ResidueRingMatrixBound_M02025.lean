module

public import P.ResidueRingMatrixCondition_M21139
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.AdjointRelationOfTraceSqEq_M13756

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone ExtendedRiemannHypothesis_1.PrimeReduction_3

def modular_matrix_condition_2 : Prop := prime_measure_square_corner_bounds → residue_ring_matrix_condition_1 → teichmuller_diagonal_identity_1 → independent_sum_bound fun {p} _ _ _ {n} ζ ξ _ =>
  residue_independence_condition ξ → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a (α γ : σ) (i : ℕ)
    (t : PrimeLocalAnalysis.padic_matrix_set_transform p), α ≠ γ → siegel_uniformization_1 (fun ω α => E α ω) → (∀ m, norm_kronecker_eq_mul (fun j => a (α, j)) (m + i) ≤ norm_kronecker_eq_mul (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (witt_vector_ring p)).updateRow α
      (Pi.single α (1 : witt_vector_ring p) + ((p : witt_vector_ring p) ^ i * WittVector.teichmuller p t) • (Pi.single γ (1 : witt_vector_ring p) : σ → witt_vector_ring p)))
      a = ζ E a

def residue_ring_matrix_bound : Prop := prime_measure_square_corner_bounds → local_residue_of_independence → residue_matrix_relation → residue_matrix_bound_2 → residue_ring_matrix_condition_1 → teichmuller_diagonal_identity_1 → modular_matrix_condition_2 →
  independent_sum_bound fun {p} _ _ _ {n} ζ ξ _ => residue_independence_condition ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a (u : σ → witt_vector_ring p),
    siegel_uniformization_1 (fun ω α => E α ω) → (∀ α, (p : witt_vector_ring p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
