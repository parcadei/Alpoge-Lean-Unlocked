module

public import P.TranslatedFrame_M79430
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.AdjointRelationOfTraceSqEq_M13756

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)

def local_residue_of_independence : Prop := prime_measure_square_corner_bounds → independent_sum_bound fun _ ξ _ => residue_independence_condition ξ → local_index_admissible ξ ∧ local_residue_condition_1 ξ

def residue_matrix_bound_2 : Prop := prime_measure_square_corner_bounds → independent_sum_bound fun _ ξ κ => residue_independence_condition ξ → local_measure_index_real_condition ξ κ

def residue_matrix_relation : Prop := prime_measure_square_corner_bounds → independent_sum_bound fun _ ξ _ => residue_independence_condition ξ → local_prime_condition_1 ξ

def arithmetic_elimination_condition_1 : Prop := prime_measure_square_corner_bounds → independent_sum_bound fun _ ξ _ => residue_independence_condition ξ → is_admissible_residue_matrix ξ

def residue_ring_matrix_condition_1 : Prop := prime_measure_square_corner_bounds → independent_sum_bound fun {p} _ _ _ {n} ζ ξ _ => residue_independence_condition ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (witt_vector_ring p)) (a : σ × Fin n → ℝ≥0), IsUnit M.det →
    (∀ E : σ → characteristic_locus → ZMod (p ^ n), siegel_uniformization_1 (fun ω α => E α ω) → ξ E M a = ζ E a) →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)),
      siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → ξ Z (M * w) a = ξ Z w a

def teichmuller_diagonal_identity_1 : Prop := prime_measure_square_corner_bounds → independent_sum_bound fun {p} _ _ _ {n} ζ ξ _ => residue_independence_condition ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a (t : σ → (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ),
    siegel_uniformization_1 (fun ω α => E α ω) → ξ E (Matrix.diagonal fun α => WittVector.teichmuller p (t α : PrimeLocalAnalysis.padic_matrix_set_transform p)) a = ζ E a

def residue_matrix_condition_5 : Prop := prime_measure_square_corner_bounds → independent_sum_bound fun {p} _ _ _ {n} ζ ξ _ => residue_independence_condition ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a (u : σ → witt_vector_ring p),
    siegel_uniformization_1 (fun ω α => E α ω) → (∀ α, (p : witt_vector_ring p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

def residue_matrix_condition_2 : Prop := prime_measure_square_corner_bounds → residue_ring_matrix_condition_1 → teichmuller_diagonal_identity_1 → residue_matrix_condition_5 →
  independent_sum_bound fun _ ξ _ => residue_independence_condition ξ → indexed_prime_residue_condition ξ

def residue_matrix_condition_7 : Prop := prime_measure_square_corner_bounds → independent_sum_bound fun {p} _ _ _ {n} ζ ξ _ => residue_independence_condition ξ → indexed_prime_residue_condition ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a (α γ : σ) (i : ℕ) (χ : witt_vector_ring p), α ≠ γ →
    siegel_uniformization_1 (fun ω α => E α ω) → (∀ m, norm_kronecker_eq_mul (fun j => a (α, j)) (m + i) ≤ norm_kronecker_eq_mul (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (witt_vector_ring p)).updateRow α (Pi.single α (1 : witt_vector_ring p) + ((p : witt_vector_ring p) ^ i * χ) • (Pi.single γ (1 : witt_vector_ring p) : σ → witt_vector_ring p))) a = ζ E a

def row_add_invariance_criterion : Prop := prime_measure_square_corner_bounds → residue_ring_matrix_condition_1 → residue_matrix_condition_7 → independent_sum_bound fun _ ξ _ => residue_independence_condition ξ → indexed_prime_residue_condition ξ →
  row_add_invariant ξ

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
