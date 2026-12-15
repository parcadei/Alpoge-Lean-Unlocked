module

public import P.ExistsResidueSpecialization_M80458

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : BlowupSequenceOpenCover L)

def scaled_coordinate_measure (σ : ℕ → ℝ) (r : ℕ) {q : ℕ} (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) : E.w.W.M.F :=
  prime_power_fiber_scaling_finset_sum (Finset.range r) fun j => (σ j - σ (j + 1)).toNNReal • witt_lift_matrix_condition E.w.W (E.exists_residue_specialization (j + 1) X)

def arithmetic_parameter_condition_1 (m r q : ℕ) : Prop :=
  E.sc.Y ^ m * (E.Υ : ℝ) ^ 4 ≤ q ∧ E.P ^ r * E.Υ ^ 4 ≤ q ∧ (q * E.Υ ≤ E.top ∨ q = E.top)

open Classical in
def galois_polynomial_bounds (τ : L ≃ₐ[ℚ] L) (i f : ℕ) : PolynomialListBounds L := fun τ' j => if τ' = τ ∧ j = i then f else 0

open Classical in
def weighted_prime_data (σ : ℕ → ℝ) (r : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) : PrimeSumParameters_1 L :=
  fun τ j k => if (τ, j) = V ∧ k < r then (σ k / (E.A : ℝ)).toNNReal else 0

open Classical in
def prime_data_of_galois_weights (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) (r : ℕ) : PrimeSumParameters_1 L :=
  fun τ j k => if j < E.preserves_product_and_polynomial ∧ E.galois_index_step (τ, j) = (τ, j) ∧ k < r then (σ (τ, j) k / (E.A : ℝ)).toNNReal else 0

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
