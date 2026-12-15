import P.AuxiliaryHypothesis_M63412

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ}

def weighted_edge_functional (κ : ℝ) {σ B : Type} [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ β, (paired_integrals_eq_diagonal n κ (fun j => a (top β, j)) - paired_integrals_eq_diagonal n κ fun j => a (bot β, j))

def paired_row_transform_measure_comparison (ξ : local_measure_index W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) a (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : witt_vector_ring p),
    siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → Function.Injective (Sum.elim top bot) →
    (∀ β, weight_vector_condition (fun j => a (top β, j)) fun j => a (bot β, j)) → Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : witt_vector_ring p))) →
    k * isi_100 (ξ Z w a) ^ 2 - weighted_edge_functional κ top bot a ≤
      matrix_family_bilinear_form (perfect_field_interpolant p (fun v => residue_point_over_closure (N v : ZMod p)) (fun v => ξ Z (paired_row_transform top bot (N v : witt_vector_ring p) w) a) (witt_to_projective_point s))
        (ξ Z (paired_row_transform top bot s w) a)

structure WeightedRowPairData (ξ : local_measure_index W n) (κ : ℝ) {A σ B : Type} [Fintype A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) (top bot : B → σ) {k : ℕ} (N : Fin k → ℤ) (s : witt_vector_ring p)
    (a b : σ × Fin n → ℝ≥0) (c : weighted_atlas_transform.TranscendentalParameter (weighted_atlas_transform.ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (PrimeLocalAnalysis.padic_matrix_set_transform p) p) W.M) : Prop where
  fin : c.transcendental_parameter_condition
  fib : c.exi_113 (witt_to_projective_point s) = ξ Z (paired_row_transform top bot s w) b
  tangent_finrank_eq_trdeg_of_adjoin_eq_top : ∀ᶠ t in cofinite, c.exi_113 (t : PrimeLocalAnalysis.padic_matrix_set_transform p) = ξ Z (paired_row_transform top bot (WittVector.teichmuller p t) w) b
  deg : ∑ v, matrix_family_bilinear_form (ξ Z (paired_row_transform top bot (N v : witt_vector_ring p) w) a) (ξ Z (paired_row_transform top bot (N v : witt_vector_ring p) w) b) -
      weighted_edge_functional κ top bot b ≤ ∑ v, c.estimate_of_single_depth_weight (residue_point_over_closure (N v : ZMod p)) (ξ Z (paired_row_transform top bot (N v : witt_vector_ring p) w) a) - c.coefficient_bound_of_algebraic_independence

def local_measure_scale_condition (ξ : local_measure_index W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) a (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : witt_vector_ring p),
    siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → Function.Injective (Sum.elim top bot) →
    (∀ β, weight_vector_condition (fun j => a (top β, j)) fun j => a (bot β, j)) → Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : witt_vector_ring p))) → ∃ c, WeightedRowPairData ξ κ Z w top bot N s a a c

def witt_row_operation {A σ : Type} [DecidableEq σ] (α γ : σ) (t : witt_vector_ring p) (w : Matrix σ A (witt_vector_ring p)) : Matrix σ A (witt_vector_ring p) :=
  paired_row_transform (fun _ : Unit => α) (fun _ => γ) t w

structure PadicRowComparison (ξ : local_measure_index W n) (κ : ℝ) {A σ : Type} [Fintype A] [Fintype σ] [DecidableEq σ]
    (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) (α γ : σ) (e : σ × Fin n → ℝ≥0) (F : Finset (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (c : weighted_atlas_transform.TranscendentalParameter (weighted_atlas_transform.ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (PrimeLocalAnalysis.padic_matrix_set_transform p) p) W.M) : Prop where
  fin : c.transcendental_parameter_condition
  dg : c.coefficient_bound_of_algebraic_independence ≤ paired_integrals_eq_diagonal n κ (fun j => e (α, j)) - paired_integrals_eq_diagonal n κ fun j => e (γ, j)
  fib : ∃ B : Finset (PrimeLocalAnalysis.padic_matrix_set_transform p), Disjoint B F ∧ ∀ t : PrimeLocalAnalysis.padic_matrix_set_transform p, t ∉ B → ∀ t' : witt_vector_ring p, t'.coeff 0 = t →
    c.exi_113 (t : PrimeLocalAnalysis.padic_matrix_set_transform p) = ξ Z (witt_row_operation α γ t' w) e ∧
      isi_100 (ξ Z w e) ^ 2 ≤ c.estimate_of_single_depth_weight (t : PrimeLocalAnalysis.padic_matrix_set_transform p) (ξ Z (witt_row_operation α γ t' w) e)

def redistribute_residue_weights {σ : Type} [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) : σ × Fin n → ℝ≥0 := fun x =>
  if x.1 = α ∨ x.1 = γ then a x else 0

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
