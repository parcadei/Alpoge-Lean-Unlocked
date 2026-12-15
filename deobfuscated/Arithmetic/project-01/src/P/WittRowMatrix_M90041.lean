import P.TranslatedFrame_M07894

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ}

def witt_row_matrix_1 {A : Type} (r : A → witt_vector_ring p) : Matrix Unit A (witt_vector_ring p) := Matrix.of fun _ => r

def last_index_of_fin (j : Fin n) : Fin n := ⟨n - 1, by have := j.isLt; omega⟩

def local_residue_condition_2 (ξ : local_measure_index W n) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → characteristic_locus → ZMod (p ^ n)) (V : characteristic_locus → ZMod (p ^ n)) (v : A → witt_vector_ring p)
    (j : Fin n), siegel_uniformization_1 (fun ω α => Sum.elim Z (fun _ : Unit => V) α ω) → IntegralDifferentialBasis (witt_row_matrix_1 v) →
    (ξ (Sum.elim Z fun _ : Unit => V) (witt_row_matrix_1 (Sum.elim v 0)) (Pi.single ((), j) 1) ⊞₂
        ξ (Sum.elim Z fun _ : Unit => V) (witt_row_matrix_1 (Sum.elim 0 1))
          (fun q => if (q.2 : ℕ) + j + 2 = n then 1 else 0)) ⊞₂
      ξ (Sum.elim Z fun _ : Unit => V) (witt_row_matrix_1 (Sum.elim 0 1)) (Pi.single ((), last_index_of_fin j) 1) =
    ξ (Sum.elim Z fun _ : Unit => V) (witt_row_matrix_1 (Sum.elim ((p : witt_vector_ring p) ^ (n - 1 - j) • v) 1))
        (Pi.single ((), last_index_of_fin j) 1) ⊞₂
      ξ (Sum.elim Z fun _ : Unit => V) (witt_row_matrix_1 (Sum.elim 0 1)) (Pi.single ((), last_index_of_fin j) 1)

def local_measure_condition_7 (ξ : local_measure_index W n) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → characteristic_locus → ZMod (p ^ n)) (N : ℕ) (V : Fin (N + 1) → characteristic_locus → ZMod (p ^ n))
    (b : Fin n → ℝ≥0), siegel_uniformization_1 (fun ω α => Sum.elim Z V α ω) →
    isi_100 (((N + 1 : ℕ) : ℝ≥0)⁻¹ • large_parameter_bound_add (fun s => if h : s < N + 1 then
            ξ (Sum.elim Z V) (witt_row_matrix_1 (Pi.single (Sum.inr ⟨s, h⟩) 1)) (fun q => b q.2) else 0) (N + 1)) ^ 2 =
      isi_100 (ξ (Sum.elim Z V) (witt_row_matrix_1 (Pi.single (Sum.inr 0) 1)) (fun q => b q.2)) ^ 2 / (N + 1)

def prime_residue_hypothesis_7 : Prop := prime_measure_square_corner_bounds → independent_sum_bound fun ζ ξ κ => residue_independence_condition ξ → SumPullbackCompatibility ζ ξ κ → local_residue_condition_2 ξ

def prime_measure_hypothesis : Prop := independent_sum_bound fun ζ ξ κ => SumPullbackCompatibility ζ ξ κ → local_measure_condition_7 ξ

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
