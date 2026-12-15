import P.LastCoordinateIdentity_M25068
import P.ExistsTeichmullerExpansionModPow_M48322

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n : ℕ}

def witt_row_matrix {A : Type} (r : A → witt_vector_ring p) : Matrix Unit A (witt_vector_ring p) := Matrix.of fun _ => r

def indexed_witt_coefficients {A L : Type} [Fintype L] [DecidableEq A] (k : L → A) (c : L → ℕ) (t : L → padic_matrix_set_transform p) : A → witt_vector_ring p :=
  ∑ l, Pi.single (k l) ((p : witt_vector_ring p) ^ c l * WittVector.teichmuller p (t l))

def local_residue_sum (ξ : local_measure_index W n) {A L N : Type} [Fintype A] [Fintype L] [Fintype N] [DecidableEq A] [DecidableEq L]
    [DecidableEq N] (Z : A → characteristic_locus → ZMod (p ^ n)) (V : N × L → characteristic_locus → ZMod (p ^ n)) (k : L → A) (c : L → ℕ)
    (t : L → padic_matrix_set_transform p) (j : Fin n) (i : N) : W.M.F :=
  ξ (Sum.elim Z V) (witt_row_matrix (Sum.elim 0 fun q => if q.1 = i then 1 else 0)) (Pi.single ((), j) 1) ⊞₂
    PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum Finset.univ fun l => ξ (Sum.elim Z V)
      (witt_row_matrix (Sum.elim (Pi.single (k l) ((p : witt_vector_ring p) ^ c l * WittVector.teichmuller p (t l))) (Pi.single (i, l) 1)))
      (Pi.single ((), j) 1)

def is_prime_residue : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) (n : ℕ) (ζ : IndependentSum W n) (ξ : local_measure_index W n) (κ : ℝ),
    SumPullbackCompatibility ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → characteristic_locus → ZMod (p ^ n)) (N L : ℕ)
      (V : Fin (N + 1) × Fin L → characteristic_locus → ZMod (p ^ n)) (k : Fin L → A) (c : Fin L → ℕ) (t : Fin L → padic_matrix_set_transform p) (j : Fin n),
      siegel_uniformization_1 (fun ω α => Sum.elim Z V α ω) → IntegralDifferentialBasis (witt_row_matrix (indexed_witt_coefficients k c t)) →
      dist (ξ Z (witt_row_matrix (indexed_witt_coefficients k c t)) (Pi.single ((), j) 1))
          (PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • local_residue_sum ξ Z V k c t j i) ^ 2 ≤
        L * ((j : ℝ) + 1) * κ / (N + 1)

def prime_residue_hypothesis_5 : Prop := exists_teichmuller_expansion_mod_pow → is_prime_residue → last_coordinate_identity →
  even_theta_bound_1 fun S U lam m => witt_test_condition S U lam m IndependentDerivationEstimates → witt_test_condition S U lam m fun _ => True

end w_arith.AllDegreesForm_1.ExactFibreBounds
