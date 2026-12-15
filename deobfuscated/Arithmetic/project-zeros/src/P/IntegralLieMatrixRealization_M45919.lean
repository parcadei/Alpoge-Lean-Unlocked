module

public import P.BlockSubobject_M00675
public import P.FieldRangeLeOfRatiosGenerate_M75980
public import Mathlib.Algebra.Polynomial.Taylor

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone

namespace PolynomialDeterminants

variable {k : ℕ} (node : Fin k → ℤ)

def auxiliary_int_polynomial : ℤ[X] := ∏ w, (Polynomial.X - Polynomial.C (node w))

def lagrange_numerator (v : Fin k) : ℤ[X] := ∏ w ∈ Finset.univ.erase v, (Polynomial.X - Polynomial.C (node w))

def WeightedColumnData (b : ℕ) : Matrix (Fin (2 * b) × Fin k) (Fin (2 * b) × Fin k) ℤ :=
  Matrix.of fun mv matrix_factor_eq_of_mul_eq =>
    (Polynomial.taylor (node mv.2) (Polynomial.X ^ (matrix_factor_eq_of_mul_eq.2 : ℕ) * auxiliary_int_polynomial node ^ (matrix_factor_eq_of_mul_eq.1 : ℕ))).coeff mv.1

def filtered_sign_index (f : ℤ[X]) (j : ℕ) : ℤ[X] := (f /ₘ auxiliary_int_polynomial node ^ j) %ₘ auxiliary_int_polynomial node

def Int_100 (b : ℕ) : Matrix (Fin (2 * b) × Fin k) (Fin (2 * b) × Fin k) ℤ :=
  Matrix.of fun matrix_factor_eq_of_mul_eq mv =>
    (filtered_sign_index node ((Polynomial.X - Polynomial.C (node mv.2)) ^ (mv.1 : ℕ) * lagrange_numerator node mv.2 ^ (2 * b))
      matrix_factor_eq_of_mul_eq.1).coeff matrix_factor_eq_of_mul_eq.2

variable {A : DenseRationalPlaceSystem}

def assemble_coordinate_subspaces {b : ℕ} (U : Fin k → Fin (2 * b) → A.M.Sub Unit) : A.M.Sub (Fin (2 * b) × Fin k) :=
  int_102.Sub.wei_100 fun v => weighted_atlas_transform.deriv_eq_sum_of_weighted_sum (U v)

def paired_block_subspace (z : Fin k → A.M.F) (b : ℕ) : A.M.Sub (Fin (2 * b) × Fin k) :=
  int_102.Sub.wei_100 fun v => weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun m : Fin (2 * b) => (z v).step ((b : ℝ) - m)

def pull (b : ℕ) (V : A.M.Sub (Fin (2 * b) × Fin k)) : A.M.Sub (Fin (2 * b) × Fin k) :=
  int_102.Sub.exi_108 (cast_int_matrix ℚ (WeightedColumnData node b)) V

def subspace_weight (d : SubspaceDegree A) (b : ℕ) (V : A.M.Sub (Fin (2 * b) × Fin k)) : ℝ :=
  d.deg V - d.deg (pull node b V)

end PolynomialDeterminants

end ExtendedRiemannHypothesis_1.AdicLiftingConditions
