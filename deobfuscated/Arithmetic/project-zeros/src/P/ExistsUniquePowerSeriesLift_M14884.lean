module

public import P.IntegralLieMatrixRealization_M45919

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialDeterminants.PolynomialMatrix_5

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone ExtendedRiemannHypothesis_1.AdicLiftingConditions ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialDeterminants

variable {k : ℕ} (node : Fin k → ℤ)

def box_index_equiv (R : ℕ) : Fin (2 * R) × Fin k ≃ Fin (2 * R * k) := finProdFinEquiv

def ternary_matrix_1 (R : ℕ) : Matrix (Fin (2 * R * k)) (Fin (2 * R) × Fin k) ℤ :=
  Matrix.of fun n matrix_factor_eq_of_mul_eq => (Polynomial.X ^ (matrix_factor_eq_of_mul_eq.2 : ℕ) * auxiliary_int_polynomial node ^ (matrix_factor_eq_of_mul_eq.1 : ℕ)).coeff n

def exists_unique_power_series_lift (c : ℤ) (e : ℕ) : Matrix (Fin e) (Fin e) ℤ :=
  Matrix.of fun m n => c ^ ((n : ℕ) - m) * ((n : ℕ).choose m : ℤ)


end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialDeterminants.PolynomialMatrix_5
