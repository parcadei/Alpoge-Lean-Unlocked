module
public import P.HermitianPairingEqTwiceNormSq_M81139

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial.ArithmeticHypotheses

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone

variable {K : Type} [Field K] {M : Fin_101.{0} K}

def pair_subspace_projection (q local_pair_relation k : ℕ) (A : M.Sub (Fin (2 * local_pair_relation))) : M.Sub (Fin q) :=
  A.map (rectangular_polynomial_matrix ((X : K[X]) ^ k) (2 * local_pair_relation) q) ⊔ (subspace_complexity_filtration (0 : M.F) q).step ((k + 2 * local_pair_relation : ℕ) : ℝ)

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial.ArithmeticHypotheses
