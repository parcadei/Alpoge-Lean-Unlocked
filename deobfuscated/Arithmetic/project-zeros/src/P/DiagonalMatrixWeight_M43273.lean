module

public import P.DegreeBoundOfCoordinatesMem_M44989
public import P.AlgebraicIndependentOfAdjoinEqTop_M78089
public import P.ExistsPeriodEndomorphism_M01150
public import P.BinaryMapApplyEqSum_M05498
public import P.ExistsBoundAfterMatrixMap_M80787

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.LogMatrixNonvanishing

open Ari_102 Ari_102.DenseRationalPlaceSystem Matrix

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem diagonal_matrix_weight {U : ι → A.M.Sub Unit} (hU : ∀ i, A.GeneratedSublattice (U i)) (w : ι → ℚ)
    (hw : ∀ i, w i ≠ 0) :
    d.rational_matrix_weight_1 (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) (Matrix.diagonal w) = ∑ i, Fin_101.eta_100 (M := A.M) (U i) * Real.log |(w i : ℝ)| := by
  classical
  set e : Unit × ι ≃ ι := Equiv.uniqueProd ι Unit with he
  set t : ι → Matrix Unit Unit ℚ := fun j => w j • (1 : Matrix Unit Unit ℚ) with ht
  have hdiag : Matrix.diagonal w = (Matrix.blockDiagonal t).submatrix e.symm e.symm := by
    ext i i'
    by_cases h : i = i'
    · subst h
      simp [he, ht, Matrix.blockDiagonal_apply]
    · simp [he, ht, Matrix.blockDiagonal_apply, Matrix.diagonal_apply_ne _ h, h]
  rw [DenseRationalPlaceSystem.FiniteCoordinateOrbit.weighted_transform_eq_inf, hdiag, d.matrix_weight_reindex e e (DenseRationalPlaceSystem.generated_sublattice_weighted_product_1 hU) (Matrix.blockDiagonal t),
    IntegralMatrices.rational_matrix_weight_block_diagonal d hU t]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ht, d.rational_weight_bound (hU j) 1 (hw j), d.matrix_log_one (hU j), int_102.Sub.map_one_1, zero_add]

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.LogMatrixNonvanishing
