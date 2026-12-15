module
public import P.PairSubspaceProjection_M37875
public import P.ExistsBoundAfterMatrixMap_M80787
public import P.SmulEqLeftMulMatrix_M44585
public import P.ExistsBoundedLocalIdealExpansion_M19127
public import P.TendstoNormalizedDepthWeight_M17947

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial.ArithmeticHypotheses.FilteredPolynomialMatrices

open Ari_102 Ari_102.weighted_atlas_transform Matrix Polynomial

variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem monomial_image_le_step {e : ℕ} (A : M.Sub (Fin e)) (k q : ℕ) :
    A.map (rectangular_polynomial_matrix ((X : K[X]) ^ k) e q) ≤ (subspace_complexity_filtration (0 : M.F) q).step (k : ℝ) := by
  rw [int_102.Sub.le_iff_pointwise]
  intro y hy
  obtain ⟨x, -, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.mp hy
  rw [step_eq_sum_shifted_steps, mem_coordinate_product_iff]
  intro j
  rw [Mri_100.zero_step]
  split_ifs with hj
  · exact Submodule.mem_top
  · have hjk : (j : ℕ) < k := by
      push_neg at hj
      exact_mod_cast (by linarith : (((j : ℕ) : ℝ)) < k)
    have h0 : arithmeticAction_1 M.W (rectangular_polynomial_matrix ((X : K[X]) ^ k) e q) x j = 0 := by
      rw [binary_map_apply_eq_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [rectangular_polynomial_matrix, ← pow_add, Polynomial.coeff_X_pow]
      rw [if_neg (by omega), zero_smul]
    exact (Submodule.mem_bot K).mpr (funext fun _ => h0)

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial.ArithmeticHypotheses.FilteredPolynomialMatrices
