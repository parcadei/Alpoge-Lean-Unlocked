module
public import P.PairSubspaceProjection_M37875
public import P.ExistsChartForParameterFiber_M49694
public import P.TendstoNormalizedDepthWeight_M17947
public import P.SmulEqLeftMulMatrix_M44585

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial.ArithmeticHypotheses.FiltrationSubspaces

open Ari_102 Ari_102.weighted_atlas_transform Matrix Polynomial

variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem truncation_preimage_le_step (n q : ℕ) :
    (⊥ : M.Sub (Fin n)).exi_108 (trunc K n q) ≤ (subspace_complexity_filtration (0 : M.F) q).step (n : ℝ) := by
  rw [int_102.Sub.le_iff_pointwise]
  intro x hx
  rw [int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.bot_val, Submodule.mem_bot] at hx
  rw [step_eq_sum_shifted_steps, mem_coordinate_product_iff]
  intro j
  rw [Mri_100.zero_step]
  by_cases hj : (n : ℝ) - ((j : ℕ) : ℝ) ≤ 0
  · rw [if_pos hj, int_102.Sub.top_carrier]
    exact Submodule.mem_top
  · rw [if_neg hj, int_102.Sub.bot_val, Submodule.mem_bot]
    have hjn : (j : ℕ) < n := by
      push_neg at hj
      exact_mod_cast (by linarith : ((j : ℕ) : ℝ) < n)
    have h := congrFun hx ⟨j, hjn⟩
    rw [binary_map_apply_eq_sum] at h
    simp only [trunc, Fin.val_mk, Fin.val_inj, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Pi.zero_apply] at h
    funext u
    simp [h]

theorem monomial_image_le_sup_step (𝔟 : SaturatedSiegelFamilyData M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {i n q : ℕ}
    (combine_arithmetic_bounds : i ≤ n) (hnq : n ≤ q) :
    (𝔟.exists_glued_residue_data g i).map (rectangular_polynomial_matrix ((X : K[X]) ^ (n - i)) i q) ≤ 𝔟.exists_glued_residue_data g q ⊔ (subspace_complexity_filtration (0 : M.F) q).step (n : ℝ) := by
  rw [PolynomialMatrixAction.residue_coordinate_eq 𝔟 hg, PolynomialMatrixAction.residue_coordinate_eq 𝔟 hg]
  have h1 : (PolynomialMatrixAction.linear_coeff_of_derivation (PolynomialMatrixAction.exists_chart_for_parameter_fiber 𝔟 hg) i).map (rectangular_polynomial_matrix ((X : K[X]) ^ (n - i)) i n) ≤
      PolynomialMatrixAction.linear_coeff_of_derivation (PolynomialMatrixAction.exists_chart_for_parameter_fiber 𝔟 hg) n := by
    have h := PolynomialMatrixAction.map_monomial_le (PolynomialMatrixAction.exists_chart_for_parameter_fiber 𝔟 hg) (1 : K[X]) (i := n - i) (q := i) (n := n)
      (by omega)
    rwa [one_mul] at h
  have h2 : trunc K n q * rectangular_polynomial_matrix ((X : K[X]) ^ (n - i)) i q = rectangular_polynomial_matrix ((X : K[X]) ^ (n - i)) i n :=
    PolynomialMatrixAction.trunc_mul_coefficient_matrix (by rw [natDegree_X_pow]; omega) n
  have h3 : ((PolynomialMatrixAction.linear_coeff_of_derivation (PolynomialMatrixAction.exists_chart_for_parameter_fiber 𝔟 hg) i).map (rectangular_polynomial_matrix ((X : K[X]) ^ (n - i)) i q)).map
      (trunc K n q) ≤ (PolynomialMatrixAction.linear_coeff_of_derivation (PolynomialMatrixAction.exists_chart_for_parameter_fiber 𝔟 hg) q).map (trunc K n q) := by
    rw [int_102.Sub.ring_map_comp_compatible, h2, PolynomialMatrixAction.linear_coeff_map_trunc _ hnq]
    exact h1
  rw [int_102.Sub.map_le_iff_le_comap_2, int_102.Sub.inf_comap_map_eq_sup] at h3
  exact h3.trans (sup_le_sup_left (truncation_preimage_le_step n q) _)

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial.ArithmeticHypotheses.FiltrationSubspaces
