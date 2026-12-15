import P.RecursiveWeightEstimate_M95958
import P.ModularMatrixConditionHolds_M02776
import P.NumberFieldPolynomialPrinciple_M28823

namespace w_arith.siegel_family_valued_extension_condition.analytic_function_measure_condition

open Corollaries_1 residue_matrix_condition_6 residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.F Module

variable {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve K} [W.IsElliptic] {N : ℕ}

theorem level_le_log_bound_pow (hW : weierstrass_curve_condition_1 W) (hst : curve_level_condition W N) {l : AlgebraicClosure K} (h_loc_1720 : weierstrass_point_condition_2 W l) :
    N ≤ ceil_scaled_log_height_bound (finrank ℚ K) (affineHeight_1 l) N ^ 90 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Nat.zero_le _
  obtain ⟨ι, Λ, h_loc_13869, K1, _, _, h_loc_21267, l1, r, level_ne_one, hg, exists_normalized_moment_derivative⟩ := weierstrass_model_arithmetic K W N l h_loc_1720 hst hN
  have h_loc_23988 : affineHeight_1 l1 = affineHeight_1 l := by rw [← weierstrass_arithmetic_condition_holds_2 K1 ℂ h_loc_21267 l1, level_ne_one, weierstrass_arithmetic_condition_holds_2 _ ℂ ι l]
  have hnn : 0 ≤ affineHeight_1 l := WeierstrassModel_3.affine_height_nonneg_3 l
  have hdR : (1 : ℝ) ≤ (finrank ℚ K : ℝ) := Nat.one_le_cast.2 finrank_pos
  have h_loc_20091 : (finrank ℚ K1 : ℝ) ≤ 36 * (finrank ℚ K : ℝ) := by exact_mod_cast exists_normalized_moment_derivative
  have h_le_5243 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have h_loc_18817 : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log (N : ℝ) :=
    Real.log_mul (by norm_num) (by positivity)
  have abv_100 := WeierstrassModel_3.one_lt_log_six
  have hH : 26 ≤ 3 * affineHeight_1 l + 26 * Real.log (6 * (N : ℝ)) := by linarith
  have hceil : 36000 * (finrank ℚ K : ℝ) * (3 * affineHeight_1 l + 26 * Real.log (6 * (N : ℝ))) ≤
      (ceil_scaled_log_height_bound (finrank ℚ K) (affineHeight_1 l) N : ℝ) := Nat.le_ceil _
  have log_height_linear_family : lie_residual_commutes l1 Λ.N = 3 * affineHeight_1 l + 26 * Real.log (6 * (N : ℝ)) := by rw [lie_residual_commutes, h_loc_23988, h_loc_13869]
  have large_degree : (46000 : ℝ) ≤ (ceil_scaled_log_height_bound (finrank ℚ K) (affineHeight_1 l) N : ℝ) := by nlinarith
  have h_loc_19600 := weierstrass_arithmetic_condition_holds_3 (ι l) Λ K1 h_loc_21267 l1 r level_ne_one hg
  obtain ⟨_, wed_100⟩ := h_loc_1720
  refine h_loc_13869.ge.trans (number_field_polynomial_principle_1 (ι l) Λ _ K1 h_loc_21267 l1 r level_ne_one hg ?_ ?_ (by exact_mod_cast large_degree)
    (legendre_change_of_variables hW wed_100 ι Λ.L1 Λ.weighted_density)).2
  · rw [h_loc_13869, h_loc_23988] at h_loc_19600
    linarith
  · rw [log_height_linear_family]
    nlinarith

theorem degree_bound_by_j_height (hW : weierstrass_curve_condition_1 W) (hst : curve_level_condition W N) :
    (N : ℝ) ≤ 10 ^ 1800 * ((finrank ℚ K : ℝ) * (1 + affineHeight_1 W.j)) ^ (180 : ℝ) := by
  obtain ⟨l, h_loc_1720⟩ := WeierstrassHeights.exists_weierstrass_parameter W
  exact WeierstrassHeights.weierstrass_degree_le _ _ _ _ finrank_pos (WeierstrassModel_3.affine_height_nonneg_3 _) (affine_height_le_j_height_add_ten K W l h_loc_1720)
    (level_le_log_bound_pow hW hst h_loc_1720)

theorem power_bound_of_log_dichotomy {n c κ k X d h : ℝ} (hn : 1 ≤ n) (hc : 1 ≤ c) (hκ : 1 ≤ κ) (hk : 2 ≤ k)
    (hX : 1 ≤ X) (has_matrix_derivative_at_ratio : 0 ≤ d) (hd : d ≤ k) (hh : 0 ≤ h) (exists_linear_derivation_matrix : n ≤ X ∨ h ≤ X * Real.log (6 * n))
    (hE : n ≤ c * (d * (1 + h)) ^ κ) : n ≤ 6 * c ^ 2 * (2 * κ * (X * k ^ 2)) ^ (2 * κ) := by
  rcases exists_linear_derivation_matrix with h1 | h2
  · have int_109 : X ≤ 2 * κ * (X * k ^ 2) :=
      (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))).trans
        (le_mul_of_one_le_left (by positivity) (by linarith))
    have hZ2 := Real.self_le_rpow_of_one_le (hX.trans int_109) (by linarith : (1 : ℝ) ≤ 2 * κ)
    exact ((h1.trans int_109).trans hZ2).trans (le_mul_of_one_le_left (by linarith) (by nlinarith))
  · exact NumberFieldExtension_2.explicit_growth_bound n c κ k X d h hn hc hκ hk hX has_matrix_derivative_at_ratio hd hh h2 hE

theorem level_le_admissible_vector_bound {A : ℝ} {B : ℕ} (hA : 1 ≤ A) (hU : elliptic_height_bound_condition (6 * finrank ℚ K) A B)
    (hW : weierstrass_curve_condition_1 W) (hst : curve_level_condition W N) :
    (N : ℝ) ≤ 6 * (10 ^ 1800) ^ 2 * (2 * 180 * (is_admissible_complex_vector A B (finrank ℚ K) : ℝ) ^ (shifted_commutator_sandwich_eq_zero + 2)) ^ (2 * 180 : ℝ) := by
  have hk : (1024 : ℝ) ≤ (is_admissible_complex_vector A B (finrank ℚ K) : ℝ) := by exact_mod_cast admissible_bound_ge_thousand_twenty_four hA B finrank_pos
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Nat.cast_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)) _)
  rw [pow_add]
  exact power_bound_of_log_dichotomy (Nat.one_le_cast.2 hN) (one_le_pow₀ (by norm_num)) (by norm_num) (by linarith)
    (one_le_pow₀ (by linarith)) (Nat.cast_nonneg _) (NumberFieldExtension_2.degree_le_admissible_bound hA B _) (WeierstrassModel_3.affine_height_nonneg_3 _)
    ((SemilinearNormComparison.modular_matrix_condition_holds A B hA K hU W N hst).imp_left fun h => (Nat.cast_le.2 h).trans_eq (Nat.cast_pow _ _))
    (degree_bound_by_j_height hW hst)

end w_arith.siegel_family_valued_extension_condition.analytic_function_measure_condition
