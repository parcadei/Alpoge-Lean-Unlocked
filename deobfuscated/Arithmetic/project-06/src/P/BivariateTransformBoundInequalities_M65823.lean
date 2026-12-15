import P.PolynomialSizeBoundSpec_M80254
import P.DerivedDegreeBound_M63155
import P.LogDegreeBoundLeTwiceHeight_M31947
import P.HeightSubNatLe_M96261
import P.ExistsCommonIntegralDenominator_M44398
import P.ExistsMonicSameDegree_M87809

namespace w_arith.IntegralPoints_1.AllDegrees_1
open NumberField Polynomial Ari_102 w_arith.D translated_modular_norm AllDegreesForm_1
open w_arith.D.CharacteristicPhaseAction w_arith.D.CommonModulusApproximation_1 w_arith.D.integral_house_bound

def transform_bivariate_polynomial (a N : ℕ) : ℕ := (polynomial_data_size_bound a N 0 + 1) * (64 * (a + N + 2) ^ 8)

theorem bivariate_transform_bound_inequalities (a N : ℕ) :
    2 + N + (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4) ≤ transform_bivariate_polynomial a N ∧
      polynomial_data_size_bound a N 0 * (2 + N + (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4)) +
        (N * (a * (N - 1)) + 3) ≤ transform_bivariate_polynomial a N := by
  set s := a + N + 2 with hs
  have det_eq_weight_two_minor : 2 ≤ s := by omega
  have hD : N * (a * (N - 1)) ≤ s ^ 3 := by
    calc N * (a * (N - 1)) ≤ s * (s * s) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ = s ^ 3 := by ring
  have h_loc_9582 : 8 ≤ s ^ 3 :=
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ s ^ 3 := Nat.pow_le_pow_left det_eq_weight_two_minor 3
  have hab : (a + 1) * (N + 1) ≤ s ^ 2 :=
    calc (a + 1) * (N + 1) ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
      _ = s ^ 2 := by ring
  have h_le_2910 : s ^ 3 ≤ s ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_le_7576 : s ^ 5 ≤ s ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_le_6222 : s ≤ s ^ 5 := Nat.le_self_pow (by norm_num) s
  have hQ : 2 + N + (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4) ≤ 64 * s ^ 8 := by
    have h1 : (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4) ≤ s ^ 2 * (2 * s ^ 3) :=
      Nat.mul_le_mul hab (by omega)
    have h2 : s ^ 2 * (2 * s ^ 3) = 2 * s ^ 5 := by ring
    omega
  have hc : transform_bivariate_polynomial a N = (polynomial_data_size_bound a N 0 + 1) * (64 * s ^ 8) := rfl
  rw [hc]
  refine ⟨hQ.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)), ?_⟩
  calc polynomial_data_size_bound a N 0 * (2 + N + (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4)) +
        (N * (a * (N - 1)) + 3) ≤ polynomial_data_size_bound a N 0 * (64 * s ^ 8) + 64 * s ^ 8 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hQ) (by omega)
    _ = (polynomial_data_size_bound a N 0 + 1) * (64 * s ^ 8) := by ring

theorem bivariate_transform_estimate : coefficient_growth_condition_2 transform_bivariate_polynomial := by
  intro a N F _ _ G α β lam Λ hD hΛ s t hst
  classical
  set X := local_polynomial_height G α β lam + logarithmic_field_height F with h_loc_21112
  set D := N * (a * (N - 1)) with h_arg_1973
  have exists_normalized_moment_derivative : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  have h_ne_zero_173 := local_polynomial_height_nonneg G α β lam
  have hfe := one_add_log_rank_le_field_height (F := F)
  have h_le_1493 := one_le_logarithmic_field_height (F := F)
  have hX1 : 1 ≤ X := by linarith
  have h_loc_24386 : 0 ≤ X := by linarith
  have h_le_6383 : 0 ≤ Real.log (Module.finrank ℚ F) := Real.log_natCast_nonneg _
  obtain ⟨hc1, nor_101⟩ := bivariate_transform_bound_inequalities a N
  set cr := polynomial_data_size_bound a N 0 with h_loc_16502
  set Q := 2 + N + (a + 1) * (N + 1) * (D + 4) with h_loc_22225
  have h_loc_1956 : (Q : ℝ) ≤ transform_bivariate_polynomial a N := by exact_mod_cast hc1
  have h_loc_20810 : (cr : ℝ) * Q + (D + 3) ≤ transform_bivariate_polynomial a N := by exact_mod_cast nor_101
  have h_loc_9209 : (0 : ℝ) ≤ cr := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have h_le_3902 : 0 ≤ Λ := by rw [hΛ]; positivity
  have h_loc_5194 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h_lt_780 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  by_cases exc_101 : t = 0
  · left
    rw [exc_101, abc_height_zero_1]
    exact h_le_3902
  have h_loc_15054 := CharacteristicPhaseAction.resultant_derivative_homogeneous hD.form
  have h_ne_zero_829 := derivative_resultant_ne_zero_of_irreducible hD
  obtain ⟨j, h_le_535, h_ne_zero_254, h_loc_4901⟩ := exists_subset_shift_of_norm_le t⁻¹
    (MvPolynomial.aeval (![Polynomial.X, 1] : Fin 2 → F[X]) (exists_residue_specialization G (derivative G))) (dehomogenize_ne_zero_of_homogeneous_1 h_loc_15054 h_ne_zero_829)
  have h_le_1623 : j ≤ Module.finrank ℚ F + D := h_le_535.trans (Nat.add_le_add_left (nat_degree_dehomogenize_le_of_homogeneous h_loc_15054) _)
  have h_loc_20886 : MvPolynomial.eval ![-(j : F), 1] (exists_residue_specialization G (derivative G)) ≠ 0 := by
    rwa [eval_dehomogenize_1] at h_ne_zero_254
  have hℓ := log_one_add_le_of_le_add exists_normalized_moment_derivative h_le_1623
  set ℓ : ℝ := 1 + Real.log (Module.finrank ℚ F) + D with h_arg_12439
  have h_ne_zero_134 : 0 ≤ ℓ := by positivity
  have h_le_5036 : ℓ ≤ (1 + D) * X := by
    have : (D : ℝ) ≤ D * X := le_mul_of_one_le_right hD0 hX1
    linarith
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) :=
    Fintype.card_pos_iff.1 (by rw [Embeddings.card]; exact Module.finrank_pos)
  have hu0 : t⁻¹ + (j : F) ≠ 0 := by
    intro h0
    have h := h_loc_4901 (InfinitePlace.mk φ)
    rw [h0, ← (InfinitePlace.mk φ).norm_embedding_eq, map_zero, norm_zero] at h
    norm_num at h
  have h_loc_6798 : 1 + (j : F) * t ≠ 0 := by
    have e : 1 + (j : F) * t = t * (t⁻¹ + j) := by rw [mul_add, mul_inv_cancel₀ exc_101]; ring
    rw [e]
    exact mul_ne_zero exc_101 hu0
  have h_loc_7005 : t / (1 + (j : F) * t) = (t⁻¹ + (j : F))⁻¹ := by
    rw [show t⁻¹ + (j : F) = (1 + (j : F) * t) / t by rw [eq_div_iff exc_101, add_mul, inv_mul_cancel₀ exc_101],
      inv_div]
  have hw' : ∀ w : InfinitePlace F, w (t / (1 + (j : F) * t)) ≤ 2 := by
    intro w
    have h := h_loc_4901 w
    rw [h_loc_7005, ← w.norm_embedding_eq, map_inv₀, norm_inv, w.norm_embedding_eq]
    calc (w (t⁻¹ + (j : F)))⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) h
      _ = 2 := by norm_num
  have h_loc_19600 : AbcStatement_1.ht t ≤ AbcStatement_1.ht (t / (1 + (j : F) * t)) + Real.log 2 + Real.log (1 + j) := by
    rw [h_loc_7005, (w_arith.F.uniform_box_bounds_1 F (t⁻¹ + (j : F))).2.2.1]
    have h := height_sub_nat_le (t⁻¹ + (j : F)) j
    rwa [add_sub_cancel_right, (w_arith.F.uniform_box_bounds_1 F t).2.2.1] at h
  obtain ⟨m, hm0, hml, h_loc_7876, h_arg_9973, h_loc_5750, h_loc_4736⟩ := exists_common_integral_denominator_3 finite_place_condition_holds_3 G α β lam
  have hB0 : 0 ≤ local_polynomial_height G α β lam + 2 * logarithmic_field_height F := by linarith
  obtain ⟨rational_matrix_algebra_extension_condition, α₁, β₁, h_arg_5326, h_loc_9834, hne_107, h_loc_5004, h_loc_1919, h_loc_20842, h_loc_5756, h_loc_12144, h_loc_13077⟩ :=
    exists_monic_same_degree hD hm0 hB0 h_ne_zero_134 hml h_loc_7876 h_arg_9973 h_loc_5750 h_loc_4736 j hℓ
  obtain ⟨M, h_arg_5284⟩ : ∃ M : ℝ, M = (a + 1) * (N + 1) * (1 + (local_polynomial_height G α β lam + 2 * logarithmic_field_height F) + ℓ) :=
    ⟨_, rfl⟩
  rw [← h_arg_5284] at h_loc_1919 h_loc_20842 h_loc_5756 h_loc_12144 h_loc_13077
  have analytic_differentiability_14 : M ≤ (a + 1) * (N + 1) * (D + 4) * X := by
    have h1 : 1 + (local_polynomial_height G α β lam + 2 * logarithmic_field_height F) + ℓ ≤ (D + 4) * X := by linarith
    have h2 : (0 : ℝ) ≤ (a + 1) * (N + 1) := by positivity
    calc M = (a + 1) * (N + 1) * (1 + (local_polynomial_height G α β lam + 2 * logarithmic_field_height F) + ℓ) := h_arg_5284
      _ ≤ (a + 1) * (N + 1) * ((D + 4) * X) := mul_le_mul_of_nonneg_left h1 h2
      _ = (a + 1) * (N + 1) * (D + 4) * X := by ring
  have first_period_eq : 0 ≤ M := by rw [h_arg_5284]; positivity
  have h_le_1874 : ((a + 1) * (N + 1) * (D + 4) : ℝ) * X ≤ Λ := by
    rw [hΛ]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ h_loc_1956) h_loc_24386
    rw [h_loc_22225]
    push_cast
    linarith
  have h_le_1348 : M ≤ Λ := analytic_differentiability_14.trans h_le_1874
  have definable_is_homogeneous : (m : F) ≠ 0 := by exact_mod_cast hm0
  have h_loc_21985 : exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition)) =
      affine_substitution_1 (m : F) (j : F) (exists_residue_specialization G (derivative G)) := by
    rw [h_loc_9834]
    exact specialization_affine_substitution hD.form.monic _ _
  have hei_103 : MvPolynomial.eval ![0, 1] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0 := by
    rw [h_loc_21985, eval_affine_substitution, show (m : F) * (0 - (j : F) * 1) = (m : F) * -(j : F) by ring,
      eval_binary_form_smul h_loc_15054]
    exact mul_ne_zero (pow_ne_zero _ definable_is_homogeneous) h_loc_20886
  have wed_100 : ![(m : F) * (1 - (j : F) * (t / (1 + (j : F) * t))), (m : F) * (t / (1 + (j : F) * t))] =
      ![(m : F) / (1 + (j : F) * t) * 1, (m : F) / (1 + (j : F) * t) * t] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
  have h_loc_2830 : MvPolynomial.eval ![1, t / (1 + (j : F) * t)] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) =
      ((m : F) / (1 + (j : F) * t)) ^ (N * (a * (N - 1))) * MvPolynomial.eval ![1, t] (exists_residue_specialization G (derivative G)) := by
    rw [h_loc_21985, eval_affine_substitution, wed_100, eval_binary_form_smul h_loc_15054]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (map_integral_polynomial rational_matrix_algebra_extension_condition).eval₂ (MvPolynomial.eval ![1, t / (1 + (j : F) * t)])
      (((m : F) / (1 + (j : F) * t)) ^ a * s) = 0 := by
    rw [h_loc_9834, eval_affine_fractional_substitution hD.form (m : F) (j : F) s t h_loc_6798, hst, mul_zero]
  by_cases hz : MvPolynomial.eval ![1, t] (exists_residue_specialization G (derivative G)) = 0
  · left
    have hz' : MvPolynomial.eval ![1, t / (1 + (j : F) * t)]
        (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) = 0 := by
      rw [h_loc_2830, hz, mul_zero]
    have scaled_root_bound := log_house_bound_of_integral_extension polynomial_size_bound_spec rfl hne_107 (L := M + N) (by linarith)
      (fun i e => (h_loc_1919 i e).trans (by linarith)) h_loc_20842 hei_103 hz' hw'
    have h_mem_2216 : (polynomial_data_size_bound a N (Module.finrank ℚ F) : ℝ) = cr := rfl
    rw [h_mem_2216] at scaled_root_bound
    have hL : 1 + M + N ≤ (Q : ℝ) * X := by
      rw [h_loc_22225]
      push_cast
      have : (N : ℝ) ≤ N * X := le_mul_of_one_le_right lie_103 hX1
      linarith
    have h1 : (cr : ℝ) * (1 + (M + N)) ≤ cr * (Q * X) := by
      rw [← add_assoc]
      exact mul_le_mul_of_nonneg_left hL h_loc_9209
    have h2 : ((cr : ℝ) * Q + (D + 3)) * X ≤ Λ := by
      rw [hΛ]
      exact mul_le_mul_of_nonneg_right h_loc_20810 h_loc_24386
    have h3 : 2 + ℓ ≤ (D + 3) * X := by linarith
    linarith
  · right
    refine ⟨rational_matrix_algebra_extension_condition, α₁, β₁, h_arg_5326, ((m : F) / (1 + (j : F) * t)) ^ a * s, t / (1 + (j : F) * t),
      { nonneg := h_le_3902, form := hne_107, size := fun i e => (h_loc_1919 i e).trans h_le_1348, lead := hei_103, data := h_loc_5004,
        small := ⟨h_loc_5756.trans h_le_1348, h_loc_12144.trans h_le_1348, fun e => (h_loc_13077 e).trans h_le_1348⟩ }, ?_, exists_ad_nilpotent_eigenvector_of_row_pairings, ?_, hw'⟩
    · rw [h_loc_2830]
      exact mul_ne_zero (pow_ne_zero _ (div_ne_zero definable_is_homogeneous h_loc_6798)) hz
    · have h_loc_3258 : (0 : ℝ) ≤ cr * Q := by positivity
      have h1 : (D + 3 : ℝ) ≤ transform_bivariate_polynomial a      N := by linarith
      have h2 : (D + 3 : ℝ) * X ≤ Λ := by
        rw [hΛ]
        exact mul_le_mul_of_nonneg_right h1  h_loc_24386
      have h3 : Real.log 2 + Real.log (1 +   j) ≤ (D + 3) * X := by linarith
      linarith

end w_arith.IntegralPoints_1.AllDegrees_1
