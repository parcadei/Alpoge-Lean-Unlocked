import P.PolynomialBoundTransform_M43338

noncomputable section
namespace w_arith.D
open NumberField Polynomial

def combine_ternary_degree_bounds (cm cartier_operator_of_perfect_field : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := cm a N d + cartier_operator_of_perfect_field a N d * (cm a N d + 1)

section
variable {F : Type} [Field F] [NumberField F]

private theorem abc_height_nonneg_1 (x : F) : 0 ≤ AbcStatement_1.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem mv_polynomial_height_nonneg {σ : Type} (P : MvPolynomial σ F) : 0 ≤ hP_1 P :=
  Finset.sum_nonneg fun _ _ => abc_height_nonneg_1 _

private theorem bivariate_coefficient_height_nonneg_1 (G : (OrthogonalTripotentDecomposition F)[X]) : 0 ≤ bivariate_coefficient_height G :=
  Finset.sum_nonneg fun _ _ => mv_polynomial_height_nonneg _

private theorem log_abs_discriminant_nonneg_2 (K : Type) [Field K] [NumberField K] : 0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

private theorem discriminant_le_specialization_height (G : (OrthogonalTripotentDecomposition F)[X]) (α β : F) (lam : OrthogonalTripotentDecomposition F) :
    1 + Real.log |(discr F : ℝ)| ≤ specialization_height G α β lam := by
  unfold specialization_height
  linarith [bivariate_coefficient_height_nonneg_1 G, abc_height_nonneg_1 α, abc_height_nonneg_1 β, mv_polynomial_height_nonneg lam]

end

theorem integral_house_bound_of_degree {cm cartier_operator_of_perfect_field : ℕ → ℕ → ℕ → ℕ} (hm : multiplicity_bound_condition cm) (hq : perfect_field_bound_condition cartier_operator_of_perfect_field) :
    integral_house_bound (combine_ternary_degree_bounds cm cartier_operator_of_perfect_field) := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have h_loc_24386 := discriminant_le_specialization_height G α β lam
  have hL := log_abs_discriminant_nonneg_2 F
  have exists_normalized_moment_derivative : 1 ≤ d := by
    rw [← hd]
    exact Module.finrank_pos
  refine ⟨exists_normalized_moment_derivative, by linarith, h_loc_24386, ?_⟩
  have commute_adjoin_of_commute_pow : (0 : ℝ) ≤ cm a N d := Nat.cast_nonneg _
  have h_loc_4405 : (0 : ℝ) ≤ cartier_operator_of_perfect_field a N d := Nat.cast_nonneg _
  have hc1 : ((combine_ternary_degree_bounds cm cartier_operator_of_perfect_field a N d : ℕ) : ℝ) = cm a N d + cartier_operator_of_perfect_field a N d * (cm a N d + 1) := by
    unfold combine_ternary_degree_bounds
    push_cast
    ring
  rcases hm a N d F hd G α β lam hD s t hst with h_loc_18716 |
    ⟨rational_matrix_algebra_extension_condition, α₁, β₁, h_arg_5326, s', t', hne_107, h_mem_428, combine_polynomial_atlases, h_loc_20484, h_loc_17461, nonvanishing_on_closed_ball_of_frequently, hei_103, h1t, scaled_root_bound, hlo, height_linear_forms_le, hw⟩
  · left
    rw [hc1]
    nlinarith [mul_nonneg (mul_nonneg h_loc_4405 (by linarith : (0 : ℝ) ≤ cm a N d + 1)) (by linarith : (0 : ℝ) ≤ specialization_height G α β lam)]
  right
  generalize specialization_height G α β lam = weighted_pair_height at *
  have h_lt_565 : 0 ≤ weighted_pair_height := by linarith
  have hΛ : 0 ≤ (cm a N d : ℝ) * weighted_pair_height := mul_nonneg commute_adjoin_of_commute_pow h_lt_565
  obtain ⟨m0, z, hlo_150, hm0, hz, h_loc_22453, h_loc_20714, h_le_2626, h_loc_8439, hxz⟩ :=
    hq a N d F hd rational_matrix_algebra_extension_condition s' t' _ hΛ hD.a1 hD.N2 hne_107 combine_polynomial_atlases hei_103 h1t scaled_root_bound hw
  have hK : ((combine_ternary_degree_bounds cm cartier_operator_of_perfect_field a N d : ℕ) : ℝ) * weighted_pair_height = cm a N d * weighted_pair_height + cartier_operator_of_perfect_field a N d * (cm a N d + 1) * weighted_pair_height := by
    rw [hc1]
    ring
  have hQ : (cartier_operator_of_perfect_field a N d : ℝ) * (1 + cm a N d * weighted_pair_height + Real.log |(discr F : ℝ)|) ≤ cartier_operator_of_perfect_field a N d * (cm a N d + 1) * weighted_pair_height := by
    have h : 1 + cm a N d * weighted_pair_height + Real.log |(discr F : ℝ)| ≤ (cm a N d + 1) * weighted_pair_height := by linarith
    calc (cartier_operator_of_perfect_field a N d : ℝ) * (1 + cm a N d * weighted_pair_height + Real.log |(discr F : ℝ)|) ≤ cartier_operator_of_perfect_field a N d * ((cm a N d + 1) * weighted_pair_height) :=
          mul_le_mul_of_nonneg_left h h_loc_4405
      _ = cartier_operator_of_perfect_field a N d * (cm a N d + 1) * weighted_pair_height := by ring
  have h_ne_zero_368 : 0 ≤ (cartier_operator_of_perfect_field a N d : ℝ) * (cm a N d + 1) * weighted_pair_height := mul_nonneg (mul_nonneg h_loc_4405 (by linarith)) h_lt_565
  have h_loc_9155 : (cm a N d : ℝ) * weighted_pair_height ≤ ((combine_ternary_degree_bounds cm cartier_operator_of_perfect_field a N d : ℕ) : ℝ) * weighted_pair_height := by linarith
  have h_ne_zero_467 : (cartier_operator_of_perfect_field a N d : ℝ) * (1 + cm a N d * weighted_pair_height + Real.log |(discr F : ℝ)|) ≤
      ((combine_ternary_degree_bounds cm cartier_operator_of_perfect_field a N d : ℕ) : ℝ) * weighted_pair_height := by linarith
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine ⟨rational_matrix_algebra_extension_condition, α₁, β₁, h_arg_5326, m0, z, hne_107, h_mem_428, fun i m => (combine_polynomial_atlases i m).trans h_loc_9155, h_loc_20484.trans h_loc_9155, h_loc_17461.trans h_loc_9155,
    fun m => (nonvanishing_on_closed_ball_of_frequently m).trans h_loc_9155, hm0.trans h_ne_zero_467, fun i => ⟨(hlo_150 i).1, fun m => ((hlo_150 i).2.1 m).trans h_ne_zero_467, (hlo_150 i).2.2⟩,
    fun l => ?_, ?_, ?_, h_le_2626, h_loc_8439, hei_103, hxz⟩
  · have hwt : 0 ≤ wt a l := by fin_cases l <;> simp [wt]
    refine (hz l).trans (mul_le_mul_of_nonneg_left ?_ hwt)
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ has_matrix_derivative_at_ratio) h_loc_22453
    linarith
  · refine h_loc_20714.trans (mul_le_mul_of_nonneg_left ?_ has_matrix_derivative_at_ratio)
    linarith

end w_arith.D
