import P.SpecializedRootHeightBound_M67267

noncomputable section
namespace w_arith.witt_homogeneous_certificate.ideal_sheaf_locus_condition
open NumberField Height MvPolynomial Module

namespace absolute_value_size_bound_1

theorem exp_bound_of_scale_separation {F : Type} [Field F] (v : AbsoluteValue F ℝ) {r n : ℕ} (f : Fin r → MvPolynomial (Fin r) F)
    (j : Fin r) (p : Polynomial F)
    (hp : ∀ k, p.coeff k = 0 ∨
      ∃ (m : ℕ) (exists_complementary_rank_minor : Fin m → Fin r → Fin (bivariate_degree r n + 1))
        (exists_independent_test_columns : Fin m → (Fin r → Fin (succ_mul_pow_self r n + 1)) × Fin (succ_mul_pow_self r n + 1)), m ≤ right_coordinate_count r n ∧
        (p.coeff k = ((mv_polynomial_coefficient_matrix f j (succ_mul_pow_self r n) (bivariate_degree r n)).submatrix exists_complementary_rank_minor exists_independent_test_columns).det ∨
          p.coeff k = -((mv_polynomial_coefficient_matrix f j (succ_mul_pow_self r n) (bivariate_degree r n)).submatrix exists_complementary_rank_minor exists_independent_test_columns).det))
    (x : ℝ) (hx : 0 ≤ x)
    (h_loc_8800 : ∀ (m : ℕ) (exists_complementary_rank_minor : Fin m → Fin r → Fin (bivariate_degree r n + 1))
      (exists_independent_test_columns : Fin m → (Fin r → Fin (succ_mul_pow_self r n + 1)) × Fin (succ_mul_pow_self r n + 1)), m ≤ right_coordinate_count r n →
      v ((mv_polynomial_coefficient_matrix f j (succ_mul_pow_self r n) (bivariate_degree r n)).submatrix exists_complementary_rank_minor exists_independent_test_columns).det ≤ x) (k : ℕ) :
    v (p.coeff k) ≤ x := by
  rcases hp k with h | ⟨m, exists_complementary_rank_minor, exists_independent_test_columns, hm, h | h⟩
  · rw [h, map_zero]
    exact hx
  · rw [h]
    exact h_loc_8800 m exists_complementary_rank_minor exists_independent_test_columns hm
  · rw [h, AbsoluteValue.map_neg]
    exact h_loc_8800 m exists_complementary_rank_minor exists_independent_test_columns hm

theorem one_le_absolute_value_bound {r n : ℕ} (hn : 1 ≤ n) : 1 ≤ absolute_value_count_bound r n := by
  have height_bihomogeneous_le : 0 < right_coordinate_count r n := by unfold right_coordinate_count; positivity
  have heq : 0 < arithmetic_polynomial_degree_bound_1 n := by unfold arithmetic_polynomial_degree_bound_1; positivity
  unfold absolute_value_count_bound
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem log_height_one_one (F : Type) [Field F] [NumberField F] : logHeight ![(1 : F), 1] = 0 := by
  have h : ![(1 : F), 1] = 1 := by
    ext i
    fin_cases i <;> rfl
  rw [h, logHeight_one]

end absolute_value_size_bound_1

open absolute_value_size_bound_1 in
theorem absolute_value_size_bound : absolute_value_size_bound_1 := by
  intro h_loc_22023 h_loc_12608 hCoeff h_arg_9786 h_arg_13044 hRoot h_loc_10724 h_ne_79 h_arg_7521 hLog h_arg_9375 κ τ F _ _ _ _ _ _ c z n S s hcard hzs hc hD
  set r := Fintype.card {t // t ≠ s} with hr
  let e : Fin r ≃ {t // t ≠ s} := (Fintype.equivFin _).symm
  have h_loc_1626 : r + 1 = Fintype.card τ := by
    rw [hr, Fintype.card_subtype_compl (fun t => t = s), Fintype.card_subtype_eq]
    have : 0 < Fintype.card τ := Fintype.card_pos_iff.mpr ⟨s⟩
    omega
  have h_ne_zero_165 : Fintype.card τ ≤ n := by
    rw [Fintype.card_sum] at hcard
    omega
  have hrn : r + 1 ≤ n := by omega
  have hn : 1 ≤ n := by omega
  set f := specialized_coordinate_polynomial_1 c s e S.R
  set a : Fin r → F := fun i => z (e i).1
  obtain ⟨house_zero_2, h_loc_2086⟩ := h_loc_22023 κ τ F c z n S s r e hzs hD
  have exists_weighted_homogeneous_monic_relation := h_loc_12608 κ τ F c z n S s r e hD
  set d : ℝ := (finrank ℚ F : ℝ)
  set A : ℝ := (absolute_value_count_bound r n : ℝ) with hA
  set E : ℕ := scaled_arithmetic_coordinate_count r n
  have hA1 : 1 ≤ A := by
    rw [hA]
    exact_mod_cast one_le_absolute_value_bound hn
  have h_loc_22628 := h_ne_79 F κ c hc
  have h_loc_18213 : ∀ i : Fin r, logHeight ![a i, 1] ≤ d * Real.log A + E * logHeight c + d * Real.log 2 := by
    intro i
    obtain ⟨p, hp0, hpa, hpc⟩ := h_arg_9786 F r n f a i hn exists_weighted_homogeneous_monic_relation house_zero_2 h_loc_2086
    have scaled_root_bound := hRoot F p (a i) hp0 hpa
    have hloc := h_loc_10724 F (Fin (p.natDegree + 1)) κ (fun k => p.coeff k) c A E hA1
      (fun v _ k => by
        have hB : 1 ≤ max 1 (⨆ k, v (c k)) := le_max_left _ _
        refine exp_bound_of_scale_separation v f i p hpc _ (by positivity) (fun m exists_complementary_rank_minor exists_independent_test_columns hm => ?_) k
        exact (h_arg_13044 F v r n f i _ hn hB exists_weighted_homogeneous_monic_relation
          (fun i γ => (hCoeff κ τ F c z n S s r e v hcard hD i γ).1) m exists_complementary_rank_minor exists_independent_test_columns hm).1)
      (fun v wed_100 k => by
        have hB : 1 ≤ max 1 (⨆ k, v (c k)) := le_max_left _ _
        have hna : IsNonarchimedean v := AdmissibleAbsValues.isNonarchimedean v wed_100
        refine exp_bound_of_scale_separation v f i p hpc _ (by positivity) (fun m exists_complementary_rank_minor exists_independent_test_columns hm => ?_) k
        exact (h_arg_13044 F v r n f i _ hn hB exists_weighted_homogeneous_monic_relation
          (fun i γ => (hCoeff κ τ F c z n S s r e v hcard hD i γ).1) m exists_complementary_rank_minor exists_independent_test_columns hm).2 hna
          (fun i γ => (hCoeff κ τ F c z n S s r e v hcard hD i γ).2 hna))
    rw [h_loc_22628] at hloc
    linarith
  have hsum : logHeight z ≤ ∑ i : Fin r, logHeight ![a i, 1] := by
    refine (h_arg_7521 F τ z s hzs).trans (le_of_eq ?_)
    rw [Fintype.sum_eq_add_sum_subtype_ne _ s, hzs, log_height_one_one, zero_add]
    exact (Equiv.sum_comp e (fun t : {t // t ≠ s} => logHeight ![z t.1, 1])).symm
  have hsum' : logHeight z ≤ r * (d * Real.log A + E * logHeight c + d * Real.log 2) := by
    refine hsum.trans ?_
    refine (Finset.sum_le_sum fun i _ => h_loc_18213 i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_le_7367 := hLog r n hn hrn
  obtain ⟨integral_finset, finite_group_eq⟩ := h_arg_9375 n r hn hrn
  set L : ℕ := right_coordinate_count r n * (r * (bivariate_degree r n + 1)) + r * succ_mul_pow_self r n * right_coordinate_count r n * (2 * n * (n + 1))
  have h_le_8029 : (r : ℝ) * E ≤ fiber_polynomial_size_bound n := by exact_mod_cast integral_finset
  have h_loc_16037 : (r : ℝ) * (L + 1) ≤ fiber_polynomial_size_bound n := by exact_mod_cast finite_group_eq
  have h_loc_5194 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    linarith
  have has_matrix_derivative_at_ratio : 0 ≤ d := by positivity
  have log_height_linear_family : 0 ≤ logHeight c := logHeight_nonneg c
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have h1 : d * Real.log A ≤ d * L := mul_le_mul_of_nonneg_left (by rw [hA]; exact h_le_7367) has_matrix_derivative_at_ratio
  have h2 : d * Real.log 2 ≤ d * 1 := mul_le_mul_of_nonneg_left h_loc_5194 has_matrix_derivative_at_ratio
  have h3 : (r : ℝ) * (d * Real.log A) ≤ r * (d * L) := mul_le_mul_of_nonneg_left h1 hr0
  have h4 : (r : ℝ) * (d * Real.log 2) ≤ r * (d * 1) := mul_le_mul_of_nonneg_left h2 hr0
  have h5 : (r : ℝ) * (L + 1) * d ≤ fiber_polynomial_size_bound n * d := mul_le_mul_of_nonneg_right h_loc_16037 has_matrix_derivative_at_ratio
  have abv_100 : (r : ℝ) * E * logHeight c ≤ fiber_polynomial_size_bound n * logHeight c := mul_le_mul_of_nonneg_right h_le_8029 log_height_linear_family
  nlinarith

end w_arith.witt_homogeneous_certificate.ideal_sheaf_locus_condition
