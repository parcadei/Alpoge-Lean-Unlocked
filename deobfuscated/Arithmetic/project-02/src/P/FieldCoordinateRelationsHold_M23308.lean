import P.PairedIntegralsEqDiagonal_M73269

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

namespace field_coordinate_relations_hold

variable {κ : Type} [Field κ]

lemma map_quartic_polynomial : theta_quartic_addition_formula.map (Int.castRingHom κ) =
    25 * X ^ 4 + 127 * X ^ 3 + 240 * X ^ 2 + 200 * X + 62 := by
  simp [theta_quartic_addition_formula]

lemma derivative_mapped_quartic : derivative (theta_quartic_addition_formula.map (Int.castRingHom κ)) =
    100 * X ^ 3 + 381 * X ^ 2 + 480 * X + 200 := by
  rw [map_quartic_polynomial]
  simp only [derivative_add, derivative_mul, derivative_X_pow, derivative_ofNat, derivative_X,
    Nat.cast_ofNat, C_ofNat]
  ring

lemma quartic_derivative_coprime (abv_100 : (6 : κ) ≠ 0) : IsCoprime (theta_quartic_addition_formula.map (Int.castRingHom κ))
    (derivative (theta_quartic_addition_formula.map (Int.castRingHom κ))) := by
  have h : C (6 : κ)⁻¹ * (6 : κ[X]) = 1 := by
    rw [← C_ofNat, ← C_mul, inv_mul_cancel₀ abv_100, C_1]
  refine ⟨C (6 : κ)⁻¹ * (10000 * X ^ 2 + 25400 * X + 15613),
    C (6 : κ)⁻¹ * (-2500 * X ^ 3 - 9525 * X ^ 2 - 11871 * X - 4840), ?_⟩
  rw [derivative_mapped_quartic, map_quartic_polynomial]
  linear_combination h

lemma left_ne_zero_of_product_ne_zero {a b c : κ} (h : c ≠ 0) (e : c = a * b) : a ≠ 0 := by
  rintro rfl
  exact h (by rw [e, zero_mul])

lemma specialization_finite_set (r : ℕ) (hr : 0 < r) (h : (930 : κ) * r ≠ 0) :
    PointTransferHypotheses (2 * r - 1) ((theta_quartic_addition_formula.map (Int.castRingHom κ)).comp (X ^ r)) := by
  have h_loc_7017 : (930 : κ) ≠ 0 := left_ne_zero_of_mul h
  have hr' : (r : κ) ≠ 0 := right_ne_zero_of_mul h
  have h2 : (2 : κ) ≠ 0 := left_ne_zero_of_product_ne_zero (b := 465) h_loc_7017 (by norm_num)
  have h3 : (3 : κ) ≠ 0 := left_ne_zero_of_product_ne_zero (b := 310) h_loc_7017 (by norm_num)
  have h5 : (5 : κ) ≠ 0 := left_ne_zero_of_product_ne_zero (b := 186) h_loc_7017 (by norm_num)
  have h31 : (31 : κ) ≠ 0 := left_ne_zero_of_product_ne_zero (b := 30) h_loc_7017 (by norm_num)
  have abv_100 : (6 : κ) ≠ 0 := by
    rw [show (6 : κ) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  have h_le_5537 : (62 : κ) ≠ 0 := by
    rw [show (62 : κ) = 2 * 31 by norm_num]; exact mul_ne_zero h2 h31
  have h_loc_10886 : (25 : κ) ≠ 0 := by
    rw [show (25 : κ) = 5 * 5 by norm_num]; exact mul_ne_zero h5 h5
  have exists_weighted_homogeneous_monic_relation : (theta_quartic_addition_formula.map (Int.castRingHom κ)).natDegree = 4 := by
    rw [map_quartic_polynomial]; compute_degree!
  have hlead : (theta_quartic_addition_formula.map (Int.castRingHom κ)).leadingCoeff = 25 := by
    rw [leadingCoeff, exists_weighted_homogeneous_monic_relation, map_quartic_polynomial]
    simp [coeff_X_pow, coeff_X]
  refine ⟨h2, ?_, ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := quartic_derivative_coprime abv_100
    rw [Separable, derivative_comp, derivative_X_pow]
    refine IsCoprime.mul_right (IsCoprime.mul_right ?_ ?_) ?_
    · exact ⟨0, C (r : κ)⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hr', C_1]⟩
    · refine IsCoprime.pow_right (IsCoprime.symm ?_)
      refine (irreducible_X.coprime_iff_not_dvd).mpr ?_
      rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_comp, eval_pow, eval_X, zero_pow hr.ne',
        map_quartic_polynomial]
      simpa using h_le_5537
    · exact ⟨a.comp (X ^ r), b.comp (X ^ r), by
        rw [← mul_comp, ← mul_comp, ← add_comp, hab, one_comp]⟩
  · rw [natDegree_comp, exists_weighted_homogeneous_monic_relation, natDegree_X_pow]; omega
  · rw [leadingCoeff_comp (by rw [natDegree_X_pow]; omega), hlead, leadingCoeff_X_pow, one_pow,
      mul_one]
    exact ⟨5, by norm_num⟩

end field_coordinate_relations_hold

theorem field_coordinate_relations_hold : field_coordinate_relations := by
  refine ⟨fun κ _ h => ?_, fun r hr κ _ h => ?_⟩
  · have abv_100 : (6 : κ) ≠ 0 := by exact_mod_cast h
    have h2 : (2 : κ) ≠ 0 := field_coordinate_relations_hold.left_ne_zero_of_product_ne_zero (b := 3) abv_100 (by norm_num)
    have hm : (X ^ 6 - 2 : ℤ[X]).map  (Int.castRingHom κ) = X ^ 6 - C 2 := by
      rw [C_ofNat]; simp
    refine ⟨h2, ?_, ?_, ?_⟩
    · rw [hm]; exact separable_X_pow_sub_C 2 (by exact_mod_cast abv_100) h2
    · rw [hm]; compute_degree!
    · rw [hm, leadingCoeff_X_pow_sub_C (by norm_num)]; exact ⟨1, by ring⟩
  · rw [Polynomial.map_comp, Polynomial.map_pow, map_X]
    exact field_coordinate_relations_hold.specialization_finite_set r hr (by exact_mod_cast h)

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
