import P.ResidueBasisLifts_M35447
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.SubfieldAlgebra

open w_arith.IntermediateFieldIndependence_2

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem derivation_pow_mul (a : Derivation ℤ F F) (z : F) (m : ℕ) :
    a (z ^ m) * z = (m : F) * z ^ m * a z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination z * ih

theorem compatible_derivation_preserves_regularity (hL : Bou_101) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (hl : CompatibleReductionLift d a) (Q : Place_1 k F) (hQ : Q.finrank_le_sum_local_contributions 0 (a Q.exists_bounded_homogeneous_reduction)) {f : F} (hf : Q.finrank_le_sum_local_contributions 0 f) :
    Q.finrank_le_sum_local_contributions 0 (a f) := by
  have hz := Q.rec_101 hL.algebraic_extension_condition_3
  have h1 := (hL.field_finset_condition k F Q Q.exists_bounded_homogeneous_reduction a d hz hl).1
  have hmem : a Q.exists_bounded_homogeneous_reduction ∈ Q.R := (hL.field_algebra_condition_4 k F Q _).mpr hQ
  exact (hL.field_algebra_condition_4 k F Q _).mp (h1.mpr hmem f ((hL.field_algebra_condition_4 k F Q f).mpr hf))

theorem exists_local_multiplier (hL : Bou_101) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (hl : CompatibleReductionLift d a) (P : Place_1 k F) (hP : P.finrank_le_sum_local_contributions 0 (a P.exists_bounded_homogeneous_reduction)) {f : F} (hf : f ≠ 0) {m : ℕ}
    (hm : P.valuation_pow_degree_le_of_total_degree_le f = -m) :
    ∃ r : F, P.finrank_le_sum_local_contributions 0 r ∧ a f = f * (r - (m : F) * (a P.exists_bounded_homogeneous_reduction / P.exists_bounded_homogeneous_reduction)) := by
  have coordinate_height_bound_one := P.rec_101 hL.algebraic_extension_condition_3
  have h_loc_8439 : P.exists_bounded_homogeneous_reduction ≠ 0 := P.homogeneous_reduction_ne_zero hL.algebraic_extension_condition_3
  have h_le_1494 : P.exists_bounded_homogeneous_reduction ^ m ≠ 0 := pow_ne_zero m h_loc_8439
  have hu0 : f * P.exists_bounded_homogeneous_reduction ^ m ≠ 0 := mul_ne_zero hf h_le_1494
  have h_loc_11950 : P.valuation_pow_degree_le_of_total_degree_le (f * P.exists_bounded_homogeneous_reduction ^ m) = 0 := by
    rw [hL.intermediate_field_polynomial_condition_holds_6 k F P _ _ hf h_le_1494, P.valuation_exponent_pow hL.intermediate_field_polynomial_condition_holds_6 h_loc_8439, coordinate_height_bound_one, hm]
    ring
  have has_independent_restrictions : P.finrank_le_sum_local_contributions 0 (f * P.exists_bounded_homogeneous_reduction ^ m) := Or.inr h_loc_11950.ge
  have hgi : P.finrank_le_sum_local_contributions 0 (f * P.exists_bounded_homogeneous_reduction ^ m)⁻¹ := by
    refine Or.inr ?_
    rw [P.valuation_exponent_inv_3 hL.intermediate_field_polynomial_condition_holds_6 hu0, h_loc_11950, neg_zero]
  refine ⟨a (f * P.exists_bounded_homogeneous_reduction ^ m) / (f * P.exists_bounded_homogeneous_reduction ^ m), ?_, ?_⟩
  · rw [div_eq_mul_inv]
    have := P.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 (compatible_derivation_preserves_regularity hL hl P hP has_independent_restrictions) hgi
    simpa using this
  · have hu : a (f * P.exists_bounded_homogeneous_reduction ^ m) = f * a (P.exists_bounded_homogeneous_reduction ^ m) + P.exists_bounded_homogeneous_reduction ^ m * a f := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have ten_101 := derivation_pow_mul a P.exists_bounded_homogeneous_reduction m
    have hlo_102 : a (f * P.exists_bounded_homogeneous_reduction ^ m) / (f * P.exists_bounded_homogeneous_reduction ^ m) =
        (a f * P.exists_bounded_homogeneous_reduction + f * ((m : F) * a P.exists_bounded_homogeneous_reduction)) / (f * P.exists_bounded_homogeneous_reduction) := by
      rw [div_eq_div_iff hu0 (mul_ne_zero hf h_loc_8439)]
      linear_combination (f * P.exists_bounded_homogeneous_reduction) * hu + f ^ 2 * ten_101
    rw [hlo_102]
    field_simp
    ring

theorem derivative_valuation_lower_bound (hL : Bou_101) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (hl : CompatibleReductionLift d a) (P : Place_1 k F) (hP : P.finrank_le_sum_local_contributions 0 (a P.exists_bounded_homogeneous_reduction)) {f : F} (hf : f ≠ 0) {m : ℕ}
    (hm : P.valuation_pow_degree_le_of_total_degree_le f = -m) : P.finrank_le_sum_local_contributions (-m - 1) (a f) := by
  obtain ⟨r, hr, he⟩ := exists_local_multiplier hL hl P hP hf hm
  have h_loc_8439 : P.exists_bounded_homogeneous_reduction ≠ 0 := P.homogeneous_reduction_ne_zero hL.algebraic_extension_condition_3
  have hf' : P.finrank_le_sum_local_contributions (-m) f := Or.inr hm.ge
  have hzi : P.finrank_le_sum_local_contributions (-1) P.exists_bounded_homogeneous_reduction⁻¹ := by
    refine Or.inr ?_
    rw [P.valuation_exponent_inv_3 hL.intermediate_field_polynomial_condition_holds_6 h_loc_8439, P.rec_101 hL.algebraic_extension_condition_3]
  have hm' : P.finrank_le_sum_local_contributions 0 (m : F) := by
    have := P.constant_regular_at_place hL.field_algebra_condition (m : k)
    simpa using this
  have hl' : P.finrank_le_sum_local_contributions (-1) ((m : F) * (a P.exists_bounded_homogeneous_reduction / P.exists_bounded_homogeneous_reduction)) := by
    rw [div_eq_mul_inv]
    have := P.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 hm' (P.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 hP hzi)
    simpa using this
  have hb : P.finrank_le_sum_local_contributions (-1) (r - (m : F) * (a P.exists_bounded_homogeneous_reduction / P.exists_bounded_homogeneous_reduction)) :=
    P.local_bound_sub hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 (P.place_order_antitone (by norm_num) hr) hl'
  rw [he]
  have := P.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 hf' hb
  simpa [sub_eq_add_neg] using this

theorem compatible_derivation_pole_order_bound (hL : Bou_101) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (hl : CompatibleReductionLift d a) (P : Place_1 k F) (hP : P.finrank_le_sum_local_contributions 0 (a P.exists_bounded_homogeneous_reduction)) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) {m n : ℕ} (hxm : P.valuation_pow_degree_le_of_total_degree_le x = -m) (h_loc_7254 : P.valuation_pow_degree_le_of_total_degree_le y = -n) :
    P.finrank_le_sum_local_contributions (-(m + n : ℤ)) ((n : F) * y * a x - (m : F) * x * a y) := by
  obtain ⟨r1, hr1, he1⟩ := exists_local_multiplier hL hl P hP hx hxm
  obtain ⟨r2, rea_104, intertwine_transformed_operator⟩ := exists_local_multiplier hL hl P hP hy h_loc_7254
  have local_valuation_transfer_of_variable_family : (n : F) * y * a x - (m : F) * x * a y = x * y * ((n : F) * r1 - (m : F) * r2) := by
    rw [he1, intertwine_transformed_operator]
    ring
  have hxy : P.finrank_le_sum_local_contributions (-(m + n : ℤ)) (x * y) := by
    refine Or.inr ?_
    rw [hL.intermediate_field_polynomial_condition_holds_6 k F P _ _ hx hy, hxm, h_loc_7254]
    omega
  have hn' : P.finrank_le_sum_local_contributions 0 (n : F) := by simpa using P.constant_regular_at_place hL.field_algebra_condition (n : k)
  have hm' : P.finrank_le_sum_local_contributions 0 (m : F) := by simpa using P.constant_regular_at_place hL.field_algebra_condition (m : k)
  have hs : P.finrank_le_sum_local_contributions 0 ((n : F) * r1 - (m : F) * r2) :=
    P.local_bound_sub hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 (by simpa using P.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 hn' hr1)
      (by simpa using P.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 hm' rea_104)
  rw [local_valuation_transfer_of_variable_family]
  simpa using P.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 hxy hs

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.SubfieldAlgebra
