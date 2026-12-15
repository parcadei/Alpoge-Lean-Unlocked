import P.ExistsPrimeLeOfDerivativeDetNotMem_M17173

namespace w_arith.UniformTestBounds
open has_bounded_polynomial_representation.V IsLocalRing ValuationSubmonoids PolynomialValuation_11 IntegralValuationRing

theorem valuation_condition_of_uniform_tests (h : UniformValuationTests) : valuation_product_condition_1 := by
  intro K L _ _ _ _ _ _ W hW f hf U hU m x
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨φ, hφ, h_loc_13142, h_measurable_11, aeval_tower_eq_eval_map, el⟩ := exists_bounded_coefficient_family hU (h.closure K L W hW f hf).2.2.1 hf m
  simp only [PolynomialIdentityWitness.exists_column_choice_for_det_product, aeval_tower_eq_eval_map, el]
  intro hb hQ
  obtain ⟨fin, -, -, top, cl, -, -, fr, -⟩ := h.closure K L W hW φ h_loc_13142
  obtain ⟨-, -, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := h.uniform_test_bound K L W hW φ h_loc_13142 U hU h_measurable_11
  obtain ⟨s, complex_transform, hs⟩ := clear (W := W) (x := x) hφ top fun Q le => hQ Q (transpose_mul_form_eq_form_mul Q le)
  have hB : ∀ V ∈ exists_bounded_irreducible_cover W φ, preserves_product_and_polynomial_of_approx W.toSubring φ ≤ V.V.toSubring := fun V mem_range_iff_mul_vec_eq => mem_of_section_frame V.above mem_range_iff_mul_vec_eq.1
  obtain ⟨t, residue_parameter_endomorphism, ht⟩ := exists_common_field_of_same_relations (den W U φ) fin.toFinset (fun V => V.V.toSubring) (fun _ => x)
    (fun V mem_range_iff_mul_vec_eq s hs => hB V (fin.mem_toFinset.1 mem_range_iff_mul_vec_eq) hs.1) fun V mem_range_iff_mul_vec_eq => by
      have mem_range_iff_mul_vec_eq := fin.mem_toFinset.1 mem_range_iff_mul_vec_eq
      obtain ⟨T, affine_combination_mem_target, le, hT⟩ := exists_uniform_section_witness h.hypersurface_valuation_condition_4 hU hφ V mem_range_iff_mul_vec_eq
        (pow_dvd_of_mem_sup_span V mem_range_iff_mul_vec_eq.1 h_loc_13142 (hV V).2.1 fun p => (((hV V).2.2.2 φ mem_range_iff_mul_vec_eq).2 p).1)
      obtain ⟨P, hP⟩ := projection_eq_of_bracket_eq_zero T affine_combination_mem_target le
      obtain ⟨t, a, b, c⟩ := fr T affine_combination_mem_target x (hb ⟨T, P⟩ affine_combination_mem_target hP)
      obtain ⟨r, coordinate_relation_splitting, hr⟩ := hT t ⟨a, b⟩
      refine ⟨r, coordinate_relation_splitting, (V.V.valuation_le_one_iff _).1 (le_trans ?_ ((V.V.valuation_le_one_iff _).2 (hB V mem_range_iff_mul_vec_eq c)))⟩
      rw [map_mul, map_mul]
      exact mul_le_mul_left hr _
  refine (mem_of_uniform_section_bounds hφ).2 ⟨s * t, mul_mem complex_transform residue_parameter_endomorphism, (cl _).2 ⟨?_, fun V mem_range_iff_mul_vec_eq => ?_⟩⟩
  · rw [mul_right_comm]; exact mul_mem hs (approximation_mono le_top residue_parameter_endomorphism.1)
  · rw [mul_assoc]; exact mul_mem (hB V mem_range_iff_mul_vec_eq complex_transform.1) (ht V (fin.mem_toFinset.2 mem_range_iff_mul_vec_eq))

end w_arith.UniformTestBounds
