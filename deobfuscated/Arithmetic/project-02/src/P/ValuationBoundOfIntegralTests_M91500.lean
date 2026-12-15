import P.EvalWeightedHomogeneousScale_M31327

namespace w_arith.UniformTestBounds
open has_bounded_polynomial_representation.V IsLocalRing ValuationSubmonoids PolynomialValuation_11

theorem valuation_bound_of_integral_tests (h : IntegralValuationTests) : valued_field_condition_1 := by
  intro K L _ _ _ _ _ _ W hW f hf U hU m
  obtain ⟨_, _, hV, hb, hQ⟩ := h.basic K L W hW
  obtain ⟨φ, hφ, h_loc_13142, h_measurable_11, aeval_tower_eq_eval_map, el⟩ := exists_bounded_coefficient_family hU (h.closure K L W hW f hf).2.2.1 hf m
  simp only [PolynomialIdentityWitness.exists_column_choice_for_det_product, aeval_tower_eq_eval_map, el]
  obtain ⟨fin, ne, -, top, cl, -⟩ := h.closure K L W hW φ h_loc_13142
  have mab_100 := (h.integral_valuation_test K L W hW φ h_loc_13142 U hU).2.2.2.2.2.2.1 h_measurable_11
  obtain ⟨a, ha, va⟩ := integral_polynomial_extension_lemma hU hφ h_measurable_11
  have mem : φ - algebraMap K L a ∈ exists_column_choice_for_det_product W φ U := sub_mem (subring_le_generated_of_mem hφ mem_approximation_ring) (bounded_constant_belongs_to_localization ha)
  have a0 : φ - algebraMap K L a ≠ 0 := fun e => h_loc_13142 (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap a)
  have projection_eq_of_bracket_eq_zero : ∀ V ∈ exists_bounded_irreducible_cover W φ, exists_column_choice_for_det_product W φ U ≤ V.V.toSubring → ∃ P, exists_column_choice_for_det_product W φ (PolynomialIdentityWitness.ring ⟨V, P⟩) = exists_column_choice_for_det_product W φ U := by
    intro V mem_range_iff_mul_vec_eq le
    obtain ⟨_, -⟩ := hV V
    let ρ : exists_column_choice_for_det_product W φ U →+* V.extended_coordinate_values := (residue V.V).comp ((exists_column_choice_for_det_product W φ U).subtype.codRestrict V.V fun y => le y.2)
    have hρ : ∀ y, ρ y = V.dist_le_of_rare_residue_error y := fun y => (V.residue_map_eq_residue_of_mem (le y.2)).symm
    let I : Ideal (exists_column_choice_for_det_product W φ U) := (maximalIdeal U).comap ((exists_column_choice_for_det_product W φ U).subtype.codRestrict U fun y => log_height_le_of_local_bounds hU y.2)
    have hI : ∀ y, y ∈ I ↔ U.valuation y < 1 := fun y => U.valuation_lt_one_iff _
    obtain ⟨O, hO⟩ := exists_eval_encoding ρ I fun y hy e => by
      obtain ⟨n, i⟩ := inv_one_sub_mem_of_valuation_lt_one y.2 ((hI y).1 hy)
      refine V.residue_ne_zero_iff_valuation_eq_one.2 (val_100 n (le (sub_mem (one_mem _) y.2)) (le i)) ?_
      rw [V.red_sub V.V.one_mem (le y.2), V.pow_succ_le_sup, ← hρ, e, sub_self]
    obtain ⟨P, hP⟩ := exists_coefficient_list (k := ResidueField W) O (fun e => by
      have := (valuation_lt_one_iff_eq_zero_or_inv_not_mem_1 _).1 ((hO ⟨_, mem⟩).2 ((hI _).2 va))
      rw [hρ, V.valuation_bound_of_cusp_coeffs (le mem), e] at this
      exact this.elim (mem_range_iff_mul_vec_eq.2 a).not_gt fun c => c (ValuationSubring.mem_top _)) fun c => by
      obtain ⟨c, rfl⟩ := residue_surjective c
      rw [← V.map_algebra_map_eq_algebra_map_residue]
      exact hρ ⟨_, bounded_constant_belongs_to_localization c.2⟩ ▸ (hO _).1
    obtain ⟨norm_bound_operator_action, hr⟩ := hb ⟨V, P⟩
    refine ⟨P, ((valuation_inclusion_iff hU norm_bound_operator_action).2 fun x hx => ⟨(hr x).2.1.2 ⟨le hx, (hP _).1 (hρ ⟨x, hx⟩ ▸ (hO _).1)⟩,
      fun l => (hr x).2.2.2 ⟨le hx, ?_⟩⟩).symm⟩
    have := (hO ⟨x, hx⟩).2 ((hI _).2 l)
    rw [hρ, show O = P.1.valuationSubring from ValuationSubring.ext _ _ hP] at this
    exact P.1.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.2 this
  have transpose_mul_form_eq_form_mul : ∀ Q : PadicComplexValuation K L, (∀ x ∈ exists_column_choice_for_det_product W φ U, Q.1 x ≤ 1) → exists_column_choice_for_det_product W φ (exists_etale_factorization_1 W Q) = exists_column_choice_for_det_product W φ U := by
    intro Q le
    obtain ⟨norm_bound_operator_action, hr⟩ := hQ Q
    have lt : ∀ x ∈ exists_column_choice_for_det_product W φ U, U.valuation x < 1 → (exists_etale_factorization_1 W Q).valuation x < 1 := fun x hx l => by
      refine (hr x).2.2.2 ⟨le x hx, (valuation_lt_one_iff_eq_zero_or_inv_not_mem_1 _).2 (or_iff_not_imp_left.2 fun c0 ci => ?_)⟩
      obtain ⟨n, i⟩ := inv_one_sub_mem_of_valuation_lt_one (mul_mem (bounded_constant_belongs_to_localization ci) hx) (by
        rw [map_mul]
        exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 ((hU _).2 ci))).trans_lt l)
      have := le _ i
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 n)), show 1 - algebraMap K L (Q.ev x)⁻¹ * x =
        algebraMap K L (-(Q.ev x)⁻¹) * (x - algebraMap K L (Q.ev x)) by
          rw [mul_sub, ← map_mul, neg_mul, inv_mul_cancel₀ c0, map_neg, map_neg, map_one]; ring,
        map_mul, Q.2.2 _ (by simpa using c0), one_mul] at this
      exact this.not_gt (Q.from_spec_eval_of_is_affine_open (le x hx))
    refine ((valuation_inclusion_iff hU norm_bound_operator_action).2 fun x hx => ⟨?_, lt x hx⟩).symm
    obtain ⟨c, hc, l⟩ := mab_100 x hx
    simpa using (exists_etale_factorization_1 W Q).add_mem _ _ (((exists_etale_factorization_1 W Q).valuation_le_one_iff _).1
      (lt _ (sub_mem hx (bounded_constant_belongs_to_localization hc)) l).le) ((norm_bound_operator_action c).2 hc)
  have hB : ∀ V ∈ exists_bounded_irreducible_cover W φ, preserves_product_and_polynomial_of_approx W.toSubring φ ≤ V.V.toSubring := fun V mem_range_iff_mul_vec_eq => mem_of_section_frame V.above mem_range_iff_mul_vec_eq.1
  refine ⟨?_, ?_, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩
  · by_contra! c
    choose! t residue_parameter_endomorphism ht using fun V (mem_range_iff_mul_vec_eq : V ∈ exists_bounded_irreducible_cover W φ) => exists_local_integral_of_valuation_mem hφ (hB V mem_range_iff_mul_vec_eq)
      fun le => (projection_eq_of_bracket_eq_zero V mem_range_iff_mul_vec_eq le).elim fun P => c ⟨V, P⟩ mem_range_iff_mul_vec_eq
    have complex_transform : ∏ V ∈ fin.toFinset, t V ∈ den W U φ := prod_mem fun V mem_range_iff_mul_vec_eq => residue_parameter_endomorphism V (fin.mem_toFinset.1 mem_range_iff_mul_vec_eq)
    obtain ⟨e, e0, ⟨V, mem_range_iff_mul_vec_eq, ev⟩, he⟩ := eval_weighted_homogeneous_scale fin ne (x := ∏ V ∈ fin.toFinset, t V)
      (fun z => by simpa [z] using complex_transform.2) fun V => (hV V).2.1 _
    have := mem_of_section_frame hU hφ ((cl _).2 ⟨by
      rw [div_eq_mul_inv, ← map_inv₀]; exact mul_mem (approximation_mono le_top complex_transform.1) (algebra_map_mem_approximation trivial), he⟩)
    refine ((div_mem_iff_valuation_le U (by simpa using e0)).1 this).not_gt ?_
    classical
    rw [complex_transform.2, valuation_lt_one_transfer hU, ← valuation_lt_one_transfer V.above, ← ev, ← Finset.prod_erase_mul _ t (fin.mem_toFinset.2 mem_range_iff_mul_vec_eq), map_mul]
    refine (mul_le_of_le_one_left' ((V.V.valuation_le_one_iff _).2 ?_)).trans_lt (ht V mem_range_iff_mul_vec_eq)
    exact prod_mem fun V' m' => hB V mem_range_iff_mul_vec_eq (residue_parameter_endomorphism V' (fin.mem_toFinset.1 (Finset.mem_of_mem_erase m'))).1
  · by_contra! c
    obtain ⟨s, complex_transform, hs⟩ := clear (W := W) (x := (φ - algebraMap K L a)⁻¹) hφ top fun Q le => (c Q (transpose_mul_form_eq_form_mul Q le)).elim
    rw [← div_eq_mul_inv] at hs
    have := mem_of_section_frame hU hφ ((cl _).2 ⟨hs, fun V mem_range_iff_mul_vec_eq => (div_mem_iff_valuation_le _ a0).2
      (((V.V.valuation_le_one_iff _).2 (hB V mem_range_iff_mul_vec_eq complex_transform.1)).trans (mem_range_iff_mul_vec_eq.2 a))⟩)
    exact ((div_mem_iff_valuation_le U a0).1 this).not_gt (complex_transform.2 ▸ va)

end w_arith.UniformTestBounds
