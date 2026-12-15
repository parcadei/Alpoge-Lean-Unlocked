import P.OneCondition_M76983
import P.QuadraticCongruenceBound_M77355

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

theorem valuation_polynomial_estimate_of_field_hypotheses {f : ℝ} (pair_eq_code_of_equality : 0 ≤ f) (h : f ^ 16 = 1 / 2) (q : ℝ) (m : ℕ) (e : q * (16 : ℕ) = m) : f ^ m = arithmetic_function_family_of_intertwining q :=
  (pow_left_inj₀ (pow_nonneg pair_eq_code_of_equality m) (arithmetic_family_pos q).le (by norm_num : 16 ≠ 0)).1 (by
    rw [dyadic_scale_pow q 16 m e, ← h, ← pow_mul, ← pow_mul, mul_comm])

theorem valuation_field_property_holds : valuation_estimate_condition := by
  rintro hSp K F _ _ _ _ _ _ D a la h2 hR ⟨α, v₁, v₂, ρ, s, hα, h1, h3, h4, h5, abv_100, h7, h_loc_9582⟩
  haveI := hR.etale_solution_iff
  obtain ⟨C, hx, hz, hp, hz', h12⟩ := hR.exists_block_matrix_of_scale_conditions h2
  have s1 : is_term_sum a = (C.z - 1 : complex_function_subalgebra K (a 1)) := by rw [is_term_sum, ← hz]; rfl
  have s2 : valuation_parameter_2 a = (C.x - hom_200 K (a 1) : complex_function_subalgebra K (a 1)) := by rw [valuation_parameter_2, ← hx]; rfl
  have power_growth_estimate_of_le_pow : ‖v₂‖ ≤ max ‖v₁‖ ‖ρ‖ := by
    have := IsUltrametricDist.norm_add_le_max v₁ (v₂ - v₁)
    rw [add_sub_cancel, norm_sub_rev] at this
    exact this.trans (max_le_max le_rfl h4)
  have h_loc_9012 : ‖ρ‖ < 1 := lt_of_not_ge fun b => by
    have evr_100 := (IsUltrametricDist.norm_add_le_max 1 v₂).trans
      (max_le (norm_one.le.trans b) (power_growth_estimate_of_le_pow.trans (max_le (h3.le.trans b) le_rfl)))
    have blm_100 := congrArg norm h5
    rw [norm_pow, norm_mul, norm_mul] at blm_100
    have def_100 : ‖α‖ * ‖v₁‖ < 1 := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (h1.trans h3) h3.le
    nlinarith [mul_le_mul_of_nonneg_left evr_100 (mul_nonneg (norm_nonneg α) (norm_nonneg v₁))]
  have polynomial_bound_by_sixth_power := power_growth_estimate_of_le_pow.trans_lt (max_lt h3 h_loc_9012)
  have h_loc_9734 := h7.exists_fixed_tripotent_of_idempotent h2 one_pos
  have lift : ∀ c : K, ‖c‖ ≤ 1 → ∃ g : complex_function_subalgebra K (a 1), PeriodGrowthBounds g ∧ (g : F) = algebraMap K F c ∧ o153732 g = ‖c‖ :=
    fun c h => ⟨dot_product_ad_eq c h, period_growth_of_norm_le_one _ _, rfl, norm_lift_eq _ _⟩
  obtain ⟨μ, period_growth, h_loc_9415, h_arg_14235⟩ := lift v₁ h3.le
  obtain ⟨ν, h_le_3116, h_loc_12029, h_loc_13917⟩ := lift v₂ polynomial_bound_by_sixth_power.le
  obtain ⟨r, cr, eval_append_rename_right, galois_valuation_estimate⟩ := lift ρ h_loc_9012.le
  obtain ⟨β, cβ, eβ, nβ⟩ := lift α (h1.trans h3).le
  obtain ⟨S, rfl⟩ : ∃ S : complex_function_subalgebra K (a 1), (S : F) = s := ⟨⟨s, (pow_le_one_iff_of_nonneg (nonneg_of_subadditive_homogeneous _) two_ne_zero).1 (by
    rw [← local_value_pow]; simpa using ad h_loc_9734.le local_value_parameter_le_one)⟩, rfl⟩
  have hS : o153732 (S ^ 2 - hom_200 K (a 1)) < 1 := h_loc_9734
  have e1 : β ^ 4 = 2 := Subtype.ext ((show (β : F) ^ 4 = 2 by rw [eβ, ← map_pow, hα, map_ofNat]).trans
    (map_ofNat (complex_function_subalgebra K (a 1)).subtype 2).symm)
  have e2 : r ^ 2 = β * μ * (1 + ν) := Subtype.ext (show (r : F) ^ 2 = β * μ * (1 + ν) by
    rw [eval_append_rename_right, eβ, h_loc_9415, h_loc_12029, ← map_pow, h5, map_mul, map_mul, map_add, map_one])
  have spe_100 : C.z - 1 = μ * hom_200 K (a 1) + ν + r * S := Subtype.ext (by rw [← s1, abv_100, ← h_loc_9415, ← h_loc_12029, ← eval_append_rename_right]; rfl)
  have finite_prime_condition_of_max_valuation_diff : o153732 (ν - μ) ≤ o153732 r := by
    rw [galois_valuation_estimate]; refine le_trans (le_of_eq ?_) h4
    rw [norm_sub_rev, ← map_of_real_one_add_ad (t := a 1), map_sub, ← h_loc_9415, ← h_loc_12029]; rfl
  have integral_polynomial_hypothesis_of_aux_conditions : o153732 (C.x - hom_200 K (a 1) - (C.z - 1)) ≤ o153732 r := by rw [s1, s2] at h_loc_9582; rw [galois_valuation_estimate]; exact h_loc_9582.exists_fixed_tripotent_of_idempotent
  have hβ : o153732 β < o153732 μ := by rwa [nβ, h_arg_14235]
  have hμ : o153732 μ < 1 := by rwa [h_arg_14235]
  have hr : o153732 r ≤ o153732 μ := (positive_and_sq_eq_scaled_det (((congrArg o153732 e2).trans_le (mul_le_left_1 _ _)).trans_lt (product_lt_square hβ le_rfl))).le
  have m1 : o153732 (C.z - 1) ≤ o153732 μ := (congrArg o153732 (by linear_combination spe_100)).trans_le
    (prime_linear_presentation_add (prime_linear_presentation_add (mul_le_left_1 μ (1 + hom_200 K (a 1))) (finite_prime_condition_of_max_valuation_diff.trans hr)) ((mul_le_left_1 r S).trans hr))
  have ad_cube_apply_eq_ad_apply : o153732 (2 : complex_function_subalgebra K (a 1)) < o153732 (μ ^ 4) := by
    rw [← e1, sum_compl_coordinates_pow_nonneg_1, sum_compl_coordinates_pow_nonneg_1]; exact pow_lt_pow_left₀ hβ (exists_finite_order_perturbation _) four_ne_zero
  obtain ⟨φ, b, δ, N⟩ := C.sum_sq_norm_inner_matrix_mul_vec_eq period_growth ad_cube_apply_eq_ad_apply.le m1 ((congrArg o153732 (by ring)).trans_le (prime_linear_presentation_add (integral_polynomial_hypothesis_of_aux_conditions.trans hr) m1))
  obtain ⟨π, period_growth_1, rfl⟩ := N.period_growth_bounds.coordinate_derivative_of_simple_root two_pos
  have hπ : o153732 π < 1 := by
    have := (period_growth.pow 4).lt_one_of_mul_lt_1 ((congrArg o153732 N.two.symm).trans_lt ad_cube_apply_eq_ad_apply)
    rw [← pow_mul, sum_compl_coordinates_pow_nonneg_1] at this
    exact lt_of_pow_lt_pow_left₀ _ zero_le_one (by rwa [one_pow])
  have eval_zero_combination_eq_sq : r ^ 8 = (μ * π ^ 2) ^ 8 * (1 + ν) ^ 4 := by
    rw [show r ^ 8 = (r ^ 2) ^ 4 by ring, e2]; linear_combination μ ^ 4 * (1 + ν) ^ 4 * (e1 + N.two)
  have h_loc_14860 := le_of_pow_le_pow (by norm_num) ((congrArg o153732 eval_zero_combination_eq_sq).trans_le (mul_le_left_1 _ _))
  obtain ⟨j, period_pairing_sequence, -⟩ := (period_growth.mul N.period_growth_bounds).galois_prime_set_estimate h_loc_14860
  obtain ⟨w, weighted_idempotent_presentation, bounded_weighted_family_estimate, -⟩ := (period_growth.mul N.period_growth_bounds).galois_prime_set_estimate (finite_prime_condition_of_max_valuation_diff.trans h_loc_14860)
  replace bounded_weighted_family_estimate := bounded_weighted_family_estimate (h_le_3116.fg_adjoin_and_is_transcendence_basis period_growth)
  have differential_control_of_integrality : j ^ 2 ^ 3 = (1 + ν) ^ 4 :=
    mul_left_cancel₀ (pow_ne_zero 8 (mul_ne_zero N.mu_ne_zero N.base_change_morphism)) (by rw [← eval_zero_combination_eq_sq, period_pairing_sequence]; ring)
  have complex_linear_part_basis : b = 1 + hom_200 K (a 1) + π ^ 2 * (j * S + w) :=
    mul_left_cancel₀ N.mu_ne_zero (by linear_combination spe_100 - N.hz + weighted_idempotent_presentation + S * period_pairing_sequence)
  obtain ⟨R, -⟩ := C.red [] trivial
  have image_mem_span : configuration_permutation_subgroup 1 (j * S) := by
    have := N.ga
    have e : b - 1 - hom_200 K (a 1) - π ^ 2 * w = π ^ 2 * (j * S) := by linear_combination complex_linear_part_basis
    obtain ⟨y, hy, -, gy⟩ := N.period_growth_bounds.galois_prime_set_estimate ((congrArg o153732 e).trans_le (mul_le_left_1 _ _))
    rw [mul_left_cancel₀ N.base_change_morphism (e.symm.trans hy)]; exact gy 1 (by gg)
  obtain ⟨b', c, r', n, Q, M⟩ := N.valuation_bound_of_derivation_stability hμ hπ period_growth_1 bounded_weighted_family_estimate image_mem_span complex_linear_part_basis ((R.ker _).2 fun v => by
    have a1 := congrArg (R.ρ v) differential_control_of_integrality
    have a2 := R.z hS v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2 ⊢
    rw [R.z (h_loc_13917.trans_lt polynomial_bound_by_sixth_power), add_zero, one_pow] at a1
    rw [CompatibleValuationFamily.frobenius_scaling_of_pow_mem_subring (R.G v) 3 (R.ρ v j) 1 (by rw [a1, one_pow]), one_mul, a2])
  have l1 : C.z - 1 - μ * (1 + hom_200 K (a 1)) = μ * (π * (π * (j * S + w))) := by linear_combination N.hz + μ * complex_linear_part_basis
  have exists_square_decomposition_of_quartic : C.x - hom_200 K (a 1) - μ * (1 + hom_200 K (a 1)) = μ * (π * (π * (j * S + w + δ))) := by
    linear_combination N.hx + μ * complex_linear_part_basis
  have exi_119 : ∀ {y z : complex_function_subalgebra K (a 1)}, y = μ * (π * z) → o153732 y < o153732 μ := fun e =>
    (congrArg o153732 e).trans_lt (period_growth.weight_lt_of_boundary_bound N.mu_ne_zero ((mul_le_left_1 _ _).trans_lt hπ))
  have exists_affine_fourth_power_repr : ∀ {y z : complex_function_subalgebra K (a 1)}, y - μ * (1 + hom_200 K (a 1)) = μ * (π * z) →
      IntegralLieBracketBasis K (a 1) ((y : F) ^ 2 - (algebraMap K F v₁ * (1 + a 1)) ^ 2) (‖v₁‖ ^ 2) := fun {y z} e => by
    rw [← h_arg_14235, ← h_loc_9415, ← sum_compl_coordinates_pow_nonneg_1]
    exact presentation_of_height_lt ((congrArg o153732 (show y ^ 2 - (μ * (1 + hom_200 K (a 1))) ^ 2 = _ by
      linear_combination (y - μ * (1 + hom_200 K (a 1))) * e)).trans_lt
      (product_lt_square (exi_119 e) (mul_le_left_1 μ (π * z + 2 * (1 + hom_200 K (a 1))))))
  obtain ⟨f1, f2, ⟨k, k', ⟨k₀, prime_bound_of_valuation_reduction⟩, ⟨k₁, h_loc_20738⟩, map_ring_bifiltration_exp_mul_exp⟩, ⟨i, ⟨i₀, embed_doubled_index⟩, lie_bracket_matrix_intertwine⟩, l, l', ⟨l₀, el⟩, ⟨l₁, exists_compatible_ring_lift⟩, bracket_eq_zero_of_fixed, bracket_map_of_fixed_vector, trace_matrix_mul_vec_eq_zero⟩ :=
    M.fin fun k k' m ⟨k₀, prime_bound_of_valuation_reduction⟩ ⟨k₁, h_loc_20738⟩ cm m0 a1 a2 => by
      obtain ⟨m₀, -, nm⟩ := cm.val
      have p1 := norm_pos_of_ne_zero_1 N.mu_ne_zero
      obtain ⟨c, hc⟩ := hSp K F D a la h2 hR v₁ 0 k₀ k₁ (o153732 (μ * m)) (norm_pos_of_ne_zero_1 (mul_ne_zero N.mu_ne_zero m0)) h3 (by simp)
        (by rw [map_zero, zero_mul, add_zero, s1]; exact exists_affine_fourth_power_repr l1)
        (by rw [map_zero, zero_mul, zero_mul, add_zero, s2]; exact exists_affine_fourth_power_repr exists_square_decomposition_of_quartic)
        (by rw [← h12, ← prime_bound_of_valuation_reduction, ← hx]; exact le_of_value_le a1) (by rw [← hz', ← h_loc_20738, ← hz]; exact le_of_value_le a2)
        (norm_pos_iff.1 (p1.trans_eq h_arg_14235))
      rw [period_growth.sum_compl_coordinates_mul_nonneg_1, ← h_arg_14235, mul_div_cancel_left₀ _ p1.ne', nm, ← hp, ← hx, ← hz] at hc
      have evr_100 := hc.exists_fixed_tripotent_of_idempotent.trans nm.ge
      have blm_100 := exists_subst_hom_preserving_constant (exists_compatible_coordinate_lift C.p) (evr_100.trans (exists_compatible_coordinate_lift m))
      have def_100 : exists_fixed_tripotent_of_idempotent K (a 1) ((C.x : F) * C.z) = 1 := ((congrArg o153732 (mul_one (C.x * C.z)).symm).trans (C.completion_limit_of_lie_relations fun R v => by
        rw [map_mul, M.reindex_sum_matrix, M.sum_mul_vec_smul, mul_one]; exact GradedFractionGenerators.frame_coeff_ne_zero_of_not_translated (R.residue_difference_mem v))).trans operator_one
      rw [sub_sub_cancel, mul_assoc, action_equivariant_and_weight_invariant, def_100, mul_one] at blm_100
      exact ⟨dot_product_ad_eq c blm_100, period_growth_of_norm_le_one _ _, evr_100⟩
  rw [sum_compl_coordinates_pow_nonneg_1] at f1 map_ring_bifiltration_exp_mul_exp lie_bracket_matrix_intertwine trace_matrix_mul_vec_eq_zero
  rw [valuation_polynomial_estimate_of_field_hypotheses (exists_finite_order_perturbation _) f1 (7 / 4) 28 (by norm_num)] at map_ring_bifiltration_exp_mul_exp
  rw [valuation_polynomial_estimate_of_field_hypotheses (exists_finite_order_perturbation _) f1 (3 / 2) 24 (by norm_num)] at lie_bracket_matrix_intertwine
  rw [valuation_polynomial_estimate_of_field_hypotheses (exists_finite_order_perturbation _) f1 (1 / 2) 8 (by norm_num)] at trace_matrix_mul_vec_eq_zero
  have two : ((2 : complex_function_subalgebra K (a 1)) : F) = 2 := map_ofNat (complex_function_subalgebra K (a 1)).subtype 2
  refine ⟨⟨⟨v₁, ?_, ?_, ?_⟩, ⟨_, h7⟩, ⟨k₀, k₁, ?_⟩, i₀, ?_⟩, l₀, l₁, ?_, ?_, ?_⟩
  · rw [← map_of_real_one_add_ad (t := a 1), map_sub, map_pow, map_ofNat, ← h_loc_9415, ← two]; exact f2
  · rw [s1, ← h_arg_14235, ← h_loc_9415]; exact presentation_of_height_lt (exi_119 l1)
  · rw [s2, ← h_arg_14235, ← h_loc_9415]; exact presentation_of_height_lt (exi_119 exists_square_decomposition_of_quartic)
  · rw [← hz, ← prime_bound_of_valuation_reduction, ← h_loc_20738]; exact le_of_value_le map_ring_bifiltration_exp_mul_exp
  · rw [← hp, ← hx, ← hz, ← embed_doubled_index]; exact le_of_value_le lie_bracket_matrix_intertwine
  · rw [← map_of_real_one_add_ad (t := a 1), map_sub, map_one, ← el]; exact bracket_eq_zero_of_fixed
  · rw [← map_of_real_one_add_ad (t := a 1), map_sub, map_pow, map_ofNat, ← exists_compatible_ring_lift, ← two]; exact bracket_map_of_fixed_vector
  · rw [← hx, ← hz, ← el, ← exists_compatible_ring_lift]; exact le_of_value_le trace_matrix_mul_vec_eq_zero

end w_arith.ValueGroupArithmetic
