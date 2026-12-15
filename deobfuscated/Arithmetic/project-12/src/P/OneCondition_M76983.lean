import P.GradedOperatorExpansion_M88889
import P.TendstoOfFlatValuationTransfer_M54879

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

theorem PeriodGrowthBounds.val {K F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [AttainedValuationBound K t] {c : complex_function_subalgebra K t} (h : PeriodGrowthBounds c) :
    ∃ k : K, (c : F) = algebraMap K F k ∧ o153732 c = ‖k‖ := by
  obtain ⟨k, e⟩ := h
  exact ⟨k, e, by rw [o153732, e, map_of_real_one_add_ad]⟩

theorem one_condition : One := by
  intro K F _ _ _ _ _ _ D a la h2 hR hG hD
  haveI := hR.etale_solution_iff
  obtain ⟨C, hx, hz, -⟩ := hR.exists_block_matrix_of_scale_conditions h2
  have s1 : is_term_sum a = (C.z - 1 : complex_function_subalgebra K (a 1)) := by rw [is_term_sum, ← hz]; rfl
  have s2 : valuation_parameter_2 a = (C.x - hom_200 K (a 1) : complex_function_subalgebra K (a 1)) := by rw [valuation_parameter_2, ← hx]; rfl
  obtain ⟨μ, period_growth, hμ⟩ := sum_compl_max_nonneg (C.z - 1) (C.x - hom_200 K (a 1))
  have m1 := (le_max_left _ _).trans hμ.ge
  have dot_product_singleton_words := (le_max_right _ _).trans hμ.ge
  have ad_cube_apply_eq_ad_apply : o153732 (2 : complex_function_subalgebra K (a 1)) < o153732 (μ ^ 4) := by
    rw [C.power_growth_estimate_of_le_pow, sum_compl_coordinates_pow_nonneg_1, ← pow_one (1 / 2 : ℝ), ← dyadic_scale_pow (1 / 4) 4 1 (by norm_num)]
    refine pow_lt_pow_left₀ (lt_of_not_ge fun b => hD ⟨?_, ?_⟩) (arithmetic_family_pos _).le four_ne_zero
    · rw [s1]; exact le_of_value_le (m1.trans b)
    · rw [s2]; exact le_of_value_le (dot_product_singleton_words.trans b)
  obtain ⟨φ, b, δ, N⟩ := C.sum_sq_norm_inner_matrix_mul_vec_eq period_growth ad_cube_apply_eq_ad_apply.le m1 dot_product_singleton_words
  have period_growth_bounds := N.period_growth_bounds
  have hφ : o153732 φ < 1 := by
    have := (period_growth.pow 4).lt_one_of_mul_lt_1 ((congrArg o153732 N.two.symm).trans_lt ad_cube_apply_eq_ad_apply)
    rw [sum_compl_coordinates_pow_nonneg_1] at this
    exact lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rwa [one_pow])
  have map_zeta_ratio_inv_action : C.z - 1 = μ * b := by linear_combination N.hz
  have determinant_product_equations_of_fintype : C.x - hom_200 K (a 1) = μ * (b + φ * δ) := by linear_combination N.hx
  rw [map_zeta_ratio_inv_action] at s1 hμ
  rw [determinant_product_equations_of_fintype] at s2 hμ
  obtain ⟨n, cn, hσ, hn⟩ : ∃ n, PeriodGrowthBounds n ∧ o153732 (μ * b - n * (1 + hom_200 K (a 1))) < 1 ∧
      (n = 0 ∧ o153732 μ < 1 ∨ o153732 n = 1 ∧ o153732 (1 + n) = 1) := by
    rcases hG with ⟨v, v1, v2, v3, -⟩ | ⟨d1, d2⟩
    · rw [v1, s1] at v3
      refine ⟨dot_product_ad_eq v v1.le, period_growth_of_norm_le_one _ _, v3.exists_fixed_tripotent_of_idempotent h2 one_pos, Or.inr ⟨(norm_lift_eq _ _).trans v1, ?_⟩⟩
      have e : o153732 (dot_product_ad_eq v v1.le - 1 : complex_function_subalgebra K (a 1)) = 1 := by
        rw [← map_of_real_one_add_ad (t := a 1), map_sub, map_one] at v2; exact v2
      refine (value_eq_of_sub_lt ?_).trans e
      rw [e, show 1 + dot_product_ad_eq v v1.le - (dot_product_ad_eq v v1.le - 1) = (2 : complex_function_subalgebra K (a 1)) by ring, C.power_growth_estimate_of_le_pow]; norm_num
    · rw [s1] at d1
      rw [s2] at d2
      refine ⟨0, PeriodGrowthBounds.exists_bounded_local_ideal_expansion, ?_, Or.inl ⟨rfl, hμ.trans_lt (max_lt (d1.exists_fixed_tripotent_of_idempotent h2 one_pos) (d2.exists_fixed_tripotent_of_idempotent h2 one_pos))⟩⟩
      rw [zero_mul, sub_zero]; exact d1.exists_fixed_tripotent_of_idempotent h2 one_pos
  obtain ⟨hm, v, c, g, s, commuting_span_involution_bound, cc, cg, integral_field_realization_norm_of_coords, antilinear_part_eq, hs⟩ := N.tendsto_of_flat_valuation_transfer hφ (fun h => (max_lt (period_growth.weight_lt_of_boundary_bound N.mu_ne_zero h)
    (period_growth.weight_lt_of_boundary_bound N.mu_ne_zero (size_add_lt_of_lt h ((mul_le_left_1 _ _).trans_lt hφ)))).ne hμ.symm) cn hσ hn
  obtain ⟨j, exists_alg_equiv_of_fixed_values, period_pairing_sequence⟩ := (show PeriodGrowthBounds ((v - φ * (c + g)) * (1 + μ * (v - φ * g))) by cn).coordinate_derivative_of_simple_root two_pos
  have hj : o153732 (j ^ 2 - v) < 1 := (congrArg o153732 (by rw [period_pairing_sequence]; ring)).trans_lt
    (sub_lt_of_lt ((mul_le_left_1 μ ((v - φ * (c + g)) * (v - φ * g))).trans_lt hm) ((mul_le_left_1 φ (c + g)).trans_lt hφ))
  have off_diagonal_entry_eq_zero : o153732 j = 1 := by
    have := (value_eq_of_sub_lt (hj.trans_eq integral_field_realization_norm_of_coords.symm)).trans integral_field_realization_norm_of_coords
    rw [sum_compl_coordinates_pow_nonneg_1] at this
    exact (pow_eq_one_iff_of_nonneg (exists_finite_order_perturbation _) two_ne_zero).1 this
  obtain ⟨i, embed_doubled_index, -⟩ := exists_alg_equiv_of_fixed_values.galois_prime_set_estimate (g := 1) (operator_one.trans off_diagonal_entry_eq_zero.symm).le
  have nhds_within_eq_of_generation_bounds : o153732 (v - φ * (c + g)) = 1 := (value_eq_of_sub_lt (by
    rw [integral_field_realization_norm_of_coords, sub_sub_cancel_left, operator_neg]; exact (mul_le_left_1 _ _).trans_lt hφ)).trans integral_field_realization_norm_of_coords
  have n1 : o153732 (μ * (v - φ * (c + g))) = o153732 μ := by rw [period_growth.sum_compl_coordinates_mul_nonneg_1, nhds_within_eq_of_generation_bounds, mul_one]
  have power_growth_estimate_of_le_pow : o153732 (μ * φ * j) = o153732 (μ * φ) := by rw [(period_growth.mul period_growth_bounds).sum_compl_coordinates_mul_nonneg_1, off_diagonal_entry_eq_zero, mul_one]
  obtain ⟨α, a1, a2⟩ := (show PeriodGrowthBounds (μ * φ ^ 2) by cn).val
  obtain ⟨v₁, evr_100, blm_100⟩ := (show PeriodGrowthBounds (μ * (v - φ * (c + g))) by cn).val
  obtain ⟨v₂, c1, -⟩ := (show PeriodGrowthBounds (μ * (v - φ * g)) by cn).val
  obtain ⟨ρ, d1, d2⟩ := (show PeriodGrowthBounds (μ * φ * j) by cn).val
  have inj := (algebraMap K F).injective
  refine ⟨α, v₁, v₂, ρ, (i * s : complex_function_subalgebra K (a 1)), inj ?_, ?_, ?_, ?_, inj ?_, ?_, presentation_of_height_lt ?_, le_of_value_le ?_⟩
  · rw [map_pow, map_ofNat, ← a1]
    exact (congrArg Subtype.val (show (μ * φ ^ 2) ^ 4 = 2 by linear_combination -N.two)).trans
      (map_ofNat (complex_function_subalgebra K (a 1)).subtype 2)
  · rw [← a2, ← blm_100, n1]; exact period_growth.weight_lt_of_boundary_bound N.mu_ne_zero ((congrArg o153732 (pow_two φ)).trans_lt ((mul_le_left_1 _ _).trans_lt hφ))
  · rw [← blm_100, n1]; exact hm
  · rw [← d2, power_growth_estimate_of_le_pow, ← map_of_real_one_add_ad (t := a 1), map_sub, ← evr_100, ← c1]
    exact (congrArg o153732 (show μ * (v - φ * (c + g)) - μ * (v - φ * g) = μ * φ * -c by ring)).trans_le (mul_le_left_1 _ _)
  · rw [map_pow, map_mul, map_mul, map_add, map_one, ← a1, ← evr_100, ← c1, ← d1]
    exact congrArg Subtype.val (show (μ * φ * j) ^ 2 = μ * φ ^ 2 * (μ * (v - φ * (c + g))) * (1 + μ * (v - φ * g)) by
      linear_combination μ ^ 2 * φ ^ 2 * period_pairing_sequence)
  · rw [s1, ← evr_100, ← c1, ← d1]
    exact congrArg Subtype.val (show μ * b = μ * (v - φ * (c + g)) * hom_200 K (a 1) + μ * (v - φ * g) + μ * φ * j * (i * s) by
      linear_combination μ * antilinear_part_eq + μ * φ * s * embed_doubled_index)
  · exact (congrArg o153732 (show (i * s) ^ 2 - hom_200 K (a 1) = i ^ 2 * (s ^ 2 - v * hom_200 K (a 1) - (j ^ 2 - v) * hom_200 K (a 1)) by
      linear_combination -(1 + j * i) * hom_200 K (a 1) * embed_doubled_index)).trans_lt
      ((mul_measure_le_right _ _).trans_lt (sub_lt_of_lt hs ((mul_le_left_1 _ _).trans_lt hj)))
  · rw [s1, s2, ← d2, power_growth_estimate_of_le_pow]
    exact (congrArg o153732 (show μ * (b + φ * δ) - μ * b = μ * φ * δ by ring)).trans_le (mul_le_left_1 _ _)

end w_arith.ValueGroupArithmetic
