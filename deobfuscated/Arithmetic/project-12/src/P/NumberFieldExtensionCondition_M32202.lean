import P.OneCondition_M76983
import P.PrimePowerModulusComparison_M37524

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

theorem number_field_extension_condition_150 : field_parameter_condition := by
  rintro - K F _ _ _ _ _ _ D a la h2 hR ⟨u, c, hu, u0, u1, c1, h_loc_22604⟩ ⟨d1, d2⟩
  haveI := hR.etale_solution_iff
  obtain ⟨C, hx, hz, -⟩ := hR.exists_block_matrix_of_scale_conditions h2
  have exists_uniform_factorial_threshold := C.exists_uniform_factorial_threshold
  have exists_factorial_unit_threshold_of_std := C.exists_factorial_unit_threshold_of_std
  obtain ⟨m, cm, hm⟩ := (PeriodGrowthBounds.linear_differential_operator_identity 2 : PeriodGrowthBounds (2 : complex_function_subalgebra K (a 1))).coordinate_derivative_of_simple_root four_pos
  have nm : arithmetic_function_family_of_intertwining (1 / 4) = o153732 m := (pow_left_inj₀ (arithmetic_family_pos _).le (exists_finite_order_perturbation _) four_ne_zero).1 (by
    rw [dyadic_scale_pow _ 4 1 (by norm_num), ← sum_compl_coordinates_pow_nonneg_1, hm, C.power_growth_estimate_of_le_pow, pow_one])
  obtain ⟨k, prime_bound_of_valuation_reduction, local_test_mul_left⟩ := cm.val
  rw [nm, local_test_mul_left, is_term_sum, ← hz] at d1
  rw [nm, local_test_mul_left, valuation_parameter_2, ← hx] at d2
  replace d1 : o153732 (C.z - 1) ≤ o153732 m := d1.exists_fixed_tripotent_of_idempotent.trans local_test_mul_left.ge
  replace d2 : o153732 (C.x - hom_200 K (a 1)) ≤ o153732 m := d2.exists_fixed_tripotent_of_idempotent.trans local_test_mul_left.ge
  obtain ⟨s, hs, -, integral_and_residue_independent⟩ := cm.galois_prime_set_estimate d1
  obtain ⟨r, hr, -, transfer_invariant_valuation_predicate⟩ := cm.galois_prime_set_estimate d2
  replace integral_and_residue_independent := integral_and_residue_independent 1 (by gg)
  replace transfer_invariant_valuation_predicate := transfer_invariant_valuation_predicate 1 (by gg)
  have N : NormalizedWeightCoordinates C m 1 s (r - s) :=
    ⟨cm, PeriodGrowthBounds.tendsto_of_flat_valuation_transfer, integral_and_residue_independent, by gg, by linear_combination hs, by linear_combination hr, by linear_combination -hm⟩
  have h1 := N.prime_power_modulus_comparison transfer_invariant_valuation_predicate
  have p0 : 0 < ‖k‖ := (norm_pos_of_ne_zero_1 N.mu_ne_zero).trans_eq local_test_mul_left
  have com_109 : algebraMap K F k ≠ 0 := (map_ne_zero _).2 (norm_pos_iff.1 p0)
  have unit_of_sub_mem_nonunits : ∀ x : K, u (algebraMap K F x) ≤ 1 := fun x => by simpa using IsFiniteOrbitCover.c (t := a 1) x u hu
  have e1 : a 0 - a 1 = algebraMap K F k * r := by rw [← hx, ← prime_bound_of_valuation_reduction]; exact congrArg Subtype.val hr
  have h3 : u (r - algebraMap K F (-c / k)) < 1 := by
    have := mul_lt_one_of_lt_of_le (u.map_sub_lt u0 u1) (unit_of_sub_mem_nonunits k⁻¹)
    rw [← map_mul] at this
    convert this using 2
    rw [map_div₀, map_neg, map_inv₀]
    field_simp
    linear_combination -e1
  have h4 : u ((r : F) ^ 2 + r * a 1 - algebraMap K F (-c / k * (-c / k + c))) < 1 := by
    have evr_100 : u (r : F) ≤ 1 := by simpa using u.map_add_le h3.le (unit_of_sub_mem_nonunits (-c / k))
    have blm_100 := mul_lt_one_of_lt_of_le h3 (u.map_add_le (u.map_add_le evr_100 (unit_of_sub_mem_nonunits (-c / k))) (unit_of_sub_mem_nonunits c))
    have def_100 := mul_lt_one_of_lt_of_le u1 evr_100
    rw [← map_mul] at blm_100 def_100
    convert u.map_add_lt blm_100 def_100 using 2
    rw [map_mul, map_add]; ring
  have g2 : configuration_permutation_subgroup 2 (r ^ 2 + r * hom_200 K (a 1)) := by gg
  have h5 := (C.spec.val 2 _ _ u c _ g2 (exists_finite_order_perturbation _) (le_of_value_le le_rfl) hu u1 h_loc_22604 h4).trans_lt h1
  have shifted_commutator_sandwich_eq_zero : ‖k‖ < 1 := lt_of_pow_lt_pow_left₀ 4 zero_le_one (by rw [← local_test_mul_left, ← sum_compl_coordinates_pow_nonneg_1, hm, C.power_growth_estimate_of_le_pow]; norm_num)
  have evr_100 : 1 ≤ ‖c / k‖ := by rw [norm_div, one_le_div p0, ← local_test_mul_left, ← nm]; exact c1
  have blm_100 : 1 ≤ ‖1 - k‖ := le_of_not_gt fun b => by
    have := IsUltrametricDist.norm_add_le_max (1 - k) k
    rw [sub_add_cancel, norm_one] at this
    exact this.not_gt (max_lt b shifted_commutator_sandwich_eq_zero)
  rw [show -c / k * (-c / k + c) = c / k * (c / k * (1 - k)) by
    have := norm_pos_iff.1 p0
    field_simp; ring, norm_mul, norm_mul] at h5
  exact h5.not_ge (one_le_mul_of_one_le_of_one_le evr_100 (one_le_mul_of_one_le_of_one_le evr_100 blm_100))

end w_arith.ValueGroupArithmetic
