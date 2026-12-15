import P.CoeIntegralScalar_M21207

noncomputable section
namespace w_arith.ValueGroupArithmetic.BlockMatrixModel
open Classical w_arith.PolyValuations w_arith.BaseValGeom
variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [AttainedValuationBound K t]
local notation "A" => complex_function_subalgebra K t
local notation "T" => hom_200 K t

theorem block_matrix_norm_estimate (C : BlockMatrixModel K t) {ev period_pairing_sequence transfer_of_algebraic_independent_images h_loc_11404 : A} (commuting_span_involution_bound : PeriodGrowthBounds ev) (exists_alg_equiv_of_fixed_values : PeriodGrowthBounds period_pairing_sequence) (arithmetic_analytic_parametrization_base_change : PeriodGrowthBounds transfer_of_algebraic_independent_images) (h_arg_6736 : PeriodGrowthBounds h_loc_11404) {m : ℝ}
    (v0 : ev ≠ 0) (hj : o153732 period_pairing_sequence ≤ o153732 ev) (hm : 0 ≤ m)
    (hA : o153732 ((C.z - 1) ^ 2 + period_pairing_sequence * (C.z - 1) - (ev * (1 + T)) ^ 2) < o153732 ev ^ 2)
    (hB : o153732 ((C.x - T) ^ 2 + period_pairing_sequence * (C.x - T) * T - (ev * (1 + T)) ^ 2) < o153732 ev ^ 2)
    (h12 : o153732 (T * C.x' - C.x * C.t' - transfer_of_algebraic_independent_images * C.x * T) ≤ m)
    (neg_three_quarters_lt_im : o153732 (C.z' - h_loc_11404 * C.z) ≤ m) :
    ∃ γ, PeriodGrowthBounds γ ∧ o153732 (C.p - (γ + transfer_of_algebraic_independent_images - h_loc_11404) * C.x * C.z) ≤ m / o153732 ev := by
  have vp : 0 < o153732 ev := norm_pos_of_ne_zero_1 v0
  have hT : ∀ (R : CompatibleValuationFamily K t) v, R.ρ v T ≠ 0 := fun R v e => R.residue_difference_mem v (by rw [e]; exact (R.G v).C.zero_mem)
  have exists_norm_reduction : o153732 ((ev * (1 + T)) ^ 2) ≤ o153732 ev ^ 2 := by
    rw [sum_compl_coordinates_pow_nonneg_1]; exact pow_le_pow_left₀ (exists_finite_order_perturbation _) (mul_le_left_1 _ _) 2
  have exists_uniform_factorial_threshold := C.exists_uniform_factorial_threshold
  have exists_factorial_unit_threshold_of_std := C.exists_factorial_unit_threshold_of_std
  have integral_and_residue_independent : configuration_permutation_subgroup 1 (C.z - 1) := by gg
  have gs' : configuration_permutation_subgroup 1 (C.x - T) := by gg
  obtain ⟨S, logarithmic_error_bound_1, -, image_mem_span⟩ := commuting_span_involution_bound.galois_prime_set_estimate (norm_le_of_quadratic_error hj exists_norm_reduction hA (exists_finite_order_perturbation _))
  obtain ⟨S', h_loc_13389, -, h_arg_7469⟩ := commuting_span_involution_bound.galois_prime_set_estimate (norm_le_of_quadratic_error (f := C.x - T) (c := period_pairing_sequence * T) (w := (ev * (1 + T)) ^ 2)
    ((mul_le_left_1 _ _).trans hj) exists_norm_reduction ((congrArg o153732 (by ring)).trans_lt hB) (exists_finite_order_perturbation _))
  obtain ⟨J, h_loc_17283, relation_idempotent_presentation, -⟩ := commuting_span_involution_bound.galois_prime_set_estimate hj
  have relation_idempotent_presentation := relation_idempotent_presentation exists_alg_equiv_of_fixed_values
  have h_loc_3879 := image_mem_span 1 integral_and_residue_independent
  have h_loc_3694 := h_arg_7469 1 gs'
  have c1 : o153732 (S ^ 2 + J * S - (1 + T) ^ 2) < 1 := (commuting_span_involution_bound.pow 2).lt_one_of_mul_lt_1 (by
    rw [sum_compl_coordinates_pow_nonneg_1]; refine (congrArg o153732 ?_).trans_lt hA; rw [logarithmic_error_bound_1, h_loc_17283]; ring)
  have c2 : o153732 (S' ^ 2 + J * S' * T - (1 + T) ^ 2) < 1 := (commuting_span_involution_bound.pow 2).lt_one_of_mul_lt_1 (by
    rw [sum_compl_coordinates_pow_nonneg_1]; refine (congrArg o153732 ?_).trans_lt hB; rw [h_loc_13389, h_loc_17283]; ring)
  have gt' := C.gt'
  obtain ⟨γ, h_loc_7326, -, h_loc_20420⟩ := C.uniformizer_remainder_bound (k := 2) (f := T) (g := C.t') (configuration_permutation_subgroup.mono configuration_permutation_subgroup.hom_200 (by norm_num)) hT gt'
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = C.t' - γ * T := ⟨_, rfl⟩
  have coordinate_valuation : configuration_permutation_subgroup 2 Q := by rw [hQ]; gg
  have h_loc_19458 : T * (C.x' - (γ + transfer_of_algebraic_independent_images) * C.x - Q) = (C.x - T) * Q + (T * C.x' - C.x * C.t' - transfer_of_algebraic_independent_images * C.x * T) := by
    linear_combination (-C.x) * hQ
  have h_loc_17204 : (C.z * C.t' - T * C.z') - (γ - h_loc_11404) * T * C.z - Q = (C.z - 1) * Q - T * (C.z' - h_loc_11404 * C.z) := by
    linear_combination (-C.z) * hQ
  have hN : o153732 Q * o153732 ev ≤ m := by
    by_contra hN
    push_neg at hN
    obtain ⟨c0, h_loc_8113, h_arg_837⟩ := exists_bounded_representative_1 Q
    have entry_condition : 0 < o153732 Q := by nlinarith [exists_finite_order_perturbation Q]
    have h_le_1706 : c0 ≠ 0 := fiber_operator_ne_zero (by rw [h_arg_837]; exact entry_condition)
    obtain ⟨q, tan_101, -, inv_height_bound_iff_mul_mem⟩ := h_loc_8113.galois_prime_set_estimate h_arg_837.ge
    have h_loc_8351 := inv_height_bound_iff_mul_mem 2 coordinate_valuation
    have quadratic_forms_eq_sum_embeddings : o153732 q = 1 := by
      have h := h_loc_8113.sum_compl_coordinates_mul_nonneg_1 q
      rw [← tan_101, h_arg_837] at h
      exact mul_left_cancel₀ entry_condition.ne' (h.symm.trans (mul_one _).symm)
    have period_growth_1 : PeriodGrowthBounds (c0 * ev) := h_loc_8113.mul commuting_span_involution_bound
    have h_loc_3691 : o153732 (c0 * ev) = o153732 Q * o153732 ev := by rw [h_loc_8113.sum_compl_coordinates_mul_nonneg_1, h_arg_837]
    have h_le_2459 : m < o153732 (c0 * ev) := by rw [h_loc_3691]; exact hN
    have determinant_symmetry := C.determinant_symmetry
    have h_loc_12546 : configuration_permutation_subgroup 2 ((C.z * C.t' - T * C.z') - (γ - h_loc_11404) * T * C.z - Q) := by gg
    have h_le_7248 : o153732 ((C.z * C.t' - T * C.z') - (γ - h_loc_11404) * T * C.z - Q) ≤ o153732 (c0 * ev) := by
      rw [h_loc_17204, logarithmic_error_bound_1, tan_101]
      exact sub_le_of_le ((congrArg o153732 (by ring : ev * S * (c0 * q) = (c0 * ev) * (S * q))).trans_le (mul_le_left_1 _ _))
        ((mul_measure_le_right _ _).trans (neg_three_quarters_lt_im.trans h_le_2459.le))
    obtain ⟨e', ee', -, ge'⟩ := period_growth_1.galois_prime_set_estimate h_le_7248
    have h_loc_10839 := ge' 2 h_loc_12546
    have r1 : o153732 (e' - S * q) < 1 := period_growth_1.lt_one_of_mul_lt_1 ((congrArg o153732 (show (c0 * ev) * (e' - S * q) =
        -(T * (C.z' - h_loc_11404 * C.z)) by linear_combination h_loc_17204 - ee' + Q * logarithmic_error_bound_1 + ev * S * tan_101)).trans_lt
      (by rw [operator_neg]; exact ((mul_measure_le_right _ _).trans neg_three_quarters_lt_im).trans_lt h_le_2459))
    have configuration_subgroup := C.configuration_subgroup
    have pow_mul_pow_mem : configuration_permutation_subgroup 2 (C.x' - (γ + transfer_of_algebraic_independent_images) * C.x - Q) := by gg
    have relation_factorial_bound : o153732 (C.x' - (γ + transfer_of_algebraic_independent_images) * C.x - Q) ≤ o153732 (c0 * ev) := by
      rw [← C.completion_limit_of_lie_relations hT, h_loc_19458, h_loc_13389, tan_101]
      exact prime_linear_presentation_add ((congrArg o153732 (by ring : ev * S' * (c0 * q) = (c0 * ev) * (S' * q))).trans_le (mul_le_left_1 _ _))
        (h12.trans h_le_2459.le)
    obtain ⟨e, eval_product_coeff_relation, -, ge⟩ := period_growth_1.galois_prime_set_estimate relation_factorial_bound
    have h_loc_16725 := ge 2 pow_mul_pow_mem
    have r2 : o153732 (T * e - S' * q) < 1 := period_growth_1.lt_one_of_mul_lt_1 ((congrArg o153732 (show (c0 * ev) * (T * e - S' * q) =
        T * C.x' - C.x * C.t' - transfer_of_algebraic_independent_images * C.x * T by linear_combination (-T) * eval_product_coeff_relation + h_loc_19458 + Q * h_loc_13389 + ev * S' * tan_101)).trans_lt
      (h12.trans_lt h_le_2459))
    obtain ⟨w, hw⟩ : ∃ w, w = e * (S' + J * T) + e' * (S + J) := ⟨_, rfl⟩
    have exists_simultaneous_valuation_decomposition : configuration_permutation_subgroup 3 w := by rw [hw]; gg
    obtain ⟨R, ⟨o, submodule_estimate_of_analytic_bounds, hq, h_le_4175, he, lie_bracket_eq_zero_of_ne, hS, hS'⟩⟩ := C.red [(2, q), (3, w), (2, e), (2, e'), (1, S), (1, S')]
      ⟨h_loc_8351, exists_simultaneous_valuation_decomposition, h_loc_16725, h_loc_10839, h_loc_3879, h_loc_3694⟩
    have hq : R.Num_100 2 fun x => R.ρ x q := hq
    have h_le_4175 : R.Num_100 3 fun x => R.ρ x w := h_le_4175
    have he : R.Num_100 2 fun x => R.ρ x e := he
    have lie_bracket_eq_zero_of_ne : R.Num_100 2 fun x => R.ρ x e' := lie_bracket_eq_zero_of_ne
    have hS : R.Num_100 1 fun x => R.ρ x S := hS
    have hS' : R.Num_100 1 fun x => R.ρ x S' := hS'
    have key : ∀ x, ∃ c ∈ (R.G x).C, R.ρ x q = c * R.T x ∧ R.ρ x e = c * R.ρ x S' := fun x => by
      have a1 := R.z r1 x
      have a2 := R.z r2 x
      have a3 := R.z c1 x
      have le_one_sub_inv_mul := R.z c2 x
      simp only [map_add, map_sub, map_mul, map_pow, map_one] at a1 a2 a3 le_one_sub_inv_mul
      exact GradedFractionGenerators.graded_quadratic_relations (R.residue_difference_mem x) (CompatibleValuationFamily.block_mem_lie_algebra_iff relation_idempotent_presentation x) (hS.1 x) (hS'.1 x) (hq.1 x) (he.1 x) (lie_bracket_eq_zero_of_ne.1 x)
        (sub_eq_zero.1 a1) (sub_eq_zero.1 a2) (sub_eq_zero.1 a3) (sub_eq_zero.1 le_one_sub_inv_mul)
    choose κ h_loc_3300 hκ using key
    have hwx : ∀ x, R.ρ x w = κ x * (1 + R.T x) ^ 3 := fun x => by
      have a1 := R.z r1 x
      have a3 := R.z c1 x
      have le_one_sub_inv_mul := R.z c2 x
      simp only [map_add, map_sub, map_mul, map_pow, map_one] at a1 a3 le_one_sub_inv_mul
      rw [hw]
      simp only [map_add, map_mul]
      linear_combination (R.ρ x S' + R.ρ x J * R.T x) * (hκ x).2 + (R.ρ x S + R.ρ x J) * a1 +
        R.ρ x S * (R.ρ x S + R.ρ x J) * (hκ x).1 + κ x * le_one_sub_inv_mul + κ x * R.T x * a3
    obtain ⟨g, cg, hg⟩ := CompatibleValuationFamily.exists_period_growth_bound (j := 2) (k := 3) (y := fun x => R.T x) o submodule_estimate_of_analytic_bounds h_loc_3300 0 0
      (CompatibleValuationFamily.Num_100.up o submodule_estimate_of_analytic_bounds (by norm_num))
      (fun x d h => by
        refine le_antisymm ?_ ?_
        · have := ((R.G x).v d).map_sub (1 + R.T x) 1
          rw [add_sub_cancel_left, map_one] at this
          exact this.trans (max_le h.le le_rfl)
        · have := ((R.G x).v d).map_sub (1 + R.T x) (R.T x)
          rw [add_sub_cancel_right, map_one] at this
          exact (le_max_iff.1 this).resolve_left (not_le.2 h))
      (hq.congr fun x => by rw [(hκ x).1]; ring)
      (h_le_4175.congr fun x => by rw [hwx x]; ring)
    have map_zeta_ratio_inv_action : o153732 (q - g * T) < 1 := (R.ker _).2 fun x => by
      rw [map_sub, map_mul, (hκ x).1, ← hg x]; exact sub_self _
    exact (h_loc_20420 c0 q g h_loc_8113 h_le_1706 (by rw [← hQ, tan_101]) cg map_zeta_ratio_inv_action).ne quadratic_forms_eq_sum_embeddings
  have mm : m ≤ m / o153732 ev := by rw [le_div_iff₀ vp]; nlinarith [exists_compatible_coordinate_lift ev]
  have hQb : o153732 Q ≤ m / o153732 ev := by rw [le_div_iff₀ vp]; exact hN
  have h_loc_3752 : o153732 (C.x' - (γ + transfer_of_algebraic_independent_images) * C.x - Q) ≤ m / o153732 ev := by
    rw [← C.completion_limit_of_lie_relations hT, h_loc_19458, h_loc_13389]
    refine prime_linear_presentation_add ?_ (h12.trans mm)
    calc o153732 (ev * S' * Q) ≤ o153732 ev * o153732 Q := (sum_compl_coordinates_mul_nonneg_1 _ _).trans (mul_le_mul_of_nonneg_right (mul_le_left_1 _ _) (exists_finite_order_perturbation _))
      _ ≤ m := by rw [mul_comm]; exact hN
      _ ≤ m / o153732 ev := mm
  refine ⟨γ, h_loc_7326, ?_⟩
  have h_loc_9411 : C.p - (γ + transfer_of_algebraic_independent_images - h_loc_11404) * C.x * C.z =
      C.z * (Q + (C.x' - (γ + transfer_of_algebraic_independent_images) * C.x - Q)) - C.x * (C.z' - h_loc_11404 * C.z) := by
    rw [C.hp]; ring
  rw [h_loc_9411]
  exact sub_le_of_le ((mul_measure_le_right _ _).trans (prime_linear_presentation_add hQb h_loc_3752)) ((mul_measure_le_right _ _).trans (neg_three_quarters_lt_im.trans mm))

end w_arith.ValueGroupArithmetic.BlockMatrixModel
