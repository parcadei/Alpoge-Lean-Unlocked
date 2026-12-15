import P.SymmetricShearConjugation_M57971

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

def block_sum_equiv {B : Type} [CommRing B] (al Q w u : B) : B :=
  Q ^ 4 + 4 * al * w * Q ^ 3 + (6 * al ^ 2 * w ^ 2 - 4 * u ^ 2) * Q ^ 2 + (4 * al ^ 3 * w ^ 3 - 8 * al * w * u ^ 2) * Q

theorem quadratic_product_identity {B : Type} [CommRing B] (x t z map_zeta_ratio_inv_action determinant_product_equations_of_fintype al : B) (eq : x ^ 8 + 1 = t ^ 8 + z ^ 8) (h1 : map_zeta_ratio_inv_action ^ 8 = -1)
    (h2 : determinant_product_equations_of_fintype ^ 8 = -1) (ha : al ^ 4 = 2) :
    block_sum_equiv al (x ^ 2 + (map_zeta_ratio_inv_action * t) ^ 2 - al * (z * determinant_product_equations_of_fintype)) (z * determinant_product_equations_of_fintype) (x * (map_zeta_ratio_inv_action * t)) =
      block_sum_equiv al (z ^ 2 + determinant_product_equations_of_fintype ^ 2 - al * (x * (map_zeta_ratio_inv_action * t))) (x * (map_zeta_ratio_inv_action * t)) (z * determinant_product_equations_of_fintype) := by
  unfold block_sum_equiv
  linear_combination eq + t ^ 8 * h1 - h2 - ((z * determinant_product_equations_of_fintype) ^ 4 - (x * (map_zeta_ratio_inv_action * t)) ^ 4) * ha

theorem quadratic_relation_norm_bound {F : Type} [Field F] (a : Fin 4 → F) (h3 : a 3 = 1) (map_zeta_ratio_inv_action determinant_product_equations_of_fintype al : F) (h1 : map_zeta_ratio_inv_action ^ 8 = -1)
    (h2 : determinant_product_equations_of_fintype ^ 8 = -1) (ha : al ^ 4 = 2) (bracket_quadratic_form_le : a 0 ^ 2 + (map_zeta_ratio_inv_action * a 1) ^ 2 - al * (a 2 * determinant_product_equations_of_fintype) = 0)
    (definable_formula_exists_arrays : a 2 ^ 2 + determinant_product_equations_of_fintype ^ 2 - al * (a 0 * (map_zeta_ratio_inv_action * a 1)) = 0) : field_tower_principle_1 (valuation_monomial_lt_comparison a) := by
  refine ⟨1, al, a 0, map_zeta_ratio_inv_action * a 1, a 2, determinant_product_equations_of_fintype, ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [valuation_monomial_lt_comparison]
  · simp [valuation_monomial_lt_comparison, mul_pow, h1]
  · simp [valuation_monomial_lt_comparison]
  · simp [valuation_monomial_lt_comparison, h2, h3]
  · linear_combination bracket_quadratic_form_le
  · linear_combination definable_formula_exists_arrays

section
variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [AttainedValuationBound K t]
local notation "A" => complex_function_subalgebra K t
local notation "T" => hom_200 K t

theorem eighth_root_value_eq_one {z : A} (hz : z ^ 8 = -1) : o153732 z = 1 := by
  have := congrArg o153732 hz
  rw [sum_compl_coordinates_pow_nonneg_1, operator_neg, operator_one] at this
  exact (pow_eq_one_iff_of_nonneg (exists_finite_order_perturbation z) (by norm_num)).1 this

theorem fourth_root_value_bounds (C : BlockMatrixModel K t) {al : A} (ha : al ^ 4 = 2) : o153732 al ^ 4 = 1 / 2 ∧ 0 < o153732 al ∧ 1 / 2 < o153732 al ^ 2 := by
  have determinant_product_equations_of_pos : o153732 al ^ 4 = 1 / 2 := by rw [← sum_compl_coordinates_pow_nonneg_1, ha, C.power_growth_estimate_of_le_pow]
  have s0 : 0 < o153732 al := by
    rcases (exists_finite_order_perturbation al).lt_or_eq with h | h
    · exact h
    · rw [← h] at determinant_product_equations_of_pos; norm_num at determinant_product_equations_of_pos
  have s1 := exists_compatible_coordinate_lift al
  refine ⟨determinant_product_equations_of_pos, s0, ?_⟩
  by_contra h
  push_neg at h
  nlinarith [sq_nonneg (o153732 al), mul_nonneg (sq_nonneg (o153732 al)) (sub_nonneg.2 h)]

theorem coordinate_values_1 (C : BlockMatrixModel K t) (hx : o153732 (C.x - T) < 1) (hz : o153732 (C.z - 1) < 1) (R : CompatibleValuationFamily K t) (v : R.V) :
    R.ρ v C.x = R.T v ∧ R.ρ v C.z = 1 := by
  have a := R.z hx v
  have b := R.z hz v
  rw [map_sub] at a
  rw [map_sub, map_one] at b
  exact ⟨sub_eq_zero.1 a, sub_eq_zero.1 b⟩

theorem descent_of_adjoin_eq_top (C : BlockMatrixModel K t) {map_zeta_ratio_inv_action determinant_product_equations_of_fintype al has_maximal_galois_displacement weighted_value_condition : A} (c1 : PeriodGrowthBounds map_zeta_ratio_inv_action) (c2 : PeriodGrowthBounds determinant_product_equations_of_fintype) (coeff_add_2 : PeriodGrowthBounds al)
    (h1 : map_zeta_ratio_inv_action ^ 8 = -1) (h2 : determinant_product_equations_of_fintype ^ 8 = -1) (ha : al ^ 4 = 2) (hx : o153732 (C.x - T) < 1) (hz : o153732 (C.z - 1) < 1)
    (e1 : has_maximal_galois_displacement = C.x ^ 2 + (map_zeta_ratio_inv_action * T) ^ 2 - al * (C.z * determinant_product_equations_of_fintype)) (e2 : weighted_value_condition = C.z ^ 2 + determinant_product_equations_of_fintype ^ 2 - al * (C.x * (map_zeta_ratio_inv_action * T)))
    (evr_100 : o153732 has_maximal_galois_displacement < o153732 (2 * al)) (blm_100 : o153732 weighted_value_condition < o153732 (2 * al)) : has_maximal_galois_displacement = 0 ∧ weighted_value_condition = 0 := by
  have exists_uniform_factorial_threshold := C.exists_uniform_factorial_threshold
  have exists_factorial_unit_threshold_of_std := C.exists_factorial_unit_threshold_of_std
  have g1 : configuration_permutation_subgroup 2 has_maximal_galois_displacement := by rw [e1]; gg
  have g2 : configuration_permutation_subgroup 2 weighted_value_condition := by rw [e2]; gg
  have e := quadratic_product_identity C.x T C.z map_zeta_ratio_inv_action determinant_product_equations_of_fintype al C.eq h1 h2 ha
  rw [← e1, ← e2] at e
  obtain ⟨determinant_product_equations_of_pos, s0, det_eq_weight_two_minor⟩ := fourth_root_value_bounds C ha
  have continuity_condition_1 : o153732 (2 * al) = o153732 al / 2 := by rw [(PeriodGrowthBounds.linear_differential_operator_identity 2).sum_compl_coordinates_mul_nonneg_1, C.power_growth_estimate_of_le_pow]; ring
  by_contra eva_108
  obtain ⟨π, period_growth_1, hπ⟩ := sum_compl_max_nonneg has_maximal_galois_displacement weighted_value_condition
  have hp : 0 < o153732 π := by
    rw [hπ]
    by_cases bracket_quadratic_form_le : has_maximal_galois_displacement = 0
    · exact (norm_pos_of_ne_zero_1 fun definable_formula_exists_arrays => eva_108 ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩).trans_le (le_max_right _ _)
    · exact (norm_pos_of_ne_zero_1 bracket_quadratic_form_le).trans_le (le_max_left _ _)
  have h_loc_21154 : π ≠ 0 := fiber_operator_ne_zero hp
  have hm : o153732 π < o153732 al / 2 := by rw [hπ, ← continuity_condition_1]; exact max_lt evr_100 blm_100
  obtain ⟨bracket_quadratic_form_le, valuation_aeval_eq_one_map, -, h_arg_7582⟩ := period_growth_1.galois_prime_set_estimate ((le_max_left _ _).trans_eq hπ.symm : o153732 has_maximal_galois_displacement ≤ o153732 π)
  obtain ⟨definable_formula_exists_arrays, scaled_matrix_intertwining, -, h_loc_8351⟩ := period_growth_1.galois_prime_set_estimate ((le_max_right _ _).trans_eq hπ.symm : o153732 weighted_value_condition ≤ o153732 π)
  have key : (2 ^ 2 * al ^ 3 * π) * ((C.z * determinant_product_equations_of_fintype) ^ 3 * bracket_quadratic_form_le - (C.x * (map_zeta_ratio_inv_action * T)) ^ 3 * definable_formula_exists_arrays) =
      -((2 ^ 3 * al * π) * ((C.x * (map_zeta_ratio_inv_action * T)) * (C.z * determinant_product_equations_of_fintype) ^ 2 * definable_formula_exists_arrays - (C.z * determinant_product_equations_of_fintype) * (C.x * (map_zeta_ratio_inv_action * T)) ^ 2 * bracket_quadratic_form_le) +
        (2 * al ^ 2 * π ^ 2) * (3 * ((C.z * determinant_product_equations_of_fintype) ^ 2 * bracket_quadratic_form_le ^ 2 - (C.x * (map_zeta_ratio_inv_action * T)) ^ 2 * definable_formula_exists_arrays ^ 2)) +
        (2 ^ 2 * π ^ 2) * ((C.z * determinant_product_equations_of_fintype) ^ 2 * definable_formula_exists_arrays ^ 2 - (C.x * (map_zeta_ratio_inv_action * T)) ^ 2 * bracket_quadratic_form_le ^ 2) +
        (2 ^ 2 * al * π ^ 3) * ((C.z * determinant_product_equations_of_fintype) * bracket_quadratic_form_le ^ 3 - (C.x * (map_zeta_ratio_inv_action * T)) * definable_formula_exists_arrays ^ 3) +
        π ^ 4 * (bracket_quadratic_form_le ^ 4 - definable_formula_exists_arrays ^ 4)) := by
    rw [valuation_aeval_eq_one_map, scaled_matrix_intertwining] at e
    unfold block_sum_equiv at e
    linear_combination e
  have hlo_110 : PeriodGrowthBounds (2 ^ 2 * al ^ 3 * π) := (((PeriodGrowthBounds.linear_differential_operator_identity 2).pow 2).mul (coeff_add_2.pow 3)).mul period_growth_1
  have integer_ring_criterion_of_saturation : o153732 (2 ^ 2 * al ^ 3 * π) = o153732 al ^ 3 * o153732 π / 4 := by
    rw [(((PeriodGrowthBounds.linear_differential_operator_identity 2).pow 2).mul (coeff_add_2.pow 3)).sum_compl_coordinates_mul_nonneg_1, ((PeriodGrowthBounds.linear_differential_operator_identity 2).pow 2).sum_compl_coordinates_mul_nonneg_1, sum_compl_coordinates_pow_nonneg_1, sum_compl_coordinates_pow_nonneg_1, C.power_growth_estimate_of_le_pow]; ring
  have t1 : ∀ g, o153732 ((2 ^ 3 * al * π) * g) < o153732 al ^ 3 * o153732 π / 4 := fun g => by
    refine (mul_le_left_1 _ _).trans_lt ?_
    rw [(((PeriodGrowthBounds.linear_differential_operator_identity 2).pow 3).mul coeff_add_2).sum_compl_coordinates_mul_nonneg_1, ((PeriodGrowthBounds.linear_differential_operator_identity 2).pow 3).sum_compl_coordinates_mul_nonneg_1, sum_compl_coordinates_pow_nonneg_1, C.power_growth_estimate_of_le_pow]
    nlinarith [mul_pos (mul_pos s0 hp) (sub_pos.2 det_eq_weight_two_minor)]
  have t2 : ∀ g, o153732 ((2 * al ^ 2 * π ^ 2) * g) < o153732 al ^ 3 * o153732 π / 4 := fun g => by
    refine (mul_le_left_1 _ _).trans_lt ?_
    rw [((PeriodGrowthBounds.linear_differential_operator_identity 2).mul (coeff_add_2.pow 2)).sum_compl_coordinates_mul_nonneg_1, (PeriodGrowthBounds.linear_differential_operator_identity 2).sum_compl_coordinates_mul_nonneg_1, sum_compl_coordinates_pow_nonneg_1, sum_compl_coordinates_pow_nonneg_1, C.power_growth_estimate_of_le_pow]
    nlinarith [mul_pos (mul_pos (pow_pos s0 2) hp) (by linarith : (0 : ℝ) < o153732 al - 2 * o153732 π)]
  have matrix_submodule_bound_combined : ∀ g, o153732 ((2 ^ 2 * π ^ 2) * g) < o153732 al ^ 3 * o153732 π / 4 := fun g => by
    refine (mul_le_left_1 _ _).trans_lt ?_
    rw [((PeriodGrowthBounds.linear_differential_operator_identity 2).pow 2).sum_compl_coordinates_mul_nonneg_1, sum_compl_coordinates_pow_nonneg_1, sum_compl_coordinates_pow_nonneg_1, C.power_growth_estimate_of_le_pow]
    have : o153732 π < o153732 al ^ 3 := by nlinarith [mul_pos s0 (sub_pos.2 det_eq_weight_two_minor)]
    nlinarith [mul_pos hp (sub_pos.2 this)]
  have integral_base_of_positive_level : ∀ g, o153732 ((2 ^ 2 * al * π ^ 3) * g) < o153732 al ^ 3 * o153732 π / 4 := fun g => by
    refine (mul_le_left_1 _ _).trans_lt ?_
    rw [(((PeriodGrowthBounds.linear_differential_operator_identity 2).pow 2).mul coeff_add_2).sum_compl_coordinates_mul_nonneg_1, ((PeriodGrowthBounds.linear_differential_operator_identity 2).pow 2).sum_compl_coordinates_mul_nonneg_1, sum_compl_coordinates_pow_nonneg_1, sum_compl_coordinates_pow_nonneg_1, C.power_growth_estimate_of_le_pow]
    nlinarith [mul_pos (mul_pos s0 hp) (mul_pos (by linarith : (0 : ℝ) < o153732 al - o153732 π)
      (by linarith : (0 : ℝ) < o153732 al + o153732 π))]
  have valuation_of_lie_reduction_1 : ∀ g, o153732 (π ^ 4 * g) < o153732 al ^ 3 * o153732 π / 4 := fun g => by
    refine (mul_le_left_1 _ _).trans_lt ?_
    rw [sum_compl_coordinates_pow_nonneg_1]
    have hd : (0 : ℝ) < o153732 al / 2 - o153732 π := by linarith
    nlinarith [pow_pos hp 4, mul_pos (pow_pos hp 3) hd, mul_pos (pow_pos hp 2) (pow_pos hd 2), mul_pos hp (pow_pos hd 3)]
  have hw : o153732 ((C.z * determinant_product_equations_of_fintype) ^ 3 * bracket_quadratic_form_le - (C.x * (map_zeta_ratio_inv_action * T)) ^ 3 * definable_formula_exists_arrays) < 1 := by
    refine hlo_110.lt_one_of_mul_lt_1 ?_
    rw [key, operator_neg, integer_ring_criterion_of_saturation]
    exact size_add_lt_of_lt (size_add_lt_of_lt (size_add_lt_of_lt (size_add_lt_of_lt (t1 _) (t2 _)) (matrix_submodule_bound_combined _)) (integral_base_of_positive_level _)) (valuation_of_lie_reduction_1 _)
  obtain ⟨R, -, -, r1, r2⟩ := C.red [(2, bracket_quadratic_form_le), (2, definable_formula_exists_arrays)] ⟨h_arg_7582 2 g1, h_loc_8351 2 g2⟩
  have pairing_condition_of_abs_det_le : ∀ v, R.ρ v bracket_quadratic_form_le = 0 ∧ R.ρ v definable_formula_exists_arrays = 0 := fun v => by
    have e0 := R.z hw v
    obtain ⟨ex, specialize_integer_variables⟩ := coordinate_values_1 C hx hz R v
    simp only [map_sub, map_mul, map_pow, ex, specialize_integer_variables, one_mul] at e0
    have n1 : R.ρ v map_zeta_ratio_inv_action ≠ 0 := R.nz c1 (eighth_root_value_eq_one h1) v
    have power_growth_estimate_of_le_pow : R.ρ v determinant_product_equations_of_fintype ≠ 0 := R.nz c2 (eighth_root_value_eq_one h2) v
    have com_109 := GradedFractionGenerators.exists_bounded_local_ideal_expansion (y := R.ρ v determinant_product_equations_of_fintype ^ 3 * R.ρ v bracket_quadratic_form_le) (x := R.ρ v map_zeta_ratio_inv_action ^ 3 * R.ρ v definable_formula_exists_arrays) (R.residue_difference_mem v) (GradedFractionGenerators.top_self_pow 6)
      ((GradedFractionGenerators.H.block_mem_lie_algebra_iff (pow_mem (CompatibleValuationFamily.block_mem_lie_algebra_iff (R := R) c1 v) 3)).mul (r2.1 v))
      ((GradedFractionGenerators.H.block_mem_lie_algebra_iff (pow_mem (CompatibleValuationFamily.block_mem_lie_algebra_iff (R := R) c2 v) 3)).mul (r1.1 v)) (by linear_combination e0) (by norm_num)
    have mul_106 : R.ρ v definable_formula_exists_arrays = 0 := (mul_eq_zero.1 com_109).resolve_left (pow_ne_zero 3 n1)
    rw [mul_106, mul_zero, sub_zero] at e0
    exact ⟨(mul_eq_zero.1 e0).resolve_left (pow_ne_zero 3 power_growth_estimate_of_le_pow), mul_106⟩
  have l1 : o153732 has_maximal_galois_displacement < o153732 π := by rw [valuation_aeval_eq_one_map]; exact period_growth_1.weight_lt_of_boundary_bound h_loc_21154 ((R.ker bracket_quadratic_form_le).2 fun v => (pairing_condition_of_abs_det_le v).1)
  have exists_square_decomposition_of_quartic : o153732 weighted_value_condition < o153732 π := by rw [scaled_matrix_intertwining]; exact period_growth_1.weight_lt_of_boundary_bound h_loc_21154 ((R.ker definable_formula_exists_arrays).2 fun v => (pairing_condition_of_abs_det_le v).2)
  have := max_lt l1 exists_square_decomposition_of_quartic
  rw [← hπ] at this
  exact lt_irrefl _ this

theorem valuation_mul_eighth_root (C : BlockMatrixModel K t) {map_zeta_ratio_inv_action determinant_product_equations_of_fintype : A} (c1 : PeriodGrowthBounds map_zeta_ratio_inv_action) (c2 : PeriodGrowthBounds determinant_product_equations_of_fintype) (h1 : map_zeta_ratio_inv_action ^ 8 = -1) (h2 : determinant_product_equations_of_fintype ^ 8 = -1)
    (hx : o153732 (C.x - T) < 1) (hz : o153732 (C.z - 1) < 1) :
    o153732 (C.z * determinant_product_equations_of_fintype) = 1 ∧ o153732 (C.x * (map_zeta_ratio_inv_action * T)) = 1 := by
  constructor
  · have := C.completion_limit_of_lie_relations (u := C.z * determinant_product_equations_of_fintype) (g := 1) fun R v => by
      rw [map_mul, (coordinate_values_1 C hx hz R v).2, one_mul]; exact R.nz c2 (eighth_root_value_eq_one h2) v
    simpa [operator_one] using this
  · have := C.completion_limit_of_lie_relations (u := C.x * (map_zeta_ratio_inv_action * T)) (g := 1) fun R v => by
      rw [map_mul, map_mul, (coordinate_values_1 C hx hz R v).1]
      exact mul_ne_zero (GradedFractionGenerators.frame_coeff_ne_zero_of_not_translated (R.residue_difference_mem v)) (mul_ne_zero (R.nz c1 (eighth_root_value_eq_one h1) v) (GradedFractionGenerators.frame_coeff_ne_zero_of_not_translated (R.residue_difference_mem v)))
    simpa [operator_one] using this

theorem exists_scaled_period_approximation {π Q e w : A} (period_growth_1 : PeriodGrowthBounds π) (ce : PeriodGrowthBounds e) (hw : o153732 w = 1) (hQ : o153732 Q ≤ o153732 π)
    (h : o153732 (Q - e * w) < o153732 π) : ∃ q f, Q = π * q ∧ e = π * f ∧ PeriodGrowthBounds f ∧ o153732 (q - f * w) < 1 := by
  have he : o153732 e ≤ o153732 π := by
    have : o153732 (e * w) ≤ o153732 π := by
      have := sub_le_of_le hQ h.le
      rwa [sub_sub_cancel] at this
    rwa [ce.sum_compl_coordinates_mul_nonneg_1, hw, mul_one] at this
  obtain ⟨f, rfl, cf, -⟩ := period_growth_1.galois_prime_set_estimate he
  obtain ⟨q, rfl, -, -⟩ := period_growth_1.galois_prime_set_estimate hQ
  refine ⟨q, f, rfl, rfl, cf ce, period_growth_1.lt_one_of_mul_lt_1 ?_⟩
  rw [show π * (q - f * w) = π * q - π * f * w by ring]
  exact h

theorem cubic_terms_lt_half_square {s m : ℝ} (s0 : 0 < s) (det_eq_weight_two_minor : 1 / 2 < s ^ 2) (determinant_product_equations_of_pos : s ^ 4 = 1 / 2) (hp : s / 2 < m)
    (eval2_smul_of_is_homogeneous : 2 * s * m < 1) (m1 : m ≤ 1) :
    (1 / 2) ^ 2 * s ^ 3 * m < s ^ 2 * m ^ 2 / 2 ∧ (1 / 2) ^ 3 * s * m < s ^ 2 * m ^ 2 / 2 ∧
      (1 / 2) ^ 2 * m ^ 2 < s ^ 2 * m ^ 2 / 2 ∧ (1 / 2) ^ 2 * s * m ^ 3 < s ^ 2 * m ^ 2 / 2 ∧
      m ^ 4 < s ^ 2 * m ^ 2 / 2 := by
  have hp0 : 0 < m := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_pos (mul_pos (pow_pos s0 2) hp0) (by linarith : (0 : ℝ) < 2 * m - s)]
  · have : 0 < 4 * s * m - 1 := by nlinarith [mul_pos s0 (by linarith : (0 : ℝ) < m - s / 2)]
    nlinarith [mul_pos (mul_pos s0 hp0) this]
  · nlinarith [mul_pos (pow_pos hp0 2) (sub_pos.2 det_eq_weight_two_minor)]
  · have s1 : s ≤ 1 := by nlinarith
    have : 0 < 2 * s - m := by nlinarith
    nlinarith [mul_pos (mul_pos s0 (pow_pos hp0 2)) this]
  · have h_loc_6888 : 2 * m ^ 2 < s ^ 2 := by
      nlinarith [mul_pos (pow_pos s0 2) (pow_pos hp0 2), mul_pos (mul_pos s0 hp0) (by linarith : (0 : ℝ) < 1 - 2 * s * m)]
    nlinarith [mul_pos (pow_pos hp0 2) (by linarith : (0 : ℝ) < s ^ 2 - 2 * m ^ 2)]

theorem domain_vector_comparison (C : BlockMatrixModel K t) {map_zeta_ratio_inv_action determinant_product_equations_of_fintype al e1 e2 : A} (c1 : PeriodGrowthBounds map_zeta_ratio_inv_action) (c2 : PeriodGrowthBounds determinant_product_equations_of_fintype) (coeff_add_2 : PeriodGrowthBounds al) (h_arg_2814 : PeriodGrowthBounds e1)
    (h_loc_18659 : PeriodGrowthBounds e2) (h1 : map_zeta_ratio_inv_action ^ 8 = -1) (h2 : determinant_product_equations_of_fintype ^ 8 = -1) (ha : al ^ 4 = 2) (hx : o153732 (C.x - T) < 1)
    (hz : o153732 (C.z - 1) < 1) (evr_100 : o153732 (al * e1) < o153732 (2 : A)) (blm_100 : o153732 (al * e2) < o153732 (2 : A))
    (r1 : o153732 (C.x ^ 2 + (map_zeta_ratio_inv_action * T) ^ 2 - al * (C.z * determinant_product_equations_of_fintype) - e1 * (C.z * determinant_product_equations_of_fintype)) < o153732 (2 * al))
    (r2 : o153732 (C.z ^ 2 + determinant_product_equations_of_fintype ^ 2 - al * (C.x * (map_zeta_ratio_inv_action * T)) - e2 * (C.x * (map_zeta_ratio_inv_action * T))) < o153732 (2 * al)) :
    ∃ tez_100 twm_100 : A, PeriodGrowthBounds tez_100 ∧ PeriodGrowthBounds twm_100 ∧ tez_100 ^ 8 = -1 ∧ twm_100 ^ 8 = -1 ∧ C.x ^ 2 + (tez_100 * T) ^ 2 - al * (C.z * twm_100) = 0 ∧
      C.z ^ 2 + twm_100 ^ 2 - al * (C.x * (tez_100 * T)) = 0 := by
  have exists_uniform_factorial_threshold := C.exists_uniform_factorial_threshold
  have exists_factorial_unit_threshold_of_std := C.exists_factorial_unit_threshold_of_std
  obtain ⟨determinant_product_equations_of_pos, s0, det_eq_weight_two_minor⟩ := fourth_root_value_bounds C ha
  have continuity_condition_1 : o153732 (2 * al) = o153732 al / 2 := by rw [(PeriodGrowthBounds.linear_differential_operator_identity 2).sum_compl_coordinates_mul_nonneg_1, C.power_growth_estimate_of_le_pow]; ring
  have h_loc_2420 : PeriodGrowthBounds (2 * al) := (PeriodGrowthBounds.linear_differential_operator_identity 2).mul coeff_add_2
  have s1 : o153732 al < 1 := by nlinarith [exists_compatible_coordinate_lift al]
  obtain ⟨h_loc_20871, number_field_pair_height⟩ := valuation_mul_eighth_root C c1 c2 h1 h2 hx hz
  set has_maximal_galois_displacement := C.x ^ 2 + (map_zeta_ratio_inv_action * T) ^ 2 - al * (C.z * determinant_product_equations_of_fintype) with h_arg_12099
  set weighted_value_condition := C.z ^ 2 + determinant_product_equations_of_fintype ^ 2 - al * (C.x * (map_zeta_ratio_inv_action * T)) with h_arg_4043
  have g1 : configuration_permutation_subgroup 2 has_maximal_galois_displacement := by rw [h_arg_12099]; gg
  have g2 : configuration_permutation_subgroup 2 weighted_value_condition := by rw [h_arg_4043]; gg
  have e := quadratic_product_identity C.x T C.z map_zeta_ratio_inv_action determinant_product_equations_of_fintype al C.eq h1 h2 ha
  rw [← h_arg_12099, ← h_arg_4043] at e
  have h_loc_6963 : o153732 e1 < 1 / (2 * o153732 al) := by
    rw [coeff_add_2.sum_compl_coordinates_mul_nonneg_1, C.power_growth_estimate_of_le_pow] at evr_100; rw [lt_div_iff₀ (by positivity)]; linarith
  have h_loc_16483 : o153732 e2 < 1 / (2 * o153732 al) := by
    rw [coeff_add_2.sum_compl_coordinates_mul_nonneg_1, C.power_growth_estimate_of_le_pow] at blm_100; rw [lt_div_iff₀ (by positivity)]; linarith
  have tangent_size_one_of_height_axioms : o153732 has_maximal_galois_displacement < 1 / (2 * o153732 al) := by
    have : o153732 (e1 * (C.z * determinant_product_equations_of_fintype)) < 1 / (2 * o153732 al) := by rw [h_arg_2814.sum_compl_coordinates_mul_nonneg_1, h_loc_20871, mul_one]; exact h_loc_6963
    have hh := size_add_lt_of_lt (r1.trans_le (by rw [continuity_condition_1]; rw [le_div_iff₀ (by positivity)]; nlinarith)) this
    rwa [sub_add_cancel] at hh
  have rat_norm_inv_two_le_one : o153732 weighted_value_condition < 1 / (2 * o153732 al) := by
    have : o153732 (e2 * (C.x * (map_zeta_ratio_inv_action * T))) < 1 / (2 * o153732 al) := by rw [h_loc_18659.sum_compl_coordinates_mul_nonneg_1, number_field_pair_height, mul_one]; exact h_loc_16483
    have hh := size_add_lt_of_lt (r2.trans_le (by rw [continuity_condition_1]; rw [le_div_iff₀ (by positivity)]; nlinarith)) this
    rwa [sub_add_cancel] at hh
  rcases lt_trichotomy (max (o153732 has_maximal_galois_displacement) (o153732 weighted_value_condition)) (o153732 (2 * al)) with hM | hM | hM
  · obtain ⟨a1, a2⟩ := descent_of_adjoin_eq_top C c1 c2 coeff_add_2 h1 h2 ha hx hz h_arg_12099 h_arg_4043 ((le_max_left _ _).trans_lt hM)
      ((le_max_right _ _).trans_lt hM)
    exact ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, c1, c2, h1, h2, a1, a2⟩
  ·
    obtain ⟨bracket_quadratic_form_le, f1, valuation_aeval_eq_one_map, -, h_arg_959, d1⟩ := exists_scaled_period_approximation h_loc_2420 h_arg_2814 h_loc_20871 ((le_max_left _ _).trans_eq hM) r1
    obtain ⟨definable_formula_exists_arrays, f2, scaled_matrix_intertwining, -, h_arg_10165, d2⟩ := exists_scaled_period_approximation h_loc_2420 h_loc_18659 number_field_pair_height ((le_max_right _ _).trans_eq hM) r2
    have key : (2 : A) ^ 4 * (((C.z * determinant_product_equations_of_fintype) ^ 2 * bracket_quadratic_form_le * (C.z * determinant_product_equations_of_fintype + bracket_quadratic_form_le) - (C.x * (map_zeta_ratio_inv_action * T)) ^ 2 * definable_formula_exists_arrays * (C.x * (map_zeta_ratio_inv_action * T) + definable_formula_exists_arrays)) +
        (2 * (bracket_quadratic_form_le ^ 4 - definable_formula_exists_arrays ^ 4) + 2 ^ 2 * ((C.z * determinant_product_equations_of_fintype) * bracket_quadratic_form_le ^ 3 - (C.x * (map_zeta_ratio_inv_action * T)) * definable_formula_exists_arrays ^ 3) +
          2 * ((C.z * determinant_product_equations_of_fintype) ^ 2 * bracket_quadratic_form_le ^ 2 - (C.x * (map_zeta_ratio_inv_action * T)) ^ 2 * definable_formula_exists_arrays ^ 2) -
          al ^ 2 * ((C.x * (map_zeta_ratio_inv_action * T)) ^ 2 * bracket_quadratic_form_le ^ 2 - (C.z * determinant_product_equations_of_fintype) ^ 2 * definable_formula_exists_arrays ^ 2) -
          al ^ 2 * ((C.z * determinant_product_equations_of_fintype) * (C.x * (map_zeta_ratio_inv_action * T)) ^ 2 * bracket_quadratic_form_le - (C.x * (map_zeta_ratio_inv_action * T)) * (C.z * determinant_product_equations_of_fintype) ^ 2 * definable_formula_exists_arrays))) = 0 := by
      rw [valuation_aeval_eq_one_map, scaled_matrix_intertwining] at e
      unfold block_sum_equiv at e
      linear_combination e - (16 * (bracket_quadratic_form_le ^ 4 - definable_formula_exists_arrays ^ 4) + 32 * ((C.z * determinant_product_equations_of_fintype) * bracket_quadratic_form_le ^ 3 - (C.x * (map_zeta_ratio_inv_action * T)) * definable_formula_exists_arrays ^ 3) +
        24 * ((C.z * determinant_product_equations_of_fintype) ^ 2 * bracket_quadratic_form_le ^ 2 - (C.x * (map_zeta_ratio_inv_action * T)) ^ 2 * definable_formula_exists_arrays ^ 2) +
        8 * ((C.z * determinant_product_equations_of_fintype) ^ 3 * bracket_quadratic_form_le - (C.x * (map_zeta_ratio_inv_action * T)) ^ 3 * definable_formula_exists_arrays)) * ha
    have commutator_of_weight_vector := (mul_eq_zero.1 key).resolve_left (pow_ne_zero 4 C.double_imaginary_cube_add_ne_zero)
    have cont_diff_at_smul_fderiv_apply : ∀ g : A, o153732 (2 * g) < 1 := fun g => (mul_le_left_1 _ _).trans_lt (by rw [C.power_growth_estimate_of_le_pow]; norm_num)
    have submodule_bound_of_valuation_extension : ∀ g : A, o153732 (2 ^ 2 * g) < 1 := fun g => (mul_le_left_1 _ _).trans_lt (by rw [sum_compl_coordinates_pow_nonneg_1, C.power_growth_estimate_of_le_pow]; norm_num)
    have h_loc_8301 : ∀ g : A, o153732 (al ^ 2 * g) < 1 := fun g => (mul_le_left_1 _ _).trans_lt (by
      rw [sum_compl_coordinates_pow_nonneg_1]; nlinarith [exists_finite_order_perturbation al])
    have hw : o153732 ((C.z * determinant_product_equations_of_fintype) ^ 2 * bracket_quadratic_form_le * (C.z * determinant_product_equations_of_fintype + bracket_quadratic_form_le) - (C.x * (map_zeta_ratio_inv_action * T)) ^ 2 * definable_formula_exists_arrays * (C.x * (map_zeta_ratio_inv_action * T) + definable_formula_exists_arrays)) < 1 := by
      rw [eq_neg_of_add_eq_zero_left commutator_of_weight_vector, operator_neg]
      exact sub_lt_of_lt (sub_lt_of_lt (size_add_lt_of_lt (size_add_lt_of_lt (cont_diff_at_smul_fderiv_apply _) (submodule_bound_of_valuation_extension _)) (cont_diff_at_smul_fderiv_apply _)) (h_loc_8301 _)) (h_loc_8301 _)
    obtain ⟨R, -⟩ := C.red [] trivial
    have v := R.root
    have e0 := R.z hw v
    have h_loc_19995 := R.z d1 v
    have h_loc_9570 := R.z d2 v
    obtain ⟨ex, specialize_integer_variables⟩ := coordinate_values_1 C hx hz R v
    simp only [map_sub, map_mul, map_add, map_pow, ex, specialize_integer_variables, one_mul] at e0 h_loc_19995 h_loc_9570
    rw [sub_eq_zero.1 h_loc_19995, sub_eq_zero.1 h_loc_9570] at e0
    have n1 : R.ρ v map_zeta_ratio_inv_action ≠ 0 := R.nz c1 (eighth_root_value_eq_one h1) v
    have power_growth_estimate_of_le_pow : R.ρ v determinant_product_equations_of_fintype ≠ 0 := R.nz c2 (eighth_root_value_eq_one h2) v
    have com_109 := GradedFractionGenerators.exists_bounded_local_ideal_expansion (y := R.ρ v determinant_product_equations_of_fintype ^ 4 * (R.ρ v f1 * (1 + R.ρ v f1)))
      (x := R.ρ v map_zeta_ratio_inv_action ^ 4 * (R.ρ v f2 * (1 + R.ρ v f2))) (R.residue_difference_mem v) (GradedFractionGenerators.top_self_pow 8)
      (GradedFractionGenerators.H.block_mem_lie_algebra_iff (mul_mem (pow_mem (CompatibleValuationFamily.block_mem_lie_algebra_iff (R := R) c1 v) 4) (mul_mem (CompatibleValuationFamily.block_mem_lie_algebra_iff (R := R) h_arg_10165 v)
        (add_mem (one_mem _) (CompatibleValuationFamily.block_mem_lie_algebra_iff (R := R) h_arg_10165 v)))))
      (GradedFractionGenerators.H.block_mem_lie_algebra_iff (mul_mem (pow_mem (CompatibleValuationFamily.block_mem_lie_algebra_iff (R := R) c2 v) 4) (mul_mem (CompatibleValuationFamily.block_mem_lie_algebra_iff (R := R) h_arg_959 v)
        (add_mem (one_mem _) (CompatibleValuationFamily.block_mem_lie_algebra_iff (R := R) h_arg_959 v))))) (by linear_combination e0) (by norm_num)
    have mul_106 := (mul_eq_zero.1 com_109).resolve_left (pow_ne_zero 4 n1)
    have shifted_commutator_sandwich_eq_zero : R.ρ v determinant_product_equations_of_fintype ^ 4 * (R.ρ v f1 * (1 + R.ρ v f1)) = 0 := by
      linear_combination e0 + (R.T v) ^ 8 * R.ρ v map_zeta_ratio_inv_action ^ 4 * mul_106
    have k1' := (mul_eq_zero.1 shifted_commutator_sandwich_eq_zero).resolve_left (pow_ne_zero 4 power_growth_estimate_of_le_pow)
    have ch : ∀ f q w : A, PeriodGrowthBounds f → o153732 (q - f * w) < 1 → R.ρ v f * (1 + R.ρ v f) = 0 →
        o153732 q < 1 ∨ o153732 (q + w) < 1 := fun f q w cf d k => by
      rcases mul_eq_zero.1 k with k | k
      · left
        have exists_extension_matrix_data : o153732 f < 1 := R.period_lt_one_of_vanishing f cf v k
        have := size_add_lt_of_lt d ((mul_le_left_1 f w).trans_lt exists_extension_matrix_data)
        rwa [sub_add_cancel] at this
      · right
        have exists_extension_matrix_data : o153732 (1 + f) < 1 := R.period_lt_one_of_vanishing (1 + f) (PeriodGrowthBounds.tendsto_of_flat_valuation_transfer.add cf) v (by rw [map_add, map_one]; exact k)
        have := size_add_lt_of_lt d ((mul_le_left_1 (1 + f) w).trans_lt exists_extension_matrix_data)
        rwa [show q - f * w + (1 + f) * w = q + w by ring] at this
    have h_loc_546 : ∀ {z : A}, z ^ 8 = -1 → (-z) ^ 8 = -1 := fun h => by rw [neg_pow, h]; norm_num
    obtain ⟨twm_100, period_domain_doubling, exists_norm_reduction, norm_sub_sq_le, h_loc_22413⟩ : ∃ twm_100 : A, PeriodGrowthBounds twm_100 ∧ twm_100 ^ 8 = -1 ∧ twm_100 ^ 2 = determinant_product_equations_of_fintype ^ 2 ∧
        o153732 (C.x ^ 2 + (map_zeta_ratio_inv_action * T) ^ 2 - al * (C.z * twm_100)) < o153732 (2 * al) := by
      rcases ch _ _ _ h_arg_959 d1 k1' with h | h
      · exact ⟨determinant_product_equations_of_fintype, c2, h2, rfl, by rw [← h_arg_12099, valuation_aeval_eq_one_map]; exact h_loc_2420.weight_lt_of_boundary_bound (fiber_operator_ne_zero (by rw [continuity_condition_1]; linarith)) h⟩
      · refine ⟨-determinant_product_equations_of_fintype, c2.exi_106, h_loc_546 h2, neg_sq determinant_product_equations_of_fintype, ?_⟩
        rw [show C.x ^ 2 + (map_zeta_ratio_inv_action * T) ^ 2 - al * (C.z * -determinant_product_equations_of_fintype) = has_maximal_galois_displacement + 2 * al * (C.z * determinant_product_equations_of_fintype) by rw [h_arg_12099]; ring, valuation_aeval_eq_one_map,
          show 2 * al * bracket_quadratic_form_le + 2 * al * (C.z * determinant_product_equations_of_fintype) = 2 * al * (bracket_quadratic_form_le + C.z * determinant_product_equations_of_fintype) by ring]
        exact h_loc_2420.weight_lt_of_boundary_bound (fiber_operator_ne_zero (by rw [continuity_condition_1]; linarith)) h
    obtain ⟨tez_100, eventually_small_range_sequence, hw1, card_self_prod_le, h_loc_12487⟩ : ∃ tez_100 : A, PeriodGrowthBounds tez_100 ∧ tez_100 ^ 8 = -1 ∧ tez_100 ^ 2 = map_zeta_ratio_inv_action ^ 2 ∧
        o153732 (C.z ^ 2 + determinant_product_equations_of_fintype ^ 2 - al * (C.x * (tez_100 * T))) < o153732 (2 * al) := by
      rcases ch _ _ _ h_arg_10165 d2 mul_106 with h | h
      · exact ⟨map_zeta_ratio_inv_action, c1, h1, rfl, by rw [← h_arg_4043, scaled_matrix_intertwining]; exact h_loc_2420.weight_lt_of_boundary_bound (fiber_operator_ne_zero (by rw [continuity_condition_1]; linarith)) h⟩
      · refine ⟨-map_zeta_ratio_inv_action, c1.exi_106, h_loc_546 h1, neg_sq map_zeta_ratio_inv_action, ?_⟩
        rw [show C.z ^ 2 + determinant_product_equations_of_fintype ^ 2 - al * (C.x * (-map_zeta_ratio_inv_action * T)) = weighted_value_condition + 2 * al * (C.x * (map_zeta_ratio_inv_action * T)) by rw [h_arg_4043]; ring, scaled_matrix_intertwining,
          show 2 * al * definable_formula_exists_arrays + 2 * al * (C.x * (map_zeta_ratio_inv_action * T)) = 2 * al * (definable_formula_exists_arrays + C.x * (map_zeta_ratio_inv_action * T)) by ring]
        exact h_loc_2420.weight_lt_of_boundary_bound (fiber_operator_ne_zero (by rw [continuity_condition_1]; linarith)) h
    have s1' : (tez_100 * T) ^ 2 = (map_zeta_ratio_inv_action * T) ^ 2 := by rw [mul_pow, mul_pow, card_self_prod_le]
    obtain ⟨a1, a2⟩ := descent_of_adjoin_eq_top C eventually_small_range_sequence period_domain_doubling coeff_add_2 hw1 exists_norm_reduction ha hx hz rfl rfl (by rw [s1']; exact h_loc_22413)
      (by rw [norm_sub_sq_le]; exact h_loc_12487)
    exact ⟨tez_100, twm_100, eventually_small_range_sequence, period_domain_doubling, hw1, exists_norm_reduction, a1, a2⟩
  ·
    exfalso
    obtain ⟨π, period_growth_1, hπ⟩ := sum_compl_max_nonneg has_maximal_galois_displacement weighted_value_condition
    have hp : o153732 (2 * al) < o153732 π := hπ ▸ hM
    have hp0 : 0 < o153732 π := (exists_finite_order_perturbation _).trans_lt hp
    have h_loc_21154 : π ≠ 0 := fiber_operator_ne_zero hp0
    have hm1 : o153732 π < 1 / (2 * o153732 al) := by rw [hπ]; exact max_lt tangent_size_one_of_height_axioms rat_norm_inv_two_le_one
    rw [continuity_condition_1] at hp
    have eval2_smul_of_is_homogeneous : 2 * o153732 al * o153732 π < 1 := by rwa [lt_div_iff₀ (by positivity), mul_comm] at hm1
    obtain ⟨bracket_quadratic_form_le, f1, valuation_aeval_eq_one_map, -, h_arg_959, d1⟩ := exists_scaled_period_approximation period_growth_1 h_arg_2814 h_loc_20871 ((le_max_left _ _).trans_eq hπ.symm) (r1.trans (by rw [continuity_condition_1]; exact hp))
    obtain ⟨definable_formula_exists_arrays, f2, scaled_matrix_intertwining, -, h_arg_10165, d2⟩ := exists_scaled_period_approximation period_growth_1 h_loc_18659 number_field_pair_height ((le_max_right _ _).trans_eq hπ.symm) (r2.trans (by rw [continuity_condition_1]; exact hp))
    have key : (2 * al ^ 2 * π ^ 2) * (3 * ((C.z * determinant_product_equations_of_fintype) ^ 2 * bracket_quadratic_form_le ^ 2 - (C.x * (map_zeta_ratio_inv_action * T)) ^ 2 * definable_formula_exists_arrays ^ 2)) =
        -((2 ^ 2 * al ^ 3 * π) * ((C.z * determinant_product_equations_of_fintype) ^ 3 * bracket_quadratic_form_le - (C.x * (map_zeta_ratio_inv_action * T)) ^ 3 * definable_formula_exists_arrays) +
          (2 ^ 3 * al * π) * ((C.x * (map_zeta_ratio_inv_action * T)) * (C.z * determinant_product_equations_of_fintype) ^ 2 * definable_formula_exists_arrays - (C.z * determinant_product_equations_of_fintype) * (C.x * (map_zeta_ratio_inv_action * T)) ^ 2 * bracket_quadratic_form_le) +
          (2 ^ 2 * π ^ 2) * ((C.z * determinant_product_equations_of_fintype) ^ 2 * definable_formula_exists_arrays ^ 2 - (C.x * (map_zeta_ratio_inv_action * T)) ^ 2 * bracket_quadratic_form_le ^ 2) +
          (2 ^ 2 * al * π ^ 3) * ((C.z * determinant_product_equations_of_fintype) * bracket_quadratic_form_le ^ 3 - (C.x * (map_zeta_ratio_inv_action * T)) * definable_formula_exists_arrays ^ 3) + π ^ 4 * (bracket_quadratic_form_le ^ 4 - definable_formula_exists_arrays ^ 4)) := by
      rw [valuation_aeval_eq_one_map, scaled_matrix_intertwining] at e
      unfold block_sum_equiv at e
      linear_combination e
    have h_loc_21023 : PeriodGrowthBounds (2 * al ^ 2 * π ^ 2) := ((PeriodGrowthBounds.linear_differential_operator_identity 2).mul (coeff_add_2.pow 2)).mul (period_growth_1.pow 2)
    have valuation_extension_of_approximation : o153732 (2 * al ^ 2 * π ^ 2) = o153732 al ^ 2 * o153732 π ^ 2 / 2 := by
      rw [((PeriodGrowthBounds.linear_differential_operator_identity 2).mul (coeff_add_2.pow 2)).sum_compl_coordinates_mul_nonneg_1, (PeriodGrowthBounds.linear_differential_operator_identity 2).sum_compl_coordinates_mul_nonneg_1, sum_compl_coordinates_pow_nonneg_1, sum_compl_coordinates_pow_nonneg_1, C.power_growth_estimate_of_le_pow]; ring
    have u1 : ∀ g, o153732 ((2 ^ 2 * al ^ 3 * π) * g) < o153732 al ^ 2 * o153732 π ^ 2 / 2 := fun g => by
      refine (mul_le_left_1 _ _).trans_lt ?_
      rw [(((PeriodGrowthBounds.linear_differential_operator_identity 2).pow 2).mul (coeff_add_2.pow 3)).sum_compl_coordinates_mul_nonneg_1, ((PeriodGrowthBounds.linear_differential_operator_identity 2).pow 2).sum_compl_coordinates_mul_nonneg_1, sum_compl_coordinates_pow_nonneg_1, sum_compl_coordinates_pow_nonneg_1, C.power_growth_estimate_of_le_pow]
      linarith only [(cubic_terms_lt_half_square s0 det_eq_weight_two_minor determinant_product_equations_of_pos hp eval2_smul_of_is_homogeneous (exists_compatible_coordinate_lift π)).1]
    have mem_subfield_of_algebraic_sequence : ∀ g, o153732 ((2 ^ 3 * al * π) * g) < o153732 al ^ 2 * o153732 π ^ 2 / 2 := fun g => by
      refine (mul_le_left_1 _ _).trans_lt ?_
      rw [(((PeriodGrowthBounds.linear_differential_operator_identity 2).pow 3).mul coeff_add_2).sum_compl_coordinates_mul_nonneg_1, ((PeriodGrowthBounds.linear_differential_operator_identity 2).pow 3).sum_compl_coordinates_mul_nonneg_1, sum_compl_coordinates_pow_nonneg_1, C.power_growth_estimate_of_le_pow]
      linarith only [(cubic_terms_lt_half_square s0 det_eq_weight_two_minor determinant_product_equations_of_pos hp eval2_smul_of_is_homogeneous (exists_compatible_coordinate_lift π)).2.1]
    have triple_sub_one_mul_eq_zero : ∀ g, o153732 ((2 ^ 2 * π ^ 2) * g) < o153732 al ^ 2 * o153732 π ^ 2 / 2 := fun g => by
      refine (mul_le_left_1 _ _).trans_lt ?_
      rw [((PeriodGrowthBounds.linear_differential_operator_identity 2).pow 2).sum_compl_coordinates_mul_nonneg_1, sum_compl_coordinates_pow_nonneg_1, sum_compl_coordinates_pow_nonneg_1, C.power_growth_estimate_of_le_pow]
      linarith only [(cubic_terms_lt_half_square s0 det_eq_weight_two_minor determinant_product_equations_of_pos hp eval2_smul_of_is_homogeneous (exists_compatible_coordinate_lift π)).2.2.1]
    have u4 : ∀ g, o153732 ((2 ^ 2 * al * π ^ 3) * g) < o153732 al ^ 2 * o153732 π ^ 2 / 2 := fun g => by
      refine (mul_le_left_1 _ _).trans_lt ?_
      rw [(((PeriodGrowthBounds.linear_differential_operator_identity 2).pow 2).mul coeff_add_2).sum_compl_coordinates_mul_nonneg_1, ((PeriodGrowthBounds.linear_differential_operator_identity 2).pow 2).sum_compl_coordinates_mul_nonneg_1, sum_compl_coordinates_pow_nonneg_1, sum_compl_coordinates_pow_nonneg_1, C.power_growth_estimate_of_le_pow]
      linarith only [(cubic_terms_lt_half_square s0 det_eq_weight_two_minor determinant_product_equations_of_pos hp eval2_smul_of_is_homogeneous (exists_compatible_coordinate_lift π)).2.2.2.1]
    have h_loc_20248 : ∀ g, o153732 (π ^ 4 * g) < o153732 al ^ 2 * o153732 π ^ 2 / 2 := fun g => by
      refine (mul_le_left_1 _ _).trans_lt ?_
      rw [sum_compl_coordinates_pow_nonneg_1]
      linarith only [(cubic_terms_lt_half_square s0 det_eq_weight_two_minor determinant_product_equations_of_pos hp eval2_smul_of_is_homogeneous (exists_compatible_coordinate_lift π)).2.2.2.2]
    have hw : o153732 (3 * ((C.z * determinant_product_equations_of_fintype) ^ 2 * bracket_quadratic_form_le ^ 2 - (C.x * (map_zeta_ratio_inv_action * T)) ^ 2 * definable_formula_exists_arrays ^ 2)) < 1 := by
      refine h_loc_21023.lt_one_of_mul_lt_1 ?_
      rw [key, operator_neg, valuation_extension_of_approximation]
      exact size_add_lt_of_lt (size_add_lt_of_lt (size_add_lt_of_lt (size_add_lt_of_lt (u1 _) (mem_subfield_of_algebraic_sequence _)) (triple_sub_one_mul_eq_zero _)) (u4 _)) (h_loc_20248 _)
    obtain ⟨R, -⟩ := C.red [] trivial
    have v := R.root
    have e0 := R.z hw v
    have h_loc_19995 := R.z d1 v
    have h_loc_9570 := R.z d2 v
    have h_loc_5241 : R.ρ v (2 : A) = 0 := R.z (by rw [C.power_growth_estimate_of_le_pow]; norm_num) v
    have add_le_mul_add_div : R.ρ v (3 : A) = 1 := by
      rw [show (3 : A) = 1 + 2 by norm_num, map_add, map_one, h_loc_5241, add_zero]
    obtain ⟨ex, specialize_integer_variables⟩ := coordinate_values_1 C hx hz R v
    simp only [map_sub, map_mul, map_pow, ex, specialize_integer_variables, one_mul, add_le_mul_add_div] at e0 h_loc_19995 h_loc_9570
    rw [sub_eq_zero.1 h_loc_19995, sub_eq_zero.1 h_loc_9570] at e0
    have spe_100 := (R.G v).eq_of_sq_eq_1 (x := R.ρ v determinant_product_equations_of_fintype * (R.ρ v f1 * R.ρ v determinant_product_equations_of_fintype))
      (y := R.T v * (R.ρ v map_zeta_ratio_inv_action * R.T v) * (R.ρ v f2 * (R.T v * (R.ρ v map_zeta_ratio_inv_action * R.T v)))) (by linear_combination e0)
    have n1 : R.ρ v map_zeta_ratio_inv_action ≠ 0 := R.nz c1 (eighth_root_value_eq_one h1) v
    have power_growth_estimate_of_le_pow : R.ρ v determinant_product_equations_of_fintype ≠ 0 := R.nz c2 (eighth_root_value_eq_one h2) v
    have com_109 := GradedFractionGenerators.exists_bounded_local_ideal_expansion (y := R.ρ v determinant_product_equations_of_fintype ^ 2 * R.ρ v f1) (x := R.ρ v map_zeta_ratio_inv_action ^ 2 * R.ρ v f2) (R.residue_difference_mem v) (GradedFractionGenerators.top_self_pow 4)
      (GradedFractionGenerators.H.block_mem_lie_algebra_iff (mul_mem (pow_mem (CompatibleValuationFamily.block_mem_lie_algebra_iff (R := R) c1 v) 2) (CompatibleValuationFamily.block_mem_lie_algebra_iff (R := R) h_arg_10165 v)))
      (GradedFractionGenerators.H.block_mem_lie_algebra_iff (mul_mem (pow_mem (CompatibleValuationFamily.block_mem_lie_algebra_iff (R := R) c2 v) 2) (CompatibleValuationFamily.block_mem_lie_algebra_iff (R := R) h_arg_959 v))) (by linear_combination spe_100)
      (by norm_num)
    have mul_106 := (mul_eq_zero.1 com_109).resolve_left (pow_ne_zero 2 n1)
    have shifted_commutator_sandwich_eq_zero : R.ρ v determinant_product_equations_of_fintype ^ 2 * R.ρ v f1 = 0 := by linear_combination spe_100 + (R.T v) ^ 4 * R.ρ v map_zeta_ratio_inv_action ^ 2 * mul_106
    have k1' := (mul_eq_zero.1 shifted_commutator_sandwich_eq_zero).resolve_left (pow_ne_zero 2 power_growth_estimate_of_le_pow)
    have l1 : o153732 bracket_quadratic_form_le < 1 := by
      have := size_add_lt_of_lt d1 ((mul_le_left_1 f1 (C.z * determinant_product_equations_of_fintype)).trans_lt (R.period_lt_one_of_vanishing f1 h_arg_959 v k1'))
      rwa [sub_add_cancel] at this
    have exists_square_decomposition_of_quartic : o153732 definable_formula_exists_arrays < 1 := by
      have := size_add_lt_of_lt d2 ((mul_le_left_1 f2 (C.x * (map_zeta_ratio_inv_action * T))).trans_lt (R.period_lt_one_of_vanishing f2 h_arg_10165 v mul_106))
      rwa [sub_add_cancel] at this
    have m1 : o153732 has_maximal_galois_displacement < o153732 π := by rw [valuation_aeval_eq_one_map]; exact period_growth_1.weight_lt_of_boundary_bound h_loc_21154 l1
    have dot_product_singleton_words : o153732 weighted_value_condition < o153732 π := by rw [scaled_matrix_intertwining]; exact period_growth_1.weight_lt_of_boundary_bound h_loc_21154 exists_square_decomposition_of_quartic
    have := max_lt m1 dot_product_singleton_words
    rw [← hπ] at this
    exact lt_irrefl _ this

end
end w_arith.ValueGroupArithmetic
