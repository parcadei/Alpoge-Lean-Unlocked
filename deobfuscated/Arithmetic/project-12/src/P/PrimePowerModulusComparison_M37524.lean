import P.QuarticFieldRelation_M07913
import P.BoundedComplexityPolynomialLocus_M15062

noncomputable section
namespace w_arith.ValueGroupArithmetic
open w_arith.PolyValuations

theorem eighth_power_difference_expansion {B : Type} [CommRing B] (m s t : B) (h : 2 = m ^ 4 * 1 ^ 8) :
    ∃ W, (t + m * s) ^ 8 - t ^ 8 = m ^ 8 * ((s ^ 2 + s * t) ^ 4 + m ^ 2 * s ^ 2 * t ^ 6 + m ^ 4 * W) :=
  ⟨m * s * t ^ 7 + 3 * m ^ 2 * s ^ 2 * t ^ 6 + 7 * m ^ 3 * s ^ 3 * t ^ 5 + 17 * s ^ 4 * t ^ 4 + 7 * m ^ 5 * s ^ 5 * t ^ 3 +
    7 * m ^ 2 * s ^ 6 * t ^ 2 + m ^ 7 * s ^ 7 * t - (2 * s ^ 7 * t + 3 * s ^ 6 * t ^ 2 + 2 * s ^ 5 * t ^ 3), by
    linear_combination ((m * s * t ^ 7 + 3 * m ^ 2 * s ^ 2 * t ^ 6 + 7 * m ^ 3 * s ^ 3 * t ^ 5 + 7 * m ^ 5 * s ^ 5 * t ^ 3 +
      m ^ 7 * s ^ 7 * t) * (4 + 2 * m ^ 4 + m ^ 8) + (m ^ 2 * s ^ 2 * t ^ 6 + 17 * m ^ 4 * s ^ 4 * t ^ 4 +
      7 * m ^ 6 * s ^ 6 * t ^ 2) * (2 + m ^ 4) + m ^ 4 * s ^ 4 * t ^ 4 -
      m ^ 8 * (2 * s ^ 7 * t + 3 * s ^ 6 * t ^ 2 + 2 * s ^ 5 * t ^ 3)) * h⟩
theorem quartic_congruence_identity {B : Type} [CommRing B] (two : (2 : B) = 0) {m s r t k l y G i h n N : B}
    (h1 : s ^ 2 + s = k * t ^ 2 + l + y * G) (h2 : (r ^ 2 + r * t) ^ 2 - (s ^ 2 + s) ^ 2 - m * (s + r * t ^ 3) = m ^ 2 * n)
    (h3 : k ^ 2 + l ^ 2 = y ^ 2 * i) (h4 : m = y ^ 2 * h) (hN : N = (t + m * r) * (1 + m * s)) (g1 : y ^ 2 * m = 0)
    (g2 : m ^ 2 = 0) : (s * (1 + t) + 1 * (r - s) * (t + m * s)) ^ 4 * N =
      y ^ 2 * (i * t ^ 5 + (1 + t) ^ 4 * G ^ 2 * t + h * (s ^ 3 * t + r ^ 3 * t ^ 6 + s * t ^ 5)) +
      t ^ 7 * (r ^ 2 + k ^ 2 * t * N + m * (r ^ 2 * s + r * t)) + (s ^ 2 * t + l ^ 2 * N + m * s ^ 2 * r) := by
  have a1 : (s * (1 + t) + 1 * (r - s) * (t + m * s)) ^ 4 = s ^ 2 + r ^ 2 * t ^ 6 + m * t ^ 4 * (s + r * t ^ 3) +
      k ^ 2 * t ^ 8 + l ^ 2 + y ^ 2 * (i * t ^ 4 + (1 + t) ^ 4 * G ^ 2) := by
    c2 two, (1 + t) ^ 4 * (s ^ 2 + s + k * t ^ 2 + l + y * G) * h1 + t ^ 4 * h2 + t ^ 4 * h3 +
      (t ^ 4 * n + m ^ 2 * ((r + s) * s) ^ 4) * g2
  have a2 : N = t + m * (s * t + r) := by linear_combination hN + r * s * g2
  rw [a1]
  linear_combination (s ^ 2 + r ^ 2 * t ^ 6 + m * t ^ 4 * (s + r * t ^ 3) + y ^ 2 * (i * t ^ 4 + (1 + t) ^ 4 * G ^ 2)) * a2 +
    (s ^ 3 * t + r ^ 3 * t ^ 6 + s * t ^ 5) * h4 + (s * t + r) * (i * t ^ 4 + (1 + t) ^ 4 * G ^ 2) * g1 +
    (s * t + r) * t ^ 4 * (s + r * t ^ 3) * g2
theorem GradedFractionGenerators.filtered_norm_estimate {κ : Type} [Field κ] {G : GradedFractionGenerators κ} {t s r k i h g y y' u u' : κ} (ht : t ∉ G.C) (hk : k ∈ G.C)
    (com_109 : k ≠ 0) (hi : i ∈ G.C) (hh' : h ∈ G.C) (hs : G.H t 1 s) (hr : G.H t 1 r) (hg : G.H t 2 g) (hy : G.H t 3 y)
    (hy' : G.H t 3 y') (hu : G.H t 3 u) (hu' : G.H t 3 u') (eval_sum_smul_basis : s ^ 2 + s = k * (1 + t) ^ 2)
    (eval_append_rename_right : r ^ 2 + r * t = k * (1 + t) ^ 2)
    (e1 : i * t ^ 5 + (1 + t) ^ 4 * g ^ 2 * t + h * (s ^ 3 * t + r ^ 3 * t ^ 6 + s * t ^ 5) = t ^ 7 * y + y')
    (e2 : g ^ 4 * t = t ^ 7 * u + u') : ∃ c ∈ G.C, h = 0 ∧ g ^ 2 = c * t ^ 4 + (c + i) ∧ u = c ^ 2 * t ^ 2 := by
  have two := G.two
  obtain ⟨a, b, ha, hb, rfl, -, spe_100⟩ := GradedFractionGenerators.exists_square_decomposition_of_quartic ht hg hu hu' e2
  rw [spe_100] at e1
  obtain ⟨z, hz⟩ : ∃ z, z = i * t + a + t * b + t ^ 4 * a + t ^ 3 * y + h * (s * t + r ^ 3 * t ^ 2) := ⟨_, rfl⟩
  have exists_factorial_unit_threshold_of_std : G.H t 6 z := by rw [hz]; hh
  have h1 := (GradedFractionGenerators.presentation_support_restriction (G := G) (t := t) (k := 7) (j := 0) (x := h * k * s + t * z)
    (y := y' + t * b + h * (s * t + k * t + k * t ^ 3 + k * s * t)) (GradedFractionGenerators.top_self_pow 3) (by hh) (by hh)
    (by c2 two, e1 + t ^ 4 * hz + h * t * (s + 1) * eval_sum_smul_basis)).toC
  obtain ⟨c, hc⟩ : ∃ c, c = h * k * s + t * z := ⟨_, rfl⟩
  rw [← hc] at h1
  have h2 := (GradedFractionGenerators.presentation_support_restriction (G := G) (t := t) (j := 0) (y := c + h * k * s) (GradedFractionGenerators.top_self_pow 1) exists_factorial_unit_threshold_of_std (by hh) (by c2 two, hc)).toC
  have hw := mul_mem hh' hk
  obtain ⟨-, evr_100, blm_100⟩ := GradedFractionGenerators.algebraic_independent_of_adjoin_eq_top ht (add_mem (add_mem (pow_mem h1 2) (mul_mem hw h1)) (mul_mem (pow_mem hw 2) hk))
    (mul_mem hw h2) (add_mem (pow_mem h2 2) (mul_mem (pow_mem hw 2) hk))
    (by c2 two, (h * k) ^ 2 * eval_sum_smul_basis + (c + h * k * s + t * z + h * k) * hc)
  obtain rfl : h = 0 := by
    have : h ^ 4 * k ^ 5 = 0 := by linear_combination (h * k) ^ 2 * blm_100 - h * k * z * evr_100
    exact pow_eq_zero_iff four_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_right (pow_ne_zero 5 com_109))
  obtain ⟨d, hd, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions⟩ := GradedFractionGenerators.polynomial_expression_bound_map_of_monomials ht ha hb hh' hi hh' (GradedFractionGenerators.exi_119 (y := y + t * a) (y' := y' + t * b) ht (by hh) (by hh) (by hh)
    (by c2 two, e1))
  exact ⟨d, hd, rfl, by rw [spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions]; ring, by rw [finite_prime_condition_of_max_valuation_diff]; ring⟩

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [AttainedValuationBound K t]
local notation "T" => hom_200 K t
theorem NormalizedWeightCoordinates.prime_power_modulus_comparison {C : BlockMatrixModel K t} {m s r : complex_function_subalgebra K t} (N : NormalizedWeightCoordinates C m 1 s (r - s)) (transfer_invariant_valuation_predicate : configuration_permutation_subgroup 1 r) : o153732 (r ^ 2 + r * T) < 1 := by
  by_contra nonproportional_of_distinct_unit_residues
  have integral_and_residue_independent := N.ga; have cm := N.period_growth; have := C.exists_uniform_factorial_threshold; have := C.exists_factorial_unit_threshold_of_std; have := C.gp; have := C.second_coordinate_symmetry; have := C.cross_difference_mem
  have m0 := N.mu_ne_zero
  have hx : C.x = T + m * r := by linear_combination N.hx
  have hm : o153732 m < 1 := lt_of_pow_lt_pow_left₀ 4 zero_le_one (by
    rw [← sum_compl_coordinates_pow_nonneg_1, show m ^ 4 = 2 by linear_combination -N.two, C.power_growth_estimate_of_le_pow]; norm_num)
  have reindex_sum_matrix : ∀ (R : CompatibleValuationFamily K t) v, R.ρ v C.x = R.T v := fun R v => by rw [hx, map_add, map_mul, R.z hm, zero_mul, add_zero]
  have sum_mul_vec_smul : ∀ (R : CompatibleValuationFamily K t) v, R.ρ v C.z = 1 := fun R v => by
    rw [N.hz, map_add, map_mul, R.z hm, zero_mul, add_zero, map_one]
  have exists_finite_level_representatives : ∀ (R : CompatibleValuationFamily K t) v, R.ρ v C.p = R.T v := fun R v => by
    have := R.z C.speed v
    rwa [map_sub, map_mul, reindex_sum_matrix, sum_mul_vec_smul, mul_one, sub_eq_zero] at this
  obtain ⟨W, hW⟩ := eighth_power_difference_expansion m s 1 N.two
  obtain ⟨W', hW'⟩ := eighth_power_difference_expansion m r T N.two
  rw [← N.hz, one_pow, one_pow, mul_one, mul_one] at hW
  rw [← hx] at hW'
  obtain ⟨n, hn, -⟩ := (cm.pow 2).galois_prime_set_estimate (g := (r ^ 2 + r * T) ^ 2 - (s ^ 2 + s) ^ 2 - m * (s + r * T ^ 3))
    (le_of_pow_le_pow two_ne_zero (by
      obtain ⟨B, _, ψ, g1, hψ⟩ := exists_maximal_kernel_element ((m ^ 2) ^ 2)
      have a0 := congrArg ψ N.two
      have a1 := congrArg ψ (mul_left_cancel₀ (pow_ne_zero 8 m0) (hW.symm.trans
        ((show C.z ^ 8 - 1 = C.x ^ 8 - T ^ 8 by linear_combination -C.eq).trans hW')))
      refine hψ _ ?_
      generalize r ^ 2 + r * T = x at *
      generalize s ^ 2 + s = y at *
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 a0 a1 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + g1
      c2 two, a1 + (ψ W + ψ W') * g1))
  have h_loc_16674 : ∀ (R : CompatibleValuationFamily K t) v, R.ρ v s ^ 2 + R.ρ v s = R.ρ v r ^ 2 + R.ρ v r * R.T v := fun R v => by
    have := congrArg (R.ρ v) hn
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [R.z hm] at this
    exact (R.G v).eq_of_sq_eq_1 (by linear_combination -this)
  have unit_equation_ratio_height_le : configuration_permutation_subgroup 3 (0 : complex_function_subalgebra K t) := (configuration_permutation_subgroup.common_zero_iff_of_span_eq PeriodGrowthBounds.exists_bounded_local_ideal_expansion).mono (by decide)
  obtain ⟨k, arithmetic_analytic_parametrization_base_change, hk⟩ : ∃ k, PeriodGrowthBounds k ∧ o153732 (s ^ 2 + s - k ^ 2 * (1 + T) ^ 2) < 1 := by
    obtain ⟨u, u', is_unit_det_of_mem_group, h_arg_1372, e2⟩ := C.exists_approximation_of_norm_lt (s := (s ^ 2 + s) ^ 4 * C.p) (cm.pow 8) unit_equation_ratio_height_le unit_equation_ratio_height_le
      ((congrArg o153732 (by rw [hW]; ring)).trans_lt ((cm.pow 8).weight_lt_of_boundary_bound (pow_ne_zero 8 m0)
        ((mul_le_left_1 m (m * (s ^ 2 + m ^ 2 * W) * C.p)).trans_lt hm)))
    obtain ⟨R, ⟨o, submodule_estimate_of_analytic_bounds, hs, hr, hu, hu'⟩, y, y', hy, hy', e1⟩ := N.configuration_relation_of_permutations [(1, s), (1, r), (3, u), (3, u')]
      (s := (s * (1 + T) + 1 * (r - s) * (T + m * s)) ^ 4 * C.p) ⟨integral_and_residue_independent, transfer_invariant_valuation_predicate, is_unit_det_of_mem_group, h_arg_1372⟩ PeriodGrowthBounds.tendsto_of_flat_valuation_transfer
      (by rw [operator_one, one_pow, one_mul, pow_two]; exact (mul_le_left_1 _ _).trans_lt hm) unit_equation_ratio_height_le unit_equation_ratio_height_le (by simp [eval_det_eq_zero_of_rank_le, operator_one])
    replace hs : R.Num_100 1 fun v => R.ρ v s := hs
    replace hu : R.Num_100 3 fun v => R.ρ v u := hu
    have h_loc_4924 : R.Num_100 1 fun v => R.T v := submodule_estimate_of_analytic_bounds
    choose c hc spe_100 finite_prime_condition_of_max_valuation_diff using fun v => GradedFractionGenerators.quartic_field_relation (s := R.ρ v s) (s' := R.ρ v r) (u := R.ρ v u) (u' := R.ρ v u') (R.residue_difference_mem v)
      (hs.1 v) (hr.1 v) (hy.1 v) (hy'.1 v) (hu.1 v) (hu'.1 v) (h_loc_16674 R v) (by
        have := e1 v
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
        rw [R.z hm, exists_finite_level_representatives] at this
        linear_combination this) (by
        have := e2 R v
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
        rwa [exists_finite_level_representatives] at this)
    obtain ⟨d, cd, hd⟩ := CompatibleValuationFamily.exists_period_growth_bound (j := 3) (k := 8) (y := fun v => R.T v ^ 2) o submodule_estimate_of_analytic_bounds hc 1 1 (by g_of_lefschetz_and_symmetric_operators o)
      (fun v d b => GradedFractionGenerators.valuation_sq_eq_one_of_small_one_add d b) (hu.congr fun v => (spe_100 v).symm) (CompatibleValuationFamily.Num_100.congr (by g_of_lefschetz_and_symmetric_operators o) fun v => (finite_prime_condition_of_max_valuation_diff v).symm)
    obtain ⟨k, arithmetic_analytic_parametrization_base_change, rfl⟩ := cd.coordinate_derivative_of_simple_root four_pos
    refine ⟨k, arithmetic_analytic_parametrization_base_change, (R.ker _).2 fun v => ?_⟩
    have := finite_prime_condition_of_max_valuation_diff v
    rw [hd v] at this
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
    exact sub_eq_zero.2 (CompatibleValuationFamily.frobenius_scaling_of_pow_mem_subring (R.G v) 2 _ _ (by linear_combination this))
  have eval_sum_smul_basis : ∀ (R : CompatibleValuationFamily K t) v, R.ρ v s ^ 2 + R.ρ v s = R.ρ v (k ^ 2) * (1 + R.T v) ^ 2 := fun R v => by
    have := R.z hk v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
    exact sub_eq_zero.1 this
  obtain ⟨R₀, -⟩ := C.red [] trivial
  have hk' : o153732 (r ^ 2 + r * T - k ^ 2 * (1 + T) ^ 2) < 1 := (R₀.ker _).2 fun v => by
    have := eval_sum_smul_basis R₀ v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
    linear_combination this - h_loc_16674 R₀ v
  have local_test_mul_left : o153732 k = 1 := le_antisymm (exists_compatible_coordinate_lift _) (le_of_not_gt fun b => nonproportional_of_distinct_unit_residues ((congrArg o153732 (by ring)).trans_lt
    (size_add_lt_of_lt hk' ((mul_le_left_1 k (k * (1 + T) ^ 2)).trans_lt b))))
  obtain ⟨j, exists_alg_equiv_of_fixed_values, hj⟩ : ∃ j, PeriodGrowthBounds j ∧ o153732 (C.p - j * C.x * C.z) ≤ o153732 (m ^ 2) := by
    have exi_122 : o153732 (m * k) = o153732 m := by rw [cm.sum_compl_coordinates_mul_nonneg_1, local_test_mul_left, mul_one]
    have evr_100 := (C.max_le_norm_shift_add (y := -(C.z * (T * C.x' - C.x * C.t'))) (y' := C.x * C.z') (by gg) (by gg)).trans
      ((congrArg o153732 (by rw [← C.loc_100, hW]; ring)).trans_le
        (mul_le_left_1 (m * m ^ 2) (m ^ 5 * ((s ^ 2 + s) ^ 4 + m ^ 2 * s ^ 2 + m ^ 4 * W) * C.p)))
    rw [operator_neg, C.completion_limit_of_lie_relations fun R v => by rw [sum_mul_vec_smul]; exact one_ne_zero,
      C.completion_limit_of_lie_relations fun R v => by rw [reindex_sum_matrix]; exact GradedFractionGenerators.frame_coeff_ne_zero_of_not_translated (R.residue_difference_mem v), max_le_iff] at evr_100
    have blm_100 : ∀ {x y : complex_function_subalgebra K t}, x = m ^ 2 * y → o153732 y < 1 → o153732 x < o153732 (m * k) ^ 2 := fun e h => by
      rw [exi_122, ← sum_compl_coordinates_pow_nonneg_1, e]; exact (cm.pow 2).weight_lt_of_boundary_bound (pow_ne_zero 2 m0) h
    obtain ⟨j, exists_alg_equiv_of_fixed_values, hj⟩ := C.block_matrix_norm_estimate (cm.mul arithmetic_analytic_parametrization_base_change) cm PeriodGrowthBounds.exists_bounded_local_ideal_expansion PeriodGrowthBounds.exists_bounded_local_ideal_expansion (fiber_operator_ne_zero ((norm_pos_of_ne_zero_1 m0).trans_eq exi_122.symm)) exi_122.ge (exists_finite_order_perturbation _)
      (blm_100 (by rw [N.hz]; ring) hk) (blm_100 (by rw [hx]; ring) hk') (by simpa using evr_100.1) (by simpa using evr_100.2)
    rw [exi_122, cm.sum_compl_coordinates_mul_nonneg_1, mul_div_cancel_left₀ _ (norm_pos_of_ne_zero_1 m0).ne', add_zero, sub_zero] at hj
    exact ⟨j, exists_alg_equiv_of_fixed_values, hj⟩
  have sep : ∀ (n : ℕ) (R : CompatibleValuationFamily K t) w, ∀ x ∈ (R.G w).C, ∀ y ∈ (R.G w).C, x * R.T w ^ (n + 1) + y = 0 →
      x = 0 ∧ y = 0 := fun n R w x hx y hy e => by
    obtain ⟨evr_100, blm_100⟩ := GradedFractionGenerators.zero' (R.residue_difference_mem w) hy ((GradedFractionGenerators.H.block_mem_lie_algebra_iff hx).mul (GradedFractionGenerators.H.hom_200.pow n)) (by c2 (R.G w).two, e)
    exact ⟨(mul_eq_zero.1 blm_100).resolve_right (pow_ne_zero n (GradedFractionGenerators.frame_coeff_ne_zero_of_not_translated (R.residue_difference_mem w))), evr_100⟩
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, c1, curve_point_vanishing_of_fiber_hypotheses, -, -, ho⟩ := C.exists_period_growth_bounds (k := 2) (f := T ^ 2) (f' := 1) (g := s ^ 2 + s) (by gg) (by gg)
    (fun R w x hx y hy e => sep 1 R w x hx y hy (by rwa [map_pow, map_one, mul_one] at e)) (by gg)
  obtain ⟨g, hg⟩ : ∃ g, s ^ 2 + s - (shifted_commutator_sandwich_eq_zero * T ^ 2 + mul_106 * 1) = g := ⟨_, rfl⟩
  have polynomial_coordinate_error : configuration_permutation_subgroup 2 g := by rw [← hg]; gg
  obtain ⟨L1, -, e1⟩ := sum_compl_max_nonneg (g ^ 2) (shifted_commutator_sandwich_eq_zero ^ 2 + mul_106 ^ 2)
  obtain ⟨L, extension_set_of_finset, eL⟩ := sum_compl_max_nonneg L1 m
  rw [e1] at eL
  obtain ⟨y, exists_residue_unit_generator, rfl⟩ := extension_set_of_finset.coordinate_derivative_of_simple_root two_pos
  have def_100 := (le_max_right _ _).trans eL.ge
  have p0 := (norm_pos_of_ne_zero_1 m0).trans_le def_100
  have frame_residual := fiber_operator_ne_zero p0
  have m1 : o153732 (m ^ 2) < o153732 (y ^ 2) := ((congrArg o153732 (pow_two m)).trans_lt (cm.weight_lt_of_boundary_bound m0 hm)).trans_le def_100
  obtain ⟨G, rfl, -, h_arg_5156⟩ := exists_residue_unit_generator.galois_prime_set_estimate (le_of_pow_le_pow two_ne_zero (((le_max_left _ _).trans (le_max_left _ _)).trans eL.ge))
  replace polynomial_coordinate_error := h_arg_5156 2 polynomial_coordinate_error
  obtain ⟨i, hi, ci, -⟩ := extension_set_of_finset.galois_prime_set_estimate (((le_max_right _ _).trans (le_max_left _ _)).trans eL.ge)
  obtain ⟨h, hh', ch, -⟩ := extension_set_of_finset.galois_prime_set_estimate def_100
  replace ci := ci (by cn)
  replace ch := ch cm
  have hg' : s ^ 2 + s = shifted_commutator_sandwich_eq_zero * T ^ 2 + mul_106 + y * G := by linear_combination hg
  obtain ⟨u, u', is_unit_det_of_mem_group, h_arg_1372, e2⟩ := C.exists_approximation_of_norm_lt (π := m ^ 8 * (y ^ 2) ^ 2) (s := G ^ 4 * C.p) (y := m ^ 8 * (shifted_commutator_sandwich_eq_zero ^ 4 * T * C.p))
    (y' := m ^ 8 * (mul_106 ^ 4 * C.p + m ^ 2 * s ^ 2 * T)) (by cn) (by gg) (by gg)
    ((congrArg o153732 (by rw [hW]; ring)).trans_lt (N.up 8 (f := ((s ^ 2 + s) ^ 4 + m ^ 2 * s ^ 2 + m ^ 4 * W) * C.p -
      (y ^ 2) ^ 2 * (G ^ 4 * C.p) - T ^ 7 * (shifted_commutator_sandwich_eq_zero ^ 4 * T * C.p) - (mul_106 ^ 4 * C.p + m ^ 2 * s ^ 2 * T)) (by
      obtain ⟨B, _, ψ, hψ⟩ := exists_ball_differentiable_scaled_chart (K := K) (t := t) (norm_pos_of_ne_zero_1 (pow_ne_zero 2 frame_residual))
      have g1 := (hψ _).2 (product_lt_square m1 m1.le)
      have g2 := (hψ _).2 (product_lt_square ((cm.weight_lt_of_boundary_bound (g := C.p - T) m0 ((R₀.ker _).2 fun v => by
        rw [map_sub, exists_finite_level_representatives, sub_self])).trans_le def_100) def_100)
      have a0 := congrArg ψ N.two
      rw [← hψ, hg']
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 a0 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + g1
      c2 two, ψ W * ψ C.p * g1 + ψ s ^ 2 * g2)))
  obtain ⟨R, ⟨o, submodule_estimate_of_analytic_bounds, hs, hr, hG, hu, hu'⟩, z, z', hz, hz', e1⟩ := N.configuration_relation_of_permutations [(1, s), (1, r), (2, G), (3, u), (3, u')]
    (s := j * (i * T ^ 5 + (1 + T) ^ 4 * G ^ 2 * T + h * (s ^ 3 * T + r ^ 3 * T ^ 6 + s * T ^ 5)))
    (y₀ := j * (r ^ 2 + shifted_commutator_sandwich_eq_zero ^ 2 * T * (C.x * C.z) + m * (r ^ 2 * s + r * T)))
    (y₁ := j * (s ^ 2 * T + mul_106 ^ 2 * (C.x * C.z) + m * s ^ 2 * r)) ⟨integral_and_residue_independent, transfer_invariant_valuation_predicate, polynomial_coordinate_error, is_unit_det_of_mem_group, h_arg_1372⟩ extension_set_of_finset
    (by rwa [one_pow, one_mul]) (by gg) (by gg) (by
      obtain ⟨B, _, ψ, hψ⟩ := exists_ball_differentiable_scaled_chart (K := K) (t := t) p0
      have g1 := (hψ _).2 (extension_set_of_finset.weight_lt_of_boundary_bound frame_residual hm)
      have g2 := (hψ _).2 m1
      have lift_compatibility_of_intertwining := (hψ _).2 (hj.trans_lt m1)
      have a0 := congrArg ψ N.two
      have a1 := congrArg ψ hg'
      have a2 := congrArg ψ hn
      have a3 := congrArg ψ hi
      have le_one_sub_inv_mul := congrArg ψ hh'
      have iterate_two_pow_le_ack := congrArg ψ (congrArg₂ (· * ·) hx N.hz)
      rw [← hψ]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 lift_compatibility_of_intertwining a0 a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + ψ m ^ 2 * g2
      have := quartic_congruence_identity two a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack g1 g2
      generalize (ψ s * (1 + ψ T) + 1 * (ψ r - ψ s) * (ψ T + ψ m * ψ s)) ^ 4 = q at this ⊢
      linear_combination ψ j * this + q * lift_compatibility_of_intertwining)
  replace hG : R.Num_100 2 fun v => R.ρ v G := hG
  replace hu : R.Num_100 3 fun v => R.ρ v u := hu
  have h_loc_4924 : R.Num_100 1 fun v => R.T v := submodule_estimate_of_analytic_bounds
  choose d hd spe_100 finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions using fun v => GradedFractionGenerators.filtered_norm_estimate (s := R.ρ v s) (r := R.ρ v r) (g := R.ρ v G) (u := R.ρ v u)
    (u' := R.ρ v u') (R.residue_difference_mem v) (CompatibleValuationFamily.block_mem_lie_algebra_iff (arithmetic_analytic_parametrization_base_change.pow 2) v) (R.nz (arithmetic_analytic_parametrization_base_change.pow 2) (by rw [sum_compl_coordinates_pow_nonneg_1, local_test_mul_left, one_pow]) v) (CompatibleValuationFamily.block_mem_lie_algebra_iff ci v)
    (CompatibleValuationFamily.block_mem_lie_algebra_iff ch v) (hs.1 v) (hr.1 v) (hG.1 v) (hz.1 v) (hz'.1 v) (hu.1 v) (hu'.1 v) (eval_sum_smul_basis R v)
    ((h_loc_16674 R v).symm.trans (eval_sum_smul_basis R v)) (by
      have a1 := R.z ((hj.trans_lt m1).trans_le (exists_compatible_coordinate_lift _)) v
      have a2 := e1 v
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2
      rw [exists_finite_level_representatives, reindex_sum_matrix, sum_mul_vec_smul] at a1
      rwa [mul_right_cancel₀ (GradedFractionGenerators.frame_coeff_ne_zero_of_not_translated (R.residue_difference_mem v)) (show R.ρ v j * R.T v = 1 * R.T v by linear_combination -a1),
        one_mul] at a2) (by
      have := e2 R v
      rwa [map_mul, map_pow, exists_finite_level_representatives] at this)
  obtain ⟨d', cd, hd'⟩ := CompatibleValuationFamily.exists_period_growth_bound (j := 3) (k := 4) (y := fun v => R.T v ^ 2) o submodule_estimate_of_analytic_bounds hd 1 0 (by g_of_lefschetz_and_symmetric_operators o)
    (fun v d b => GradedFractionGenerators.valuation_sq_eq_one_of_small_one_add d b) (hu.congr fun v => (integral_polynomial_hypothesis_of_aux_conditions v).symm)
    (CompatibleValuationFamily.Num_100.congr (y := fun v => R.ρ v G ^ 2 + R.ρ v i) (by g_of_lefschetz_and_symmetric_operators o) fun v => by c2 (R.G v).two, finite_prime_condition_of_max_valuation_diff v)
  obtain ⟨d1, integer_ring_criterion_of_saturation, f1⟩ := cd.coordinate_derivative_of_simple_root two_pos
  obtain ⟨d2, curve_point_bound_of_auxiliary_bounds, f2⟩ := (cd.add ci).coordinate_derivative_of_simple_root two_pos
  have h_le_391 := ho y G d1 d2 exists_residue_unit_generator (left_ne_zero_of_mul (pow_two y ▸ frame_residual)) hg integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds ((R.ker _).2 fun v => by
    have a1 := congrArg (R.ρ v) f1
    have a2 := congrArg (R.ρ v) f2
    have le_one_sub_inv_mul := finite_prime_condition_of_max_valuation_diff v
    rw [hd' v] at le_one_sub_inv_mul
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2 le_one_sub_inv_mul ⊢
    exact sub_eq_zero.2 ((R.G v).eq_of_sq_eq_1 (by c2 (R.G v).two, le_one_sub_inv_mul + R.T v ^ 4 * a1 + a2)))
  have le_one_sub_inv_mul := finite_prime_condition_of_max_valuation_diff R.root
  rw [R.z h_le_391, zero_pow two_ne_zero] at le_one_sub_inv_mul
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := sep 3 R _ _ (hd _) _ (add_mem (hd _) (CompatibleValuationFamily.block_mem_lie_algebra_iff ci _)) le_one_sub_inv_mul.symm
  rw [map_zeta_ratio_inv_action, zero_add] at determinant_product_equations_of_fintype
  refine (max_lt (max_lt ?_ ?_) ?_).ne eL.symm
  · rw [mul_pow]; exact extension_set_of_finset.weight_lt_of_boundary_bound frame_residual ((congrArg o153732 (pow_two G)).trans_lt ((mul_le_left_1 _ _).trans_lt h_le_391))
  · rw [hi]; exact extension_set_of_finset.weight_lt_of_boundary_bound frame_residual (R.period_lt_one_of_vanishing _ ci _ determinant_product_equations_of_fintype)
  · exact (congrArg o153732 hh').trans_lt (extension_set_of_finset.weight_lt_of_boundary_bound frame_residual (R.period_lt_one_of_vanishing _ ch _ (spe_100 R.root)))

end w_arith.ValueGroupArithmetic
