import P.WittCoordinateLift_M26926
import P.AlgebraicRelationOfCofiniteSpecializat_M74198

noncomputable section
namespace w_arith.distance_configuration_condition
open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1 ValueGroupArithmetic

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D E : Derivation K F F} {S : DirectionalValuationData 2 K F D} {f g : F}
theorem derivation_residue_add (a : f ∈ S.wei_121.valuationSubring) (b : g ∈ S.wei_121.valuationSubring) : derivation_residue_set S (f + g) = derivation_residue_set S f + derivation_residue_set S g := derivation_residue_set_add a b
theorem residue_derivation_sub (a : f ∈ S.wei_121.valuationSubring) (b : g ∈ S.wei_121.valuationSubring) : derivation_residue_set S (f - g) = derivation_residue_set S f - derivation_residue_set S g := residue_sub a b
theorem residue_map_monomial_mul (a : f ∈ S.wei_121.valuationSubring) (b : g ∈ S.wei_121.valuationSubring) : derivation_residue_set S (f * g) = derivation_residue_set S f * derivation_residue_set S g := derivation_residue_set_mul a b
theorem residue_pow (a : f ∈ S.wei_121.valuationSubring) (n : ℕ) : derivation_residue_set S (f ^ n) = derivation_residue_set S f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, residue_action_one]
  | succ n ih => rw [pow_succ, pow_succ, residue_map_monomial_mul (pow_mem a n) a, ih]
theorem residue_derivation_two : derivation_residue_set S 2 = 0 := residue_eq_zero_of_weight_lt_one ae_smul_norm_le_of_kernel_ne_zero
theorem valuation_extension_from_projection : derivation_residue_set S 0 = 0 := residue_eq_zero_of_weight_lt_one (by simp)
theorem transcendence_tower_criterion : (2 : complex_embedding_condition S) = 0 := by
  rw [← one_add_one_eq_two, ← residue_action_one, ← derivation_residue_add (one_mem _) (one_mem _), one_add_one_eq_two, residue_derivation_two]
theorem sum_squares_mem_pow {w : Valuation F Γ} (a : w (f ^ 2) ≤ 1) : f ∈ w.valuationSubring :=
  (pow_le_one_iff_of_nonneg (a := w f) zero_le' two_ne_zero).1 ((map_pow _ _ _).symm.trans_le a)
variable [CharZero F] {δ q : F → F} (ap : WeightedFiberEstimate 2 S.wei_121 δ) (fr : QuadraticValuationEstimates S.wei_121 δ q)
omit [CharZero F] in
include fr in
theorem map_mem_valuation_subring_of_mem (a : f ∈ S.wei_121.valuationSubring) : q f ∈ S.wei_121.valuationSubring := (fr.bound f).trans (pow_le_one' a 2)
include ap fr
theorem residue_set_add_bound (a : f ∈ S.wei_121.valuationSubring) (b : g ∈ S.wei_121.valuationSubring) : ∃ r ∈ S.wei_121.valuationSubring,
    δ (f + g) = δ f + δ g + 2 * r ∧ derivation_residue_set S r ^ 2 = derivation_residue_set S (q (f + g)) + derivation_residue_set S (q f) + derivation_residue_set S (q g) + derivation_residue_set S f * derivation_residue_set S g := by
  obtain ⟨r, hr, e⟩ := matrix_condition_transport ap (z := 1) (a.trans_eq S.wei_121.map_one.symm) (b.trans_eq S.wei_121.map_one.symm)
  have h := residue_eq_zero_of_weight_lt_one ((fr.add f g).trans_lt (mul_lt_one_of_lt_of_le ae_smul_norm_le_of_kernel_ne_zero (pow_le_one' (max_le a b) 2)))
  have := map_mem_valuation_subring_of_mem fr a; have := map_mem_valuation_subring_of_mem fr b; have := map_mem_valuation_subring_of_mem fr (add_mem a b)
  rw [show (δ (f + g) - δ f - δ g) / 2 = r by linear_combination e / 2] at h
  simp (disch := vr) only [derivation_residue_add, residue_derivation_sub, residue_map_monomial_mul, residue_pow, residue_derivation_two, valuation_extension_from_projection, residue_action_one] at h
  exact ⟨r, hr, by linear_combination e, by c2 (transcendence_tower_criterion (S := S)), h⟩
theorem exists_leibniz_correction (a : f ∈ S.wei_121.valuationSubring) (b : g ∈ S.wei_121.valuationSubring) : ∃ r ∈ S.wei_121.valuationSubring,
    δ (f * g) = f * δ g + g * δ f + 2 * r ∧
      derivation_residue_set S r ^ 2 = derivation_residue_set S (q (f * g)) + derivation_residue_set S f ^ 2 * derivation_residue_set S (q g) + derivation_residue_set S g ^ 2 * derivation_residue_set S (q f) := by
  obtain ⟨r, hr, e⟩ : ∃ r ∈ S.wei_121.valuationSubring, δ (f * g) = f * δ g + g * δ f + 2 * r := by
    obtain ⟨r, hr, e⟩ := derivation_bound_of_indicator_decomposition ap f g
    exact ⟨f * g * r, by vr, by linear_combination e⟩
  have h := residue_eq_zero_of_weight_lt_one ((fr.mul f g).trans_lt (mul_lt_one_of_lt_of_le ae_smul_norm_le_of_kernel_ne_zero (pow_le_one' (mul_le_one' a b) 2)))
  have := map_mem_valuation_subring_of_mem fr a; have := map_mem_valuation_subring_of_mem fr b; have := map_mem_valuation_subring_of_mem fr (mul_mem a b)
  rw [show (δ (f * g) - f * δ g - g * δ f) / 2 = r by linear_combination e / 2] at h
  simp (disch := vr) only [derivation_residue_add, residue_derivation_sub, residue_map_monomial_mul, residue_pow, residue_derivation_two, valuation_extension_from_projection, residue_action_one] at h
  exact ⟨r, hr, e, by c2 (transcendence_tower_criterion (S := S)), h⟩
theorem exists_integral_derivative_remainder {s t n k : F} (a : g ∈ S.wei_121.valuationSubring) (b : t ∈ S.wei_121.valuationSubring)
    (c : k ∈ S.wei_121.valuationSubring) (hs : s * s = t) (hk : 2 * s * δ s = n + 2 * k) : ∃ r ∈ S.wei_121.valuationSubring,
    δ (g * t) = g * n + t * δ g + 2 * r ∧
      derivation_residue_set S r ^ 2 = derivation_residue_set S (q (g * t)) + derivation_residue_set S t ^ 2 * derivation_residue_set S (q g) + derivation_residue_set S g ^ 2 * derivation_residue_set S k ^ 2 := by
  have scheme_over_field : s ∈ S.wei_121.valuationSubring := sum_squares_mem_pow (by rw [pow_two, hs]; exact b)
  obtain ⟨r, hr, e1, e2⟩ := exists_leibniz_correction ap fr a b
  obtain ⟨r', hr', spe_100, finite_prime_condition_of_max_valuation_diff⟩ := exists_leibniz_correction ap fr scheme_over_field scheme_over_field
  rw [hs] at spe_100 finite_prime_condition_of_max_valuation_diff
  refine ⟨r + g * (k + r'), by vr, by linear_combination e1 + g * spe_100 + g * hk, ?_⟩
  simp (disch := vr) only [derivation_residue_add, residue_derivation_sub, residue_map_monomial_mul, residue_pow, residue_derivation_two, valuation_extension_from_projection, residue_action_one]
  c2 (transcendence_tower_criterion (S := S)), e2 + derivation_residue_set S g ^ 2 * finite_prime_condition_of_max_valuation_diff
variable {u θ η s k : Fin 4 → F} (h : WittCoordinateLift E u θ η S.wei_121 1) (hz : S.wei_121 (1 ^ 7 * hypersurface_coefficient_family E u θ) ≤ S.wei_121 8)
  (hs : ∀ i, s i * s i = θ i - θ 3 ∧ 2 * s i * δ (s i) = η i - η 3 + 2 * k i ∧ k i ∈ S.wei_121.valuationSubring)
  (hH : S.wei_121 (gram_form_eq_quadratic_of_sum E δ q (bilinear_mem_span_of_mem_span u 0) (bilinear_mem_span_of_mem_span u 1)) < 1 ∧ S.wei_121 (gram_form_eq_quadratic_of_sum E δ q (bilinear_mem_span_of_mem_span u 1) (bilinear_mem_span_of_mem_span u 2)) < 1)
omit ap fr [CharZero F] in
include h in
theorem valuation_comparison_of_transcendental : (∀ i, S.wei_121 (bilinear_mem_span_of_mem_span u i) = 1) ∧ ∀ i, i ≠ 3 → S.wei_121 (zero_free_polydisc_iff_ring_bifiltration E u θ i 3) ≤ S.wei_121 2 ∧ S.wei_121 (mul_vec_mem_valuation_ring E u i 3) = 1 ∧
    derivation_residue_set S (mul_vec_mem_valuation_ring E u i 3) = derivation_residue_set S (θ i - θ 3) := by
  refine ⟨exists_admissible_scale_index (by simpa using h.exists_uniform_factorial_threshold) h.g1 h.g2 (by simp [bilinear_mem_span_of_mem_span, h.ne]), fun i hi => ?_⟩
  have a : S.wei_121 (zero_free_polydisc_iff_ring_bifiltration E u θ i 3) ≤ S.wei_121 2 := exists_admissible_scale_index (P := fun i => S.wei_121 (zero_free_polydisc_iff_ring_bifiltration E u θ i 3) ≤ S.wei_121 2) (by simpa using h.ad_sq_sub_two_i_smul_ad_eq_zero)
    h.p1 h.p2 (by simp [zero_free_polydisc_iff_ring_bifiltration, mul_vec_mem_valuation_ring]) i
  have b := finite_criterion_of_number_field h.two (h.un i 3 hi) a
  exact ⟨a, b, (mem_residue_set_iff_conjugate b.le (h.un i 3 hi).le).2 (a.trans_lt h.two)⟩
omit ap in
include h in
theorem weighted_minor_identity_1 {i j : Fin 4} (hi : i ≠ 3) (hj : j ≠ 3) (H : S.wei_121 (gram_form_eq_quadratic_of_sum E δ q (bilinear_mem_span_of_mem_span u i) (bilinear_mem_span_of_mem_span u j)) < 1) :
    ∃ r ∈ S.wei_121.valuationSubring, weighted_polynomial_submodule_of_lattice_pairs E u θ η δ i * mul_vec_mem_valuation_ring E u j 3 - weighted_polynomial_submodule_of_lattice_pairs E u θ η δ j * mul_vec_mem_valuation_ring E u i 3 = 2 * r ∧
      derivation_residue_set S r ^ 2 = derivation_residue_set S (q (bilinear_mem_span_of_mem_span u i) * (bilinear_mem_span_of_mem_span u i)⁻¹ ^ 2) * derivation_residue_set S (θ j - θ 3) ^ 2 +
        derivation_residue_set S (q (bilinear_mem_span_of_mem_span u j) * (bilinear_mem_span_of_mem_span u j)⁻¹ ^ 2) * derivation_residue_set S (θ i - θ 3) ^ 2 + derivation_residue_set S (θ i - θ 3) * derivation_residue_set S (θ j - θ 3) := by
  obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := valuation_comparison_of_transcendental h
  have a : ∀ i, q (bilinear_mem_span_of_mem_span u i) * (bilinear_mem_span_of_mem_span u i)⁻¹ ^ 2 ∈ S.wei_121.valuationSubring := fun i =>
    mul_mem (map_mem_valuation_subring_of_mem fr (u1 i).le) (pow_mem (exists_inverse_with_denominator_1 (u1 i)) 2)
  have a1 := a i
  have a2 := a j
  have evr_100 : mul_vec_mem_valuation_ring E u i 3 ∈ S.wei_121.valuationSubring := (mem_subfield_of_algebraic_sequence i hi).2.1.le
  have blm_100 : mul_vec_mem_valuation_ring E u j 3 ∈ S.wei_121.valuationSubring := (mem_subfield_of_algebraic_sequence j hj).2.1.le
  rw [gram_form_eq_quadratic_of_sum, h.toIsHypersurfacePresentation.exists_commuting_adjoint_operator, h.toIsHypersurfacePresentation.exists_commuting_adjoint_operator, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow] at H
  rw [← (mem_subfield_of_algebraic_sequence i hi).2.2, ← (mem_subfield_of_algebraic_sequence j hj).2.2]
  generalize q (bilinear_mem_span_of_mem_span u i) * (bilinear_mem_span_of_mem_span u i)⁻¹ ^ 2 = x at *
  generalize q (bilinear_mem_span_of_mem_span u j) * (bilinear_mem_span_of_mem_span u j)⁻¹ ^ 2 = y at *
  have h_loc_9903 : sec_103 E δ (bilinear_mem_span_of_mem_span u i) (bilinear_mem_span_of_mem_span u j) ∈ S.wei_121.valuationSubring := sum_squares_mem_pow (by
    exact (congrArg S.wei_121 (by ring)).trans_le (S.wei_121.map_sub_le H.le
      (show x * mul_vec_mem_valuation_ring E u j 3 ^ 2 + y * mul_vec_mem_valuation_ring E u i 3 ^ 2 + mul_vec_mem_valuation_ring E u i 3 * mul_vec_mem_valuation_ring E u j 3 ∈ S.wei_121.valuationSubring by vr)))
  have H' := residue_eq_zero_of_weight_lt_one H
  simp (disch := vr) only [derivation_residue_add, residue_derivation_sub, residue_map_monomial_mul, residue_pow, residue_derivation_two, valuation_extension_from_projection, residue_action_one] at H'
  refine ⟨_, h_loc_9903, ?_, by c2 (transcendence_tower_criterion (S := S)), H'⟩
  have := h.toIsHypersurfacePresentation.symmetric_shear_conjugation i; have := h.toIsHypersurfacePresentation.symmetric_shear_conjugation j
  simp only [sec_103, symbol, weighted_polynomial_submodule_of_lattice_pairs, h.toIsHypersurfacePresentation.period_growth_condition_1]
  generalize matrix_scalar E u θ η δ / intertwining_condition E u = ρ
  field_simp; ring
include h hz hs
theorem rank_correction_bound : ∃ r ∈ S.wei_121.valuationSubring, bilinear_mem_span_of_mem_span u 0 * NondegenerateAdjointRepresentation E u θ η δ * (intertwining_condition E u)⁻¹ +
    mul_vec_mem_valuation_ring E u 0 3 * bilinear_mem_span_of_mem_span u 0 * weighted_polynomial_submodule_of_lattice_pairs E u θ η δ 0 + mul_vec_mem_valuation_ring E u 1 3 * bilinear_mem_span_of_mem_span u 1 * weighted_polynomial_submodule_of_lattice_pairs E u θ η δ 1 + mul_vec_mem_valuation_ring E u 2 3 * bilinear_mem_span_of_mem_span u 2 * weighted_polynomial_submodule_of_lattice_pairs E u θ η δ 2 = 2 * r ∧
    derivation_residue_set S r ^ 2 = derivation_residue_set S (bilinear_mem_span_of_mem_span u 0) * derivation_residue_set S (θ 0 - θ 3) * (derivation_residue_set S (bilinear_mem_span_of_mem_span u 1) * derivation_residue_set S (θ 1 - θ 3)) +
      (derivation_residue_set S (bilinear_mem_span_of_mem_span u 0) * derivation_residue_set S (θ 0 - θ 3) + derivation_residue_set S (bilinear_mem_span_of_mem_span u 1) * derivation_residue_set S (θ 1 - θ 3)) * (derivation_residue_set S (bilinear_mem_span_of_mem_span u 2) * derivation_residue_set S (θ 2 - θ 3)) +
      derivation_residue_set S (θ 0 - θ 3) ^ 2 * derivation_residue_set S (q (bilinear_mem_span_of_mem_span u 0)) + derivation_residue_set S (θ 1 - θ 3) ^ 2 * derivation_residue_set S (q (bilinear_mem_span_of_mem_span u 1)) +
      derivation_residue_set S (θ 2 - θ 3) ^ 2 * derivation_residue_set S (q (bilinear_mem_span_of_mem_span u 2)) + derivation_residue_set S (bilinear_mem_span_of_mem_span u 0) ^ 2 * derivation_residue_set S (k 0) ^ 2 + derivation_residue_set S (bilinear_mem_span_of_mem_span u 1) ^ 2 * derivation_residue_set S (k 1) ^ 2 +
      derivation_residue_set S (bilinear_mem_span_of_mem_span u 2) ^ 2 * derivation_residue_set S (k 2) ^ 2 := by
  obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := valuation_comparison_of_transcendental h
  have symmetric_shear_conjugation : bilinear_mem_span_of_mem_span u 0 ∈ S.wei_121.valuationSubring := (u1 0).le
  have g1 : bilinear_mem_span_of_mem_span u 1 ∈ S.wei_121.valuationSubring := (u1 1).le
  have g2 : bilinear_mem_span_of_mem_span u 2 ∈ S.wei_121.valuationSubring := (u1 2).le
  have t0 : θ 0 - θ 3 ∈ S.wei_121.valuationSubring := (h.un 0 3 (by decide)).le
  have t1 : θ 1 - θ 3 ∈ S.wei_121.valuationSubring := (h.un 1 3 (by decide)).le
  have t2 : θ 2 - θ 3 ∈ S.wei_121.valuationSubring := (h.un 2 3 (by decide)).le
  obtain ⟨tendsto_inv_pow_at_top_zero, _, a0, exi_122⟩ := exists_integral_derivative_remainder ap fr symmetric_shear_conjugation t0 (hs 0).2.2 (hs 0).1 (hs 0).2.1
  obtain ⟨r1, _, a1, evr_100⟩ := exists_integral_derivative_remainder ap fr g1 t1 (hs 1).2.2 (hs 1).1 (hs 1).2.1
  obtain ⟨r2, _, a2, blm_100⟩ := exists_integral_derivative_remainder ap fr g2 t2 (hs 2).2.2 (hs 2).1 (hs 2).2.1
  obtain ⟨add_le_mul_add_div, _, a3, def_100⟩ := residue_set_add_bound ap fr (mul_mem symmetric_shear_conjugation t0) (mul_mem g1 t1)
  obtain ⟨mul_pow_add_sq_le, _, le_one_sub_inv_mul, par_102⟩ := residue_set_add_bound ap fr (add_mem (mul_mem symmetric_shear_conjugation t0) (mul_mem g1 t1)) (mul_mem g2 t2)
  have p : ∀ i, i ≠ 3 → S.wei_121 (bilinear_mem_span_of_mem_span u i * zero_free_polydisc_iff_ring_bifiltration E u θ i 3) ≤ S.wei_121 2 ∧ ∃ r ∈ S.wei_121.valuationSubring, δ (bilinear_mem_span_of_mem_span u i * zero_free_polydisc_iff_ring_bifiltration E u θ i 3) =
      bilinear_mem_span_of_mem_span u i * δ (zero_free_polydisc_iff_ring_bifiltration E u θ i 3) + zero_free_polydisc_iff_ring_bifiltration E u θ i 3 * δ (bilinear_mem_span_of_mem_span u i) + 4 * r := fun i hi => by
    have c : S.wei_121 (bilinear_mem_span_of_mem_span u i * zero_free_polydisc_iff_ring_bifiltration E u θ i 3) ≤ S.wei_121 2 := by rw [map_mul, u1, one_mul]; exact (mem_subfield_of_algebraic_sequence i hi).1
    obtain ⟨r, hr, e⟩ := derivation_bound_of_indicator_decomposition ap (bilinear_mem_span_of_mem_span u i) (zero_free_polydisc_iff_ring_bifiltration E u θ i 3)
    obtain ⟨r', hr', e'⟩ := dvd_of_common_eval_zero c
    exact ⟨c, r' * r, mul_mem hr' hr, by linear_combination e + 2 * r * e'⟩
  obtain ⟨p0, s0, _, c0⟩ := p 0 (by decide)
  obtain ⟨p1, s1, _, c1⟩ := p 1 (by decide)
  obtain ⟨p2, s2, _, h_loc_22604⟩ := p 2 (by decide)
  have projection_eq_of_bracket_eq_zero := S.wei_121.map_add_le p0 p1
  have transpose_mul_form_eq_form_mul := S.wei_121.map_add_le projection_eq_of_bracket_eq_zero p2
  have function_subring_on : S.wei_121 (gaussian_twist_jet E u) ≤ S.wei_121 2 := by simpa using h.function_subring_on
  obtain ⟨mul_vec_eq_zero_of_det_ne_zero, _, curve_point_vanishing_of_fiber_hypotheses⟩ := matrix_condition_transport ap p0 p1
  obtain ⟨determinant_product_equations_of_pos, _, integer_ring_criterion_of_saturation⟩ := matrix_condition_transport ap projection_eq_of_bracket_eq_zero p2
  obtain ⟨det_102, _, curve_point_bound_of_auxiliary_bounds⟩ := neg_error_mem_double ap transpose_mul_form_eq_form_mul
  obtain ⟨dominates_ackermann_of_graded_generators, _, valuation_extension_of_approximation⟩ := matrix_condition_transport ap function_subring_on h.p1
  obtain ⟨inv_seven_mem_valuation_subring, _, polynomial_reduction_of_finite_count⟩ := exists_integral_sub_error ap (S.wei_121.map_add_le function_subring_on h.p1) h.p2
  rw [← h.toIsHypersurfacePresentation.translated_term_eq_add_sub] at polynomial_reduction_of_finite_count
  have h_loc_16674 : -(bilinear_mem_span_of_mem_span u 0 * zero_free_polydisc_iff_ring_bifiltration E u θ 0 3 + bilinear_mem_span_of_mem_span u 1 * zero_free_polydisc_iff_ring_bifiltration E u θ 1 3 + bilinear_mem_span_of_mem_span u 2 * zero_free_polydisc_iff_ring_bifiltration E u θ 2 3) =
      bilinear_mem_span_of_mem_span u 0 * (θ 0 - θ 3) + bilinear_mem_span_of_mem_span u 1 * (θ 1 - θ 3) + bilinear_mem_span_of_mem_span u 2 * (θ 2 - θ 3) := by
    simp only [zero_free_polydisc_iff_ring_bifiltration]; linear_combination -h.toIsHypersurfacePresentation.intertwine_and_conjugate_hom
  rw [← Valuation.map_neg, h_loc_16674] at transpose_mul_form_eq_form_mul
  rw [h_loc_16674] at curve_point_bound_of_auxiliary_bounds
  rw [residue_eq_zero_of_weight_lt_one ((fr.bound _).trans_lt (pow_lt_one₀ zero_le' (transpose_mul_form_eq_form_mul.trans_lt h.two) two_ne_zero))] at par_102
  have M0 : intertwining_condition E u ≠ 0 := fun z => by simpa [z] using h.FreeGradedGenerators hz
  refine ⟨2 * (det_102 - determinant_product_equations_of_pos - mul_vec_eq_zero_of_det_ne_zero - s0 - s1 - s2 - bilinear_mem_span_of_mem_span u 0 * (dominates_ackermann_of_graded_generators + inv_seven_mem_valuation_subring)) - (tendsto_inv_pow_at_top_zero + r1 + r2 + add_le_mul_add_div + mul_pow_add_sq_le), by vr, ?_, ?_⟩
  · have e : bilinear_mem_span_of_mem_span u 0 * (δ (gaussian_twist_jet E u) + derivative_transformed_section E u θ η δ 1 3 - derivative_transformed_section E u θ η δ 2 3) + bilinear_mem_span_of_mem_span u 1 * derivative_transformed_section E u θ η δ 1 3 +
        bilinear_mem_span_of_mem_span u 2 * derivative_transformed_section E u θ η δ 2 3 + mul_vec_mem_valuation_ring E u 0 3 * δ (bilinear_mem_span_of_mem_span u 0) + mul_vec_mem_valuation_ring E u 1 3 * δ (bilinear_mem_span_of_mem_span u 1) + mul_vec_mem_valuation_ring E u 2 3 * δ (bilinear_mem_span_of_mem_span u 2) =
        2 * (2 * (det_102 - determinant_product_equations_of_pos - mul_vec_eq_zero_of_det_ne_zero - s0 - s1 - s2 - bilinear_mem_span_of_mem_span u 0 * (dominates_ackermann_of_graded_generators + inv_seven_mem_valuation_subring)) - (tendsto_inv_pow_at_top_zero + r1 + r2 + add_le_mul_add_div + mul_pow_add_sq_le)) := by
      have o : ∀ i, mul_vec_mem_valuation_ring E u i 3 = zero_free_polydisc_iff_ring_bifiltration E u θ i 3 + (θ i - θ 3) := fun i => by rw [zero_free_polydisc_iff_ring_bifiltration]; ring
      simp only [derivative_transformed_section, o]
      linear_combination curve_point_bound_of_auxiliary_bounds - integer_ring_criterion_of_saturation - curve_point_vanishing_of_fiber_hypotheses - c0 - c1 - h_loc_22604 - bilinear_mem_span_of_mem_span u 0 * (valuation_extension_of_approximation + polynomial_reduction_of_finite_count + h.exists_unique_adic_variable_lift) - (a0 + a1 + a2 + a3 + le_one_sub_inv_mul)
    have complex_linear_part_basis : ∀ i, bilinear_mem_span_of_mem_span u i * weighted_polynomial_submodule_of_lattice_pairs E u θ η δ i = δ (bilinear_mem_span_of_mem_span u i) - matrix_scalar E u θ η δ * (intertwining_condition E u)⁻¹ * mul_vec_mem_valuation_ring E u i 3 * bilinear_mem_span_of_mem_span u i := fun i => by
      have := h.toIsHypersurfacePresentation.symmetric_shear_conjugation i
      rw [weighted_polynomial_submodule_of_lattice_pairs]; field_simp
    have eL : intertwining_condition E u * (bilinear_mem_span_of_mem_span u 0 * (δ (gaussian_twist_jet E u) + derivative_transformed_section E u θ η δ 1 3 - derivative_transformed_section E u θ η δ 2 3) + bilinear_mem_span_of_mem_span u 1 * derivative_transformed_section E u θ η δ 1 3 +
        bilinear_mem_span_of_mem_span u 2 * derivative_transformed_section E u θ η δ 2 3) = bilinear_mem_span_of_mem_span u 0 * NondegenerateAdjointRepresentation E u θ η δ - matrix_scalar E u θ η δ *
        (bilinear_mem_span_of_mem_span u 0 * mul_vec_mem_valuation_ring E u 0 3 ^ 2 + bilinear_mem_span_of_mem_span u 1 * mul_vec_mem_valuation_ring E u 1 3 ^ 2 + bilinear_mem_span_of_mem_span u 2 * mul_vec_mem_valuation_ring E u 2 3 ^ 2) := by
      rw [NondegenerateAdjointRepresentation]
      generalize δ (gaussian_twist_jet E u) = dg
      simp only [matrix_scalar, intertwining_condition, exists_integral_commutator_expansion, gaussian_twist_jet, map_add, map_sub]
      linear_combination (mul_vec_mem_valuation_ring E u 1 3 * derivative_transformed_section E u θ η δ 2 3 - mul_vec_mem_valuation_ring E u 2 3 * derivative_transformed_section E u θ η δ 1 3) * h.toIsHypersurfacePresentation.weighted_growth_inequality +
        (derivative_transformed_section E u θ η δ 1 3 * E (mul_vec_mem_valuation_ring E u 2 3) - derivative_transformed_section E u θ η δ 2 3 * E (mul_vec_mem_valuation_ring E u 1 3)) * h.toIsHypersurfacePresentation.intertwine_and_conjugate_hom
    linear_combination e + mul_vec_mem_valuation_ring E u 0 3 * complex_linear_part_basis 0 + mul_vec_mem_valuation_ring E u 1 3 * complex_linear_part_basis 1 + mul_vec_mem_valuation_ring E u 2 3 * complex_linear_part_basis 2 - (intertwining_condition E u)⁻¹ * eL +
      (bilinear_mem_span_of_mem_span u 0 * (δ (gaussian_twist_jet E u) + derivative_transformed_section E u θ η δ 1 3 - derivative_transformed_section E u θ η δ 2 3) + bilinear_mem_span_of_mem_span u 1 * derivative_transformed_section E u θ η δ 1 3 +
        bilinear_mem_span_of_mem_span u 2 * derivative_transformed_section E u θ η δ 2 3) * mul_inv_cancel₀ M0
  · generalize θ 0 - θ 3 = x0, θ 1 - θ 3 = x1, θ 2 - θ 3 = deformed_anticommutator at *
    simp (disch := vr) only [derivation_residue_add, residue_derivation_sub, residue_map_monomial_mul, residue_pow, residue_derivation_two, valuation_extension_from_projection, residue_action_one] at def_100 par_102 ⊢
    c2 (transcendence_tower_criterion (S := S)), exi_122 + evr_100 + blm_100 + def_100 + par_102
omit ap fr hz hs [CharZero F] in
theorem exists_branched_fibers_and_pullback : ∃ z, derivation_residue_set S (θ 0 - θ 3) = derivation_residue_set S (θ 1 - θ 3) + derivation_residue_set S (θ 2 - θ 3) ∧
    ∀ i, i ≠ 3 → derivation_residue_set S (θ i - θ 3) ≠ 0 ∧ derivation_residue_set S (bilinear_mem_span_of_mem_span u i) = 1 + derivation_residue_set S (θ i - θ 3) * z := by
  obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := valuation_comparison_of_transcendental h
  have two := transcendence_tower_criterion (S := S)
  have n : ∀ i, i ≠ 3 → derivation_residue_set S (θ i - θ 3) ≠ 0 := fun i hi z => ((residue_eq_zero_iff_lt_one (h.un i 3 hi).le).1 z).ne (h.un i 3 hi)
  have symmetric_shear_conjugation : bilinear_mem_span_of_mem_span u 0 ∈ S.wei_121.valuationSubring := (u1 0).le
  have g1 : bilinear_mem_span_of_mem_span u 1 ∈ S.wei_121.valuationSubring := (u1 1).le
  have g2 : bilinear_mem_span_of_mem_span u 2 ∈ S.wei_121.valuationSubring := (u1 2).le
  have zero_dependent_over_transport : mul_vec_mem_valuation_ring E u 0 3 ∈ S.wei_121.valuationSubring := (mem_subfield_of_algebraic_sequence 0 (by decide)).2.1.le
  have def_101 : mul_vec_mem_valuation_ring E u 1 3 ∈ S.wei_121.valuationSubring := h.determinant_equations_of_local_bounds.le
  have ist_100 : mul_vec_mem_valuation_ring E u 2 3 ∈ S.wei_121.valuationSubring := h.evr_100.le
  have a0 := congrArg (derivation_residue_set S) h.toIsHypersurfacePresentation.tendsto_inv_pow_at_top_zero
  have a1 := congrArg (derivation_residue_set S) h.toIsHypersurfacePresentation.intertwine_and_conjugate_hom
  have a2 := residue_sub (h.un 1 3 (by decide)).le (h.un 2 3 (by decide)).le
  rw [show θ 1 - θ 3 - (θ 2 - θ 3) = θ 0 - θ 3 by linear_combination -h.exists_rational_intertwiner_of_weight_vanishing] at a2
  simp (disch := vr) only [derivation_residue_add, residue_derivation_sub, residue_map_monomial_mul, residue_pow, residue_derivation_two, valuation_extension_from_projection, residue_action_one] at a0 a1
  rw [(mem_subfield_of_algebraic_sequence 0 (by decide)).2.2, (mem_subfield_of_algebraic_sequence 1 (by decide)).2.2, (mem_subfield_of_algebraic_sequence 2 (by decide)).2.2] at a1
  obtain ⟨z, hz⟩ : ∃ z, derivation_residue_set S (bilinear_mem_span_of_mem_span u 1) = 1 + derivation_residue_set S (θ 1 - θ 3) * z :=
    ⟨(derivation_residue_set S (bilinear_mem_span_of_mem_span u 1) - 1) / derivation_residue_set S (θ 1 - θ 3), by rw [mul_div_cancel₀ _ (n 1 (by decide))]; ring⟩
  have e2 : derivation_residue_set S (bilinear_mem_span_of_mem_span u 2) = 1 + derivation_residue_set S (θ 2 - θ 3) * z := mul_left_cancel₀ (n 1 (by decide)) (by
    c2 two, a1 + derivation_residue_set S (bilinear_mem_span_of_mem_span u 0) * a2 + (derivation_residue_set S (θ 1 - θ 3) + derivation_residue_set S (θ 2 - θ 3)) * a0 + derivation_residue_set S (θ 2 - θ 3) * hz)
  exact ⟨z, by c2 two, a2, fun i hi => ⟨n i hi, exists_admissible_scale_index (P := fun i => i ≠ 3 → derivation_residue_set S (bilinear_mem_span_of_mem_span u i) = 1 + derivation_residue_set S (θ i - θ 3) * z)
    (fun _ => by c2 two, a0 + hz + e2 + z * a2) (fun _ => hz) (fun _ => e2) (fun c => (c rfl).elim) i hi⟩⟩
include hH
theorem ideal_height_bound_of_extension {y : F} {z : complex_embedding_condition S} (e0 : derivation_residue_set S (θ 0 - θ 3) = derivation_residue_set S (θ 1 - θ 3) + derivation_residue_set S (θ 2 - θ 3))
    (specialize_integer_variables : ∀ i, i ≠ 3 → derivation_residue_set S (θ i - θ 3) ≠ 0 ∧ derivation_residue_set S (bilinear_mem_span_of_mem_span u i) = 1 + derivation_residue_set S (θ i - θ 3) * z)
    (h2 : 2 * y ∈ S.wei_121.valuationSubring) (hL : NondegenerateAdjointRepresentation E u θ η δ * y ∈ S.wei_121.valuationSubring)
    (hA : weighted_polynomial_submodule_of_lattice_pairs E u θ η δ 1 * y ∈ S.wei_121.valuationSubring) :
    (derivation_residue_set S (θ 1 - θ 3) * derivation_residue_set S (bilinear_mem_span_of_mem_span u 0) * derivation_residue_set S (NondegenerateAdjointRepresentation E u θ η δ * y) * derivation_residue_set S (intertwining_condition E u)⁻¹) ^ 2 =
      z ^ 2 * ((derivation_residue_set S (θ 0 - θ 3) * derivation_residue_set S (θ 1 - θ 3) * derivation_residue_set S (θ 2 - θ 3)) ^ 2 *
        (derivation_residue_set S (weighted_polynomial_submodule_of_lattice_pairs E u θ η δ 1 * y) ^ 2 + derivation_residue_set S (2 * y) ^ 2 * derivation_residue_set S (q (bilinear_mem_span_of_mem_span u 1) * (bilinear_mem_span_of_mem_span u 1)⁻¹ ^ 2))) +
      (derivation_residue_set S (2 * y) * derivation_residue_set S (θ 1 - θ 3)) ^ 2 * (derivation_residue_set S (θ 0 - θ 3) * derivation_residue_set S (θ 1 - θ 3) * derivation_residue_set S (θ 2 - θ 3) *
        (z + derivation_residue_set S (θ 1 - θ 3) * z ^ 2) + (derivation_residue_set S (k 0) * derivation_residue_set S (bilinear_mem_span_of_mem_span u 0) + derivation_residue_set S (k 1) * derivation_residue_set S (bilinear_mem_span_of_mem_span u 1) +
          derivation_residue_set S (k 2) * derivation_residue_set S (bilinear_mem_span_of_mem_span u 2)) ^ 2) := by
  obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := valuation_comparison_of_transcendental h
  obtain ⟨r, _, a, b⟩ := rank_correction_bound ap fr h hz hs
  obtain ⟨r1, _, a1, evr_100⟩ := weighted_minor_identity_1 (η := η) fr h (by decide) (by decide) hH.1
  obtain ⟨r2, _, a2, blm_100⟩ := weighted_minor_identity_1 (η := η) fr h (by decide) (by decide) hH.2
  have eq : ∀ i, derivation_residue_set S (q (bilinear_mem_span_of_mem_span u i)) = derivation_residue_set S (bilinear_mem_span_of_mem_span u i) ^ 2 * derivation_residue_set S (q (bilinear_mem_span_of_mem_span u i) * (bilinear_mem_span_of_mem_span u i)⁻¹ ^ 2) := fun i => by
    have := h.toIsHypersurfacePresentation.symmetric_shear_conjugation i
    rw [← residue_pow (u1 i).le, ← residue_map_monomial_mul (pow_mem (u1 i).le 2) (mul_mem (map_mem_valuation_subring_of_mem fr (u1 i).le) (pow_mem (exists_inverse_with_denominator_1 (u1 i)) 2))]
    congr 1; field_simp
  have symmetric_shear_conjugation : bilinear_mem_span_of_mem_span u 0 ∈ S.wei_121.valuationSubring := (u1 0).le
  have g1 : bilinear_mem_span_of_mem_span u 1 ∈ S.wei_121.valuationSubring := (u1 1).le
  have g2 : bilinear_mem_span_of_mem_span u 2 ∈ S.wei_121.valuationSubring := (u1 2).le
  have zero_dependent_over_transport : mul_vec_mem_valuation_ring E u 0 3 ∈ S.wei_121.valuationSubring := (mem_subfield_of_algebraic_sequence 0 (by decide)).2.1.le
  have def_101 : mul_vec_mem_valuation_ring E u 1 3 ∈ S.wei_121.valuationSubring := h.determinant_equations_of_local_bounds.le
  have ist_100 : mul_vec_mem_valuation_ring E u 2 3 ∈ S.wei_121.valuationSubring := h.evr_100.le
  have h_iff_61 := exists_inverse_with_denominator_1 (h.FreeGradedGenerators hz)
  have c := congrArg (derivation_residue_set S) (show mul_vec_mem_valuation_ring E u 1 3 * bilinear_mem_span_of_mem_span u 0 * (NondegenerateAdjointRepresentation E u θ η δ * y) * (intertwining_condition E u)⁻¹ =
    2 * y * (mul_vec_mem_valuation_ring E u 1 3 * r - mul_vec_mem_valuation_ring E u 0 3 * bilinear_mem_span_of_mem_span u 0 * r1 + mul_vec_mem_valuation_ring E u 2 3 * bilinear_mem_span_of_mem_span u 2 * r2) - weighted_polynomial_submodule_of_lattice_pairs E u θ η δ 1 * y *
      (mul_vec_mem_valuation_ring E u 0 3 ^ 2 * bilinear_mem_span_of_mem_span u 0 + mul_vec_mem_valuation_ring E u 1 3 ^ 2 * bilinear_mem_span_of_mem_span u 1 + mul_vec_mem_valuation_ring E u 2 3 ^ 2 * bilinear_mem_span_of_mem_span u 2) by
    linear_combination y * (mul_vec_mem_valuation_ring E u 1 3 * a - mul_vec_mem_valuation_ring E u 0 3 * bilinear_mem_span_of_mem_span u 0 * a1 + mul_vec_mem_valuation_ring E u 2 3 * bilinear_mem_span_of_mem_span u 2 * a2))
  generalize 2 * y = x1, NondegenerateAdjointRepresentation E u θ η δ * y = deformed_anticommutator, weighted_polynomial_submodule_of_lattice_pairs E u θ η δ 1 * y = cubic_parameter_bound at *
  simp (disch := vr) only [derivation_residue_add, residue_derivation_sub, residue_map_monomial_mul, residue_pow, residue_derivation_two, valuation_extension_from_projection, residue_action_one] at c
  rw [(mem_subfield_of_algebraic_sequence 0 (by decide)).2.2, (mem_subfield_of_algebraic_sequence 1 (by decide)).2.2, (mem_subfield_of_algebraic_sequence 2 (by decide)).2.2] at c
  rw [eq, eq, eq] at b
  rw [c]
  rw [(specialize_integer_variables 0 (by decide)).2, (specialize_integer_variables 1 (by decide)).2, (specialize_integer_variables 2 (by decide)).2, e0] at *
  generalize derivation_residue_set S (θ 1 - θ 3) = t1, derivation_residue_set S (θ 2 - θ 3) = t2 at *
  c2 (transcendence_tower_criterion (S := S)), derivation_residue_set S x1 ^ 2 * (t1 ^ 2 * b + ((t1 + t2) * (1 + (t1 + t2) * z)) ^ 2 * evr_100 + (t2 * (1 + t2 * z)) ^ 2 * blm_100)

end w_arith.distance_configuration_condition
