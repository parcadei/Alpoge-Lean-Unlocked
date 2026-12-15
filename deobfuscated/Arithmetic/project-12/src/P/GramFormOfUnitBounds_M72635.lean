import P.RatioMultiplierMono_M20330

namespace w_arith.LevelSeven_1
open w_arith.PolyValuations Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem gram_form_of_unit_bounds {w : Valuation F Γ} {δ q : F → F} (ap : WeightedFiberEstimate 2 w δ) (fr : QuadraticValuationEstimates w δ q) (power_growth_estimate_of_le_pow : (2 : F) ≠ 0) {g h c : F}
    (hg : g ≠ 0) (hh : h ≠ 0) {Y : Γ} (h1 : w (c * sec_103 D δ g h) ≤ Y) (h2 : w (c * exists_integral_adjoint_separator D g) ≤ Y) (h3 : w (c * exists_integral_adjoint_separator D h) ≤ Y) :
    w (c ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-g) h) ≤ Y ^ 2 := by
  have d0 : δ 0 = 0 := by simpa using ap.add 0 0
  have r : w ((δ g + δ (-g)) / (2 * g)) ≤ 1 := by
    have := ap.add g (-g)
    rw [add_neg_cancel, d0, zero_sub, ← neg_add', w.map_neg, w.map_neg, max_self] at this
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [power_growth_estimate_of_le_pow, hg])), map_mul]; simpa using this
  have b : ∀ a, a ≠ 0 → w (q a / a ^ 2) ≤ 1 := fun a ha => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [ha])), map_pow]; exact fr.bound a
  have e : c ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-g) h = (c * sec_103 D δ g h - (δ g + δ (-g)) / (2 * g) * (c * exists_integral_adjoint_separator D h)) ^ 2 +
      q (-g) / (-g) ^ 2 * (c * exists_integral_adjoint_separator D h) ^ 2 + q h / h ^ 2 * (c * exists_integral_adjoint_separator D g) ^ 2 + c * exists_integral_adjoint_separator D g * (c * exists_integral_adjoint_separator D h) := by
    simp only [gram_form_eq_quadratic_of_sum, sec_103, symbol, exists_integral_adjoint_separator, map_neg]; field_simp; ring
  have p : ∀ a, w a ≤ Y → w (a ^ 2) ≤ Y ^ 2 := fun a ha => by rw [map_pow]; exact pow_le_pow_left₀ zero_le' ha 2
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_add_le (p _ (w.map_sub_le h1 ?_)) ?_) ?_) ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_left' r).trans h3
  · exact (mul_le_of_le_one_left' (b _ (neg_ne_zero.2 hg))).trans (p _ h3)
  · exact (mul_le_of_le_one_left' (b _ hh)).trans (p _ h2)
  · rw [sq]; exact mul_le_mul' h2 h3

theorem valuation_condition_imp_extension (hD : valued_derivation_condition) : field_valuation_bound_1 := by
  rintro ⟨-, hS, -, hN, -⟩ K F _ _ _ _ _ D u s w δ q h2 ap fr analytic_at_of_local_condition l1 ⟨σ, E, h_loc_2974, h_loc_17204, coordinate_matrix_linear_map_2⟩
  have auxiliary_polynomial_substitution_1 := hS K F D u s w δ q h2 ap fr
  have power_growth_estimate_of_le_pow : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  obtain ⟨-, -, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := (four_max_cases s (w.map_add_lt analytic_at_of_local_condition l1)).resolve_left fun c => analytic_at_of_local_condition.ne c.1
  have v0 := s.ne 0; have v1 := s.ne 1; have v2 := s.ne 2; have v3 := s.ne 3
  have P : ∏ i, u i = u 0 * u 1 * u 2 * u 3 := Fin.prod_univ_four u
  have pos : ∀ {a : F}, a ≠ 0 → 0 < w a := fun h => zero_lt_iff.2 (by simpa)
  have lt : ∀ {a b : F}, b ≠ 0 → w a < w b → w (a / b) < 1 := fun h c => by rwa [map_div₀, div_lt_one₀ (pos h)]
  have h_ne_zero_100 : w (u 3 / u 2) = 1 := by rw [map_div₀, triple_sub_one_mul_eq_zero.trans mem_subfield_of_algebraic_sequence.symm, div_self (pos v2).ne']
  have h_loc_521 := lt v2 (mem_subfield_of_algebraic_sequence ▸ analytic_at_of_local_condition)
  have exi_138 : ∀ {a b : F}, w a < n746359 w u → w b = n746359 w u → w (a + b) = n746359 w u := fun ha hb =>
    (w.map_add_eq_of_lt_right (hb ▸ ha)).trans hb
  have small : ∀ {G f k : F}, (∏ i, u i) ^ 2 * G ^ 7 / u 0 = f * k → w f < 1 → w k ^ 7 ≤ arithmetic_compatibility_of_three_comparisons D w δ u → exists_fixed_tripotent_of_idempotent w u G < arithmetic_compatibility_of_three_comparisons D w δ u :=
    fun e hf hk => by
      rw [exists_fixed_tripotent_of_idempotent, e, map_mul, mul_pow]
      exact (mul_le_mul_right hk _).trans_lt
        (mul_lt_of_lt_one_left (zero_lt_iff.2 auxiliary_polynomial_substitution_1.1) (pow_lt_one₀ zero_le' hf (by norm_num)))
  have valuation_eq_uniformizer_pow_2 : ∀ G, exists_fixed_tripotent_of_idempotent w u G = (w ((∏ i, u i) ^ 2 / u 0) * w G ^ 7) ^ 7 := valuation_permuted_product w u 1
  have R : (f670928 D w u * o153732 D w u) ^ 7 ≤ arithmetic_compatibility_of_three_comparisons D w δ u := by
    by_cases z : o153732 D w u < f670928 D w u
    · rw [auxiliary_polynomial_substitution_1.2.2 z]; exact le_max_of_le_left (le_max_left _ _)
    have nz : ¬ exists_transformed_value_lt_threshold D w u := by
      rintro ⟨i, hi⟩
      have := (hD K F D _ (s.exists_perm_iff_constant_on_classes (Equiv.swap 1 i.succ)) w (by rw [valuation_invariant_perm]; exact hi)).1
      rw [valuation_quadruple_perm] at this
      fin_cases i
      · exact z (by rw [mul_eq_map_inv_of_inv_eq, o153732, pp_comp_perm_1, pp_comp_perm_1] at hi; exact hi)
      · exact this.ne (exi_138 analytic_at_of_local_condition mem_subfield_of_algebraic_sequence)
      · exact this.ne (exi_138 analytic_at_of_local_condition triple_sub_one_mul_eq_zero)
    have : o153732 D w u ≤ f670928 D w u := max_le (scale_weight_bound_1 _ _ _ _) (scale_weight_bound_1 _ _ _ _)
    calc _ ≤ (f670928 D w u * f670928 D w u) ^ 7 := by gcongr
      _ = f670928 D w u ^ 14 := by rw [← sq, ← pow_mul]
      _ ≤ arithmetic_compatibility_of_three_comparisons D w δ u := by rw [arithmetic_compatibility_of_three_comparisons, dif_neg nz]; exact pow_le_pow_left₀ zero_le' (le_max_left _ _) _
  have R' : ∀ i j k l, pp D w u k l ≤ o153732 D w u → w (bounded_aeval_of_common_denominator D u i j 3 * bounded_aeval_of_common_denominator D u k l 3) ^ 7 ≤ arithmetic_compatibility_of_three_comparisons D w δ u := fun i j k l h =>
    le_trans (by rw [map_mul, ← valuation_approximation_eq triple_sub_one_mul_eq_zero, ← valuation_approximation_eq triple_sub_one_mul_eq_zero]; gcongr; exact scale_weight_bound_1 _ _ _ _) R
  suffices h : ∃ E' M, valuation_constraint D w δ q u E' ∧ exists_fixed_tripotent_of_idempotent w u (E' - M) < arithmetic_compatibility_of_three_comparisons D w δ u ∧
      w M = w (exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 0 / u 1) / u 2) by
    obtain ⟨E', M, i', c, m⟩ := h
    have a := (((hN K F D u s w δ q h2 ap fr).2 E' i').2 σ E h_loc_2974 h_loc_17204).trans_lt
      (mul_lt_of_lt_one_left (zero_lt_iff.2 auxiliary_polynomial_substitution_1.1) (pow_lt_one₀ zero_le' h2 (by norm_num)))
    rw [valuation_permuted_product, h_loc_2974] at coordinate_matrix_linear_map_2
    rw [valuation_eq_uniformizer_pow_2] at a c
    rw [← w.map_eq_of_sub_lt (lt_of_scaled_seventh_powers (a.trans_eq coordinate_matrix_linear_map_2.symm))] at coordinate_matrix_linear_map_2
    rw [Valuation.map_sub_swap] at c
    rw [← w.map_eq_of_sub_lt (lt_of_scaled_seventh_powers (c.trans_eq coordinate_matrix_linear_map_2.symm)), m, ← valuation_eq_uniformizer_pow_2, exists_fixed_tripotent_of_idempotent,
      show (∏ i, u i) ^ 2 * (exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 0 / u 1) / u 2) ^ 7 / u 0 =
        (u 3 / u 2) ^ 5 * (bounded_aeval_of_common_denominator D u 0 1 3 * bounded_aeval_of_common_denominator D u 1 3 3) by
          rw [P]; unfold bounded_aeval_of_common_denominator; generalize exists_integral_adjoint_separator D (u 1 / u 3) = x; generalize exists_integral_adjoint_separator D (u 0 / u 1) = y; field_simp,
      map_mul, map_pow, h_ne_zero_100, one_pow, one_mul, map_mul] at coordinate_matrix_linear_map_2
    rwa [valuation_approximation_eq triple_sub_one_mul_eq_zero, valuation_approximation_eq triple_sub_one_mul_eq_zero]
  obtain ⟨def_101, ist_100⟩ := s.sum_mul_log_deriv_ratio_eq_zero
  by_cases N : SquareCornerBounds D w u
  · have h_ne_zero_720 := s.off 0 1 (by decide)
    have h_loc_17818 : w (u 0) = w (u 1) := dyadic_valuation_eq (by rw [add_comm]; exact N.2.1)
    have gamma_le_two_pow_index : w (u 1 / u 0) = 1 := by rw [map_div₀, h_loc_17818, div_self (pos v1).ne']
    have permuted_coordinate_valuation_gap : (u 0 + u 1) / u 3 * exists_integral_adjoint_separator D ((u 0 + u 1) / u 3) =
        (u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3) + u 0 * exists_integral_adjoint_separator D (u 0 / u 1) / u 3 := by
      rw [adjoint_order_div h_ne_zero_720 v3, adjoint_order_div v1 v3, adjoint_order_div v0 v1, map_add]; field_simp; ring
    have evr_100 : 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) := by field_simp; linear_combination s.exists_admissible_scale_index
    have on : exists_integral_adjoint_separator D (-(u 1 / u 3)) = exists_integral_adjoint_separator D (u 1 / u 3) := by simp [exists_integral_adjoint_separator, neg_div_neg_eq]
    refine ⟨_, u 3 / u 2 * (exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 0 / u 1) / u 2), .inl ⟨N, rfl⟩, ?_, by rw [map_mul, h_ne_zero_100, one_mul]⟩
    have e : valuation_test_element D δ q u / u 0 - u 3 / u 2 * (exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 0 / u 1) / u 2) =
        ((u 0 + u 1) / u 3) ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-(u 1 / u 3)) ((u 0 + u 1) / u 3) * (u 3 ^ 2 / (u 0 * u 2 ^ 2)) := by
      simp only [valuation_test_element, neg_div, evr_100, on]
      rw [show ∀ b x y : F, b * x * (y - x) = x * (b * y - b * x) from fun _ _ _ => by ring, permuted_coordinate_valuation_gap]
      generalize gram_form_eq_quadratic_of_sum D δ q _ _ = f; generalize exists_integral_adjoint_separator D (u 1 / u 3) = x; generalize exists_integral_adjoint_separator D (u 0 / u 1) = y
      field_simp; ring
    have Z := auxiliary_polynomial_substitution_1.2.2 N.1
    have key : ∀ y : F, exists_fixed_tripotent_of_idempotent w u (y ^ 2 * (u 3 ^ 2 / (u 0 * u 2 ^ 2))) < arithmetic_compatibility_of_three_comparisons D w δ u → w (u 1 * distinguished_field_element_5 D δ u) ≤ w y →
        w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3)) ≤ w y → w (u 0 * exists_integral_adjoint_separator D (u 0 / u 1) / u 3) ≤ w y →
        exists_fixed_tripotent_of_idempotent w u (valuation_test_element D δ q u / u 0 - u 3 / u 2 * (exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 0 / u 1) / u 2)) < arithmetic_compatibility_of_three_comparisons D w δ u := fun y h a b c => by
      have := gram_form_of_unit_bounds (D := D) ap fr power_growth_estimate_of_le_pow (div_ne_zero v1 v3) (div_ne_zero h_ne_zero_720 v3) (c := (u 0 + u 1) / u 3)
        (by convert a using 2; unfold distinguished_field_element_5; generalize sec_103 D δ _ _ = j; field_simp) b (permuted_coordinate_valuation_gap ▸ w.map_add_le b c)
      refine lt_of_le_of_lt ?_ h
      rw [e, valuation_eq_uniformizer_pow_2, valuation_eq_uniformizer_pow_2, map_mul, map_mul w (y ^ 2), map_pow w y]; gcongr
    have shifted_commutator_sandwich_eq_zero := key (u 1 * distinguished_field_element_5 D δ u) (small (f := (u 0 / u 2) ^ 6 * ((u 1 / u 0) ^ 14 * (u 3 / u 2) ^ 8))
      (k := ((∏ i, u i) * distinguished_field_element_5 D δ u ^ 7 * u 3 ^ 3) ^ 2) (by generalize distinguished_field_element_5 D δ u = j; field_simp)
      (by simp only [map_mul, map_pow, gamma_le_two_pow_index, h_ne_zero_100, one_pow, mul_one]; exact pow_lt_one₀ zero_le' h_loc_521 (by norm_num))
      (by rw [Z, map_pow, ← pow_mul, map_mul, map_pow w (u 3), triple_sub_one_mul_eq_zero]
          refine le_max_of_le_right (le_max_of_le_right ?_)
          rw [valuation_threshold_1, if_pos N])) le_rfl
    have mul_106 := key ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3))
      (small (f := (u 0 + u 1) / u 1 * ((u 0 + u 1) / u 3) ^ 6 * ((u 1 / u 0) ^ 6 * (u 3 / u 2) ^ 12))
      (k := ((u 0 + u 1) / u 3) ^ 7 * bounded_aeval_of_common_denominator D u 1 3 3 ^ 2 / (u 1 / u 3) ^ 5)
      (by rw [P]; unfold bounded_aeval_of_common_denominator; generalize exists_integral_adjoint_separator D (u 1 / u 3) = x; generalize u 0 + u 1 = β; field_simp)
      (by simp only [map_mul, map_pow, gamma_le_two_pow_index, h_ne_zero_100, one_pow, mul_one]
          exact (mul_le_of_le_one_right' (pow_le_one₀ zero_le' (lt v3 N.2.2).le)).trans_lt (lt v1 N.2.1))
      (by rw [Z]
          refine le_max_of_le_left (le_max_of_le_right ?_)
          rw [scaled_from_cols_weight_le, h_loc_17818, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, max_self, max_self, min_eq_left l1.le, map_div₀, map_mul, map_pow, map_pow, map_pow,
            map_div₀, map_div₀, triple_sub_one_mul_eq_zero, ← valuation_approximation_eq triple_sub_one_mul_eq_zero]
          have := scale_weight_bound_1 (D := D) w u 1 3
          refine pow_le_pow_left₀ zero_le' ?_ 7
          rw [div_eq_mul_inv, div_eq_mul_inv (_ * f670928 D w u ^ 2)]
          exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left₀ zero_le' this 2) _) _))
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := key (u 0 * exists_integral_adjoint_separator D (u 0 / u 1) / u 3) (small (f := (u 0 / u 2) ^ 6 * (u 3 / u 2) ^ 6)
      (k := bounded_aeval_of_common_denominator D u 0 1 3 * bounded_aeval_of_common_denominator D u 0 1 3) (by rw [P]; unfold bounded_aeval_of_common_denominator; generalize exists_integral_adjoint_separator D (u 0 / u 1) = x; field_simp)
      (by simp only [map_mul, map_pow, h_ne_zero_100, one_pow, mul_one]; exact pow_lt_one₀ zero_le' h_loc_521 (by norm_num))
      (R' 0 1 0 1 (le_max_left _ _)))
    by_contra c
    have c1 := fun a b => c (shifted_commutator_sandwich_eq_zero a b); have c2 := fun a b => c (mul_106 a le_rfl b); have curve_point_vanishing_of_fiber_hypotheses := fun a b => c (ad_mul_vec_eq_inclusion_mul_ad_mul_projection a b le_rfl)
    generalize w (u 1 * distinguished_field_element_5 D δ u) = x at c1 c2 curve_point_vanishing_of_fiber_hypotheses
    generalize w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3)) = y at c1 c2 curve_point_vanishing_of_fiber_hypotheses
    generalize w (u 0 * exists_integral_adjoint_separator D (u 0 / u 1) / u 3) = z at c1 c2 curve_point_vanishing_of_fiber_hypotheses
    rcases le_total x y with a | a
    · exact (le_total z y).elim (c2 a) fun b => curve_point_vanishing_of_fiber_hypotheses (a.trans b) b
    · exact (le_total z x).elim (c1 a) fun b => curve_point_vanishing_of_fiber_hypotheses b (a.trans b)
  · have t0 : mul_eq_map_inv_of_inv_eq 0 u = u := by ext i; simp [mul_eq_map_inv_of_inv_eq]
    have ite_101 : valuation_constraint D w δ q (u ∘ Equiv.swap 0 2) (transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) / u 2) := by
      refine .inr ⟨fun i c => ?_,    .inl ⟨by rw [valuation_quadruple_perm]; exact mem_subfield_of_algebraic_sequence, rfl⟩⟩
      fin_cases i
      · exact absurd (show w (u 2    + u 1) < w (u 1) from c.2.1) (by rw [add_comm, exi_138 l1 mem_subfield_of_algebraic_sequence]; exact l1.not_gt)
      · exact absurd (show w (u 2    + u 0) < w (u 0) from c.2.1) (by rw [add_comm, exi_138 analytic_at_of_local_condition mem_subfield_of_algebraic_sequence]; exact analytic_at_of_local_condition.not_gt)
      · obtain ⟨a, b, c⟩ := c
        have e : w (u 0 + u 1) = w   (u 2 + u 3) := by
          rw [show u 0 + u 1 = -(u   2 + u 3) by linear_combination s.exists_admissible_scale_index, w.map_neg]
        rw [mul_eq_map_inv_of_inv_eq, valuation_invariant_perm, valuation_invariant_perm, o153732, pp_comp_perm_1, pp_comp_perm_1, pp_comp_perm_1, pp_comp_perm_1, max_comm] at a
        exact N ⟨a, e.trans_lt c,    e.trans_lt b⟩
    have blm_100 := ((hN K F D _ (s.exists_perm_iff_constant_on_classes _) w δ q h2 ap fr).2 _ ite_101).1
    rw [auxiliary_polynomial_substitution_1.2.1, exists_fixed_tripotent_of_idempotent, show ∏ i, (u ∘ Equiv.swap 0 2) i = ∏ i, u i from Equiv.prod_comp _ u] at blm_100
    refine ⟨_, _, .inr ⟨fun i c =>   ?_, .inr ⟨analytic_at_of_local_condition, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, rfl⟩⟩, ?_, rfl⟩
    · fin_cases i
      · exact N (t0 ▸ c)
      · exact (show w (u 0 + u 2)    < w (u 2) from c.2.1).ne ((exi_138 analytic_at_of_local_condition mem_subfield_of_algebraic_sequence).trans mem_subfield_of_algebraic_sequence.symm)
      · exact (show w (u 0 + u 3)    < w (u 3) from c.2.1).ne ((exi_138 analytic_at_of_local_condition triple_sub_one_mul_eq_zero).trans triple_sub_one_mul_eq_zero.symm)
    refine (permuted_tripotent_estimate w u 1 _ (exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3) / u 2)).trans_lt (max_lt ?_ ?_)
    · refine small (f := (u 0 / u    2) ^ 6) ?_ (by rw [map_pow]; exact pow_lt_one₀ zero_le' h_loc_521 (by norm_num)) blm_100
      rw [recursive_weight_bound, show (u ∘ Equiv.swap 0 2) 0 = u 2 from rfl]
      generalize transfer_derivation_bounds D δ q _ = H
      rw [show ∀ x y z : F, u 0 *    H / u 2 ^ 2 + x * (y + z) / u 2 - x * y / u 2 - x * z / u 2 = u 0 * H / u 2 ^ 2 from
        fun _ _ _ => by ring]
      field_simp
    · refine small (f := u 0 / u 2   * (u 1 / u 2) * (u 3 / u 2) ^ 4) ?_ ?_ (R' 1 3 2 3 (le_max_right _ _))
      · rw [P]; unfold bounded_aeval_of_common_denominator; generalize exists_integral_adjoint_separator D (u 1 / u 3) = x; generalize exists_integral_adjoint_separator D (u 2 / u 3) = y; field_simp
      · rw [map_mul, map_pow, h_ne_zero_100, one_pow, mul_one, map_mul]
        exact (mul_le_of_le_one_right' (lt v2 (mem_subfield_of_algebraic_sequence ▸ l1)).le).trans_lt h_loc_521

end w_arith.LevelSeven_1
