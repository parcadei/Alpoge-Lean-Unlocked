import P.FgAdjoinAndIsTranscendenceBasis_M40265

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open scoped Classical NNReal

theorem integral_matrix_valuation_estimate : integral_matrix_condition_22 := by
  intro cl scaled_det_eq_of_mem_span definable_of_prime_presentations co partial_derivative_relations L Ω F _ _ _ _ _ _ t ht hg X b S M hM x hx
  have op := S.not_mem_iff_fixed.1 hx
  have exists_invariant_of_bounded_degree : ∀ y, M.Over y (M.sp x) ↔ M.sp y = M.sp x := fun y => by simp [AnalyticLocalSection.Over, op]
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, -⟩ := scaled_det_eq_of_mem_span.coord L Ω F t ht X b S M hM.pre (M.sp x)
  obtain ⟨mid, map_zeta_ratio_inv_action⟩ := c1 x (M.over_specialization x)
  change x.valuation_pow_degree_le_of_total_degree_le (exists_common_valuation_denominator M x) = 1 at map_zeta_ratio_inv_action
  have small : M.v (M.sp x).1 (algebraMap Ω F (x.val (M.par (M.sp x)))) < 1 := by rw [hM.ext]; exact mid.1
  have mem_zero_locus_iff : M.v (M.sp x).1 (exists_common_valuation_denominator M x) = 1 := by rw [exists_common_valuation_denominator, Valuation.map_sub_eq_of_lt_left _ (curve_point_vanishing_of_fiber_hypotheses ▸ small), curve_point_vanishing_of_fiber_hypotheses]
  have sum_mul_vec_smul : M.red (M.sp x).1 (exists_common_valuation_denominator M x) = monodromy_field_element M (M.sp x) := by
    rw [exists_common_valuation_denominator, hM.toCompatibleValuationReductions.red_sub curve_point_vanishing_of_fiber_hypotheses.le small.le, (hM.ad_mul_vec_eq_zero_map _ _ small.le).2 small, sub_zero, monodromy_field_element]
  have ReductionBounds : X.D (exists_common_valuation_denominator M x) = X.D (M.par (M.sp x)) := by simp [exists_common_valuation_denominator]
  have z0 : exists_common_valuation_denominator M x ≠ 0 := fun h => by simp [h] at mem_zero_locus_iff
  have smul_aeval_mem_of_integral : ∀ y ≠ x, M.sp y = M.sp x → y.valuation_pow_degree_le_of_total_degree_le (exists_common_valuation_denominator M x) = 0 := fun y hy e => by
    have r := (hM.par (M.sp x)).1.1 y ((exists_invariant_of_bounded_degree y).2 e)
    have rc := y.constant_regular_at_place cl.field_algebra_condition (x.val (M.par (M.sp x)))
    refine (y.value_ne_zero_iff_order_eq_zero cl z0 (y.local_bound_sub cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 r rc)).1 ?_
    rw [exists_common_valuation_denominator, y.val_sub_1 cl r rc, y.constant_mem_and_eval cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 cl.field_algebra_condition cl.field_extension_condition_31, sub_ne_zero]
    exact fun h => hy ((c2 _ mid).unique ⟨(exists_invariant_of_bounded_degree y).2 e, h⟩ ⟨M.over_specialization x, rfl⟩)
  have mem : ∀ (j : ℤ) h, M.v (M.sp x).1 h ≤ 1 → x.finrank_le_sum_local_contributions (-j) h → (∀ y ≠ x, M.sp y = M.sp x → y.finrank_le_sum_local_contributions 0 h) →
      exists_common_valuation_denominator M x ^ j * h ∈ M.Pol_101 (M.sp x) := fun j h h1 h2 h3 => by
    have : M.v (M.sp x).1 (exists_common_valuation_denominator M x ^ j * h) ≤ 1 := by simpa [mem_zero_locus_iff] using h1
    refine ⟨fun y hy => ?_, this, by rwa [op]⟩
    by_cases e : y = x
    · subst e
      simpa using y.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (n := j) (Or.inr (by rw [y.valuation_exponent_zpow_1 cl.intermediate_field_polynomial_condition_holds_6 z0, map_zeta_ratio_inv_action, mul_one])) h2
    · simpa using y.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (n := 0) (a := exists_common_valuation_denominator M x ^ j)
        (Or.inr (by rw [y.valuation_exponent_zpow_1 cl.intermediate_field_polynomial_condition_holds_6 z0, smul_aeval_mem_of_integral y e ((exists_invariant_of_bounded_degree y).1 hy), mul_zero])) (h3 y e ((exists_invariant_of_bounded_degree y).1 hy))
  have matrix_map_mul_1 : ∀ (j : ℤ) h, M.v (M.sp x).1 h ≤ 1 →
      M.red (M.sp x).1 (exists_common_valuation_denominator M x ^ j * h) = monodromy_field_element M (M.sp x) ^ j * M.red (M.sp x).1 h := fun j h h1 => by
    rw [hM.reduce_prime_pow_mul _ _ _ (by simp [mem_zero_locus_iff]) h1, hM.toCompatibleValuationReductions.residue_zpow_1 mem_zero_locus_iff, sum_mul_vec_smul]
  obtain ⟨a1, -, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, -, a7, -⟩ := co Ω F X x _ map_zeta_ratio_inv_action
  obtain ⟨evr_100, -, def_100, par_102, auxiliary_height_bound, -, ideal_polynomial_data, -⟩ := co L _ (S.X _) (M.sp x).2 (monodromy_field_element M (M.sp x)) (hM.par _).2.1
  have nat : ∀ m : ℕ, ∀ h ∈ M.Pol_101 (M.sp x),
      SquareCornerBounds b.1 (x.exists_nonzero_coeff_expansion (exists_common_valuation_denominator M x) m h) ((M.sp x).2.exists_nonzero_coeff_expansion (monodromy_field_element M (M.sp x)) m (M.red (M.sp x).1 h)) := by
    intro m
    induction m with
    | zero =>
      intro h hh
      rw [Nat.cast_zero, ← a7 h (hh.1 x (M.over_specialization x)), ← ideal_polynomial_data _ (hM.value _ h hh).1]
      exact (hM.value _ h hh).2 x (M.over_specialization x)
    | succ m ih =>
      intro h hh
      have integral_field_realization_norm_of_coords : SquareCornerBounds b.1 (-x.val h) (-(M.sp x).2.val (M.red (M.sp x).1 h)) := by
        simpa using (square_corner_bounds_int_cast 0).fg_adjoin_and_is_transcendence_basis ((hM.value _ h hh).2 x (M.over_specialization x))
      have valuation_nat_eq_one_of_comap_eq : M.v (M.sp x).1 (algebraMap Ω F (-x.val h)) ≤ 1 := by rw [hM.ext]; exact integral_field_realization_norm_of_coords.le
      have v1 := (M.v (M.sp x).1).map_add_le hh.2.1 valuation_nat_eq_one_of_comap_eq
      have := ih _ (mem (-1) _ v1 (by simpa [sub_eq_add_neg] using x.vanishing_order_sub_value cl (hh.1 x (M.over_specialization x)))
        fun y _ e => cl.to_add_valuation_1 Ω F y _ _ _ (hh.1 y ((exists_invariant_of_bounded_degree y).2 e)) (y.constant_regular_at_place cl.field_algebra_condition _))
      rw [matrix_map_mul_1 _ _ v1, hM.residue_reduction_add _ _ _ hh.2.1 valuation_nat_eq_one_of_comap_eq, hM.toCompatibleValuationReductions.reduction_eq_of_close (b.valuation_algebra_map_le_one _) integral_field_realization_norm_of_coords, a3, def_100, a1, evr_100,
        le_one_sub_inv_mul, par_102, if_neg (by omega), if_neg (by omega), add_zero, add_zero] at this
      simpa using this
  have all : ∀ h, M.v (M.sp x).1 h ≤ 1 → (∀ y ≠ x, M.sp y = M.sp x → y.finrank_le_sum_local_contributions 0 h) → ∀ i,
      SquareCornerBounds b.1 (x.exists_nonzero_coeff_expansion (exists_common_valuation_denominator M x) i h) ((M.sp x).2.exists_nonzero_coeff_expansion (monodromy_field_element M (M.sp x)) i (M.red (M.sp x).1 h)) := by
    intro h h1 h2 i
    have := nat (i.natAbs + (x.valuation_pow_degree_le_of_total_degree_le h).natAbs) _ (mem (i.natAbs + (x.valuation_pow_degree_le_of_total_degree_le h).natAbs - i) h h1 (Or.inr (by omega)) h2)
    rw [matrix_map_mul_1 _ _ h1, a3, def_100] at this
    simpa using this
  refine ⟨map_zeta_ratio_inv_action, ReductionBounds, mem_zero_locus_iff, sum_mul_vec_smul, all, fun n q hq hr i => ?_⟩
  obtain ⟨e1, e2⟩ := (partial_derivative_relations L Ω F t ht hg X b S M hM).2.2.2.2.2.2.1 (M.sp x) n q
  rw [residue_family_value, eval_two_relation_of_algebraic_coefficients, eval_two_relation_of_algebraic_coefficients, ReductionBounds, ← e2 hq]
  refine all _ (e1 ▸ hq) (fun y hy e => ?_) i
  have := ((co Ω F X y _ (c1 y ((exists_invariant_of_bounded_degree y).2 e)).2).2.2.2.2.2.2.2.2.1 n 0 q).1 (by simpa using hr y hy e)
  simpa using this

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
