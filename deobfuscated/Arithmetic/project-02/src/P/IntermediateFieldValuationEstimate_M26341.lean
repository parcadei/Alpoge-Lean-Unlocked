import P.GradedOperatorExpansion_M36065
import P.ExistsPeriodEndomorphism_M49711
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open Module
open scoped NNReal Classical

theorem intermediate_field_valuation_estimate_3 : valued_subfield_condition_4 := by
  intro G K W hL L Ω F _ _ _ _ _ _ t hB hg X b S M hM hS β hβ η hη
  have hC := G.has_100
  have hV := hM.toCompatibleValuationReductions
  have n1 := (Finset.mem_filter.mp hβ).1
  obtain ⟨S', M', h', β', power_growth_estimate_of_le_pow, wed_100, ho, l1, exists_square_decomposition_of_quartic⟩ := hL L Ω F t hB X b S M hM.pre hS β hβ η hη
  obtain ⟨mem_valuation_subring, x1, deformed_anticommutator⟩ := h'.par β'
  obtain ⟨c0, h_le_1706, h_loc_24894, hxy⟩ := deformed_anticommutator power_growth_estimate_of_le_pow
  obtain ⟨c, rfl⟩ := hB.local_implicit_function_estimate c0 two_pos
  have hc : c ≠ 0 := fun h => h_le_1706 (by simp [h])
  have valuation_det_le_of_span : b.1 c ≠ 0 := (map_ne_zero _).mpr hc
  have cF : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc
  have v1 := (K.coord L Ω F t hB X b S' M' h' β').2.2.1
  have v2 : M'.v (S'.adj_100 β').1 (M'.par β') = b.1 c ^ 2 := by
    rw [← map_pow, ← h'.ext (S'.adj_100 β').1, ← hxy, map_mul, (K.coord L Ω F t hB X b S' M' h' _).2.2.1, mul_one]
  have c1 : b.1 c < 1 := by rwa [map_pow, pow_lt_one_iff two_ne_zero] at h_loc_24894
  have len : M'.sum_nat_abs_coeff_le β' = 2 * eta_100 (b.1 c) := by rw [AnalyticLocalSection.sum_nat_abs_coeff_le, v2, matrix_bounds_of_pow, Nat.cast_two]
  have mid : M'.AdjointInvariantProjector b.1 β' c := ⟨c1, fun _ => by
    rw [v2, sq]
    exact mul_lt_of_lt_one_left (pos_iff_ne_zero.mpr valuation_det_le_of_span) c1⟩
  obtain ⟨m, hm, -⟩ := K.middle L Ω F t hB X b S' M' h' β' c hc mid
  have gen : M'.gen X β' = M'.par β' / X.D (M'.par β') := by rw [AnalyticLocalSection.gen, if_pos power_growth_estimate_of_le_pow]
  refine ⟨m, _, _, c, M'.ring hC β', ⟨hc, c1, len ▸ l1, len ▸ exists_square_decomposition_of_quartic⟩, hxy, hm.1, hm.2,
    (K.split L Ω F t hB X b S' M' h' β').2, fun f => ?_, (G.pow_dvd_of_mem_sup_span L Ω F t hB b m _ hm.1).2.2.1, fun n hn q hq h1 => ?_⟩
  · have h := ((K.local_finite_submodule_condition L Ω F t hB X b).1 m _ hm.1).2 f
    have e : X.D (M'.par β' / algebraMap Ω F c) = X.D (M'.par β') / algebraMap Ω F c := by
      rw [div_eq_inv_mul, div_eq_inv_mul, ← map_inv₀, ← Algebra.smul_def, ← Algebra.smul_def, X.D.map_smul]
    rw [← one_mul (m (_ / _)), ← hm.1.valuation_eq_one_of_presentation, ← map_mul, e] at h
    convert h using 2
    field_simp
  obtain ⟨r1, r2, add_le_mul_add_div, -⟩ := W.valuation_independence_1 L Ω F t hB X b S' M' h' β' n q
  have le : ∀ (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S), LocalSectionSlopeCondition b.1 M → ∀ i, M.complex_differentiable_iff_antilinear_zero X n i q ≤ 1 := fun S M h i =>
    (Finset.le_sup (f := fun i => M.complex_differentiable_iff_antilinear_zero X n i q) (Finset.mem_univ i)).trans
      ((W.frame_valuation L Ω F t hB X b S M h n (by omega) q hq).2.ge.trans h1)
  rw [gen] at r1 r2 add_le_mul_add_div
  have distinguished_submodule : q * (M'.par β' / X.D (M'.par β')) ^ n ∈ M'.Pol_101 β' := by
    refine ⟨fun x hx => ?_, r1 ▸ le S' M' h' _, r2 ▸ le S' M' h' _⟩
    by_cases h0 : q = 0
    · exact .inl (by rw [h0, zero_mul])
    · have := ((hC.algebraic_extension_condition_1 _ _ _ q).mp hq x).resolve_left h0
      refine .inr ?_
      rw [add_le_mul_add_div h0 x hx]
      simp only [add_zero, Finsupp.smul_apply, smul_eq_mul] at this
      omega
  refine ⟨distinguished_submodule, fun h0 => ?_⟩
  rw [wed_100] at v1
  rw [ho] at x1
  have bracket_quadratic_form_le : M.v β.1 (q / X.D (M.z β.1) ^ n) = 1 := (hV.valuation_eq_one_iff_red_ne_zero (le S M hM.pre β.1)).mpr h0
  obtain ⟨t1, -, z0⟩ := K.vertex L Ω F t hB X b S M hM.pre β.1
  have d1 : M.v β.1 (X.D (M'.par β') / X.D (M.z β.1)) = 1 := by
    rw [map_div₀, (t1 _ v1.le fun l h => ?_).2, div_self ((map_ne_zero _).mpr z0)]
    by_cases hl : l = 0
    · exact (hV.valuation_eq_one_iff_red_ne_zero v1.le).mp v1 (by rw [h, hl, map_zero])
    · rw [h, hC.field_algebra_condition _ _ _ l hl] at x1
      exact zero_ne_one x1
  have d2 := K.local_finite_submodule L Ω F t hB X b S M hM.pre β.1 _ v1.le
  rw [AnalyticLocalSection.cusp_norm_bounds, zpow_one] at d2
  have g1 : M.v β.1 (M'.par β' / (X.D (M'.par β') / X.D (M.z β.1))) = 1 := by rw [map_div₀, v1, d1, div_one]
  have e : q * (M'.par β' / X.D (M'.par β')) ^ n =
      q / X.D (M.z β.1) ^ n * (M'.par β' / (X.D (M'.par β') / X.D (M.z β.1))) ^ n := by
    rw [div_div_eq_mul_div, mul_div_right_comm, mul_zpow]
    field_simp
  have g2 : M.v β.1 ((M'.par β' / (X.D (M'.par β') / X.D (M.z β.1))) ^ n) = 1 := by rw [map_zpow₀, g1, one_zpow]
  have a1 : M'.v β'.1 (q * (M'.par β' / X.D (M'.par β')) ^ n) = 1 := by rw [wed_100, e, map_mul, bracket_quadratic_form_le, g2, one_mul]
  have a2 := (K.finite_valuation_condition_2 L Ω F t hB X b S' M' h' β' power_growth_estimate_of_le_pow _ distinguished_submodule.1 a1).2 c m mid hm
  have a3 := ((K.fill L Ω F t hB X b S' M' h').value β' _ distinguished_submodule).1.resolve_left ((h'.toCompatibleValuationReductions.valuation_eq_one_iff_red_ne_zero a1.le).mp a1)
  obtain ⟨s1, s2⟩ := (K.skel L S).2.2.1 β
  have le_one_sub_inv_mul : β'.2.valuation_pow_degree_le_of_total_degree_le (M'.red β'.1 (q * (M'.par β' / X.D (M'.par β')) ^ n)) =
      β.2.valuation_pow_degree_le_of_total_degree_le (M.cusp_norm_bounds X n q β.1 * S.gen β ^ n) := by
    have u := (hV.valuation_eq_one_iff_red_ne_zero g1.le).mp g1
    rw [ho, e, hV.reduce_prime_pow_mul _ _ _ bracket_quadratic_form_le.le g2.le, hV.residue_zpow_1 g1, hC.intermediate_field_polynomial_condition_holds_6 _ _ _ _ _ h0 (zpow_ne_zero _ s1),
      hC.intermediate_field_polynomial_condition_holds_6 _ _ _ (M.red β.1 _) _ h0 (zpow_ne_zero _ u), β.2.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 u, β.2.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 s1,
      hV.reduction_div_of_unit v1.le d1, β.2.ord_div hC.intermediate_field_polynomial_condition_holds_6 ((hV.valuation_eq_one_iff_red_ne_zero v1.le).mp v1) ((hV.valuation_eq_one_iff_red_ne_zero d1.le).mp d1), d2,
      s2, (K.skel L S).2.1, if_pos n1, hC.field_extension_condition_11 _ _ _ _ _ x1, x1, AnalyticLocalSection.cusp_norm_bounds]
    ring
  rw [le_one_sub_inv_mul] at a2 a3
  exact a2.trans (mul_le_mul_of_nonneg_left (by linarith) (by exact_mod_cast a3))

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
