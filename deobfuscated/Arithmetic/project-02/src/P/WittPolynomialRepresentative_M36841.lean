import P.CoefficientBoundOfAlgebraicIndependenc_M87277
import P.GaloisDimensionEq_M04669
import P.FgAdjoinAndIsTranscendenceBasis_M40265

namespace w_arith.IntermediateFieldIndependence_2.Height

open uniform_ideal_estimate
open scoped Classical NNReal

theorem IntermediateFieldIntegrality_2.gen {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] {t : Ω}
    {b : AbsoluteValueExtensionPoint L t} {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} {X : Frame Ω F} (cl : Bou_101) (definable_of_prime_presentations : DifferentialExactness) (co : local_expansion_and_residue_laws)
    (ht : TrivialPolynomialReduction L t) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F) (hM : IntegralProjectiveFamily X b.1 M) (x : Place_1 Ω F) {n : ℤ} (hn : 1 ≤ n) {q : F}
    (hq : q ∈ X.R n 0) (h1 : frame_valuation X n b.1 q ≤ 1) : q * M.gen X (M.sp x) ^ n ∈ M.Pol_101 (M.sp x) ∧
      M.red (M.sp x).1 (q * M.gen X (M.sp x) ^ n) = M.cusp_norm_bounds X n q _ * M.cusp_norm_bounds X (-1) (M.gen X (M.sp x)) _ ^ n ∧
      ∀ j, x.finrank_le_sum_local_contributions (j - n * X.K x) q → x.finrank_le_sum_local_contributions j (q * M.gen X (M.sp x) ^ n) ∧ x.exists_nonzero_coeff_expansion x.exists_bounded_homogeneous_reduction j (q * M.gen X (M.sp x) ^ n) =
        eval_two_relation_of_algebraic_coefficients X n x.exists_bounded_homogeneous_reduction x j q * x.val (M.gen X (M.sp x) * X.D x.exists_bounded_homogeneous_reduction) ^ n := by
  obtain ⟨-, f2, map_ring_bifiltration_exp_mul_exp, -⟩ := definable_of_prime_presentations L Ω F t ht hg X b S M hM
  obtain ⟨v1, v2, -⟩ := map_ring_bifiltration_exp_mul_exp (M.sp x)
  replace f2 := f2 (M.sp x)
  generalize M.gen X (M.sp x) = g at *
  have symmetric_shear_conjugation : g ≠ 0 := fun h => by simp [h, AnalyticLocalSection.complex_differentiable_iff_antilinear_zero] at v1
  have e : ∀ z, z ≠ 0 → q * g ^ n = q / z ^ n * (g / z ^ (-1 : ℤ)) ^ n := fun z hz => by
    have := zpow_ne_zero n hz
    rw [zpow_neg_one, div_inv_eq_mul, mul_zpow]
    field_simp
  have wed_100 := (finite_places_bound hM definable_of_prime_presentations ht hg hn hq 1).1 h1
  have z0 : ∀ i, M.complex_differentiable_iff_antilinear_zero X (-1) i g = 1 → X.D (M.z i) ≠ 0 := fun i h h' => by simp [h', AnalyticLocalSection.complex_differentiable_iff_antilinear_zero] at h
  have elliptic_quotient_parameter : ∀ i, M.complex_differentiable_iff_antilinear_zero X (-1) i g = 1 → M.v i (q * g ^ n) ≤ 1 := fun i h => by
    rw [e _ (z0 i h), map_mul, map_zpow₀, show M.v i _ = 1 from h, one_zpow, mul_one]
    exact wed_100 i
  have adjoin_image_eq_top_of_base_change : ∀ y, M.Over y (M.sp x) → y.finrank_le_sum_local_contributions (n * X.K y) (g ^ n) := fun y hy =>
    Or.inr (by rw [y.valuation_exponent_zpow_1 cl.intermediate_field_polynomial_condition_holds_6 symmetric_shear_conjugation, f2 y hy])
  refine ⟨⟨fun y hy => by simpa using y.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 ((mem_place_ring_iff cl).1 hq y) (adjoin_image_eq_top_of_base_change y hy), elliptic_quotient_parameter _ v1, elliptic_quotient_parameter _ v2⟩, ?_,
    fun j hj => ⟨by simpa using x.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 hj (adjoin_image_eq_top_of_base_change x (M.over_specialization x)), ?_⟩⟩
  · rw [e _ (z0 _ v1), hM.reduce_prime_pow_mul _ _ _ (wed_100 _) (by rw [map_zpow₀, show M.v _ _ = 1 from v1, one_zpow]),
      hM.toCompatibleValuationReductions.residue_zpow_1 v1]
    rfl
  · have map_zeta_ratio_inv_action := x.rec_101 cl.algebraic_extension_condition_3
    obtain ⟨d0, transform_generated_degree⟩ := X.canonical_order_of_uniformizer cl.field_algebra_condition cl.continuous_polynomial_eq cl.field_algebra_condition_10 cl.field_extension_condition_11 x map_zeta_ratio_inv_action
    obtain ⟨-, -, -, -, -, -, a7, iterate_ack_six_le_ack_eight, hierarchy_le_of_domain_vector, -⟩ := co Ω F X x _ map_zeta_ratio_inv_action
    have u0 := mul_ne_zero symmetric_shear_conjugation d0
    have ou : x.valuation_pow_degree_le_of_total_degree_le (g * X.D x.exists_bounded_homogeneous_reduction) = 0 := by rw [cl.intermediate_field_polynomial_condition_holds_6 Ω F x _ _ symmetric_shear_conjugation d0, f2 x (M.over_specialization x), transform_generated_degree, neg_add_cancel]
    have is_unit_det_of_mem_group : x.finrank_le_sum_local_contributions 0 ((g * X.D x.exists_bounded_homogeneous_reduction) ^ n) := Or.inr (by rw [x.valuation_exponent_zpow_1 cl.intermediate_field_polynomial_condition_holds_6 u0, ou, mul_zero])
    have := iterate_ack_six_le_ack_eight j 0 _ _ ((hierarchy_le_of_domain_vector n j q).1 hj) is_unit_det_of_mem_group
    rwa [add_zero, ← a7 _ is_unit_det_of_mem_group, x.zpow_mem_and_val cl u0 ou, ← div_inv_eq_mul g, ← zpow_neg_one, ← e _ d0, zpow_neg_one,
      div_inv_eq_mul] at this

theorem witt_polynomial_representative : valued_submodule_condition_5 := by
  intro cl scaled_det_eq_of_mem_span definable_of_prime_presentations co la lo L Ω F _ _ _ _ _ _ t ht hg X b S M hM x n hn j
  have := ht.char
  obtain ⟨-, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, -⟩ := definable_of_prime_presentations L Ω F t ht hg X b S M hM
  have map_zeta_ratio_inv_action := x.rec_101 cl.algebraic_extension_condition_3
  have d0 := X.deriv_ne_zero_of_order_one_1 cl.field_algebra_condition cl.continuous_polynomial_eq cl.field_algebra_condition_10 x map_zeta_ratio_inv_action
  obtain ⟨-, -, -, -, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7, iterate_ack_six_le_ack_eight, -⟩ := co Ω F X x _ map_zeta_ratio_inv_action
  have reg : ∀ y, M.Over y (M.sp x) → y.finrank_le_sum_local_contributions 0 (M.gen X (M.sp x) * X.D y.exists_bounded_homogeneous_reduction) := fun y hy =>
    (local_condition_shift_iff co (y.rec_101 cl.algebraic_extension_condition_3) 0 _).1 (Or.inr (by rw [f2 _ y hy, zero_add]))
  have le : ∀ i, M.complex_differentiable_iff_antilinear_zero X (-1) i (M.gen X (M.sp x)) = 1 → ∀ h, M.v i (M.gen X (M.sp x) * X.D h) ≤ M.v i h :=
    fun i h => hM.aev_100 i (exists_finite_valuation_test X _) (by simp) (by simpa [AnalyticLocalSection.complex_differentiable_iff_antilinear_zero] using h.le)
  have ind : ∀ j : ℕ, ∀ h ∈ M.Pol_101 (M.sp x), x.finrank_le_sum_local_contributions j h → b.1 (x.exists_nonzero_coeff_expansion x.exists_bounded_homogeneous_reduction j h) * exists_uniform_section_coefficients M X b.1 x ^ j ≤ 1 := by
    intro j
    induction j with
    | zero =>
      intro h hh h0
      rw [pow_zero, mul_one, Nat.cast_zero, ← a7 h h0]
      exact SquareCornerBounds.le ((hM.value _ h hh).2 x (M.over_specialization x))
    | succ j ih =>
      intro h hh h0
      have h1 : x.finrank_le_sum_local_contributions j (X.D h / X.D x.exists_bounded_homogeneous_reduction) := (iterate_two_pow_le_ack _ _).2 fun l hl => by
        rw [iterate_ack_le_higher_ack, (iterate_two_pow_le_ack _ _).1 h0 _ (by push_cast; omega), mul_zero]
      have e : M.gen X (M.sp x) * X.D h = X.D h / X.D x.exists_bounded_homogeneous_reduction * (M.gen X (M.sp x) * X.D x.exists_bounded_homogeneous_reduction) := by field_simp
      have := ih (M.gen X (M.sp x) * X.D h) ⟨fun y hy => (((lo Ω F X 0 _ ((la Ω F X).2.1 _).1).2 y _
        (y.rec_101 cl.algebraic_extension_condition_3)).2.1 (reg y hy) h).1 (hh.1 y hy), (le _ (map_ring_bifiltration_exp_mul_exp _).1 h).trans hh.2.1,
        (le _ (map_ring_bifiltration_exp_mul_exp _).2.1 h).trans hh.2.2⟩ (by simpa [← e] using x.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 h1 (reg x (M.over_specialization x)))
      have e2 := iterate_ack_six_le_ack_eight _ _ _ _ h1 (reg x (M.over_specialization x))
      rw [add_zero, ← e, iterate_ack_le_higher_ack, ← a7 _ (reg x (M.over_specialization x))] at e2
      rw [e2, map_mul, map_mul, (square_corner_bounds_int_cast (b := b) _).eq_one_of_frame_mul_eq (by norm_cast), one_mul, mul_assoc] at this
      rwa [pow_succ', Nat.cast_succ]
  have one : ∀ q ∈ X.R n 0, x.finrank_le_sum_local_contributions (j - n * X.K x) q → frame_valuation X n b.1 q ≤ 1 →
      b.1 (eval_two_relation_of_algebraic_coefficients X n x.exists_bounded_homogeneous_reduction x j q) * exists_uniform_section_coefficients M X b.1 x ^ (n + j) ≤ 1 := fun q hq h0 h1 => by
    obtain ⟨g1, -, g2⟩ := IntermediateFieldIntegrality_2.gen cl definable_of_prime_presentations co ht hg hM x hn hq h1
    have := ind j _ g1 (g2 _ h0).1
    rw [(g2 _ h0).2, map_mul, map_zpow₀, mul_assoc] at this
    rwa [zpow_add' (Or.inr (Or.inl (by omega))), zpow_natCast]
  intro q hq h0
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ (Finset.univ_nonempty_iff.2 S.pos) fun i => M.complex_differentiable_iff_antilinear_zero X n i q
  obtain ⟨c, hc⟩ := hM.group i (q / X.D (M.z i) ^ n)
  have e : frame_valuation X n b.1 q = b.1 c := by rw [lie_bracket_matrix_intertwine n hn q hq, hi, ← hc]; rfl
  by_cases c0 : c = 0
  · obtain rfl : q = 0 := by
      simpa [c0, zpow_ne_zero n (scaled_det_eq_of_mem_span.vertex L Ω F t ht X b S M hM.pre i).2.2] using (map_eq_zero _).1 (hc.trans
        (by rw [c0, map_zero]))
    simp [← galois_dimension_eq X co map_zeta_ratio_inv_action]
  have cp : 0 < b.1 c := pos_iff_ne_zero.2 (by simpa using c0)
  have := one _ (Submodule.smul_mem _ c⁻¹ hq) (local_bound_const_mul_1 cl _ h0)
    ((finite_places_bound hM definable_of_prime_presentations ht hg hn (Submodule.smul_mem _ _ hq) 1).2 fun i => by
      rw [coordinate_functional_smul hM, map_inv₀, inv_mul_le_iff₀ cp, mul_one]
      exact (finite_places_bound hM definable_of_prime_presentations ht hg hn hq _).1 e.le i)
  rwa [← galois_dimension_eq X co map_zeta_ratio_inv_action, map_smul, smul_eq_mul, map_mul, map_inv₀, mul_assoc, inv_mul_le_iff₀ cp, mul_one,
    ← e] at this

end w_arith.IntermediateFieldIndependence_2.Height
