import P.ExistsGeometricBoundOfGenerators_M46347

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1.AdmissibleScale

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

section

variable {K : Type} [Field K] {A : Subfield K} (tr : LogarithmicAdjointLaws A) {f g : supported_on K → ℝ}

theorem IsFractionFieldImage.reindex_bounded_family (h : EvenFourPointInequality A f) : IsFractionFieldImage A f := ⟨1, one_ne_zero, by simpa using h⟩

include tr

theorem IsFractionFieldImage.all {ι : Type} [Finite ι] {f : ι → supported_on K → ℝ} (h : ∀ i, IsFractionFieldImage A (f i)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ i, EvenFourPointInequality A fun τ => n * f i τ := by
  have := Fintype.ofFinite ι
  choose n h0 h using h
  refine ⟨∏ i, n i, Finset.prod_ne_zero_iff.mpr fun i _ => h0 i, fun i => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  convert tr.int _ c (h i) using 2
  rw [hc]
  push_cast
  ring

theorem IsFractionFieldImage.exists_rescaled_parameter_bounds (hf : IsFractionFieldImage A f) (hg : IsFractionFieldImage A g) :
    ∃ n : ℕ, n ≠ 0 ∧ (EvenFourPointInequality A fun τ => n * f τ) ∧ EvenFourPointInequality A fun τ => n * g τ :=
  (IsFractionFieldImage.all tr (f := ![f, g]) (Fin.forall_fin_two.mpr ⟨hf, hg⟩)).imp fun _ h => ⟨h.1, h.2 0, h.2 1⟩

theorem IsFractionFieldImage.add (hf : IsFractionFieldImage A f) (hg : IsFractionFieldImage A g) : IsFractionFieldImage A fun τ => f τ + g τ :=
  (hf.exists_rescaled_parameter_bounds tr hg).imp fun _ h => ⟨h.1, by simpa only [mul_add] using tr.add _ _ h.2.1 h.2.2⟩

theorem IsFractionFieldImage.fg_adjoin_and_is_transcendence_basis (hf : IsFractionFieldImage A f) (hg : IsFractionFieldImage A g) : IsFractionFieldImage A fun τ => f τ - g τ := (hf.exists_rescaled_parameter_bounds tr hg).imp fun _ h =>
  ⟨h.1, by simpa only [sub_eq_add_neg, mul_add, mul_neg] using tr.add _ _ h.2.1 (tr.neg _ h.2.2)⟩

theorem IsFractionFieldImage.ana_100 (hf : IsFractionFieldImage A f) (hg : IsFractionFieldImage A g) : IsFractionFieldImage A fun τ => max (f τ) (g τ) := (hf.exists_rescaled_parameter_bounds tr hg).imp fun n h =>
  ⟨h.1, by simpa only [mul_max_of_nonneg _ _ (Nat.cast_nonneg (α := ℝ) n)] using tr.max _ _ h.2.1 h.2.2⟩

theorem IsFractionFieldImage.log_quadratic_bound (hf : IsFractionFieldImage A f) (hg : IsFractionFieldImage A g) : IsFractionFieldImage A fun τ => min (f τ) (g τ) := (hf.exists_rescaled_parameter_bounds tr hg).imp fun n h =>
  ⟨h.1, by simpa only [mul_min_of_nonneg _ _ (Nat.cast_nonneg (α := ℝ) n)] using tr.min _ _ h.2.1 h.2.2⟩

theorem IsFractionFieldImage.exists_local_analytic_factorization {ι : Type} [Finite ι] {f : ι → supported_on K → ℝ} (h : ∀ i, IsFractionFieldImage A (f i)) : IsFractionFieldImage A fun τ => ⨅ i, f i τ :=
  (IsFractionFieldImage.all tr h).imp fun n h =>
    ⟨h.1, by simpa only [Real.mul_iInf_of_nonneg (Nat.cast_nonneg n)] using tr.inf _ _ h.2⟩

theorem IsFractionFieldImage.exists_intermediate_field_with_indep_generators (hf : IsFractionFieldImage A f) (q : ℚ) {c : ℝ} (e : c = q) : IsFractionFieldImage A fun τ => c * f τ := by
  obtain ⟨n, h0, h⟩ := hf
  refine ⟨q.den * n, mul_ne_zero q.den_ne_zero h0, ?_⟩
  convert tr.int _ q.num h using 2
  rw [e, Rat.cast_def]
  push_cast
  field_simp

end

theorem four_point_inequality_of_wronskian (cartan_sum_bracket_generators : RingExpr.EquivariantRadialContraction) {S : ValuativeRankOneBounds} {K : Type} [Field K] {A : Subfield K} {z : OppositeUnipotentFactorization K S} (ν : ℕ)
    (m : ℕ → ℕ) (hz : z.point_lies_in_open A) : EvenFourPointInequality A fun τ => (z.map τ.φ).wronskian_bounds_of_group_data τ.v ν m := by
  obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, core_condition_22, linear_independence_eq, -⟩ := hz
  have al := cartan_sum_bracket_generators.alg K A
  have local_congruence_of_intertwining := cartan_sum_bracket_generators.mon K A
  have a0 : NaturalScalarFamilyCondition A fun _ => 0 := by simpa using al.nat 0
  have h1 (i t) : NaturalScalarFamilyCondition A fun τ => (z.map τ.φ).exists_finite_bihomogeneous_relations ν i t := by
    rcases t with t | t | t
    · exact al.mul _ _ (al.sub _ _ (al.mul _ _ (al.atom _ (ad_cube_apply_eq_ad_apply _ _).1) (al.atom _ (ad_cube_apply_eq_ad_apply _ _).2))
        (al.mul _ _ (al.atom _ (ad_cube_apply_eq_ad_apply _ _).1) (al.atom _ (ad_cube_apply_eq_ad_apply _ _).2))) (al.atom _ (number_field_polynomial_data_2 _ _))
    · simp only [OppositeUnipotentFactorization.exists_finite_bihomogeneous_relations, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
      split_ifs
      exacts [al.mul _ _ (al.atom _ (dot_product_singleton_words _ _)) (al.atom _ (core_condition_22 _ _)), a0]
    · exact al.mul _ _ (al.atom _ m1) (al.atom _ (linear_independence_eq _ _))
  refine (cartan_sum_bracket_generators.trop K A).log _ (local_congruence_of_intertwining.max _ _ local_congruence_of_intertwining.one (local_congruence_of_intertwining.sup _ _ fun ⟨t, j⟩ => local_congruence_of_intertwining.mul _ _ (local_congruence_of_intertwining.atom _ (al.div _ _
    (al.det _ _ fun i l => ?_) (al.det _ _ fun i l => al.atom _ (linear_independence_eq _ _)))) ?_))
  · simp only [Matrix.updateRow_apply]
    split_ifs
    exacts [h1 _ _, al.atom _ (linear_independence_eq _ _)]
  · rcases t with t | t | t
    exacts [local_congruence_of_intertwining.inv _ (local_congruence_of_intertwining.pow _ _ (local_congruence_of_intertwining.atom _ (al.atom _ m1))), local_congruence_of_intertwining.inv _ (local_congruence_of_intertwining.atom _ (al.atom _ m1)), local_congruence_of_intertwining.zero]

theorem field_bound_of_matrix_reduction (cartan_sum_bracket_generators : RingExpr.EquivariantRadialContraction) (ce : absolute_value_comparison_2) (matrix_reduction_of_auxiliary_bounds : adjoint_span_and_even_four_point_bounds) : height_constants_fraction_field_image := by
  intro K _ A S z J ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, core_condition_22, linear_independence_eq, analytic_compatibility, number_field_eq⟩
  have al := cartan_sum_bracket_generators.alg K A
  have local_congruence_of_intertwining := cartan_sum_bracket_generators.mon K A
  have tr := cartan_sum_bracket_generators.trop K A
  have h1 := (matrix_reduction_of_auxiliary_bounds K A).1
  have h2 (n) : IsFractionFieldImage A fun τ => coordinate_pow_mem_of_homogeneous_system τ.v (z.map τ.φ).b (z.map τ.φ).u n := .reindex_bounded_family <|
    tr.log _ (local_congruence_of_intertwining.sup _ _ fun q => local_congruence_of_intertwining.sup _ _ fun σ => local_congruence_of_intertwining.atom _ (al.det _ _ fun i j => al.div _ _
      (al.sub _ _ (al.atom _ (dot_product_singleton_words _ _)) (al.atom _ (dot_product_singleton_words _ _))) (al.sub _ _ (al.atom _ (m1 _)) (al.atom _ (m1 _)))))
  have h3 (x) : IsFractionFieldImage A fun τ => (z.map τ.φ).exponent_coordinate_weight J τ.v x := by
    obtain ⟨ν, κ⟩ := x
    obtain ⟨c1, c2⟩ := ce S K A (z.c ν) κ.ν (fun τ => wt τ.v (z.map τ.φ).b (z.map τ.φ).ξ) (number_field_eq ν)
      fun w j => h1 _ _ w _ _ m1 ad_cube_apply_eq_ad_apply j
    have curve_point_vanishing_of_fiber_hypotheses : IsFractionFieldImage A fun τ => local_component_lifting τ.v ((z.map τ.φ).c ν).q :=
      .reindex_bounded_family (tr.max _ _ tr.zero (tr.neg _ (tr.log _ (local_congruence_of_intertwining.atom _ (al.atom _ (number_field_eq ν).1)))))
    have integer_ring_criterion_of_saturation := curve_point_vanishing_of_fiber_hypotheses.exists_intermediate_field_with_indep_generators tr ((κ.2.2 : ℕ) / (J + 1)) (c := κ.α) (by simp [exponent_vector_bound.α])
    have curve_point_bound_of_auxiliary_bounds := curve_point_vanishing_of_fiber_hypotheses.exists_intermediate_field_with_indep_generators tr (3 * (((κ.2.2 : ℕ) / (J + 1)) ^ 2 * ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℚ))) (c := 3 * κ.z)
      (by simp [exponent_vector_bound.z, exponent_vector_bound.α])
    exact ((((((IsFractionFieldImage.reindex_bounded_family c1).ana_100 tr ((h2 1).fg_adjoin_and_is_transcendence_basis tr integer_ring_criterion_of_saturation)).add tr (h2 _)).fg_adjoin_and_is_transcendence_basis tr (h2 1)).exists_intermediate_field_with_indep_generators tr (2 * S.g - 2)
      (by simp)).add tr curve_point_bound_of_auxiliary_bounds).add tr ((IsFractionFieldImage.reindex_bounded_family (tr.add _ _ c2 (four_point_inequality_of_wronskian cartan_sum_bracket_generators κ.ν κ.m (number_field_eq ν)))).exists_intermediate_field_with_indep_generators tr S.A (by simp))
  have h4 : IsFractionFieldImage A fun τ => (z.map τ.φ).height_constant J τ.v := ((h2 _).exists_intermediate_field_with_indep_generators tr (2 * S.g - 2) (by simp)).log_quadratic_bound tr (.exists_local_analytic_factorization tr h3)
  exact ⟨h4, ((h4.exists_intermediate_field_with_indep_generators tr (S.m * (S.m - 1) / 2) (by simp)).add tr (.reindex_bounded_family
    (tr.log _ (cartan_sum_bracket_generators.mat K _ A _ (fun τ => z.V.map τ.φ) _ (fun i j => al.atom _ (linear_independence_eq i j)) (h1 _ _ _ _ _ m1 number_field_polynomial_data_2)).1))).fg_adjoin_and_is_transcendence_basis tr
    (.reindex_bounded_family (tr.log _ (cartan_sum_bracket_generators.mat K _ A _ (fun τ => z.V₁.map τ.φ) _ (fun i j => al.atom _ (analytic_compatibility i j)) (h1 _ _ _ _ _ m1 core_condition_22)).1))⟩

theorem paired_bounds_of_parity_reduction (ad : ValuationNormMeanHypotheses) (tendsto_coeff_sum_smul : RingExpr.EquivariantRadialContraction) (sp : IntegralZeroSetBounds.EquivariantRadialContraction) (exists_injective_matrix_extension : translated_threshold_height_condition) (matrix_reduction_of_auxiliary_bounds : height_constants_fraction_field_image) (ta : Tangent_1) (exists_iterate_stable_prime_subset : TranslatedThresholdFamily)
    (definable_of_prime_presentations : local_absolute_value_bound_2) : sub_100 := by
  intro I U K _ _ _ φ κ _ a hφ halg S F _ _ _ D J n' p A hD hn htan hmem ε hε
  obtain ⟨h0, n, n0, h⟩ := matrix_reduction_of_auxiliary_bounds K A S D.exists_exponential_counting_parameters J hmem
  have n1 : (0 : ℝ) < n := by positivity
  obtain ⟨C, Z, int_109, hC⟩ := tendsto_coeff_sum_smul.transfer I U K φ κ a hφ halg A _ h (fun L Ω _ _ _ t hB i => by
    have := hB.closed
    have scaled_det_eq_of_mem_span := ad.mean L Ω t hB
    have is_term_sum {f} (h : IsFractionFieldImage A f) : Isn_100 fun b : AbsoluteValueExtensionPoint L t => f ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ := by
      obtain ⟨n, n0, h⟩ := h
      have := (tendsto_coeff_sum_smul.valuation_matrix_of_block_normal_form K L Ω t hB i).1 A _ h
      simpa [n0] using scaled_det_eq_of_mem_span.map₂ (fun a _ => (n : ℝ)⁻¹ * a) _ _ (by simp) this this
    obtain ⟨F', _, _, _, j, hl⟩ := (sp.extend K F).1 Ω i
    obtain ⟨X, hX⟩ := sp.frames _ _ K F Ω _ _ _ hl D.X
    obtain ⟨σ, hσ⟩ := sp.exists_finsupp_finite_place_exponents _ _ K F Ω _ _ _ hl
    obtain ⟨x, ⟨h1, h2⟩, h3⟩ := ((definable_of_prime_presentations _ _ K F Ω _ _ _ hl D.X X σ hX hσ S D rfl hD).and
      ((ta K S.s S.r n' p D.b D.u).2 _ Ω _ _ hl.const)).exists
    have h4 := exists_iterate_stable_prime_subset S Ω F' _ h1 L t J n' p hB hn (h3.mpr htan)
    rw [h2] at h4
    exact (mul_nonneg n1.le (h4 (is_term_sum h0))).trans_eq (scaled_det_eq_of_mem_span.valuation_extension_condition_77.smul n _ (is_term_sum ⟨n, n0, h⟩)).symm) (n * ε) (by positivity)
  refine ⟨C / n, Z, int_109, hC.mono fun i hi E _ _ _ T hT => ?_⟩
  obtain ⟨h1, h2⟩ := hi E T hT
  have h3 : absolute_value_profile_condition T fun v => (D.exists_exponential_counting_parameters.map (φ i)).absolute_height_constant J v := h1.subset fun v wed_100 => mul_ne_zero n1.ne' wed_100
  refine ⟨h3, le_of_mul_le_mul_left (le_of_eq_of_le ?_ (h2.trans_eq ((exists_injective_matrix_extension E T).2.2.1 _ n h3).2)) n1⟩
  field_simp

end w_arith.ValuedFieldExtensions_5.Data_1.AdmissibleScale
