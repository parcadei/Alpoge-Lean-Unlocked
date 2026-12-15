import P.FilteredNilpotentGenerators_M69708

noncomputable section

namespace w_arith.EffectiveForm_1

open Module IntermediateFieldIndependence_2 IntermediateField DynamicalSetting_1 ValuedFieldExtensions_5 ValuedFieldExtensions_5.Data_1 ValuedFieldExtensions_5.IntegralZeroSetBounds IntermediateFieldPolynomial_7 ValuedFieldExtensions_5.wit_100.SignedPairingIdentities
open ValuedFieldExtensions_5.RingExpr (measure_estimate_of_continuous_graph)
open scoped Classical

namespace weighted_sum_le_height_error

def homogeneous_relation_condition_1 (π : HomogeneousEliminationData) (y : RelationTerm π → ℂ) : Prop :=
  ∃ C : ComplexFieldWithCoordinates, C.PolynomialGrowthFiltration (2 * π.n) ∧ ProjectiveImageCriterion (fun t => y (.inl (.inl t))) C.z ∧ StableLiftFamily π y C

theorem paired_frame_bound_of_det (cartan_sum_bracket_generators : RingExpr.EquivariantRadialContraction) {g s M : ℕ} (z : RootEnumerationCertificate base_field g s M) : (∃ Z V, normalized_place_data Z (fun v => z.log_106 v) V) ∧
    (∃ Z V, normalized_place_data Z (fun v => z.logarithmic_constant_1 v) V) ∧ ∃ Z V, normalized_place_data Z (fun v => z.exists_common_coordinate_indexing v) V := by
  obtain ⟨t₁, t₂, t₃⟩ := z.four_point_inequalities cartan_sum_bracket_generators (nonnegative_absolute_value_estimate cartan_sum_bracket_generators (global_height_condition_holds cartan_sum_bracket_generators))
  have h {f} (hf : RingExpr.EvenFourPointInequality ⊤ f) := (eventually_normalized_place_data cartan_sum_bracket_generators (U := pure ()) (φ := fun _ => RingHom.id base_field) (a := Empty.elim)
    (EventuallyFieldHom.eventually_field_hom_of_ring_hom _ (B := fun _ => base_field) fun _ => RingHom.id base_field)
    (have := AlgebraicClosure.isAlgebraic ℚ; Algebra.IsAlgebraic.tower_top (K := ℚ) _) hf).exists.choose_spec
  exact ⟨h t₁, h t₂, h t₃⟩

theorem le (sum_109 : ReductionAndAtlasHypotheses) (nhds_within_eq_of_generation_bounds : AnalyticAlgebraicHypotheses) (wl : ProjectiveModelCriteria) (real_imag_entry_realizations : rational_exponent_condition) (tt : adjoin_polynomial_condition_1) (chart_linear_comp_eq_transition : FieldPointFunctor) (n₁ n₂ n₃ : ℕ → ℤ)
    (t₁ : SublatticeShiftAndTailConditions fun g => (n₁ g : ℝ)) (t₂ : SublatticeShiftAndTailConditions fun g => (n₂ g : ℝ)) (t₃ : SublatticeShiftAndTailConditions fun g => (n₃ g : ℝ))
    (h : ∀ (L : Subfield ℂ) (t : ℂ), TrivialPolynomialReduction L t → ∀ (g s M N : ℕ) (C : ComplexFieldWithCoordinates) (D : MarkedFrame ℂ C.K g s M), D.PolynomialBranchConditions N →
      Isn_100 (fun β : AbsoluteValueExtensionPoint L t => D.exists_integral_matrix_of_real_roots.exists_common_coordinate_indexing (measure_estimate_of_continuous_graph β.1)) → 0 ≤ n₁ g * mul_volume_ball_le_lintegral_of_circle_average (fun β : AbsoluteValueExtensionPoint L t => D.exists_integral_matrix_of_real_roots.log_106 (measure_estimate_of_continuous_graph β.1)) +
        n₂ g * mul_volume_ball_le_lintegral_of_circle_average (fun β : AbsoluteValueExtensionPoint L t => D.exists_integral_matrix_of_real_roots.logarithmic_constant_1 (measure_estimate_of_continuous_graph β.1)) + n₃ g * mul_volume_ball_le_lintegral_of_circle_average fun β : AbsoluteValueExtensionPoint L t => D.exists_integral_matrix_of_real_roots.exists_common_coordinate_indexing (measure_estimate_of_continuous_graph β.1)) :
    ∃ C : HomogeneousEliminationData → ℝ, SublatticeShiftAndTailConditions C ∧ ∀ π, 0 < π.ε → ∀ (σ : base_field →+* ℂ) (y : RelationTerm π → base_field), homogeneous_relation_condition_1 π (σ ∘ y) →
      ∀ Z₁ Z₂ Z₃ V₁ V₂ V₃, normalized_place_data Z₁ (fun v => ((extract_weighted_indices π).map y).log_106 v) V₁ →
        normalized_place_data Z₂ (fun v => ((extract_weighted_indices π).map y).logarithmic_constant_1 v) V₂ → normalized_place_data Z₃ (fun v => ((extract_weighted_indices π).map y).exists_common_coordinate_indexing v) V₃ →
          -(π.ε * ht (y ∘ .inl) + C π) ≤ n₁ π.g * V₁ + n₂ π.g * V₂ + n₃ π.g * V₃ := by
  obtain ⟨k, -, eigenvalue_valuation_eq_of_integral_left_mul, hp, cartan_sum_bracket_generators, -⟩ := sum_109
  obtain ⟨tg, first_factor_relation_of_product, -, residue_approximation_of_discrete_norm, matrix_family_bounded_sum, h_arg_5848⟩ := inertia_action_of_finite_order (P := HomogeneousEliminationData) .id'
  obtain ⟨d, exists_rational_intertwiner_of_weight_vanishing⟩ := card_le_pow_of_binary_map_height_bound nhds_within_eq_of_generation_bounds wl (V := RelationTerm) first_factor_relation_of_product (fun _ => .inl) (fun _ => .inl) StableLiftFamily (stable_lift_of_transcendental_parameter nhds_within_eq_of_generation_bounds wl) (complex_realization_stable_lift chart_linear_comp_eq_transition real_imag_entry_realizations)
  obtain ⟨u₁, finite_index_system_data, u₃⟩ := tt HomogeneousEliminationData RelationTerm _ _ _ extract_weighted_indices tg residue_approximation_of_discrete_norm matrix_family_bounded_sum
  have cont_diff_at_smul_fderiv_apply {f} (hf : EvenFourPointInequality RelationTerm f) {n : ℕ → ℤ} (t : SublatticeShiftAndTailConditions fun g => (n g : ℝ)) : EvenFourPointInequality RelationTerm fun π τ => n π.g * f π τ :=
    nhds_within_eq_of_generation_bounds.trop.smul (fun _ => 1) hf (t.comp tg) (.const 1) fun π => ⟨one_ne_zero, n π.g, by simp⟩
  obtain ⟨C, residue_difference_mem, hC⟩ := nhds_within_eq_of_generation_bounds.transfer HomogeneousEliminationData RelationTerm _ _ _ ((subgroup_growth_fin_square first_factor_relation_of_product).pol_100 (.fin residue_approximation_of_discrete_norm)) d exists_rational_intertwiner_of_weight_vanishing _ HomogeneousEliminationData.ε
    (nhds_within_eq_of_generation_bounds.trop.add (nhds_within_eq_of_generation_bounds.trop.add (cont_diff_at_smul_fderiv_apply u₁ t₁) (cont_diff_at_smul_fderiv_apply finite_index_system_data t₂)) (cont_diff_at_smul_fderiv_apply u₃ t₃)) h_arg_5848
  refine ⟨C, residue_difference_mem, fun π hε σ y hy Z₁ Z₂ Z₃ V₁ V₂ V₃ a₁ a₂ a₃ => ?_⟩
  obtain ⟨E, _, _, _, T, hE, int_109⟩ := exists_common_field_of_definition hp (Finset.univ.image y ∪ (Z₁ ∪ Z₂ ∪ Z₃))
  obtain ⟨-, s1, s2, -⟩ := height_sum_condition_holds eigenvalue_valuation_eq_of_integral_left_mul.valuation_compatibility_16 hp E T
  obtain ⟨b₁, c₁⟩ := a₁ E T fun x hx => int_109 x (by simp [hx])
  obtain ⟨b₂, c₂⟩ := a₂ E T fun x hx => int_109 x (by simp [hx])
  obtain ⟨b₃, c₃⟩ := a₃ E T fun x hx => int_109 x (by simp [hx])
  have h1 := (hC π hε (fun L t hB x ⟨C, _, _, X, e, hf, Q, hQ⟩ => by
    obtain ⟨D, ok, e, -⟩ := hQ.germ_rigidity_of_local_constancy hf
    obtain ⟨h₁, h₂, h₃⟩ := D.exists_integral_matrix_of_real_roots.four_point_inequalities cartan_sum_bracket_generators (nonnegative_absolute_value_estimate cartan_sum_bracket_generators (global_height_condition_holds cartan_sum_bracket_generators))
    have tr := cartan_sum_bracket_generators.trop ℂ ⊤
    have m := (k.valuation_group_data.mean L ℂ t hB).valuation_extension_condition_77
    have is_term_sum := (cartan_sum_bracket_generators.valuation_matrix_of_block_normal_form ℂ L ℂ t hB (RingHom.id ℂ)).1 ⊤
    have e1 := m.add _ _ (is_term_sum _ (tr.add _ _ (tr.int _ (n₁ π.g) h₁) (tr.int _ (n₂ π.g) h₂))) (is_term_sum _ (tr.int _ (n₃ π.g) h₃))
    have e2 := m.add _ _ (is_term_sum _ (tr.int _ (n₁ π.g) h₁)) (is_term_sum _ (tr.int _ (n₂ π.g) h₂))
    simp only [e]
    exact (h L t hB _ _ _ _ C D ok (is_term_sum _ h₃)).trans_eq (e1.trans (congrArg₂ _ (e2.trans (congrArg₂ _
      (m.smul (n₁ π.g) _ (is_term_sum _ h₁)) (m.smul (n₂ π.g) _ (is_term_sum _ h₂)))) (m.smul (n₃ π.g) _ (is_term_sum _ h₃)))).symm) σ y hy E T
    fun c => int_109 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ c)))).2
  obtain ⟨d1, d2, -⟩ := s1 _ _ (s2 _ (n₁ π.g) b₁).1 (s2 _ (n₂ π.g) b₂).1
  rw [(s1 _ _ d1 (s2 _ (n₃ π.g) b₃).1).2.1, d2, (s2 _ (n₁ π.g) b₁).2, (s2 _ (n₂ π.g) b₂).2, (s2 _ (n₃ π.g) b₃).2,
    c₁, c₂, c₃] at h1
  exact le_of_mul_le_mul_left (by linarith) hE

theorem differential_elimination_bound (sum_109 : ReductionAndAtlasHypotheses) (nhds_within_eq_of_generation_bounds : AnalyticAlgebraicHypotheses) (h_arg_14089 : trace_bound_valuation_extension_condition) (hermitian_pairing_eq_twice_norm_sq : wit_100.witt_minpoly_parameter_inequality) (exists_nonarchimedean_approximation : wit_100.wronskian_product_span_inclusion) (reindex_sigma_of_admissible : wit_100.sta_100) (wl : ProjectiveModelCriteria)
    (real_imag_entry_realizations : rational_exponent_condition) (en : intermediate_field_condition_16) (li : Lift) (tt : adjoin_polynomial_condition_1) : ∃ B : ℕ → ℕ, SublatticeShiftAndTailConditions B ∧ ∀ (g n N s : ℕ) (A₀ ε : ℝ), 0 < ε →
      ∀ c : PolynomialFieldModel g n N s A₀, LatticeSpanningWitness g (33 * N ^ 2) c.X c.b
        (ε * ht c.a + B (g + n + N + N + N * N * (33 * N ^ 2 + 1) * N + sz ε⁻¹)) := by
  have ⟨k, no, eigenvalue_valuation_eq_of_integral_left_mul, hp, cartan_sum_bracket_generators, sp⟩ := sum_109
  have re := polynomial_elimination_condition_holds k.has_100 eigenvalue_valuation_eq_of_integral_left_mul.relation_of_nonmembership
  have chart_linear_comp_eq_transition := intermediate_valuation_law_1 k.has_100 eigenvalue_valuation_eq_of_integral_left_mul.valuation_compatibility_16 re (absolute_value_restriction_law k.has_100 eigenvalue_valuation_eq_of_integral_left_mul re)
    (absolute_value_comparison_law k.has_100 eigenvalue_valuation_eq_of_integral_left_mul eigenvalue_valuation_eq_of_integral_left_mul.absolute_value_compatibility_18 (absolute_value_extension_law eigenvalue_valuation_eq_of_integral_left_mul.poly) re)
  have exists_injective_matrix_extension := height_sum_condition_holds eigenvalue_valuation_eq_of_integral_left_mul.valuation_compatibility_16 hp
  have exists_uniform_exponent_for_matrix_coefficients := global_height_condition_of_filtration k.has_100 eigenvalue_valuation_eq_of_integral_left_mul.relation_of_nonmembership cartan_sum_bracket_generators.exists_complementary_rank_minor
  obtain ⟨C₁, t₁, h₁⟩ := le sum_109 nhds_within_eq_of_generation_bounds wl real_imag_entry_realizations tt chart_linear_comp_eq_transition (fun g => 4 - 5 * g) (fun g => g) (fun _ => 0)
    (by push_cast; fun_prop) (by push_cast; fun_prop) (.const _) fun L t hB g s M N C D ok is_term_sum =>
      (exists_iterate_stable_prime_subset k h_arg_14089 cartan_sum_bracket_generators sp re chart_linear_comp_eq_transition reindex_sigma_of_admissible hB ok no (matrix_valuation_transfer k.valuation_group_data h_arg_14089 cartan_sum_bracket_generators chart_linear_comp_eq_transition) hermitian_pairing_eq_twice_norm_sq is_term_sum).1
  obtain ⟨C₂, t₂, h₂⟩ := le sum_109 nhds_within_eq_of_generation_bounds wl real_imag_entry_realizations tt chart_linear_comp_eq_transition (fun g => -(2 * g + 1)) (fun g => 2 * g + 1) (fun g => 1 - g)
    (by push_cast; fun_prop) (by push_cast; fun_prop) (by push_cast; fun_prop) fun L t hB g s M N C D ok is_term_sum =>
      (exists_iterate_stable_prime_subset k h_arg_14089 cartan_sum_bracket_generators sp re chart_linear_comp_eq_transition reindex_sigma_of_admissible hB ok no (matrix_valuation_transfer k.valuation_group_data h_arg_14089 cartan_sum_bracket_generators chart_linear_comp_eq_transition) hermitian_pairing_eq_twice_norm_sq is_term_sum).2
  obtain ⟨B, span_pow_le_derivation_filtration, mul_pair_indexed_matrix_apply, hB⟩ := (t₁.bounded_sum_absolute_value_max t₂).bound
  refine ⟨B, span_pow_le_derivation_filtration, fun g n N s A₀ ε hε c => ?_⟩
  have hf := c.fixed
  have group_action_of_lie_data := exists_integral_tuple_of_valuation_bound hf.card
  obtain ⟨M, hM, Q, hQ⟩ := en base_field c.K c.X s c.b hf.branch (33 * N ^ 2)
  obtain ⟨⟨_, b₁⟩, hw⟩ := exists_filtered_section_pair sp c.X hf.prime_matrix_condition_of_siegel_geometry hf.low.1
  have nm := arithmetic_elimination_holds cartan_sum_bracket_generators.exists_complementary_rank_minor chart_linear_comp_eq_transition
  obtain ⟨σ₁, A₁, f₁, d₁⟩ := exists_integral_trace_denominator hf.branch one_pos (group_action_of_lie_data.mono (by omega)) hQ nm b₁
  obtain ⟨σ₂, A₂, f₂, d₂⟩ := exists_integral_trace_denominator hf.branch two_pos (group_action_of_lie_data.mono (by omega)) hQ nm (hw 2 le_rfl).choose_spec
  obtain ⟨σ₃, A₃, f₃, d₃⟩ := exists_integral_trace_denominator hf.branch (by omega) (group_action_of_lie_data.mono (by omega)) hQ nm (hw 7 (by omega)).choose_spec
  obtain ⟨σ₄, A₄, f₄, h_le_4040⟩ := exists_integral_trace_denominator hf.branch (by omega) (group_action_of_lie_data.mono (by omega)) hQ nm (hw 17 (by omega)).choose_spec
  let π : HomogeneousEliminationData := ⟨g, n, N, s, M, ε, σ₁, σ₂, σ₃, σ₄⟩
  let y : RelationTerm π → base_field :=
    Sum.elim c.a (Sum.elim (fun j => (Q j).val c.X.x) (Sum.elim (Sum.elim A₁ A₂) (Sum.elim A₃ A₄)))
  obtain ⟨σ, C', j, X', h_exists_141, hz, hx, hl, hσ, hm, -⟩ := li c.K c.C.z c.X c.C.energy_gap_le_perturbed_norm_sq.1
  have hX : ∀ᶠ _ : Unit in (pure () : Ultrafilter Unit), X'.x = j c.X.x := .of_forall fun _ => hx
  obtain ⟨_, e1, e2, spe_100⟩ := ((number_field_valuation_condition_holds_3 sp _ _ _ _ _ _ _ _ hl c.X (fun _ => X') _ hX hσ g 2 2 N N c.C.z s c.b c.e hf).and
    ((eventually_place_range_eq sp hl hσ (X := fun _ => X') hX hQ).and (eventually_place_values_eq hσ (X := fun _ => X') hX Q))).exists
  have hg : 2 ≤ prime_matrix_condition_of_siegel_geometry base_field c.K := hf.low.1.trans_eq hf.prime_matrix_condition_of_siegel_geometry.symm
  have hR : homogeneous_relation_condition_1 π (σ ∘ y) := ⟨C', (hm n _ (lifted_constraint_subspace c.C.energy_gap_le_perturbed_norm_sq)).2, (hm n _ (lifted_constraint_subspace c.C.energy_gap_le_perturbed_norm_sq)).1, X',
    fun w i => j (c.e w i), hz ▸ e1, fun i => h_exists_141 (Q i), ⟨e2, fun i => (congrFun spe_100 i).symm⟩,
    ⟨_, d₁.lift one_pos sp hx hl hσ hg⟩, ⟨_, d₂.lift two_pos sp hx hl hσ hg⟩, ⟨_, d₃.lift (by omega) sp hx hl hσ hg⟩,
    _, h_le_4040.lift (by omega) sp hx hl hσ hg⟩
  obtain ⟨D, ok, e, residue_coordinate_1⟩ := frame_relation_condition.germ_rigidity_of_local_constancy (π := π) (y := y) hf ⟨⟨hQ, fun _ => rfl⟩, ⟨_, d₁⟩, ⟨_, d₂⟩, ⟨_, d₃⟩, _, h_le_4040⟩
  obtain ⟨⟨Z₁, V₁, a₁⟩, ⟨Z₂, V₂, a₂⟩, Z₃, V₃, a₃⟩ := paired_frame_bound_of_det cartan_sum_bracket_generators ((extract_weighted_indices π).map y)
  have c1 : -(ε * ht c.a + C₁ π) ≤ (4 - 5 * g : ℤ) * V₁ + (g : ℤ) * V₂ + (0 : ℤ) * V₃ :=
    h₁ π hε σ y hR _ _ _ _ _ _ a₁ a₂ a₃
  have c2 : -(ε * ht c.a + C₂ π) ≤ (-(2 * g + 1) : ℤ) * V₁ + (2 * g + 1 : ℤ) * V₂ + (1 - g : ℤ) * V₃ :=
    h₂ π hε σ y hR _ _ _ _ _ _ a₁ a₂ a₃
  push_cast at c1 c2
  have hA : max (C₁ π) (C₂ π) ≤ B (g + n + N + N + N * N * (33 * N ^ 2 + 1) * N + sz ε⁻¹) := by
    refine (le_abs_self _).trans ((hB π).trans (Nat.cast_le.2 (mul_pair_indexed_matrix_apply ?_)))
    have hc := hf.card
    have : s * s * (33 * N ^ 2 + 1) * finrank_adjoin_le_card_of_galois_labels c.X ≤ N * N * (33 * N ^ 2 + 1) * N := by gcongr <;> omega
    show g + n + N + s + M + sz ε⁻¹ ≤ _
    omega
  rw [e] at a₁ a₂ a₃
  rw [← residue_coordinate_1, show c.b = D.b from congrArg RootEnumerationCertificate.b e]
  refine ⟨V₁, V₂, V₃, Z₃, ⟨_, _, Z₁, ok.one.1, ok.one.2, fun E _ _ _ T int_109 => ?_⟩,
    ⟨_, _, Z₂, ok.exists_hermitian_quadratic_potential.1, ok.exists_hermitian_quadratic_potential.2, fun E _ _ _ T int_109 => ?_⟩, by linarith [le_max_left (C₁ π) (C₂ π)],
    by linarith [le_max_right (C₁ π) (C₂ π)], fun E _ _ _ T S y int_109 hy => ?_⟩
  · exact Eq.trans (congrArg _ (funext fun v => congrArg (fun x => -Real.log x) (exists_uniform_exponent_for_matrix_coefficients base_field _ _ s _ ok.branch _ 1 M _ _ _
      one_pos (ok.exists_integral_tuple_of_valuation_bound.mono (by omega)) ok.eq_zero_of_grid_vanishing (Dua_100.pow_mul_mem_of_span_mul_le ok.one) v))) (a₁ E T int_109).2
  · exact Eq.trans (congrArg _ (funext fun v => congrArg (fun x => -Real.log x) (exists_uniform_exponent_for_matrix_coefficients base_field _ _ s _ ok.branch _ 2 M _ _ _
      two_pos (ok.exists_integral_tuple_of_valuation_bound.mono (by omega)) ok.eq_zero_of_grid_vanishing (Dua_100.pow_mul_mem_of_span_mul_le ok.exists_hermitian_quadratic_potential) v))) (a₂ E T int_109).2
  · exact (Finset.sum_le_sum fun v wed_100 => marked_frame_estimate k.has_100 re chart_linear_comp_eq_transition cartan_sum_bracket_generators.exists_complementary_rank_minor exists_uniform_exponent_for_matrix_coefficients sp exists_nonarchimedean_approximation ok _ ((exists_injective_matrix_extension E T).1 v) (hy v wed_100)).trans
      ((sum_finite_places_le_complexity T (a₃ E T int_109).1 (fun _ => le_max_left _ _) S).trans_eq (a₃ E T int_109).2)

end weighted_sum_le_height_error

theorem finite_intermediate_field_relations : polynomial_extension_condition_50 := by
  intro sum_109 nhds_within_eq_of_generation_bounds h_arg_14089 hermitian_pairing_eq_twice_norm_sq exists_nonarchimedean_approximation reindex_sigma_of_admissible wl real_imag_entry_realizations en li tt ⟨c, c₀, scaled_matrix_product_expansion, t₀, hS⟩
  obtain ⟨B, span_pow_le_derivation_filtration, hB⟩ := weighted_sum_le_height_error.differential_elimination_bound sum_109 nhds_within_eq_of_generation_bounds h_arg_14089 hermitian_pairing_eq_twice_norm_sq exists_nonarchimedean_approximation reindex_sigma_of_admissible wl real_imag_entry_realizations en li tt
  have hp := sum_109.place
  have inu_100 : SublatticeShiftAndTailConditions fun p : ℕ × ℕ × eval_translated_entry => p.2.2.val⁻¹ := .bounded_sum_inv (by fun_prop)
  refine ⟨fun p => c (p.1, p.2, 2, 2), fun p => c₀ (p.1, p.2, 2, 2), fun p => p.2.2.val + B (p.1 + p.2.1 +
    c (p.1, p.2.1, 2, 2) + c (p.1, p.2.1, 2, 2) + c (p.1, p.2.1, 2, 2) * c (p.1, p.2.1, 2, 2) *
      (33 * c (p.1, p.2.1, 2, 2) ^ 2 + 1) * c (p.1, p.2.1, 2, 2) + sz (((((p.2.1 + 1) * (p.2.1 + 1) +
        c (p.1, p.2.1, 2, 2) : ℕ) : ℝ) * (c₀ (p.1, p.2.1, 2, 2) + 1) + 1) * p.2.2.val⁻¹)), by fun_prop, by fun_prop,
    SublatticeShiftAndTailConditions.bounded_sum_absolute_value_add (by fun_prop) (span_pow_le_derivation_filtration.comp (SublatticeShiftAndTailConditions.add (by fun_prop) (SublatticeShiftAndTailConditions.bounded_sum_absolute_value_mul (by fun_prop) inu_100).size)).derivation_valuation_bound_mono,
    fun g n hg => ?_⟩
  obtain ⟨N, A₀, hN, h₀, hA, hS⟩ := hS g n 2 2 hg le_rfl le_rfl
  refine ⟨N, A₀, hN, h₀, fun ε hε => ⟨_, rfl, fun F K _ _ _ _ _ _ C hK => ?_⟩⟩
  simp only [← hN, ← h₀]
  obtain ⟨L, X, s, b, e, hf, cont_diff_at_smul_fderiv_apply⟩ := hS F K C hK
  set κ : ℝ := (((n + 1) * (n + 1) + N : ℕ) : ℝ) * (A₀ + 1) with hκ
  have h_loc_8506 : 0 ≤ κ := by positivity
  let z : PolynomialFieldModel g n N s A₀ := ⟨F, K, C, X, b, e, hf.top, cont_diff_at_smul_fderiv_apply.height⟩
  have h1 := hB g n N s A₀ (ε / (κ + 1)) (by positivity) z
  rw [inv_div, div_eq_mul_inv (κ + 1)] at h1
  have h3 : 0 ≤ C.H := ht_nonneg_of_number_field hp _
  have h4 := valuation_extension_law_1 hp (height_sum_condition_holds sum_109.val.valuation_compatibility_16 hp) _ z.a ((A₀ + 1) * (C.H + 1)) (by
    rintro (t | t)
    · exact ((height_singleton_le hp (fun t => C.G.coeff (box t)) t).trans (coefficient_height_bounds hp C box).2).trans (by nlinarith)
    · exact ((height_singleton_le hp b t).trans cont_diff_at_smul_fderiv_apply.height).trans (by nlinarith))
  replace h4 : ht z.a ≤ κ * (C.H + 1) := by
    rw [hκ, mul_assoc]
    refine h4.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity))
    simpa using le_of_add_le_right cont_diff_at_smul_fderiv_apply.card
  have h5 : ε / (κ + 1) * ht z.a ≤ ε * (C.H + 1) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h4.trans (by nlinarith)) hε.le
  obtain ⟨V₁, V₂, V₃, Z, h1, h2, h3, h4, h5⟩ := h1.mono (add_le_add_left h5 _)
  refine ⟨X, s, b, V₁, V₂, Z, ⟨cont_diff_at_smul_fderiv_apply.branch, ⟨cont_diff_at_smul_fderiv_apply.branch.inj, cont_diff_at_smul_fderiv_apply.ne, cont_diff_at_smul_fderiv_apply.der_100⟩, cont_diff_at_smul_fderiv_apply.rat.1, cont_diff_at_smul_fderiv_apply.card⟩, cont_diff_at_smul_fderiv_apply.height, h1, h2,
    by linarith, fun E _ _ _ T S y int_109 hy => ?_⟩
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  refine (mul_le_mul_of_nonneg_left (h5 E T S y int_109 hy) (by linarith)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end w_arith.EffectiveForm_1
