import P.CardLePowOfBinaryMapHeightBound_M51876
import P.ThetaRelationsOfBase_M77754

noncomputable section

namespace w_arith.EffectiveForm_1

open Module IntermediateFieldIndependence_2 IntermediateField DynamicalSetting_1 ValuedFieldExtensions_5 ValuedFieldExtensions_5.Data_1 ValuedFieldExtensions_5.IntegralZeroSetBounds
open ValuedFieldExtensions_5.RingExpr (measure_estimate_of_continuous_graph)
open scoped Classical

namespace is_dedekind_order

structure HomogeneousEliminationData where
  S : ValuativeRankOneBounds
  (n J a n' : ℕ)
  (A₀ ε : ℝ)
  p : Fin n' → MvPolynomial (Fin S.s) ℤ
  hp : ∀ j, primrec_homogeneous_vanishing_bound (p j) ≤ a
  le : S.s ≤ S.L ∧ S.r ≤ S.L ∧ n' ≤ S.L ∧ S.L' ≤ S.L * S.m * S.L + S.L
  le' : S.M ≤ S.L * S.L * (S.L + 1) * S.L ∧ S.M' ≤ S.L * S.L * (S.L' + 1) * S.L ∧ S.M₁ ≤ S.L * S.L * (S.L₁ + 1) * S.L

def HomogeneousEliminationData.addition_formula_derivatives (π : HomogeneousEliminationData) : ℕ × ℝ × eval_translated_entry :=
  (π.S.g + π.n + π.S.n₀ + π.S.n₁ + π.S.A + π.S.L + π.S.L₁ + π.J + π.S.m + π.a, π.A₀, exi_112 π.ε)

instance : Pol_100 HomogeneousEliminationData := ⟨fun π => sz π.addition_formula_derivatives⟩

def HomogeneousEliminationData.neg_mul_error_bound (π : HomogeneousEliminationData) : ℝ := π.ε / (Nat.card (IndependentTriple π.S π.n) * (π.A₀ + 1) + 1)

theorem elimination_error_reciprocal_sum_bounded : SublatticeShiftAndTailConditions HomogeneousEliminationData.S ∧ SublatticeShiftAndTailConditions HomogeneousEliminationData.n ∧ SublatticeShiftAndTailConditions HomogeneousEliminationData.J ∧ SublatticeShiftAndTailConditions HomogeneousEliminationData.a ∧ SublatticeShiftAndTailConditions HomogeneousEliminationData.n' ∧ SublatticeShiftAndTailConditions fun π : HomogeneousEliminationData => π.neg_mul_error_bound⁻¹ := by
  have k : SublatticeShiftAndTailConditions HomogeneousEliminationData.addition_formula_derivatives := SublatticeShiftAndTailConditions.id' (α := HomogeneousEliminationData)
  have t {f : HomogeneousEliminationData → ℕ} (h : ∀ π : HomogeneousEliminationData, f π ≤ π.S.g + π.n + π.S.n₀ + π.S.n₁ + π.S.A + π.S.L + π.S.L₁ + π.J + π.S.m +
    π.a) : SublatticeShiftAndTailConditions f := k.exists_level_three_translate.hei_100 h
  have L : SublatticeShiftAndTailConditions fun π : HomogeneousEliminationData => π.S.L := t fun _ => by omega
  have L₁ : SublatticeShiftAndTailConditions fun π : HomogeneousEliminationData => π.S.L₁ := t fun _ => by omega
  have m : SublatticeShiftAndTailConditions fun π : HomogeneousEliminationData => π.S.m := t fun _ => by omega
  have L' : SublatticeShiftAndTailConditions fun π : HomogeneousEliminationData => π.S.L' := SublatticeShiftAndTailConditions.hei_100 (by fun_prop) fun π => π.le.2.2.2
  have M : SublatticeShiftAndTailConditions fun π : HomogeneousEliminationData => π.S.M := SublatticeShiftAndTailConditions.hei_100 (by fun_prop) fun π => π.le'.1
  have M' : SublatticeShiftAndTailConditions fun π : HomogeneousEliminationData => π.S.M' := SublatticeShiftAndTailConditions.hei_100 (by fun_prop) fun π => π.le'.2.1
  have M₁ : SublatticeShiftAndTailConditions fun π : HomogeneousEliminationData => π.S.M₁ := SublatticeShiftAndTailConditions.hei_100 (by fun_prop) fun π => π.le'.2.2
  have n : SublatticeShiftAndTailConditions HomogeneousEliminationData.n := t fun _ => by omega
  have S : SublatticeShiftAndTailConditions HomogeneousEliminationData.S := ((((((k.exists_level_three_translate.add L).add L).add L').add M).add M').add M₁).bounded_sum_of_size_le_1 fun π => by
    have := π.le
    rw [rank_bound_size_eq_sum, expression_bound_nat_cast, HomogeneousEliminationData.addition_formula_derivatives]
    omega
  refine ⟨S, n, t fun _ => by omega, t fun _ => by omega, L.hei_100 fun π => π.le.2.2.1, ?_⟩
  simp only [HomogeneousEliminationData.neg_mul_error_bound, inv_div]
  exact (((subgroup_growth_of_bounded_sum S n).2.derivation_valuation_bound_mono.bounded_sum_absolute_value_mul (k.snd.exists_level_three_translate.bounded_sum_absolute_value_add (.const 1))).bounded_sum_absolute_value_add (.const 1)).bounded_sum_div k.snd.snd

theorem subfield_condition_top {k : Type} [Field k] {S : ValuativeRankOneBounds} (z : FiniteScaleParameters k S) : z.point_lies_in_open (⊤ : Subfield k) := by
  simp [FiniteScaleParameters.point_lies_in_open, OppositeUnipotentFactorization.point_lies_in_open]

theorem paired_bounds_of_parity_reduction (ol : ReductionAndAtlasHypotheses) (nhds_within_eq_of_generation_bounds : AnalyticAlgebraicHypotheses) (wl : ProjectiveModelCriteria) (real_imag_entry_realizations : rational_exponent_condition) (gt : height_constant_four_point_inequality) (coeff_add_2 : FinitePrefixPermutation) (matrix_reduction_of_auxiliary_bounds : AdmissibleScale.height_constants_fraction_field_image)
    (exists_iterate_stable_prime_subset : AdmissibleScale.TranslatedThresholdFamily) : ∃ B : ℕ → ℕ, SublatticeShiftAndTailConditions B ∧ ∀ π : HomogeneousEliminationData, 0 < π.neg_mul_error_bound → AdmissibleScale.polynomial_degree_bound_6 π.S.g π.S.n₀ π.S.n₁ π.S.A →
      ∀ (σ : base_field →+* ℂ) (c : IndependentTriple π.S π.n → base_field) (z : FiniteScaleParameters base_field π.S), Bou_100 π.p (σ ∘ Sum.elim c (exists_geometric_bound_of_generators z)) →
        valued_extension_condition.number_field_descent fun E _ _ _ => ∀ T : Ext E, (∀ i, GeneratedFunctionAlgebra E (c i)) → z.point_lies_in_open (algebraMap E base_field).fieldRange →
          absolute_value_profile_condition T (fun v => z.absolute_height_constant π.J v) ∧
            -(finrank ℚ E * (π.neg_mul_error_bound * ht c + B (sz π.addition_formula_derivatives))) ≤ T.lie_word_functional_of_graph_condition fun v => z.absolute_height_constant π.J v := by
  obtain ⟨S, n, J, a, n', eval_append_rename_right⟩ := elimination_error_reciprocal_sum_bounded
  obtain ⟨C, residue_difference_mem, hC⟩ := nhds_within_eq_of_generation_bounds.transfer HomogeneousEliminationData (fun π => IndependentTriple π.S π.n ⊕ PairedCoordinateIndices π.S) (fun π => IndependentTriple π.S π.n) (fun _ => .inl)
    (fun π => Bou_100 π.p) (subgroup_growth_of_bounded_sum S n) (polynomial_bound_of_homogeneous_bounds nhds_within_eq_of_generation_bounds wl S n n' a HomogeneousEliminationData.p HomogeneousEliminationData.hp) (fun π => card_le_pow_of_binary_map_height_bound nhds_within_eq_of_generation_bounds wl coeff_add_2 real_imag_entry_realizations π.p) _ HomogeneousEliminationData.neg_mul_error_bound
    (gt HomogeneousEliminationData _ HomogeneousEliminationData.S (fun π => (extract_weighted_indices π.S).map .inr) HomogeneousEliminationData.J S J) eval_append_rename_right
  obtain ⟨B, span_pow_le_derivation_filtration, -, hB⟩ := residue_difference_mem.bound
  refine ⟨B, span_pow_le_derivation_filtration, fun π h0 hn σ c z hR E _ _ _ T hc hz => ?_⟩
  obtain ⟨h1, h2⟩ := hC π h0 (fun L τ hL x ⟨ht, C, _, _, X, e, _, f, Q, o, hx⟩ => by
    simp only [map_inr_coordinates_eq_parameters x _ hx]
    refine exists_iterate_stable_prime_subset _ ℂ C.K _ o L τ π.J π.n' π.p hL hn ht ?_
    obtain ⟨n, n0, h⟩ := (matrix_reduction_of_auxiliary_bounds ℂ ⊤ _ (exists_limit_polynomial_system (x ∘ .inl) X e f Q).exists_exponential_counting_parameters π.J (subfield_condition_top _)).1
    have := (ol.term.valuation_matrix_of_block_normal_form ℂ L ℂ τ hL (.id ℂ)).1 ⊤ _ h
    have h2 := (ol.exists_map_of_projective_relations.valuation_group_data.mean L ℂ τ hL).map₂ (fun a _ => (n : ℝ)⁻¹ * a) _ _ (by simp) this this
    simp only [ne_eq, Nat.cast_eq_zero, n0, not_false_eq_true, inv_mul_cancel_left₀] at h2
    exact h2) σ _ hR E T (by
      rintro (i | i)
      exacts [hc i, RingHom.mem_fieldRange.mp (coeff_mem_of_mem_span hz i)])
  refine ⟨h1, le_trans (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))) h2⟩
  exact add_le_add le_rfl ((le_abs_self _).trans (hB π))

end is_dedekind_order

open is_dedekind_order ValuedFieldExtensions_5.Data_1.AdmissibleScale in
theorem intermediate_field_polynomial_family : polynomial_descent_condition_16 := by
  intro ol nhds_within_eq_of_generation_bounds wlo wf wl real_imag_entry_realizations en li gt
  have ⟨k, mul_le_small_rpow, v, hp, t, sp⟩ := ol
  have re := polynomial_elimination_condition_holds k.has_100 v.relation_of_nonmembership
  have chart_linear_comp_eq_transition := intermediate_valuation_law_1 k.has_100 v.valuation_compatibility_16 re (absolute_value_restriction_law k.has_100 v re) (absolute_value_comparison_law k.has_100 v v.absolute_value_compatibility_18 (absolute_value_extension_law v.poly) re)
  have no := arithmetic_elimination_holds t.exists_complementary_rank_minor chart_linear_comp_eq_transition
  have ce := matrix_condition_of_equivariant_contraction wlo.1 t chart_linear_comp_eq_transition (radial_estimate_of_regular k.has_100 t re)
  have exists_rational_intertwiner_of_weight_vanishing := interpolation_estimate_of_regular k.has_100 re
  have ta := tangent_of_valuation_conditions t.exists_complementary_rank_minor
  have exists_injective_matrix_extension := height_sum_condition_holds v.valuation_compatibility_16 hp
  have closed_of_valuation_comparison := compare_local_measure_profiles t.exists_complementary_rank_minor chart_linear_comp_eq_transition no ce exists_rational_intertwiner_of_weight_vanishing exists_injective_matrix_extension (global_height_condition_of_filtration k.has_100 v.relation_of_nonmembership t.exists_complementary_rank_minor)
  have coeff_add_2 := signed_coordinate wlo.1 sp chart_linear_comp_eq_transition (real_absolute_value_estimate k.has_100 v.relation_of_nonmembership) no
  obtain ⟨B, span_pow_le_derivation_filtration, hB⟩ := is_dedekind_order.paired_bounds_of_parity_reduction ol nhds_within_eq_of_generation_bounds wl real_imag_entry_realizations gt coeff_add_2 (field_bound_of_matrix_reduction t (global_height_condition_holds t) (nonnegative_absolute_value_estimate t (global_height_condition_holds t)))
    (exists_iterate_stable_prime_subset k mul_le_small_rpow wlo.1 wlo.2.2.1 wf ce exists_rational_intertwiner_of_weight_vanishing ta (absolute_value_comparison_condition_holds_2 k.has_100) (matrix_valuation_transfer k.valuation_group_data wlo.2.1 t chart_linear_comp_eq_transition))
  refine ⟨fun x => B (sz x), (span_pow_le_derivation_filtration.comp (SublatticeShiftAndTailConditions.size .id')).derivation_valuation_bound_mono, ?_⟩
  intro g n n₀ n₁ A N L₁ J m s n' A₀ ε p hA hn hm hε a ha
  refine ⟨_, rfl, fun F K _ _ _ _ _ _ C L X b e r u f₁ Z V hf hL hV hb hs f hlo_136 => ?_⟩
  have h (c : AdmissibleScale.PolynomialFieldModel g n n₀ n₁ N L₁ J m s r n' A₀ p) (hE : ∀ t, GeneratedFunctionAlgebra c.E (c.a t)) :
      c.l ≤ m * (m - 1) / 2 * c.y + finrank ℚ c.E * (c.V + ε * (c.C.H + 1) +
        (B (sz (g + n + n₀ + n₁ + A + N + L₁ + J + m + a, A₀, exi_112 ε)) : ℝ) + ε * c.h) := by
    have hN := c.fixed.card
    have hr := c.matrix_abs_value_polynomial_direction.1
    obtain ⟨M, hM, M', hM', M₁, hM₁, σ, σ', σ₁, f, f₁, Q, Q', Q₁, hD⟩ := equivariant_addition_criterion sp en no base_field c.K g n₀ n₁ m s r N N _ L₁
      c.C.z c.X c.b c.e c.u c.fixed hm (eventual_invariant_pair_approximation hN m).1 ((eventual_invariant_pair_approximation hN m).2 _ hL) A c.q c.c
      fun ν => ⟨(c.hc ν).1, fun w hw => ((c.hc ν).2 w hw).1⟩
    obtain ⟨h1, h2⟩ := c.upper A M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁ _ rfl hD
    have le (L : ℕ) : s * s * (L + 1) * finrank_adjoin_le_card_of_galois_labels c.X ≤ N * N * (L + 1) * N := by gcongr <;> omega
    let π : HomogeneousEliminationData := ⟨⟨g, n₀, n₁, A, m, s, r, M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩, n, J, a, n', A₀, ε, p, ha,
      ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, le_rfl⟩,
      hM.trans (le _), hM'.trans (le _), hM₁.trans (le _)⟩
    obtain ⟨h3, h4⟩ := ApproximateRootTranslations.swap _ (fun ν w i => ∑ j, homogeneous_relations_change_basis (S := π.S) c.a ν w i j • c.e w j) (fun ν w hw => by
      funext i
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [homogeneous_relations_change_basis, dite_eq_left hw]
      rfl) hD
    obtain ⟨τ, hR⟩ := independent_triple_specialization li (number_field_valuation_condition_holds_3 sp) (number_field_absolute_value_bound_holds sp) ta (S := π.S) (c := c.a) (p := p) c.C.energy_gap_le_perturbed_norm_sq.1 c.matrix_abs_value_polynomial_direction
      ⟨projective_image_of_box_coefficients c.C.energy_gap_le_perturbed_norm_sq, c.X, c.e, c.fixed, Sum.elim f f₁, Sum.elim Q (Sum.elim Q' Q₁), h3,
        congrArg exists_geometric_bound_of_generators h4.symm⟩
    obtain ⟨h5, abv_100, h7⟩ := c.class_parameter_le_card_mul hp (valuation_extension_law_1 hp exists_injective_matrix_extension) hA
    set κ : ℝ := Fintype.card (AdmissibleScale.IndexedClassPresentation g n n₀ n₁ s r) * (A₀ + 1) with hκ
    have h_loc_8506 : 0 ≤ κ := by positivity
    have he : π.neg_mul_error_bound = ε / (κ + 1) := by rw [HomogeneousEliminationData.neg_mul_error_bound, Nat.card_eq_fintype_card]
    obtain ⟨h_loc_9582, h_loc_102⟩ := hB π (he ▸ by positivity) hn τ c.a _ hR c.E c.T hE h1
    rw [← mul_assoc, ← hκ] at h7
    have hlo_156 : π.neg_mul_error_bound * ht c.a ≤ ε * (c.C.H + 1 + c.h) := by
      rw [he, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_left (h7.trans (by nlinarith)) hε.le
    have h_loc_5274 := mul_le_mul_of_nonneg_left hlo_156 (Nat.cast_nonneg (finrank ℚ c.E))
    have h12 := (add_le_add h_loc_102 le_rfl).trans (h2 h_loc_9582)
    change _ ≤ _ + _ * (_ + (B (sz π.addition_formula_derivatives) : ℝ) + _)
    linarith
  have transcendence_basis_scaled_option : Dua_100 X m f := by
    obtain ⟨-, -, h3⟩ := sp.dim base_field K X m (hf.prime_matrix_condition_of_siegel_geometry ▸ hf.low.1)
    refine ⟨linearIndependent_iff_card_eq_finrank_span.mpr ?_, hlo_136⟩
    rw [Set.finrank, hlo_136, h3 hm, hf.prime_matrix_condition_of_siegel_geometry, Fintype.card_fin]
  obtain ⟨Z', hZ'⟩ := coeff_add_2 base_field K g n₀ n₁ m s _ N N _ L₁ C.z X b e u hf.top hm (eventual_invariant_pair_approximation hf.card m).1
    ((eventual_invariant_pair_approximation hf.card m).2 _ hL) f f₁ transcendence_basis_scaled_option hV.1
  let a₀ : (Fin (n + 1) × Fin (n + 1)) ⊕ Fin s ⊕ (Fin r × Fin s) → base_field :=
    Sum.elim (fun t => C.G.coeff (box t)) (Sum.elim b fun t => u t.1 t.2)
  refine ⟨Z' ∪ Z ∪ Finset.univ.image a₀, fun E _ _ _ T c q h' y l int_109 hc hq hu hy hl hvol hinf hfin => ?_⟩
  have h₀ (i) : GeneratedFunctionAlgebra E (a₀ i) := int_109 _ (by simp)
  refine h ⟨F, K, E, C, X, b, e, u, T, fun ν w i j => up (c ν w i j), fun ν => up (q ν), h', V, T.lie_word_functional_of_graph_condition y, T.lie_word_functional_of_graph_condition l,
    hf.top, hb, hs, fun ν => ⟨by simpa using (hc ν).1, fun w hw => ⟨?_, ((hc ν).2 w hw).2⟩⟩, hq, hu, ?_⟩ ?_
  · have := (algebraMap E base_field).map_det (c ν w)
    exact fun h0 => ((hc ν).2 w hw).1 ((map_eq_zero _).mp (this.trans h0))
  · intro A M M' M₁ σ σ' σ₁ f' f₁' Q Q' Q₁ D hD h_loc_10103
    obtain ⟨h1, h2, h3⟩ := hZ' (algebraMap E base_field).fieldRange (fun a ha => int_109 a (by simp [ha])) A _ _
      M M' M₁ σ σ' σ₁ f' f₁' Q Q' Q₁ (fun ν => ⟨_, rfl⟩) (fun ν w i j => ⟨_, rfl⟩) D hD h_loc_10103
    subst hD
    have h4 := closed_of_valuation_comparison E T ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩ K _ N J f f₁ Z V y l h_loc_10103
      le_rfl transcendence_basis_scaled_option hV (fun a ha => int_109 a (by simp [ha])) (fun i j => RingHom.mem_fieldRange.mp (h2 i j))
      fun i j => RingHom.mem_fieldRange.mp (h3 i j)
    exact ⟨h1, h4 ⟨⟨hy, hl⟩, hvol, hinf, hfin⟩⟩
  · rintro (t | t | t | t | t)
    exacts [h₀ (.inl t), h₀ (.inr (.inl t)), h₀ (.inr (.inr t)), ⟨_, rfl⟩, ⟨_, rfl⟩]

end w_arith.EffectiveForm_1
