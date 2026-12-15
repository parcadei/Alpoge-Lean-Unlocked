import P.FgAdjoinAndIsTranscendenceBasis_M92710
import P.Core_M22239

noncomputable section

namespace w_arith.EffectiveForm_1

open Module IntermediateFieldIndependence_2 IntermediateField DynamicalSetting_1 ValuedFieldExtensions_5 ValuedFieldExtensions_5.Data_1 ValuedFieldExtensions_5.IntegralZeroSetBounds IntermediateFieldPolynomial_7
open ValuedFieldExtensions_5.RingExpr (valuation_scale)
open scoped Classical

namespace has_finite_residue_fields

structure HomogeneousEliminationData where
  (g n n₀ n₁ N s M : ℕ)

instance : Pol_100 HomogeneousEliminationData := ⟨fun π => π.g + π.n + π.n₀ + π.n₁ + π.N + π.s + π.M⟩

theorem inertia_action_of_finite_order {P : Type} [Pol_100 P] {ρ : P → HomogeneousEliminationData} (h : SublatticeShiftAndTailConditions ρ) : (SublatticeShiftAndTailConditions fun π => (ρ π).g) ∧ (SublatticeShiftAndTailConditions fun π => (ρ π).n) ∧
    (SublatticeShiftAndTailConditions fun π => (ρ π).n₀) ∧ (SublatticeShiftAndTailConditions fun π => (ρ π).n₁) ∧ (SublatticeShiftAndTailConditions fun π => (ρ π).N) ∧ (SublatticeShiftAndTailConditions fun π => (ρ π).s) ∧
    SublatticeShiftAndTailConditions fun π => (ρ π).M := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h.bounded_sum_of_size_le_1 fun π => by simp only [sz, id]; omega

theorem elimination_weight_le {n₀ n₁ : ℕ} (w : homogeneous_elimination_estimate n₀ n₁) : w.1 ≤ 2 * n₀ + n₁ + 2 := by
  have := w.2
  simp only [homogeneous_elimination_estimate, Finset.mem_insert, Finset.mem_singleton] at this
  omega

theorem subgroup_growth_of_elimination {P : Type} [Pol_100 P] (n₀ n₁ : P → ℕ) : subgroup_growth_condition fun π => homogeneous_elimination_estimate (n₀ π) (n₁ π) :=
  ⟨fun _ => inferInstance, (SublatticeShiftAndTailConditions.const 5).hei_100 fun π => by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]; exact Finset.card_le_five⟩

theorem bounded_sum_of_elimination {P : Type} [Pol_100 P] {n₀ n₁ : P → ℕ} (h₀ : SublatticeShiftAndTailConditions n₀) (h₁ : SublatticeShiftAndTailConditions n₁)
    (w : ∀ π, homogeneous_elimination_estimate (n₀ π) (n₁ π)) : SublatticeShiftAndTailConditions fun π => (w π).1 :=
  SublatticeShiftAndTailConditions.hei_100 (g := fun π => 2 * n₀ π + n₁ π + 2) (by fun_prop) fun π => elimination_weight_le (w π)

theorem branch_index_growth {P : Type} [Pol_100 P] {g n₀ n₁ : P → ℕ} (hg : SublatticeShiftAndTailConditions g) (h₀ : SublatticeShiftAndTailConditions n₀) (h₁ : SublatticeShiftAndTailConditions n₁) :
    subgroup_growth_condition fun π => branch_index_type (g π) (n₀ π) (n₁ π) := by
  refine (subgroup_growth_of_elimination n₀ n₁).finsum_sigma_of_finite_support (.fin ?_)
  have := bounded_sum_of_elimination (P := Σ π, homogeneous_elimination_estimate (n₀ π) (n₁ π)) (h₀.comp (.finsum_sigma_of_finite_support .id')) (h₁.comp (.finsum_sigma_of_finite_support .id')) fun p => p.2
  exact ((SublatticeShiftAndTailConditions.const 2).mul this).fg_adjoin_and_is_transcendence_basis.mul (hg.comp (.finsum_sigma_of_finite_support .id')).fg_adjoin_and_is_transcendence_basis

abbrev RelationTerm (π : HomogeneousEliminationData) : Type := Box π.n ⊕ Fin π.s ⊕ Fin π.M ⊕ branch_index_type π.g π.n₀ π.n₁ × Fin π.M

def frame_relation_condition (π : HomogeneousEliminationData) {k K : Type} [Field k] [Field K] [Algebra k K] (y : RelationTerm π → k) (X : Frame k K)
    (f : branch_index_type π.g π.n₀ π.n₁ → K) : Prop := frame_coordinate_bound π.N X (fun i => y (.inr (.inl i))) ∧ ∃ Q,
  frame_place_condition X (fun i => y (.inr (.inl i))) π.N (fun j => y (.inr (.inr (.inl j)))) Q ∧
    ∀ t, y (.inr (.inr (.inr t))) = (Q t.2).val (f t.1)

def StableLiftFamily (π : HomogeneousEliminationData) (y : RelationTerm π → ℂ) (C : ComplexFieldWithCoordinates) : Prop := ∃ X e,
  FunctionFieldFrameBounds π.g π.n₀ π.n₁ π.N π.N C.z X (fun i => y (.inr (.inl i))) e ∧ frame_relation_condition π y X fun j => e j.1 j.2

theorem stable_lift_of_transcendental_parameter (nhds_within_eq_of_generation_bounds : AnalyticAlgebraicHypotheses) (wl : ProjectiveModelCriteria) (Γ : AnalyticLocalSection) (ρ : Γ.P → HomogeneousEliminationData) (y : ∀ π, Γ.X π → RelationTerm (ρ π) → ℂ) (C)
    (h : SublatticeShiftAndTailConditions ρ) (hy : parameterized_family_condition Γ (fun π => RelationTerm (ρ π)) y) (hC : TranscendentalParameter Γ C) :
    matrix_abs_value Γ fun π x => StableLiftFamily (ρ π) (y π x) (C π x) := by
  obtain ⟨hg, -, h₀, h₁, hN, hs, hM⟩ := inertia_action_of_finite_order h
  refine wl.bounded_parameter_frame_relation (R := fun π x X f => frame_relation_condition (ρ π) (y π x) X f) hC hs (fg_adjoin_and_is_transcendence_basis hy fun _ i => .inr (.inl i)) hg h₀ h₁ hN
    fun Γ' τ X e hX he _ => ?_
  have p : BoundedCurveFrames Γ' (τ.transcendental_second_coordinate C) X _ _ := ⟨hC.pull τ, hX, hs.comp τ.inertia_action_of_finite_order, fg_adjoin_and_is_transcendence_basis (hy.pull τ) fun _ i => .inr (.inl i)⟩
  refine nhds_within_eq_of_generation_bounds.defs.and (wl.exact p (hN.comp τ.inertia_action_of_finite_order)) (nhds_within_eq_of_generation_bounds.pl.ex p.cur (.fin (hM.comp τ.inertia_action_of_finite_order)) fun Γ'' υ Q hQ => ?_)
  have t := τ.inertia_action_of_finite_order.comp υ.inertia_action_of_finite_order
  have hy' := (hy.pull τ).pull υ
  exact nhds_within_eq_of_generation_bounds.defs.and (frame_place_condition_of_bounded nhds_within_eq_of_generation_bounds wl (pull p υ) (hN.comp t) (hM.comp t) (fg_adjoin_and_is_transcendence_basis hy' fun _ j => .inr (.inr (.inl j))) hQ)
    (coordinate_matrix_compatibility nhds_within_eq_of_generation_bounds (p.cur.pull υ) (branch_index_growth (hg.comp t) (h₀.comp t) (h₁.comp t)) (.fin (hM.comp t))
      (fg_adjoin_and_is_transcendence_basis hy' fun _ j => .inr (.inr (.inr j))) hQ (he.pull υ))

theorem complex_realization_stable_lift (real_imag_entry_realizations : rational_exponent_condition) (π : HomogeneousEliminationData) (C : ComplexFieldWithCoordinates) : complex_realization_condition .inl fun y => StableLiftFamily π y C := fun c => by
  obtain ⟨r1, r2⟩ := real_imag_entry_realizations ℂ C.K C.z π.g π.n₀ π.n₁ π.N π.s
  refine (r1.biUnion fun X _ => (r2 X).1.biUnion fun b _ => ((r2 X).2 b).biUnion fun f _ =>
    (countable_tuples_with_range (eq_zero_of_grid_vanishing X b π.N) π.M).image fun Q => (Sum.elim c (Sum.elim b (Sum.elim (fun j => (Q j).val X.x)
      fun t => (Q t.2).val (f t.1))) : RelationTerm π → ℂ)).mono ?_
  rintro y ⟨⟨X, e, h1, h2, Q, h3, h4⟩, rfl⟩
  obtain ⟨j, l, l', -, -, hx⟩ := h1.x
  refine Set.mem_biUnion (x := X) ⟨j, l, l', hx⟩ (Set.mem_biUnion h2 (Set.mem_biUnion ⟨e, h1, rfl⟩ ⟨Q, h3.1, ?_⟩))
  funext v
  rcases v with t | t | t | t
  exacts [rfl, rfl, (h3.2 t).symm, (h4 t).symm]

def supported_relation_weight (π : HomogeneousEliminationData) (τ : supported_on (RelationTerm π)) : ℝ := ⨆ w : homogeneous_elimination_estimate π.n₀ π.n₁,
  valuation_scale τ.v (Matrix.of fun i j => τ.φ (.inr (.inr (.inr (⟨w, i⟩, j)))))
    (wt τ.v (fun i => τ.φ (.inr (.inl i))) (fun j => τ.φ (.inr (.inr (.inl j)))) w)

theorem rational_adjoint_span_relation_term (nhds_within_eq_of_generation_bounds : AnalyticAlgebraicHypotheses) (mm : projective_image_intermediate_field_condition) (transport_cartan_weight : rational_adjoint_span_of_weights) : Mat_100 RelationTerm supported_relation_weight := by
  refine (nhds_within_eq_of_generation_bounds.mon.many (subgroup_growth_of_elimination HomogeneousEliminationData.n₀ HomogeneousEliminationData.n₁) fun P _ ρ h w => ?_).1
  obtain ⟨hg, -, h₀, h₁, -, hs, hM⟩ := inertia_action_of_finite_order h
  have hw := bounded_sum_of_elimination h₀ h₁ w
  exact (mm P (fun π => RelationTerm (ρ π)) (fun π => Fin (ρ π).M) (fun π => dim (ρ π).g (w π)) _ _
    (((SublatticeShiftAndTailConditions.const 2).mul hw).fg_adjoin_and_is_transcendence_basis.mul hg.fg_adjoin_and_is_transcendence_basis) (.fin hM) (fun P' _ υ _ j => nhds_within_eq_of_generation_bounds.alg.atom _) fun P' _ υ t j =>
      transport_cartan_weight P' (fun π => RelationTerm (ρ (υ π))) _ _ (fun π => w (υ π)) (fun _ i => .inr (.inl i)) (fun _ i => .inr (.inr (.inl i)))
        j (hs.comp t) (hw.comp t)).2.1

theorem mab_100 (tendsto_coeff_sum_smul : RingExpr.EquivariantRadialContraction) (chart_linear_comp_eq_transition : FieldPointFunctor) {K : Type} [Field K] [Algebra base_field K] [IsCurveFunctionField base_field K]
    {X : Frame base_field K} {s L w M r : ℕ} {b : Fin s → base_field} {Q : Fin M → Place_1 base_field K} {f : Fin r → K} (hb : PolynomialIdentityWitness X b)
    (hw : 0 < w) (hL : InvariantPairApproximation X s w L) (hQ : Set.range Q = eq_zero_of_grid_vanishing X b L) (hf : Dua_100 X w f) {v : AbsoluteValue base_field ℝ}
    (wed_100 : IsNonarchimedean v) (hu : v (L.factorial : base_field) = 1) {m : ℝ} (hm : 0 < m)
    (h : m * valuation_scale v (derivation_bound_of_polynomial_system Q f) (wt v b (fun j => (Q j).val X.x) w) ≤ 1) : SquareCornerBounds v X b w f (-Real.log m) := by
  refine ⟨hf.2, fun c => ?_⟩
  obtain ⟨p1, -, p2⟩ := chart_linear_comp_eq_transition base_field K X s b hb L w M Q r f hw hL hQ (Dua_100.pow_mul_mem_of_span_mul_le hf)
  have pos (j) : 0 < wt v b (fun j => (Q j).val X.x) w j := by
    obtain ⟨c, h, h'⟩ := (p2 v).1 j
    exact h' ▸ v.pos h
  have le : valuation_scale v (derivation_bound_of_polynomial_system Q f) (wt v b (fun j => (Q j).val X.x) w) ≤ Real.exp (-Real.log m) := by
    rwa [Real.exp_neg, Real.exp_log hm, ← one_div, le_div_iff₀' hm]
  obtain ⟨d1, d2⟩ := (tendsto_coeff_sum_smul.local_derivation_defect base_field (Fin M) _ v _ _ wed_100 fun j => ((p2 v).1 j).imp fun _ h => h.2).1
    (((tendsto_coeff_sum_smul.exists_complementary_rank_minor base_field (Fin M) _ (derivation_bound_of_polynomial_system Q f)).2 v _ fun j => (pos j).le).2.2.2.2 (p1 hf.1) pos) c
  rw [(p2 v).2 wed_100 hu c]
  exact ⟨d1.trans (mul_le_mul_of_nonneg_right le (Real.iSup_nonneg fun j => mul_nonneg (v.nonneg _) (pos j).le)),
    d2.trans (mul_le_mul_of_nonneg_right le (Real.iSup_nonneg fun j => v.nonneg _))⟩

end has_finite_residue_fields

open has_finite_residue_fields in
theorem abs_polynomial_over_subfield : intermediate_field_polynomial_condition_6 := by
  intro ⟨k, _, eigenvalue_valuation_eq_of_integral_left_mul, hp, tendsto_coeff_sum_smul, sp⟩ nhds_within_eq_of_generation_bounds wl real_imag_entry_realizations ⟨c, scaled_matrix_product_expansion, group_action_of_lie_data⟩ en li mm transport_cartan_weight
  have re := polynomial_elimination_condition_holds k.has_100 eigenvalue_valuation_eq_of_integral_left_mul.relation_of_nonmembership
  have chart_linear_comp_eq_transition := intermediate_valuation_law_1 k.has_100 eigenvalue_valuation_eq_of_integral_left_mul.valuation_compatibility_16 re (absolute_value_restriction_law k.has_100 eigenvalue_valuation_eq_of_integral_left_mul re)
    (absolute_value_comparison_law k.has_100 eigenvalue_valuation_eq_of_integral_left_mul eigenvalue_valuation_eq_of_integral_left_mul.absolute_value_compatibility_18 (absolute_value_extension_law eigenvalue_valuation_eq_of_integral_left_mul.poly) re)
  have bounded_relation_complexity_of_section_coordinate := integral_extension_property_3 sp (matrix_place_estimate tendsto_coeff_sum_smul.exists_complementary_rank_minor (submodule_absolute_value_bound k.has_100 eigenvalue_valuation_eq_of_integral_left_mul.relation_of_nonmembership re) (valuation_restriction_condition_holds_6 k.has_100 eigenvalue_valuation_eq_of_integral_left_mul eigenvalue_valuation_eq_of_integral_left_mul.absolute_value_compatibility_18 re))
    (number_field_valuation_condition_holds_3 sp)
  obtain ⟨-, first_factor_relation_of_product, -, -, -, residue_approximation_of_discrete_norm, -⟩ := inertia_action_of_finite_order (P := HomogeneousEliminationData) .id'
  obtain ⟨d, exists_rational_intertwiner_of_weight_vanishing⟩ := card_le_pow_of_binary_map_height_bound nhds_within_eq_of_generation_bounds wl (V := RelationTerm) first_factor_relation_of_product (fun _ => .inl) (fun _ t => t) StableLiftFamily (stable_lift_of_transcendental_parameter nhds_within_eq_of_generation_bounds wl) (complex_realization_stable_lift real_imag_entry_realizations)
  obtain ⟨c₁, t₁, h₁⟩ := nhds_within_eq_of_generation_bounds.height HomogeneousEliminationData RelationTerm _ _ _ (subgroup_growth_fin_square first_factor_relation_of_product) d exists_rational_intertwiner_of_weight_vanishing (fun π => Fin π.s)
    (fun π τ i => τ.φ (.inr (.inl i))) ⟨.fin residue_approximation_of_discrete_norm, nhds_within_eq_of_generation_bounds.alg.atom _⟩
  obtain ⟨c₂, t₂, h₂⟩ := nhds_within_eq_of_generation_bounds.clear HomogeneousEliminationData RelationTerm _ _ _ (subgroup_growth_fin_square first_factor_relation_of_product) d exists_rational_intertwiner_of_weight_vanishing _ (rational_adjoint_span_relation_term nhds_within_eq_of_generation_bounds mm transport_cartan_weight)
  obtain ⟨B, span_pow_le_derivation_filtration, mul_pair_indexed_matrix_apply, hB⟩ := (t₁.derivation_valuation_bound_mono.bounded_sum_absolute_value_add t₂.valuation_lifting_of_independent_triple).bound
  refine ⟨fun p => c p.2, fun p => B (p.1 + p.2.1 + p.2.2.1 + p.2.2.2 + c p.2 + c p.2 +
    c p.2 * c p.2 * (c p.2 + 1) * c p.2), by fun_prop, by fun_prop, fun g n n₀ n₁ hg h₀ h₁' =>
      ⟨_, _, rfl, rfl, Nat.cast_nonneg _, fun F K _ _ _ _ _ _ C hK => ?_⟩⟩
  obtain ⟨X, s, b, e, hex, hf⟩ := group_action_of_lie_data K C.z C.G g n n₀ n₁ _ C.energy_gap_le_perturbed_norm_sq hK hg h₀ h₁' le_rfl
  simp only
  set N := c (n, n₀, n₁)
  obtain ⟨M, hM, Q, hQ⟩ := en base_field K X s b hf.branch N
  obtain ⟨σ, C', j, X', h_exists_141, hz, hx, hl, hσ, hm, he⟩ := li K C.z X C.energy_gap_le_perturbed_norm_sq.1
  have hX : ∀ᶠ _ : Unit in (pure () : Ultrafilter Unit), X'.x = j X.x := .of_forall fun _ => hx
  let π : HomogeneousEliminationData := ⟨g, n, n₀, n₁, N, s, M⟩
  let y : RelationTerm π → base_field := Sum.elim (fun t => C.G.coeff (box t)) (Sum.elim b (Sum.elim (fun j => (Q j).val X.x)
    fun t => (Q t.2).val (e t.1.1 t.1.2)))
  obtain ⟨_, e1, e2, spe_100⟩ := ((number_field_valuation_condition_holds_3 sp _ _ _ _ _ _ _ _ hl X (fun _ => X') _ hX hσ g n₀ n₁ N N C.z s b e hf).and
    ((eventually_place_range_eq sp hl hσ (X := fun _ => X') hX hQ).and (eventually_place_values_eq hσ (X := fun _ => X') hX Q))).exists
  have hR : ∃ C₁ : ComplexFieldWithCoordinates, C₁.PolynomialGrowthFiltration (2 * n) ∧ ProjectiveImageCriterion (fun t => (σ ∘ y) (.inl t)) C₁.z ∧ StableLiftFamily π (σ ∘ y) C₁ :=
    ⟨C', (hm n _ (lifted_constraint_subspace C.energy_gap_le_perturbed_norm_sq)).2, (hm n _ (lifted_constraint_subspace C.energy_gap_le_perturbed_norm_sq)).1, X', fun w i => j (e w i), hz ▸ e1, he N s b hex,
      fun i => h_exists_141 (Q i), ⟨e2, fun i => (congrFun spe_100 i).symm⟩,
        fun t => (hσ.val (Q t.2) (e t.1.1 t.1.2)).exists.choose_spec.symm⟩
  obtain ⟨r1, r2⟩ := bounded_relation_complexity_of_section_coordinate n F K C g n₀ n₁ N N X s b e hf fun i => (hex i).imp_left fun ⟨m, _, h⟩ => ⟨m, h⟩
  obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := coefficient_height_bounds hp C (box (n := n))
  have hc := hf.card
  have hA : (c₁ π : ℝ) + |c₂ π| ≤ B (g + n + n₀ + n₁ + N + N + N * N * (N + 1) * N) := by
    refine (le_abs_self _).trans ((hB π).trans (Nat.cast_le.2 (mul_pair_indexed_matrix_apply ?_)))
    have : s * s * (N + 1) * finrank_adjoin_le_card_of_galois_labels X ≤ N * N * (N + 1) * N := by gcongr <;> omega
    show g + n + n₀ + n₁ + N + s + M ≤ _
    omega
  have le (A : ℝ) (hC : A ≤ c₁ π + |c₂ π|) : A * (ht (y ∘ .inl) + 1) ≤
      B (g + n + n₀ + n₁ + N + N + N * N * (N + 1) * N) * (C.H + 1) :=
    mul_le_mul (hC.trans hA) (add_le_add_left mem_subfield_of_algebraic_sequence 1) (add_nonneg u1 zero_le_one) (Nat.cast_nonneg _)
  obtain ⟨m, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := h₂ π σ y hR F fun t => C.rat _
  refine ⟨N, X, s, b, e, hf, hf.branch, hc, hf.ne, r1, r2,
    (h₁ π σ y .trivial hR).1.trans (le _ (le_add_of_nonneg_right (abs_nonneg _))), m, m1,
    dot_product_singleton_words.trans (mul_le_mul_of_nonneg_left (le _ ((le_abs_self _).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))))
      (Nat.cast_nonneg _)), fun v wed_100 hu w hw => ?_⟩
  have hw' := elimination_weight_bounds h₀ h₁' hw
  refine mab_100 tendsto_coeff_sum_smul chart_linear_comp_eq_transition hf.branch (by omega) (hf.exists_integral_tuple_of_valuation_bound.1.mono hw'.2) hQ (hf.basis w hw).1 wed_100 hu
    (v.pos (Nat.cast_ne_zero.2 m1)) (le_trans (mul_le_mul_of_nonneg_left ?_ (v.nonneg _)) (ad_cube_apply_eq_ad_apply v wed_100))
  exact le_ciSup (f := fun w : homogeneous_elimination_estimate n₀ n₁ => valuation_scale v (derivation_bound_of_polynomial_system Q (e w)) (wt v b (fun j => (Q j).val X.x) w))
    (Set.finite_range _).bddAbove ⟨w, hw⟩

end w_arith.EffectiveForm_1
