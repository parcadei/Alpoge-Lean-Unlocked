module
public import P.ArithmeticChartSizeBound_M88496
public import P.FiberFrameBound_M55350
public import P.SizeAdjoinRelationLe_M55146

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

namespace LocalPolynomialData

variable {s : WeightedBasisData} {d : ℕ} {la : s.σ.Γ → FiniteSetWithZeroAndFinset s.σ.g d} {X : ApproximateRootTranslations s.σ.g d}
  {e : Fin (dimension_degree_bound s.σ.g d) → X.K} {C : LocalPolynomialData la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}

private theorem local_presentation_degree (c : s.σ.Γ) : coeff_eq_one_and_nat_degree_le s.σ.eight_times_genus_sub_one (C.G c) := by
  have e : (C.G c).natDegree = s.σ.eight_times_genus_sub_one := (C.smooth_coordinates_of_affine_open c).nat_degree_eq s.σ.two_le
  refine ⟨?_, e.le⟩
  rw [← e]
  exact (C.smooth_coordinates_of_affine_open c).coordinate_data_of_field_condition.monic.coeff_natDegree

variable (hG : Num_100 G) (hs : s.UniformBasisBound b) (h : C.ArithmeticChartSizeBound J b)
include hG hs h

omit hs in
private theorem ArithmeticChartSizeBound.comparison_generators_eq (η : s.polynomial_family_index_1) :
    ∃ L : FiberLineRelation Empty X.F, L.UniformBasisBound (field_weight_filtration X.F J) (G^[2] b) ∧ L.PolynomialUnitConditions s.σ.eight_times_genus_sub_one (s.polynomial_index_degree η) ∧
      PlaneFunctionFieldPresentation (C.x_coord (s.standard_chart η)) (C.affine_y (s.standard_chart η)) L.G ∧
      (C.valuation_comparison_of_linear_forms η).T = L.exists_geometric_bound_of_generators (C.x_coord (s.standard_chart η)) := by
  rcases η with c | v
  · refine ⟨⟨C.G c, Polynomial.X, 0, 1, 1, 1, Empty.elim, Empty.elim⟩, ⟨hG.hei_100 2 (h.exists_local_hypersurface_presentation c),
      (field_weight_filtration X.F J).cubic_coordinate_le hG (i := 1), (field_weight_filtration X.F J).nonneg_of_filtration_level hG, (field_weight_filtration X.F J).one_le_log_norm_discr_sum hG,
      (field_weight_filtration X.F J).one_le_log_norm_discr_sum hG, (field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.one_le_log_norm_discr_sum hG, fun c => c.elim, fun c => c.elim⟩,
      ⟨local_presentation_degree c, ⟨coeff_X_one, natDegree_X_le⟩, mul_one 1⟩, (C.smooth_coordinates_of_affine_open c).coordinate_data_of_field_condition, ?_⟩
    simp [FiberLineRelation.exists_geometric_bound_of_generators, FiberLineRelation.one_or_variable_of_coordinate, LocalPolynomialData.valuation_comparison_of_linear_forms, LocalPolynomialData.normalized_coordinate_value, WeightedBasisData.standard_chart]
  · have eva_108 : C.a v.1.2.2 - C.a v.1.2.1 ≠ 0 := sub_ne_zero.2 (C.injective.ne (Ne.symm v.2.1))
    have wed_100 : ∀ a, (field_weight_filtration X.F J).size (C.a a) ≤ G^[0] b := h.value
    have hr : (field_weight_filtration X.F J).size (C.a v.1.2.2 - C.a v.1.2.1) ≤ G^[1] b :=
      (field_weight_filtration X.F J).functional_sub_le_of_replacement hG (wed_100 _) (wed_100 _)
    refine ⟨⟨C.G s.σ.subfield_degree_condition_holds_1, C.π, C.a v.1.2.1, C.a v.1.2.2 - C.a v.1.2.1, (C.a v.1.2.2 - C.a v.1.2.1)⁻¹, 1,
      Empty.elim, Empty.elim⟩, ⟨hG.hei_100 2 (h.exists_local_hypersurface_presentation _), hG.hei_100 2 h.poly, hG.hei_100 2 (h.value _),
      hG.up hr (by norm_num), ?_, (field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.one_le_log_norm_discr_sum hG, fun c => c.elim, fun c => c.elim⟩,
      ⟨local_presentation_degree _, C.monic, mul_inv_cancel₀ eva_108⟩, (C.smooth_coordinates_of_affine_open _).coordinate_data_of_field_condition, ?_⟩
    · show (field_weight_filtration X.F J).size (C.a v.1.2.2 - C.a v.1.2.1)⁻¹ ≤ _
      rw [filtration_size_inv]
      exact hG.up hr (by norm_num)
    · simp [FiberLineRelation.exists_geometric_bound_of_generators, FiberLineRelation.one_or_variable_of_coordinate, LocalPolynomialData.valuation_comparison_of_linear_forms, LocalPolynomialData.normalized_coordinate_value, WeightedBasisData.standard_chart,
        div_eq_inv_mul]

omit hs in
theorem ArithmeticChartSizeBound.fiber_frame_bound (η : s.polynomial_family_index_1) {u : X.K} (hu : C.valuation_level J (s.standard_chart η) b u)
    (hreg : (C.valuation_comparison_of_linear_forms η).plane_parametrization_condition u) : (field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.size ((C.valuation_comparison_of_linear_forms η).polynomial_of_adjoin_element u) ≤ jump_1 G b := by
  obtain ⟨L, hL, h_loc_20222, hxy, hT⟩ := ArithmeticChartSizeBound.comparison_generators_eq hG h η
  have hn : 0 < s.σ.eight_times_genus_sub_one := by
    have := s.σ.two_le
    unfold ValuativeRankOneBounds.eight_times_genus_sub_one
    omega
  have hm : 0 < s.polynomial_index_degree η := by cases η <;> simp [WeightedBasisData.polynomial_index_degree, s.β.d_pos]
  exact hG.le_jump_of_le_iterate (n := 2 + 120) (by norm_num)
    (FiberLineRelation.UniformBasisBound.fiber_frame_bound hG hL hn hm h_loc_20222 hxy hT (algebraic_approximation_bound.mono hu (hG.hei_100 2 le_rfl)) hreg)

omit hs in
theorem ArithmeticChartSizeBound.weight_filtration_bound (η : s.polynomial_family_index_1) {κ : Type} [Fintype κ] (hκ : Nat.card κ ≤ b) {u : κ → X.K}
    (hu : ∀ a, C.valuation_level J (s.standard_chart η) b (u a)) (hreg : ∀ a, (C.valuation_comparison_of_linear_forms η).plane_parametrization_condition (u a)) {γ : κ → ℕ}
    (hγ : ∀ a, γ a ≤ b) : (field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.size ((C.valuation_comparison_of_linear_forms η).polynomial_of_adjoin_element (∏ a, u a ^ γ a)) ≤ jump_1^[2] G b := by
  have hH := hG.prime_power_window_iterate_jump_1 1
  have hu1 : ∀ a, C.valuation_level J (s.standard_chart η) ((jump_1^[1] G)^[1] b) (u a ^ γ a) :=
    fun a => algebraic_approximation_bound.pow hH (i := 0) (hu a) (hγ a)
  have hp : C.valuation_level J (s.standard_chart η) ((jump_1^[1] G)^[2] b) (∏ a, u a ^ γ a) :=
    algebraic_approximation_bound.witt_filtration_finset_prod hH (i := 1) (hH.univ_card_le_iterate (hH.hei_100 1 hκ)) fun a _ => hu1 a
  have h_loc_13664 : (C.valuation_comparison_of_linear_forms η).plane_parametrization_condition (∏ a, u a ^ γ a) := IsIntegral.prod _ fun a _ => (hreg a).pow _
  exact hG.le_jump_succ_of_le_iterate (k := 1) (n := 3) (by norm_num) (hG.le_iterate_jump_succ (k := 1) (l := 1) (i := 2) le_rfl
    (ArithmeticChartSizeBound.fiber_frame_bound hG (h.mono (hH.hei_100 2 le_rfl)) η hp h_loc_13664))

theorem ArithmeticChartSizeBound.size_adjoin_relation_le (η : s.polynomial_family_index_1) {u : X.K} (hu : C.valuation_level J (s.standard_chart η) b u)
    (hreg : (C.valuation_comparison_of_linear_forms η).plane_parametrization_condition u) : (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size ((C.valuation_comparison_of_linear_forms η).adjoin_relation_polynomial u) ≤ jump_1^[2] G b := by
  have hH := hG.prime_power_window_iterate_jump_1 1
  have exists_weighted_homogeneous_monic_relation : (C.valuation_comparison_of_linear_forms η).residue_degree_eq_finrank_of_surjective = s.σ.eight_times_genus_sub_one * s.polynomial_index_degree η := C.finrank_normalized_coordinate η
  have hD : (C.valuation_comparison_of_linear_forms η).residue_degree_eq_finrank_of_surjective ≤ (jump_1^[1] G)^[4] b := by
    rw [exists_weighted_homogeneous_monic_relation]
    exact hH.mat_101 (hs.model.genus_expression_le_iterate_add_three hH (i := 0)) (hH.up (hs.index_degree_mul_lt hH (i := 0) η) (by norm_num))
  have trace_bound_of_entry_bounds : ∀ j < (C.valuation_comparison_of_linear_forms η).residue_degree_eq_finrank_of_surjective,
      (field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.size ((C.valuation_comparison_of_linear_forms η).polynomial_of_adjoin_element (u ^ (j + 1))) ≤ (jump_1^[1] G)^[6] b := by
    intro j hj
    have hp : C.valuation_level J (s.standard_chart η) ((jump_1^[1] G)^[5] b) (u ^ (j + 1)) :=
      algebraic_approximation_bound.pow hH (i := 4) (algebraic_approximation_bound.mono hu (hH.hei_100 4 le_rfl)) (le_trans (by omega) hD)
    exact hG.le_iterate_jump_succ (k := 1) (l := 1) (i := 5) le_rfl
      (ArithmeticChartSizeBound.fiber_frame_bound hG (h.mono (hH.hei_100 5 le_rfl)) η hp (hreg.pow _))
  exact hG.le_jump_succ_of_le_iterate (k := 1) (n := 7) (by norm_num) (hG.le_iterate_jump_succ (k := 1) (l := 1) (i := 6) le_rfl
    (Frame.plane_parametrization_condition.size_adjoin_relation_le hG hreg (hD.trans (hH.up le_rfl (by norm_num))) trace_bound_of_entry_bounds))

end LocalPolynomialData

end w_arith.scalar_extension_condition_1
