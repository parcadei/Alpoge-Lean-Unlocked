import P.EventuallyAndOfFieldExtensions_M32523

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

section
variable (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities)
include G l
theorem matrix_action_mem_of_maps_le {γ : GermExpressionBound (g + r)} (h : laurent_series_compatible γ) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) : arithmeticAction_1 γ.1 T ∈ theta_coordinate_value_pow_four_transform g r := by
  rw [(G.f.matrix_nondegenerate (g + r)).1]; exact ((l.analytic_matrix_condition_20 g r T hT).2.2.2 _ ((l.group_field_condition g r).2.2.1 γ h).1).1
theorem matrix_mul_action_eq_comp_apply {γ δ : GermExpressionBound (g + r)} (h : laurent_series_compatible γ) (h' : laurent_series_compatible δ) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) :
    arithmeticAction_1 (δ * γ).1 T = arithmeticAction_1 δ.1 (arithmeticAction_1 γ.1 T) := by
  simp only [(G.f.matrix_nondegenerate (g + r)).1, germ_value_mul]
  exact ((l.analytic_matrix_condition_20 g r T hT).2.2.2 _ ((l.group_field_condition g r).2.2.1 γ h).1).2.2 _ ((l.group_field_condition g r).2.2.1 δ h').1
omit G in
theorem germ_condition_mul {γ δ : GermExpressionBound (g + r)} (h : laurent_series_compatible γ) (h' : laurent_series_compatible δ) : laurent_series_compatible (γ * δ) :=
  let ⟨P, hP⟩ := (l.group_field_condition g r).2.1
  (hP _).1 (P.mul_mem ((hP _).2 h) ((hP _).2 h'))
omit G in
theorem admissible_inv {γ : GermExpressionBound (g + r)} (h : laurent_series_compatible γ) : laurent_series_compatible γ⁻¹ :=
  let ⟨P, hP⟩ := (l.group_field_condition g r).2.1
  (hP _).1 (P.inv_mem ((hP _).2 h))
omit G in
theorem germ_computable_of_mem {M : ℕ} {γ : GermExpressionBound (g + r)} (h : γ ∈ iterated_ratio_analytic_criterion g r M) : laurent_series_compatible γ :=
  let ⟨P, hP⟩ := (l.group_field_condition g r).2.1
  (hP _).1 ((Subgroup.closure_le P).2 (fun _ a => (hP _).2 a.1) h)
theorem inverse_action_action {γ : GermExpressionBound (g + r)} (h : laurent_series_compatible γ) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) : arithmeticAction_1 γ⁻¹.1 (arithmeticAction_1 γ.1 T) = T := by
  rw [← matrix_mul_action_eq_comp_apply G l h (admissible_inv l h) hT, inv_mul_cancel, one_matrix_action]
omit l in
theorem exists_rational_local_matrix_data (γ : GermExpressionBound (g + r)) (𝔩 : Lie (g + r)) : ∃ h_arg_6425, RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔩 h_arg_6425 :=
  (G.f.siegel_group_condition (g + r) _ ((G.f.matrix_nondegenerate (g + r)).2.1 γ).1).1 𝔩
theorem transfer_lie_bounds {γ : GermExpressionBound (g + r)} (h : laurent_series_compatible γ) {𝔩 h_arg_6425 : Lie (g + r)} (c : RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔩 h_arg_6425) :
    (∀ N, PolynomialExpressionBound 𝔩 N → PolynomialExpressionBound h_arg_6425 N) ∧ (∀ 𝔲, bounded_doubled_coordinates g 𝔲 ≤ 𝔩 → bounded_doubled_coordinates g 𝔲 ≤ h_arg_6425) ∧ ∀ T ∈ theta_coordinate_value_pow_four_transform g r, (lie_subspace_compatible 𝔩 T → lie_subspace_compatible h_arg_6425 (arithmeticAction_1 γ.1 T)) ∧
      (SmallRangeSequence 𝔩 T → SmallRangeSequence h_arg_6425 (arithmeticAction_1 γ.1 T)) ∧ arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 T = analytic_sequence_of_auxiliary_hypotheses h_arg_6425 (arithmeticAction_1 γ.1 T) ∧ dyadic_quadratic_valuation_bound h_arg_6425 (arithmeticAction_1 γ.1 T) = dyadic_quadratic_valuation_bound 𝔩 T := by
  obtain ⟨-, a, -, b⟩ := l.analytic_matrix_condition_3 g r _ ((l.group_field_condition g r).2.2.1 γ h).1
  have e : arithmeticAction_1 γ.1 = upper_half_plane_action (exists_derivation_over_algebraic_extension γ.1) := funext ((G.f.matrix_nondegenerate (g + r)).1 γ.1)
  rw [e]
  exact ⟨(b _ _ c).1 γ rfl, fun 𝔲 hu A hA => (rational_and_local_matrix_data_symm γ c A).2 (hu ((rational_and_local_matrix_data_symm γ (a 𝔲) A).1 hA)), (b _ _ c).2.2⟩
theorem witt_lift_action_compatible {γ : GermExpressionBound (g + r)} (h : laurent_series_compatible γ) (𝔲 : Sub r) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) :
    RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) (witt_lie_lift 𝔲 T) (witt_lie_lift 𝔲 (arithmeticAction_1 γ.1 T)) := by
  rw [(G.f.matrix_nondegenerate (g + r)).1]; exact (l.analytic_matrix_condition_3 g r _ ((l.group_field_condition g r).2.2.1 γ h).1).2.2.1 𝔲 T hT
theorem dist_le_of_observable_family_close.arithmetic_action_compatibility {M : ℕ} {𝔲 : Sub r} (D : dist_le_of_observable_family_close g r M 𝔲) {γ : GermExpressionBound (g + r)} (h : γ ∈ iterated_ratio_analytic_criterion g r M) {T : WittCoordinateLift (g + r)}
    (hT : T ∈ theta_coordinate_value_pow_four_transform g r) : HomogeneousEliminationData (D.θ T) (D.θ (arithmeticAction_1 γ.1 T)) :=
  (D.sep T hT _ (matrix_action_mem_of_maps_le G l (germ_computable_of_mem l h) hT)).2 ⟨γ, h, T, mem_analytic_sequence_of_transform _ hT, rfl⟩
omit G in
theorem SmallRangeSequence.exists_spanning_field_generators {𝔥 : Lie (g + r)} {T : WittCoordinateLift (g + r)} (h : SmallRangeSequence 𝔥 T) : lie_subspace_compatible 𝔥 T := (((l.module_condition_1 g r).2.2 T h.1).2.2.1 𝔥 h).1
omit G in
theorem SmallRangeSequence.twice_valuation_bound_eq_lift_add_finrank {𝔥 : Lie (g + r)} {T T' : WittCoordinateLift (g + r)} (h : SmallRangeSequence 𝔥 T) (h' : SmallRangeSequence 𝔥 T') : dyadic_quadratic_valuation_bound 𝔥 T' = dyadic_quadratic_valuation_bound 𝔥 T :=
  ((l.analytic_continuity_2 g r 𝔥 T (h.exists_spanning_field_generators l)).2.1 T' (h.mem_auxiliary_sequence_of_small_range.2 h')).2.2
omit G in
theorem SmallRangeSequence.transform_subobject_le_lie {𝔥 : Lie (g + r)} {T : WittCoordinateLift (g + r)} (h : SmallRangeSequence 𝔥 T) : subobject_of_weighted_submodule T ≤ 𝔥 := ((l.module_condition_1 g r).2.2 T h.1).2.1 𝔥 h.2.2
omit G in
theorem SmallRangeSequence.small_range_inf_normalizer {𝔮 𝔟 : Lie (g + r)} {T : WittCoordinateLift (g + r)} (h : SmallRangeSequence 𝔮 T) (hb : lie_subspace_compatible 𝔟 T) : SmallRangeSequence (𝔮 ⊓ 𝔟.normalizer) T :=
  ((l.module_condition_1 g r).2.2 T h.1).1.up (le_inf (h.transform_subobject_le_lie l) ((((l.module_condition_1 g r).2.2 T h.1).2.2.2.1 𝔟 hb.2.1).1 hb))
    fun A a => h.2.1 A a.1
omit G in
theorem compatible_lie_subspaces {𝔩 𝔨 : Lie (g + r)} {T : WittCoordinateLift (g + r)} (h : lie_subspace_compatible 𝔩 T) (h' : lie_subspace_compatible 𝔨 T) (s : analytic_sequence_of_auxiliary_hypotheses 𝔩 T ⊆ analytic_sequence_of_auxiliary_hypotheses 𝔨 T) :
    dyadic_quadratic_valuation_bound 𝔩 T ≤ dyadic_quadratic_valuation_bound (𝔩 ⊓ 𝔨) T := ((l.analytic_continuity_2 g r 𝔩 T h).2.2.2.1 𝔨 h').2.2.2.1.1 s

theorem exists_finite_field_extension {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (hg : Num_100 g M c 𝒯) (combine_algebra_blocks : ThetaMonodromyCriterion g r M 𝒯)
    {𝔮 : Lie (g + r)} {T₀ : WittCoordinateLift (g + r)} (h₀ : SmallRangeSequence 𝔮 T₀) (N : ℕ) : ∃ 𝒩 : Set (Lie (g + r)), 𝒩.Finite ∧
    ∀ p ∈ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔮 T₀), ∀ 𝔫, lie_subspace_compatible 𝔫 p → PolynomialExpressionBound 𝔫 N → ∃ h_arg_8307 ∈ 𝒩, ∃ γ ∈ iterated_ratio_analytic_criterion g r M, SmallRangeSequence 𝔮 (arithmeticAction_1 γ.1 p) ∧
      lie_subspace_compatible h_arg_8307 (arithmeticAction_1 γ.1 p) ∧ analytic_sequence_of_auxiliary_hypotheses h_arg_8307 (arithmeticAction_1 γ.1 p) = arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔫 p ∧ ∀ 𝔲, bounded_doubled_coordinates g 𝔲 ≤ 𝔫 → bounded_doubled_coordinates g 𝔲 ≤ h_arg_8307 := by
  classical
  obtain ⟨N₀, hN₀⟩ := (l.coordinate_polynomial_5 g r).1 𝔮
  obtain ⟨𝒩, hf, hN⟩ := (l.coordinate_polynomial_5 g r).2.1 c (max N N₀) hg.red.1
  obtain ⟨S, hS⟩ := combine_algebra_blocks.fin
  choose exists_alg_equiv_of_fixed_values hcj using exists_rational_local_matrix_data (g := g) (r := r) G
  let dl : Lie (g + r) × GermExpressionBound (g + r) → GermExpressionBound (g + r) := fun x =>
    if h : ∃ δ, laurent_series_compatible δ ∧ x.2⁻¹ * δ ∈ iterated_ratio_analytic_criterion g r M ∧ RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension δ.1) 𝔮 x.1 then h.choose else 1
  refine ⟨(fun x : (Lie (g + r) × GermExpressionBound (g + r)) × Lie (g + r) => exists_alg_equiv_of_fixed_values (dl x.1)⁻¹ x.2) '' ((𝒩 ×ˢ (S : Set _)) ×ˢ 𝒩),
    ((hf.prod S.finite_toSet).prod hf).image _, ?_⟩
  rintro p ⟨γ₁, h₁, T, hT, rfl⟩ 𝔫 hn hz
  have i₁ := germ_computable_of_mem l h₁
  obtain ⟨δ, hδ, hr⟩ := (l.continuous_group_condition g r).2.2.2.2.2.2 c hg.red.2 T hT.1
  have hε : laurent_series_compatible (δ * γ₁⁻¹) := germ_condition_mul l hδ (admissible_inv l i₁)
  have h_loc_23634 : arithmeticAction_1 (δ * γ₁⁻¹).1 (arithmeticAction_1 γ₁.1 T) = arithmeticAction_1 δ.1 T := by
    rw [matrix_mul_action_eq_comp_apply G l (admissible_inv l i₁) hδ hn.1, inverse_action_action G l i₁ hT.1]
  have exists_uniform_fixed_space_bounds := transfer_lie_bounds G l hδ (hcj δ 𝔮)
  have matrix_relation_of_mem := (exists_uniform_fixed_space_bounds.2.2 T hT.1).2.1 (h₀.mem_auxiliary_sequence_of_small_range.1 hT)
  have minpoly_eq_of_monic_irreducible := (hN _ _ hr (homogeneous_bound_prod_pow (exists_uniform_fixed_space_bounds.1 _ hN₀) (le_max_right _ _))).1 matrix_relation_of_mem
  have first_factor_relation_of_product := transfer_lie_bounds G l hε (hcj _ 𝔫)
  obtain ⟨n1, -, power_growth_estimate_of_le_pow, -⟩ := first_factor_relation_of_product.2.2 _ hn.1
  rw [h_loc_23634] at n1 power_growth_estimate_of_le_pow
  obtain ⟨𝔩, scaled_det_eq_of_mem_span, -, padic_value_prime_zpow, wl, ul⟩ := (hN _ _ hr (homogeneous_bound_prod_pow (first_factor_relation_of_product.1 _ hz) (le_max_left _ _))).2 (n1 hn)
  obtain ⟨γ', hγ', -, hc⟩ := (hS δ hδ).2
  have ex : ∃ δ', laurent_series_compatible δ' ∧ γ'⁻¹ * δ' ∈ iterated_ratio_analytic_criterion g r M ∧ RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension δ'.1) 𝔮 (exists_alg_equiv_of_fixed_values δ 𝔮) := ⟨δ, hδ, hc, hcj δ 𝔮⟩
  have e0 : dl (exists_alg_equiv_of_fixed_values δ 𝔮, γ') = ex.choose := dif_pos ex
  obtain ⟨d1, d2, d3⟩ := ex.choose_spec
  rw [← e0] at d1 d2 d3
  generalize hδ₀ : dl (exists_alg_equiv_of_fixed_values δ 𝔮, γ') = δ₀ at d1 d2 d3
  have i0 := admissible_inv l d1
  have e1 : arithmeticAction_1 (δ₀⁻¹ * (δ * γ₁⁻¹)).1 (arithmeticAction_1 γ₁.1 T) = arithmeticAction_1 δ₀⁻¹.1 (arithmeticAction_1 δ.1 T) := by rw [matrix_mul_action_eq_comp_apply G l hε i0 hn.1, h_loc_23634]
  have tendsto_coeff_sum_smul := transfer_lie_bounds G l i0 (hcj δ₀⁻¹ 𝔩)
  refine ⟨exists_alg_equiv_of_fixed_values δ₀⁻¹ 𝔩, ⟨((exists_alg_equiv_of_fixed_values δ 𝔮, γ'), 𝔩), ⟨⟨minpoly_eq_of_monic_irreducible, hγ'⟩, scaled_det_eq_of_mem_span⟩, by simp only [hδ₀]⟩, δ₀⁻¹ * (δ * γ₁⁻¹), ?_, ?_, ?_, ?_, ?_⟩
  · have : δ₀⁻¹ * (δ * γ₁⁻¹) = (γ'⁻¹ * δ₀)⁻¹ * (γ'⁻¹ * δ) * γ₁⁻¹ := by group
    rw [this]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ d2) hc) (Subgroup.inv_mem _ h₁)
  · rw [e1]; exact ((transfer_lie_bounds G l i0 (rational_and_local_matrix_data_symm δ₀ d3)).2.2 _ matrix_relation_of_mem.1).2.1 matrix_relation_of_mem
  · rw [e1]; exact (tendsto_coeff_sum_smul.2.2 _ matrix_relation_of_mem.1).1 padic_value_prime_zpow
  · rw [e1, ← (tendsto_coeff_sum_smul.2.2 _ matrix_relation_of_mem.1).2.2.1, wl, ← power_growth_estimate_of_le_pow, Set.image_image]
    exact Set.image_congr fun x hx => (matrix_mul_action_eq_comp_apply G l hε i0 hx.1).symm
  · exact fun 𝔲 hu => tendsto_coeff_sum_smul.2.1 𝔲 (ul 𝔲 (first_factor_relation_of_product.2.1 𝔲 hu))
end

namespace dist_le_of_observable_family_close
variable {M : ℕ} {𝔲 : Sub r} (D : dist_le_of_observable_family_close g r M 𝔲) {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {p a : ℕ → WittCoordinateLift (g + r)} {q q' : WittCoordinateLift (g + r)}
theorem eval_ne_zero_iff_eventually {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) : D.θ T ≠ 0 := D.model.ne T h
variable {D}
theorem TwoPointTestFunction.congr (h : D.TwoPointTestFunction K 𝒰 p q) (e : ∀ᶠ m in (𝒰 : Filter ℕ), a m ∈ D.exists_column_choice_for_det_product K (p m) ∧ p m ∈ D.exists_column_choice_for_det_product K (a m)) :
    D.TwoPointTestFunction K 𝒰 a q := ⟨h.1, fun f hf => (h.2 f hf).trans
  ⟨fun x => (x.and e).mono fun _ y => y.2.1.2 f hf y.1, fun x => (x.and e).mono fun _ y => y.2.2.2 f hf y.1⟩⟩
theorem TwoPointTestFunction.up (h : D.TwoPointTestFunction K 𝒰 p q) (e : ∀ᶠ m in (𝒰 : Filter ℕ), a m ∈ D.exists_column_choice_for_det_product K q ∧ p m ∈ D.exists_column_choice_for_det_product K (a m)) :
    D.TwoPointTestFunction K 𝒰 a q := ⟨h.1, fun f hf => ⟨fun x => e.mono fun _ y => y.1.2 f hf x,
  fun x => (h.2 f hf).2 ((x.and e).mono fun _ y => y.2.2.2 f hf y.1)⟩⟩
theorem TwoPointTestFunction.exists_bounded_integral_realization (h : D.TwoPointTestFunction K 𝒰 p q) (hq : q' ∈ theta_coordinate_value_pow_four_transform g r) (e : HomogeneousEliminationData (D.θ q) (D.θ q')) : D.TwoPointTestFunction K 𝒰 p q' :=
  ⟨hq, fun f hf => (vanishes_iff_of_homogeneous_elimination hf e).trans (h.2 f hf)⟩
theorem TwoPointTestFunction.sign_product_identity (h : D.TwoPointTestFunction K 𝒰 p q) (h' : D.TwoPointTestFunction K 𝒰 p q') : D.exists_column_choice_for_det_product K q' = D.exists_column_choice_for_det_product K q := by
  ext t
  exact and_congr_right fun _ => forall₂_congr fun f hf => by rw [h.2 f hf, h'.2 f hf]
theorem TwoPointTestFunction.pow_mul_mem_of_span_mul_le (h : D.TwoPointTestFunction K 𝒰 p q) {V : Set (WittCoordinateLift (g + r))} (hV : F.Closed_1 (theta_coordinate_value_pow_four_transform g r) (F.complex_point_set D.θ K) V)
    (e : ∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ V) : q ∈ V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact ⟨h.1, fun f hf => (h.2 f (hT hf)).2 (e.mono fun _ y => y.2 f hf)⟩
theorem TwoPointTestFunction.exists_prime_le_of_derivative_det_not_mem (h : D.TwoPointTestFunction K 𝒰 p q) {E : Subfield ℂ} (hE : E ≤ K) : D.TwoPointTestFunction E 𝒰 p q :=
  ⟨h.1, fun f hf => h.2 f (complex_point_set_mono_3 _ hE hf)⟩
abbrev Spec (D : dist_le_of_observable_family_close g r M 𝔲) : Prop := F.Spec (theta_coordinate_value_pow_four_transform g r) D.θ D.is_subalgebra_orbit_image D.map_aeval_eq_zero_of_ker_le D.BoundedCoefficientFamily (ex (1 / (2 * M ^ 2)))
abbrev mollify_support_and_fderiv (D : dist_le_of_observable_family_close g r M 𝔲) (W : Set (WittCoordinateLift (g + r))) : ℕ := F.dim (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family W
def NaturalScalarFamilyCondition (D : dist_le_of_observable_family_close g r M 𝔲) : Prop := D.Spec ∧ ∀ 𝔥 T, SmallRangeSequence 𝔥 T → bounded_doubled_coordinates g 𝔲 ≤ 𝔥 →
  F.dim (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family (mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔥 T)) + Module.finrank ℚ 𝔲 = dyadic_quadratic_valuation_bound 𝔥 T
theorem chart_difference_formula (G : ValuationGrowthHypotheses) (hs : D.Spec) (K : Subfield ℂ) [hK : IsAlgClosed K] {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) :
    D.laurent_linear_map (D.exists_column_choice_for_det_product K T) = D.mollify_support_and_fderiv (D.map_aeval_eq_zero_of_ker_le T) - D.mollify_support_and_fderiv (D.exists_column_choice_for_det_product K T) :=
  ((G.f.finite_place_chordal_laws _ _ _ D.θ D.𝒯 _ _ _ _ D.model hs).2.1 K hK T hT).2 _ (mem_own_fiber _ _ hT) subset_rfl
theorem finrank_eq_lift_bound (l : ComplexMatrixIdentities) (ha : D.NaturalScalarFamilyCondition) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) :
    D.mollify_support_and_fderiv (D.map_aeval_eq_zero_of_ker_le T) + Module.finrank ℚ 𝔲 = dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 T) T :=
  ha.2 _ T (((l.module_condition_1 g r).2.2 T hT).2.2.2.2.2 𝔲 D.symm).1 le_sup_right
theorem algebra_tower_comparison (G : ValuationGrowthHypotheses) (D : dist_le_of_observable_family_close g r M 𝔲) : F.NoetherianHeightHypotheses (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family := (G.f.siegel_finiteness _ _ _ D.θ D.𝒯 D.model).1
theorem support_bound_mono (G : ValuationGrowthHypotheses) (D : dist_le_of_observable_family_close g r M 𝔲) {W W' : Set (WittCoordinateLift (g + r))} (h : W ⊆ W') : D.mollify_support_and_fderiv W ≤ D.mollify_support_and_fderiv W' :=
  (G.f.symplectic_shift _ _ _ (D.algebra_tower_comparison G)).2.2.2.1 W W' h
theorem orbit_image_closed (G : ValuationGrowthHypotheses) (hs : D.Spec) {S : Set (WittCoordinateLift (g + r))} (h : D.is_subalgebra_orbit_image S) :
    F.Closed_1 (theta_coordinate_value_pow_four_transform g r) (F.complex_point_set D.θ F.Alg_100) S :=
  ((G.f.level_subgroup_1 _ _ (theta_coordinate_value_pow_four_transform g r) D.θ).1 S (hs.sub S h).1.1).2.1 _ (hs.sub S h).2
end dist_le_of_observable_family_close

theorem exists_finite_closed_parameters {A κ : Type} {X : Set A} {θ : A → κ → ℂ} (hN : F.NoetherianHeightHypotheses X (F.exists_valuation_comparison_family θ)) {K : Set ℂ} {V : Set A}
    (hV : F.Closed_1 X (F.complex_point_set θ K) V) (h0 : (0 : ℂ) ∈ K) :
    ∃ t : Set ℂ, t.Finite ∧ t ⊆ K ∧ F.Closed_1 X (F.complex_point_set θ t) V := by
  obtain ⟨T, hT, rfl⟩ := hV
  obtain ⟨Y, ⟨s, hs, hf, rfl⟩, hm⟩ := hN.wf {Y | ∃ s ⊆ T, s.Finite ∧ Y = {τ ∈ X | ∀ f ∈ s, f τ = 0}}
    ⟨_, ∅, Set.empty_subset _, Set.finite_empty, rfl⟩
    (by rintro _ ⟨s, hs, -, rfl⟩; exact ⟨s, (hs.trans hT).trans (complex_point_set_mono_3 θ (Set.subset_univ _)), rfl⟩)
  have hc : ∀ f : s, ∃ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧
      f.1 = fun τ => eval (θ τ) P := fun f => hT (hs f.2)
  choose k P h1 h2 h3 using hc
  have := hf.to_subtype
  refine ⟨insert 0 (⋃ f, (fun m => (P f).coeff m) '' ((P f).support : Set _)),
    (Set.finite_iUnion fun f => (Finset.finite_toSet _).image _).insert 0, ?_, s, fun f hf' => ?_, ?_⟩
  · rintro _ (rfl | h)
    · exact h0
    · obtain ⟨f, m, -, rfl⟩ := Set.mem_iUnion.1 h
      exact h2 f m
  · refine ⟨_, P ⟨f, hf'⟩, h1 _, fun m => ?_, h3 ⟨f, hf'⟩⟩
    by_cases h : (P ⟨f, hf'⟩).coeff m = 0
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion.2 ⟨_, m, mem_support_iff.2 h, rfl⟩)
  · refine Set.Subset.antisymm (fun τ h => ⟨h.1, fun f hf' => h.2 f (hs hf')⟩) fun τ h => ⟨h.1, fun f hf' => ?_⟩
    have := hm (y := {τ ∈ X | ∀ f' ∈ insert f s, f' τ = 0}) ⟨_, Set.insert_subset hf' hs, hf.insert f, rfl⟩
      fun τ h => ⟨h.1, fun f' h' => h.2 f' (Or.inr h')⟩
    exact (this h).2 f (Or.inl rfl)

theorem theta_ratio_mem_field {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {σ : ℂ ≃+* ℂ} {p p' : A} (h : F.FilteredMatrixExpansion X θ σ p p')
    (hp : ∀ c₀ i, θ p i / θ p c₀ ∈ F.Alg_100) (c₀ i : κ) : θ p' i / θ p' c₀ ∈ F.Alg_100 := by
  obtain ⟨s, hs, e⟩ := h.2.2
  have : θ p' i / θ p' c₀ = σ (θ p i / θ p c₀) := by
    simp only [e, Pi.smul_apply, smul_eq_mul, map_div₀, mul_div_mul_left _ _ hs]
  rw [this]; exact automorphism_mem_algebraic σ (hp c₀ i)

theorem ultrafilter_limit_mul {κ κ' : Type} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {x : ℕ → κ → ℂ} {y : ℕ → κ' → ℂ} {ξ : κ → ℂ}
    {υ : κ' → ℂ} (h : ultrafilter_limit_condition K 𝒰 (fun m => Sum.elim (x m) (y m)) (Sum.elim ξ υ)) :
    ultrafilter_limit_condition K 𝒰 (fun m (k : κ × κ') => x m k.1 * y m k.2) fun k => ξ k.1 * υ k.2 := by
  simpa using h.is_homogeneous_bind_bihomogeneous (fun k : κ × κ' => X (.inl k.1) * X (.inr k.2)) fun k => (variable_over_subfield K _).mul (variable_over_subfield K _)
theorem eval_homogeneous_div_product {κ : Type} {P : MvPolynomial (κ × κ) ℂ} {k : ℕ} (h : P.IsHomogeneous k) (x y : κ → ℂ) (s t : ℂ) :
    eval (fun e => x e.1 / s * (y e.2 / t)) P = (s * t)⁻¹ ^ k * eval (fun e => x e.1 * y e.2) P := by
  rw [← homogeneous_ideal_vanishes_smul h]; congr 2; ext e; simp only [Pi.smul_apply, smul_eq_mul]; ring
end is_admissible_matrix
