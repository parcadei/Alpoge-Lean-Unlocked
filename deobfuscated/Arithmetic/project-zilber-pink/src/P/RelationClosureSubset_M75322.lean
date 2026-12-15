import P.ExistsBoundedDegreeMap_M93542

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.C
open Matrix Complex SiegelGeometry Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}

theorem filtered_matrix_expansion_of_transform (D : dist_le_of_observable_family_close g r M 𝔲) {σ : ℂ ≃+* ℂ} {p p' : WittCoordinateLift (g + r)} (h : F.FilteredMatrixExpansion (theta_coordinate_value_pow_four_transform g r) (co M) σ p p') :
    F.FilteredMatrixExpansion (theta_coordinate_value_pow_four_transform g r) D.θ σ p p' := by
  obtain ⟨N, hN⟩ := exists_common_degree D
  refine ⟨h.1, h.2.1, ?_⟩
  rw [show (fun i => σ (D.θ p i)) = compare_compatible_matrix_images D.α fun i => σ (co M p i) from funext fun i => by
    simp only [dist_le_of_observable_family_close.θ, compare_compatible_matrix_images, map_finsuppProd, map_pow]]
  exact compatible_images_preserve_relation hN h.2.2
theorem homogeneous_polynomial_descent (cl : intermediate_field_matrix_condition_8) {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (hg : Num_100 g M c 𝒯) {𝔥 : Lie (g + r)} {T : WittCoordinateLift (g + r)}
    (a : SmallRangeSequence 𝔥 T) {x : is_admissible_complex_matrix g r M → ℂ} (o : uniform_polynomial_criterion 𝒯 x) (h : ∀ n P, P.IsHomogeneous n → Over F.Alg_100 P →
      (∀ y ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 T, eval (co M y) P = 0) → eval x P = 0) : ∃ y ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 T, HomogeneousEliminationData (co M y) x := by
  obtain ⟨-, -, d, im⟩ := cl g r M c 𝒯 hg 𝔥 T a
  refine im x o fun n P hP z => ?_
  have := d n P hP z
  clear hP z
  induction this using Submodule.span_induction with
  | mem Q q => exact h n Q q.1 q.2.1 q.2.2
  | zero => exact map_zero _
  | add _ _ _ _ a b => rw [map_add, a, b, add_zero]
  | smul t _ _ a => rw [smul_eval, a, mul_zero]

variable (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities)
include G l
theorem relation_closure_subset {V W : Set (WittCoordinateLift (g + r))} (h : W ⊆ theta_coordinate_value_pow_four_transform g r) (s : V ⊆ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) W) :
    mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) V ⊆ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) W := by
  rintro _ ⟨γ, a, x, b, rfl⟩
  obtain ⟨δ, c, y, d, rfl⟩ := s b
  exact ⟨γ * δ, mul_mem a c, y, d, (matrix_mul_action_eq_comp_apply G l (germ_computable_of_mem l c) (germ_computable_of_mem l a) (h d)).symm⟩
theorem bounded_double_coordinates {𝔥 : Lie (g + r)} {T p : WittCoordinateLift (g + r)} (a : SmallRangeSequence 𝔥 T) (h : p ∈ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔥 T)) :
    ∃ h_arg_9587, (SmallRangeSequence h_arg_9587 p ∧ analytic_sequence_of_auxiliary_hypotheses h_arg_9587 p ⊆ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔥 T)) ∧ ∀ 𝔲, bounded_doubled_coordinates g 𝔲 ≤ 𝔥 → bounded_doubled_coordinates g 𝔲 ≤ h_arg_9587 := by
  obtain ⟨γ, hγ, x, hx, rfl⟩ := h
  obtain ⟨h_arg_9587, c⟩ := exists_rational_local_matrix_data G γ 𝔥
  obtain ⟨-, u, t⟩ := transfer_lie_bounds G l (germ_computable_of_mem l hγ) c
  refine ⟨h_arg_9587, ⟨(t x hx.1).2.1 (a.mem_auxiliary_sequence_of_small_range.1 hx), ?_⟩, u⟩
  rw [← (t x hx.1).2.2.1, a.chart_fiber_eq (a.mem_auxiliary_sequence_of_small_range.1 hx)]
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨γ, hγ, y, hy, rfl⟩

theorem modular_condition_of_valuation_family (evr_100 : vector_submodule_of_matrix) (good : analytic_number_field_condition_1) (combine_algebra_blocks : admissible_weight) (exists_alg_equiv_of_fixed_values : invariant_valuation_matrix_submodule_condition) (gc : conjugate_lift_and_filtered_expansion) (uniform_bounds_of_certificates : algebraic_ratio_approximation) (cl : intermediate_field_matrix_condition_8) (period_lattice_transform : valuation_family_scalar_condition) : integral_matrix_spec_and_dimension_formula := by
  refine fun g => ThresholdIndexedPath.mono (good g) fun M _ ⟨c, 𝒯, hg⟩ r 𝔲 D => ?_
  have b := combine_algebra_blocks g r M c 𝒯 hg
  obtain ⟨d0, q, -⟩ := period_lattice_transform g r M c 𝒯 hg 𝔲 D
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := q F.Alg_100
  have key : ∀ 𝔥 T, SmallRangeSequence 𝔥 T → bounded_doubled_coordinates g 𝔲 ≤ 𝔥 → F.matrix_domain_condition (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family (mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔥 T)) ∧
      F.dim (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family (mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔥 T)) + Module.finrank ℚ 𝔲 = dyadic_quadratic_valuation_bound 𝔥 T := fun 𝔥 T a u => by
    obtain ⟨x, hx, e, s⟩ := (cl g r M c 𝒯 hg 𝔥 T a).2.1
    have e1 : mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔥 T) = F.exists_column_choice_for_det_product (theta_coordinate_value_pow_four_transform g r) (co M) F.Alg_100 x := by
      refine Set.Subset.antisymm ?_ fun y hy => ?_
      · rintro _ ⟨γ, hγ, y, hy, rfl⟩
        exact ⟨matrix_action_mem_of_maps_le G l (germ_computable_of_mem l hγ) hy.1, fun f m z =>
          (vanishes_iff_of_homogeneous_elimination m (((b.mem γ).1 hγ).2 y hy.1)).2 ((s hy).2 f m z)⟩
      · obtain ⟨z, hz, p⟩ := homogeneous_polynomial_descent cl hg a (b.off y hy.1) fun n P h o z => hy.2 _ ⟨n, P, h, o, rfl⟩ (z x hx)
        obtain ⟨γ, hγ, e⟩ := b.sep z hz.1 y hy.1 p
        exact ⟨γ, hγ, z, hz, e⟩
    have st : ∀ y ∈ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔥 T), analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) y ⊆ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔥 T) := fun y hy =>
      let ⟨_, h, h'⟩ := bounded_double_coordinates G l a hy
      (auxiliary_set_mono (h' 𝔲 u) y).trans h.2
    have e2 : mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔥 T) = D.exists_column_choice_for_det_product F.Alg_100 x := Set.Subset.antisymm
      (fun y hy => ⟨(e1.le hy).1, fun f m => (e1.le hy).2 f (bracket_quadratic_form_le m)⟩)
      (point_closure_subset_closed ((definable_formula_exists_arrays _).2 ⟨e1 ▸ coordinate_constraint_closed _ _ _ _, st⟩) (mem_orbit_closure_of_mem _ hx))
    rw [← e, (eva_104 x hx.1).2.2.2 (e1 ▸ st x (mem_orbit_closure_of_mem _ hx)), e2, (eva_104 x hx.1).2.2.1 inferInstance]
    exact ⟨((G.f.binary_polynomial_1 _ _ _ _ _ D.model).2 d0 _ inferInstance x hx.1).1, rfl⟩
  have weighted_projectors_mul_inverse := fun T h => ((l.module_condition_1 g r).2.2 T h).2.2.2.2.2 𝔲 D.symm
  refine ⟨⟨?_, ?_, fun p hp => ⟨⟨⟨_, p, (weighted_projectors_mul_inverse p hp).1, le_sup_right, rfl⟩, mem_orbit_closure_of_mem _ (mem_analytic_sequence_of_transform _ hp)⟩, ?_⟩,
    fun σ hσ p hp => ?_, fun N => ?_⟩, fun 𝔥 T a u => (key 𝔥 T a u).2⟩
  · obtain ⟨𝔭, T, a, e, h⟩ := exists_ideal_of_rational_blocks G l (g := g) (r := r)
    refine ⟨𝔭, T, a, fun A m => h A ((weighted_projectors_mul_inverse T a.1).2.1.2.1 A m), ?_⟩
    rw [e]
    refine Set.Subset.antisymm (fun _ => mem_orbit_closure_of_mem _) ?_
    rintro _ ⟨γ, hγ, y, hy, rfl⟩
    exact matrix_action_mem_of_maps_le G l (germ_computable_of_mem l hγ) hy
  · rintro _ ⟨𝔥, T, a, u, rfl⟩
    exact ⟨(key 𝔥 T a u).1, ideal_locus_of_small_range G evr_100 hg b uniform_bounds_of_certificates D fun y hy => (bounded_double_coordinates G l a hy).imp fun _ h => h.1⟩
  · rintro _ ⟨⟨𝔥, T, a, u, rfl⟩, m⟩
    obtain ⟨h_arg_9587, h, h'⟩ := bounded_double_coordinates G l a m
    exact relation_closure_subset G l (fun _ h => h.1) ((auxiliary_set_mono (sup_le (h.1.transform_subobject_le_lie l) (h' 𝔲 u)) p).trans h.2)
  · obtain ⟨p', u, mk, co⟩ := gc g r M hg.field_tower_polynomial_criterion.1 hg.exists_independent_descent σ hσ p hp
    exact ⟨p', filtered_matrix_expansion_of_transform D co, Nat.add_right_cancel ((key _ p' (weighted_projectors_mul_inverse p' mk.tgt).1 le_sup_right).2.trans
      ((exists_alg_equiv_of_fixed_values g r σ p p' u 𝔲 mk D.symm).1.trans (key _ p (weighted_projectors_mul_inverse p hp).1 le_sup_right).2.symm))⟩
  · obtain ⟨𝒩, f, h_arg_9084⟩ := (l.coordinate_polynomial_5 g r).2.1 c N hg.red.1
    obtain ⟨s, hs⟩ := b.fin
    refine ((s.finite_toSet.image2 (fun (γ : GermExpressionBound (g + r)) 𝔥 => mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (arithmeticAction_1 γ⁻¹.1 '' {x | SmallRangeSequence 𝔥 x})) f)).subset ?_
    rintro _ ⟨-, 𝔥, T, a, z, rfl⟩
    obtain ⟨γ, hγ, red⟩ := (l.continuous_group_condition g r).2.2.2.2.2.2 c hg.red.2 T a.1
    obtain ⟨h_arg_9587, exists_alg_equiv_of_fixed_values⟩ := exists_rational_local_matrix_data G γ 𝔥
    obtain ⟨t1, -, t⟩ := transfer_lie_bounds G l hγ exists_alg_equiv_of_fixed_values
    obtain ⟨δ, hδ, i, m⟩ := (hs γ hγ).2
    have a' := (t T a.1).2.1 a
    refine ⟨δ, hδ, h_arg_9587, (h_arg_9084 _ _ red (t1 N z)).1 a', ?_⟩
    dsimp only
    rw [show {x | SmallRangeSequence h_arg_9587 x} = arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔥 T from (t T a.1).2.2.1 ▸ Set.ext fun x => a'.mem_auxiliary_sequence_of_small_range.symm, Set.image_image,
      Set.image_congr fun x (h : x ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 T) => (matrix_mul_action_eq_comp_apply G l hγ (admissible_inv l i) h.1).symm]
    refine Set.Subset.antisymm (relation_closure_subset G l (fun _ h => h.1) ?_) (relation_closure_subset G l ?_ fun y hy =>
      ⟨_, inv_mem m, _, ⟨y, hy, rfl⟩, (inverse_action_action G l (germ_computable_of_mem l m) hy.1).symm⟩) <;> rintro _ ⟨y, hy, rfl⟩
    exacts [⟨_, m, y, hy, rfl⟩, matrix_action_mem_of_maps_le G l (germ_computable_of_mem l m) hy.1]

theorem polynomial_condition_of_field_matrix (evr_100 : vector_submodule_of_matrix) (good : analytic_number_field_condition_1) (combine_algebra_blocks : admissible_weight) (gc : conjugate_lift_and_filtered_expansion) (cl : intermediate_field_matrix_condition_8) : paired_principal_open_realization := by
  refine fun g => ThresholdIndexedPath.mono (is_admissible_matrix.ThresholdIndexedPath.eve_100 (good g) (good (g + g))) ?_
  rintro M - ⟨⟨c, 𝒯, hg⟩, c₂, h_arg_1630, hg₂⟩ r 𝔮 𝔟 h_arg_4013 admissible_subobject a a' sl ha hw ha'
  have b := combine_algebra_blocks g r M c 𝒯 hg
  obtain ⟨𝔥, h_mem_1809⟩ := (l.analytic_continuity_1 g r g r).2.2.2 𝔮 𝔟 h_arg_4013 ha.2.1 sl.le.1 sl.le.2.1 sl.le.2.2.1
  have a₂ := (h_mem_1809 _).2 ⟨a, a', rfl, ha, ha', hw⟩
  obtain ⟨π₁, π₂, hπ, exists_injective_matrix_extension⟩ := (evr_100 g r).2 g r M
  let 𝒜 : Set (MvPolynomial (is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M) ℂ) := {P | (Over F.Alg_100 P ∧ ∃ n, P.IsHomogeneous n) ∧
    ∀ x y, SmallRangeSequence 𝔮 x → SmallRangeSequence h_arg_4013 y → y ∈ analytic_sequence_of_auxiliary_hypotheses 𝔟 x → eval (fun k => co M x k.1 * co M y k.2) P = 0}
  have pp : ∀ P ∈ 𝒜, ∀ {x x' y y' : is_admissible_complex_matrix g r M → ℂ}, HomogeneousEliminationData x x' → HomogeneousEliminationData y y' → eval (fun k => x k.1 * y k.2) P = 0 →
      eval (fun k => x' k.1 * y' k.2) P = 0 := by
    rintro P ⟨⟨-, n, hP⟩, -⟩ x _ y _ ⟨s, -, rfl⟩ ⟨t, -, rfl⟩ e
    rw [← mul_eq_zero_of_right ((s * t) ^ n) e, ← homogeneous_ideal_vanishes_smul hP]
    congr 2
    exact funext fun k => mul_mul_mul_comm _ _ _ _
  have key : ∀ p ∈ theta_coordinate_value_pow_four_transform g r, ∀ p' ∈ theta_coordinate_value_pow_four_transform g r, (∀ P ∈ 𝒜, eval (fun k => co M p k.1 * co M p' k.2) P = 0) →
      ∃ γ ∈ iterated_ratio_analytic_criterion g r M, ∃ γ' ∈ iterated_ratio_analytic_criterion g r M, SmallRangeSequence 𝔮 (arithmeticAction_1 γ.1 p) ∧ SmallRangeSequence h_arg_4013 (arithmeticAction_1 γ'.1 p') ∧
        arithmeticAction_1 γ'.1 p' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔟 (arithmeticAction_1 γ.1 p) := fun p hp p' hp' h => by
    obtain ⟨z, hz, s, s0, e⟩ := homogeneous_polynomial_descent cl hg₂ a₂ ((combine_algebra_blocks _ _ M c₂ h_arg_1630 hg₂).off _ (((l.analytic_continuity_1 g r g r).1 p p').1.2 ⟨hp, hp'⟩))
      fun n P hP o z => by
        rw [funext (hπ p hp p' hp')]
        refine (eval_rename (fun k => (π₁ k, π₂ k)) (fun k => co M p k.1 * co M p' k.2) P).symm.trans
          (h _ ⟨⟨over_rename_of_injective o _, n, hP.rename_isHomogeneous⟩,
          fun x y a1 a2 a3 => (eval_rename _ _ P).trans ?_⟩)
        have := z _ (a₂.mem_auxiliary_sequence_of_small_range.2 ((h_mem_1809 _).2 ⟨x, y, rfl, a1, a2, a3⟩))
        rwa [funext (hπ x a1.1 y a2.1)] at this
    obtain ⟨x, y, rfl, a1, a2, a3⟩ := (h_mem_1809 z).1 (a₂.mem_auxiliary_sequence_of_small_range.1 hz)
    have e1 : ∀ k k', k.1 = none ∨ k'.1 = none → co M p k * co M p' k' = s * (co M x k * co M y k') := fun k k' h => by
      obtain ⟨i, rfl, rfl⟩ := exists_injective_matrix_extension k k' h
      rw [← hπ p hp p' hp', ← hπ x a1.1 y a2.1, e]; rfl
    obtain ⟨u, hu⟩ := (b.off p hp).2 none
    obtain ⟨u', hu'⟩ := (b.off p' hp').2 none
    have n0 := right_ne_zero_of_mul ((e1 (none, u) (none, u') (.inl rfl)).symm.trans_ne (mul_ne_zero hu hu'))
    obtain ⟨γ, hγ, e2⟩ := b.sep p hp x a1.1 (polarization_symm ⟨_, div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n0)) hu',
      funext fun k => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu', e1 k (none, u') (.inr rfl)]; ring⟩)
    obtain ⟨γ', hγ', spe_100⟩ := b.sep p' hp' y a2.1 (polarization_symm ⟨_, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n0)) hu,
      funext fun k => by
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, mul_comm, e1 (none, u) k (.inl rfl)]; ring⟩)
    exact ⟨γ, hγ, γ', hγ', e2 ▸ a1, spe_100 ▸ a2, e2 ▸ spe_100 ▸ a3⟩
  constructor
  · intro 𝔲 D D₁ u c₀ i
    refine (G.f.siegel_algebra_condition_1 _ (countable_conjugate_fields_1 _ _)).2.1 _ ((Set.countable_iUnion (ι := GermExpressionBound (g + r)) (t := fun δ =>
      (fun y => D₁.θ y i / D₁.θ y c₀) '' {y | SmallRangeSequence 𝔮 (arithmeticAction_1 δ.1 a) ∧ y ∈ analytic_sequence_of_auxiliary_hypotheses 𝔟 (arithmeticAction_1 δ.1 a) ∧ SmallRangeSequence h_arg_4013 y})
      fun δ => Set.Subsingleton.countable ?_).mono ?_)
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
      exact homogeneous_coordinate_ratios ((D₁.sep y' hy'.2.2.1 y hy.2.2.1).2 (mem_orbit_closure_of_mem _
        ((l.modular_compatibility_1 g r 𝔮 𝔟 h_arg_4013 𝔲 admissible_subobject _ y' sl u hy'.1 hy'.2.1 hy'.2.2).2.2.le ⟨hy.2.1, hy'.2.2.mem_auxiliary_sequence_of_small_range.2 hy.2.2⟩))) _ _
    rintro _ ⟨σ, fx, rfl⟩
    have projective_realization_bound : ∀ t ∈ F.Alg_100, σ t = t := fun t h => fx t ((le_sup_left : F.Alg_100 ≤ _) h)
    obtain ⟨p, -, -, c1⟩ := gc g r M hg.field_tower_polynomial_criterion.1 hg.exists_independent_descent σ (projective_realization_bound _ (exp_inv_twice_square_mem_algebraic_numbers hg.field_tower_polynomial_criterion.1)) a ha.1
    obtain ⟨p', -, -, c2⟩ := gc g r M hg.field_tower_polynomial_criterion.1 hg.exists_independent_descent σ (projective_realization_bound _ (exp_inv_twice_square_mem_algebraic_numbers hg.field_tower_polynomial_criterion.1)) a' ha'.1
    obtain ⟨γ, hγ, γ', hγ', a1, a2, a3⟩ := key p c1.2.1 p' c2.2.1 fun P m => pp P m c1.2.2 c2.2.2 (by
      have := congrArg σ (m.2 a a' ha ha' hw)
      simp only [eval_eq, map_sum, map_mul, map_prod, map_pow, map_zero, projective_realization_bound _ (m.1.1 _)] at this ⊢
      exact this)
    obtain ⟨δ, hδ, x, hx, e⟩ := (D.sep a ha.1 _ a1.1).1 (div_eq_of_homogeneous_elimination_1 (div_eq_of_homogeneous_elimination_1 (homogeneous_elimination_of_fixed_field (D.eval_ne_zero_iff_eventually ha.1) fx)
      (filtered_matrix_expansion_of_transform D c1).2.2) (D.arithmetic_action_compatibility G l hγ c1.2.1))
    have ist_101 := germ_computable_of_mem l hδ
    have w := auxiliary_set_mono u _ (((transfer_lie_bounds G l ist_101 ((l.analytic_matrix_condition_3 g r _ ((l.group_field_condition g r).2.2.1 δ ist_101).1).2.1 𝔲)).2.2 a ha.1).2.2.1.le
      ⟨x, hx, e.symm⟩)
    refine Set.mem_iUnion.2 ⟨δ, _, ⟨⟨matrix_action_mem_of_maps_le G l ist_101 ha.1, ha.2.1, ?_⟩, ⟨a3.1, ?_⟩, a2⟩, ?_⟩
    · simpa using sub_mem a1.2.2 (mem_complexification_mono sl.le.1 w.2)
    · simpa using add_mem a3.2 w.2
    · rw [map_div₀]
      exact homogeneous_coordinate_ratios (div_eq_of_homogeneous_elimination_1 (filtered_matrix_expansion_of_transform D₁ c2).2.2 (D₁.arithmetic_action_compatibility G l hγ' c2.2.1)) _ _
  · obtain ⟨𝒬, s, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset 𝒜).1
      (IsNoetherian.noetherian (Ideal.span 𝒜))
    refine ⟨𝒬, fun P h => (s h).1, fun p hp p' hp' => ⟨fun h => key p hp p' hp' fun P m =>
      (Ideal.span_le (I := RingHom.ker (eval _))).2 h (e.le (Submodule.subset_span m)), ?_⟩⟩
    rintro ⟨γ, hγ, γ', hγ', a1, a2, a3⟩ P h
    exact pp P (s h) (polarization_symm (((b.mem γ).1 hγ).2 p hp)) (polarization_symm (((b.mem γ').1 hγ').2 p' hp')) ((s h).2 _ _ a1 a2 a3)

end is_admissible_matrix.C
