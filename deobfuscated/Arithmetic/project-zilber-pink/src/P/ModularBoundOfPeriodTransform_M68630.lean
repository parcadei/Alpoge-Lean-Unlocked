import P.EventuallyAndOfFieldExtensions_M02356
import P.RelationClosureSubset_M75322
import P.EvalWeightedHomogeneousScale_M06784
import P.AnalyticPolynomialOfMatrixBounds_M92468
import P.EventuallyNeOfInjectiveFderiv_M42011
import P.EvaluationBoundOfDoubledCoordinates_M38710
import P.ExponentRelationIff_M99826

section
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.C
open Matrix Complex SiegelGeometry Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}
variable (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities)
include G l
open differentiable_function_integral_estimate (arithmetic_index_condition matrix_bound_induction_step)

theorem modular_bound_of_period_transform {infinite_place_bounds_1 : ℕ} (evr_100 : vector_submodule_of_matrix) (good : arithmetic_level_condition infinite_place_bounds_1) (combine_algebra_blocks : admissible_weight) (exists_alg_equiv_of_fixed_values : invariant_valuation_matrix_submodule_condition) (gc : conjugate_lift_and_filtered_expansion) (uniform_bounds_of_certificates : algebraic_ratio_approximation) (cl : intermediate_field_matrix_condition_8) (period_lattice_transform : valuation_family_scalar_condition) : indexed_infinite_place_condition infinite_place_bounds_1 := by
  refine fun g => arithmetic_index_condition.mono (good g) fun M _ ⟨c, 𝒯, hg⟩ r 𝔲 D => ?_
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

end is_admissible_matrix.C
end
end

section
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.C
open Matrix Complex SiegelGeometry Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}
variable (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities)
include G l
open differentiable_function_integral_estimate (arithmetic_index_condition matrix_bound_induction_step)

theorem polynomial_bound_succ_of_intermediate_field {infinite_place_bounds_1 : ℕ} (evr_100 : vector_submodule_of_matrix) (good : arithmetic_level_condition infinite_place_bounds_1) (combine_algebra_blocks : admissible_weight) (gc : conjugate_lift_and_filtered_expansion) (cl : intermediate_field_matrix_condition_8) : infinite_place_bound_condition_1 (infinite_place_bounds_1 + 1) := by
  refine fun g => arithmetic_index_condition.mono (arithmetic_index_condition.eve_100 (good g).up (good (g + g)).exists_auxiliary_constant) ?_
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
end
end

section
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.C
open Matrix Complex SiegelGeometry Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}
open Finsupp (degree mapDomain linearCombination)
open differentiable_function_integral_estimate (arithmetic_index_condition matrix_bound_induction_step)

theorem number_field_bound_of_intermediate_field {infinite_place_bounds_1 : ℕ} (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (evr_100 : vector_submodule_of_matrix) (good : arithmetic_level_condition infinite_place_bounds_1) (combine_algebra_blocks : admissible_weight) (cl : intermediate_field_matrix_condition_8) : exists_analytic_bounds_of_symmetric_subspace infinite_place_bounds_1 := by
  refine fun g => arithmetic_index_condition.mono (good g) fun M _ ⟨c₁, 𝒯, hg⟩ r 𝔲 auxiliary_polynomial_substitution_1 => ?_
  classical
  have b := combine_algebra_blocks g r M c₁ 𝒯 hg
  obtain ⟨𝔭, T₀, a₀, e₀, -⟩ := exists_ideal_of_rational_blocks G l (g := g) (r := r)
  have im := (cl g r M c₁ 𝒯 hg 𝔭 T₀ a₀).2.2.2
  rw [e₀] at im
  let φ : (analytic_index_space r → ℤ) →ₗ[ℤ] (configuration_permutation_subgroup 𝔲 → ℚ) := Fintype.linearCombination ℤ fun o v => v.1 o
  have hφ : ∀ a, a ∈ (LinearMap.ker φ).toAddSubgroup ↔ ∀ v ∈ configuration_permutation_subgroup 𝔲, ∑ o, (a o : ℚ) * v o = 0 := fun a => by
    simp only [φ, Submodule.mem_toAddSubgroup, LinearMap.mem_ker, Fintype.linearCombination_apply, funext_iff,
      Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, Pi.zero_apply, Subtype.forall, Pi.mul_apply, Pi.intCast_apply]
  obtain ⟨t, ht⟩ := (Submodule.fg_iff_addSubgroup_fg _).1 (IsNoetherian.noetherian (LinearMap.ker φ))
  rw [← ht] at hφ
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ a ∈ t, ∀ o, (a o).natAbs ≤ K :=
    ⟨t.sup fun a => Finset.univ.sup fun o => (a o).natAbs, fun a h o =>
      (Finset.le_sup (f := fun o => (a o).natAbs) (Finset.mem_univ o)).trans
        (Finset.le_sup (f := fun a => Finset.univ.sup fun o => (a o).natAbs) h)⟩
  let A : Set (is_admissible_complex_matrix g r M →₀ ℕ) := {β | ∀ v ∈ configuration_permutation_subgroup 𝔲, wt v β = ∑ o, ((K + 1 : ℕ) : ℚ) * v o}
  have dA : ∀ β ∈ A, degree β = Fintype.card (analytic_index_space r) * (K + 1) := fun β h => by
    have := h 1 (.inl rfl)
    simp only [differential_height_of_entry_bound, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact_mod_cast this
  have is_compatible_lie_extension : 0 < Fintype.card (analytic_index_space r) * (K + 1) := Nat.mul_pos Fintype.card_pos K.succ_pos
  generalize Fintype.card (analytic_index_space r) * (K + 1) = N at dA is_compatible_lie_extension
  have := ((Finsupp.finite_of_degree_le N).subset fun β h => (dA β h).le).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  obtain ⟨α, hα, reindex_sigma_of_admissible⟩ : ∃ α : Fin n → is_admissible_complex_matrix g r M →₀ ℕ, (∀ i, α i ∈ A) ∧ ∀ β ∈ A, ∃ i, α i = β :=
    ⟨fun i => e.symm i, fun i => (e.symm i).2, fun β h => ⟨e ⟨β, h⟩, by simp⟩⟩
  have dg := fun i => dA _ (hα i)
  have hom : ∀ i i', monomial_compatibility 𝔲 (α i) (α i') := fun i i' => exponent_relation_iff.2 fun v h => (hα i v h).trans (hα i' v h).symm
  have up : ∀ o : analytic_index_space r, Function.update (fun _ => K + 1) o K + Pi.single o 1 = fun _ => K + 1 := fun o =>
    funext fun o' => by by_cases h : o' = o <;> simp [h]
  choose i₀ h₀ using fun c => reindex_sigma_of_admissible (det_rename_update_eq_update_row c fun _ => K + 1) fun v _ => by rw [weight_eq_sum_1, degree_update_eq]
  choose ι hι using fun c (k : is_admissible_complex_matrix g r M) => reindex_sigma_of_admissible (det_rename_update_eq_update_row c (Function.update (fun _ => K + 1) k.1 K) + Finsupp.single k 1)
    fun v _ => by rw [weight_eq_sum_1, map_add, degree_update_eq, normalized_inverse_data_single, up]
  choose matrix_family_bilinear_form hp using fun c i => reindex_sigma_of_admissible (det_rename_update_eq_update_row c (norm_sq_mul_pow_le_sum_of_squares (α i))) fun v h => by rw [← hα i v h, weight_eq_sum_1, degree_update_eq, weight_eq_sum_1]
  have matrix_lift_compatibility : ∀ c β, β + degree β • α (i₀ c) = det_rename_update_eq_update_row c (norm_sq_mul_pow_le_sum_of_squares β) + linearCombination ℕ α (mapDomain (ι c) β) := fun c β => by
    induction β using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' =>
      rw [Finsupp.mapDomain_add, map_add, map_add, map_add, map_add, add_nsmul, add_add_add_comm, h, h',
        add_add_add_comm]
    | single k m =>
      rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single, hι, h₀, Finsupp.degree_single, normalized_inverse_data_single, rename_single_eq_single]
      conv_lhs => rw [← up k.1]
      simp only [map_add, rename_single_eq_single, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]
      abel
  have lam : ∀ c, ∀ a ∈ AddSubgroup.closure (t : Set (analytic_index_space r → ℤ)), ∃ (m : ℕ) (d : analytic_index_space r → ℕ) (z : Fin n →₀ ℕ),
      (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ det_rename_update_eq_update_row c d = linearCombination ℕ α z := fun c a h => by
    have one : ∀ a ∈ AddSubgroup.closure (t : Set (analytic_index_space r → ℤ)), (∀ o, (a o).natAbs ≤ K) → ∃ (m : ℕ) (d : analytic_index_space r → ℕ)
        (z : Fin n →₀ ℕ), (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ det_rename_update_eq_update_row c d = linearCombination ℕ α z := fun a h h' => by
      have e : ∀ o, ((K + 1 + a o).toNat : ℤ) = K + 1 + a o := fun o => by have := h' o; omega
      obtain ⟨i, hi⟩ := reindex_sigma_of_admissible (det_rename_update_eq_update_row c fun o => (K + 1 + a o).toNat) fun v wed_100 => by
        rw [weight_eq_sum_1, degree_update_eq, ← add_zero (∑ o, ((K + 1 : ℕ) : ℚ) * v o), ← (hφ a).1 h v wed_100, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun o _ => by rw [← Int.cast_natCast, e]; push_cast; ring
      exact ⟨1, fun o => (K + 1 + a o).toNat, Finsupp.single i 1, fun o => by rw [e]; simp, by simp [hi]⟩
    refine AddSubgroup.closure_induction'' (fun a h => ?_) (fun a h => ?_) ?_ (fun a a' _ _ h h' => ?_) h
    · exact one a (AddSubgroup.subset_closure h) (hK a h)
    · exact one _ (neg_mem (AddSubgroup.subset_closure h)) fun o => by simpa using hK a h o
    · exact ⟨0, 0, 0, by simp, by simp⟩
    · obtain ⟨m, d, z, h1, h2⟩ := h
      obtain ⟨m', d', z', h_loc_21736, h2'⟩ := h'
      exact ⟨m + m', d + d', z + z', fun o => by
        rw [Pi.add_apply, Pi.add_apply, Nat.cast_add, h1, h_loc_21736]; push_cast; ring, by rw [map_add, map_add, h2, h2']⟩
  have mul_vec_antilinear_ne_zero : ∀ {x : is_admissible_complex_matrix g r M → ℂ} {c}, (∀ o, x (o, c o) ≠ 0) → ∀ d, local_congruence_of_intertwining x (det_rename_update_eq_update_row c d) ≠ 0 := fun h d => by
    rw [monomial_eval_eq_prod]; exact Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (h o)
  have gen : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ s : Finset (is_admissible_complex_matrix g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, monomial_compatibility 𝔲 β β') →
      ∃ (γ : is_admissible_complex_matrix g r M →₀ ℕ) (e : ℕ), (∀ k ∈ γ.support, co M T k ≠ 0) ∧
        ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ l, α (j l) := fun T hT s hs => by
    choose c hc using (b.off T hT).2
    rcases s.eq_empty_or_nonempty with rfl | ⟨β₀, hβ₀⟩
    · exact ⟨0, 0, by simp, by simp⟩
    obtain ⟨n₀, d₀, hd⟩ : ∃ (n₀ : ℕ) (d₀ : analytic_index_space r → ℕ), ∀ o, norm_sq_mul_pow_le_sum_of_squares β₀ o + d₀ o = n₀ * (K + 1) :=
      ⟨Finset.univ.sup (norm_sq_mul_pow_le_sum_of_squares β₀), fun o => _ - norm_sq_mul_pow_le_sum_of_squares β₀ o, fun o => Nat.add_sub_cancel'
        ((Finset.le_sup (Finset.mem_univ o)).trans (Nat.le_mul_of_pos_right _ K.succ_pos))⟩
    have : ∀ β ∈ s, ∀ᶠ m : ℕ in atTop, ∃ z, β + (det_rename_update_eq_update_row c d₀ + m • α (i₀ c)) = linearCombination ℕ α z := fun β hβ => by
      obtain ⟨m, d, z, h1, h2⟩ := lam c (fun o => (norm_sq_mul_pow_le_sum_of_squares β o : ℤ) - norm_sq_mul_pow_le_sum_of_squares β₀ o) ((hφ _).2 fun v wed_100 => by
        have := exponent_relation_iff.1 (hs β hβ β₀ hβ₀) v wed_100
        rw [weight_eq_sum_1, weight_eq_sum_1, ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
        simpa only [Int.cast_sub, Int.cast_natCast, sub_mul] using this)
      refine (eventually_ge_atTop (degree β + m)).mono fun m' h => ?_
      obtain ⟨m'', rfl⟩ := Nat.exists_eq_add_of_le h
      refine ⟨mapDomain (ι c) β + z + Finsupp.single (i₀ c) (n₀ + m''), ?_⟩
      have : det_rename_update_eq_update_row c (norm_sq_mul_pow_le_sum_of_squares β) + det_rename_update_eq_update_row c d₀ + m • α (i₀ c) = det_rename_update_eq_update_row c d + n₀ • α (i₀ c) := by
        rw [h₀, ← map_nsmul, ← map_nsmul, ← map_add, ← map_add, ← map_add]
        refine congrArg _ (funext fun o => ?_)
        have := hd o
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        zify at this ⊢
        linear_combination this - h1 o
      rw [map_add, map_add, Finsupp.linearCombination_single, ← h2, add_nsmul, add_nsmul, add_nsmul]
      calc _ = β + degree β • α (i₀ c) + det_rename_update_eq_update_row c d₀ + m • α (i₀ c) + m'' • α (i₀ c) := by abel
        _ = det_rename_update_eq_update_row c (norm_sq_mul_pow_le_sum_of_squares β) + det_rename_update_eq_update_row c d₀ + m • α (i₀ c) + linearCombination ℕ α (mapDomain (ι c) β) + m'' • α (i₀ c) := by
          rw [matrix_lift_compatibility]; abel
        _ = _ := by rw [this]; abel
    obtain ⟨m, hm⟩ := ((eventually_all_finset s).2 this).exists
    obtain ⟨z₀, e₀⟩ := hm β₀ hβ₀
    refine ⟨det_rename_update_eq_update_row c d₀ + m • α (i₀ c), degree z₀, monomial_ne_zero_iff.1 (by
      rw [monomial_eval_add, local_congruence_smul, h₀]; exact mul_ne_zero (mul_vec_antilinear_ne_zero hc _) (pow_ne_zero _ (mul_vec_antilinear_ne_zero hc _))), fun β hβ => ?_⟩
    obtain ⟨z, e⟩ := hm β hβ
    rw [e]
    refine rep z _ (Nat.eq_of_mul_eq_mul_right is_compatible_lie_extension ?_)
    rw [← degree_linear_combination dg, ← degree_linear_combination dg, ← e, ← e₀, map_add, map_add _ β₀, (hs β hβ β₀ hβ₀).1]
  refine ⟨⟨n, α, Finset.univ.filter fun V => ∃ U ∈ 𝒯, ∃ c : analytic_index_space r → FiniteRelationWitnesses g M, ∀ i, (∀ x : is_admissible_complex_matrix g r M → ℂ,
    (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → local_congruence_of_intertwining x (α i) ≠ 0) → i ∈ V, auxiliary_polynomial_substitution_1,
    ⟨fun T hT e => ?_, fun T hT => ?_, fun y _ ⟨V, hV, relation_term_self_adjoint_projection⟩ hy => ?_⟩, fun T hT T' hT' => ⟨fun ⟨ρ, family_projection_1, hρ⟩ => ?_, ?_⟩,
    fun π i => reindex_sigma_of_admissible _ fun v h => ?_, hom, gen⟩⟩
  · choose c hc using (b.off T hT).2
    exact mul_vec_antilinear_ne_zero hc (fun _ => K + 1) (by rw [← h₀]; exact congrFun e (i₀ c))
  · obtain ⟨⟨U, hU, h⟩, h'⟩ := b.off T hT
    choose c hc using h'
    exact ⟨Finset.univ.filter fun i => local_congruence_of_intertwining (co M T) (α i) ≠ 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, U, hU, c,
      fun i a => Finset.mem_filter.2 ⟨Finset.mem_univ _, a _ (Finset.prod_ne_zero_iff.1 h) hc⟩⟩,
      Finset.prod_ne_zero_iff.2 fun i h => (Finset.mem_filter.1 h).2⟩
  · obtain ⟨U, hU, c, hc⟩ := (Finset.mem_filter.1 hV).2
    replace hc := fun i h => Finset.prod_ne_zero_iff.1 relation_term_self_adjoint_projection i (hc i h)
    have log_deriv_sum_eq_zero_of_prod_eq_one : ∀ z z', linearCombination ℕ α z = linearCombination ℕ α z' → local_congruence_of_intertwining y z = local_congruence_of_intertwining y z' := fun z z' e => by
      have := hy (degree z) (monomial z 1 - monomial z' 1) ((isHomogeneous_monomial _ rfl).sub (isHomogeneous_monomial _
        (Nat.eq_of_mul_eq_mul_right is_compatible_lie_extension (by rw [← degree_linear_combination dg, ← degree_linear_combination dg, e])))) fun T _ => by
          rw [map_sub, eval_monomial_eq_coeff_mul, eval_monomial_eq_coeff_mul, linear_combination_congruence, linear_combination_congruence, e, sub_self]
      rwa [map_sub, eval_monomial_eq_coeff_mul, eval_monomial_eq_coeff_mul, one_mul, one_mul, sub_eq_zero] at this
    obtain ⟨w, hw, weighted_idempotent_presentation⟩ := exists_log_in_span (Set.range fun o i => (norm_sq_mul_pow_le_sum_of_squares (α i) o : ℚ)) (fun i => y (matrix_family_bilinear_form c i))
      (fun i => hc _ fun x _ h => hp c i ▸ mul_vec_antilinear_ne_zero h _) fun p q h => by
        have := log_deriv_sum_eq_zero_of_prod_eq_one (∑ i, Finsupp.single (matrix_family_bilinear_form c i) (p i)) (∑ i, Finsupp.single (matrix_family_bilinear_form c i) (q i)) (by
          simp only [map_sum, Finsupp.linearCombination_single, hp, ← map_nsmul (det_rename_update_eq_update_row c)]
          rw [← map_sum, ← map_sum]
          refine congrArg _ (funext fun o => ?_)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact_mod_cast h (fun i => (norm_sq_mul_pow_le_sum_of_squares (α i) o : ℚ)) ⟨o, rfl⟩)
        simpa only [local_character_sum, monomial_single_eq_pow] using this
    rw [← Set.range_comp, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨τ, rfl⟩ := hw
    have frame_residual : y (i₀ c) ≠ 0 := hc _ fun x _ h => h₀ c ▸ mul_vec_antilinear_ne_zero h _
    have mixed_anticommutator_eq_scaled_delta : ∀ k, (∀ x : is_admissible_complex_matrix g r M → ℂ, (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → x k ≠ 0) →
        ex (τ k.1) * y (ι c k) ≠ 0 := fun k h => mul_ne_zero (ex_pow_succ_ne_zero _) (hc _ fun x a a' => by
      rw [hι, monomial_eval_add, monomial_single_eq_pow, pow_one]; exact mul_ne_zero (mul_vec_antilinear_ne_zero a' _) (h x a a'))
    obtain ⟨T, hT, par⟩ := im (fun k => ex (τ k.1) * y (ι c k)) ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun u h =>
      mixed_anticommutator_eq_scaled_delta _ fun x a _ => a u h⟩, fun o => ⟨c o, mixed_anticommutator_eq_scaled_delta _ fun x _ a => a o⟩⟩ fun m P hP h => by
        have := hy _ (X (i₀ c) * bind₁ (fun k => C (ex (τ k.1)) * X (ι c k)) P) ((isHomogeneous_X _ _).mul
          (hP.aeval _ fun k => isHomogeneous_C_mul_X _ _)) fun T hT => by
            rw [map_mul, eval_X, eval_bind_2]
            refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun n0 => ?_)
            have : ∀ o, co M T (o, c o) ≠ 0 := fun o z => n0 (by
              change local_congruence_of_intertwining _ _ = 0
              rw [h₀, monomial_eval_eq_prod]
              exact Finset.prod_eq_zero (Finset.mem_univ o) (by rw [z, zero_pow K.succ_ne_zero]))
            obtain ⟨T', hT', s, e⟩ := eval_weighted_homogeneous_scale (M := M) l evr_100 hT fun o => mul_ne_zero (ex_pow_succ_ne_zero (τ o))
              (mul_vec_antilinear_ne_zero this (Function.update (fun _ => K + 1) o K))
            rw [← mul_eq_zero_of_right (s ^ m) (h T' hT'), ← homogeneous_ideal_vanishes_smul hP, ← e]
            congr 2
            funext k
            rw [map_mul, eval_C, eval_X, mul_assoc]
            exact congrArg _ (by change local_congruence_of_intertwining _ _ = _; rw [hι, monomial_eval_add, monomial_single_eq_pow, pow_one])
        rw [map_mul, eval_X, eval_bind_2] at this
        simpa only [map_mul, eval_C, eval_X] using (mul_eq_zero.1 this).resolve_left frame_residual
    refine ⟨T, hT, div_eq_of_homogeneous_elimination_1 (compatible_images_preserve_relation dg par) (polarization_symm ⟨y (i₀ c) ^ N, pow_ne_zero _ frame_residual, funext fun i => ?_⟩)⟩
    have := log_deriv_sum_eq_zero_of_prod_eq_one (Finsupp.single i 1 + Finsupp.single (i₀ c) N) (Finsupp.single (matrix_family_bilinear_form c i) 1 + mapDomain (ι c) (α i)) (by
      simp only [map_add, Finsupp.linearCombination_single, one_smul, hp, ← matrix_lift_compatibility, dg])
    simp only [monomial_eval_add, monomial_single_eq_pow, pow_one, monomial_map_domain] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, this, weighted_idempotent_presentation]
    refine (monomial_mul_1 _ _ _).trans ?_
    rw [monomial_exp_eq_exp_weight, weight_eq_sum_1]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp, Rat.cast_natCast, mul_comm (τ _)]
  · have cr : ∀ β β', monomial_compatibility 𝔲 β β' → local_congruence_of_intertwining (co M T') β * local_congruence_of_intertwining (co M T) β' = local_congruence_of_intertwining (co M T') β' * local_congruence_of_intertwining (co M T) β := fun β β' h => by
      obtain ⟨γ, e, j, j', n0, k⟩ := exists_field_endomorphism_of_stable_prime (gen T' hT') h
      have s : ∀ j : Fin e → Fin n, ∏ i, compare_compatible_matrix_images α (co M T') (j i) = ρ ^ e * ∏ i, compare_compatible_matrix_images α (co M T) (j i) := fun j => by
        simp [hρ, Finset.prod_mul_distrib]
      refine mul_right_cancel₀ n0 ?_
      rw [mul_right_comm, (k _).1, mul_right_comm _ (local_congruence_of_intertwining (co M T) β), (k _).2, s, s, ← (k _).1, ← (k _).2]
      ring
    choose c hc using (b.off T hT).2
    have e1 : ∀ k, co M T' k = co M T' (k.1, c k.1) / co M T (k.1, c k.1) * co M T k := fun k => by
      rw [div_mul_eq_mul_div, eq_div_iff (hc _)]
      simpa using cr (Finsupp.single k 1) (Finsupp.single (k.1, c k.1) 1) (monomial_compatible_of_eq (by simp))
    obtain ⟨w, hw, weighted_idempotent_presentation⟩ := exists_log_in_span (configuration_permutation_subgroup 𝔲) (fun o => co M T' (o, c o) / co M T (o, c o))
      (fun o => let ⟨u, h⟩ := (b.off T' hT').2 o; left_ne_zero_of_mul ((e1 (o, u)).symm.trans_ne h)) fun p q h => by
        simp only [div_pow, Finset.prod_div_distrib, ← monomial_eval_eq_prod]
        rw [div_eq_div_iff (mul_vec_antilinear_ne_zero hc _) (mul_vec_antilinear_ne_zero hc _)]
        exact cr _ _ (exponent_relation_iff.2 fun v wed_100 => by rw [weight_eq_sum_1, weight_eq_sum_1, degree_update_eq, degree_update_eq, h v wed_100])
    obtain ⟨a, S, m, e2⟩ := exists_affine_subspace_representation hw
    obtain ⟨m', spe_100⟩ := idempotent_glue_coefficient l evr_100 hT (symmetric_of_mem_extended_subspace auxiliary_polynomial_substitution_1 m)
    obtain ⟨γ, hγ, e⟩ := b.sep _ m' T' hT' ⟨ex a, ex_pow_succ_ne_zero a, funext fun k => by
      rw [e1, Pi.smul_apply, spe_100, weighted_idempotent_presentation, e2, determinant_product_equations_add, smul_eq_mul, mul_assoc]⟩
    exact ⟨γ, hγ, _, (mem_product_bottom_iff l auxiliary_polynomial_substitution_1 hT).ge ⟨S, m, rfl⟩, e⟩
  · rintro ⟨γ, hγ, T₁, h, rfl⟩
    refine div_eq_of_homogeneous_elimination_1 ?_ (compatible_images_preserve_relation dg (((b.mem γ).1 hγ).2 T₁ h.1))
    obtain ⟨S, m, rfl⟩ := (mem_product_bottom_iff l auxiliary_polynomial_substitution_1 hT).le h
    choose c hc using (b.off T hT).2
    exact ⟨_, ex_pow_succ_ne_zero (sq_box_card_le_pow (α (i₀ c)) S), funext fun i =>
      (local_congruence_twist_eq_phase_mul l evr_100 hT (symmetric_of_mem_extended_subspace auxiliary_polynomial_substitution_1 m) (α i)).trans (by rw [box_card_independent_of_basis (hom i (i₀ c)) m]; rfl)⟩
  · rw [← hα i v h]
    induction α i using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' => rw [Finsupp.mapDomain_add, map_add, map_add, h, h']
    | single k e => simp

end is_admissible_matrix.C
end
end

section
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N
open differentiable_function_integral_estimate (arithmetic_index_condition matrix_bound_induction_step)

theorem number_field_bound_of_modular_estimate {infinite_place_bounds_1 : ℕ} (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (b : ComplexMatrixHypotheses) (go : arithmetic_level_condition infinite_place_bounds_1) (al : indexed_infinite_place_condition infinite_place_bounds_1) :
    archimedean_degree_condition infinite_place_bounds_1 := fun g => arithmetic_index_condition.mono (arithmetic_index_condition.eve_100 (go g) (al g))
    fun M _ ⟨⟨c, 𝒯, hg⟩, ha⟩ r 𝔲 D V hV p hp => by
  have hs := (ha r 𝔲 D).1
  have cl := fun p hp => (hs.sub _ (hs.least p hp).1.1).1.1
  have s1 : ∀ p ∈ theta_coordinate_value_pow_four_transform g r, ∀ p' ∈ theta_coordinate_value_pow_four_transform g r, HomogeneousEliminationData (D.θ p) (D.θ p') → D.map_aeval_eq_zero_of_ker_le p' ⊆ D.map_aeval_eq_zero_of_ker_le p := fun p hp p' hp' e =>
    (hs.least p' hp').2 ⟨(hs.least p hp).1.1, mem_of_closed_of_elimination (cl p hp) (hs.least p hp).1.2 hp' e⟩
  obtain ⟨_, nm⟩ := (b.adm_100 g r M c 𝒯 hg).fin
  have sp : ∀ γ, laurent_series_compatible γ → ∀ p ∈ theta_coordinate_value_pow_four_transform g r, D.map_aeval_eq_zero_of_ker_le (arithmeticAction_1 γ.1 p) = arithmeticAction_1 γ.1 '' D.map_aeval_eq_zero_of_ker_le p := fun γ hγ p hp => by
    rw [dist_le_of_observable_family_close.map_aeval_eq_zero_of_ker_le, ← ((transfer_lie_bounds G l hγ (witt_lift_action_compatible G l hγ 𝔲 hp)).2.2 p hp).2.2.1]
    refine Set.ext fun _ => ⟨?_, ?_⟩
    · rintro ⟨δ, h1, _, ⟨T, h2, rfl⟩, rfl⟩
      have h3 := (nm _ (admissible_inv l hγ)).1 δ h1
      refine ⟨_, ⟨_, h3, T, h2, rfl⟩, ?_⟩
      rw [← matrix_mul_action_eq_comp_apply G l (germ_computable_of_mem l h3) hγ h2.1, ← matrix_mul_action_eq_comp_apply G l hγ (germ_computable_of_mem l h1) h2.1]
      congr 2
      group
    · rintro ⟨_, ⟨δ, h1, T, h2, rfl⟩, rfl⟩
      have h3 := (nm _ hγ).1 δ h1
      refine ⟨_, h3, _, ⟨T, h2, rfl⟩, ?_⟩
      rw [← matrix_mul_action_eq_comp_apply G l (germ_computable_of_mem l h1) hγ h2.1, ← matrix_mul_action_eq_comp_apply G l hγ (germ_computable_of_mem l h3) h2.1, inv_mul_cancel_right]
  refine ⟨fun p' hp' e => (and_iff_left_of_imp fun e' ⟨W, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ => ⟨W, a1, mem_of_closed_of_elimination a1.1 a2 hp (polarization_symm e),
    a3, le_one_sub_inv_mul, e' ▸ iterate_two_pow_le_ack⟩).2 ((s1 p hp p' hp' e).antisymm (s1 p' hp' p hp (polarization_symm e))), fun γ hγ =>
      ⟨(closed_of_laurent_compatible G b hg D hγ hV).1, sp γ hγ p hp, fun ⟨W, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ => ?_⟩⟩
  have hi := admissible_inv l hγ
  obtain ⟨-, evr_100, blm_100⟩ := closed_of_laurent_compatible G b hg D hi a1.1
  refine ⟨_, evr_100 a1, ⟨_, a2, inverse_action_action G l hγ hp⟩, Set.image_subset_iff.2 fun T hT => (a3 hT).elim fun T' h => ?_,
    le_one_sub_inv_mul.trans blm_100.ge, Set.forall_mem_image.2 fun T hT => ?_⟩
  · rw [Set.mem_preimage, ← h.2, inverse_action_action G l hγ (closed_subset hV h.1)]
    exact h.1
  · have h := closed_subset a1.1 hT
    have := iterate_two_pow_le_ack T hT
    rw [sp γ hγ p hp] at this
    rw [sp _ hi T h]
    exact ((closed_of_laurent_compatible G b hg D hi (cl T h)).2.2.trans_le this).trans_eq
      (congrArg₂ _ (closed_of_laurent_compatible G b hg D hγ (cl p hp)).2.2 blm_100.symm)

end is_admissible_matrix
end
end

section
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N
open differentiable_function_integral_estimate (arithmetic_index_condition matrix_bound_induction_step)

theorem metric_bound_of_approximation {infinite_place_bounds_1 : ℕ} (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (k : AdmissibleMatrixHypotheses) (b : ComplexMatrixHypotheses) (a : differential_coordinate_value) (go : arithmetic_level_condition infinite_place_bounds_1)
    (al : indexed_infinite_place_condition infinite_place_bounds_1) (am : number_field_place_bound infinite_place_bounds_1) : theta_locus_of_section_curve_growth infinite_place_bounds_1 := fun g =>
    arithmetic_index_condition.mono (arithmetic_index_condition.eve_100 (arithmetic_index_condition.eve_100 (go g) (al g)) (am g))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, ha⟩, as⟩ r 𝔲 D V Z T₁ hV hT₁ hO int_109 hn hr => by
  obtain ⟨c₀, hc⟩ := ((b.adm_100 g r M c 𝒯 hg).off _ hO.1).2 none
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 (D.eval_ne_zero_iff_eventually hO.1)
  have c1 := differentiable_coordinate_germ b hT₁ M
  obtain ⟨T, hT, e0, h1, h2, h3, h4⟩ := exists_local_witt_lift l hT₁ (P := fun p => (co M p (none, c₀) ≠ 0 ∧ compare_compatible_matrix_images D.α (co M p) i₀ ≠ 0) ∧
    (∀ i, compare_compatible_matrix_images Z.β (co M p) i ≠ 0 ∧ compare_compatible_matrix_images Z.β' (co M p) i ≠ 0) ∧ p ∈ V ∩ Z.Z) (((eventually_ne_of_injective_fderiv c1 hc).and (eventually_ne_of_injective_fderiv (differentiable_germ_monomial_map c1 D.α) hi)).and
      ((eventually_all.2 fun i => (eventually_ne_of_injective_fderiv (differentiable_germ_monomial_map c1 Z.β) (hO.2 i).1).and (eventually_ne_of_injective_fderiv (differentiable_germ_monomial_map c1 Z.β') (hO.2 i).2)).and
        (eventually_of_mem (ball_mem_nhds _ one_pos) int_109))) hn
  obtain ⟨𝔩, a1, a2, a3⟩ := as r T (none, c₀) hT h2 fun t h => (h1 t h).1.1
  rw [e0] at hr ⊢
  have c2 := differentiable_coordinate_germ b hT M
  have curve_point_vanishing_of_fiber_hypotheses : DifferentiablePointGerm fun t => D.θ (T t) := differentiable_germ_monomial_map c2 D.α
  obtain ⟨W, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient⟩ := analytic_coordinate_germ_bound G (θ := D.θ) D.model curve_point_vanishing_of_fiber_hypotheses fun t h => ⟨hT.2 t h, (h1 t h).1.2⟩
  have integer_ring_criterion_of_saturation : DifferentiablePointGerm fun t => F.exists_intermediate_field_with_indep_generators D.θ i₀ (T t) := fun i => (curve_point_vanishing_of_fiber_hypotheses i).fun_div (curve_point_vanishing_of_fiber_hypotheses i₀) fun t h => (h1 t h).1.2
  have curve_point_bound_of_auxiliary_bounds : DifferentiablePointGerm fun t => F.exists_intermediate_field_with_indep_generators (co M) (none, c₀) (T t) := fun i => (c2 i).fun_div (c2 _) fun t h => (h1 t h).1.1
  have h_le_6298 := (G.f.siegel_polynomial_condition_4 _ _ _ _ _ integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds invariant_period_coefficient).2 fun j => exists_polynomial_of_pointwise_algebraicity k integer_ring_criterion_of_saturation (f := fun t => F.exists_intermediate_field_with_indep_generators (co M) (none, c₀) (T t) j)
    (fun _ => curve_point_bound_of_auxiliary_bounds j) fun t ht => algebraic_over_coordinate_ratios (x := D.θ (T t)) (h1 t ht).1.2
      (((b.matrix_admissibility g r M c 𝒯 hg 𝔲 D).2 Z _ ⟨hT.2 t ht, (h1 t ht).2.1⟩).2.2.1 (h1 t ht).2.2.2 _ j)
  have iterate_two_pow_le_ack := a3 (0 + dyadic_quadratic_valuation_bound 𝔩 (T 0)) _ (family_growth_of_difference_mem G (w := fun _ => Empty.elim) (·.elim) hT.1 (fun j => (j 0).elim)
    fun Δ h => difference_mem_degree_cover l h a1 a2) h_le_6298
  have le_one_sub_inv_mul := a3 _ _ (h3 _ (hr 𝔩 a1 (h4 _ _ a1 a2))) h_le_6298
  obtain ⟨𝔥, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := valuation_bound_inf_witt_lift l D.symm a1
  have mixed_sum_le_cube := (ha r 𝔲 D).2 _ _ n1 power_growth_estimate_of_le_pow
  have triple_mul_le_cube := dist_le_of_observable_family_close.finrank_eq_lift_bound l (ha r 𝔲 D) a1.1
  have continuity_condition_9 : D.is_subalgebra_orbit_image _ := ⟨_, _, n1, power_growth_estimate_of_le_pow, rfl⟩
  refine ⟨W, tez_100, twm_100, analytic_tensor_entry V hV fun t h => (h1 t h).2.2.1, by omega, fun τ hτ => (D.support_bound_mono G (((ha r 𝔲 D).1.least τ
    (closed_subset tez_100.1 hτ)).2 ⟨continuity_condition_9, analytic_tensor_entry _ ((ha r 𝔲 D).1.sub _ continuity_condition_9).1.1 (fun t h => mem_orbit_closure_of_mem _ (auxiliary_set_mono polynomial_bound_by_sixth_power _ (a2 t h))) hτ⟩)).trans ?_⟩
  simp only [dist_le_of_observable_family_close.mollify_support_and_fderiv, dist_le_of_observable_family_close.exists_valuation_comparison_family] at mixed_sum_le_cube triple_mul_le_cube ⊢
  omega

end is_admissible_matrix
end
end

section
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N
open differentiable_function_integral_estimate (arithmetic_index_condition matrix_bound_induction_step)

theorem metric_bound_of_period_transform {infinite_place_bounds_1 : ℕ} (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (b : ComplexMatrixHypotheses) (go : arithmetic_level_condition infinite_place_bounds_1) (ju : theta_locus_of_section_curve_growth infinite_place_bounds_1)
    (tendsto_diagonal_of_uniform : archimedean_degree_condition infinite_place_bounds_1) : theta_locus_of_escaping_curve infinite_place_bounds_1 := fun g =>
    arithmetic_index_condition.mono (arithmetic_index_condition.eve_100 (arithmetic_index_condition.eve_100 (go g) (ju g)) (tendsto_diagonal_of_uniform g))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, ju⟩, tendsto_diagonal_of_uniform⟩ r 𝔲 D V T₁ hV hT₁ h1 h2 ⟨t₀, t1, t2⟩ => by
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  have hp := hT₁.2 0 z0
  obtain ⟨⟨_, -, s1⟩, s2⟩ := b.matrix_admissibility g r M c 𝒯 hg 𝔲 D
  obtain ⟨Z, -, int_109⟩ := s1 _ hp
  obtain ⟨mul_vec_eq_zero_of_det_ne_zero, -, -, S, determinant_product_equations_of_pos, det_102⟩ := s2 Z _ int_109
  obtain ⟨T, hT, e0, r1, -, r2, add_le_mul_add_div⟩ := exists_local_witt_lift l hT₁ (P := fun p => p ∈ V ∧ (AnalyticAt ℂ S fun i j => p i j) ∧
    Matrix.of (S p) ∈ extend_matrix_subspace ℂ 𝔲 ∧ p + idempotent_glue_mul g (Matrix.of (S p)) ∈ Z.Z) ((eventually_of_mem (ball_mem_nhds _ one_pos) h1).and
      (eventually_of_block_perturbation hT₁ determinant_product_equations_of_pos det_102)) ⟨t₀, t1, fun e => t2 (by rw [e]; exact mem_analytic_sequence_of_transform _ hp)⟩
  rw [e0] at hp mul_vec_eq_zero_of_det_ne_zero t2 ⊢
  have m := fun T h => ((l.module_condition_1 g r).2.2 T h).2.2.2.2.2 𝔲 D.symm
  obtain ⟨U, log_104⟩ : ∃ U : ℂ → WittCoordinateLift (g + r), ∀ t, U t = T t + idempotent_glue_mul g (Matrix.of (S (T t))) := ⟨_, fun _ => rfl⟩
  have a1 : ∀ t ∈ ball (0 : ℂ) 1, U t ∈ analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) (T t) := fun t h => (m _ (hT.2 t h)).2.2.2.ge ⟨_, (r1 t h).2.2.1, log_104 t⟩
  have a3 := analytic_block_perturbation hT (fun t h => (r1 t h).2.1) log_104
  have le_one_sub_inv_mul := a1 0 z0
  have w := fun T T' h h' => ((l.analytic_continuity_2 g r _ T (m T h).2.1).2.1 T' h').2.1
  have hV' := ((((b.group_admissibility g r M c 𝒯 hg 𝔲 D).2.1 ⊤).2.1 V).1 hV).2
  refine ((tendsto_diagonal_of_uniform r 𝔲 D V hV _ hp).1 _ le_one_sub_inv_mul.1 ((D.sep _ hp _ le_one_sub_inv_mul.1).2 (mem_orbit_closure_of_mem _ le_one_sub_inv_mul))).2 (ju r 𝔲 D V Z U hV
    ⟨a3, fun t h => (a1 t h).1⟩ (mul_vec_eq_zero_of_det_ne_zero le_one_sub_inv_mul) (fun t h => ⟨hV' _ (r1 t h).1 (a1 t h), by rw [log_104]; exact (r1 t h).2.2.2⟩) ?_
      fun 𝔩 evr_100 blm_100 => family_growth_of_difference_mem G hT.1 a3 (r2 _ h2) (U := eval_eq_sum_of_degree_cover (𝔩 ⊓ witt_lie_lift 𝔲 (U 0)) (U 0)) fun Δ h => ?_)
  · by_contra! h
    refine t2 (add_le_mul_add_div _ _ (m _ hp).2.1 (fun t ht => ?_) t₀ t1)
    rw [← w _ _ hp le_one_sub_inv_mul, ← h t ht, w _ _ (hT.2 t ht) (a1 t ht)]
    exact mem_analytic_sequence_of_transform _ (hT.2 t ht)
  rw [((l.analytic_continuity_2 g r _ _ evr_100).2.2.2.1 _ ((m _ le_one_sub_inv_mul.1).1.exists_spanning_field_generators l)).2.2.1]
  exact ⟨difference_mem_degree_cover l h evr_100 blm_100, evaluation_bound_mono le_sup_right _ (evaluation_bound_of_doubled_coordinates l D.symm le_one_sub_inv_mul.1 (difference_mem_of_ball h fun t ht =>
    ⟨_, (r1 t ht).2.2.1, by rw [log_104, add_sub_cancel_left]; rfl⟩))⟩

end is_admissible_matrix
end
end

section
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.K
open Matrix SiegelGeometry
variable {g r M : ℕ}
open differentiable_function_integral_estimate (arithmetic_index_condition matrix_bound_induction_step)

theorem infinite_place_ideal_bound (infinite_place_bounds_1 : ℕ) : matrix_induction_weight_balance infinite_place_bounds_1 := by
  refine fun g M _ r 𝔲 D => ⟨fun T hT k e _ hk h0 h1 => ?_, fun i i' _ => exponent_relation_iff.1 (D.hom i i')⟩
  classical
  let p : is_admissible_complex_matrix g r M →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (e j).toNat
  let n : is_admissible_complex_matrix g r M →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (-e j).toNat
  have d : ∀ j, (p j : ℤ) - n j = e j := fun j => Int.toNat_sub_toNat_neg _
  have l : monomial_compatibility 𝔲 p n := exponent_relation_iff.2 ⟨by
    simp only [← d, Finset.sum_sub_distrib, sub_eq_zero] at h0
    exact_mod_cast h0, fun S hS => by simpa only [← d, Int.cast_sub, Int.cast_natCast] using h1 S hS⟩
  obtain ⟨γ, m, h2, h3⟩ := D.gen T hT {p, n} (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [⟨rfl, fun _ _ => rfl⟩, l, ⟨l.1.symm, fun S hS => (l.2 S hS).symm⟩, ⟨rfl, fun _ _ => rfl⟩])
  obtain ⟨a, ha⟩ := h3 p (by simp)
  obtain ⟨b, hb⟩ := h3 n (by simp)
  have local_congruence_of_intertwining : ∀ (β : is_admissible_complex_matrix g r M →₀ ℕ) (a : Fin m → Fin D.n), β + γ = ∑ l, D.α (a l) →
      (∏ j, is_admissible_matrix.co M T j ^ β j) * ∏ j, is_admissible_matrix.co M T j ^ γ j = ∏ l, D.θ T (a l) := fun β a h => by
    simp only [dist_le_of_observable_family_close.θ, compare_compatible_matrix_images, fun β : is_admissible_complex_matrix g r M →₀ ℕ => Finsupp.prod_fintype β (fun k e => is_admissible_matrix.co M T k ^ e) fun _ => pow_zero _]
    rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_add, Finset.prod_pow_eq_pow_sum, ← Finsupp.add_apply, h, Finsupp.coe_finsetSum, Finset.sum_apply]
  have symmetric_shear_conjugation : ∏ j, is_admissible_matrix.co M T j ^ γ j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => by
    by_cases h : j ∈ γ.support
    · exact pow_ne_zero _ (h2 j h)
    · rw [Finsupp.notMem_support_iff.1 h, pow_zero]; exact one_ne_zero
  have z : ∀ (x : ℂ) (e : ℤ), x ^ e = x ^ e.toNat / x ^ (-e).toNat := fun x e => by
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg e <;> simp
  rw [Finset.prod_congr rfl fun j _ => z _ (e j), Finset.prod_div_distrib, ← mul_div_mul_right _ _ symmetric_shear_conjugation]
  refine (congrArg₂ (· / ·) (local_congruence_of_intertwining p a ha) (local_congruence_of_intertwining n b hb)).symm ▸ ?_
  beta_reduce
  rw [← Finset.prod_div_distrib]
  exact prod_mem fun l _ => hk (a l, b l)

end is_admissible_matrix.galois_equivariant_correspondence_growth.K
end
end

