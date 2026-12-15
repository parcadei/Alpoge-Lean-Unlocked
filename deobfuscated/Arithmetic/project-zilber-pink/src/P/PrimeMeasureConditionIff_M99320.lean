module

public import P.UniformizationPairOfNe_M09649

import P.InvFunApplyProjectiveLift_M19633

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
export _root_.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators (power_series_evaluation_condition)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra
export _root_.Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra (real_place_factor_sum real_place_factor_congr_1 real_place_factor_update)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimePowerFiberScaling
export _root_.Ari_102.PrimeLocalAnalysis.PrimePowerFiberScaling (cone_sum_compatibility)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimePowerFiberScaling
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.supported_on_variables
export _root_.Ari_102.PrimeLocalAnalysis.supported_on_variables (the_104)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.supported_on_variables
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (disjoint_average_norm_dist_bounds valuation_matrix_le_self map_average_bounds)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis _root_.Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {g g' : fib_100 p j} {d : ℕ} {β β' : ℕ →₀ ℝ}
    {u u' : W.M.F}

theorem prime_measure_condition_iff : fiber_weight_condition d g β u ↔ prime_power_level_avoidance p j u ∧
    MetricCone.HomogeneousEliminationData (witt_lift_matrix_condition W (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d))) (finite_coordinate_element W (prime_measure_indices (p ^ (j + 1)) even_embedding d)) u ∧
    ∀ σ, is_admissible_residue_configuration (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ reindexed_weighted_element W scale_embedding g β) = u ⊞₂ reindexed_weighted_element
        W scale_embedding g β := by
  have hFE : (FilteredNilpotentGenerators.extract_weighted_indices (prime_measure_indices (p ^ (j + 1)) even_embedding d)).top W = witt_lift_matrix_condition W (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d)) := by
    rw [FilteredNilpotentGenerators.residue_reindex_of_coordinate_agreement]; exact one_smul _ _
  unfold fiber_weight_condition
  rw [hFE, (finite_coordinate_compatible_pair _).weighted_condition_iff_elimination]
  simp only [admissible_residue_configuration_iff]

theorem exists_common_variable_support {τ : Type} {s : Finset τ} {z : τ → W.M.F} (h : ∀ i ∈ s, prime_power_level_avoidance p j (z i)) :
    ∃ I, (∀ i ∈ s, supported_on_variables I (z i)) ∧ ∀ l, sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (scale_embedding l) ∉ I := by
  classical
  choose! I hI hO using h
  refine ⟨s.biUnion I, fun i hi => (hI i hi).mono (Finset.subset_biUnion_of_mem I hi),
      fun l hl => ?_⟩
  obtain ⟨i, hi, hl⟩ := Finset.mem_biUnion.1 hl
  exact hO i hi l hl

omit [Fact p.Prime] in
theorem eventually_generated_and_support (g : fib_100 p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, finitary_linear_group.GeneratedFunctionAlgebra g d ∧ β.support ⊆ Finset.range d := by
  refine (finitary_linear_group.eventually_finitary_condition g).and ((eventually_ge_atTop (β.support.sup id + 1)).mono ?_)
  intro d hd l hl
  exact Finset.mem_range.2 (lt_of_le_of_lt (Finset.le_sup (f := id) hl) (Nat.lt_of_succ_le hd))

private theorem even_embedding_not_mem_prime_indices (q d l : ℕ) : sum_sq_norm_inner_matrix_mul_vec_eq q (even_embedding l) ∉ prime_measure_indices q scale_embedding d := fun hl => by
  obtain ⟨l', -, e⟩ := mem_index_set_iff.1 hl
  exact even_embedding_ne_scale_embedding l l' (factorial_exp_bound_inj.1 e).symm

theorem fiber_weight_condition_mul (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) (hβ : β.support ⊆ Finset.range d) (hg' : finitary_linear_group.GeneratedFunctionAlgebra g' d)
    (hu : fiber_weight_condition d g β u) :
    fiber_weight_condition d (g' * g) β (lie_representation_of_adjoint_generation _ even_embedding g' • u) := by
  have definable_formula_exists_arrays := effective_bound_of_prime_power_window p j
  obtain ⟨⟨I, hI, hO⟩, hp, hs⟩ := prime_measure_condition_iff.1 hu
  have bounded_relation_complexity_of_section_coordinate := renaming_of_generated_algebra even_embedding definable_formula_exists_arrays hg'
  have h_loc_11319 : lie_representation_of_adjoint_generation (p ^ (j + 1)) scale_embedding g' • u = u := fiber_action_fixes hI hO g'
  have weighted_trace_comparison : lie_representation_of_adjoint_generation (p ^ (j + 1)) even_embedding g' • reindexed_weighted_element W scale_embedding (g' * g) β = reindexed_weighted_element W scale_embedding (g' * g) β := by
    rw [← group_action_on_reindexed_element]
    exact fiber_action_fixes ((reindexed_weighted_variables hg hβ).renaming (renaming_of_generated_algebra scale_embedding definable_formula_exists_arrays hg'))
        (even_embedding_not_mem_prime_indices _ d) g'
  have key : lie_representation_of_adjoint_generation (p ^ (j + 1)) even_embedding g' • u ⊞₂ reindexed_weighted_element W scale_embedding (g' * g) β =
      (lie_representation_of_adjoint_generation (p ^ (j + 1)) even_embedding g' * lie_representation_of_adjoint_generation (p ^ (j + 1)) scale_embedding g') • (u ⊞₂ reindexed_weighted_element W scale_embedding g β) := by
    rw [mul_smul, smul_box_add (lie_representation_of_adjoint_generation (p ^ (j + 1)) scale_embedding g'), h_loc_11319, group_action_on_reindexed_element, smul_box_add, weighted_trace_comparison]
  obtain ⟨e1, e2⟩ := finite_coordinate_fixed (W := W) bounded_relation_complexity_of_section_coordinate
  refine prime_measure_condition_iff.2 ⟨⟨I ∪ prime_measure_indices (p ^ (j + 1)) even_embedding d,
    (hI.mono Finset.subset_union_left).renaming (bounded_relation_complexity_of_section_coordinate.mono Finset.subset_union_right),
    fun l hl => (Finset.mem_union.1 hl).elim (hO l) (factorial_exp_not_mem_even_indices d l)⟩, ?_, fun σ hσ => ?_⟩
  · show matrix_family_bilinear_form _ _ + matrix_family_bilinear_form _ _ = 0
    rw [← e1, ← e2, bilinear_form_smul_invariant_1, bilinear_form_smul_invariant_1]
    exact hp
  · rw [key, ← mul_smul, is_admissible_residue_configuration.commute_local_parameter_pow definable_formula_exists_arrays hσ hg', mul_smul, hs σ hσ]

variable [W.IsDense]

theorem mem_reindexed_fiber_of_prime_condition (h : prime_power_level_avoidance p j u) (g : fib_100 p j) : u ∈ reindexed_fiber_set W scale_embedding g := by
  obtain ⟨I, hI, hO⟩ := h
  exact mem_reindexed_fiber_of_avoidance hI hO g

theorem projection_of_disjoint_support {I J : Finset prime_measure_index} (h : supported_on_variables I u) (hd : Disjoint J I) :
    MetricCone.HomogeneousEliminationData (witt_lift_matrix_condition W (fin_110 J)) (finite_coordinate_element W J) u := by
  have the_104 : Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition W (fin_110 J)) (finite_coordinate_element W J) u := fun t => filtration_pair_compatible_of_finite (supported_on_variables.exists_common_exceptional_integer h hd t)
  exact (finite_coordinate_compatible_pair J).weighted_condition_iff_elimination.1 the_104

theorem fiber_weight_of_supported (h : supported_on_variables (prime_measure_indices (p ^ (j + 1)) even_embedding d) u)
    (fix : ∀ σ, is_admissible_residue_configuration (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ reindexed_weighted_element W scale_embedding g β) = u ⊞₂
        reindexed_weighted_element W scale_embedding g β) :
    fiber_weight_condition d g β u :=
  ⟨⟨_, h, fun l => factorial_exp_not_mem_even_indices d l⟩, supported_on_variables.the_104 h, fun σ hσ => fix σ (admissible_residue_configuration_iff.1 hσ)⟩

theorem pairing_le_total_weight_mul {x : ReductionCompatible W (j + 1)} {m : ℝ} (hx : ControlledMovingFrame x m) (hg : finitary_linear_group.GeneratedFunctionAlgebra g d)
    (hβ : β.support ⊆ Finset.range d) (hu : fiber_weight_condition d g β u) :
    matrix_family_bilinear_form (V even_embedding x 1 (Finset.range d)) u ≤ (β.sum fun _ b => b) * m := by
  obtain ⟨⟨I, h_loc_15040, h_arg_187⟩, h_arg_2356, h_loc_20222⟩ := prime_measure_condition_iff.1 hu
  have hq := effective_bound_of_prime_power_window p j
  have : NeZero (p ^ (j + 1)) := ⟨by omega⟩
  obtain ⟨σ, hσ⟩ := exists_admissible_residue_config hq (Finset.range d)
  set T := reindexed_weighted_element W scale_embedding g β with h_arg_14208
  set VojtaEffective_1 := ResidueLinearAlgebra.V even_embedding x 1 (Finset.range d)
  set h_loc_3230 := ResidueLinearAlgebra.V scale_embedding x 1 (Finset.range d)
  set MatrixExpression := witt_lift_matrix_condition W (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d))
  have h_loc_8599 : MetricCone.box MatrixExpression (finite_coordinate_element W (prime_measure_indices (p ^ (j + 1)) even_embedding d)) = 0 := finite_coordinate_compatible_pair _
  have hdisj : Disjoint (prime_measure_indices (p ^ (j + 1)) even_embedding d) (prime_measure_indices (p ^ (j + 1)) scale_embedding d) := disjoint_prime_measure_indices d d
  have h1 : finitary_linear_group.GeneratedFunctionAlgebra (1 : fib_100 p j) d := ⟨fun _ _ => rfl, fun l hl =>
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hl))⟩
  have h_loc_15241 : supported_on_variables (prime_measure_indices (p ^ (j + 1)) even_embedding d) VojtaEffective_1 := depends_on_prime_indices hx.equivariant_filtration_assignment_of_approx.eqv h1
  have h_loc_15536 : supported_on_variables (prime_measure_indices (p ^ (j + 1)) scale_embedding d) h_loc_3230 := depends_on_prime_indices hx.equivariant_filtration_assignment_of_approx.eqv h1
  have hT : supported_on_variables (prime_measure_indices (p ^ (j + 1)) scale_embedding d) T := reindexed_weighted_variables hg hβ
  have h_loc_20066 := h_arg_2356.box h_loc_8599 (projection_of_disjoint_support hT hdisj)
  have s1 : MetricCone.matrix_family_bilinear_form VojtaEffective_1 u ≤ MetricCone.matrix_family_bilinear_form VojtaEffective_1 (MetricCone.box u T) := by
    have := MetricCone.pairing_box_add_of_opposite VojtaEffective_1 u T
    linarith [bilinear_eq_zero_of_disjoint_support hdisj (filtration_mem_polar hx.equivariant_filtration_assignment_of_approx) h_loc_15241 hT]
  have s2 : MetricCone.matrix_family_bilinear_form VojtaEffective_1 (MetricCone.box u T) = MetricCone.matrix_family_bilinear_form (σ • VojtaEffective_1) (MetricCone.box u T) := by
    rw [← bilinear_form_smul_invariant_1 σ VojtaEffective_1 (MetricCone.box u T), h_loc_20222 σ hσ]
  have mul_vec_eq_zero_of_det_ne_zero : MetricCone.matrix_family_bilinear_form (MetricCone.box u T) (σ • VojtaEffective_1) + MetricCone.matrix_family_bilinear_form (MetricCone.box u T) MatrixExpression ≤
      MetricCone.matrix_family_bilinear_form (MetricCone.box u T) (MetricCone.box h_loc_3230 MatrixExpression) := by
    rw [← moving_frame_sum_eq hx hσ]; exact MetricCone.pairing_box_add_of_opposite _ _ _
  have determinant_product_equations_of_pos : MetricCone.matrix_family_bilinear_form (MetricCone.box u T) (MetricCone.box h_loc_3230 MatrixExpression) =
      MetricCone.matrix_family_bilinear_form (MetricCone.box u T) h_loc_3230 + MetricCone.matrix_family_bilinear_form (MetricCone.box u T) MatrixExpression :=
    MetricCone.HomogeneousEliminationData.pairing_box_add_of_opposite h_loc_8599 (projection_of_disjoint_support h_loc_15536 hdisj) h_loc_20066
  have h_loc_21977 : h_loc_3230 = ResidueLinearAlgebra.V scale_embedding x g (Finset.range d) := generated_space_eq hx hg
  have height_bound_scaled_monomial : MetricCone.box T (reindexed_weighted_element W scale_embedding g (-β)) = 0 := by
    rw [h_arg_14208, ← reindexed_weighted_element_additive, add_neg_cancel, reindexed_weight_zero]
  have h_mem_14 : ∀ z ∈ ResidueLinearAlgebra.reindexed_fiber_set W scale_embedding g, MetricCone.HomogeneousEliminationData T (reindexed_weighted_element W scale_embedding g (-β)) z := fun z hz => by
    unfold MetricCone.HomogeneousEliminationData
    rw [(prime_power_scaling_reindex scale_embedding g β).independent_sum_matrix_estimate z hz, (prime_power_scaling_reindex scale_embedding g (-β)).independent_sum_matrix_estimate z hz]
    simp [Finsupp.sum, Finsupp.support_neg, Finset.sum_neg_distrib]
  have det_102 : MetricCone.matrix_family_bilinear_form h_loc_3230 (MetricCone.box u T) = MetricCone.matrix_family_bilinear_form h_loc_3230 u + MetricCone.matrix_family_bilinear_form h_loc_3230 T :=
    MetricCone.HomogeneousEliminationData.pairing_box_add_of_opposite height_bound_scaled_monomial (h_mem_14 u (mem_reindexed_fiber_of_avoidance h_loc_15040 h_arg_187 g)) (h_mem_14 h_loc_3230 (h_loc_21977 ▸ mem_reindexed_fiber hx.equivariant_filtration_assignment_of_approx.eqv))
  have dominates_ackermann_of_graded_generators : MetricCone.matrix_family_bilinear_form h_loc_3230 u = 0 := bilinear_eq_zero_of_disjoint_support (disjoint_of_disjoint_embedding_ranges h_arg_187 d).symm (filtration_mem_polar hx.equivariant_filtration_assignment_of_approx) h_loc_15536 h_loc_15040
  have inv_seven_mem_valuation_subring : MetricCone.matrix_family_bilinear_form h_loc_3230 T = (β.sum fun _ b => b) * m := by rw [h_loc_21977]; exact weighted_pairing_eq_total_mul hx hβ
  rw [MetricCone.matrix_family_pairing_comm (MetricCone.box u T) h_loc_3230] at determinant_product_equations_of_pos
  rw [MetricCone.matrix_family_pairing_comm (MetricCone.box u T) (σ • VojtaEffective_1)] at mul_vec_eq_zero_of_det_ne_zero
  linarith

theorem compare_generated_weighted_elements (hu : fiber_weight_condition d g β u) (hu' : fiber_weight_condition d g β' u') : fiber_weight_condition d g (β + β') (u ⊞₂ u') := by
  have det_is_unit_1 := mem_reindexed_fiber_of_prime_condition hu.1 g
  have h_loc_16181 := mem_reindexed_fiber_of_prime_condition hu'.1 g
  obtain ⟨⟨I, hI, hO⟩, hp, hs⟩ := prime_measure_condition_iff.1 hu
  obtain ⟨⟨I', hI', h_loc_12522⟩, hp', hs'⟩ := prime_measure_condition_iff.1 hu'
  refine prime_measure_condition_iff.2 ⟨⟨I ∪ I', (supported_box_cone_and_closed _).1.box _ (hI.mono Finset.subset_union_left) _
    (hI'.mono Finset.subset_union_right), fun l hl => (Finset.mem_union.1 hl).elim (hO l) (h_loc_12522 l)⟩,
    hp.box (finite_coordinate_compatible_pair _) hp', fun σ hσ => ?_⟩
  rw [reindexed_weighted_element_additive, ← PrimePowerFiberScaling.cone_sum_compatibility box_cone_of_prime_family (prime_power_scaling_reindex scale_embedding g β) (prime_power_scaling_reindex scale_embedding g β') det_is_unit_1 h_loc_16181,
    smul_box_add, hs σ hσ, hs' σ hσ]

theorem fiber_weight_condition_smul (hu : fiber_weight_condition d g β u) (c : ℝ≥0) : fiber_weight_condition d g ((c : ℝ) • β) (c • u) := by
  obtain ⟨⟨I, hI, hO⟩, hp, hs⟩ := prime_measure_condition_iff.1 hu
  refine prime_measure_condition_iff.2 ⟨⟨I, fun σ I' hσ hd => by rw [smul_comm, hI σ I' hσ hd], hO⟩, hp.smul c,
      fun σ hσ => ?_⟩
  rw [specialization_scale, ← smul_metric_cone_box, smul_comm, hs σ hσ]

private theorem uniform_weights_spec (N : ℕ) :
    (∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ (fun _ => 1 / (N + 1 : ℝ)) i) ∧
    ∑ i ∈ Finset.range (N + 1), (fun _ => 1 / (N + 1 : ℝ)) i = 1 :=
  ⟨fun _ _ => by positivity, by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp⟩

omit [W.IsDense] in
private theorem complex_differential_decomposition {u v : ℕ → W.M.F} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : disjoint_average_norm_dist_bounds u N = disjoint_average_norm_dist_bounds v N :=
  dist_le_zero.1 <|
    (Had_100.dist_weighted_barycenter_le _ _ u (uniform_weights_spec N).1 (uniform_weights_spec N).2 v).trans_eq <|
    Finset.sum_eq_zero fun i hi => by
      rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), dist_self, mul_zero]

theorem fiber_weight_condition_average {z : ℕ → W.M.F} {N : ℕ} (off : ∀ i, prime_power_level_avoidance p j (z i))
    (hz : ∀ i ≤ N, fiber_weight_condition d g β (z i)) :
    fiber_weight_condition d g β (disjoint_average_norm_dist_bounds z N) := by
  obtain ⟨I, hI, hO⟩ := exists_common_variable_support (s := Finset.range (N + 1)) fun i _ => off i
  obtain ⟨h0, h1⟩ := uniform_weights_spec N
  refine prime_measure_condition_iff.2 ⟨⟨I, weighted_barycenter_mem _ _ _ h0 h1 ((supported_box_cone_and_closed I).1.clo_100 (supported_box_cone_and_closed I).2) hI, hO⟩,
    weighted_barycenter_mem _ _ _ h0 h1 (nonempty_closed_convex_elimination_locus (finite_coordinate_compatible_pair (W := W) _)) fun i hi =>
      (prime_measure_condition_iff.1 (hz i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))).2.1, fun σ hσ => ?_⟩
  rw [(prime_power_scaling_reindex scale_embedding g β).average_translate (fun i => mem_reindexed_fiber_of_prime_condition (off i) g),
    map_average_bounds (f := (σ • ·)) (K := {y | MetricCone.HomogeneousEliminationData 0 0 y}) (nonempty_closed_convex_elimination_locus (box_zero_eq_top 0))
      (fun x _ y _ => dist_smul σ x y) (fun _ => by simp [MetricCone.HomogeneousEliminationData]) N]
  exact complex_differential_decomposition fun i hi => (prime_measure_condition_iff.1 (hz i hi)).2.2 σ hσ

theorem fiber_generator_pairing_bound {τ : Type} (ι : ℕ ↪ ℕ) (g : fib_100 p j) (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    PrimePowerFiberScaling (reindexed_fiber_set W ι g) (reindexed_weighted_element W ι g (∑ v ∈ C, β v))
      fun z => ∑ v ∈ C, (β v).sum fun l b => b * matrix_family_bilinear_form z ((fiber_nilpotent_generators_1 ι g l).top W) :=
  (prime_power_scaling_reindex ι g _).congr fun _ _ =>
    (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)).symm

theorem fiber_weight_condition_sum {C : Finset (OnePoint (ZMod p))} {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F}
    (hz : ∀ v ∈ C, fiber_weight_condition d g (β v) (z v)) (s) : fiber_weight_condition d g (∑ v ∈ C, β v) (real_place_factor p C z s) := by
  obtain ⟨I, hI, hO⟩ := exists_common_variable_support fun v wed_100 => (hz v wed_100).1
  have norm_kronecker_eq_mul := real_place_factor_sum (s := s) box_cone_of_prime_family (fun v wed_100 => mem_reindexed_fiber_of_prime_condition (hz v wed_100).1 g)
    (fun v => prime_power_scaling_reindex scale_embedding g (β v)) (fiber_generator_pairing_bound scale_embedding g C β)
  refine prime_measure_condition_iff.2 ⟨⟨I, fun σ I' hσ hd => ?_, hO⟩,
    (real_place_factor_update (finite_coordinate_compatible_pair _) fun v wed_100 => (prime_measure_condition_iff.1 (hz v wed_100)).2.1).1, fun σ hσ => ?_⟩
  · rw [smul_real_place_factor]; exact real_place_factor_congr_1 fun v wed_100 => hI v wed_100 σ I' hσ hd
  · rw [← norm_kronecker_eq_mul, smul_real_place_factor]
    exact real_place_factor_congr_1 fun v wed_100 => (prime_measure_condition_iff.1 (hz v wed_100)).2.2 σ hσ

theorem fibre_weight_zero_of_prime_level (h : prime_level_condition_1 p j u) : fiber_weight_condition d g 0 u := by
  obtain ⟨I, hI, hO⟩ := h
  refine prime_measure_condition_iff.2 ⟨⟨I, hI, fun l => hO _⟩, projection_of_disjoint_support hI (disjoint_of_disjoint_embedding_ranges (fun l => hO _) d).symm,
      fun σ hσ => ?_⟩
  rw [reindexed_weight_zero, box_zero_eq_top]
  refine hI σ _ hσ.1 (Finset.disjoint_left.2 fun n hn hb => ?_)
  obtain ⟨l, -, e | e⟩ := mem_paired_span_iff.1 hb <;> exact hO _ (e ▸ hn)

private theorem orbit_sum_embedding_comparison (g : fib_100 p j) (i : ℕ) : siegel_uniformization_1 (exi_114 (exists_homogeneous_of_bounded_polynomial even_embedding g i) (exists_homogeneous_of_bounded_polynomial scale_embedding g i)) := by
  have definable_formula_exists_arrays := effective_bound_of_prime_power_window p j
  obtain ⟨d, hg, hi⟩ := ((finitary_linear_group.eventually_finitary_condition g).and (eventually_gt_atTop i)).exists
  have hs : (exists_fraction_of_adjoin_eq g i).support ⊆ Finset.range d := hg.2 i hi
  let e : Fin 2 ↪ ℕ := ⟨![even_embedding i, scale_embedding i], fun a b hab => by
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd hab (even_embedding_ne_scale_embedding i i) | exact absurd hab.symm (even_embedding_ne_scale_embedding i i)⟩
  have U : siegel_uniformization_1 (exi_114 (exists_geometric_bound_of_generators (p ^ (j + 1)) (even_embedding i)) (exists_geometric_bound_of_generators (p ^ (j + 1)) (scale_embedding i))) :=
    uniformization_pair_of_ne (E := fun α => exists_geometric_bound_of_generators (p ^ (j + 1)) (e α)) (uniformization_row_sum definable_formula_exists_arrays e)
      (a := 0) (b := 1) (by decide)
  have key : exi_114 (exists_homogeneous_of_bounded_polynomial even_embedding g i) (exists_homogeneous_of_bounded_polynomial scale_embedding g i) = prime_power_lift_condition_reindex (lie_representation_of_adjoint_generation (p ^ (j + 1)) even_embedding g * lie_representation_of_adjoint_generation (p ^ (j + 1)) scale_embedding g)
      (exi_114 (exists_geometric_bound_of_generators (p ^ (j + 1)) (even_embedding i)) (exists_geometric_bound_of_generators (p ^ (j + 1)) (scale_embedding i))) := by
    rw [reindex_mul]
    show exi_114 _ _ = exi_114 (prime_power_lift_condition_reindex _ (prime_power_lift_condition_reindex _ (exists_geometric_bound_of_generators (p ^ (j + 1)) (even_embedding i))))
        (prime_power_lift_condition_reindex _ (prime_power_lift_condition_reindex _ (exists_geometric_bound_of_generators (p ^ (j + 1)) (scale_embedding i))))
    rw [generator_bound_rename (renaming_of_generated_algebra scale_embedding definable_formula_exists_arrays hg) (even_embedding_not_mem_prime_indices _ d i), reindex_embedded_generator
        definable_formula_exists_arrays, reindex_embedded_generator definable_formula_exists_arrays,
      Renaming.reindex_eq_self_of_depends_on (renaming_of_generated_algebra even_embedding definable_formula_exists_arrays hg) (disjoint_prime_measure_indices d d) (depends_on_of_support_subset_range scale_embedding hs)]
  rw [key]
  exact siegel_uniformization_1.prime_power_lift_condition_reindex U _

theorem coordinate_form_eq_pairing (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {i : ℕ} (hi : i < d) {x : ReductionCompatible W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • witt_lift_matrix_condition W E) : fiber_weight_condition d g (Finsupp.single i ϱ) (x (exists_homogeneous_of_bounded_polynomial even_embedding g i)) := by
  have hs : (exists_fraction_of_adjoin_eq g i).support ⊆ Finset.range d := hg.2 i hi
  have h_loc_24651 := uniformization_of_reindexed_orbit even_embedding g i
  refine fiber_weight_of_supported (bou_100.supported_on_of_depends_on (fun σ hσ => by rw [hx σ _ h_loc_24651, hσ]) (depends_on_of_support_subset_range even_embedding hs))
      fun σ hσ => ?_
  rw [valuation_matrix_smul_2, smul_box_add, hx σ _ h_loc_24651, smul_comm, smul_local_observable σ (uniformization_of_reindexed_orbit scale_embedding g i).1,
      is_admissible_residue_configuration.gram_form_decomposition hσ hs,
    is_admissible_residue_configuration.scale_gram_form_invariant hσ hs]
  exact hle _ _ (orbit_sum_embedding_comparison g i)

private theorem weighted_sum_embedding_comparison {g : fib_100 p j} {d : ℕ} (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) (γ : ℕ → ℝ≥0)
    (s : Finset ℕ)
    (hs : s ⊆ Finset.range d) :
    fiber_weight_condition d g (∑ l ∈ s, Finsupp.single l (γ l : ℝ))
        (reindexed_weighted_element W even_embedding g (∑ l ∈ s, Finsupp.single l (γ l : ℝ))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, reindexed_weight_zero]
    exact fibre_weight_zero_of_prime_level ⟨∅, fun σ _ _ _ => pri_109 σ, fun _ => Finset.notMem_empty _⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, reindexed_weighted_element_additive]
    refine compare_generated_weighted_elements ?_ (ih ((Finset.subset_insert a s).trans hs))
    have one := coordinate_form_eq_pairing hg (Finset.mem_range.1 (hs (Finset.mem_insert_self a s))) (x := witt_lift_matrix_condition W)
      (valuation_assignment_equivariant (W := W)) (ϱ := 1) (by simpa only [one_smul] using valuation_matrix_le_self (W := W))
    have := fiber_weight_condition_smul one (γ a)
    rw [valuation_matrix_smul_2]
    simpa only [Finsupp.smul_single, NNReal.coe_one, smul_eq_mul, mul_one] using this

private theorem finite_coordinate_embedding_comparison {g : fib_100 p j} {d : ℕ} (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) :
    fiber_weight_condition d g (∑ l ∈ Finset.range d, Finsupp.single l (-1 : ℝ))
        (finite_coordinate_element W (prime_measure_indices (p ^ (j + 1)) even_embedding d)) := by
  have hl : supported_on_variables (prime_measure_indices (p ^ (j + 1)) even_embedding d) (finite_coordinate_element W (prime_measure_indices (p ^ (j + 1)) even_embedding d)) := by
    simpa [FilteredNilpotentGenerators.power_series_evaluation_condition, FilteredNilpotentGenerators.extract_weighted_indices, FilteredNilpotentGenerators.exi_106] using
        (FilteredNilpotentGenerators.power_series_evaluation_conditions (W := W) (FilteredNilpotentGenerators.extract_weighted_indices (prime_measure_indices (p ^ (j + 1)) even_embedding d))).2
  refine fiber_weight_of_supported hl fun σ hσ => ?_
  rw [(sum_single_eq_coordinate hg).2, ← finite_coordinate_union (disjoint_prime_measure_indices d d)]
  exact (finite_coordinate_fixed (W := W) (I := prime_measure_indices (p ^ (j + 1)) even_embedding d ∪ prime_measure_indices (p ^ (j + 1)) scale_embedding d) hσ.1).2

theorem fiber_weight_condition_reindex (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) (hβ : β.support ⊆ Finset.range d) : fiber_weight_condition d g β
    (reindexed_weighted_element W even_embedding g β) := by
  classical
  set c : ℝ := ∑ l ∈ Finset.range d, |β l| with hc
  have c0 : 0 ≤ c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have split : β = ∑ l ∈ Finset.range d, Finsupp.single l ((β l + c).toNNReal : ℝ) +
      ((c.toNNReal : ℝ≥0) : ℝ) • ∑ l ∈ Finset.range d, Finsupp.single l (-1 : ℝ) := by
    ext l
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_finsetSum, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range, smul_eq_mul]
    by_cases hl : l < d
    · have : |β l| ≤ c := Finset.single_le_sum (f := fun l => |β l|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hl)
      rw [ite_eq_left hl, ite_eq_left hl, Real.coe_toNNReal _ (by linarith [neg_abs_le (β l)]),
          Real.coe_toNNReal _ c0]
      ring
    · rw [ite_eq_right hl, ite_eq_right hl, mul_zero, add_zero]
      exact Finsupp.notMem_support_iff.1 fun hm => hl (Finset.mem_range.1 (hβ hm))
  rw [split, reindexed_weighted_element_additive, specialization_scale, (sum_single_eq_coordinate hg).2]
  exact compare_generated_weighted_elements (weighted_sum_embedding_comparison hg _ _ subset_rfl) (fiber_weight_condition_smul (finite_coordinate_embedding_comparison hg) _)

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra
