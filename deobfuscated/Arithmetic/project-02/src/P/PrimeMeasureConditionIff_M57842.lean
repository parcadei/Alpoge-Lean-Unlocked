module

public import P.UniformizationPairOfNe_M38963
import P.InvFunApplyProjectiveLift_M19633

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {g g' : fib_100 p j} {d : ℕ} {β β' : ℕ →₀ ℝ} {u u' : W.M.F}

theorem prime_measure_condition_iff : fiber_weight_condition d g β u ↔ prime_power_level_avoidance p j u ∧
    MetricCone.HomogeneousEliminationData (witt_lift_matrix_condition W (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d))) (finite_coordinate_element W (prime_measure_indices (p ^ (j + 1)) even_embedding d)) u ∧
    ∀ σ, is_admissible_residue_configuration (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ reindexed_weighted_element W scale_embedding g β) = u ⊞₂ reindexed_weighted_element W scale_embedding g β := by
  simp only [fiber_weight_condition, admissible_residue_configuration_iff]
  exact and_congr_right fun _ => and_congr_left' ((finite_coordinate_compatible_pair _).filtration_split_iff u)

theorem exists_common_variable_support {τ : Type} {s : Finset τ} {z : τ → W.M.F} (h : ∀ i ∈ s, prime_power_level_avoidance p j (z i)) :
    ∃ I, (∀ i ∈ s, supported_on_variables I (z i)) ∧ ∀ l, sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (scale_embedding l) ∉ I := by
  choose! I on off using h
  exact ⟨s.biUnion I, fun i hi => (on i hi).mono (Finset.subset_biUnion_of_mem I hi),
    fun l hl => let ⟨i, hi, mem⟩ := Finset.mem_biUnion.1 hl; off i hi l mem⟩

omit [Fact p.Prime] in
theorem eventually_generated_and_support (g : fib_100 p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, finitary_linear_group.GeneratedFunctionAlgebra g d ∧ β.support ⊆ Finset.range d :=
  (finitary_linear_group.eventually_finitary_condition g).and ((eventually_gt_atTop (β.support.sup id)).mono fun _ h _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt h))

theorem fiber_weight_condition_mul (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) (hβ : β.support ⊆ Finset.range d) (hg' : finitary_linear_group.GeneratedFunctionAlgebra g' d) (hu : fiber_weight_condition d g β u) :
    fiber_weight_condition d (g' * g) β (lie_representation_of_adjoint_generation _ even_embedding g' • u) := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := prime_measure_condition_iff.1 hu
  have exists_polynomial_lift_with_support := renaming_of_generated_algebra even_embedding (effective_bound_of_prime_power_window p j) hg'
  refine prime_measure_condition_iff.2 ⟨⟨I ∪ prime_measure_indices _ even_embedding d, (on.mono Finset.subset_union_left).renaming
    (exists_polynomial_lift_with_support.mono Finset.subset_union_right), fun l hl => (Finset.mem_union.1 hl).elim (off l) (factorial_exp_not_mem_even_indices d l)⟩, ?_,
    fun σ hσ => ?_⟩
  · rwa [MetricCone.HomogeneousEliminationData, ← bilinear_form_smul_invariant_1 (lie_representation_of_adjoint_generation _ even_embedding g'), ← bilinear_form_smul_invariant_1 (lie_representation_of_adjoint_generation _ even_embedding g') u, (finite_coordinate_fixed exists_polynomial_lift_with_support).1, (finite_coordinate_fixed exists_polynomial_lift_with_support).2] at par
  · have both : lie_representation_of_adjoint_generation _ even_embedding g' • u ⊞₂ reindexed_weighted_element W scale_embedding (g' * g) β =
        (lie_representation_of_adjoint_generation _ even_embedding g' * lie_representation_of_adjoint_generation _ scale_embedding g') • (u ⊞₂ reindexed_weighted_element W scale_embedding g β) := by
      have supp : supported_on_variables (prime_measure_indices (p ^ (j + 1)) scale_embedding d) (reindexed_weighted_element W scale_embedding (g' * g) β) := group_action_on_reindexed_element (W := W) g' ▸
        (reindexed_weighted_variables hg hβ).renaming (renaming_of_generated_algebra scale_embedding (effective_bound_of_prime_power_window p j) hg')
      rw [smul_box_add, mul_smul, mul_smul, fiber_action_fixes on off, group_action_on_reindexed_element, supp _ _ exists_polynomial_lift_with_support (disjoint_prime_measure_indices d d).symm]
    rw [both, ← mul_smul, hσ.commute_local_parameter_pow (effective_bound_of_prime_power_window p j) hg', mul_smul, fix σ hσ]

variable [W.IsDense]
theorem mem_reindexed_fiber_of_prime_condition (h : prime_power_level_avoidance p j u) (g : fib_100 p j) : u ∈ reindexed_fiber_set W scale_embedding g :=
  let ⟨_, on, off⟩ := h
  mem_reindexed_fiber_of_avoidance on off g
theorem projection_of_disjoint_support {I J : Finset prime_measure_index} (h : supported_on_variables I u) (hd : Disjoint J I) :
    MetricCone.HomogeneousEliminationData (witt_lift_matrix_condition W (fin_110 J)) (finite_coordinate_element W J) u :=
  ((finite_coordinate_compatible_pair J).filtration_split_iff u).1 fun t => filtration_pair_compatible_of_finite (h.exists_common_exceptional_integer hd t)
theorem fiber_weight_of_supported (h : supported_on_variables (prime_measure_indices (p ^ (j + 1)) even_embedding d) u)
    (fix : ∀ σ, is_admissible_residue_configuration (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ reindexed_weighted_element W scale_embedding g β) = u ⊞₂ reindexed_weighted_element W scale_embedding g β) :
    fiber_weight_condition d g β u :=
  prime_measure_condition_iff.2 ⟨⟨_, h, factorial_exp_not_mem_even_indices d⟩, ((finite_coordinate_compatible_pair _).filtration_split_iff u).1 h.the_104, fix⟩

theorem pairing_le_total_weight_mul {x : ReductionCompatible W (j + 1)} {m : ℝ} (hx : ControlledMovingFrame x m) (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) (hβ : β.support ⊆ Finset.range d)
    (hu : fiber_weight_condition d g β u) : matrix_family_bilinear_form (V even_embedding x 1 (Finset.range d)) u ≤ (β.sum fun _ b => b) * m := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := prime_measure_condition_iff.1 hu
  obtain ⟨σ, hσ⟩ := exists_admissible_residue_config (effective_bound_of_prime_power_window p j) (Finset.range d)
  have level := prime_power_scaling_reindex (W := W) scale_embedding g β
  have local_derivation_defect_le := mem_reindexed_fiber_of_avoidance on off g
  have h_loc_19461 : supported_on_variables (prime_measure_indices _ even_embedding d) (V even_embedding x 1 (Finset.range d)) := generated_space_eq hx hg ▸ depends_on_prime_indices hx.equivariant_filtration_assignment_of_approx.eqv hg
  have h_loc_25008 : supported_on_variables (prime_measure_indices _ scale_embedding d) (V scale_embedding x g (Finset.range d)) := depends_on_prime_indices hx.equivariant_filtration_assignment_of_approx.eqv hg
  have h_loc_21532 := reindexed_weighted_variables (W := W) (ι := scale_embedding) hg hβ
  have h₁ : matrix_family_bilinear_form (V even_embedding x 1 (Finset.range d)) u = matrix_family_bilinear_form (σ • V even_embedding x 1 (Finset.range d)) (u ⊞₂ reindexed_weighted_element W scale_embedding g β) := by
    rw [← fix σ hσ, bilinear_form_smul_invariant_1, level.pairing_box_add_of_opposite local_derivation_defect_le (mem_reindexed_fiber_of_avoidance h_loc_19461 (factorial_exp_not_mem_even_indices d) g),
      bilinear_eq_zero_of_disjoint_support (disjoint_prime_measure_indices d d) (filtration_mem_polar hx.equivariant_filtration_assignment_of_approx) h_loc_19461 h_loc_21532, add_zero]
  have h₂ := pairing_box_add_of_opposite (u ⊞₂ reindexed_weighted_element W scale_embedding g β) (σ • V even_embedding x 1 (Finset.range d)) (witt_lift_matrix_condition W (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d)))
  rw [moving_frame_sum_eq hx hσ, generated_space_eq (ι := scale_embedding) hx hg, MetricCone.HomogeneousEliminationData.pairing_box_add_of_opposite (finite_coordinate_compatible_pair _) (projection_of_disjoint_support h_loc_25008 (disjoint_prime_measure_indices d d))
    (par.box (finite_coordinate_compatible_pair _) (projection_of_disjoint_support h_loc_21532 (disjoint_prime_measure_indices d d)))] at h₂
  have h₃ : matrix_family_bilinear_form (V scale_embedding x g (Finset.range d)) (u ⊞₂ reindexed_weighted_element W scale_embedding g β) = (β.sum fun _ b => b) * m := by
    rw [level.pairing_box_add_of_opposite local_derivation_defect_le (mem_reindexed_fiber hx.equivariant_filtration_assignment_of_approx.eqv), bilinear_eq_zero_of_disjoint_support (disjoint_of_disjoint_embedding_ranges off d).symm (filtration_mem_polar hx.equivariant_filtration_assignment_of_approx) h_loc_25008 on, zero_add,
      weighted_pairing_eq_total_mul hx hβ]
  rw [h₁, ← h₃, matrix_family_pairing_comm, matrix_family_pairing_comm (V scale_embedding x g _)]
  linarith

theorem compare_generated_weighted_elements (hu : fiber_weight_condition d g β u) (hu' : fiber_weight_condition d g β' u') : fiber_weight_condition d g (β + β') (u ⊞₂ u') := by
  obtain ⟨off, par, fix⟩ := prime_measure_condition_iff.1 hu
  obtain ⟨h_ne_zero_723, par', fix'⟩ := prime_measure_condition_iff.1 hu'
  refine prime_measure_condition_iff.2 ⟨?_, par.box (finite_coordinate_compatible_pair _) par', fun σ hσ => ?_⟩
  · obtain ⟨I, on, hI⟩ := off
    obtain ⟨I', finset_condition_4, hI'⟩ := h_ne_zero_723
    exact ⟨I ∪ I', (supported_box_cone_and_closed _).1.box _ (on.mono Finset.subset_union_left) _ (finset_condition_4.mono Finset.subset_union_right),
      fun l hl => (Finset.mem_union.1 hl).elim (hI l) (hI' l)⟩
  · rw [reindexed_weighted_element_additive, ← (prime_power_scaling_reindex scale_embedding g β).cone_sum_compatibility box_cone_of_prime_family (prime_power_scaling_reindex scale_embedding g β') (mem_reindexed_fiber_of_prime_condition off g)
      (mem_reindexed_fiber_of_prime_condition h_ne_zero_723 g), smul_box_add, fix σ hσ, fix' σ hσ]

theorem fiber_weight_condition_smul (hu : fiber_weight_condition d g β u) (c : ℝ≥0) : fiber_weight_condition d g ((c : ℝ) • β) (c • u) := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := prime_measure_condition_iff.1 hu
  refine prime_measure_condition_iff.2 ⟨⟨I, (supported_box_cone_and_closed I).1.smul c u on, off⟩, par.smul c, fun σ hσ => ?_⟩
  rw [specialization_scale, ← smul_metric_cone_box, smul_comm, fix σ hσ]

theorem fiber_weight_condition_average {z : ℕ → W.M.F} {N : ℕ} (off : ∀ i, prime_power_level_avoidance p j (z i)) (hz : ∀ i ≤ N, fiber_weight_condition d g β (z i)) :
    fiber_weight_condition d g β (disjoint_average_norm_dist_bounds z N) := by
  have mem := fun (z : ℕ → W.M.F) {𝒦} (h : BoxCone 𝒦 ∧ IsClosed 𝒦) => (average_pairing_and_variance z N).2.2.2 𝒦 (h.1.clo_100 h.2)
  obtain ⟨I, on, hI⟩ := exists_common_variable_support (s := Finset.Iic N) fun i _ => off i
  refine prime_measure_condition_iff.2 ⟨⟨I, mem z (supported_box_cone_and_closed I) fun i hi => on i (Finset.mem_Iic.2 hi), hI⟩,
    (average_pairing_and_variance z N).2.2.2 _ (nonempty_closed_convex_elimination_locus (finite_coordinate_compatible_pair _)) fun i hi => (prime_measure_condition_iff.1 (hz i hi)).2.1, fun σ hσ => ?_⟩
  rw [(prime_power_scaling_reindex scale_embedding g β).average_translate fun i => mem_reindexed_fiber_of_prime_condition (off i) g]
  exact mem _ (fixed_points_box_cone_is_closed {σ}) (fun i hi _ e => e ▸ (prime_measure_condition_iff.1 (hz i hi)).2.2 σ hσ) σ rfl

theorem fiber_generator_pairing_bound {τ : Type} (ι : ℕ ↪ ℕ) (g : fib_100 p j) (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    PrimePowerFiberScaling (reindexed_fiber_set W ι g) (reindexed_weighted_element W ι g (∑ v ∈ C, β v))
      fun z => ∑ v ∈ C, (β v).sum fun l b => b * matrix_family_bilinear_form z ((fiber_nilpotent_generators_1 ι g l).top W) :=
  (prime_power_scaling_reindex ι g _).congr fun _ _ =>
    (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).symm

theorem fiber_weight_condition_sum {C : Finset (OnePoint (ZMod p))} {β : OnePoint (ZMod p) → ℕ →₀ ℝ} {z : OnePoint (ZMod p) → W.M.F}
    (hz : ∀ v ∈ C, fiber_weight_condition d g (β v) (z v)) (s) : fiber_weight_condition d g (∑ v ∈ C, β v) (real_place_factor p C z s) := by
  obtain ⟨I, on, hI⟩ := exists_common_variable_support fun v wed_100 => (hz v wed_100).1
  refine prime_measure_condition_iff.2 ⟨⟨I, fun a I' ha hd => ?_, hI⟩,
    (real_place_factor_update (finite_coordinate_compatible_pair _) fun v wed_100 => (prime_measure_condition_iff.1 (hz v wed_100)).2.1).1, fun σ hσ => ?_⟩
  · rw [smul_real_place_factor]
    exact real_place_factor_congr_1 fun v wed_100 => on v wed_100 a I' ha hd
  · rw [← real_place_factor_sum box_cone_of_prime_family (fun v wed_100 => mem_reindexed_fiber_of_avoidance (on v wed_100) hI g) (fun v => prime_power_scaling_reindex scale_embedding g (β v))
      (fiber_generator_pairing_bound scale_embedding g C β), smul_real_place_factor]
    exact real_place_factor_congr_1 fun v wed_100 => (prime_measure_condition_iff.1 (hz v wed_100)).2.2 σ hσ

theorem fibre_weight_zero_of_prime_level (h : prime_level_condition_1 p j u) : fiber_weight_condition d g 0 u := by
  obtain ⟨I, on, off⟩ := h
  refine prime_measure_condition_iff.2 ⟨⟨I, on, fun l => off _⟩, projection_of_disjoint_support on (disjoint_of_disjoint_embedding_ranges (fun l => off _) d).symm, fun σ hσ => ?_⟩
  rw [reindexed_weight_zero, box_zero_eq_top]
  refine on σ _ hσ.1 (Finset.disjoint_right.2 fun n hn => ?_)
  obtain ⟨l, -, rfl | rfl⟩ := mem_paired_span_iff.1 hn <;> exact off _

theorem coordinate_form_eq_pairing (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {i : ℕ} (hi : i < d) {x : ReductionCompatible W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • witt_lift_matrix_condition W E) : fiber_weight_condition d g (Finsupp.single i ϱ) (x (exists_homogeneous_of_bounded_polynomial even_embedding g i)) := by
  have h_loc_16188 := depends_on_of_support_subset_range even_embedding (hg.2 i hi)
  have eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 (exi_114 (exists_homogeneous_of_bounded_polynomial even_embedding g i) (exists_homogeneous_of_bounded_polynomial scale_embedding g i)) := uniform_pair_iff.2 ⟨uniformization_of_reindexed_orbit even_embedding g i, uniformization_of_reindexed_orbit scale_embedding g i,
    indep_of_disjoint_supports h_loc_16188 (depends_on_of_support_subset_range scale_embedding (hg.2 i hi)) (disjoint_prime_measure_indices d d)⟩
  refine fiber_weight_of_supported ((hx.exists_base_coordinates_of_galois_stable_line (uniformization_of_reindexed_orbit even_embedding g i)).supported_on_of_depends_on h_loc_16188) fun σ hσ => ?_
  rw [valuation_matrix_smul_2, smul_box_add, hx _ _ (uniformization_of_reindexed_orbit even_embedding g i), smul_comm, smul_local_observable _ (uniformization_of_reindexed_orbit scale_embedding g i).1,
    hσ.gram_form_decomposition (hg.2 i hi), hσ.scale_gram_form_invariant (hg.2 i hi)]
  exact hle _ _ eventually_norm_sub_fderiv_le_second_variable

theorem fiber_weight_condition_reindex (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) (hβ : β.support ⊆ Finset.range d) : fiber_weight_condition d g β (reindexed_weighted_element W even_embedding g β) := by
  have add : ∀ a b, fiber_weight_condition d g a (reindexed_weighted_element W even_embedding g a) → fiber_weight_condition d g b (reindexed_weighted_element W even_embedding g b) →
      fiber_weight_condition d g (a + b) (reindexed_weighted_element W even_embedding g (a + b)) := fun a b ha hb => reindexed_weighted_element_additive (W := W) ▸ compare_generated_weighted_elements ha hb
  have zero : fiber_weight_condition d g 0 (reindexed_weighted_element W even_embedding g 0) :=
    fibre_weight_zero_of_prime_level ⟨∅, fun a _ _ _ => by rw [reindexed_weight_zero, pri_109], fun _ => Finset.notMem_empty _⟩
  have pos : ∀ l < d, ∀ c : ℝ≥0, fiber_weight_condition d g (Finsupp.single l c) (reindexed_weighted_element W even_embedding g (Finsupp.single l c)) := fun l hl c => by
    rw [valuation_matrix_smul_2]
    exact coordinate_form_eq_pairing hg hl (x := fun E => c • witt_lift_matrix_condition W E) (fun a E hE => by rw [smul_comm, smul_local_observable a hE.1]) (valuation_matrix_le_self.smul c)
  have neg : fiber_weight_condition d g (∑ l ∈ Finset.range d, Finsupp.single l (-1))
      (reindexed_weighted_element W even_embedding g (∑ l ∈ Finset.range d, Finsupp.single l (-1))) := by
    rw [(sum_single_eq_coordinate hg).2]
    refine fiber_weight_of_supported (by simpa [FilteredNilpotentGenerators.power_series_evaluation_condition, FilteredNilpotentGenerators.exi_106, FilteredNilpotentGenerators.extract_weighted_indices] using (FilteredNilpotentGenerators.extract_weighted_indices _).power_series_evaluation_conditions.2) fun σ hσ => ?_
    rw [(sum_single_eq_coordinate hg).2, ← finite_coordinate_union (disjoint_prime_measure_indices d d)]
    exact (finite_coordinate_fixed hσ.1).2
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, ∀ l, 0 ≤ β l + c := by
    obtain ⟨c, hc⟩ := β.finite_range.bddBelow
    exact ⟨(-c).toNNReal, fun l => by linarith [hc ⟨l, rfl⟩, Real.le_coe_toNNReal (-c)]⟩
  have split : β = ∑ l ∈ Finset.range d, Finsupp.single l (β l + c) +
      (c : ℝ) • ∑ l ∈ Finset.range d, Finsupp.single l (-1) := by
    ext l
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with hl
    · simp
    · simpa using Finsupp.notMem_support_iff.1 fun h => hl (hβ h)
  rw [split]
  exact add _ _ (Finset.sum_induction _ (fun a => fiber_weight_condition d g a (reindexed_weighted_element W even_embedding g a)) add zero
    fun l hl => pos l (Finset.mem_range.1 hl) ⟨_, hc l⟩) (specialization_scale (W := W) c ▸ fiber_weight_condition_smul neg c)

end Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra
