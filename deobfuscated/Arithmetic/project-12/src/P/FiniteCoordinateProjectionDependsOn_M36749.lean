module

public import P.FieldRangeLeOfRatiosGenerate_M50433

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

namespace PrimeMeasureTheory_1
abbrev embedded_prime_indices (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset prime_measure_index := s.image fun l => sum_sq_norm_inner_matrix_mul_vec_eq q (ι l)
theorem factorial_exp_bound_comp_injective (q : ℕ) (ι : ℕ ↪ ℕ) : Function.Injective fun l => sum_sq_norm_inner_matrix_mul_vec_eq q (ι l) :=
  fun _ _ e => ι.injective (congrArg Prod.snd e)
theorem disjoint_embedded_prime_indices {q : ℕ} {ι : ℕ ↪ ℕ} {s t : Finset ℕ} (h : Disjoint s t) : Disjoint (embedded_prime_indices q ι s) (embedded_prime_indices q ι t) :=
  (Finset.disjoint_image (factorial_exp_bound_comp_injective q ι)).2 h
theorem depends_on_reindexed_support {q : ℕ} (ι : ℕ ↪ ℕ) {a : ℕ →₀ ZMod q} {s : Finset ℕ} (h : a.support ⊆ s) :
    DependsOn (gram_form_eq_quadratic_of_sum q ι a) (embedded_prime_indices q ι s : Set prime_measure_index) := fun ω ω' e =>
  Finsupp.sum_congr fun l hl => by
    rw [exists_geometric_bound_of_generators, exists_geometric_bound_of_generators, e _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h hl)))]
theorem trace_bound_observable_of_projection {Γ : Type} {Z : characteristic_locus → Γ} {I : Finset prime_measure_index} (h : DependsOn Z (I : Set prime_measure_index)) : observable_relation Z (fin_110 I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩
theorem finite_coordinate_projection_depends_on (I : Finset prime_measure_index) : DependsOn (fin_110 I) (I : Set prime_measure_index) := fun _ _ e => funext fun n => e n n.2
theorem top_eq_projection_matrix (I : Finset prime_measure_index) : (FilteredNilpotentGenerators.extract_weighted_indices I).top W = witt_lift_matrix_condition W (fin_110 I) := rfl
theorem extracted_element_eq_coordinate (I : Finset prime_measure_index) : (FilteredNilpotentGenerators.extract_weighted_indices I).exi_106 W = finite_coordinate_element W I := one_smul _ _
theorem evaluation_iff_supported_on_variables {I : Finset prime_measure_index} {y : W.M.F} : (FilteredNilpotentGenerators.extract_weighted_indices I).power_series_evaluation_condition y ↔ supported_on_variables I y := by
  rw [FilteredNilpotentGenerators.power_series_evaluation_condition, FilteredNilpotentGenerators.extract_weighted_indices, inv_one, one_smul]
theorem exists_fixed_coordinate_projection {γ : residue_coordinate_space} {I : Finset prime_measure_index} (h : Renaming γ.1 I) :
    γ • witt_lift_matrix_condition W (fin_110 I) = witt_lift_matrix_condition W (fin_110 I) ∧ γ • finite_coordinate_element W I = finite_coordinate_element W I := by
  refine ⟨?_, (FilteredNilpotentGenerators.counterexample_condition_congr (B := ⟨γ, I⟩) (B' := .extract_weighted_indices I) h.move_prefix_image.2).trans (extracted_element_eq_coordinate I)⟩
  rw [← FilteredNilpotentGenerators.residue_reindex_of_coordinate_agreement ⟨γ, I⟩, FilteredNilpotentGenerators.top, FilteredNilpotentGenerators.exists_complex_lattice_realization, h.move_prefix_image.1]
  rfl

theorem action_on_quadratic_coordinates {x : ReductionCompatible W (j + 1)} (hx : Eqv x) (ι : ℕ ↪ ℕ) (g : fib_100 p j) {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : siegel_uniformization_1 (gram_form_eq_quadratic_of_sum _ ι a)) :
    lie_representation_of_adjoint_generation _ ι g • x (gram_form_eq_quadratic_of_sum _ ι a) = x (gram_form_eq_quadratic_of_sum _ ι (g.1 a)) := by rw [hx _ _ ha, residue_coordinate_equivariance ι (effective_bound_of_prime_power_window p j)]
theorem uniformization_reindexed_fiber (ι : ℕ ↪ ℕ) (g : fib_100 p j) (l : ℕ) : siegel_uniformization_1 (gram_form_eq_quadratic_of_sum _ ι (exists_fraction_of_adjoin_eq g l)) := by
  rw [← residue_coordinate_equivariance ι (effective_bound_of_prime_power_window p j), gram_single_eq]
  exact ((joint_iff_marginals_and_independence.1 (uniformization_row_sum (effective_bound_of_prime_power_window p j) ⟨fun _ : Unit => ι l, fun _ _ _ => rfl⟩)).1 ()).prime_power_lift_condition_reindex _
theorem reindex_gram_form_condition (ι : ℕ ↪ ℕ) (g : fib_100 p j) (l : ℕ) : (fiber_nilpotent_generators_1 ι g l).top W = witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum _ ι (exists_fraction_of_adjoin_eq g l)) := by
  rw [← action_on_quadratic_coordinates valuation_assignment_equivariant ι g (a := lie_preservation_equations l) (uniformization_reindexed_fiber ι 1 l), gram_single_eq, ← (factorial_exp_bound_spec (effective_bound_of_prime_power_window p j) (ι l)).top,
    ← (FilteredNilpotentGenerators.moved_locus_eq_smul _ _).1, FilteredNilpotentGenerators.move, FilteredNilpotentGenerators.extract_weighted_indices, mul_one, fiber_nilpotent_generators_1]
theorem finite_projection_matrix_condition (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) :
    witt_lift_matrix_condition W (fin_110 (embedded_prime_indices q ι s)) = prime_power_fiber_scaling_finset_sum s fun l => witt_lift_matrix_condition W (fin_110 {sum_sq_norm_inner_matrix_mul_vec_eq q (ι l)}) := by
  have list : ∀ t : List ℕ, t.Nodup →
      witt_lift_matrix_condition W (fin_110 (embedded_prime_indices q ι t.toFinset)) = (t.map fun l => witt_lift_matrix_condition W (fin_110 {sum_sq_norm_inner_matrix_mul_vec_eq q (ι l)})).foldr (· ⊞₂ ·) 0 := fun t ht => by
    induction t with
    | nil => exact (valuation_matrix_eq_of_same_fibers (fun _ _ _ => funext fun n => absurd n.2 (by simp)) fun _ _ _ => rfl).trans (valuation_matrix_const ())
    | cons a t ih =>
      obtain ⟨ha, ht⟩ := List.nodup_cons.1 ht
      rw [List.toFinset_cons, Finset.insert_eq, embedded_prime_indices, Finset.image_union, valuation_projection_union (disjoint_embedded_prime_indices (by simpa using ha)),
        ih ht, embedded_prime_indices, Finset.image_singleton]
      rfl
  have := list _ s.nodup_toList
  rwa [Finset.toList_toFinset] at this
theorem gram_valuation_matrix_condition (ι : ℕ ↪ ℕ) (g : fib_100 p j) (s : Finset ℕ) :
    lie_representation_of_adjoint_generation _ ι g • witt_lift_matrix_condition W (fin_110 (embedded_prime_indices (p ^ (j + 1)) ι s)) = prime_power_fiber_scaling_finset_sum s fun l => witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum _ ι (exists_fraction_of_adjoin_eq g l)) := by
  rw [finite_projection_matrix_condition, smul_finset_sum_character_1]
  exact finset_sum_character_congr_1 fun l _ => ((fiber_nilpotent_generators_1 ι g l).residue_reindex_of_coordinate_agreement.symm).trans (reindex_gram_form_condition ι g l)
theorem gram_form_valuation_condition (ι : ℕ ↪ ℕ) {g : fib_100 p j} {d : ℕ} (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) :
    witt_lift_matrix_condition W (fin_110 (prime_measure_indices (p ^ (j + 1)) ι d)) = prime_power_fiber_scaling_finset_sum (Finset.range d) fun l => witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum _ ι (exists_fraction_of_adjoin_eq g l)) := by
  rw [← gram_valuation_matrix_condition, ← (exists_fixed_coordinate_projection (renaming_of_generated_algebra ι (effective_bound_of_prime_power_window p j) hg)).1]
  rfl
theorem reindexed_weight_of_indicator (ι : ℕ ↪ ℕ) (g : fib_100 p j) {s : Finset ℕ} {β : ℕ →₀ ℝ} (hβ : ∀ i, β i = if i ∈ s then 1 else 0) :
    reindexed_weighted_element W ι g β = prime_power_fiber_scaling_finset_sum s fun l => witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum _ ι (exists_fraction_of_adjoin_eq g l)) := by
  have supp : β.support = s := by
    ext i
    simp [hβ]
  rw [reindexed_weighted_element, supp]
  exact finset_sum_character_congr_1 fun l hl => by simp [norm_kronecker_eq_mul, hβ, hl, reindex_gram_form_condition, Real.toNNReal_of_nonpos]

variable [W.IsDense]
theorem admissible_polar_pair_of_bounded {Γ : Type} [Fintype Γ] {E : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) {x : W.M.F} (hx : mem_polar_cone_1 x ∧ bou_100 E x) :
    AdmissiblePolarPair E x (witt_lift_matrix_condition W E) := by
  obtain ⟨E', -, ind⟩ := exists_independent_subset_rank_bound Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.periodic_relation_of_coefficients ind.symm
  refine ⟨hx.1, mem_polar_cone_of_local hE.1, ?_, hx.2, bounded_parameter_set_of_loc hE.1⟩
  simpa [hB.top] using (polar_cone_add_smul_pair B.adj_100 ⟨B.preserved_under_nonneg_shift.1, B.power_series_evaluation_conditions.1.parameter_condition_of_loc⟩ ⟨B.preserved_under_nonneg_shift.2, B.power_series_evaluation_conditions.2.parameter_condition_of_loc⟩ hx.1
    (FilteredNilpotentGenerators.weighted_condition_of_power_series (hx.2.on hB.ge)) 1).1

variable {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L : characteristic_locus → ZMod (p ^ (j + 1))}
include h hG
theorem polar_pair_of_generators (hL : siegel_uniformization_1 L) : AdmissiblePolarPair L (field_range_le_of_ratios_generate G c L) (field_range_le_of_ratios_generate G c' L) := by
  have theta_coordinate_value_pow_four_transform : mem_polar_cone_1 (reduction_compatible_succ G L ⊞₂ G.up (j + 1) L) := by simpa using (hG.exists_compatible_cone_pencil h hL).2.2 1 1
  refine ⟨(combined_coordinates_mem_range h hG hL).1, (combined_coordinates_mem_range h hG hL).1, ?_, (combined_coordinates_mem_range h hG hL).2, (combined_coordinates_mem_range h hG hL).2⟩
  by_cases e : c ↔ c'
  · rw [show field_range_le_of_ratios_generate G c' L = field_range_le_of_ratios_generate G c L from if_congr e.symm rfl rfl]
    exact (admissible_polar_pair_self (combined_coordinates_mem_range h hG hL).1 (combined_coordinates_mem_range h hG hL).2).box
  · by_cases hc : c
    · rwa [conditional_eq_of_true G hc, conditional_lift_of_not G (by tauto)]
    · rwa [conditional_lift_of_not G hc, conditional_eq_of_true G (by tauto), binary_sum_comm]
theorem uniformization_weight_formula (hL : siegel_uniformization_1 L) : matrix_family_bilinear_form (field_range_le_of_ratios_generate G c L) (field_range_le_of_ratios_generate G c' L) = j * det_scaled_evaluations_eq_smul η + if c ∧ c' then Real.log p else 0 := by
  have theta_coordinate_value_pow_four_transform := (hG.exists_compatible_cone_pencil h hL).1
  by_cases hc : c <;> by_cases hc' : c' <;> simp only [field_range_le_of_ratios_generate, hc, hc', ite_true, ite_false, and_true, and_false]
  · rw [pairing_self_eq_norm_sq, (hG.reduction_log_scale_identity h hL).2, add_comm]
  · rw [theta_coordinate_value_pow_four_transform, add_zero]
  · rw [matrix_family_pairing_comm, theta_coordinate_value_pow_four_transform, add_zero]
  · rw [pairing_self_eq_norm_sq, hG.norm_sq_eq_step_sum h (hL.comp (residue_map_of_le j.le_succ)), add_zero]
theorem level_weight_eq_sum_log (hL : siegel_uniformization_1 L) : matrix_family_bilinear_form (field_range_le_of_ratios_generate G c L) (witt_lift_matrix_condition W L) = j * det_scaled_evaluations_eq_smul η + if c then Real.log p else 0 := by
  by_cases hc : c <;> simp only [field_range_le_of_ratios_generate, hc, ite_true, ite_false]
  · rw [matrix_family_pairing_comm, (hG.reduction_log_scale_identity h hL).1, add_comm]
  · rw [matrix_family_pairing_comm, (hG.lifted_filtration_properties h j.le_succ).2.2.2.2.1 L hL, add_zero]

omit h hG [W.IsDense] in
theorem sum_constant_add_indicator {d : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range d) (a b : ℝ) :
    ∑ i ∈ Finset.range d, (a + if i ∈ s then b else 0) = d * a + s.card * b := by
  simp [Finset.sum_add_distrib, Finset.inter_eq_right.2 hs]

theorem bounded_projected_parameters (g : fib_100 p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] {t : Finset ℕ}
    (ht : ∀ i ∈ s, (exists_fraction_of_adjoin_eq g i).support ⊆ t) : mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum s fun i => field_range_le_of_ratios_generate G (c i) (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) ∧
      bou_100 (fin_110 (embedded_prime_indices (p ^ (j + 1)) even_embedding t)) (prime_power_fiber_scaling_finset_sum s fun i => field_range_le_of_ratios_generate G (c i) (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) :=
  ⟨(finset_sum_pairing_identities (Z := fun i => even_coordinate_form (exists_fraction_of_adjoin_eq g i)) (linear_independent_reduced_pair g s) fun i _ => polar_pair_of_generators (c' := True) h hG (siegel_uniformization_of_fibre g i)).1,
    (box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun i hi =>
      (combined_coordinates_mem_range h hG (siegel_uniformization_of_fibre g i)).2.mono (trace_bound_observable_of_projection (depends_on_reindexed_support even_embedding (ht i hi)))⟩
end PrimeMeasureTheory_1
open PrimeMeasureTheory_1

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G)
  {AnalyticParametrization h_arg_12193 : Submodule (ZMod p) (finite_coordinate_space p)} {d : ℕ}
include h hG
theorem PrimeMeasureTheory_1.lifting_coefficient_eq_empty_reduction {g : fib_100 p j} (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) : lifting_coefficient_condition G d = reduction_finset_element G g ∅ d :=
  reduction_independent_of_family h hG (empty_invariant_span hg) (empty_invariant_span (exists_bounded_weight_map d))
theorem residue_set_bot : projective_reduction_family G ⊥ d = lifting_coefficient_condition G d := (index_eq_of_invariant_span h hG (empty_invariant_span (exists_bounded_weight_map d))).trans rfl
theorem even_coordinate_lift (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d) : projective_reduction_family G AnalyticParametrization (d + 1) = projective_reduction_family G AnalyticParametrization d ⊞₂ G.up (j + 1) (even_coordinate_form (lie_preservation_equations d)) := by
  obtain ⟨g, s, ha⟩ := exists_valuative_basis_change (j := j) hB
  rw [index_eq_of_invariant_span h hG ha, index_eq_of_invariant_span h hG (ha.mono d.le_succ), character_sum_eq_range, Finset.range_add_one,
    (fiber_family_condition h hG g _ _).insert_least_update Finset.notMem_range_self, binary_sum_comm,
    conditional_lift_of_not G fun hd => Finset.notMem_range_self (ha.2.1 hd), exists_fraction_of_adjoin_eq, ha.1.1 d le_rfl, character_sum_eq_range]
theorem matrix_form_nonneg_of_bound (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d) :
    mem_polar_cone_1 (projective_reduction_family G AnalyticParametrization d) ∧ bou_100 (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d)) (projective_reduction_family G AnalyticParametrization d) ∧ ∀ u, admissible_parameter u → 0 ≤ matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d) u := by
  obtain ⟨g, s, ha⟩ := exists_valuative_basis_change (j := j) hB
  have basic := bounded_projected_parameters h hG g (Finset.range d) (· ∈ s) fun i hi => ha.1.2 i (Finset.mem_range.1 hi)
  rw [index_eq_of_invariant_span h hG ha]
  refine ⟨basic.1, basic.2, fun u hu => ?_⟩
  rw [matrix_family_pairing_comm]
  refine le_trans (Finset.sum_nonneg fun i _ => ?_) (sum_bilinear_form_le u _ _)
  rw [matrix_family_pairing_comm]
  exact bilinear_form_nonneg_of_equivariant (equivariant_field_range (c := i ∈ s) h hG) (dyadic_tail_sum_le_sq h hG id) (siegel_uniformization_of_fibre g i) hu
theorem smul_projective_reduction_family (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d) {g : fib_100 p j} (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) (hB' : ∀ a, reduce_finsupp_mod_prime a ∈ AnalyticParametrization ↔ reduce_finsupp_mod_prime (g.1 a) ∈ h_arg_12193) :
    lie_representation_of_adjoint_generation _ even_embedding g • projective_reduction_family G AnalyticParametrization d = projective_reduction_family G h_arg_12193 d := by
  obtain ⟨k, s, ha⟩ := exists_valuative_basis_change (j := j) hB
  rw [index_eq_of_invariant_span h hG ha, index_eq_of_invariant_span h hG (ha.move hg hB'), character_sum_eq_range, smul_finset_sum_character_1]
  exact finset_sum_character_congr_1 fun i _ => action_on_quadratic_coordinates (equivariant_field_range h hG).eqv even_embedding g (siegel_uniformization_of_fibre k i)
theorem bilinear_form_eq_intersection_formula (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d) : matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d) (projective_reduction_family G h_arg_12193 d) =
    d * (j * det_scaled_evaluations_eq_smul η) + Module.finrank (ZMod p) (AnalyticParametrization ⊓ h_arg_12193 : Submodule (ZMod p) (finite_coordinate_space p)) * Real.log p ∧
    projective_reduction_family G AnalyticParametrization d ⊞₂ projective_reduction_family G h_arg_12193 d = projective_reduction_family G (AnalyticParametrization ⊔ h_arg_12193) d ⊞₂ projective_reduction_family G (AnalyticParametrization ⊓ h_arg_12193) d := by
  obtain ⟨g, s, s', a, a', sup, inf⟩ := invariant_span_union (j := j) hB hB'
  have prod := fun t t' : Finset ℕ => finset_sum_pairing_identities (Z := fun i => even_coordinate_form (exists_fraction_of_adjoin_eq g i)) (linear_independent_reduced_pair g (Finset.range d))
    fun i _ => polar_pair_of_generators (c := i ∈ t) (c' := i ∈ t') h hG (siegel_uniformization_of_fibre g i)
  rw [index_eq_of_invariant_span h hG a, index_eq_of_invariant_span h hG a', index_eq_of_invariant_span h hG sup, index_eq_of_invariant_span h hG inf, character_sum_eq_range, character_sum_eq_range, character_sum_eq_range, character_sum_eq_range, (prod s s').2.1,
    (prod s s').2.2, (prod _ _).2.2, inf.finrank_eq_card_of_spanning, ← sum_constant_add_indicator inf.2.1]
  refine ⟨Finset.sum_congr rfl fun i _ => ?_, finset_sum_character_congr_1 fun i _ => ?_⟩
  · simp only [uniformization_weight_formula h hG (siegel_uniformization_of_fibre g i), Finset.mem_inter]
  · by_cases hi : i ∈ s <;> by_cases hi' : i ∈ s' <;> simp [field_range_le_of_ratios_generate, hi, hi', binary_sum_comm]
theorem PrimeMeasureTheory_1.projective_reduction_form (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d) : matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d) (witt_lift_matrix_condition W (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d))) =
    matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d) (reduction_coefficient G d) := by
  rw [reduction_coefficient, (bilinear_form_eq_intersection_formula h hG hB le_rfl).1, inf_eq_left.2 hB]
  obtain ⟨g, s, a⟩ := exists_valuative_basis_change (j := j) hB
  rw [index_eq_of_invariant_span h hG a, gram_form_valuation_condition even_embedding a.1, character_sum_eq_range, a.finrank_eq_card_of_spanning, ← sum_constant_add_indicator a.2.1,
    (finset_sum_pairing_identities (Z := fun i => even_coordinate_form (exists_fraction_of_adjoin_eq g i)) (linear_independent_reduced_pair g (Finset.range d))
      fun i _ => admissible_polar_pair_of_bounded (siegel_uniformization_of_fibre g i) (combined_coordinates_mem_range h hG (siegel_uniformization_of_fibre g i))).2.1]
  exact Finset.sum_congr rfl fun i _ => level_weight_eq_sum_log h hG (siegel_uniformization_of_fibre g i)
theorem period_pairing_successor (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d) {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) (eventually_det_norm_controls_sum : a.support ⊆ Finset.range d) :
    matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d) (G.up (j + 1) (even_coordinate_form a)) = j * det_scaled_evaluations_eq_smul η := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := exists_invariant_spanning_family hB ha eventually_det_norm_controls_sum
  rw [index_eq_of_invariant_span h hG ad, character_sum_eq_range, ← conditional_lift_of_not G not_false, (pairing_sum_character (Z := fun i => even_coordinate_form (exists_fraction_of_adjoin_eq g i)) (linear_independent_reduced_pair g _)
    (fun i _ => combined_coordinates_mem_range h hG (siegel_uniformization_of_fibre g i)) (Finset.mem_range.2 hi) (polar_pair_of_generators h hG (siegel_uniformization_of_fibre g i))).1,
    uniformization_weight_formula h hG (siegel_uniformization_of_fibre g i)]
  simp
theorem PrimeMeasureTheory_1.pairing_up_even_coordinate {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) (eventually_det_norm_controls_sum : a.support ⊆ Finset.range d) :
    matrix_family_bilinear_form (witt_lift_matrix_condition W (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d))) (G.up (j + 1) (even_coordinate_form a)) = j * det_scaled_evaluations_eq_smul η := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := exists_invariant_spanning_family (AnalyticParametrization := ⊥) bot_le ha eventually_det_norm_controls_sum
  have u := siegel_uniformization_of_fibre g
  rw [gram_form_valuation_condition even_embedding ad.1, ← conditional_lift_of_not G not_false, (pairing_sum_character (Z := fun i => even_coordinate_form (exists_fraction_of_adjoin_eq g i)) (linear_independent_reduced_pair g _)
    (fun i _ => ⟨mem_polar_cone_of_local (u i).1, bounded_parameter_set_of_loc (u i).1⟩) (Finset.mem_range.2 hi) (admissible_polar_pair_of_bounded (u i) (combined_coordinates_mem_range h hG (u i))).symm).1,
    matrix_family_pairing_comm, level_weight_eq_sum_log h hG (u i)]
  simp
theorem span_join_up_coordinate {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) (eventually_det_norm_controls_sum : a.support ⊆ Finset.range d) :
    reduction_compatible_succ G (even_coordinate_form a) ⊞₂ lifting_coefficient_condition G d = projective_reduction_family G (Submodule.span (ZMod p) {reduce_finsupp_mod_prime a}) d ⊞₂ G.up (j + 1) (even_coordinate_form a) := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := exists_invariant_spanning_family (AnalyticParametrization := ⊥) bot_le ha eventually_det_norm_controls_sum
  have prod := fun (t : Finset ℕ) (c : Prop) [Decidable c] => (pairing_sum_character (Z := fun i => even_coordinate_form (exists_fraction_of_adjoin_eq g i)) (linear_independent_reduced_pair g _)
    (fun i _ => combined_coordinates_mem_range (c := i ∈ t) h hG (siegel_uniformization_of_fibre g i)) (Finset.mem_range.2 hi)
    (polar_pair_of_generators (c' := c) h hG (siegel_uniformization_of_fibre g i))).2
  rw [index_eq_of_invariant_span h hG (singleton_generated_family ad.1 hi), lifting_coefficient_eq_empty_reduction h hG ad.1, binary_sum_comm, ← conditional_eq_of_true G trivial, ← conditional_lift_of_not G not_false,
    character_sum_eq_range, character_sum_eq_range, prod, prod]
  refine finset_sum_character_congr_1 fun i' _ => ?_
  by_cases e : i' = i <;> simp [field_range_le_of_ratios_generate, e, binary_sum_comm]

end Ari_102.PrimeLocalAnalysis
