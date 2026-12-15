module

public import P.SmallRangeOfAbsoluteValueBound_M26109

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j d : ℕ}

namespace PrimeMeasureTheory_1
theorem elimination_data_of_supported_on [W.IsDense] {I : Finset prime_measure_index} {y : W.M.F} (hy : supported_on_variables I y) :
    MetricCone.HomogeneousEliminationData (finite_coordinate_element W I) (witt_lift_matrix_condition W (fin_110 I)) y := MetricCone.HomogeneousEliminationData.symm (((finite_coordinate_compatible_pair I).filtration_split_iff y).1 hy.the_104)
theorem low_term_cancel (I : Finset prime_measure_index) : finite_coordinate_element W I ⊞₂ witt_lift_matrix_condition W (fin_110 I) = 0 := (binary_sum_comm _ _).trans (finite_coordinate_compatible_pair I)
theorem coordinate_add_assoc [W.IsDense] {I : Finset prime_measure_index} {x y : W.M.F} (hx : supported_on_variables I x) (hy : supported_on_variables I y) :
    x ⊞₂ (y ⊞₂ finite_coordinate_element W I) = x ⊞₂ y ⊞₂ finite_coordinate_element W I := (MetricCone.HomogeneousEliminationData.indep_pair_reassoc (low_term_cancel I) (elimination_data_of_supported_on hx) (elimination_data_of_supported_on hy)).symm
theorem finite_coordinate_element_add {g : fib_100 p j} (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {i : ℕ} (hi : i < d) : (fiber_nilpotent_generators_1 even_embedding g i).exi_106 W =
    prime_power_fiber_scaling_finset_sum ((Finset.range d).erase i) (fun i' => witt_lift_matrix_condition W (even_coordinate_form (exists_fraction_of_adjoin_eq g i'))) ⊞₂ finite_coordinate_element W (prime_measure_indices (p ^ (j + 1)) even_embedding d) := by
  have names : embedded_prime_indices (p ^ (j + 1)) even_embedding {i} ∪ embedded_prime_indices (p ^ (j + 1)) even_embedding ((Finset.range d).erase i) =
      prime_measure_indices (p ^ (j + 1)) even_embedding d := by
    rw [← Finset.image_union, ← Finset.insert_eq, Finset.insert_erase (Finset.mem_range.2 hi), prime_measure_indices]
  rw [← gram_valuation_matrix_condition, ← (exists_fixed_coordinate_projection (renaming_of_generated_algebra even_embedding (effective_bound_of_prime_power_window p j) hg)).2, ← smul_box_add, ← names,
    ← finite_coordinate_union_eq (disjoint_embedded_prime_indices (by simp)), embedded_prime_indices, Finset.image_singleton, FilteredNilpotentGenerators.exi_106, fiber_nilpotent_generators_1]

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G) {g : fib_100 p j}
include h hG
theorem det_restriction_mem_of_eigenvalues {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L) : mem_polar_cone_1 (val_166 D η l j L) ∧ bou_100 L (val_166 D η l j L) :=
  ⟨(hG.invariant_valuation_filtration h).preserved_under_nonneg_shift L hL, (hG.invariant_valuation_filtration h).eqv.exists_base_coordinates_of_galois_stable_line hL⟩
theorem successor_polar_pair {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L) : AdmissiblePolarPair L (reduction_compatible_succ G L) (val_166 D η l j L) :=
  ⟨(hG.filtration_assignment_equivariant h).preserved_under_nonneg_shift L hL, (det_restriction_mem_of_eigenvalues h hG hL).1, hG.measure_decomposition h hL ▸ mem_polar_cone_of_local hL.1, (hG.filtration_assignment_equivariant h).eqv.exists_base_coordinates_of_galois_stable_line hL,
    (det_restriction_mem_of_eigenvalues h hG hL).2⟩
theorem even_embedding_projection (g : fib_100 p j) (s : Finset ℕ) {t : Finset ℕ} (ht : ∀ i ∈ s, (exists_fraction_of_adjoin_eq g i).support ⊆ t) :
    mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum s fun i => val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) ∧
      bou_100 (fin_110 (embedded_prime_indices (p ^ (j + 1)) even_embedding t)) (prime_power_fiber_scaling_finset_sum s fun i => val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) :=
  ⟨(finset_sum_pairing_identities (Z := fun i => even_coordinate_form (exists_fraction_of_adjoin_eq g i)) (linear_independent_reduced_pair g s) fun i _ => (successor_polar_pair h hG (siegel_uniformization_of_fibre g i)).symm).1,
    (box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun i hi =>
      (det_restriction_mem_of_eigenvalues h hG (siegel_uniformization_of_fibre g i)).2.mono (trace_bound_observable_of_projection (depends_on_reindexed_support even_embedding (ht i hi)))⟩
theorem reduction_succ_sum_expansion (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) : reduction_coefficient G d = prime_power_fiber_scaling_finset_sum (Finset.range d) fun i => reduction_compatible_succ G (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) :=
  (index_eq_of_invariant_span h hG (invariant_spanning_family_of_generation hg)).trans (finset_sum_character_congr_1 fun _ hi => ite_eq_left hi)
theorem valuation_matrix_projection_1 (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) : reduction_coefficient G d ⊞₂ prime_power_fiber_scaling_finset_sum (Finset.range d) (fun i => val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) =
    witt_lift_matrix_condition W (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d)) := by
  rw [reduction_succ_sum_expansion h hG hg, gram_form_valuation_condition even_embedding hg, (finset_sum_pairing_identities (Z := fun i => even_coordinate_form (exists_fraction_of_adjoin_eq g i)) (linear_independent_reduced_pair g _)
    fun i _ => successor_polar_pair h hG (siegel_uniformization_of_fibre g i)).2.2]
  exact finset_sum_character_congr_1 fun i _ => hG.measure_decomposition h (siegel_uniformization_of_fibre g i)
theorem projective_reduction_compatibility {AnalyticParametrization : Submodule (ZMod p) (finite_coordinate_space p)} (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d) :
    supported_on_variables (prime_measure_indices (p ^ (j + 1)) even_embedding d) (projective_reduction_family G AnalyticParametrization d) := (matrix_form_nonneg_of_bound h hG hB).2.1.supported_on_of_depends_on (finite_coordinate_projection_depends_on _)
end PrimeMeasureTheory_1
open PrimeMeasureTheory_1

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G)
include h hG
theorem compatible_of_generated_action {g : fib_100 p j} (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) : Mri_100.compatible_ring_filtrations (reduction_coefficient G d) (fiber_measure_element D η l g d) ∧ mem_polar_cone_1 (fiber_measure_element D η l g d) ∧
    supported_on_variables (prime_measure_indices (p ^ (j + 1)) even_embedding d) (fiber_measure_element D η l g d) ∧
    (∀ AnalyticParametrization d', AnalyticParametrization ≤ period_map_absolute_value_bound p d → d ≤ d' → Mri_100.weighted_witt_matrix_condition (reduction_coefficient G d) (fiber_measure_element D η l g d) (projective_reduction_family G AnalyticParametrization d')) ∧
    ∀ a : weighted_polynomial_submodule_of_lattice_pairs p j, reduce_finsupp_mod_prime a ≠ 0 → a.support ⊆ Finset.range d →
      Mri_100.weighted_witt_matrix_condition (reduction_coefficient G d) (fiber_measure_element D η l g d) (G.up (j + 1) (even_coordinate_form a)) := by
  obtain ⟨cN, cF⟩ := even_embedding_projection h hG g (Finset.range d) fun i hi => hg.2 i (Finset.mem_range.1 hi)
  have hV : mem_polar_cone_1 (reduction_coefficient G d) ∧ (FilteredNilpotentGenerators.extract_weighted_indices (prime_measure_indices (p ^ (j + 1)) even_embedding d)).power_series_evaluation_condition (reduction_coefficient G d) :=
    ⟨(matrix_form_nonneg_of_bound h hG le_rfl).1, evaluation_iff_supported_on_variables.2 (projective_reduction_compatibility h hG le_rfl)⟩
  obtain ⟨adj_100, preserved_under_nonneg_shift, on, the_104⟩ := power_series_map_of_derivations hV ⟨cN, evaluation_iff_supported_on_variables.2 (cF.supported_on_of_depends_on (finite_coordinate_projection_depends_on _))⟩ (valuation_matrix_projection_1 h hG hg)
  rw [extracted_element_eq_coordinate] at adj_100 preserved_under_nonneg_shift on the_104
  have read := hG.lifted_filtration_properties h j.le_succ
  refine ⟨adj_100, preserved_under_nonneg_shift, evaluation_iff_supported_on_variables.1 on, fun AnalyticParametrization d' hB hd => ?_, fun a ha eventually_det_norm_controls_sum => ?_⟩
  · induction d', hd using Nat.le_induction with
    | base =>
      refine (the_104 _ (evaluation_iff_supported_on_variables.2 (projective_reduction_compatibility h hG hB))).2 ?_
      rw [top_eq_projection_matrix, projective_reduction_form h hG hB]
      exact le_add_of_nonneg_right ((matrix_form_nonneg_of_bound h hG hB).2.2 _ ⟨_, cF⟩)
    | succ d' hd ih =>
      have nonproportional_of_distinct_unit_residues : supported_on_variables (embedded_prime_indices (p ^ (j + 1)) even_embedding {d'}) (G.up (j + 1) (even_coordinate_form (lie_preservation_equations d'))) :=
        (read.1.eqv.exists_base_coordinates_of_galois_stable_line (siegel_uniformization_of_fibre 1 d')).supported_on_of_depends_on (depends_on_reindexed_support even_embedding Finsupp.support_single_subset)
      have off : (FilteredNilpotentGenerators.extract_weighted_indices (prime_measure_indices (p ^ (j + 1)) even_embedding d)).uniform_polynomial_criterion W (G.up (j + 1) (even_coordinate_form (lie_preservation_equations d'))) := by
        rw [FilteredNilpotentGenerators.uniform_polynomial_criterion, FilteredNilpotentGenerators.extract_weighted_indices, inv_one, one_smul]
        exact nonproportional_of_distinct_unit_residues.exists_common_exceptional_integer (disjoint_embedded_prime_indices (by simpa using hd))
      rw [even_coordinate_lift h hG (hB.trans (absolute_value_bound_mono hd))]
      exact (adj_100.filtration_split_iff _).2 (MetricCone.HomogeneousEliminationData.box adj_100 ((adj_100.filtration_split_iff _).1 ih)
        ((adj_100.filtration_split_iff _).1 (pair_vanishing_of_compatible adj_100 hV ⟨preserved_under_nonneg_shift, on⟩ off).1))
  · refine (the_104 _ (evaluation_iff_supported_on_variables.2 ((read.1.eqv.exists_base_coordinates_of_galois_stable_line (uniformization_of_reduction_ne_zero ha)).supported_on_of_depends_on (depends_on_of_support_subset_range even_embedding eventually_det_norm_controls_sum)))).2 ?_
    rw [top_eq_projection_matrix, matrix_family_pairing_comm, pairing_up_even_coordinate h hG ha eventually_det_norm_controls_sum, matrix_family_pairing_comm, reduction_coefficient, period_pairing_successor h hG le_rfl ha eventually_det_norm_controls_sum]
    exact le_add_of_nonneg_right (bilinear_form_nonneg_of_equivariant read.1 read.2.1 (uniformization_of_reduction_ne_zero ha) ⟨_, cF⟩)

theorem PrimeMeasureTheory_1.reduction_coefficient_compatibility {g : fib_100 p j} (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {i : ℕ} (hi : i < d) : ∃ c : W.M.F,
    bou_100 (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d)) c ∧
      reduction_compatible_succ G (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) ⊞₂ (fiber_nilpotent_generators_1 even_embedding g i).exi_106 W = (reduction_coefficient G d ⊞₂ c) ⊞₂ finite_coordinate_element W (prime_measure_indices (p ^ (j + 1)) even_embedding d) := by
  have u := siegel_uniformization_of_fibre g
  have mem := Finset.mem_range.2 hi
  have fixed : ∀ i' ∈ Finset.range d, ∀ y : W.M.F, bou_100 (even_coordinate_form (exists_fraction_of_adjoin_eq g i')) y → bou_100 (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d)) y :=
    fun i' hi' y hy => hy.mono (trace_bound_observable_of_projection (depends_on_of_support_subset_range even_embedding (hg.2 i' (Finset.mem_range.1 hi'))))
  have h_loc_17109 : ∀ i', AdmissiblePolarPair (even_coordinate_form (exists_fraction_of_adjoin_eq g i')) (reduction_compatible_succ G (even_coordinate_form (exists_fraction_of_adjoin_eq g i'))) (if i' = i then 0 else val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq g i'))) := by
    intro i'
    split_ifs
    exacts [admissible_polar_pair_zero (successor_polar_pair h hG (u i')).preserved_under_nonneg_shift (successor_polar_pair h hG (u i')).fix, successor_polar_pair h hG (u i')]
  have prod := (finset_sum_pairing_identities (Z := fun i => even_coordinate_form (exists_fraction_of_adjoin_eq g i)) (linear_independent_reduced_pair g (Finset.range d)) fun i' _ => h_loc_17109 i').2.2
  have flat := polar_family_of_bounded_parameters (Z := fun i => even_coordinate_form (exists_fraction_of_adjoin_eq g i)) (linear_independent_reduced_pair g (Finset.range d)) fun i' _ =>
    ⟨(h_loc_17109 i').box, (box_cone_and_is_closed_of_bounded_parameters _).1.box _ (h_loc_17109 i').fix _ (h_loc_17109 i').fix'⟩
  have com_108 : bou_100 (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d)) (prime_power_fiber_scaling_finset_sum ((Finset.range d).erase i) fun i' => witt_lift_matrix_condition W (even_coordinate_form (exists_fraction_of_adjoin_eq g i'))) :=
    (box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun i' hi' => fixed i' (Finset.mem_of_mem_erase hi') _ (bounded_parameter_set_of_loc (u i').1)
  refine ⟨prime_power_fiber_scaling_finset_sum (Finset.range d) fun i' => if i' = i then 0 else val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq g i')),
    (box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun i' hi' => fixed i' hi' _ (h_loc_17109 i').fix', ?_⟩
  rw [finite_coordinate_element_add hg hi, coordinate_add_assoc ((fixed i mem _ (h_loc_17109 i).fix).supported_on_of_depends_on (finite_coordinate_projection_depends_on _))
    (com_108.supported_on_of_depends_on (finite_coordinate_projection_depends_on _)), reduction_succ_sum_expansion h hG hg, prod, flat.erase mem, ite_eq_left rfl, box_zero_eq_top]
  refine congrArg (fun y => reduction_compatible_succ G (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) ⊞₂ y ⊞₂ finite_coordinate_element W (prime_measure_indices (p ^ (j + 1)) even_embedding d)) (finset_sum_character_congr_1 fun i' hi' => ?_)
  rw [ite_eq_right (Finset.ne_of_mem_erase hi'), hG.measure_decomposition h (u i')]

theorem projective_reduction_pairing_bound (g : fib_100 p j) (i : ℕ) :
    Mri_100.compatible_ring_filtrations (val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) (reduction_compatible_succ G (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) ⊞₂ (fiber_nilpotent_generators_1 even_embedding g i).exi_106 W) ∧
    ∀ᶠ d in atTop, ∀ AnalyticParametrization ≤ period_map_absolute_value_bound p d, matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d) (val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) = 0 ∧
      matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d) (reduction_compatible_succ G (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) ⊞₂ (fiber_nilpotent_generators_1 even_embedding g i).exi_106 W) = 0 := by
  have u := siegel_uniformization_of_fibre g i
  have h_loc_17109 := successor_polar_pair h hG u
  have is := even_embedding_coordinate_form g i
  have adj_100 := (power_series_map_of_derivations ⟨h_loc_17109.mem_polar_cone, h_loc_17109.fix'.on is.ge⟩ ⟨h_loc_17109.preserved_under_nonneg_shift, h_loc_17109.fix.on is.ge⟩
    (by rw [binary_sum_comm, hG.measure_decomposition h u, is.top])).1
  refine ⟨adj_100, ?_⟩
  filter_upwards [finitary_linear_group.eventually_finitary_condition g, eventually_gt_atTop i] with d hg hi AnalyticParametrization hB
  obtain ⟨c, hc, e⟩ := reduction_coefficient_compatibility h hG hg hi
  have pos := (matrix_form_nonneg_of_bound h hG hB).2.2
  have par := elimination_data_of_supported_on (projective_reduction_compatibility h hG hB)
  have h₁ := pos _ (h_loc_17109.fix'.parameter_condition_of_local u.1)
  have h₂ := adj_100.bilinear_le_adjoint_transform (projective_reduction_family G AnalyticParametrization d)
  have h₃ := pairing_box_add_of_opposite (projective_reduction_family G AnalyticParametrization d) (reduction_coefficient G d) c
  have h₄ := pos c ⟨_, hc⟩
  have h₅ := MetricCone.HomogeneousEliminationData.pairing_box_add_of_opposite (low_term_cancel _) (elimination_data_of_supported_on ((supported_box_cone_and_closed _).1.box _ (projective_reduction_compatibility h hG le_rfl) _
    (hc.supported_on_of_depends_on (finite_coordinate_projection_depends_on _)))) par
  rw [MetricCone.HomogeneousEliminationData, projective_reduction_form h hG hB] at par
  rw [← reduction_coefficient, ← e] at h₅
  constructor <;> linarith

end Ari_102.PrimeLocalAnalysis
