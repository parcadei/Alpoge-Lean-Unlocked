module

public import P.LowTermCancel_M72267

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
export _root_.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators (exi_106)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

namespace PrimeMeasureTheory_1
open _root_.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1

private def fiber_partial_filtration (D : CommonMeasureFamily W) (η l : ℝ) (G : ReductionCompatible W j) (g : fib_100 p j) (i : ℕ) (t : Finset ℕ) :
    W.M.F :=
  (prime_power_fiber_scaling_finset_sum t (fun a => field_range_le_of_ratios_generate G (a ≠ i) (even_coordinate_form (exists_fraction_of_adjoin_eq g a))) ⊞₂ prime_power_fiber_scaling_finset_sum t fun a => val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq 1 a))) ⊞₂
    finite_coordinate_element W (embedded_prime_indices (p ^ (j + 1)) even_embedding t)

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j}
  (hG : Num_100 D η l j G) {g : fib_100 p j} {i : ℕ} {t : Finset ℕ}

include h hG

private theorem embedded_prime_parameter_bounds (hi : i ∈ t) (hsupp : ∀ m, (exists_fraction_of_adjoin_eq g m).support ⊆ {m, i}) :
    bou_100 (fin_110 (embedded_prime_indices (p ^ (j + 1)) even_embedding t)) (prime_power_fiber_scaling_finset_sum t fun m => field_range_le_of_ratios_generate G (m ≠ i) (even_coordinate_form (exists_fraction_of_adjoin_eq g m))) ∧
      bou_100 (fin_110 (embedded_prime_indices (p ^ (j + 1)) even_embedding t)) (prime_power_fiber_scaling_finset_sum t fun m => val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq (1 : fib_100 p j) m))) :=
  ⟨(bounded_projected_parameters h hG g t (fun m => m ≠ i) fun m hm =>
      (hsupp m).trans (Finset.insert_subset hm (Finset.singleton_subset_iff.2 hi))).2,
    (even_embedding_projection h hG (1 : fib_100 p j) t (t := t) fun m hm =>
      Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hm)).2⟩

private theorem fiber_partial_filtration_insert (hi : i ∈ t) (hsupp : ∀ m, (exists_fraction_of_adjoin_eq g m).support ⊆ {m, i}) {a : ℕ}
    (ha : a ∉ t) (hfr : exists_fraction_of_adjoin_eq g a = lie_preservation_equations a) : fiber_partial_filtration D η l G g i (insert a t) = fiber_partial_filtration D η l G g i t := by
  have hai : a ≠ i := fun e => ha (e ▸ hi)
  obtain ⟨h_loc_138, h_loc_5262⟩ := embedded_prime_parameter_bounds h hG hi hsupp
  have h_mem_1629 : siegel_uniformization_1 (even_coordinate_form (lie_preservation_equations a : weighted_polynomial_submodule_of_lattice_pairs p j)) := by simpa [exists_fraction_of_adjoin_eq] using siegel_uniformization_of_fibre (1 : fib_100 p j) a
  have h_loc_17884 : witt_lift_matrix_condition W (even_coordinate_form (lie_preservation_equations a : weighted_polynomial_submodule_of_lattice_pairs p j)) = witt_lift_matrix_condition W (fin_110 {sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (even_embedding a)}) := by
    have e := reindex_gram_form_condition (W := W) even_embedding (1 : fib_100 p j) a
    rwa [show fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) a = FilteredNilpotentGenerators.extract_weighted_indices {sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (even_embedding a)} by
      unfold fiber_nilpotent_generators_1 FilteredNilpotentGenerators.extract_weighted_indices; rw [map_one], top_eq_projection_matrix, eq_comm] at e
  have hdis : Disjoint (embedded_prime_indices (p ^ (j + 1)) even_embedding t) {sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (even_embedding a)} := by
    rw [Finset.disjoint_singleton_right, embedded_prime_indices, Finset.mem_image]
    rintro ⟨m, hm, e⟩
    exact ha ((even_embedding.injective (by simpa [sum_sq_norm_inner_matrix_mul_vec_eq] using congrArg Prod.snd e) : m = a) ▸ hm)
  have hsub : embedded_prime_indices (p ^ (j + 1)) even_embedding t ⊆ embedded_prime_indices (p ^ (j + 1)) even_embedding (insert a t) :=
    Finset.image_subset_image (Finset.subset_insert a t)
  have hf := hG.filtration_assignment_equivariant h
  unfold fiber_partial_filtration
  rw [(fiber_family_condition h hG g (insert a t) (fun m => m ≠ i)).insert_least_update ha, conditional_eq_of_true G hai, hfr,
    (polar_family_of_bounded_parameters (linear_independent_reduced_pair (1 : fib_100 p j) (insert a t))
      fun m _ => det_restriction_mem_of_eigenvalues h hG (siegel_uniformization_of_fibre 1 m)).insert_least_update ha, show exists_fraction_of_adjoin_eq (1 : fib_100 p j) a = lie_preservation_equations a from rfl,
    finite_coordinate_union_eq hdis,
    show embedded_prime_indices (p ^ (j + 1)) even_embedding t ∪ {sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (even_embedding a)} = embedded_prime_indices (p ^ (j + 1)) even_embedding (insert a t) by
      rw [embedded_prime_indices, embedded_prime_indices, Finset.image_insert, Finset.union_comm, ← Finset.insert_eq],
    coordinate_add_assoc ((supported_box_cone_and_closed _).1.box _ ((h_loc_138.supported_on_of_depends_on (finite_coordinate_projection_depends_on _)).mono hsub) _
      ((h_loc_5262.supported_on_of_depends_on (finite_coordinate_projection_depends_on _)).mono hsub)) (by
      rw [← h_loc_17884]
      exact (equivariant_valuation_assignment.eqv.exists_base_coordinates_of_galois_stable_line h_mem_1629).supported_on_of_depends_on (depends_on_reindexed_support even_embedding (Finsupp.support_single_subset.trans
        (Finset.singleton_subset_iff.2 (Finset.mem_insert_self a t)))))]
  congr 1
  rw [(polar_cone_of_indep (even_embedding_coordinate_projection ha) (hf.preserved_under_nonneg_shift _ h_mem_1629) (det_restriction_mem_of_eigenvalues h hG h_mem_1629).1
      (by rw [hG.measure_decomposition h h_mem_1629]; exact equivariant_valuation_assignment.preserved_under_nonneg_shift _ h_mem_1629)
      (hf.eqv.exists_base_coordinates_of_galois_stable_line h_mem_1629) (det_restriction_mem_of_eigenvalues h hG h_mem_1629).2 h_loc_138 h_loc_5262).2.2, hG.measure_decomposition h h_mem_1629, h_loc_17884, binary_sum_comm]

private theorem fiber_partial_filtration_union (hi : i ∈ t) (hsupp : ∀ m, (exists_fraction_of_adjoin_eq g m).support ⊆ {m, i})
    (hoff : ∀ m ∉ t, exists_fraction_of_adjoin_eq g m = lie_preservation_equations m) (u : Finset ℕ) (hu : Disjoint u t) :
    fiber_partial_filtration D η l G g i (t ∪ u) = fiber_partial_filtration D η l G g i t := by
  induction u using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert a u ha ih =>
    have hat : a ∉ t := Finset.disjoint_left.1 hu (Finset.mem_insert_self a u)
    rw [Finset.union_insert, fiber_partial_filtration_insert h hG (Finset.mem_union_left u hi) hsupp
      (fun hm => (Finset.mem_union.1 hm).elim hat ha) (hoff a hat),
      ih (Finset.disjoint_of_subset_left (Finset.subset_insert a u) hu)]

private theorem invariant_spanning_family_kernel {φ : CommonFormallyEtaleHypersurfaceChart p} (hi : i ∈ t) (hsupp : ∀ m, (exists_fraction_of_adjoin_eq g m).support ⊆ {m, i})
    (hoff : ∀ m ∉ t, exists_fraction_of_adjoin_eq g m = lie_preservation_equations m)
    (eventually_det_norm_controls_sum : ∀ d, t ⊆ Finset.range d →
      InvariantSpanningFamily g ((Finset.range d).erase i) d (LinearMap.ker φ ⊓ period_map_absolute_value_bound p d))
    {d : ℕ} (ht : t ⊆ Finset.range d) : chart_reduction_value D η l G 1 φ d = fiber_partial_filtration D η l G g i t := by
  have hz : projective_reduction_family G (LinearMap.ker φ ⊓ period_map_absolute_value_bound p d) d =
      prime_power_fiber_scaling_finset_sum (Finset.range d) fun a => field_range_le_of_ratios_generate G (a ≠ i) (even_coordinate_form (exists_fraction_of_adjoin_eq g a)) := by
    rw [index_eq_of_invariant_span h hG (eventually_det_norm_controls_sum d ht), character_sum_eq_range]
    refine finset_sum_character_congr_1 fun m hm => ?_
    by_cases e : m = i
    · rw [conditional_lift_of_not G (by simp [e]), conditional_lift_of_not G (by simp [e])]
    · rw [conditional_eq_of_true G (Finset.mem_erase.2 ⟨e, hm⟩), conditional_eq_of_true G e]
  have hy : chart_reduction_value D η l G 1 φ d = fiber_partial_filtration D η l G g i (Finset.range d) := by
    show projective_reduction_family G _ d ⊞₂ (_ ⊞₂ _) = _
    rw [coordinate_add_assoc (projective_reduction_compatibility h hG inf_le_right)
      ((embedded_prime_parameter_bounds h hG (ht hi) hsupp).2.supported_on_of_depends_on (finite_coordinate_projection_depends_on _)), hz]
    rfl
  rw [hy, ← Finset.union_sdiff_of_subset ht, fiber_partial_filtration_union h hG hi hsupp hoff _ Finset.sdiff_disjoint]

end PrimeMeasureTheory_1

open PrimeMeasureTheory_1

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j}
  (hG : Num_100 D η l j G) {d : ℕ}

include h hG

variable {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ)

include hφ

theorem chart_measure_eq_of_tail_zero (hd : ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0) :
    chart_measure_element D η l G φ = chart_reduction_value D η l G 1 φ d := by
  obtain ⟨g, i, t, hi, ht, hoff, -, hsupp, eventually_det_norm_controls_sum⟩ := exists_supported_etale_lift (j := j) hφ
  have key : ∀ e, (∀ i, e ≤ i → φ (Finsupp.single i 1) = 0) →
      chart_reduction_value D η l G 1 φ e = fiber_partial_filtration D η l G g i t := fun e he => invariant_spanning_family_kernel h hG hi hsupp hoff eventually_det_norm_controls_sum
    fun m hm => Finset.mem_range.2 (lt_of_not_ge fun hle => (ht m).1 hm (he m hle))
  have hex : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 := ⟨d, hd⟩
  rw [chart_measure_element, dite_eq_left_of_eq_true (eq_true hex), key _ hex.choose_spec, key d hd]

theorem chart_measure_supported_on_image : mem_polar_cone_1 (chart_measure_element D η l G φ) ∧ ∀ s : Finset ℕ, (∀ i ∉ s, φ (Finsupp.single i 1) = 0) →
    supported_on_variables (s.image fun i => sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (even_embedding i)) (chart_measure_element D η l G φ) := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 hφ.2
  obtain ⟨g, i, t, hi, ht, hoff, -, hsupp, eventually_det_norm_controls_sum⟩ := exists_supported_etale_lift (j := j) hφ
  have htd : t ⊆ Finset.range d :=
    fun m hm => Finset.mem_range.2 (lt_of_not_ge fun hle => (ht m).1 hm (hd m hle))
  rw [chart_measure_eq_of_tail_zero h hG hφ hd]
  refine ⟨?_, fun s hs => ?_⟩
  · have wed_100 := compatible_of_generated_action h hG (exists_bounded_weight_map d : finitary_linear_group.GeneratedFunctionAlgebra (1 : fib_100 p j) d)
    have hK : LinearMap.ker φ ⊓ period_map_absolute_value_bound p d ≤ period_map_absolute_value_bound p d := inf_le_right
    have := (polar_cone_add_smul_pair wed_100.1 ⟨(matrix_form_nonneg_of_bound h hG le_rfl).1, _, projective_reduction_compatibility h hG le_rfl⟩
      ⟨wed_100.2.1, _, wed_100.2.2.1⟩ (matrix_form_nonneg_of_bound h hG hK).1 (wed_100.2.2.2.1 _ d hK le_rfl) 1).2
    rwa [one_smul] at this
  · obtain ⟨h_loc_138, h_loc_5262⟩ := PrimeMeasureTheory_1.embedded_prime_parameter_bounds h hG hi hsupp
    have hc := (supported_box_cone_and_closed (X := W.M.F) (embedded_prime_indices (p ^ (j + 1)) even_embedding t)).1
    rw [invariant_spanning_family_kernel h hG hi hsupp hoff eventually_det_norm_controls_sum htd]
    exact (hc.box _ (hc.box _ (h_loc_138.supported_on_of_depends_on (finite_coordinate_projection_depends_on _)) _ (h_loc_5262.supported_on_of_depends_on (finite_coordinate_projection_depends_on _))) _
      (PrimeMeasureEstimates_1.supported_on_finite_coordinates _)).mono
      (Finset.image_subset_image fun m hm => not_not.1 fun hms => (ht m).1 hm (hs m hms))

theorem eventually_bilinear_form_eq_zero : ∀ᶠ d in atTop, matrix_family_bilinear_form (lifting_coefficient_condition G d) (chart_measure_element D η l G φ) = 0 := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  filter_upwards [eventually_ge_atTop d₀] with d hd
  rw [chart_measure_eq_of_tail_zero h hG hφ fun i hi => hd₀ i (hd.trans hi)]
  have wed_100 := compatible_of_generated_action h hG (exists_bounded_weight_map d : finitary_linear_group.GeneratedFunctionAlgebra (1 : fib_100 p j) d)
  have h_mem_1124 : Mri_100.weighted_witt_matrix_condition (reduction_coefficient G d) (fiber_measure_element D η l (1 : fib_100 p j) d) (lifting_coefficient_condition G d) := by
    rw [← residue_set_bot h hG]; exact wed_100.2.2.2.1 ⊥ d bot_le le_rfl
  have hp := wed_100.1.weighted_condition_iff_elimination.1 h_mem_1124
  unfold MetricCone.HomogeneousEliminationData at hp
  show matrix_family_bilinear_form (lifting_coefficient_condition G d) (projective_reduction_family G _ d ⊞₂ fiber_measure_element D η l (1 : fib_100 p j) d) = 0
  rw [wed_100.1.symm.pairing_box_add_of_opposite (wed_100.2.2.2.1 _ d inf_le_right le_rfl).symm h_mem_1124.symm, ← hp, reduction_coefficient, ← residue_set_bot h hG,
    (bilinear_form_eq_intersection_formula h hG bot_le inf_le_right).1, (bilinear_form_eq_intersection_formula h hG bot_le le_rfl).1, bot_inf_eq, bot_inf_eq]

omit hφ in
theorem chart_measure_even_embedding (i : ℕ) : chart_measure_element D η l G (Finsupp.lapply i) =
    G.up (j + 1) (even_coordinate_form (lie_preservation_equations i)) ⊞₂ (val_166 D η l j (even_coordinate_form (lie_preservation_equations i)) ⊞₂ (fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i).exi_106 W) := by
  have hφ : etale_chart_condition p (Finsupp.lapply i : CommonFormallyEtaleHypersurfaceChart p) :=
    ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single i 1),
      eventually_atTop.2 ⟨i + 1, fun n hn => by simp [e, show n ≠ i by omega]⟩⟩
  obtain ⟨g, i', t, hi', ht, hoff, hfr, hsupp, eventually_det_norm_controls_sum⟩ := exists_supported_etale_lift (j := j) hφ
  obtain rfl : t = {i} := by
    ext m; rw [ht m, Finset.mem_singleton]; simp [Finsupp.single_apply, eq_comm]
  obtain rfl : i = i' := (Finset.mem_singleton.1 hi').symm
  rw [chart_measure_eq_of_tail_zero h hG hφ (d := i + 1) fun n hn => by simp [show n ≠ i by omega],
    invariant_spanning_family_kernel h hG hi' hsupp hoff eventually_det_norm_controls_sum
      (Finset.singleton_subset_iff.2 (Finset.self_mem_range_succ i))]
  have hU : siegel_uniformization_1 (even_coordinate_form (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p j)) := by simpa [exists_fraction_of_adjoin_eq] using siegel_uniformization_of_fibre (1 : fib_100 p j) i
  have h_linIndep_45 : DependsOn (even_coordinate_form (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p j)) (embedded_prime_indices (p ^ (j + 1)) even_embedding {i} : Set prime_measure_index) :=
    depends_on_reindexed_support even_embedding Finsupp.support_single_subset
  rw [show (fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i).exi_106 W = finite_coordinate_element W (embedded_prime_indices (p ^ (j + 1)) even_embedding {i}) by
      rw [FilteredNilpotentGenerators.exi_106, fiber_nilpotent_generators_1, map_one, one_smul, embedded_prime_indices, Finset.image_singleton],
    coordinate_add_assoc ((hG.lifted_filtration_properties h j.le_succ).1.eqv.exists_base_coordinates_of_galois_stable_line hU |>.supported_on_of_depends_on h_linIndep_45)
      ((det_restriction_mem_of_eigenvalues h hG hU).2.supported_on_of_depends_on h_linIndep_45),
    fiber_partial_filtration, finset_sum_character_singleton, finset_sum_character_singleton, conditional_lift_of_not G (not_not.2 rfl), hfr]
  rfl

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
