module

public import P.SmallRangeOfAbsoluteValueBound_M03764

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
export _root_.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators (uniform_polynomial_criterion)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
export _root_.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels (extracted_indices_satisfy_generator_condition)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.bou_100
export _root_.Ari_102.PrimeLocalAnalysis.bou_100 (exists_common_exceptional_integer)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.bou_100
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.BoxCone
export _root_.Ari_102.PrimeLocalAnalysis.BoxCone (prime_power_fiber_scaling_finset_sum)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.BoxCone
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (exists_pairing_cone_subset_polar uniformized_polar_family_bound)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1.AdmissiblePolarPair
export _root_.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1.AdmissiblePolarPair (symm)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1.AdmissiblePolarPair
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1
export _root_.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1 (admissible_polar_pair_zero)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1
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

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j d : ℕ}

namespace PrimeMeasureTheory_1
open _root_.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1

theorem elimination_data_of_supported_on [W.IsDense] {I : Finset prime_measure_index} {y : W.M.F} (hy : supported_on_variables I y) :
    MetricCone.HomogeneousEliminationData (finite_coordinate_element W I) (witt_lift_matrix_condition W (fin_110 I)) y := by
  have hk := FilteredNilpotentGenerators.weighted_condition_of_power_series (W := W) (evaluation_iff_supported_on_variables.2 hy)
  rw [top_eq_projection_matrix, extracted_element_eq_coordinate] at hk
  exact ((finite_coordinate_compatible_pair I).weighted_condition_iff_elimination.1 hk).symm

theorem low_term_cancel (I : Finset prime_measure_index) : finite_coordinate_element W I ⊞₂ witt_lift_matrix_condition W (fin_110 I) = 0 :=
  (finite_coordinate_compatible_pair I).symm

theorem coordinate_add_assoc [W.IsDense] {I : Finset prime_measure_index} {x y : W.M.F} (hx : supported_on_variables I x)
    (hy : supported_on_variables I y) : x ⊞₂ (y ⊞₂ finite_coordinate_element W I) = x ⊞₂ y ⊞₂ finite_coordinate_element W I :=
  (MetricCone.HomogeneousEliminationData.indep_pair_reassoc (low_term_cancel I) (elimination_data_of_supported_on hx) (elimination_data_of_supported_on hy)).symm

theorem finite_coordinate_element_add {g : fib_100 p j} (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {i : ℕ} (hi : i < d) : (fiber_nilpotent_generators_1 even_embedding g i).exi_106 W =
    prime_power_fiber_scaling_finset_sum ((Finset.range d).erase i) (fun i' => witt_lift_matrix_condition W (even_coordinate_form (exists_fraction_of_adjoin_eq g i'))) ⊞₂
      finite_coordinate_element W (prime_measure_indices (p ^ (j + 1)) even_embedding d) := by
  have hq := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)
  have hdis : Disjoint ({sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (even_embedding i)} : Finset prime_measure_index)
      (embedded_prime_indices (p ^ (j + 1)) even_embedding ((Finset.range d).erase i)) := by
    rw [Finset.disjoint_singleton_left, embedded_prime_indices, Finset.mem_image]
    rintro ⟨a, ha, e⟩
    exact (Finset.mem_erase.1 ha).1 (even_embedding.injective (by simpa [sum_sq_norm_inner_matrix_mul_vec_eq] using congrArg Prod.snd e))
  have h_loc_23147 : ({sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (even_embedding i)} : Finset prime_measure_index) ∪
      embedded_prime_indices (p ^ (j + 1)) even_embedding ((Finset.range d).erase i) = prime_measure_indices (p ^ (j + 1)) even_embedding d := by
    rw [← Finset.insert_eq, prime_measure_indices]
    conv_rhs => rw [← Finset.insert_erase (Finset.mem_range.2 hi)]
    rw [Finset.image_insert]
  show (lie_representation_of_adjoint_generation _ even_embedding g) • finite_coordinate_element W {sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (even_embedding i)} = _
  rw [finite_coordinate_union_eq hdis, h_loc_23147, smul_box_add, gram_valuation_matrix_condition]
  exact congrArg _ (PrimeMeasureEstimates_1.renaming_fixes_coordinate_element (renaming_of_generated_algebra even_embedding hq hg))

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j}
  (hG : Num_100 D η l j G) {g : fib_100 p j}

include h hG

theorem det_restriction_mem_of_eigenvalues {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L) :
    mem_polar_cone_1 (val_166 D η l j L) ∧ bou_100 L (val_166 D η l j L) :=
  ⟨(Num_100.invariant_valuation_filtration h hG).preserved_under_nonneg_shift L hL, Eqv.exists_base_coordinates_of_galois_stable_line (Num_100.invariant_valuation_filtration h hG).eqv hL⟩

theorem successor_polar_pair {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L) : AdmissiblePolarPair L (reduction_compatible_succ G L) (val_166 D η l j L) :=
  ⟨(Num_100.filtration_assignment_equivariant h hG).preserved_under_nonneg_shift L hL, (det_restriction_mem_of_eigenvalues h hG hL).1,
    by rw [Num_100.measure_decomposition h hG hL]; exact equivariant_valuation_assignment.preserved_under_nonneg_shift L hL, Eqv.exists_base_coordinates_of_galois_stable_line (Num_100.filtration_assignment_equivariant h hG).eqv hL,
    (det_restriction_mem_of_eigenvalues h hG hL).2⟩

theorem even_embedding_projection (g : fib_100 p j) (s : Finset ℕ) {t : Finset ℕ}
    (ht : ∀ i ∈ s, (exists_fraction_of_adjoin_eq g i).support ⊆ t) :
    mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum s fun i => val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) ∧
      bou_100 (fin_110 (embedded_prime_indices (p ^ (j + 1)) even_embedding t)) (prime_power_fiber_scaling_finset_sum s fun i => val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) :=
  ⟨(finset_sum_pairing_identities (linear_independent_reduced_pair g s) fun i _ => AdmissiblePolarPair.symm (successor_polar_pair h hG (siegel_uniformization_of_fibre g i))).1,
    BoxCone.prime_power_fiber_scaling_finset_sum (box_cone_and_is_closed_of_bounded_parameters _).1 fun i hi =>
      bou_100.mono (det_restriction_mem_of_eigenvalues h hG (siegel_uniformization_of_fibre g i)).2 (trace_bound_observable_of_projection (depends_on_reindexed_support even_embedding (ht i hi)))⟩

theorem reduction_succ_sum_expansion (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) :
    reduction_coefficient G d = prime_power_fiber_scaling_finset_sum (Finset.range d) fun i => reduction_compatible_succ G (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) := by
  show projective_reduction_family G (period_map_absolute_value_bound p d) d = _
  rw [index_eq_of_invariant_span h hG (invariant_spanning_family_of_generation hg), character_sum_eq_range]
  exact finset_sum_character_congr_1 fun i hi => congrFun (conditional_eq_of_true G hi) _

theorem valuation_matrix_projection_1 (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) :
    reduction_coefficient G d ⊞₂ prime_power_fiber_scaling_finset_sum (Finset.range d) (fun i => val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) =
      witt_lift_matrix_condition W (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d)) := by
  rw [reduction_succ_sum_expansion h hG hg, gram_form_valuation_condition even_embedding hg,
    (finset_sum_pairing_identities (linear_independent_reduced_pair g _) fun i _ => successor_polar_pair h hG (siegel_uniformization_of_fibre g i)).2.2]
  exact finset_sum_character_congr_1 fun i _ => Num_100.measure_decomposition h hG (siegel_uniformization_of_fibre g i)

theorem projective_reduction_compatibility {AnalyticParametrization : Submodule (ZMod p) (finite_coordinate_space p)} (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d) :
    supported_on_variables (prime_measure_indices (p ^ (j + 1)) even_embedding d) (projective_reduction_family G AnalyticParametrization d) :=
  bou_100.supported_on_of_depends_on (matrix_form_nonneg_of_bound h hG hB).2.1 (finite_coordinate_projection_depends_on _)

end PrimeMeasureTheory_1

open PrimeMeasureTheory_1

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j}
  (hG : Num_100 D η l j G)

include h hG

private theorem even_coordinate_lift_1 {n : ℕ} (hn : d ≤ n) :
    FilteredNilpotentGenerators.uniform_polynomial_criterion W (FilteredNilpotentGenerators.extract_weighted_indices (prime_measure_indices (p ^ (j + 1)) even_embedding d)) (G.up (j + 1) (even_coordinate_form (lie_preservation_equations n))) := by
  have hU : siegel_uniformization_1 (even_coordinate_form (lie_preservation_equations (p := p) (j := j) n)) :=
    uniformization_of_reduction_ne_zero (by rw [reduce_lie_equation]; exact Finsupp.single_ne_zero.2 one_ne_zero)
  refine bou_100.exists_common_exceptional_integer (Eqv.exists_base_coordinates_of_galois_stable_line (Num_100.lifted_filtration_properties h hG j.le_succ).1.eqv hU)
    (FiniteMeasureModels.extracted_indices_satisfy_generator_condition ?_ (depends_on_reindexed_support even_embedding (s := {n}) ?_))
  · simp only [prime_measure_indices, embedded_prime_indices, Finset.disjoint_left, Finset.mem_image, Finset.mem_range,
      Finset.mem_singleton]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, rfl, e⟩
    have := even_embedding.injective (by simpa [sum_sq_norm_inner_matrix_mul_vec_eq] using congrArg Prod.snd e)
    omega
  · rw [lie_preservation_equations]; exact Finsupp.support_single_subset

theorem compatible_of_generated_action {g : fib_100 p j} (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) :
    Mri_100.compatible_ring_filtrations (reduction_coefficient G d) (fiber_measure_element D η l g d) ∧ mem_polar_cone_1 (fiber_measure_element D η l g d) ∧
    supported_on_variables (prime_measure_indices (p ^ (j + 1)) even_embedding d) (fiber_measure_element D η l g d) ∧
    (∀ AnalyticParametrization d', AnalyticParametrization ≤ period_map_absolute_value_bound p d → d ≤ d' → Mri_100.weighted_witt_matrix_condition (reduction_coefficient G d) (fiber_measure_element D η l g d) (projective_reduction_family G AnalyticParametrization d')) ∧
    ∀ a : weighted_polynomial_submodule_of_lattice_pairs p j, reduce_finsupp_mod_prime a ≠ 0 → a.support ⊆ Finset.range d →
      Mri_100.weighted_witt_matrix_condition (reduction_coefficient G d) (fiber_measure_element D η l g d) (G.up (j + 1) (even_coordinate_form a)) := by
  obtain ⟨h_le_1955, h_loc_5262⟩ :=
    even_embedding_projection h hG g (Finset.range d) fun i hi => hg.2 i (Finset.mem_range.1 hi)
  have h_loc_1837 : mem_polar_cone_1 (reduction_coefficient G d) ∧ (FilteredNilpotentGenerators.extract_weighted_indices (prime_measure_indices (p ^ (j + 1)) even_embedding d)).power_series_evaluation_condition (reduction_coefficient G d) :=
    ⟨(matrix_form_nonneg_of_bound h hG le_rfl).1, evaluation_iff_supported_on_variables.2 (projective_reduction_compatibility h hG le_rfl)⟩
  have hc := power_series_map_of_derivations h_loc_1837 ⟨h_le_1955, evaluation_iff_supported_on_variables.2 (bou_100.supported_on_of_depends_on h_loc_5262 (finite_coordinate_projection_depends_on _))⟩
    (by rw [top_eq_projection_matrix]; exact valuation_matrix_projection_1 h hG hg)
  rw [extracted_element_eq_coordinate, top_eq_projection_matrix] at hc; obtain ⟨h_loc_8599, hN, hon, h_le_267⟩ := hc
  refine ⟨h_loc_8599, hN, evaluation_iff_supported_on_variables.1 hon, fun AnalyticParametrization d' hB hd => ?_, fun a ha hs => ?_⟩
  · induction d', hd using Nat.le_induction with
    | base => exact (h_le_267 _ (evaluation_iff_supported_on_variables.2 (projective_reduction_compatibility h hG hB))).2 (by
        rw [projective_reduction_form h hG hB]; linarith [(matrix_form_nonneg_of_bound h hG hB).2.2 _ ⟨_, h_loc_5262⟩])
    | succ n hn ih =>
      rw [even_coordinate_lift h hG (hB.trans (absolute_value_bound_mono hn))]
      exact h_loc_8599.weighted_matrix_condition_add_2 ih (pair_vanishing_of_compatible h_loc_8599 h_loc_1837 ⟨hN, hon⟩ (even_coordinate_lift_1 h hG hn)).1
  obtain ⟨g', s', i, eventually_det_norm_controls_sum, hi, rfl⟩ :=
    exists_invariant_spanning_family (bot_le : (⊥ : Submodule (ZMod p) (finite_coordinate_space p)) ≤ period_map_absolute_value_bound p d) ha hs
  have height_linear_forms_le := Num_100.lifted_filtration_properties h hG j.le_succ
  have h_mem_1629 := siegel_uniformization_of_fibre g' i
  have hfix : bou_100 (even_coordinate_form (exists_fraction_of_adjoin_eq g' i)) (ReductionCompatible.up (j + 1) G (even_coordinate_form (exists_fraction_of_adjoin_eq g' i))) := Eqv.exists_base_coordinates_of_galois_stable_line height_linear_forms_le.1.eqv h_mem_1629
  refine (h_le_267 _ (evaluation_iff_supported_on_variables.2 (bou_100.supported_on_of_depends_on hfix (depends_on_reindexed_support even_embedding hs)))).2 ?_
  have htop : MetricCone.matrix_family_bilinear_form (ReductionCompatible.up (j + 1) G (even_coordinate_form (exists_fraction_of_adjoin_eq g' i))) (witt_lift_matrix_condition W (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d))) =
      j * det_scaled_evaluations_eq_smul η := by
    rw [gram_form_valuation_condition even_embedding eventually_det_norm_controls_sum.1, matrix_family_pairing_comm,
      (pairing_sum_character (linear_independent_reduced_pair g' (Finset.range d))
        (fun i' _ => ⟨equivariant_valuation_assignment.preserved_under_nonneg_shift _ (siegel_uniformization_of_fibre g' i'), Eqv.exists_base_coordinates_of_galois_stable_line equivariant_valuation_assignment.eqv (siegel_uniformization_of_fibre g' i')⟩)
        (Finset.mem_range.2 hi) (AdmissiblePolarPair.symm (admissible_polar_pair_of_bounded h_mem_1629 ⟨height_linear_forms_le.1.preserved_under_nonneg_shift _ h_mem_1629, hfix⟩))).1]
    exact height_linear_forms_le.2.2.2.2.1 _ h_mem_1629
  have wed_100 : MetricCone.matrix_family_bilinear_form (reduction_coefficient G d) (ReductionCompatible.up (j + 1) G (even_coordinate_form (exists_fraction_of_adjoin_eq g' i))) = j * det_scaled_evaluations_eq_smul η :=
    period_pairing_successor h hG le_rfl ha hs
  rw [htop, matrix_family_pairing_comm _ (reduction_coefficient G d), wed_100]
  linarith [bilinear_form_nonneg_of_equivariant height_linear_forms_le.1 height_linear_forms_le.2.1 h_mem_1629 (⟨_, h_loc_5262⟩ : admissible_parameter _)]

theorem PrimeMeasureTheory_1.reduction_coefficient_compatibility {g : fib_100 p j} (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {i : ℕ} (hi : i < d) :
    ∃ c : W.M.F, bou_100 (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d)) c ∧
      reduction_compatible_succ G (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) ⊞₂ (fiber_nilpotent_generators_1 even_embedding g i).exi_106 W =
        (reduction_coefficient G d ⊞₂ c) ⊞₂ finite_coordinate_element W (prime_measure_indices (p ^ (j + 1)) even_embedding d) := by
  have hfi := fun i' => successor_polar_pair h hG (siegel_uniformization_of_fibre g i')
  have h_loc_20356 : ∀ i' ∈ Finset.range d, ∀ x : W.M.F, bou_100 (even_coordinate_form (exists_fraction_of_adjoin_eq g i')) x →
      bou_100 (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d)) x := fun i' hi' x hx =>
    bou_100.mono hx (trace_bound_observable_of_projection (depends_on_reindexed_support even_embedding (hg.2 i' (Finset.mem_range.1 hi'))))
  let u := fun i' => if i' = i then reduction_compatible_succ G (even_coordinate_form (exists_fraction_of_adjoin_eq g i')) else witt_lift_matrix_condition W (even_coordinate_form (exists_fraction_of_adjoin_eq g i'))
  let c' := fun i' => if i' = i then 0 else val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq g i'))
  refine ⟨prime_power_fiber_scaling_finset_sum (Finset.range d) c', BoxCone.prime_power_fiber_scaling_finset_sum (box_cone_and_is_closed_of_bounded_parameters _).1 fun i' hi' => ?_, ?_⟩
  · dsimp only [c']; split_ifs
    exacts [(box_cone_and_is_closed_of_bounded_parameters _).1.zero, h_loc_20356 i' hi' _ (det_restriction_mem_of_eigenvalues h hG (siegel_uniformization_of_fibre g i')).2]
  obtain ⟨K, hK, h_le_6180, -⟩ := exists_pairing_cone_subset_polar (linear_independent_reduced_pair g (Finset.range d)) (x := fun a => u a) fun a => by
    dsimp only [u]; split_ifs
    exacts [⟨(hfi a).preserved_under_nonneg_shift, (hfi a).fix⟩,
      ⟨equivariant_valuation_assignment.preserved_under_nonneg_shift _ (siegel_uniformization_of_fibre g a), Eqv.exists_base_coordinates_of_galois_stable_line equivariant_valuation_assignment.eqv (siegel_uniformization_of_fibre g a)⟩]
  have h_mem_1598 := uniformized_polar_family_bound hK (Finset.notMem_erase i (Finset.range d)) (u := u) fun i' hi' =>
    h_le_6180 ⟨i', Finset.insert_erase (Finset.mem_range.2 hi) ▸ hi'⟩
  rw [Finset.insert_erase (Finset.mem_range.2 hi)] at h_mem_1598
  have hL : supported_on_variables (prime_measure_indices (p ^ (j + 1)) even_embedding d)
      (prime_power_fiber_scaling_finset_sum ((Finset.range d).erase i) fun i' => witt_lift_matrix_condition W (even_coordinate_form (exists_fraction_of_adjoin_eq g i'))) :=
    bou_100.supported_on_of_depends_on (BoxCone.prime_power_fiber_scaling_finset_sum (box_cone_and_is_closed_of_bounded_parameters _).1 fun i' hi' => h_loc_20356 i' (Finset.mem_of_mem_erase hi') _
      (Eqv.exists_base_coordinates_of_galois_stable_line equivariant_valuation_assignment.eqv (siegel_uniformization_of_fibre g i'))) (finite_coordinate_projection_depends_on _)
  rw [finite_coordinate_element_add hg hi,
    coordinate_add_assoc (bou_100.supported_on_of_depends_on (h_loc_20356 i (Finset.mem_range.2 hi) _ (hfi i).fix) (finite_coordinate_projection_depends_on _)) hL,
    reduction_succ_sum_expansion h hG hg,
    (finset_sum_pairing_identities (Z := fun i' => even_coordinate_form (exists_fraction_of_adjoin_eq g i')) (linear_independent_reduced_pair g (Finset.range d)) fun i' _ => ?_).2.2]
  · congr 1
    rw [show (prime_power_fiber_scaling_finset_sum ((Finset.range d).erase i) fun i' => witt_lift_matrix_condition W (even_coordinate_form (exists_fraction_of_adjoin_eq g i'))) =
        prime_power_fiber_scaling_finset_sum ((Finset.range d).erase i) u from
      finset_sum_character_congr_1 fun i' hi' => by simp [u, Finset.ne_of_mem_erase hi'],
      ← show u i = reduction_compatible_succ G (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) by simp [u], ← h_mem_1598]
    exact finset_sum_character_congr_1 fun i' _ => by by_cases e : i' = i <;>
      simp [u, c', e, MetricCone.binary_sum_comm _ (0 : W.M.F), MetricCone.zero_box_add_1,
        Num_100.measure_decomposition h hG (siegel_uniformization_of_fibre g i')]
  · dsimp only [c']; split_ifs
    exacts [admissible_polar_pair_zero (hfi i').preserved_under_nonneg_shift (hfi i').fix, successor_polar_pair h hG (siegel_uniformization_of_fibre g i')]

theorem projective_reduction_pairing_bound (g : fib_100 p j) (i : ℕ) :
    Mri_100.compatible_ring_filtrations (val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) (reduction_compatible_succ G (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) ⊞₂ (fiber_nilpotent_generators_1 even_embedding g i).exi_106 W) ∧
    ∀ᶠ d in atTop, ∀ AnalyticParametrization ≤ period_map_absolute_value_bound p d, matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d) (val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) = 0 ∧
      matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d) (reduction_compatible_succ G (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) ⊞₂ (fiber_nilpotent_generators_1 even_embedding g i).exi_106 W) = 0 := by
  have pairing_neg_left := successor_polar_pair h hG (siegel_uniformization_of_fibre g i)
  have pri_108 := (power_series_map_of_derivations ⟨pairing_neg_left.mem_polar_cone, pairing_neg_left.fix'.on (even_embedding_coordinate_form g i).ge⟩ ⟨pairing_neg_left.preserved_under_nonneg_shift, pairing_neg_left.fix.on (even_embedding_coordinate_form g i).ge⟩
      (by rw [MetricCone.binary_sum_comm, Num_100.measure_decomposition h hG (siegel_uniformization_of_fibre g i), (even_embedding_coordinate_form g i).top])).1
  refine ⟨pri_108, ?_⟩
  filter_upwards [finitary_linear_group.eventually_finitary_condition g, eventually_gt_atTop i] with d hg hi AnalyticParametrization hB
  have hz := matrix_form_nonneg_of_bound h hG hB
  have hnn : ∀ i' ∈ Finset.range d, 0 ≤ matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d) (val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq g i'))) :=
    fun i' _ => hz.2.2 _ ((det_restriction_mem_of_eigenvalues h hG (siegel_uniformization_of_fibre g i')).2.parameter_condition_of_local (even_embedding_coordinate_form g i').exists_column_choice_for_det_product)
  have hsum := sum_bilinear_form_le (projective_reduction_family G AnalyticParametrization d) (Finset.range d) fun i' => val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq g i'))
  have h2 := MetricCone.pairing_box_add_of_opposite (projective_reduction_family G AnalyticParametrization d) (reduction_coefficient G d)
    (prime_power_fiber_scaling_finset_sum (Finset.range d) fun i' => val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq g i')))
  rw [valuation_matrix_projection_1 h hG hg, projective_reduction_form h hG hB] at h2
  have ha := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (by linarith [Finset.sum_nonneg hnn]) i
    (Finset.mem_range.2 hi)
  refine ⟨ha, le_antisymm ?_ ?_⟩
  · have h3 := MetricCone.pairing_box_add_of_opposite (projective_reduction_family G AnalyticParametrization d) (val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq g i)))
      (reduction_compatible_succ G (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) ⊞₂ (fiber_nilpotent_generators_1 even_embedding g i).exi_106 W)
    rw [show _ ⊞₂ _ = (0 : W.M.F) from pri_108, MetricCone.bilinear_form_zero_right] at h3; linarith
  · obtain ⟨c, hc, e⟩ := reduction_coefficient_compatibility h hG hg hi
    have hVc : bou_100 (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d)) (reduction_coefficient G d ⊞₂ c) :=
      (box_cone_and_is_closed_of_bounded_parameters _).1.box _ (matrix_form_nonneg_of_bound h hG le_rfl).2.1 _ hc
    have hp := elimination_data_of_supported_on (W := W) (projective_reduction_compatibility h hG hB); unfold MetricCone.HomogeneousEliminationData at hp
    rw [e, MetricCone.HomogeneousEliminationData.pairing_box_add_of_opposite (low_term_cancel _) (elimination_data_of_supported_on (bou_100.supported_on_of_depends_on hVc (finite_coordinate_projection_depends_on _)))
      (elimination_data_of_supported_on (projective_reduction_compatibility h hG hB))]
    linarith [MetricCone.pairing_box_add_of_opposite (projective_reduction_family G AnalyticParametrization d) (reduction_coefficient G d) c, hz.2.2 c ⟨_, hc⟩, projective_reduction_form h hG hB]

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
