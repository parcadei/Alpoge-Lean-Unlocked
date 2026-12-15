module

public import P.LowTermCancel_M95674

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

namespace PrimeMeasureTheory_1
private def fiber_partial_filtration (D : CommonMeasureFamily W) (η l : ℝ) (G : ReductionCompatible W j) (g : fib_100 p j) (i : ℕ) (t : Finset ℕ) : W.M.F :=
  (prime_power_fiber_scaling_finset_sum t (fun a => field_range_le_of_ratios_generate G (a ≠ i) (even_coordinate_form (exists_fraction_of_adjoin_eq g a))) ⊞₂ prime_power_fiber_scaling_finset_sum t fun a => val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq 1 a))) ⊞₂
    finite_coordinate_element W (embedded_prime_indices (p ^ (j + 1)) even_embedding t)

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G) {g : fib_100 p j}
  {i : ℕ} {t : Finset ℕ}
include h hG
private theorem bounded_prime_coordinate_projection (hg : ∀ a, (exists_fraction_of_adjoin_eq g a).support ⊆ {a, i}) (hi : i ∈ t) :
    bou_100 (fin_110 (embedded_prime_indices (p ^ (j + 1)) even_embedding t)) (prime_power_fiber_scaling_finset_sum t fun a => field_range_le_of_ratios_generate G (a ≠ i) (even_coordinate_form (exists_fraction_of_adjoin_eq g a))) ∧
      bou_100 (fin_110 (embedded_prime_indices (p ^ (j + 1)) even_embedding t)) (prime_power_fiber_scaling_finset_sum t fun a => val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq 1 a))) :=
  ⟨(bounded_projected_parameters h hG g t _ fun a ha => (hg a).trans (Finset.insert_subset ha (by simpa using hi))).2,
    (even_embedding_projection h hG 1 t fun _ ha => Finsupp.support_single_subset.trans (by simpa using ha)).2⟩
private theorem fiber_partial_filtration_supported_on_indices (hg : ∀ a, (exists_fraction_of_adjoin_eq g a).support ⊆ {a, i}) (hi : i ∈ t) :
    supported_on_variables (embedded_prime_indices (p ^ (j + 1)) even_embedding t) (fiber_partial_filtration D η l G g i t) :=
  have cone := (supported_box_cone_and_closed (X := W.M.F) (embedded_prime_indices (p ^ (j + 1)) even_embedding t)).1
  cone.box _ (cone.box _ ((bounded_prime_coordinate_projection h hG hg hi).1.supported_on_of_depends_on (finite_coordinate_projection_depends_on _)) _
    ((bounded_prime_coordinate_projection h hG hg hi).2.supported_on_of_depends_on (finite_coordinate_projection_depends_on _))) _ (extracted_element_eq_coordinate (W := W) _ ▸ evaluation_iff_supported_on_variables.1 (FilteredNilpotentGenerators.power_series_evaluation_conditions _).2)
private theorem fiber_partial_filtration_insert (hg : ∀ a, (exists_fraction_of_adjoin_eq g a).support ⊆ {a, i}) (hi : i ∈ t) {a : ℕ} (ha : a ∉ t)
    (e : exists_fraction_of_adjoin_eq g a = lie_preservation_equations a) : fiber_partial_filtration D η l G g i (insert a t) = fiber_partial_filtration D η l G g i t := by
  obtain ⟨f₁, f₂⟩ := bounded_prime_coordinate_projection h hG hg hi
  have u : siegel_uniformization_1 (even_coordinate_form (lie_preservation_equations a : weighted_polynomial_submodule_of_lattice_pairs p j)) := siegel_uniformization_of_fibre 1 a
  have h_loc_17109 := successor_polar_pair h hG u
  have flat : finite_family_measure_condition (insert a t) fun a => val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq 1 a)) :=
    polar_family_of_bounded_parameters (Z := fun a => even_coordinate_form (exists_fraction_of_adjoin_eq 1 a)) (linear_independent_reduced_pair 1 _) fun a _ => det_restriction_mem_of_eigenvalues h hG (siegel_uniformization_of_fibre 1 a)
  have top : witt_lift_matrix_condition W (even_coordinate_form (lie_preservation_equations a : weighted_polynomial_submodule_of_lattice_pairs p j)) = witt_lift_matrix_condition W (fin_110 (embedded_prime_indices (p ^ (j + 1)) even_embedding {a})) := by
    rw [finite_projection_matrix_condition, finset_sum_character_singleton, even_coordinate_form, gram_single_eq, ← (factorial_exp_bound_spec (effective_bound_of_prime_power_window p j) _).top, top_eq_projection_matrix]
  have names : embedded_prime_indices (p ^ (j + 1)) even_embedding (insert a t) = embedded_prime_indices (p ^ (j + 1)) even_embedding t ∪ embedded_prime_indices (p ^ (j + 1)) even_embedding {a} := by
    rw [← Finset.image_union, Finset.union_comm, ← Finset.insert_eq]
  have h_loc_3098 := (((box_cone_and_is_closed_of_bounded_parameters _).1.box _ f₁ _ f₂).supported_on_of_depends_on (finite_coordinate_projection_depends_on _)).mono (names.ge.trans' Finset.subset_union_left)
  have h_loc_11235 := ((bounded_parameter_set_of_loc (W := W) ⟨_, finite_coordinate_projection_depends_on _⟩).supported_on_of_depends_on (finite_coordinate_projection_depends_on _)).mono
    (names.ge.trans' Finset.subset_union_right)
  rw [fiber_partial_filtration, fiber_partial_filtration, (fiber_family_condition h hG g _ (· ≠ i)).insert_least_update ha, flat.insert_least_update ha,
    conditional_eq_of_true G (c := a ≠ i) fun e => ha (e ▸ hi), e,
    show exists_fraction_of_adjoin_eq (1 : fib_100 p j) a = lie_preservation_equations a from rfl,
    (polar_cone_of_indep (even_embedding_coordinate_projection ha) h_loc_17109.preserved_under_nonneg_shift h_loc_17109.mem_polar_cone h_loc_17109.box h_loc_17109.fix h_loc_17109.fix' f₁ f₂).2.2, hG.measure_decomposition h u, top,
    binary_sum_comm (witt_lift_matrix_condition W _), ← coordinate_add_assoc h_loc_3098 h_loc_11235, names, ← finite_coordinate_union_eq (disjoint_embedded_prime_indices (by simpa using ha))]
private theorem fiber_partial_filtration_congr (hg : ∀ a, (exists_fraction_of_adjoin_eq g a).support ⊆ {a, i}) (hi : i ∈ t) (e : ∀ a ∉ t, exists_fraction_of_adjoin_eq g a = lie_preservation_equations a)
    {t' : Finset ℕ} (ht : t ⊆ t') : fiber_partial_filtration D η l G g i t' = fiber_partial_filtration D η l G g i t := by
  rw [← Finset.union_eq_right.2 ht]
  clear ht
  induction t' using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert a r _ ih =>
    rw [Finset.union_insert]
    by_cases ha : a ∈ t ∪ r
    · rw [Finset.insert_eq_of_mem ha, ih]
    · rw [fiber_partial_filtration_insert h hG hg (Finset.mem_union_left r hi) ha (e a fun ha' => ha (Finset.mem_union_left r ha')), ih]

private theorem exists_sparse_coordinate_expansion {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) : ∃ (g : fib_100 p j) (i : ℕ) (t : Finset ℕ), i ∈ t ∧
    (∀ a, a ∈ t ↔ φ (Finsupp.single a 1) ≠ 0) ∧ exists_fraction_of_adjoin_eq g i = lie_preservation_equations i ∧ (∀ a, (exists_fraction_of_adjoin_eq g a).support ⊆ {a, i}) ∧
    ∀ d, (∀ a, d ≤ a → φ (Finsupp.single a 1) = 0) → chart_reduction_value D η l G 1 φ d = fiber_partial_filtration D η l G g i t := by
  obtain ⟨g, i, t, hi, ht, off, self, supp, ad⟩ := exists_supported_etale_lift (j := j) hφ
  refine ⟨g, i, t, hi, ht, self, supp, fun d hd => ?_⟩
  have sub : t ⊆ Finset.range d := fun a ha => Finset.mem_range.2 (lt_of_not_ge fun hda => (ht a).1 ha (hd a hda))
  have z : projective_reduction_family G (LinearMap.ker φ ⊓ period_map_absolute_value_bound p d) d = prime_power_fiber_scaling_finset_sum (Finset.range d) fun a => field_range_le_of_ratios_generate G (a ≠ i) (even_coordinate_form (exists_fraction_of_adjoin_eq g a)) :=
    (index_eq_of_invariant_span h hG (ad d sub)).trans (finset_sum_character_congr_1 fun a ha => if_congr (by simp [ha]) rfl rfl)
  obtain ⟨f₁, f₂⟩ := bounded_prime_coordinate_projection h hG supp (sub hi)
  rw [← fiber_partial_filtration_congr h hG supp hi off sub, chart_reduction_value, z, fiber_measure_element, fiber_partial_filtration]
  exact coordinate_add_assoc (f₁.supported_on_of_depends_on (finite_coordinate_projection_depends_on _)) (f₂.supported_on_of_depends_on (finite_coordinate_projection_depends_on _))
end PrimeMeasureTheory_1
open PrimeMeasureTheory_1

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G) {d : ℕ}
include h hG
variable {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ)
include hφ
theorem chart_measure_eq_of_tail_zero (hd : ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0) : chart_measure_element D η l G φ = chart_reduction_value D η l G 1 φ d := by
  obtain ⟨g, i, t, -, -, -, -, e⟩ := exists_sparse_coordinate_expansion h hG hφ
  have ex : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 := ⟨d, hd⟩
  rw [chart_measure_element, dite_eq_left ex, e _ ex.choose_spec, e d hd]
theorem chart_measure_supported_on_image : mem_polar_cone_1 (chart_measure_element D η l G φ) ∧ ∀ s : Finset ℕ, (∀ i ∉ s, φ (Finsupp.single i 1) = 0) →
    supported_on_variables (s.image fun i => sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (even_embedding i)) (chart_measure_element D η l G φ) := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 hφ.2
  rw [chart_measure_eq_of_tail_zero h hG hφ hd]
  refine ⟨?_, fun s hs => ?_⟩
  · obtain ⟨adj_100, preserved_under_nonneg_shift, on, the_104, -⟩ := compatible_of_generated_action h hG (exists_bounded_weight_map d)
    simpa [chart_reduction_value] using (polar_cone_add_smul_pair adj_100 ⟨(matrix_form_nonneg_of_bound h hG le_rfl).1, _, projective_reduction_compatibility h hG le_rfl⟩ ⟨preserved_under_nonneg_shift, _, on⟩
      (matrix_form_nonneg_of_bound h hG inf_le_right).1 (the_104 (LinearMap.ker φ ⊓ period_map_absolute_value_bound p d) d inf_le_right le_rfl) 1).2
  · obtain ⟨g, i, t, hi, ht, -, supp, e⟩ := exists_sparse_coordinate_expansion h hG hφ
    rw [e d hd]
    exact (fiber_partial_filtration_supported_on_indices h hG supp hi).mono (Finset.image_subset_image fun a ha => not_not.1 (mt (hs a) ((ht a).1 ha)))
theorem eventually_bilinear_form_eq_zero : ∀ᶠ d in atTop, matrix_family_bilinear_form (lifting_coefficient_condition G d) (chart_measure_element D η l G φ) = 0 := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  filter_upwards [eventually_ge_atTop d₀] with d hd
  obtain ⟨adj_100, -, -, the_104, -⟩ := compatible_of_generated_action h hG (exists_bounded_weight_map d)
  have par : ∀ AnalyticParametrization ≤ period_map_absolute_value_bound p d, MetricCone.HomogeneousEliminationData (fiber_measure_element D η l 1 d) (reduction_coefficient G d) (projective_reduction_family G AnalyticParametrization d) := fun AnalyticParametrization hB =>
    MetricCone.HomogeneousEliminationData.symm ((adj_100.filtration_split_iff _).1 (the_104 AnalyticParametrization d hB le_rfl))
  have bot := par ⊥ bot_le
  rw [chart_measure_eq_of_tail_zero h hG hφ fun i hi => hd₀ i (hd.trans hi), chart_reduction_value, ← residue_set_bot h hG,
    MetricCone.HomogeneousEliminationData.pairing_box_add_of_opposite ((binary_sum_comm _ _).trans adj_100) (par _ inf_le_right) bot, (bilinear_form_eq_intersection_formula h hG bot_le inf_le_right).1]
  rw [MetricCone.HomogeneousEliminationData, reduction_coefficient, (bilinear_form_eq_intersection_formula h hG bot_le le_rfl).1] at bot
  rw [bot_inf_eq] at bot ⊢
  linarith
omit hφ in
theorem chart_measure_even_embedding (i : ℕ) : chart_measure_element D η l G (Finsupp.lapply i) =
    G.up (j + 1) (even_coordinate_form (lie_preservation_equations i)) ⊞₂ (val_166 D η l j (even_coordinate_form (lie_preservation_equations i)) ⊞₂ (fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i).exi_106 W) := by
  have val : ∀ a, (Finsupp.lapply i : CommonFormallyEtaleHypersurfaceChart p) (Finsupp.single a 1) ≠ 0 ↔ a = i := fun a => by
    simp [Finsupp.single_apply]
  have nonproportional_of_distinct_unit_residues : ∀ a, i + 1 ≤ a → (Finsupp.lapply i : CommonFormallyEtaleHypersurfaceChart p) (Finsupp.single a 1) = 0 := fun a ha =>
    not_not.1 (mt (val a).1 (by omega))
  have hφ : etale_chart_condition p (Finsupp.lapply i) :=
    ⟨fun e => (val i).2 rfl (by rw [e, LinearMap.zero_apply]), eventually_atTop.2 ⟨i + 1, nonproportional_of_distinct_unit_residues⟩⟩
  obtain ⟨g, i', t, hi, ht, self, supp, e⟩ := exists_sparse_coordinate_expansion h hG hφ
  obtain rfl : i' = i := (val i').1 ((ht i').1 hi)
  obtain rfl : t = {i'} := Finset.ext fun a => by rw [ht, val, Finset.mem_singleton]
  obtain ⟨f₁, f₂⟩ := bounded_prime_coordinate_projection h hG supp hi
  rw [chart_measure_eq_of_tail_zero h hG hφ nonproportional_of_distinct_unit_residues, e _ nonproportional_of_distinct_unit_residues, fiber_partial_filtration, ← coordinate_add_assoc (f₁.supported_on_of_depends_on (finite_coordinate_projection_depends_on _)) (f₂.supported_on_of_depends_on (finite_coordinate_projection_depends_on _)),
    finset_sum_character_singleton, finset_sum_character_singleton, conditional_lift_of_not G (by simp), self, embedded_prime_indices, Finset.image_singleton, FilteredNilpotentGenerators.exi_106, fiber_nilpotent_generators_1, map_one,
    one_smul]
  rfl

end Ari_102.PrimeLocalAnalysis
