module

public import P.FieldRangeLeOfRatiosGenerate_M51269

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
export _root_.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators (Is preserved_under_nonneg_shift power_series_evaluation_conditions top residue_reindex_of_coordinate_agreement)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators.Is
export _root_.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators.Is (exists_column_choice_for_det_product top)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators.Is
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (admissible_parameter exists_independent_subset_rank_bound algebraic_independent_of_adjoin_eq_top factorial_exp_bound_spec valuation_projection_union siegel_uniformization_of_reduction)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1
export _root_.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1 (AdmissiblePolarPair admissible_polar_pair_self exists_bounded_weight_map finset_sum_pairing_identities pairing_sum_character)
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

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

namespace PrimeMeasureTheory_1
open _root_.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1

abbrev embedded_prime_indices (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset prime_measure_index := s.image fun l => sum_sq_norm_inner_matrix_mul_vec_eq q (ι l)

theorem factorial_exp_bound_comp_injective (q : ℕ) (ι : ℕ ↪ ℕ) : Function.Injective fun l => sum_sq_norm_inner_matrix_mul_vec_eq q (ι l) :=
  fun _ _ e => ι.injective (congrArg Prod.snd e)

theorem disjoint_embedded_prime_indices {q : ℕ} {ι : ℕ ↪ ℕ} {s t : Finset ℕ} (h : Disjoint s t) :
    Disjoint (embedded_prime_indices q ι s) (embedded_prime_indices q ι t) :=
  (Finset.disjoint_image (factorial_exp_bound_comp_injective q ι)).2 h

theorem depends_on_reindexed_support {q : ℕ} (ι : ℕ ↪ ℕ) {a : ℕ →₀ ZMod q} {s : Finset ℕ}
    (h : a.support ⊆ s) : DependsOn (gram_form_eq_quadratic_of_sum q ι a) (embedded_prime_indices q ι s : Set prime_measure_index) := fun _ _ e =>
  Finsupp.sum_congr fun l hl => by
    simp only [exists_geometric_bound_of_generators]; rw [e _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h hl)))]

theorem trace_bound_observable_of_projection {Γ : Type} {Z : characteristic_locus → Γ} {I : Finset prime_measure_index} (h : DependsOn Z (I : Set prime_measure_index)) :
    observable_relation Z (fin_110 I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩

theorem finite_coordinate_projection_depends_on (I : Finset prime_measure_index) : DependsOn (fin_110 I) (I : Set prime_measure_index) :=
  fun _ _ e => funext fun n => e n n.2

theorem top_eq_projection_matrix (I : Finset prime_measure_index) : (FilteredNilpotentGenerators.extract_weighted_indices I).top W = witt_lift_matrix_condition W (fin_110 I) := rfl

theorem extracted_element_eq_coordinate (I : Finset prime_measure_index) : (FilteredNilpotentGenerators.extract_weighted_indices I).exi_106 W = finite_coordinate_element W I :=
  one_smul _ _

theorem evaluation_iff_supported_on_variables {I : Finset prime_measure_index} {y : W.M.F} : (FilteredNilpotentGenerators.extract_weighted_indices I).power_series_evaluation_condition y ↔ supported_on_variables I y := by
  show supported_on_variables I ((1 : residue_coordinate_space)⁻¹ • y) ↔ _
  rw [inv_one, one_smul]

theorem exists_fixed_coordinate_projection {γ : residue_coordinate_space} {I : Finset prime_measure_index} (h : Renaming γ.1 I) :
    γ • witt_lift_matrix_condition W (fin_110 I) = witt_lift_matrix_condition W (fin_110 I) ∧ γ • finite_coordinate_element W I = finite_coordinate_element W I :=
  ⟨(FilteredNilpotentGenerators.residue_reindex_of_coordinate_agreement ⟨γ, I⟩).symm.trans (congrArg (fun Y => W.F (configuration_space.F Y)) h.move_prefix_image.1),
    (FilteredNilpotentGenerators.counterexample_condition_congr (B := ⟨γ, I⟩) (B' := FilteredNilpotentGenerators.extract_weighted_indices I) h.move_prefix_image.2).trans (one_smul _ _)⟩

theorem action_on_quadratic_coordinates {x : ReductionCompatible W (j + 1)} (hx : Eqv x) (ι : ℕ ↪ ℕ) (g : fib_100 p j) {a : weighted_polynomial_submodule_of_lattice_pairs p j}
    (ha : siegel_uniformization_1 (gram_form_eq_quadratic_of_sum _ ι a)) : lie_representation_of_adjoint_generation _ ι g • x (gram_form_eq_quadratic_of_sum _ ι a) = x (gram_form_eq_quadratic_of_sum _ ι (g.1 a)) := by
  rw [hx _ _ ha, residue_coordinate_equivariance ι (effective_bound_of_prime_power_window p j)]

theorem uniformization_reindexed_fiber (ι : ℕ ↪ ℕ) (g : fib_100 p j) (l : ℕ) : siegel_uniformization_1 (gram_form_eq_quadratic_of_sum _ ι (exists_fraction_of_adjoin_eq g l)) :=
  (joint_iff_marginals_and_independence.1 (siegel_uniformization_of_reduction ι (fun _ : Unit => exists_fraction_of_adjoin_eq g l)
    (linearIndependent_unique_iff.2 (reduce_fiber_coordinate_ne_zero g l)))).1 ()

theorem reindex_gram_form_condition (ι : ℕ ↪ ℕ) (g : fib_100 p j) (l : ℕ) :
    (fiber_nilpotent_generators_1 ι g l).top W = witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum _ ι (exists_fraction_of_adjoin_eq g l)) := by
  have hc := factorial_exp_bound_spec (effective_bound_of_prime_power_window p j) (ι l)
  rw [FilteredNilpotentGenerators.residue_reindex_of_coordinate_agreement]; show lie_representation_of_adjoint_generation _ ι g • witt_lift_matrix_condition W (fin_110 {sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (ι l)}) = _
  rw [(top_eq_projection_matrix (W := W) _).symm.trans (FilteredNilpotentGenerators.Is.top hc), smul_local_observable _ (FilteredNilpotentGenerators.Is.exists_column_choice_for_det_product hc),
    ← gram_single_eq, residue_coordinate_equivariance ι (effective_bound_of_prime_power_window p j)]

private theorem singleton_projection_fold {K : Type} [Field K] {W : NormalizedMeasureAction K} (q : ℕ) (ι : ℕ ↪ ℕ) :
    ∀ L : List ℕ, L.Nodup → witt_lift_matrix_condition W (fin_110 (L.toFinset.image fun l => sum_sq_norm_inner_matrix_mul_vec_eq q (ι l))) =
      (L.map fun l => witt_lift_matrix_condition W (fin_110 {sum_sq_norm_inner_matrix_mul_vec_eq q (ι l)})).foldr (fun a b => box a b) 0
  | [], _ => by
    rw [List.toFinset_nil, Finset.image_empty, ← valuation_matrix_const (W := W) ()]
    exact valuation_matrix_eq_of_same_fibers (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl
  | a :: L, hn => by
    have hd : Disjoint ({sum_sq_norm_inner_matrix_mul_vec_eq q (ι a)} : Finset prime_measure_index) (L.toFinset.image fun l => sum_sq_norm_inner_matrix_mul_vec_eq q (ι l)) :=
      Finset.disjoint_singleton_left.2 fun hm => by
        obtain ⟨x, hx, e⟩ := Finset.mem_image.1 hm
        exact (List.nodup_cons.1 hn).1 (factorial_exp_bound_comp_injective q ι e ▸ List.mem_toFinset.1 hx)
    rw [List.toFinset_cons, Finset.image_insert, Finset.insert_eq, valuation_projection_union hd,
      singleton_projection_fold q ι L (List.nodup_cons.1 hn).2]
    rfl

theorem finite_projection_matrix_condition (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) :
    witt_lift_matrix_condition W (fin_110 (embedded_prime_indices q ι s)) = prime_power_fiber_scaling_finset_sum s fun l => witt_lift_matrix_condition W (fin_110 {sum_sq_norm_inner_matrix_mul_vec_eq q (ι l)}) := by
  have := singleton_projection_fold (W := W) q ι s.toList s.nodup_toList
  rwa [Finset.toList_toFinset] at this

theorem gram_valuation_matrix_condition (ι : ℕ ↪ ℕ) (g : fib_100 p j) (s : Finset ℕ) :
    lie_representation_of_adjoint_generation _ ι g • witt_lift_matrix_condition W (fin_110 (embedded_prime_indices (p ^ (j + 1)) ι s)) = prime_power_fiber_scaling_finset_sum s fun l => witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum _ ι (exists_fraction_of_adjoin_eq g l)) := by
  rw [finite_projection_matrix_condition, smul_finset_sum_character_1]
  exact finset_sum_character_congr_1 fun l _ => by rw [← reindex_gram_form_condition, FilteredNilpotentGenerators.residue_reindex_of_coordinate_agreement]; rfl

theorem gram_form_valuation_condition (ι : ℕ ↪ ℕ) {g : fib_100 p j} {d : ℕ} (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) :
    witt_lift_matrix_condition W (fin_110 (prime_measure_indices (p ^ (j + 1)) ι d)) =
      prime_power_fiber_scaling_finset_sum (Finset.range d) fun l => witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum _ ι (exists_fraction_of_adjoin_eq g l)) := by
  rw [← (exists_fixed_coordinate_projection (W := W) (renaming_of_generated_algebra ι (effective_bound_of_prime_power_window p j) hg)).1]
  exact gram_valuation_matrix_condition ι g (Finset.range d)

theorem reindexed_weight_of_indicator (ι : ℕ ↪ ℕ) (g : fib_100 p j) {s : Finset ℕ} {β : ℕ →₀ ℝ}
    (hβ : ∀ i, β i = if i ∈ s then 1 else 0) :
    reindexed_weighted_element W ι g β = prime_power_fiber_scaling_finset_sum s fun l => witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum _ ι (exists_fraction_of_adjoin_eq g l)) := by
  have e : β.support = s := by ext i; simp [Finsupp.mem_support_iff, hβ]
  rw [reindexed_weighted_element, e]
  refine finset_sum_character_congr_1 fun l hl => ?_
  rw [hβ, ite_eq_left hl, reindex_gram_form_condition]
  simp [norm_kronecker_eq_mul]
  rw [Real.toNNReal_of_nonpos (by norm_num), MetricCone.nnreal_zero_smul, box_zero_eq_top]

variable [W.IsDense]

theorem admissible_polar_pair_of_bounded {Γ : Type} [Fintype Γ] {E : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) {x : W.M.F}
    (hx : mem_polar_cone_1 x ∧ bou_100 E x) : AdmissiblePolarPair E x (witt_lift_matrix_condition W E) := by
  obtain ⟨_, -, ind⟩ := exists_independent_subset_rank_bound Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.periodic_relation_of_coefficients ind.symm
  have htop : FilteredNilpotentGenerators.top W B = witt_lift_matrix_condition W E := FilteredNilpotentGenerators.Is.top hB
  rw [← htop]
  refine ⟨hx.1, (FilteredNilpotentGenerators.preserved_under_nonneg_shift B).1, ?_, hx.2, htop ▸ bounded_parameter_set_of_loc (FilteredNilpotentGenerators.Is.exists_column_choice_for_det_product hB)⟩
  simpa using (polar_cone_add_smul_pair (FilteredNilpotentGenerators.adj_100 B) ⟨(FilteredNilpotentGenerators.preserved_under_nonneg_shift B).1, (FilteredNilpotentGenerators.power_series_evaluation_conditions B).1.parameter_condition_of_loc⟩
    ⟨(FilteredNilpotentGenerators.preserved_under_nonneg_shift B).2, (FilteredNilpotentGenerators.power_series_evaluation_conditions B).2.parameter_condition_of_loc⟩ hx.1 (FilteredNilpotentGenerators.weighted_condition_of_power_series (hx.2.on (le_of_eq hB.symm))) 1).1

variable {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L : characteristic_locus → ZMod (p ^ (j + 1))}

include h hG

omit h hG in
private theorem uniform_reduce_prime_power (hL : siegel_uniformization_1 L) : siegel_uniformization_1 (dist_le_of_rare_residue_error p j ∘ L) := by
  convert hL.comp (prime_condition_of_surjective (ZMod.castHom (pow_dvd_pow p j.le_succ)
    (ZMod (p ^ j))).toAddMonoidHom (ZMod.ringHom_surjective _)) using 1
  funext ω
  exact (ZMod.cast_eq_val (L ω)).symm

theorem polar_pair_of_generators (hL : siegel_uniformization_1 L) : AdmissiblePolarPair L (field_range_le_of_ratios_generate G c L) (field_range_le_of_ratios_generate G c' L) := by
  have hf := combined_coordinates_mem_range h hG (c := True) hL
  have hg := combined_coordinates_mem_range h hG (c := False) hL
  have hb := (hG.exists_compatible_cone_pencil h hL).2.2 1 1
  rw [one_smul, one_smul] at hb
  have hd : AdmissiblePolarPair L (reduction_compatible_succ G L) (G.up (j + 1) L) := ⟨hf.1, hg.1, hb, hf.2, hg.2⟩
  unfold field_range_le_of_ratios_generate; split_ifs
  exacts [admissible_polar_pair_self hf.1 hf.2, hd, hd.symm, admissible_polar_pair_self hg.1 hg.2]

theorem uniformization_weight_formula (hL : siegel_uniformization_1 L) :
    matrix_family_bilinear_form (field_range_le_of_ratios_generate G c L) (field_range_le_of_ratios_generate G c' L) = j * det_scaled_evaluations_eq_smul η + if c ∧ c' then Real.log p else 0 := by
  have := (hG.exists_compatible_cone_pencil h hL).1
  unfold field_range_le_of_ratios_generate; split_ifs <;> simp_all [pairing_self_eq_norm_sq, matrix_family_pairing_comm (G.up _ _), (hG.reduction_log_scale_identity h hL).2,
    hG.norm_sq_eq_step_sum h (uniform_reduce_prime_power hL)] <;> ring

theorem level_weight_eq_sum_log (hL : siegel_uniformization_1 L) :
    matrix_family_bilinear_form (field_range_le_of_ratios_generate G c L) (witt_lift_matrix_condition W L) = j * det_scaled_evaluations_eq_smul η + if c then Real.log p else 0 := by
  unfold field_range_le_of_ratios_generate; split_ifs
  · rw [matrix_family_pairing_comm, (hG.reduction_log_scale_identity h hL).1, add_comm]
  · rw [matrix_family_pairing_comm, (hG.lifted_filtration_properties h j.le_succ).2.2.2.2.1 L hL, add_zero]

omit h hG [W.IsDense] in
theorem sum_constant_add_indicator {d : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range d) (a b : ℝ) :
    ∑ i ∈ Finset.range d, (a + if i ∈ s then b else 0) = d * a + s.card * b := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 hs, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]

theorem bounded_projected_parameters (g : fib_100 p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c]
    {t : Finset ℕ} (ht : ∀ i ∈ s, (exists_fraction_of_adjoin_eq g i).support ⊆ t) :
    mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum s fun i => field_range_le_of_ratios_generate G (c i) (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) ∧
      bou_100 (fin_110 (embedded_prime_indices (p ^ (j + 1)) even_embedding t)) (prime_power_fiber_scaling_finset_sum s fun i => field_range_le_of_ratios_generate G (c i) (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) := by
  have hm := fun i => combined_coordinates_mem_range h hG (c := c i) (siegel_uniformization_of_fibre g i)
  refine ⟨(finset_sum_pairing_identities (linear_independent_reduced_pair g s)
    fun i _ => admissible_polar_pair_self (hm i).1 (hm i).2).1, ?_⟩
  exact (fixed_points_box_cone_is_closed _).1.prime_power_fiber_scaling_finset_sum fun i hi =>
    (hm i).2.mono (trace_bound_observable_of_projection (depends_on_reindexed_support even_embedding (ht i hi)))

end PrimeMeasureTheory_1

open PrimeMeasureTheory_1

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G)
  {AnalyticParametrization h_arg_12193 : Submodule (ZMod p) (finite_coordinate_space p)} {d : ℕ}

include h hG

omit h hG [W.IsDense] in
private theorem lifting_coefficient_eq_empty_reduction_1 (G : ReductionCompatible W j) (d : ℕ) : lifting_coefficient_condition G d = reduction_finset_element G 1 ∅ d :=
  finset_sum_character_congr_1 fun l _ => by simp

private theorem reduction_pairing_eq_log_intersection (g : fib_100 p j) {s s' : Finset ℕ} (hs : s ⊆ Finset.range d) :
    matrix_family_bilinear_form (reduction_finset_element G g s d) (reduction_finset_element G g s' d) = d * (j * det_scaled_evaluations_eq_smul η) + (s ∩ s').card * Real.log p := by
  rw [character_sum_eq_range, character_sum_eq_range, (finset_sum_pairing_identities (linear_independent_reduced_pair g _)
      fun i _ => polar_pair_of_generators h hG (c := i ∈ s) (c' := i ∈ s') (siegel_uniformization_of_fibre g i)).2.1,
    ← sum_constant_add_indicator (Finset.inter_subset_left.trans hs)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [uniformization_weight_formula h hG (siegel_uniformization_of_fibre g i)]
  simp [Finset.mem_inter]

theorem PrimeMeasureTheory_1.lifting_coefficient_eq_empty_reduction {g : fib_100 p j} (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) : lifting_coefficient_condition G d = reduction_finset_element G g ∅ d := by
  rw [lifting_coefficient_eq_empty_reduction_1, ← index_eq_of_invariant_span h hG (empty_invariant_span (exists_bounded_weight_map d)), index_eq_of_invariant_span h hG (empty_invariant_span hg)]

theorem residue_set_bot : projective_reduction_family G ⊥ d = lifting_coefficient_condition G d :=
  (index_eq_of_invariant_span h hG (empty_invariant_span (exists_bounded_weight_map d))).trans (lifting_coefficient_eq_empty_reduction_1 G d).symm

theorem even_coordinate_lift (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d) :
    projective_reduction_family G AnalyticParametrization (d + 1) = projective_reduction_family G AnalyticParametrization d ⊞₂ G.up (j + 1) (even_coordinate_form (lie_preservation_equations d)) := by
  obtain ⟨g, s, hA⟩ := exists_valuative_basis_change hB
  rw [index_eq_of_invariant_span h hG (hA.mono (Nat.le_succ d)), index_eq_of_invariant_span h hG hA, character_sum_eq_range, character_sum_eq_range, Finset.range_add_one,
    (fiber_family_condition h hG g (insert d (Finset.range d)) (· ∈ s)).insert_least_update (by simp), binary_sum_comm]
  have hd : d ∉ s := fun hs => by simpa using hA.2.1 hs
  rw [conditional_lift_of_not G hd, show exists_fraction_of_adjoin_eq g d = lie_preservation_equations d from hA.1.1 d le_rfl]

theorem matrix_form_nonneg_of_bound (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d) :
    mem_polar_cone_1 (projective_reduction_family G AnalyticParametrization d) ∧ bou_100 (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d)) (projective_reduction_family G AnalyticParametrization d) ∧
      ∀ u, admissible_parameter u → 0 ≤ matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d) u := by
  obtain ⟨g, s, hA⟩ := exists_valuative_basis_change hB
  rw [index_eq_of_invariant_span h hG hA, character_sum_eq_range]
  obtain ⟨hN, h_loc_17295⟩ := bounded_projected_parameters h hG g (Finset.range d) (· ∈ s)
    fun i hi => hA.1.2 i (Finset.mem_range.1 hi)
  refine ⟨hN, h_loc_17295, fun u hu => ?_⟩
  rw [matrix_family_pairing_comm]
  refine le_trans (Finset.sum_nonneg fun i _ => ?_) (sum_bilinear_form_le u _ _)
  rw [matrix_family_pairing_comm]
  exact bilinear_form_nonneg_of_equivariant (equivariant_field_range h hG) (dyadic_tail_sum_le_sq h hG id) (siegel_uniformization_of_fibre g i) hu

theorem smul_projective_reduction_family (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d) {g : fib_100 p j} (hg : finitary_linear_group.GeneratedFunctionAlgebra g d)
    (hB' : ∀ a, reduce_finsupp_mod_prime a ∈ AnalyticParametrization ↔ reduce_finsupp_mod_prime (g.1 a) ∈ h_arg_12193) : lie_representation_of_adjoint_generation _ even_embedding g • projective_reduction_family G AnalyticParametrization d = projective_reduction_family G h_arg_12193 d := by
  obtain ⟨g₀, s, hA⟩ := exists_valuative_basis_change hB
  rw [index_eq_of_invariant_span h hG hA, index_eq_of_invariant_span h hG (hA.move hg hB'), character_sum_eq_range, character_sum_eq_range, smul_finset_sum_character_1]
  exact finset_sum_character_congr_1 fun i _ => action_on_quadratic_coordinates (equivariant_field_range h hG).eqv even_embedding g (siegel_uniformization_of_fibre g₀ i)

theorem bilinear_form_eq_intersection_formula (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d) : matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d) (projective_reduction_family G h_arg_12193 d) =
    d * (j * det_scaled_evaluations_eq_smul η) + Module.finrank (ZMod p) (AnalyticParametrization ⊓ h_arg_12193 : Submodule (ZMod p) (finite_coordinate_space p)) * Real.log p ∧
    projective_reduction_family G AnalyticParametrization d ⊞₂ projective_reduction_family G h_arg_12193 d = projective_reduction_family G (AnalyticParametrization ⊔ h_arg_12193) d ⊞₂ projective_reduction_family G (AnalyticParametrization ⊓ h_arg_12193) d := by
  obtain ⟨g, s, s', h1, h2, h3, h4⟩ := invariant_span_union hB hB'
  rw [index_eq_of_invariant_span h hG h1, index_eq_of_invariant_span h hG h2, index_eq_of_invariant_span h hG h3, index_eq_of_invariant_span h hG h4, h4.finrank_eq_card_of_spanning]
  refine ⟨reduction_pairing_eq_log_intersection h hG g h1.2.1, ?_⟩
  have P := fun (s s' : Finset ℕ) => (finset_sum_pairing_identities (linear_independent_reduced_pair g (.range d))
    fun i _ => polar_pair_of_generators h hG (c := i ∈ s) (c' := i ∈ s') (siegel_uniformization_of_fibre g i)).2.2
  simp only [character_sum_eq_range]
  rw [P, P]
  refine finset_sum_character_congr_1 fun i _ => ?_
  unfold field_range_le_of_ratios_generate
  by_cases ha : i ∈ s <;> by_cases hb : i ∈ s' <;> simp [ha, hb, binary_sum_comm]

theorem PrimeMeasureTheory_1.projective_reduction_form (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d) :
    matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d) (witt_lift_matrix_condition W (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d))) = matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d) (reduction_coefficient G d) := by
  obtain ⟨g, s, hA⟩ := exists_valuative_basis_change hB
  rw [show reduction_coefficient G d = projective_reduction_family G (period_map_absolute_value_bound p d) d from rfl, index_eq_of_invariant_span h hG hA, index_eq_of_invariant_span h hG (invariant_spanning_family_of_generation hA.1),
    reduction_pairing_eq_log_intersection h hG g hA.2.1, gram_form_valuation_condition even_embedding hA.1, character_sum_eq_range,
    (finset_sum_pairing_identities (linear_independent_reduced_pair g _) fun i _ =>
      admissible_polar_pair_of_bounded (siegel_uniformization_of_fibre g i) (combined_coordinates_mem_range h hG (siegel_uniformization_of_fibre g i))).2.1,
    Finset.inter_eq_left.2 hA.2.1, ← sum_constant_add_indicator hA.2.1]
  exact Finset.sum_congr rfl fun i _ => level_weight_eq_sum_log h hG (siegel_uniformization_of_fibre g i)

theorem period_pairing_successor (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d) {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0)
    (eventually_det_norm_controls_sum : a.support ⊆ Finset.range d) : matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d) (G.up (j + 1) (even_coordinate_form a)) = j * det_scaled_evaluations_eq_smul η := by
  obtain ⟨g, s, i, hA, hi, hga⟩ := exists_invariant_spanning_family hB ha eventually_det_norm_controls_sum
  rw [index_eq_of_invariant_span h hG hA, character_sum_eq_range, ← hga, ← conditional_lift_of_not G (Finset.notMem_empty i),
    (pairing_sum_character (linear_independent_reduced_pair g _)
      (fun k _ => combined_coordinates_mem_range h hG (siegel_uniformization_of_fibre g k)) (Finset.mem_range.2 hi)
      (polar_pair_of_generators h hG (siegel_uniformization_of_fibre g i))).1,
    uniformization_weight_formula h hG (siegel_uniformization_of_fibre g i)]
  simp

theorem PrimeMeasureTheory_1.pairing_up_even_coordinate {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) (eventually_det_norm_controls_sum : a.support ⊆ Finset.range d) :
    matrix_family_bilinear_form (witt_lift_matrix_condition W (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d))) (G.up (j + 1) (even_coordinate_form a)) = j * det_scaled_evaluations_eq_smul η := by
  obtain ⟨g, s, i, hA, hi, hga⟩ := exists_invariant_spanning_family (AnalyticParametrization := ⊥) bot_le ha eventually_det_norm_controls_sum
  have hD := fun k => admissible_polar_pair_of_bounded (siegel_uniformization_of_fibre g k) (combined_coordinates_mem_range h hG (c := False) (siegel_uniformization_of_fibre g k))
  have hU := hG.lifted_filtration_properties h j.le_succ
  rw [gram_form_valuation_condition even_embedding hA.1, ← hga,
    (pairing_sum_character (linear_independent_reduced_pair g _)
      (fun k _ => ⟨(hD k).mem_polar_cone, (hD k).fix'⟩) (Finset.mem_range.2 hi)
      (admissible_polar_pair_of_bounded (siegel_uniformization_of_fibre g i) ⟨hU.1.preserved_under_nonneg_shift _ (siegel_uniformization_of_fibre g i), hU.1.eqv.exists_base_coordinates_of_galois_stable_line (siegel_uniformization_of_fibre g i)⟩).symm).1]
  exact hU.2.2.2.2.1 _ (siegel_uniformization_of_fibre g i)

theorem span_join_up_coordinate {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) (eventually_det_norm_controls_sum : a.support ⊆ Finset.range d) :
    reduction_compatible_succ G (even_coordinate_form a) ⊞₂ lifting_coefficient_condition G d = projective_reduction_family G (Submodule.span (ZMod p) {reduce_finsupp_mod_prime a}) d ⊞₂ G.up (j + 1) (even_coordinate_form a) := by
  obtain ⟨g, s, i, hA, hi, hga⟩ := exists_invariant_spanning_family (AnalyticParametrization := ⊥) bot_le ha eventually_det_norm_controls_sum
  have hA1 := singleton_generated_family hA.1 hi
  rw [hga] at hA1
  have P := fun (s : Finset ℕ) (c : Prop) [Decidable c] => (pairing_sum_character
    (x := fun k => field_range_le_of_ratios_generate G (k ∈ s) (even_coordinate_form (exists_fraction_of_adjoin_eq g k))) (linear_independent_reduced_pair g _)
    (fun k _ => combined_coordinates_mem_range h hG (siegel_uniformization_of_fibre g k)) (Finset.mem_range.2 hi)
    (polar_pair_of_generators h hG (c := i ∈ s) (c' := c) (siegel_uniformization_of_fibre g i))).2
  rw [index_eq_of_invariant_span h hG hA1, lifting_coefficient_eq_empty_reduction h hG hA.1, character_sum_eq_range, character_sum_eq_range, binary_sum_comm (reduction_compatible_succ G _), ← hga,
    ← conditional_eq_of_true G (Finset.mem_singleton_self i), ← conditional_lift_of_not G (Finset.notMem_empty i), P, P]
  refine finset_sum_character_congr_1 fun k _ => ?_
  unfold field_range_le_of_ratios_generate
  by_cases hk : k = i
  · subst hk; simp [binary_sum_comm]
  · simp [hk]

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
