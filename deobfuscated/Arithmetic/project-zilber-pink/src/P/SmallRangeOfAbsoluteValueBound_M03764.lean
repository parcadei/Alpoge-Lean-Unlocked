module

public import P.FiniteCoordinateProjectionDependsOn_M25016

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (SmallRangeSequence small_range_of_eventually_constant_pair supported_box_cone_and_closed depends_on_of_support_subset_range pair_measure_translate)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1
export _root_.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1 (sum_character_empty finset_sum_character_singleton)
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
theorem even_scale_embeddings_ne (q l l' : ℕ) : sum_sq_norm_inner_matrix_mul_vec_eq q (even_embedding l) ≠ sum_sq_norm_inner_matrix_mul_vec_eq q (scale_embedding l') := by
  intro e
  have h : 2 * l = 2 * l' + 1 := congrArg Prod.snd e
  omega
theorem scale_embedding_not_mem_even_indices {q : ℕ} (l : ℕ) : sum_sq_norm_inner_matrix_mul_vec_eq q (scale_embedding l) ∉ prime_measure_indices q even_embedding d := by
  intro hm
  obtain ⟨m, -, e⟩ := Finset.mem_image.1 hm
  exact even_scale_embeddings_ne q m l e
omit [Fact p.Prime] in
theorem endomorphism_polynomial_identity {σ : residue_coordinate_space} (hσ : WeightedTriangularSubstitution p j d σ) {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : a.support ⊆ Finset.range d) :
    prime_power_lift_condition_reindex σ (even_coordinate_form a) = (fun ω => even_coordinate_form a ω + gram_form_eq_quadratic_of_sum _ scale_embedding a ω) ∧ prime_power_lift_condition_reindex σ (gram_form_eq_quadratic_of_sum _ scale_embedding a) = gram_form_eq_quadratic_of_sum _ scale_embedding a := by
  refine ⟨funext fun ω => ?_, funext fun ω => ?_⟩ <;>
    simp only [prime_power_lift_condition_reindex, gram_form_eq_quadratic_of_sum, Function.comp_apply, ← Finsupp.sum_add, ← mul_add] <;>
    refine Finsupp.sum_congr fun l hl => congrArg (a l * ·) ?_
  exacts [congrFun (hσ.2 l (Finset.mem_range.1 (ha hl))).1 ω,
    congrFun (hσ.2 l (Finset.mem_range.1 (ha hl))).2 ω]
omit [Fact p.Prime] in
theorem even_embedding_coordinate_projection {a : ℕ} {t : Finset ℕ} (ha : a ∉ t) :
    Indep (even_coordinate_form (lie_preservation_equations a : weighted_polynomial_submodule_of_lattice_pairs p j)) (fin_110 (embedded_prime_indices (p ^ (j + 1)) even_embedding t)) := by
  exact indep_of_disjoint_supports (depends_on_reindexed_support even_embedding Finsupp.support_single_subset) (finite_coordinate_projection_depends_on _)
    (disjoint_embedded_prime_indices (Finset.disjoint_singleton_left.2 ha))
theorem exists_finsupp_indicator (s : Finset ℕ) :
    ∃ β : ℕ →₀ ℝ, β.support ⊆ s ∧ ∀ i, β i = if i ∈ s then 1 else 0 := by
  exact ⟨Finsupp.indicator s fun _ _ => 1, Finsupp.support_indicator_subset _ _, fun i => by
    simp [Finsupp.indicator_apply]⟩
variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G)
  {g : fib_100 p j}
omit h hG in
theorem fiber_weight_of_supported {β : ℕ →₀ ℝ} {u : W.M.F} (hu : supported_on_variables (prime_measure_indices (p ^ (j + 1)) even_embedding d) u)
    (hσ : ∀ σ, WeightedTriangularSubstitution p j d σ → σ • (u ⊞₂ reindexed_weighted_element W scale_embedding g β) = u ⊞₂ reindexed_weighted_element W scale_embedding g β) :
    fiber_weight_condition d g β u := by
  exact ⟨⟨_, hu, fun l => scale_embedding_not_mem_even_indices l⟩, hu.the_104, hσ⟩
include h hG
theorem coordinate_form_eq_pairing (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {i : ℕ} (hi : i < d) (c : Prop) [Decidable c] :
    fiber_weight_condition d g (Finsupp.single i 1) (field_range_le_of_ratios_generate G c (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) ∧
      matrix_family_bilinear_form (lifting_coefficient_condition G d) (field_range_le_of_ratios_generate G c (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) = matrix_family_bilinear_form (lifting_coefficient_condition G d) (reindexed_weighted_element W even_embedding g (Finsupp.single i 1)) := by
  have sup := hg.2 i hi
  have hL := uniformization_reindexed_fiber even_embedding g i
  have exists_rational_intertwiner_of_weight_vanishing (ι : ℕ ↪ ℕ) : reindexed_weighted_element W ι g (.single i 1) = witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum _ ι (exists_fraction_of_adjoin_eq g i)) := by
    rw [reindexed_weight_of_indicator ι g (s := {i}) fun k => by simp [Finsupp.single_apply, eq_comm],
      PrimeMeasureTheory_1.finset_sum_character_singleton]
  have e (y) (hy : AdmissiblePolarPair (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) (field_range_le_of_ratios_generate G (i ∈ (∅ : Finset ℕ)) (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) y) :
      matrix_family_bilinear_form (lifting_coefficient_condition G d) y = matrix_family_bilinear_form (field_range_le_of_ratios_generate G (i ∈ (∅ : Finset ℕ)) (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) y := by
    rw [lifting_coefficient_eq_empty_reduction h hG hg, character_sum_eq_range]
    exact (pairing_sum_character (Z := fun l => even_coordinate_form (exists_fraction_of_adjoin_eq g l)) (linear_independent_reduced_pair g _)
      (fun l _ => combined_coordinates_mem_range (c := l ∈ (∅ : Finset ℕ)) h hG (uniformization_reindexed_fiber even_embedding g l))
      (Finset.mem_range.2 hi) hy).1
  refine ⟨fiber_weight_of_supported ((combined_coordinates_mem_range h hG hL).2.supported_on_of_depends_on (depends_on_of_support_subset_range even_embedding sup)) fun σ hσ => ?_, ?_⟩
  · have := endomorphism_polynomial_identity hσ sup
    rw [exists_rational_intertwiner_of_weight_vanishing, smul_box_add, (equivariant_field_range (c := c) h hG).eqv σ _ hL, smul_local_observable σ (uniformization_reindexed_fiber scale_embedding g i).1, this.1,
      this.2]
    exact field_range_le_valuation_condition h hG _ _ (uniform_pair_iff.2 ⟨hL, uniformization_reindexed_fiber scale_embedding g i, indep_of_disjoint_supports
      (depends_on_of_support_subset_range even_embedding sup) (depends_on_of_support_subset_range scale_embedding sup) (Finset.disjoint_right.2 fun _ hn =>
        let ⟨l, _, e⟩ := Finset.mem_image.1 hn; e ▸ scale_embedding_not_mem_even_indices l)⟩)
  · rw [exists_rational_intertwiner_of_weight_vanishing, e _ (polar_pair_of_generators h hG hL), e _ (admissible_polar_pair_of_bounded hL (combined_coordinates_mem_range h hG hL))]
    simp [uniformization_weight_formula h hG hL, level_weight_eq_sum_log h hG hL]
theorem fiber_weight_character_sum (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) (c : ℕ → Prop) [DecidablePred c] {s : Finset ℕ}
    (hs : s ⊆ Finset.range d) {β : ℕ →₀ ℝ} (hβ : ∀ i, β i = if i ∈ s then 1 else 0) :
    fiber_weight_condition d g β (prime_power_fiber_scaling_finset_sum s fun i => field_range_le_of_ratios_generate G (c i) (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) ∧
      matrix_family_bilinear_form (lifting_coefficient_condition G d) (prime_power_fiber_scaling_finset_sum s fun i => field_range_le_of_ratios_generate G (c i) (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) = matrix_family_bilinear_form (lifting_coefficient_condition G d) (reindexed_weighted_element W even_embedding g β) := by
  obtain rfl : β = ∑ i ∈ s, .single i 1 := by
    ext
    simp [hβ, Finsupp.single_apply]
  clear hβ
  induction s using Finset.induction_on with
  | empty =>
    have t0 (ι) : reindexed_weighted_element W ι g 0 = 0 := PrimeMeasureTheory_1.sum_character_empty _
    rw [Finset.sum_empty, PrimeMeasureTheory_1.sum_character_empty, t0]
    exact ⟨fiber_weight_of_supported (supported_box_cone_and_closed _).1.zero fun σ _ => by rw [t0, zero_box_add_1, pri_109], rfl⟩
  | @insert a s ha ih =>
    obtain ⟨h₁, h₂⟩ := Finset.insert_subset_iff.1 hs
    obtain ⟨p₀, e₀⟩ := coordinate_form_eq_pairing h hG hg (Finset.mem_range.1 h₁) (c a)
    obtain ⟨p₁, e₁⟩ := ih h₂
    rw [Finset.sum_insert ha, (fiber_family_condition h hG g _ c).insert_least_update ha]
    exact (compare_generated_weighted_elements h hG hg (by simpa using h₁) (Finsupp.support_finsetSum.trans
      (Finset.biUnion_subset.2 fun i hi => by simpa using h₂ hi)) p₀ p₁ e₀ e₁).imp_right And.left
theorem fiber_weight_projective_mono {AnalyticParametrization : Submodule (ZMod p) (finite_coordinate_space p)} (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d) (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {β : ℕ →₀ ℝ}
    (hβ : ∀ i, β i = if i < d then 1 else 0) {d' : ℕ} (hd : d ≤ d') :
    fiber_weight_condition d' g β (projective_reduction_family G AnalyticParametrization d) ∧ matrix_family_bilinear_form (lifting_coefficient_condition G d') (projective_reduction_family G AnalyticParametrization d) = matrix_family_bilinear_form (lifting_coefficient_condition G d') (reindexed_weighted_element W even_embedding g β) := by
  obtain ⟨g', s, ha⟩ := exists_valuative_basis_change (j := j) hB
  have hβ' : ∀ i, β i = if i ∈ Finset.range d then 1 else 0 := fun i => by simpa using hβ i
  have exists_rational_intertwiner_of_weight_vanishing (ι) : reindexed_weighted_element W ι g' β = reindexed_weighted_element W ι g β := by
    rw [reindexed_weight_of_indicator ι g' hβ', reindexed_weight_of_indicator ι g hβ', ← gram_form_valuation_condition ι ha.1, ← gram_form_valuation_condition ι hg]
  obtain ⟨hp, e⟩ := fiber_weight_character_sum h hG (generated_function_algebra_mono ha.1 hd) (· ∈ s) (Finset.range_subset_range.2 hd) hβ'
  rw [index_eq_of_invariant_span h hG ha, character_sum_eq_range]
  refine ⟨?_, e.trans (by rw [exists_rational_intertwiner_of_weight_vanishing])⟩
  unfold fiber_weight_condition at hp ⊢
  rwa [← exists_rational_intertwiner_of_weight_vanishing]
end PrimeMeasureTheory_1
open PrimeMeasureTheory_1

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G)
  {AnalyticParametrization h_arg_12193 : Submodule (ZMod p) (finite_coordinate_space p)}
include h hG
theorem projective_reduction_coefficient_identity (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d) {g : fib_100 p j} (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) (β : ℕ →₀ ℝ)
    (hβ : ∀ i, β i = if i < d then 1 else 0) :
    fiber_weight_condition d g β (projective_reduction_family G AnalyticParametrization d) ∧ matrix_family_bilinear_form (lifting_coefficient_condition G d) (projective_reduction_family G AnalyticParametrization d) = matrix_family_bilinear_form (lifting_coefficient_condition G d) (reindexed_weighted_element W even_embedding g β) := by
  exact fiber_weight_projective_mono h hG hB hg hβ le_rfl
theorem lifting_pairing_bound (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d) :
    matrix_family_bilinear_form (lifting_coefficient_condition G d) (projective_reduction_family G AnalyticParametrization d ⊞₂ projective_reduction_family G h_arg_12193 d) = matrix_family_bilinear_form (lifting_coefficient_condition G d) (projective_reduction_family G AnalyticParametrization d) + matrix_family_bilinear_form (lifting_coefficient_condition G d) (projective_reduction_family G h_arg_12193 d) := by
  obtain ⟨β, hs, hβ⟩ := exists_finsupp_indicator (Finset.range d)
  have u (B) (hB : B ≤ period_map_absolute_value_bound p d) := projective_reduction_coefficient_identity h hG hB (exists_bounded_weight_map d) β fun i => by simpa using hβ i
  exact (compare_generated_weighted_elements h hG (exists_bounded_weight_map d) hs hs (u _ hB).1 (u _ hB').1 (u _ hB).2 (u _ hB').2).2.2
theorem small_range_of_absolute_value_bound {d₀ : ℕ} (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) : SmallRangeSequence (lifting_coefficient_condition G) (projective_reduction_family G AnalyticParametrization) := by
  refine small_range_of_eventually_constant_pair (y := projective_reduction_family G AnalyticParametrization d₀) (y' := lifting_coefficient_condition G d₀) ((eventually_ge_atTop d₀).mono fun d hd => ?_)
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have h_le_2249 := hB.trans (absolute_value_bound_mono hd)
    have hw := combined_coordinates_mem_range (c := False) (L := even_coordinate_form (lie_preservation_equations d)) h hG (uniformization_of_reduction_ne_zero (by simp [reduce_lie_equation]))
    rw [conditional_lift_of_not G not_false] at hw
    have transform_polynomial_pair := (matrix_form_nonneg_of_bound h hG h_le_2249).2.1
    have h_loc_5169 := (matrix_form_nonneg_of_bound h hG (bot_le (a := period_map_absolute_value_bound p d))).2.1
    rw [even_coordinate_lift h hG h_le_2249, ← residue_set_bot h hG, even_coordinate_lift h hG bot_le, pair_measure_translate _ _ _ (by
      rw [bilinear_form_eq_zero_of_indep (even_embedding_coordinate_projection (by simp)) hw.1 hw.2 transform_polynomial_pair, bilinear_form_eq_zero_of_indep (even_embedding_coordinate_projection (by simp)) hw.1 hw.2 h_loc_5169,
        bilinear_form_eq_zero_of_indep (even_embedding_coordinate_projection (by simp)) hw.1 hw.2 ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ transform_polynomial_pair _ h_loc_5169), add_zero]),
      residue_set_bot h hG, ih]
theorem small_range_erase (g : fib_100 p j) (i : ℕ) : SmallRangeSequence (lifting_coefficient_condition G) fun d => fiber_reduction_term G g ((Finset.range d).erase i) := by
  apply small_range_of_eventually_constant_pair
  filter_upwards [lifting_coefficient_eq_fiber_term h hG g, eventually_gt_atTop i] with d hd hi
  have fl : finite_family_measure_condition (Finset.range d) fun l => G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g l)) :=
    fiber_family_condition h hG g _ fun _ => False
  rw [hd.2, fiber_reduction_term, fiber_reduction_term, fl.erase (Finset.mem_range.2 hi)]
  simpa using pair_measure_translate _ 0 _ (by simp)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
