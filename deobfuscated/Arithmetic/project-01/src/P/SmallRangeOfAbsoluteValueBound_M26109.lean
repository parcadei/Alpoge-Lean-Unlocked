module

public import P.FiniteCoordinateProjectionDependsOn_M36749

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j d : ℕ}

namespace PrimeMeasureTheory_1
theorem even_scale_embeddings_ne (q l l' : ℕ) : sum_sq_norm_inner_matrix_mul_vec_eq q (even_embedding l) ≠ sum_sq_norm_inner_matrix_mul_vec_eq q (scale_embedding l') := fun e => by
  have : 2 * l = 2 * l' + 1 := congrArg Prod.snd e
  omega
theorem scale_embedding_not_mem_even_indices {q : ℕ} (l : ℕ) : sum_sq_norm_inner_matrix_mul_vec_eq q (scale_embedding l) ∉ prime_measure_indices q even_embedding d := fun h =>
  let ⟨l', _, e⟩ := Finset.mem_image.1 h
  even_scale_embeddings_ne q l' l e
omit [Fact p.Prime] in
theorem endomorphism_polynomial_identity {σ : residue_coordinate_space} (hσ : WeightedTriangularSubstitution p j d σ) {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : a.support ⊆ Finset.range d) :
    prime_power_lift_condition_reindex σ (even_coordinate_form a) = (fun ω => even_coordinate_form a ω + gram_form_eq_quadratic_of_sum _ scale_embedding a ω) ∧ prime_power_lift_condition_reindex σ (gram_form_eq_quadratic_of_sum _ scale_embedding a) = gram_form_eq_quadratic_of_sum _ scale_embedding a := by
  have coords := fun l hl => hσ.2 l (Finset.mem_range.1 (ha hl))
  refine ⟨funext fun ω => Eq.trans ?_ Finset.sum_add_distrib, funext fun ω => ?_⟩
  · exact Finset.sum_congr rfl fun l hl => (congrArg (a l * ·) (congrFun (coords l hl).1 ω)).trans (mul_add _ _ _)
  · exact Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (coords l hl).2 ω)
omit [Fact p.Prime] in
theorem even_embedding_coordinate_projection {a : ℕ} {t : Finset ℕ} (ha : a ∉ t) : Indep (even_coordinate_form (lie_preservation_equations a : weighted_polynomial_submodule_of_lattice_pairs p j)) (fin_110 (embedded_prime_indices (p ^ (j + 1)) even_embedding t)) :=
  indep_of_disjoint_supports (depends_on_reindexed_support even_embedding (s := {a}) Finsupp.support_single_subset) (finite_coordinate_projection_depends_on _)
    (disjoint_embedded_prime_indices (by simpa using ha))
theorem exists_finsupp_indicator (s : Finset ℕ) : ∃ β : ℕ →₀ ℝ, β.support ⊆ s ∧ ∀ i, β i = if i ∈ s then 1 else 0 :=
  ⟨Finsupp.onFinset s (fun i => if i ∈ s then 1 else 0) fun i => by simp, Finsupp.support_onFinset_subset,
    fun _ => rfl⟩

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G) {g : fib_100 p j}
omit h hG in
theorem fiber_weight_of_supported {β : ℕ →₀ ℝ} {u : W.M.F} (hu : supported_on_variables (prime_measure_indices (p ^ (j + 1)) even_embedding d) u)
    (hσ : ∀ σ, WeightedTriangularSubstitution p j d σ → σ • (u ⊞₂ reindexed_weighted_element W scale_embedding g β) = u ⊞₂ reindexed_weighted_element W scale_embedding g β) : fiber_weight_condition d g β u :=
  ⟨⟨_, hu, scale_embedding_not_mem_even_indices⟩, hu.the_104, hσ⟩
include h hG
theorem coordinate_form_eq_pairing (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {i : ℕ} (hi : i < d) (c : Prop) [Decidable c] :
    fiber_weight_condition d g (Finsupp.single i 1) (field_range_le_of_ratios_generate G c (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) ∧
      matrix_family_bilinear_form (lifting_coefficient_condition G d) (field_range_le_of_ratios_generate G c (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) = matrix_family_bilinear_form (lifting_coefficient_condition G d) (reindexed_weighted_element W even_embedding g (Finsupp.single i 1)) := by
  have theta : ∀ ι, reindexed_weighted_element W ι g (Finsupp.single i 1) = witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum _ ι (exists_fraction_of_adjoin_eq g i)) := fun ι => by
    rw [reindexed_weight_of_indicator ι g (s := {i}) fun i' => by simp [Finsupp.single_apply, eq_comm], finset_sum_character_singleton]
  have u := siegel_uniformization_of_fibre g i
  have u' := uniformization_reindexed_fiber scale_embedding g i
  have dep := fun ι => depends_on_of_support_subset_range ι (hg.2 i hi)
  refine ⟨fiber_weight_of_supported ((combined_coordinates_mem_range h hG u).2.supported_on_of_depends_on (dep even_embedding)) fun σ hσ => ?_, ?_⟩
  · have ind : Indep (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) (gram_form_eq_quadratic_of_sum _ scale_embedding (exists_fraction_of_adjoin_eq g i)) := indep_of_disjoint_supports (dep even_embedding) (dep scale_embedding)
      (Finset.disjoint_right.2 fun n hn => by
        obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hn
        exact scale_embedding_not_mem_even_indices l')
    rw [theta, smul_box_add, (equivariant_field_range h hG).eqv σ _ u, smul_local_observable σ u'.1, (endomorphism_polynomial_identity hσ (hg.2 i hi)).1,
      (endomorphism_polynomial_identity hσ (hg.2 i hi)).2]
    exact field_range_le_valuation_condition h hG _ _ (uniform_pair_iff.2 ⟨u, u', ind⟩)
  · have prod := fun y => pairing_sum_character (Z := fun i => even_coordinate_form (exists_fraction_of_adjoin_eq g i)) (linear_independent_reduced_pair g (Finset.range d))
      (fun i _ => combined_coordinates_mem_range (c := i ∈ (∅ : Finset ℕ)) h hG (siegel_uniformization_of_fibre g i)) (Finset.mem_range.2 hi) (y := y)
    rw [theta, lifting_coefficient_eq_empty_reduction h hG hg, character_sum_eq_range, (prod _ (polar_pair_of_generators h hG u)).1, (prod _ (admissible_polar_pair_of_bounded u (combined_coordinates_mem_range h hG u))).1,
      uniformization_weight_formula h hG u, level_weight_eq_sum_log h hG u]
    simp
theorem fiber_weight_character_sum (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) (c : ℕ → Prop) [DecidablePred c] {s : Finset ℕ} (hs : s ⊆ Finset.range d)
    {β : ℕ →₀ ℝ} (hβ : ∀ i, β i = if i ∈ s then 1 else 0) : fiber_weight_condition d g β (prime_power_fiber_scaling_finset_sum s fun i => field_range_le_of_ratios_generate G (c i) (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) ∧
      matrix_family_bilinear_form (lifting_coefficient_condition G d) (prime_power_fiber_scaling_finset_sum s fun i => field_range_le_of_ratios_generate G (c i) (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) = matrix_family_bilinear_form (lifting_coefficient_condition G d) (reindexed_weighted_element W even_embedding g β) := by
  induction s using Finset.induction_on generalizing β with
  | empty =>
    rw [reindexed_weight_of_indicator even_embedding g hβ, sum_character_empty, sum_character_empty]
    refine ⟨fiber_weight_of_supported (supported_box_cone_and_closed _).1.zero fun σ _ => ?_, rfl⟩
    rw [reindexed_weight_of_indicator scale_embedding g hβ, sum_character_empty, box_zero_eq_top, pri_109]
  | insert a s ha ih =>
    obtain ⟨β', supp, hβ'⟩ := exists_finsupp_indicator s
    have hs' := (Finset.subset_insert a s).trans hs
    have eventually_det_norm_controls_sum := hs (Finset.mem_insert_self a s)
    have e : β = Finsupp.single a 1 + β' := Finsupp.ext fun i => by
      rcases eq_or_ne i a with rfl | hi
      · simp [hβ, hβ', ha]
      · simp [hβ, hβ', hi]
    obtain ⟨p₁, i₁⟩ := coordinate_form_eq_pairing h hG hg (Finset.mem_range.1 eventually_det_norm_controls_sum) (c a)
    obtain ⟨p₂, i₂⟩ := ih hs' hβ'
    have := compare_generated_weighted_elements h hG hg (Finsupp.support_single_subset.trans (by simpa using eventually_det_norm_controls_sum)) (supp.trans hs') p₁ p₂ i₁ i₂
    rw [(fiber_family_condition h hG g _ c).insert_least_update ha, e]
    exact ⟨this.1, this.2.1⟩
theorem fiber_weight_projective_mono {AnalyticParametrization : Submodule (ZMod p) (finite_coordinate_space p)} (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d) (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {β : ℕ →₀ ℝ}
    (hβ : ∀ i, β i = if i < d then 1 else 0) {d' : ℕ} (hd : d ≤ d') :
    fiber_weight_condition d' g β (projective_reduction_family G AnalyticParametrization d) ∧ matrix_family_bilinear_form (lifting_coefficient_condition G d') (projective_reduction_family G AnalyticParametrization d) = matrix_family_bilinear_form (lifting_coefficient_condition G d') (reindexed_weighted_element W even_embedding g β) := by
  obtain ⟨k, s, ha⟩ := exists_valuative_basis_change (j := j) hB
  have hβ' : ∀ i, β i = if i ∈ Finset.range d then 1 else 0 := by simpa using hβ
  have theta : ∀ ι, reindexed_weighted_element W ι g β = reindexed_weighted_element W ι k β := fun ι => by
    rw [reindexed_weight_of_indicator ι g hβ', reindexed_weight_of_indicator ι k hβ', ← gram_form_valuation_condition ι hg, ← gram_form_valuation_condition ι ha.1]
  rw [index_eq_of_invariant_span h hG ha, fiber_weight_condition, theta, theta]
  exact fiber_weight_character_sum h hG (generated_function_algebra_mono ha.1 hd) (· ∈ s) (Finset.range_mono hd) hβ'
end PrimeMeasureTheory_1
open PrimeMeasureTheory_1

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G)
  {AnalyticParametrization h_arg_12193 : Submodule (ZMod p) (finite_coordinate_space p)}
include h hG
theorem projective_reduction_coefficient_identity (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d) {g : fib_100 p j} (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) (β : ℕ →₀ ℝ)
    (hβ : ∀ i, β i = if i < d then 1 else 0) :
    fiber_weight_condition d g β (projective_reduction_family G AnalyticParametrization d) ∧ matrix_family_bilinear_form (lifting_coefficient_condition G d) (projective_reduction_family G AnalyticParametrization d) = matrix_family_bilinear_form (lifting_coefficient_condition G d) (reindexed_weighted_element W even_embedding g β) :=
  fiber_weight_projective_mono h hG hB hg hβ le_rfl
theorem lifting_pairing_bound (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d) :
    matrix_family_bilinear_form (lifting_coefficient_condition G d) (projective_reduction_family G AnalyticParametrization d ⊞₂ projective_reduction_family G h_arg_12193 d) = matrix_family_bilinear_form (lifting_coefficient_condition G d) (projective_reduction_family G AnalyticParametrization d) + matrix_family_bilinear_form (lifting_coefficient_condition G d) (projective_reduction_family G h_arg_12193 d) := by
  obtain ⟨β, supp, hβ⟩ := exists_finsupp_indicator (Finset.range d)
  obtain ⟨p₁, i₁⟩ := projective_reduction_coefficient_identity h hG hB (exists_bounded_weight_map d) β (by simpa using hβ)
  obtain ⟨p₂, i₂⟩ := projective_reduction_coefficient_identity h hG hB' (exists_bounded_weight_map d) β (by simpa using hβ)
  exact (compare_generated_weighted_elements h hG (exists_bounded_weight_map d) supp supp p₁ p₂ i₁ i₂).2.2

theorem small_range_of_absolute_value_bound {d₀ : ℕ} (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) : SmallRangeSequence (lifting_coefficient_condition G) (projective_reduction_family G AnalyticParametrization) := by
  refine small_range_of_eventually_constant_pair (y := projective_reduction_family G AnalyticParametrization d₀) (y' := lifting_coefficient_condition G d₀) (eventually_atTop.2 ⟨d₀, fun d hd => ?_⟩)
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have hd' := hB.trans (absolute_value_bound_mono hd)
    have mem := combined_coordinates_mem_range (c := False) h hG (siegel_uniformization_of_fibre 1 d)
    rw [conditional_lift_of_not G not_false] at mem
    have zero : ∀ y : W.M.F, bou_100 (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d)) y → matrix_family_bilinear_form (G.up (j + 1) (even_coordinate_form (lie_preservation_equations d))) y = 0 :=
      fun y => bilinear_form_eq_zero_of_indep (even_embedding_coordinate_projection Finset.notMem_range_self) mem.1 mem.2
    have f₁ := (matrix_form_nonneg_of_bound h hG hd').2.1
    have f₂ := (matrix_form_nonneg_of_bound h hG (bot_le (a := period_map_absolute_value_bound p d))).2.1
    rw [← ih, ← residue_set_bot h hG, ← residue_set_bot h hG, even_coordinate_lift h hG hd', even_coordinate_lift h hG bot_le]
    refine pair_measure_translate _ _ _ ?_
    rw [zero _ f₁, zero _ f₂, zero _ ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ f₁ _ f₂), add_zero]
theorem small_range_erase (g : fib_100 p j) (i : ℕ) : SmallRangeSequence (lifting_coefficient_condition G) fun d => fiber_reduction_term G g ((Finset.range d).erase i) := by
  refine small_range_of_eventually_constant_pair (y := 0) (y' := G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) ?_
  filter_upwards [finitary_linear_group.eventually_finitary_condition g, eventually_gt_atTop i] with d hg hi
  rw [lifting_coefficient_eq_empty_reduction h hG hg, character_sum_eq_range, (fiber_family_condition h hG g _ _).erase (Finset.mem_range.2 hi),
    ← pair_measure_translate (fiber_reduction_term G g ((Finset.range d).erase i)) 0 _ (by simp), zero_box_add_1]
  rfl

end Ari_102.PrimeLocalAnalysis
