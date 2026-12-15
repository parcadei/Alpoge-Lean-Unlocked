module

public import P.PairedIntegralsEqDiagonal_M19709
public import P.ChartActionReindex_M78526
import P.UniformCriterionIffCongruent_M12953

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6
open MetricCone
variable {p : ℕ} [hp : Fact p.Prime] {i : ℕ} {u u' : ℕ ↪ ℕ}

abbrev all : ℕ ↪ ℕ := Function.Embedding.refl ℕ
def exists_polynomial_lift_with_support (g : residue_linear_subgroup p) : residue_coordinate_space := lie_representation_of_adjoint_generation p all g
theorem residue_reindex_action (g : residue_linear_subgroup p) (d : finite_coordinate_space p) : prime_power_lift_condition_reindex (exists_polynomial_lift_with_support g) (gram_form_eq_quadratic_of_sum p all d) = gram_form_eq_quadratic_of_sum p all (g.1 d) :=
  residue_coordinate_equivariance all hp.out.two_le g d

theorem mem_initial_span_of_compatible {d : finite_coordinate_space p} (h : lattice_atlas_compatible p i d) : d ∈ Submodule.span (ZMod p) (e p '' Set.Iio i) := by
  have : d ∈ Finsupp.supported (ZMod p) (ZMod p) (Set.Iio i) := fun l hl => Finset.mem_range.1 (h hl)
  rwa [Finsupp.supported_eq_span_single] at this
theorem generated_function_algebra_of_residue_subgroup {g : residue_linear_subgroup p} (hg : finitary_linear_group.GeneratedFunctionAlgebra (R := ZMod p) g i) {d : finite_coordinate_space p} (h : lattice_atlas_compatible p i d) : lattice_atlas_compatible p i (g.1 d) := by
  have : Submodule.span (ZMod p) (e p '' Set.Iio i) ≤
      (Finsupp.supported (ZMod p) (ZMod p) (Finset.range i)).comap g.1.toLinearMap :=
    Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact hg.2 l hl)
  exact this (mem_initial_span_of_compatible h)

structure FinitePrefixPermutation (i : ℕ) (u u' : ℕ ↪ ℕ) where
  σ : Equiv.Perm ℕ
  fin : ∀ᶠ n in atTop, σ n = n
  eq : ∀ m < i, σ (u m) = u' m
theorem FinitePrefixPermutation.nonempty_blowup_comparison (i : ℕ) (u u' : ℕ ↪ ℕ) : Nonempty (FinitePrefixPermutation i u u') := by
  induction i with
  | zero => exact ⟨1, .of_forall fun _ => rfl, by simp⟩
  | succ i ih =>
    obtain ⟨c⟩ := ih
    refine ⟨Equiv.swap (c.σ (u i)) (u' i) * c.σ, (c.fin.and (eventually_swap_eq (c.σ (u i)) (u' i))).mono fun n hn => ?_,
      fun m hm => ?_⟩
    · rw [Equiv.Perm.mul_apply, hn.1, hn.2]
    · rcases (Nat.lt_succ_iff.1 hm).eq_or_lt with rfl | hm
      · exact Equiv.swap_apply_left _ _
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simpa using hm.ne)
          (by rw [c.eq m hm]; simpa using hm.ne), c.eq m hm]
def FinitePrefixPermutation.admissible_polynomial_family_estimate (c : FinitePrefixPermutation i u u') (p : ℕ) [Fact p.Prime] : residue_linear_subgroup p := residue_action_of_fin_perm c.σ c.fin
theorem FinitePrefixPermutation.prefix_permutation_apply (c : FinitePrefixPermutation i u u') (n : ℕ) : (c.admissible_polynomial_family_estimate p).1 (e p n) = e p (c.σ n) := measure_relation_eq _ _ n
theorem FinitePrefixPermutation.rescale_form_equivariant (c : FinitePrefixPermutation i u u') {d : finite_coordinate_space p} (h : lattice_atlas_compatible p i d) : (c.admissible_polynomial_family_estimate p).1 (rescale_invariant_form u d) = rescale_invariant_form u' d :=
  LinearMap.eqOn_span' (f := (c.admissible_polynomial_family_estimate p).1.toLinearMap ∘ₗ rescale_invariant_form u) (g := rescale_invariant_form u')
    (by rintro _ ⟨m, hm, rfl⟩; simp [c.prefix_permutation_apply, c.eq m hm]) (mem_initial_span_of_compatible h)
theorem reindexed_chart_vanishes_off_initial_image {φ : CommonFormallyEtaleHypersurfaceChart p} (h : ∀ l, i ≤ l → φ (e p l) = 0) {n : ℕ} (hn : ∀ m < i, u m ≠ n) :
    chart_condition_reindex u φ (e p n) = 0 := by
  by_cases h' : n ∈ Set.range u
  · obtain ⟨m, rfl⟩ := h'
    rw [← reindex_basis, reindex_chart_apply, h m (not_lt.1 fun hm => hn m hm rfl)]
  · exact reindexed_chart_zero_off_range φ h'
theorem FinitePrefixPermutation.chart_reindex_equivariant (c : FinitePrefixPermutation i u u') {φ : CommonFormallyEtaleHypersurfaceChart p} (h : ∀ l, i ≤ l → φ (e p l) = 0) :
    chart_action_reindex (c.admissible_polynomial_family_estimate p) (chart_condition_reindex u φ) = chart_condition_reindex u' φ := exists_reduction_factorization fun n => by
  obtain ⟨n, rfl⟩ := c.σ.surjective n
  have : chart_action_reindex (c.admissible_polynomial_family_estimate p) (chart_condition_reindex u φ) (e p (c.σ n)) = chart_condition_reindex u φ (e p n) := by simp [← c.prefix_permutation_apply]
  rw [this]
  by_cases hn : ∃ m < i, u m = n
  · obtain ⟨m, hm, rfl⟩ := hn
    rw [c.eq m hm, ← reindex_basis, ← reindex_basis, reindex_chart_apply, reindex_chart_apply]
  · rw [reindexed_chart_vanishes_off_initial_image h (by simpa using hn), reindexed_chart_vanishes_off_initial_image h fun m hm e => hn ⟨m, hm, ?_⟩]
    exact c.σ.injective ((c.eq m hm).trans e)

omit hp in
theorem factorial_exp_bound_comp_injective : Function.Injective (sum_sq_norm_inner_matrix_mul_vec_eq p) := fun _ _ e => congrArg Prod.snd e
theorem invariant_pair_approximation_image (S : Finset ℕ) (ω ω' : characteristic_locus) :
    exists_integral_tuple_of_valuation_bound (S.image (sum_sq_norm_inner_matrix_mul_vec_eq p)) ω ω' ↔ ∀ l ∈ S, exists_geometric_bound_of_generators p l ω = exists_geometric_bound_of_generators p l ω' := by
  rw [coefficient_order_condition.invariant_pair_approximation_iff, Finset.forall_mem_image]
  refine forall₂_congr fun l _ => ?_
  have : Setoid.ker (exists_geometric_bound_of_generators p l) = exists_integral_tuple_of_valuation_bound {sum_sq_norm_inner_matrix_mul_vec_eq p l} := factorial_exp_bound_spec hp.out.two_le l
  rw [← Setoid.ker_def, this, coefficient_order_condition.invariant_pair_approximation_iff]
  simp
theorem FinitePrefixPermutation.move_prefix_image (c : FinitePrefixPermutation i u u') (S : Finset ℕ) :
    (exists_integral_tuple_of_valuation_bound (S.image (sum_sq_norm_inner_matrix_mul_vec_eq p))).move (exists_polynomial_lift_with_support (c.admissible_polynomial_family_estimate p)).1 = exists_integral_tuple_of_valuation_bound ((S.image c.σ).image (sum_sq_norm_inner_matrix_mul_vec_eq p)) := by
  have coord : ∀ l ω, exists_geometric_bound_of_generators p l ((exists_polynomial_lift_with_support (c.admissible_polynomial_family_estimate p)).1.symm ω) = exists_geometric_bound_of_generators p (c.σ l) ω := fun l ω => by
    have := congrFun (residue_reindex_action (c.admissible_polynomial_family_estimate p) (e p l)) ω
    rwa [c.prefix_permutation_apply, e, e, gram_single_eq, gram_single_eq] at this
  ext ω ω'
  simp only [coefficient_order_condition.move_iff_1, invariant_pair_approximation_image, Finset.forall_mem_image, coord]
theorem FinitePrefixPermutation.unimodular_lift_house_bound (c : FinitePrefixPermutation i u u') (S : Finset ℕ) :
    (exists_common_exceptional_integer (S.image (sum_sq_norm_inner_matrix_mul_vec_eq p))).move (exists_polynomial_lift_with_support (c.admissible_polynomial_family_estimate p)).1 = exists_common_exceptional_integer ((S.image c.σ).image (sum_sq_norm_inner_matrix_mul_vec_eq p)) := by
  obtain ⟨n, hn, hS⟩ := ((finitary_linear_group.eventually_finitary_condition (R := ZMod p) (c.admissible_polynomial_family_estimate p)).and
    (tendsto_finset_range.eventually_ge_atTop S)).exists
  have exists_polynomial_lift_with_support : Renaming (exists_polynomial_lift_with_support (c.admissible_polynomial_family_estimate p)).1 ((Finset.range n).image (sum_sq_norm_inner_matrix_mul_vec_eq p)) := renaming_of_generated_algebra all hp.out.two_le hn
  have keep : (Finset.range n).image c.σ = Finset.range n := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun l hl => ?_)
      (Finset.card_image_of_injective _ c.σ.injective).ge
    have := hn.2 l (Finset.mem_range.1 hl)
    rw [← e, c.prefix_permutation_apply] at this
    exact this (by simp [e])
  have split : ∀ S ⊆ Finset.range n, exists_common_exceptional_integer (S.image (sum_sq_norm_inner_matrix_mul_vec_eq p)) =
      exists_integral_tuple_of_valuation_bound ((Finset.range n \ S).image (sum_sq_norm_inner_matrix_mul_vec_eq p)) ⊓ exists_common_exceptional_integer ((Finset.range n).image (sum_sq_norm_inner_matrix_mul_vec_eq p)) := fun S hS => by
    rw [← prime_events_inter_eq_inf, ← Finset.image_sdiff _ _ factorial_exp_bound_comp_injective, Finset.sdiff_sdiff_eq_self hS]
  rw [split S hS, split _ ((Finset.image_subset_image hS).trans keep.le), RelationTerm.move_inf, exists_polynomial_lift_with_support.move_prefix_image.2, c.move_prefix_image,
    Finset.image_sdiff _ _ c.σ.injective, keep]
theorem FinitePrefixPermutation.move (c : FinitePrefixPermutation i u u') : (exists_integral_tuple_of_valuation_bound (prime_measure_indices p u i)).move (exists_polynomial_lift_with_support (c.admissible_polynomial_family_estimate p)).1 = exists_integral_tuple_of_valuation_bound (prime_measure_indices p u' i) ∧
    (exists_common_exceptional_integer (prime_measure_indices p u i)).move (exists_polynomial_lift_with_support (c.admissible_polynomial_family_estimate p)).1 = exists_common_exceptional_integer (prime_measure_indices p u' i) := by
  have prime_degree_bounds_map_cast_int_matrix : ∀ u : ℕ ↪ ℕ, prime_measure_indices p u i = ((Finset.range i).image u).image (sum_sq_norm_inner_matrix_mul_vec_eq p) := fun u => by
    rw [Finset.image_image]; rfl
  have : ((Finset.range i).image u).image c.σ = (Finset.range i).image u' := by
    rw [Finset.image_image]
    exact Finset.image_congr fun m hm => c.eq m (Finset.mem_range.1 hm)
  rw [prime_degree_bounds_map_cast_int_matrix, prime_degree_bounds_map_cast_int_matrix, ← this]
  exact ⟨c.move_prefix_image _, c.unimodular_lift_house_bound _⟩
omit hp in
theorem disjoint_of_disjoint_embedding_ranges (h : Disjoint (Set.range u) (Set.range u')) : Disjoint (prime_measure_indices p u i) (prime_measure_indices p u' i) := by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨m', -, e⟩ := Finset.mem_image.1 hn'
  exact Set.disjoint_left.1 h ⟨m, rfl⟩ ⟨m', factorial_exp_bound_comp_injective e⟩

theorem uniformization_slice (ι : ℕ ↪ ℕ) {d : finite_coordinate_space p} (hd : d ≠ 0) : siegel_uniformization_1 (gram_form_eq_quadratic_of_sum p ι d) :=
  (uniformization_of_linear_independent ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd)).comp
    (uniform_fibers_of_equiv (Equiv.funUnique Unit _))
theorem depends_on_prime_measure_indices (ι : ℕ ↪ ℕ) (φ : CommonFormallyEtaleHypersurfaceChart p) : DependsOn (chart_kernel_coordinates ι i φ) (prime_measure_indices p ι i : Set prime_measure_index) :=
  fun _ _ h => funext fun d => depends_on_of_support_subset_range ι d.2.1 h

theorem finite_family_decomposition {K : Type} [Field K] {W : NormalizedMeasureAction K} {Y : RelationTerm prime_measure_index} {I : Finset prime_measure_index} (h : Y.power_series_evaluation_condition I) :
    W.F (.finite_family_element Y I) = W.F (.F Y) ⊞₂ finite_coordinate_element W I := by
  have on := configuration_space.finite_filtration_of_relation h
  have lift : (configuration_space.finite_family_element Y I).lift ((1 : ℝ≥0) : ℝ) I = .F Y := by
    funext t
    simp only [configuration_space.lift, configuration_space.relative_differential_annulus_bound, configuration_space.finite_family_element, configuration_space.F, NNReal.coe_one, tsub_le_iff_right, neg_add_cancel, zero_add]
    split_ifs
    · rw [bot_sup_eq]
      refine le_bot_iff.1 fun a b e => funext fun n => ?_
      by_cases hn : n ∈ I
      exacts [coefficient_order_condition.invariant_pair_approximation_iff.1 e.1 n hn, coefficient_order_condition.uniform_criterion_iff_congruent.1 e.2 n hn]
    · refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
      have mab_100 : exists_integral_tuple_of_valuation_bound I a fun n => if n ∈ I then a n else b n := coefficient_order_condition.invariant_pair_approximation_iff.2 fun n hn => (ite_eq_left hn).symm
      exact (Y ⊓ exists_common_exceptional_integer I ⊔ exists_integral_tuple_of_valuation_bound I).trans' (le_sup_right (a := Y ⊓ exists_common_exceptional_integer I) mab_100) (le_sup_left (b := exists_integral_tuple_of_valuation_bound I)
        ⟨Y.trans' (Y.symm' (h mab_100)) e, coefficient_order_condition.uniform_criterion_iff_congruent.2 fun n hn => ite_eq_right hn⟩)
    · exact top_sup_eq _
  have the_104 := W.configuration_add_relation on (configuration_space.empty_configuration_filtration (I := ∅)) (Finset.disjoint_empty_right I)
  rw [configuration_space.add_zero_and_zero_add, (W.configuration_filtration_compatible I).filtration_split_iff] at the_104
  rw [← lift, W.lift 1 I _ on, one_smul, binary_sum_comm (W.F (.F _))]
  exact (HomogeneousEliminationData.presentation_support_restriction (W.configuration_filtration_compatible I) the_104).symm

variable {W : prime_measure_space_2 p} (D : CommonMeasureFamily W)
theorem valuation_matrix_projection_eq {d : finite_coordinate_space p} (hd : d ≠ 0) : (D.B all).F 1 d = witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum p all d) :=
  (D.link all 1 d (measurable_bounded_on_fundamental_interval.const 1) hd).trans (D.one _ (uniformization_slice all hd))
theorem smul_frame_apply (g : residue_linear_subgroup p) {d : finite_coordinate_space p} (hd : d ≠ 0) : exists_polynomial_lift_with_support g • (D.B all).F 1 d = (D.B all).F 1 (g.1 d) := by
  rw [valuation_matrix_projection_eq D hd, valuation_matrix_projection_eq D (by simpa using hd), smul_local_observable _ (uniformization_slice all hd).1, residue_reindex_action]
theorem smul_chart_apply (g : residue_linear_subgroup p) {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) :
    exists_polynomial_lift_with_support g • (D.B all).H 1 φ = (D.B all).H 1 (chart_action_reindex g φ) := by
  obtain ⟨n, ⟨hg, hg'⟩, h₁, h₂⟩ := (((finitary_linear_group.eventually_finitary_condition (R := ZMod p) g).and (finitary_linear_group.eventually_finitary_condition (R := ZMod p) g⁻¹)).and
    ((eventually_forall_ge_atTop.2 hφ.2).and (eventually_forall_ge_atTop.2 (hφ.chart_action_reindex g).2))).exists
  have exists_polynomial_lift_with_support : Renaming (exists_polynomial_lift_with_support g).1 (prime_measure_indices p all n) := renaming_of_generated_algebra all hp.out.two_le hg
  have neg : PrimeMeasureBounds_6.exists_polynomial_lift_with_support g • finite_coordinate_element W (prime_measure_indices p all n) = finite_coordinate_element W (prime_measure_indices p all n) :=
    (FilteredNilpotentGenerators.counterexample_condition_congr (B := ⟨_, _⟩) (B' := .extract_weighted_indices _) exists_polynomial_lift_with_support.move_prefix_image.2).trans (one_smul _ _)
  have val : ∀ ω d, prime_power_lift_condition_reindex (PrimeMeasureBounds_6.exists_polynomial_lift_with_support g) (chart_kernel_coordinates all n φ) ω d = gram_form_eq_quadratic_of_sum p all (g.1 d) ω := fun ω d =>
    congrFun (residue_reindex_action g d) ω
  rw [D.finite_support_test all φ n h₁ hφ.1, D.finite_support_test all _ n h₂ (hφ.chart_action_reindex g).1, smul_box_add, neg, smul_local_observable _ ⟨_, depends_on_prime_measure_indices all φ⟩]
  refine congrArg (· ⊞₂ _) (valuation_matrix_eq_of_same_fibers (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun d => ?_)
  · rw [val, val]
    exact congrFun h ⟨g.1 d, generated_function_algebra_of_residue_subgroup hg d.2.1, by simpa using d.2.2⟩
  · have := congrFun h ⟨g.1.symm d, generated_function_algebra_of_residue_subgroup hg' d.2.1, d.2.2⟩
    rwa [val, val, LinearEquiv.apply_symm_apply] at this

structure PrefixEquivariantFamily (i : ℕ) (y : (ℕ ↪ ℕ) → W.M.F) : Prop where
  differential_height_data_of_coordinates_2 : ∃ x : configuration_space prime_measure_index, x.FiniteLeftContinuousFiltration (prime_measure_indices p all i) ∧ W.F x = y all
  carry : ∀ u u' (c : FinitePrefixPermutation i u u'), exists_polynomial_lift_with_support (c.admissible_polynomial_family_estimate p) • y u = y u'
theorem PrefixEquivariantFamily.exists_filtration_preimage {y : (ℕ ↪ ℕ) → W.M.F} (h : PrefixEquivariantFamily i y) (u : ℕ ↪ ℕ) :
    ∃ x : configuration_space prime_measure_index, x.FiniteLeftContinuousFiltration (prime_measure_indices p u i) ∧ W.F x = y u := by
  obtain ⟨x, on, hx⟩ := h.differential_height_data_of_coordinates_2
  obtain ⟨c⟩ := FinitePrefixPermutation.nonempty_blowup_comparison i all u
  exact ⟨_, on.move c.move.1 c.move.2, by rw [← smul_eq_move_of_eventual_residue_model _ ⟨_, on⟩, hx, h.carry]⟩

theorem eventually_prefix_equivariant_vector {d : finite_coordinate_space p} (hd : d ≠ 0) : ∀ᶠ i in atTop, PrefixEquivariantFamily i fun u => (D.B all).F 1 (rescale_invariant_form u d) := by
  filter_upwards [tendsto_finset_range.eventually_ge_atTop d.support] with i hi
  refine ⟨⟨_, configuration_space.filtration_of_evaluation_condition (depends_on_iff_kernel_condition.1 (depends_on_of_support_subset_range all hi)), ?_⟩, fun u u' c => ?_⟩
  · rw [show rescale_invariant_form all d = d from Finsupp.mapDomain_id, valuation_matrix_projection_eq D hd, witt_lift_matrix_condition]
  · rw [smul_frame_apply D _ (rescale_invariant_form_ne_zero hd), c.rescale_form_equivariant hi]
theorem eventually_prefix_equivariant_covector {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) : ∀ᶠ i in atTop, PrefixEquivariantFamily i fun u => (D.B all).H 1 (chart_condition_reindex u φ) := by
  filter_upwards [eventually_forall_ge_atTop.2 hφ.2] with i hi
  refine ⟨⟨_, configuration_space.finite_filtration_of_relation (depends_on_iff_kernel_condition.1 (depends_on_prime_measure_indices all φ)), ?_⟩, fun u u' c => ?_⟩
  · have : chart_condition_reindex all φ = φ := exists_reduction_factorization fun n => (congrArg _ (reindex_basis all n).symm).trans (reindex_chart_apply all φ _)
    rw [this, D.finite_support_test all φ i hi hφ.1, finite_family_decomposition (depends_on_iff_kernel_condition.1 (depends_on_prime_measure_indices all φ)), witt_lift_matrix_condition]
  · rw [smul_chart_apply D _ (hφ.chart_condition_reindex u), c.chart_reindex_equivariant hi]

end Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6
