module

public import P.IntegrableCharacterSum_M63145
public import P.BoundedMultiplierOfCellBounds_M26407
import P.ObservableRelationPrimePowerZeroOne_M31879

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p}

abbrev ReductionCompatible (W : prime_measure_space_2 p) (j : ℕ) : Type := (characteristic_locus → ZMod (p ^ j)) → W.M.F
def invariant_form_matrix (W : prime_measure_space_2 p) (j : ℕ) : ReductionCompatible W j := fun E => prime_power_fiber_scaling_finset_sum (Finset.range j) fun i => witt_lift_matrix_condition W (dist_le_of_rare_residue_error p i ∘ E)
def filtered_generator_reduction (W : prime_measure_space_2 p) (j : ℕ) (B : FilteredNilpotentGenerators) : ReductionCompatible W j := fun E =>
  prime_power_fiber_scaling_finset_sum (Finset.range j) fun i => witt_lift_matrix_condition W (fun ω => (E ω).val / p ^ i) ⊞₂ B.exi_106 W
def residue_profile_mem (D : CommonMeasureFamily W) (j : ℕ) (γ : ℕ → ℝ → ℝ≥0) : ReductionCompatible W j := fun E =>
  prime_power_fiber_scaling_finset_sum (Finset.range j) fun i => D.indicator_transform_at_six (γ i) (admissible_ray_of_local_bounds p i ∘ E)
abbrev ReductionCompatible.up {j : ℕ} (n : ℕ) (x : ReductionCompatible W j) : ReductionCompatible W n := fun E => x (dist_le_of_rare_residue_error p j ∘ E)
def reduction_compatible_succ {j : ℕ} (G : ReductionCompatible W j) : ReductionCompatible W (j + 1) := fun L => witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L) ⊞₂ G (reduce_prime_power p j ∘ L)
variable (D : CommonMeasureFamily W) (η l : ℝ)
def witt_lift_comparison (j : ℕ) : ReductionCompatible W j := residue_profile_mem D j fun _ => window_indicator η l
def ConvexCoordinateChart (j : ℕ) : ReductionCompatible W j := residue_profile_mem D j fun _ => 1 - window_indicator η l
def val_166 (j : ℕ) : ReductionCompatible W (j + 1) := fun L => ConvexCoordinateChart D η l j (reduce_prime_power p j ∘ L)
def localized_weight_1 (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) (i : ℕ) : ℝ → ℝ≥0 :=
  (if i < j then ϱ • window_indicator η l else 0) + (if i = 0 then γ * (1 - window_indicator η l) else 0) + if i = j then γ * window_indicator η l else 0
def coefficient_bound_of_algebraic_independence (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) : ReductionCompatible W (j + 1) := residue_profile_mem D (j + 1) (localized_weight_1 η l j ϱ γ)

structure Num_100 (j : ℕ) (G : ReductionCompatible W j) : Prop where
  equivariant_filtration_assignment_of_approx : EquivariantFiltrationAssignment G
  unit : ∀ (β : (ZMod (p ^ j))ˣ) E, siegel_uniformization_1 E → G (fun ω => β * E ω) = G E
  flat : Le G G
  mab_100 : ∀ E, siegel_uniformization_1 E → SquareCornerBounds (invariant_form_matrix W j E) (G E) (witt_lift_comparison D η l j E)
  mass : ∀ E, siegel_uniformization_1 E → matrix_family_bilinear_form (witt_lift_matrix_condition W E) (G E) = j * det_scaled_evaluations_eq_smul η
  up_le_1 : Le (G.up (j + 1)) (reduction_compatible_succ G)

variable {D η l} [W.IsDense]
set_option linter.unusedSectionVars false
open PrimeAverages
private theorem range_intermediate_field_map {i j : ℕ} (h : i ∈ Finset.range j) : Finset.range i ⊆ Finset.range j :=
  Finset.range_subset_range.2 (Finset.mem_range.1 h).le
omit [W.IsDense] in
private theorem bounded_indicator_transform_of_uniformization {j i : ℕ} {E : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 E) (hi : i < j) {γ : ℝ → ℝ≥0}
    (hγ : measurable_bounded_on_fundamental_interval p γ) : bou_100 (admissible_ray_of_local_bounds p i ∘ E) (D.indicator_transform_at_six γ (admissible_ray_of_local_bounds p i ∘ E)) := (D.eqv γ hγ).exists_base_coordinates_of_galois_stable_line (uniformization_reduce hE hi)
omit [W.IsDense] in
private theorem bounded_invariant_form_matrix {j : ℕ} {E : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 E) : bou_100 E (invariant_form_matrix W j E) :=
  (box_cone_and_is_closed_of_bounded_parameters E).1.prime_power_fiber_scaling_finset_sum fun _ _ => (bounded_parameter_set_of_loc (hE.1.comp _)).mono (observable_relation_comp_1 _ E)

theorem compatible_pair_and_cone_bounds {j : ℕ} {B : FilteredNilpotentGenerators} {E : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 E) (hB : B.Is E) :
    Mri_100.compatible_ring_filtrations (invariant_form_matrix W j E) (filtered_generator_reduction W j B E) ∧ (mem_polar_cone_1 (invariant_form_matrix W j E) ∧ bou_100 E (invariant_form_matrix W j E)) ∧
      (mem_polar_cone_1 (filtered_generator_reduction W j B E) ∧ B.power_series_evaluation_condition (filtered_generator_reduction W j B E)) ∧
      (∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, measurable_bounded_on_fundamental_interval p (γ i)) → Mri_100.weighted_witt_matrix_condition (invariant_form_matrix W j E) (filtered_generator_reduction W j B E) (residue_profile_mem D j γ E)) ∧
      ∀ y, B.uniform_polynomial_criterion W y → Mri_100.weighted_witt_matrix_condition (invariant_form_matrix W j E) (filtered_generator_reduction W j B E) y := by
  have transfer_invariant_valuation_predicate := fun i (hi : i ∈ Finset.range j) => binary_sum_eq_zero_of_polar_condition (W := W) hE hB (range_intermediate_field_map hi)
    (residue_error_valuation_eq (Finset.mem_range.1 hi).le) (congrArg (· ⊞₂ B.exi_106 W) (residue_family_range_difference (Finset.mem_range.1 hi).le))
  obtain ⟨adj_100, preserved_under_nonneg_shift, mem_polar_cone, the_104⟩ := admissible_polar_cone_estimate (Finset.range j) (fun i hi => (transfer_invariant_valuation_predicate i hi).1)
    (fun i hi k hk => by
      obtain ⟨adj_100, -, -, digit, neg, -⟩ := transfer_invariant_valuation_predicate i hi
      have mem := fun s => coordinate_matrix_mem hE (s := s) (box_cone_of_sum_eq_zero adj_100) fun a ha => digit a ha _ (bounded_parameter_set_of_loc (hE.1.comp _))
      rw [residue_error_valuation_eq (Finset.mem_range.1 hk).le, residue_family_range_difference (Finset.mem_range.1 hk).le]
      exact ⟨mem _ (range_intermediate_field_map hk), HomogeneousEliminationData.box adj_100 (mem _ Finset.sdiff_subset) neg⟩)
    (fun i hi => (transfer_invariant_valuation_predicate i hi).2.1) fun i hi => (transfer_invariant_valuation_predicate i hi).2.2.1
  have compatible_pair_of_eval_ne_zero : Mri_100.compatible_ring_filtrations (invariant_form_matrix W j E) (filtered_generator_reduction W j B E) := adj_100
  refine ⟨adj_100, ⟨preserved_under_nonneg_shift, bounded_invariant_form_matrix hE⟩, ⟨mem_polar_cone, (box_cone_and_is_closed B).1.prime_power_fiber_scaling_finset_sum fun i _ => (box_cone_and_is_closed B).1.box _ ?_ _ B.power_series_evaluation_conditions.2⟩,
    fun γ hγ => (compatible_pair_of_eval_ne_zero.filtration_split_iff _).2 (the_104 _ fun i hi => ?_),
    fun y hy => (compatible_pair_of_eval_ne_zero.filtration_split_iff _).2 (the_104 _ fun i hi => (transfer_invariant_valuation_predicate i hi).2.2.2.2.2 y hy)⟩
  · have fn := observable_relation_comp_1 (fun x : ZMod (p ^ j) => x.val / p ^ i) E
    exact ((bounded_parameter_set_of_loc (hE.1.smooth_curve_pair_function fn)).mono fn).on hB.ge
  · exact (box_cone_of_sum_eq_zero (transfer_invariant_valuation_predicate i hi).1).prime_power_fiber_scaling_finset_sum fun a ha => (transfer_invariant_valuation_predicate i hi).2.2.2.1 a (Finset.mem_range.1 ha) _
      (bounded_indicator_transform_of_uniformization hE (Finset.mem_range.1 ha) (hγ a))
theorem invariant_form_equiv (j : ℕ) : Eqv (invariant_form_matrix W j) := fun g E hE => by
  rw [invariant_form_matrix, smul_finset_sum_character_1]
  exact finset_sum_character_congr_1 fun i _ => smul_local_observable g (hE.1.comp _)

private theorem uniform_independent_residue_digits {j : ℕ} {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L) :
    siegel_uniformization_1 (admissible_ray_of_local_bounds p 0 ∘ L) ∧ siegel_uniformization_1 (reduce_prime_power p j ∘ L) ∧ Indep (admissible_ray_of_local_bounds p 0 ∘ L) (reduce_prime_power p j ∘ L) :=
  uniform_pair_iff.1 (uniform_comp_bijective hL (bijective_residue_digit_split j))
private theorem ray_reduction_comp {j : ℕ} (i : ℕ) (L : characteristic_locus → ZMod (p ^ (j + 1))) :
    admissible_ray_of_local_bounds p i ∘ reduce_prime_power p j ∘ L = admissible_ray_of_local_bounds p (i + 1) ∘ L := funext fun _ => residue_digit_reduce_prime_power i j _
omit [W.IsDense] in
private theorem valuation_reduction_sum {i j : ℕ} (hi : i ≤ j) {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L) :
    witt_lift_matrix_condition W (dist_le_of_rare_residue_error p (i + 1) ∘ L) = witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L) ⊞₂ witt_lift_matrix_condition W (dist_le_of_rare_residue_error p i ∘ reduce_prime_power p j ∘ L) := by
  rw [← (independent_sum_and_orthogonality ((uniform_independent_residue_digits hL).2.2.mono (fun _ _ e => e) (observable_relation_comp_1 _ _))).1]
  refine valuation_matrix_eq_of_same_fibers (fun _ _ e => (reduction_eq_iff_digits_eq (by omega)).2 fun a ha => ?_) fun _ _ e => ?_
  · rcases a with _ | a
    · exact congrArg Prod.fst e
    · simpa only [Function.comp, residue_digit_reduce_prime_power] using (reduction_eq_iff_digits_eq hi).1 (congrArg Prod.snd e) a (by omega)
  · have e := (reduction_eq_iff_digits_eq (by omega)).1 e
    exact Prod.ext (e 0 (by omega)) ((reduction_eq_iff_digits_eq hi).2 fun a ha => by
      simpa only [Function.comp, residue_digit_reduce_prime_power] using e (a + 1) (by omega))
omit [W.IsDense] in
private theorem residual_additivity_exception {j : ℕ} {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L) :
    witt_lift_matrix_condition W L = witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L) ⊞₂ witt_lift_matrix_condition W (reduce_prime_power p j ∘ L) := by
  simpa only [Function.comp_def, residue_comp_self] using valuation_reduction_sum (W := W) le_rfl hL

theorem invariant_form_succ {j : ℕ} {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L) :
    invariant_form_matrix W (j + 1) L = (j : ℝ≥0) • witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L) ⊞₂ invariant_form_matrix W j (reduce_prime_power p j ∘ L) ∧
    invariant_form_matrix W (j + 1) L = invariant_form_matrix W j (dist_le_of_rare_residue_error p j ∘ L) ⊞₂ witt_lift_matrix_condition W (dist_le_of_rare_residue_error p j ∘ L) := by
  obtain ⟨𝒦, flat, digit⟩ := exists_cone_of_valuation_matrices (W := W) hL
  have low : ∀ i < j + 1, witt_lift_matrix_condition W (dist_le_of_rare_residue_error p i ∘ L) ∈ 𝒦 := fun i hi =>
    residue_error_valuation_eq (W := W) (E := L) hi.le ▸ coordinate_matrix_mem hL (box_cone_generated flat) digit (Finset.range_subset_range.2 hi.le)
  have high : ∀ i ∈ Finset.range j, witt_lift_matrix_condition W (dist_le_of_rare_residue_error p i ∘ reduce_prime_power p j ∘ L) ∈ 𝒦 := fun i hi => by
    rw [residue_error_valuation_eq (Finset.mem_range.1 hi).le]
    exact coordinate_matrix_mem (uniform_independent_residue_digits hL).2.1 (box_cone_generated flat)
      (fun a ha => ray_reduction_comp a L ▸ digit (a + 1) (by omega)) (range_intermediate_field_map hi)
  constructor
  · rw [invariant_form_matrix, sum_character_range_succ flat low, residue_error_valuation_eq (Nat.zero_le _), Finset.range_zero, empty_coordinate_matrix_zero, zero_box_add_1,
      finset_sum_character_congr_1 fun i hi => valuation_reduction_sum (Finset.mem_range.1 hi).le hL,
      pair_finset_sum flat (fun _ _ => digit 0 (by omega)) high, sum_character_const flat (digit 0 (by omega)), Finset.card_range]
    rfl
  · rw [invariant_form_matrix, character_sum_range_succ flat low]
    refine congrArg (· ⊞₂ _) (finset_sum_character_congr_1 fun i hi => congrArg _ (funext fun ω => ?_))
    exact (residue_residue (Finset.mem_range.1 hi).le j.le_succ _).symm

private theorem exists_admissible_ray_in_polar (D : CommonMeasureFamily W) {j : ℕ} {E : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 E) :
    ∃ 𝒦 : Set W.M.F, AdditivePairingCone 𝒦 ∧ (∀ γ, measurable_bounded_on_fundamental_interval p γ → ∀ i < j, D.indicator_transform_at_six γ (admissible_ray_of_local_bounds p i ∘ E) ∈ 𝒦) ∧ ∀ x ∈ 𝒦, mem_polar_cone_1 x :=
  let ⟨𝒦, flat, mem, preserved_under_nonneg_shift, _⟩ := D.flat (siegel_uniformization_digits hE)
  ⟨𝒦, flat, fun γ hγ i hi => mem γ ⟨i, hi⟩ hγ, fun x hx => (preserved_under_nonneg_shift x hx).1⟩

theorem residue_profile_equivariant {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) : EquivariantFiltrationAssignment (residue_profile_mem D j γ) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · rw [residue_profile_mem, smul_finset_sum_character_1]
    exact finset_sum_character_congr_1 fun i hi => D.eqv _ (h i) g _ (uniformization_reduce hE (Finset.mem_range.1 hi))
  · obtain ⟨𝒦, flat, mem, preserved_under_nonneg_shift⟩ := exists_admissible_ray_in_polar D hE
    exact preserved_under_nonneg_shift _ ((box_cone_generated flat).prime_power_fiber_scaling_finset_sum fun i hi => mem _ (h i) i (Finset.mem_range.1 hi))
theorem residue_profile_add_smul {j : ℕ} {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (h' : ∀ i, measurable_bounded_on_fundamental_interval p (γ' i)) (c : ℝ≥0)
    {E : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 E) : residue_profile_mem D j (γ + γ') E = residue_profile_mem D j γ E ⊞₂ residue_profile_mem D j γ' E ∧
      residue_profile_mem D j (c • γ) E = c • residue_profile_mem D j γ E ∧
      matrix_family_bilinear_form (residue_profile_mem D j γ E) (residue_profile_mem D j γ' E) = ∑ i ∈ Finset.range j, ∫ μ, (γ i μ * γ' i μ : ℝ) ∂D.m := by
  obtain ⟨𝒦, flat, mem, -⟩ := exists_admissible_ray_in_polar D hE
  have m := fun i (hi : i ∈ Finset.range j) => mem _ (h i) i (Finset.mem_range.1 hi)
  have m' := fun i (hi : i ∈ Finset.range j) => mem _ (h' i) i (Finset.mem_range.1 hi)
  have u := fun i (hi : i ∈ Finset.range j) => uniformization_reduce hE (Finset.mem_range.1 hi)
  unfold residue_profile_mem
  refine ⟨?_, ?_, ?_⟩
  · rw [← pair_finset_sum flat m m']
    exact finset_sum_character_congr_1 fun i hi => D.add (h i) (h' i) (u i hi)
  · rw [smul_finset_sum_character]
    exact finset_sum_character_congr_1 fun i hi => D.smul (h i) (u i hi) c
  · rw [polar_family_comparison_1 flat ((box_cone_generated flat).prime_power_fiber_scaling_finset_sum m) m']
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [matrix_family_pairing_comm, polar_family_comparison_1 flat (m' i hi) m, Finset.sum_eq_single_of_mem i hi, matrix_family_pairing_comm, D.independent_sum_matrix_estimate (h i) (h' i) (u i hi)]
    intro k hk hki
    exact bilinear_form_eq_zero_of_indep (indep_rays_of_ne hE (Finset.mem_range.1 hi) (Finset.mem_range.1 hk) hki.symm)
      ((D.equivariant_filtration_assignment_of_approx (h' i)).preserved_under_nonneg_shift _ (u i hi)) ((D.eqv _ (h' i)).exists_base_coordinates_of_galois_stable_line (u i hi)) ((D.eqv _ (h k)).exists_base_coordinates_of_galois_stable_line (u k hk))
theorem residue_profile_one {j : ℕ} {E : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 E) : residue_profile_mem D j (fun _ => 1) E = witt_lift_matrix_condition W E := by
  obtain ⟨𝒦, flat, digit⟩ := exists_cone_of_valuation_matrices (W := W) hE
  rw [valuation_condition_residue_invariant, valuation_character_eq_sum hE flat digit subset_rfl]
  exact finset_sum_character_congr_1 fun i hi => D.one _ (uniformization_reduce hE (Finset.mem_range.1 hi))
theorem residue_profile_up {j n : ℕ} (h : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) {E : characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 E) : (residue_profile_mem D j γ).up n E = residue_profile_mem D n (fun i => if i < j then γ i else 0) E := by
  obtain ⟨𝒦, flat, mem, -⟩ := exists_admissible_ray_in_polar D hE
  unfold ReductionCompatible.up residue_profile_mem
  beta_reduce
  rw [sum_range_eq_of_tail_zero flat h (fun i hi => by rw [ite_eq_left hi]; exact mem _ (hγ i) i (hi.trans_le h))
    fun i hi hi' => by rw [ite_eq_right hi.not_gt, D.exists_bounded_local_ideal_expansion (uniformization_reduce hE hi')]]
  refine finset_sum_character_congr_1 fun i hi => ?_
  rw [ite_eq_left (Finset.mem_range.1 hi)]
  exact congrArg _ (funext fun ω => ray_truncate_of_lt (Finset.mem_range.1 hi) h _)
private theorem residue_profile_prime_power_split {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) {L : characteristic_locus → ZMod (p ^ (j + 1))}
    (hL : siegel_uniformization_1 L) : residue_profile_mem D (j + 1) γ L =
      D.indicator_transform_at_six (γ 0) (admissible_ray_of_local_bounds p 0 ∘ L) ⊞₂ residue_profile_mem D j (fun i => γ (i + 1)) (reduce_prime_power p j ∘ L) := by
  obtain ⟨𝒦, flat, mem, -⟩ := exists_admissible_ray_in_polar D hL
  unfold residue_profile_mem
  simp only [ray_reduction_comp]
  exact sum_character_range_succ flat fun i hi => mem _ (hγ i) i hi
theorem square_corner_bounds_of_form {j n : ℕ} (h : j ≤ n) {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) {x x' : W.M.F}
    (hx : bou_100 (dist_le_of_rare_residue_error p j ∘ E) x) (hx' : bou_100 (dist_le_of_rare_residue_error p j ∘ E) x') (hn : SquareCornerBounds (invariant_form_matrix W j (dist_le_of_rare_residue_error p j ∘ E)) x x') :
    SquareCornerBounds (invariant_form_matrix W n E) x x' := by
  induction n, h using Nat.le_induction with
  | base => simpa only [Function.comp_def, residue_comp_self] using hn
  | succ n h ih =>
    have hle_121 : siegel_uniformization_1 (dist_le_of_rare_residue_error p n ∘ E) := hE.comp (residue_map_of_le n.le_succ)
    have e : dist_le_of_rare_residue_error p j ∘ E = dist_le_of_rare_residue_error p j ∘ dist_le_of_rare_residue_error p n ∘ E := funext fun ω => (residue_residue h n.le_succ _).symm
    rw [e] at hx hx' hn
    obtain ⟨B, hB⟩ := exists_filtered_generators hle_121
    have the_104 : ∀ {y : W.M.F}, bou_100 (dist_le_of_rare_residue_error p n ∘ E) y → Mri_100.weighted_witt_matrix_condition (B.top W) (B.exi_106 W) y := fun hy =>
      FilteredNilpotentGenerators.weighted_condition_of_power_series (hy.on hB.ge)
    rw [(invariant_form_succ hE).2, ← hB.top]
    exact square_corner_weight_compatibility (ih hle_121 hx hx' hn) B.adj_100 B.adj_100 (the_104 (hx.mono (observable_relation_comp_1 _ _))) (the_104 (bounded_invariant_form_matrix hle_121))
      (the_104 (hx'.mono (observable_relation_comp_1 _ _))) (the_104 (bounded_invariant_form_matrix hle_121))
theorem SquareCornerBounds.admissible_ray_of_local_bounds {j : ℕ} {E : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 E) (hp : 3 ≤ p) {γ : ℕ → ℝ → ℝ≥0}
    (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) {x : W.M.F} (h : SquareCornerBounds (invariant_form_matrix W j E) x (residue_profile_mem D j γ E)) :
    (∀ t : ℝ≥0, mem_polar_cone_1 (x ⊞₂ t • invariant_form_matrix W j E)) ∧ filtration_integrability_condition x := by
  obtain ⟨B, hB⟩ := exists_filtered_generators hE
  obtain ⟨adj_100, n, n', the_104, -⟩ := compatible_pair_and_cone_bounds (D := D) hE hB
  refine ⟨SquareCornerBounds.preserved_under_nonneg_shift adj_100 (the_104 γ hγ) h ((residue_profile_equivariant hγ).preserved_under_nonneg_shift E hE) fun q hq => ?_, ?_⟩
  · exact (exists_common_orthogonal_point adj_100 ⟨n.1, n.2.parameter_condition_of_loc hE.1⟩ ⟨n'.1, n'.2.parameter_condition_of_loc⟩ hq).imp_right And.left
  · obtain ⟨𝒦, flat, mem, -⟩ := exists_admissible_ray_in_polar D hE
    have sub := D.integrable_character_sum hp (siegel_uniformization_digits hE) (fun i => γ i) fun i => hγ i
    rw [← sum_character_range_eq_univ flat fun i hi => mem _ (hγ i) i hi] at sub
    rw [filtration_integrability_condition, h.exists_computable_theta_level.1, h.exists_computable_theta_level.2.1]
    exact sub

omit [Fact p.Prime] in
private theorem window_indicator_eq_zero_or_one (η l μ : ℝ) : window_indicator η l μ = 0 ∨ window_indicator η l μ = 1 := by
  by_cases h : μ ∈ exists_group_factorization η l <;> simp [window_indicator, h]
private theorem measurable_bounded_one : measurable_bounded_on_fundamental_interval p 1 := measurable_bounded_on_fundamental_interval.const 1
private theorem window_complement_measurable (η l : ℝ) : measurable_bounded_on_fundamental_interval p (1 - window_indicator η l) := measurable_bounded_one.fg_adjoin_and_is_transcendence_basis (window_indicator_measurable_bounded_1 (p := p) η l).1
private theorem window_add_complement (η l : ℝ) : window_indicator η l + (1 - window_indicator η l) = 1 :=
  funext fun μ => by rcases window_indicator_eq_zero_or_one η l μ with h | h <;> simp [h]
theorem measurable_bounded_transform {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : measurable_bounded_on_fundamental_interval p γ) (i : ℕ) : measurable_bounded_on_fundamental_interval p (localized_weight_1 η l j ϱ γ i) := by
  have ite : ∀ (c : Prop) [Decidable c] {γ : ℝ → ℝ≥0}, measurable_bounded_on_fundamental_interval p γ → measurable_bounded_on_fundamental_interval p (if c then γ else 0) := fun c _ γ h => by
    split_ifs
    exacts [h, measurable_bounded_on_fundamental_interval.const 0]
  exact ((ite _ ((window_indicator_measurable_bounded_1 η l).smul ϱ)).add (ite _ (hγ.mul (window_complement_measurable η l)))).add
    (ite _ (hγ.mul (window_indicator_measurable_bounded_1 η l)))
private theorem integrable_of_bounded_on_interval_1 (D : CommonMeasureFamily W) {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) :
    Integrable (fun μ => (γ μ : ℝ)) D.m := by
  obtain ⟨fin, supp, -⟩ := D.fundamental_measure_spec
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [show Set.Ico 1 (p : ℝ) ∈ ae D.m from supp] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
private theorem int_101 (D : CommonMeasureFamily W) {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) D.m := integrable_of_bounded_on_interval_1 D (hγ.mul hγ')
private theorem localized_weight_formula (j : ℕ) (ϱ h_loc_11591 : ℝ≥0) (γ γ' : ℝ → ℝ≥0) (μ : ℝ) :
    ∑ i ∈ Finset.range (j + 1), (localized_weight_1 η l j ϱ γ i μ * localized_weight_1 η l j h_loc_11591 γ' i μ : ℝ) =
      ϱ * h_loc_11591 * (j * window_indicator η l μ) + γ μ * γ' μ := by
  rcases window_indicator_eq_zero_or_one η l μ with h | h
  · rw [Finset.sum_eq_single_of_mem 0 (by simp) fun i _ hi => by simp [localized_weight_1, ite_apply, h, hi]]
    simp [localized_weight_1, ite_apply, h]
  · rw [Finset.sum_range_succ, Finset.sum_congr rfl (g := fun _ => (ϱ * h_loc_11591 : ℝ)) fun i hi => by
      simp [localized_weight_1, ite_apply, h, Finset.mem_range.1 hi, (Finset.mem_range.1 hi).ne]]
    simp [localized_weight_1, ite_apply, h, mul_comm]
omit [Fact p.Prime] in
private theorem HomogeneousEliminationData.prime_power_modulus_comparison (h : HomogeneousEliminationData p η l) : 3 ≤ p := le_trans (by norm_num) h.meromorphic_data
theorem pairing_same_level (h : HomogeneousEliminationData p η l) {j : ℕ} {ϱ h_loc_11591 : ℝ≥0} {γ γ'} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ')
    {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L) : matrix_family_bilinear_form (coefficient_bound_of_algebraic_independence D η l j ϱ γ L) (coefficient_bound_of_algebraic_independence D η l j h_loc_11591 γ' L) =
      ϱ * h_loc_11591 * (j * det_scaled_evaluations_eq_smul η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂rea_101 p := by
  rw [coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence, (residue_profile_add_smul (measurable_bounded_transform hγ) (measurable_bounded_transform hγ') 0 hL).2.2, ← integral_finsetSum _ fun i _ =>
    int_101 D (measurable_bounded_transform hγ i) (measurable_bounded_transform hγ' i)]
  simp only [localized_weight_formula]
  rw [integral_add (((integrable_of_bounded_on_interval_1 D (window_indicator_measurable_bounded_1 η l)).const_mul _).const_mul _) (int_101 D hγ hγ'),
    integral_const_mul, integral_const_mul, D.measure_eq_real_line h.prime_power_modulus_comparison, h.window_indicator_moments.1]

section h_arg_2654
variable {j : ℕ} {E : characteristic_locus → ZMod (p ^ j)}
private theorem witt_lift_equivariant : EquivariantFiltrationAssignment (witt_lift_comparison D η l j) := residue_profile_equivariant fun _ => window_indicator_measurable_bounded_1 η l
private theorem convex_chart_equivariant : EquivariantFiltrationAssignment (ConvexCoordinateChart D η l j) := residue_profile_equivariant fun _ => window_complement_measurable η l
private theorem witt_chart_sum_eq_valuation_matrix (hE : siegel_uniformization_1 E) : witt_lift_comparison D η l j E ⊞₂ ConvexCoordinateChart D η l j E = witt_lift_matrix_condition W E := by
  rw [← residue_profile_one (D := D) hE, ← window_add_complement η l]
  exact (residue_profile_add_smul (fun _ => window_indicator_measurable_bounded_1 η l) (fun _ => window_complement_measurable η l) 0 hE).1.symm
private theorem witt_lift_chart_orthogonal (hE : siegel_uniformization_1 E) : matrix_family_bilinear_form (witt_lift_comparison D η l j E) (ConvexCoordinateChart D η l j E) = 0 := by
  rw [witt_lift_comparison, ConvexCoordinateChart, (residue_profile_add_smul (fun _ => window_indicator_measurable_bounded_1 η l) (fun _ => window_complement_measurable η l) 0 hE).2.2]
  refine Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  rcases window_indicator_eq_zero_or_one η l μ with h | h <;> simp [h]
private theorem witt_lift_norm_sq (h : HomogeneousEliminationData p η l) (hE : siegel_uniformization_1 E) : isi_100 (witt_lift_comparison D η l j E) ^ 2 = j * det_scaled_evaluations_eq_smul η := by
  have sq : ∀ μ, (window_indicator η l μ * window_indicator η l μ : ℝ) = window_indicator η l μ := fun μ => by
    rcases window_indicator_eq_zero_or_one η l μ with h | h <;> simp [h]
  rw [← pairing_self_eq_norm_sq, witt_lift_comparison, (residue_profile_add_smul (fun _ => window_indicator_measurable_bounded_1 η l) (fun _ => window_indicator_measurable_bounded_1 η l) 0 hE).2.2]
  simp [sq, D.measure_eq_real_line h.prime_power_modulus_comparison, h.window_indicator_moments.1]
private theorem chart_pairing_eq_square (hE : siegel_uniformization_1 E) : matrix_family_bilinear_form (witt_lift_matrix_condition W E) (ConvexCoordinateChart D η l j E) = isi_100 (ConvexCoordinateChart D η l j E) ^ 2 := by
  have compl := fun _ : ℕ => window_complement_measurable (p := p) η l
  rw [← pairing_self_eq_norm_sq, ← residue_profile_one (D := D) hE, ConvexCoordinateChart, (residue_profile_add_smul (fun _ => measurable_bounded_one) compl 0 hE).2.2,
    (residue_profile_add_smul compl compl 0 hE).2.2]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun μ => ?_)
  rcases window_indicator_eq_zero_or_one η l μ with h | h <;> simp [h]
end h_arg_2654

section F
variable {j : ℕ} {A A' : ReductionCompatible W j}
private theorem equivariant_assignment_successor (hA : EquivariantFiltrationAssignment A) : EquivariantFiltrationAssignment (reduction_compatible_succ A) := by
  refine ⟨fun g L hL => ?_, fun L hL => ?_⟩ <;> obtain ⟨e, L₁, ind⟩ := uniform_independent_residue_digits hL
  · rw [reduction_compatible_succ, smul_box_add, smul_local_observable g e.1, hA.eqv g _ L₁]
    rfl
  · exact (indep_sum_polar_properties ind (mem_polar_cone_of_local e.1) (bounded_parameter_set_of_loc e.1) (hA.eqv.exists_base_coordinates_of_galois_stable_line L₁)).2 (hA.preserved_under_nonneg_shift _ L₁)
omit [W.IsDense] in
private theorem reduction_succ_up {n : ℕ} (h : j ≤ n) (A : ReductionCompatible W j) : (reduction_compatible_succ A).up (n + 1) = reduction_compatible_succ (A.up n) := funext fun L => by
  have e₁ : admissible_ray_of_local_bounds p 0 ∘ dist_le_of_rare_residue_error p (j + 1) ∘ L = admissible_ray_of_local_bounds p 0 ∘ L := funext fun ω => ray_truncate_of_lt (by omega) (by omega) _
  have e₂ : reduce_prime_power p j ∘ dist_le_of_rare_residue_error p (j + 1) ∘ L = dist_le_of_rare_residue_error p j ∘ reduce_prime_power p n ∘ L := funext fun ω => (reduce_prime_power_succ h _).symm
  simp only [ReductionCompatible.up, reduction_compatible_succ, e₁, e₂]
private theorem valuation_pair_sum_identity_1 {L L' : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 (exi_114 L L')) {x y : W.M.F}
    (hx : bou_100 (reduce_prime_power p j ∘ L) x) (hy : bou_100 (reduce_prime_power p j ∘ L') y) :
    (witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L) ⊞₂ x) ⊞₂ (witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L') ⊞₂ y) = witt_lift_matrix_condition W (exi_114 (admissible_ray_of_local_bounds p 0 ∘ L) (admissible_ray_of_local_bounds p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    witt_lift_matrix_condition W (exi_114 (admissible_ray_of_local_bounds p 0 ∘ L) (admissible_ray_of_local_bounds p 0 ∘ L')) ⊞₂ (x ⊞₂ y) = (witt_lift_matrix_condition W (exi_114 (admissible_ray_of_local_bounds p 0 ∘ L) (admissible_ray_of_local_bounds p 0 ∘ L')) ⊞₂ x) ⊞₂ y ∧
    siegel_uniformization_1 (exi_114 (reduce_prime_power p j ∘ L) (reduce_prime_power p j ∘ L')) ∧
    Indep (exi_114 (admissible_ray_of_local_bounds p 0 ∘ L) (admissible_ray_of_local_bounds p 0 ∘ L')) (exi_114 (reduce_prime_power p j ∘ L) (reduce_prime_power p j ∘ L')) := by
  have all : siegel_uniformization_1 (exi_114 (exi_114 (admissible_ray_of_local_bounds p 0 ∘ L) (admissible_ray_of_local_bounds p 0 ∘ L')) (exi_114 (reduce_prime_power p j ∘ L) (reduce_prime_power p j ∘ L'))) :=
    (uniform_comp_bijective hL ((bijective_residue_digit_split j).prodMap (bijective_residue_digit_split j))).comp
      (uniform_fibers_of_equiv (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨low, high, ind⟩ := uniform_pair_iff.1 all
  obtain ⟨e, e', bounded_decomposition_of_component_bounds⟩ := uniform_pair_iff.1 low
  have hx := hx.mono (observable_relation_prime_power_zero_one _ (reduce_prime_power p j ∘ L'))
  have hy := hy.mono (coordinate_pair_relation (reduce_prime_power p j ∘ L) _)
  refine ⟨?_, (indep_dist_and_assoc ind (mem_polar_cone_of_local low.1) (bounded_parameter_set_of_loc low.1) hx hy).2, high, ind⟩
  rw [(independent_sum_and_orthogonality bounded_decomposition_of_component_bounds).1]
  exact (polar_cone_of_indep ind (mem_polar_cone_of_local e.1) (mem_polar_cone_of_local e'.1) ((independent_sum_and_orthogonality (W := W) bounded_decomposition_of_component_bounds).1 ▸ mem_polar_cone_of_local low.1)
    ((bounded_parameter_set_of_loc e.1).mono (observable_relation_prime_power_zero_one _ _)) ((bounded_parameter_set_of_loc e'.1).mono (coordinate_pair_relation _ _)) hx hy).2.2
private theorem reduction_succ_mono (hA : Eqv A) (hF : Le A (witt_lift_matrix_condition W)) (hA' : Eqv A') (h : Le A A') : Le (reduction_compatible_succ A) (reduction_compatible_succ A') := by
  intro L L' hL
  obtain ⟨κ, hκ⟩ := residue_add_carry (p := p) j
  have hS := uniformization_add_left hL
  have high := fun {M : characteristic_locus → ZMod (p ^ (j + 1))} (hM : siegel_uniformization_1 (exi_114 M L')) =>
    uniform_pair_iff.1 (uniformization_comp hM (padic_condition_reduce_prime_power j) (padic_condition_reduce_prime_power j))
  have fix' := hA'.exists_base_coordinates_of_galois_stable_line (high hL).2.1
  obtain ⟨s₁, s₂, -, -⟩ := valuation_pair_sum_identity_1 hS (hA.exists_base_coordinates_of_galois_stable_line (high hS).1) fix'
  obtain ⟨t₁, -, u, ind⟩ := valuation_pair_sum_identity_1 hL (hA.exists_base_coordinates_of_galois_stable_line (high hL).1) fix'
  have sum := (uniform_pair_iff.1 (uniformization_add_left u)).1
  have fn : observable_relation (fun ω => (reduce_prime_power p j ∘ L) ω + (reduce_prime_power p j ∘ L') ω) (exi_114 (reduce_prime_power p j ∘ L) (reduce_prime_power p j ∘ L')) :=
    observable_relation_comp_1 (fun c : _ × _ => c.1 + c.2) _
  have low : witt_lift_matrix_condition W (exi_114 (admissible_ray_of_local_bounds p 0 ∘ fun ω => L ω + L' ω) (admissible_ray_of_local_bounds p 0 ∘ L')) = witt_lift_matrix_condition W (exi_114 (admissible_ray_of_local_bounds p 0 ∘ L) (admissible_ray_of_local_bounds p 0 ∘ L')) := by
    refine valuation_matrix_eq_of_same_fibers (fun _ _ e => ?_) fun _ _ e => ?_ <;> simp only [Prod.mk.injEq, Function.comp, residue_digit_zero_add] at e ⊢
    exacts [⟨by rw [e.1, e.2], e.2⟩, ⟨add_right_cancel (e.2 ▸ e.1), e.2⟩]
  have carry := matrix_invariant_under_shift hA hF sum (ind.symm.mono fn fun _ _ e => e) fun c => κ c.1 c.2
  have loc := ind.1
  rw [reduction_compatible_succ, reduction_compatible_succ, reduction_compatible_succ, s₁, s₂, t₁, low, ← h _ _ u, (indep_dist_and_assoc ind (mem_polar_cone_of_local loc) (bounded_parameter_set_of_loc loc)
    ((hA.exists_base_coordinates_of_galois_stable_line sum).mono fn) (fix'.mono (coordinate_pair_relation _ _))).2, ← carry]
  simp only [Function.comp_def, hκ]
end F

set_option linter.unusedVariables false in
theorem prime_power_window_zero (h : HomogeneousEliminationData p η l) : Num_100 D η l 0 fun _ => 0 where
  equivariant_filtration_assignment_of_approx := ⟨fun g _ _ => pri_109 g, fun _ _ => zero_mem_polar_cone⟩
  unit _ _ _ := rfl
  flat _ _ _ := rfl
  mab_100 _ _ := zero_corner_bounds_of_eq (t := 0) (congrArg (· ⊞₂ _) (sum_character_empty _).symm)
  mass _ _ := by simp
  up_le_1 _ _ _ := rfl
namespace Num_100
variable (h : HomogeneousEliminationData p η l) {j : ℕ} {G : ReductionCompatible W j} (hG : Num_100 D η l j G)
include h hG
theorem norm_sq_eq_step_sum {E} (hE : siegel_uniformization_1 E) : isi_100 (G E) ^ 2 = j * det_scaled_evaluations_eq_smul η := by rw [(hG.mab_100 E hE).exists_computable_theta_level.2.1, witt_lift_norm_sq h hE]
theorem exists_coordinate_completion {E} (hE : siegel_uniformization_1 E) : G E ⊞₂ ConvexCoordinateChart D η l j E = witt_lift_matrix_condition W E ∧ matrix_family_bilinear_form (G E) (ConvexCoordinateChart D η l j E) = 0 := by
  obtain ⟨B, hB⟩ := exists_filtered_generators hE
  obtain ⟨adj_100, -, -, the_104, -⟩ := compatible_pair_and_cone_bounds (D := D) hE hB
  have le := bilinear_pairing_le_of_weighted (x := G E) adj_100 (the_104 _ fun _ => window_indicator_measurable_bounded_1 η l) (the_104 _ fun _ => window_complement_measurable η l)
  change matrix_family_bilinear_form (G E) (ConvexCoordinateChart D η l j E) ≤ matrix_family_bilinear_form (witt_lift_comparison D η l j E) (ConvexCoordinateChart D η l j E) + weighted_pairing _ _ (witt_lift_comparison D η l j E) * _ at le
  rw [hG.mab_100 E hE, zero_mul, add_zero, witt_lift_chart_orthogonal hE] at le
  have top := norm_add_sq_1 (witt_lift_comparison D η l j E) (ConvexCoordinateChart D η l j E)
  rw [witt_chart_sum_eq_valuation_matrix hE, witt_lift_chart_orthogonal hE, witt_lift_norm_sq h hE] at top
  have sq := dist_sq_eq_symm_integral (witt_lift_matrix_condition W E) (G E ⊞₂ ConvexCoordinateChart D η l j E)
  rw [bilinear_form_add hE (hG.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line hE) (convex_chart_equivariant.eqv.exists_base_coordinates_of_galois_stable_line hE), norm_add_sq_1, hG.norm_sq_eq_step_sum h hE, hG.mass E hE, chart_pairing_eq_square hE,
    top] at sq
  have nonneg := sq_nonneg (dist (witt_lift_matrix_condition W E) (G E ⊞₂ ConvexCoordinateChart D η l j E))
  exact ⟨(dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))).symm, by linarith⟩
theorem indicator_transform_le_smul : Le G (witt_lift_matrix_condition W) :=
  le_congr_on_uniformizations_1 (le_exp_neg_pos_log hG.equivariant_filtration_assignment_of_approx hG.equivariant_filtration_assignment_of_approx.eqv convex_chart_equivariant.eqv hG.flat) (fun _ _ => rfl) fun _ hE => (hG.exists_coordinate_completion h hE).1
theorem lifted_filtration_properties {n : ℕ} (hn : j ≤ n) : EquivariantFiltrationAssignment (G.up n) ∧ Le (G.up n) (G.up n) ∧ Le (G.up n) (witt_lift_matrix_condition W) ∧
    (∀ (β : (ZMod (p ^ n))ˣ) E, siegel_uniformization_1 E → G.up n (fun ω => β * E ω) = G.up n E) ∧
    (∀ E, siegel_uniformization_1 E → matrix_family_bilinear_form (witt_lift_matrix_condition W E) (G.up n E) = j * det_scaled_evaluations_eq_smul η) ∧
    ∀ E, siegel_uniformization_1 E → SquareCornerBounds (invariant_form_matrix W n E) (G.up n E) (residue_profile_mem D n (fun i => if i < j then window_indicator η l else 0) E) := by
  have low := fun {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) => hE.comp (residue_map_of_le hn)
  refine ⟨equivariant_precomposition hG.equivariant_filtration_assignment_of_approx (residue_map_of_le hn), le_comp_add hG.flat (residue_map_of_le hn) (residue_reduction_add hn), fun E E' hE => ?_,
    fun β E hE => ?_, fun E hE => ?_, fun E hE => ?_⟩
  · obtain ⟨u, -, ind⟩ := uniform_pair_iff.1 hE
    have := matrix_invariant_under_shift hG.equivariant_filtration_assignment_of_approx.eqv (hG.indicator_transform_le_smul h) (low u) (ind.mono (observable_relation_comp_1 _ _) fun _ _ e => e) (dist_le_of_rare_residue_error p j)
    rw [binary_sum_comm, binary_sum_comm (G.up n E)]
    simpa only [ReductionCompatible.up, Function.comp_def, residue_reduction_add hn] using this
  · obtain ⟨β', hβ⟩ := is_unit_residue_reduction hn β.isUnit
    simpa only [ReductionCompatible.up, Function.comp_def, reduce_prime_pow_mul hn, hβ] using hG.unit β' _ (low hE)
  · obtain ⟨B, hB⟩ := exists_filtered_generators hE
    obtain ⟨B₁, B₂, split, h₁, h₂⟩ := residue_coordinate_partition hE hB (Finset.range_subset_range.2 hn)
    obtain ⟨u, u', ind⟩ := uniform_pair_iff.1 (residue_coordinate_trace_bound hE (Finset.range_subset_range.2 hn))
    have fix : bou_100 (residue_coordinate_family_1 p (Finset.range j) E) (G.up n E) := (hG.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line (low hE)).mono
      (observable_residue_family fun _ _ e => (reduction_eq_iff_digits_eq hn).2 (by simpa using e))
    rw [← hB.top, split.level_seven_fiber_relations.1, h₁.top, h₂.top, binary_sum_comm, pairing_add_of_indep ind.symm (mem_polar_cone_of_local u'.1) (bounded_parameter_set_of_loc u'.1)
      (bounded_parameter_set_of_loc u.1) fix, ← residue_error_valuation_eq hn, hG.mass _ (low hE)]
  · rw [← residue_profile_up hn (fun _ => window_indicator_measurable_bounded_1 η l) hE]
    exact square_corner_bounds_of_form hn hE (hG.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line (low hE)) (witt_lift_equivariant.eqv.exists_base_coordinates_of_galois_stable_line (low hE)) (hG.mab_100 _ (low hE))
theorem filtration_assignment_equivariant : EquivariantFiltrationAssignment (reduction_compatible_succ G) := equivariant_assignment_successor hG.equivariant_filtration_assignment_of_approx
theorem measure_decomposition {L} (hL : siegel_uniformization_1 L) : reduction_compatible_succ G L ⊞₂ val_166 D η l j L = witt_lift_matrix_condition W L := by
  obtain ⟨e, L₁, ind⟩ := uniform_independent_residue_digits hL
  rw [reduction_compatible_succ, val_166, ← (indep_dist_and_assoc ind (mem_polar_cone_of_local e.1) (bounded_parameter_set_of_loc e.1) (hG.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line L₁) (convex_chart_equivariant.eqv.exists_base_coordinates_of_galois_stable_line L₁)).2,
    (hG.exists_coordinate_completion h L₁).1, residual_additivity_exception hL]
theorem reduction_log_scale_identity {L} (hL : siegel_uniformization_1 L) : matrix_family_bilinear_form (witt_lift_matrix_condition W L) (reduction_compatible_succ G L) = Real.log p + j * det_scaled_evaluations_eq_smul η ∧
    isi_100 (reduction_compatible_succ G L) ^ 2 = Real.log p + j * det_scaled_evaluations_eq_smul η := by
  obtain ⟨e, L₁, ind⟩ := uniform_independent_residue_digits hL
  have prod := fun {y : W.M.F} (hy : bou_100 (reduce_prime_power p j ∘ L) y) =>
    (orthogonal_dist_sq_add ind (mem_polar_cone_of_local e.1) (bounded_parameter_set_of_loc e.1) hy (hG.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line L₁) 1 1).1
  simp only [one_smul, NNReal.coe_one, one_mul, local_value_sq_eq e.1, e.H, ZMod.card] at prod
  rw [residual_additivity_exception hL, ← pairing_self_eq_norm_sq, reduction_compatible_succ, prod (bounded_parameter_set_of_loc L₁.1), prod (hG.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line L₁), hG.mass _ L₁, pairing_self_eq_norm_sq,
    hG.norm_sq_eq_step_sum h L₁]
  exact ⟨rfl, rfl⟩
theorem valuation_eval_eq_one (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : siegel_uniformization_1 L) : reduction_compatible_succ G (fun ω => β * L ω) = reduction_compatible_succ G L := by
  obtain ⟨e, L₁, ind⟩ := uniform_independent_residue_digits hL
  obtain ⟨κ, hκ⟩ := reduce_prime_power_mul j (β : ZMod (p ^ (j + 1)))
  obtain ⟨β', hβ⟩ := is_unit_residue_reduction j.le_succ β.isUnit
  obtain ⟨u, bounded_decomposition_of_component_bounds⟩ := ind.symm.finite_polynomial_system_estimate L₁ fun _ => β'.mulLeft
  have low : witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ fun ω => (β : ZMod (p ^ (j + 1))) * L ω) = witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L) := by
    refine valuation_matrix_eq_of_same_fibers (fun _ _ e => ?_) fun _ _ e => ?_ <;> simp only [Function.comp, residue_zero_mul] at e ⊢
    exacts [by rw [e], mul_left_cancel₀ ((is_unit_iff_reduction_ne_zero _).1 β.isUnit) e]
  have carry := matrix_invariant_under_shift hG.equivariant_filtration_assignment_of_approx.eqv (hG.indicator_transform_le_smul h) u bounded_decomposition_of_component_bounds κ
  rw [reduction_compatible_succ, reduction_compatible_succ, low, ← hG.unit β' _ L₁]
  simpa only [Function.comp_def, hκ, ← hβ, Units.mulLeft_apply] using carry
theorem le_refl_2 : Le (reduction_compatible_succ G) (reduction_compatible_succ G) := reduction_succ_mono hG.equivariant_filtration_assignment_of_approx.eqv (hG.indicator_transform_le_smul h) hG.equivariant_filtration_assignment_of_approx.eqv hG.flat
theorem measure_le_matrix_condition : Le (reduction_compatible_succ G) (witt_lift_matrix_condition W) :=
  le_congr_on_uniformizations_1 (reduction_succ_mono hG.equivariant_filtration_assignment_of_approx.eqv (hG.indicator_transform_le_smul h) valuation_assignment_equivariant (hG.indicator_transform_le_smul h)) (fun _ _ => rfl) fun _ hL => (residual_additivity_exception hL).symm
theorem add_prime_mul_boxplus_up {L L' : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 (exi_114 L L')) :
    reduction_compatible_succ G (fun ω => L ω + p * L' ω) ⊞₂ G.up (j + 1) L' = reduction_compatible_succ G L ⊞₂ G.up (j + 1) L' := by
  obtain ⟨u, -, h_loc_5378⟩ := uniform_pair_iff.1 hL
  obtain ⟨e, L₁, ind⟩ := uniform_independent_residue_digits u
  have high := uniformization_comp hL (padic_condition_reduce_prime_power j) (residue_map_of_le j.le_succ)
  obtain ⟨-, low, bounded_decomposition_of_component_bounds⟩ := uniform_pair_iff.1 high
  have h_loc_4123 : Indep (admissible_ray_of_local_bounds p 0 ∘ L) (exi_114 (reduce_prime_power p j ∘ L) (dist_le_of_rare_residue_error p j ∘ L')) :=
    ((h_loc_5378.symm.mono (observable_relation_comp_1 (dist_le_of_rare_residue_error p j) L') (observable_relation_comp_1 (fun x => (admissible_ray_of_local_bounds p 0 x, reduce_prime_power p j x)) L)).indep_pair_reassoc ind).2.mono
      (fun _ _ e => e) fun _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  have cancel := fun {y : W.M.F} hy => (indep_dist_and_assoc (y := y) h_loc_4123 (mem_polar_cone_of_local e.1) (bounded_parameter_set_of_loc e.1) hy
    ((hG.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line low).mono (coordinate_pair_relation _ _))).2
  have shift : reduction_compatible_succ G (fun ω => L ω + p * L' ω) =
      witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L) ⊞₂ G fun ω => (reduce_prime_power p j ∘ L) ω + (dist_le_of_rare_residue_error p j ∘ L') ω := by
    simp only [reduction_compatible_succ, Function.comp_def, ← up_reduce_eq_prime_mul, base_residue_add_up]
  rw [shift, reduction_compatible_succ, ReductionCompatible.up, ← cancel ((hG.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line L₁).mono (observable_relation_prime_power_zero_one _ _)), ← hG.flat _ _ high,
    cancel ((hG.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 (uniformization_add_left high)).1).mono (observable_relation_comp_1 (fun c : _ × _ => c.1 + c.2) _))]
omit h hG in
private theorem equivariant_valuation_filtration : EquivariantFiltrationAssignment (val_166 D η l j) := equivariant_precomposition convex_chart_equivariant (padic_condition_reduce_prime_power j)
theorem exists_compatible_cone_pencil {L} (hL : siegel_uniformization_1 L) : matrix_family_bilinear_form (reduction_compatible_succ G L) (G.up (j + 1) L) = j * det_scaled_evaluations_eq_smul η ∧
    matrix_family_bilinear_form (val_166 D η l j L) (G.up (j + 1) L) = 0 ∧
    ∀ a b : ℝ≥0, mem_polar_cone_1 (a • reduction_compatible_succ G L ⊞₂ b • G.up (j + 1) L) := by
  obtain ⟨equivariant_filtration_assignment_of_approx, flat, le, -, mass, -⟩ := hG.lifted_filtration_properties h j.le_succ
  have fix := (hG.filtration_assignment_equivariant h).eqv.exists_base_coordinates_of_galois_stable_line hL
  have exists_cartan_fixed_pointwise := (equivariant_valuation_filtration (D := D) (η := η) (l := l)).eqv.exists_base_coordinates_of_galois_stable_line hL
  have h₂ := equivariant_filtration_local_estimate equivariant_filtration_assignment_of_approx (ϱ := 1) (by simpa only [one_smul] using le) hL.1 (f := id) hL fix (finite_approximation_zero hG.up_le_1 hL)
  rw [Function.id_comp, zero_mul, sub_zero, ReductionCompatible.up, hG.norm_sq_eq_step_sum h (hL.comp (residue_map_of_le j.le_succ))] at h₂
  have h₀ := bilinear_form_nonneg_of_equivariant equivariant_filtration_assignment_of_approx flat hL (exists_cartan_fixed_pointwise.parameter_condition_of_local hL.1)
  have h₁ := pairing_box_add_of_opposite (G.up (j + 1) L) (reduction_compatible_succ G L) (val_166 D η l j L)
  rw [hG.measure_decomposition h hL, matrix_family_pairing_comm _ (witt_lift_matrix_condition W L), mass L hL] at h₁
  have e₁ : matrix_family_bilinear_form (G.up (j + 1) L) (reduction_compatible_succ G L) = j * det_scaled_evaluations_eq_smul η := by linarith
  have e₂ : matrix_family_bilinear_form (G.up (j + 1) L) (val_166 D η l j L) = 0 := by linarith
  refine ⟨(matrix_family_pairing_comm _ _).trans e₁, (matrix_family_pairing_comm _ _).trans e₂, fun a b => ?_⟩
  obtain ⟨B, hB⟩ := exists_filtered_generators hL
  obtain ⟨adj_100, preserved_under_nonneg_shift, on, the_104⟩ := power_series_map_of_derivations ⟨(hG.filtration_assignment_equivariant h).preserved_under_nonneg_shift L hL, fix.on hB.ge⟩ ⟨equivariant_valuation_filtration.preserved_under_nonneg_shift L hL, exists_cartan_fixed_pointwise.on hB.ge⟩
    ((hG.measure_decomposition h hL).trans hB.top.symm)
  have local_derivation_defect_le := (the_104 _ ((equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line hL).on hB.ge)).2 (by rw [hB.top, matrix_family_pairing_comm, mass L hL, e₁, e₂, add_zero])
  rw [binary_sum_comm]
  exact (polar_cone_add_smul_pair adj_100 ⟨(hG.filtration_assignment_equivariant h).preserved_under_nonneg_shift L hL, fix.parameter_condition_of_loc hL.1⟩ ⟨preserved_under_nonneg_shift, on.parameter_condition_of_loc⟩ ((equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift L hL).smul b)
    ((adj_100.filtration_split_iff _).2 (HomogeneousEliminationData.smul ((adj_100.filtration_split_iff _).1 local_derivation_defect_le) b)) a).1
theorem invariant_valuation_filtration : EquivariantFiltrationAssignment (val_166 D η l j) := equivariant_valuation_filtration
theorem square_corner_bounds_succ {L} (hL : siegel_uniformization_1 L) : SquareCornerBounds (invariant_form_matrix W (j + 1) L) (reduction_compatible_succ G L) (coefficient_bound_of_algebraic_independence D η l j 1 1 L) ∧
    SquareCornerBounds (invariant_form_matrix W (j + 1) L) (G.up (j + 1) L) (coefficient_bound_of_algebraic_independence D η l j 1 0 L) := by
  obtain ⟨e, L₁, ind⟩ := uniform_independent_residue_digits hL
  constructor
  · have first : localized_weight_1 η l j 1 1 0 = 1 := by
      refine Eq.trans ?_ (window_add_complement η l)
      rcases j with _ | j <;> simp [localized_weight_1, add_comm]
    have com_108 : residue_profile_mem D j (fun i => localized_weight_1 η l j 1 1 (i + 1)) (reduce_prime_power p j ∘ L) = witt_lift_comparison D η l j (reduce_prime_power p j ∘ L) := by
      refine finset_sum_character_congr_1 fun i hi => congrArg (D.indicator_transform_at_six · _) ?_
      rcases (Nat.succ_le_of_lt (Finset.mem_range.1 hi)).lt_or_eq with hj | hj
      · simp [localized_weight_1, hj, hj.ne]
      · simp [localized_weight_1, ← hj]
    rw [coefficient_bound_of_algebraic_independence, residue_profile_prime_power_split (measurable_bounded_transform measurable_bounded_one) hL, first, com_108, D.one _ e, (invariant_form_succ hL).1]
    exact square_bounds_translate ind (mem_polar_cone_of_local e.1) (bounded_parameter_set_of_loc e.1) (bounded_invariant_form_matrix L₁) (hG.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line L₁) (witt_lift_equivariant.eqv.exists_base_coordinates_of_galois_stable_line L₁) j
      (hG.mab_100 _ L₁)
  · have frame_vanishing_and_independence : localized_weight_1 η l j 1 0 = fun i => if i < j then window_indicator η l else 0 := funext fun i => by simp [localized_weight_1]
    rw [coefficient_bound_of_algebraic_independence, frame_vanishing_and_independence]
    exact (hG.lifted_filtration_properties h j.le_succ).2.2.2.2.2 L hL
set_option linter.unusedVariables false in
theorem up_le_reduction_succ {G' : ReductionCompatible W (j + 1)} (hG' : EquivariantFiltrationAssignment G') (hF : Le G' (witt_lift_matrix_condition W)) (h₁ : Le (G.up (j + 1)) G')
    (h₂ : Le G' (reduction_compatible_succ G)) : Le (G'.up (j + 2)) (reduction_compatible_succ G') := by
  obtain ⟨equivariant_filtration_assignment_of_approx, -, le, -⟩ := hG.lifted_filtration_properties h j.le_succ
  have up : Le (G'.up (j + 2)) ((reduction_compatible_succ G).up (j + 2)) :=
    le_comp_add h₂ (residue_map_of_le (j + 1).le_succ) (residue_reduction_add (j + 1).le_succ)
  rw [reduction_succ_up j.le_succ] at up
  exact Le.trans (hG'.eqv.comp (residue_map_of_le (j + 1).le_succ)) (equivariant_assignment_successor equivariant_filtration_assignment_of_approx) (equivariant_assignment_successor hG').eqv up
    (reduction_succ_mono equivariant_filtration_assignment_of_approx.eqv le hG'.eqv h₁)
end Num_100

end Ari_102.PrimeLocalAnalysis
