module

public import P.IntegrableCharacterSum_M68581
public import P.BoundedMultiplierOfCellBounds_M26407
import P.ObservableRelationPrimePowerZeroOne_M31879

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
export _root_.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators (weighted_condition_of_power_series)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeAverages
export _root_.Ari_102.PrimeLocalAnalysis.PrimeAverages (box_cone_generated)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeAverages
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Indep
export _root_.Ari_102.PrimeLocalAnalysis.Indep (finite_polynomial_system_estimate)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Indep
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.measurable_bounded_on_fundamental_interval
export _root_.Ari_102.PrimeLocalAnalysis.measurable_bounded_on_fundamental_interval (add)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.measurable_bounded_on_fundamental_interval
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Le
export _root_.Ari_102.PrimeLocalAnalysis.Le (trans)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Le
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (finite_prime_integrable_all_steps indep_sum_polar_properties indep_dist_and_assoc polar_cone_of_indep bilinear_form_eq_zero_of_indep SquareCornerBounds)
export _root_.Ari_102.PrimeLocalAnalysis (filtration_integrability_condition padic_condition_reduce_prime_power residue_map_of_le bijective_residue_digit_split power_series_map_of_derivations box_cone_and_is_closed_of_bounded_parameters)
export _root_.Ari_102.PrimeLocalAnalysis (admissible_ray_of_local_bounds residue_digit_reduce_prime_power ray_truncate_of_lt residue_digit_zero_add residue_zero_mul valuation_assignment_equivariant)
export _root_.Ari_102.PrimeLocalAnalysis (smul_finset_sum_character_1 reduce_prime_power residue_add_carry base_residue_add_up reduce_prime_power_mul bilinear_form_nonneg_of_equivariant)
export _root_.Ari_102.PrimeLocalAnalysis (is_unit_iff_reduction_ne_zero is_unit_residue_reduction square_corner_weight_compatibility bilinear_le_of_corner_bounds zero_corner_bounds_of_eq equivariant_filtration_local_estimate)
export _root_.Ari_102.PrimeLocalAnalysis (dist_le_of_rare_residue_error residue_reduction_add reduce_prime_pow_mul residue_residue residue_comp_self up_reduce_eq_prime_mul)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.supported_on_variables
export _root_.Ari_102.PrimeLocalAnalysis.supported_on_variables (exists_common_exceptional_integer)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.supported_on_variables
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.SquareCornerBounds
export _root_.Ari_102.PrimeLocalAnalysis.SquareCornerBounds (preserved_under_nonneg_shift)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.SquareCornerBounds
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
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p}

abbrev ReductionCompatible (W : prime_measure_space_2 p) (j : ℕ) : Type := (characteristic_locus → ZMod (p ^ j)) → W.M.F
def invariant_form_matrix (W : prime_measure_space_2 p) (j : ℕ) : ReductionCompatible W j := fun E => prime_power_fiber_scaling_finset_sum (Finset.range j) fun i => witt_lift_matrix_condition W (dist_le_of_rare_residue_error p i ∘
    E)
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
  (if i < j then ϱ • window_indicator η l else 0) + (if i = 0 then γ * (1 - window_indicator η l) else 0) + if i = j then γ
      * window_indicator η l else 0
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
  Finset.range_mono (Finset.mem_range.1 h).le
private theorem bounded_indicator_transform_of_uniformization {j i : ℕ} {E : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 E) (hi : i < j) {γ : ℝ → ℝ≥0}
    (hγ : measurable_bounded_on_fundamental_interval p γ) : bou_100 (admissible_ray_of_local_bounds p i ∘ E) (D.indicator_transform_at_six γ (admissible_ray_of_local_bounds p i ∘ E)) :=
  (D.eqv γ hγ).exists_base_coordinates_of_galois_stable_line (uniformization_reduce hE hi)
private theorem bounded_invariant_form_matrix {j : ℕ} {E : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 E) : bou_100 E (invariant_form_matrix W j E) :=
  (box_cone_and_is_closed_of_bounded_parameters E).1.prime_power_fiber_scaling_finset_sum fun i _ ↦ (bounded_parameter_set_of_loc (hE.1.comp _)).mono fun _ _ e ↦ congrArg (dist_le_of_rare_residue_error p i) e
theorem compatible_pair_and_cone_bounds {j : ℕ} {B : FilteredNilpotentGenerators} {E : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 E) (hB : B.Is E) :
    Mri_100.compatible_ring_filtrations (invariant_form_matrix W j E) (filtered_generator_reduction W j B E) ∧ (mem_polar_cone_1 (invariant_form_matrix W j E) ∧ bou_100 E (invariant_form_matrix W j E)) ∧
      (mem_polar_cone_1 (filtered_generator_reduction W j B E) ∧ B.power_series_evaluation_condition (filtered_generator_reduction W j B E)) ∧
      (∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, measurable_bounded_on_fundamental_interval p (γ i)) → Mri_100.weighted_witt_matrix_condition (invariant_form_matrix W j E) (filtered_generator_reduction W j B E) (residue_profile_mem D j
          γ E)) ∧
      ∀ y, B.uniform_polynomial_criterion W y → Mri_100.weighted_witt_matrix_condition (invariant_form_matrix W j E) (filtered_generator_reduction W j B E) y := by
  have transfer_invariant_valuation_predicate := fun i (hi : i ∈ Finset.range j) ↦ binary_sum_eq_zero_of_polar_condition (W := W) hE hB (range_intermediate_field_map hi)
    (residue_error_valuation_eq (Finset.mem_range.1 hi).le) (congrArg (· ⊞₂ B.exi_106 W) (residue_family_range_difference (Finset.mem_range.1
        hi).le))
  have pc := fun i hi ↦ box_cone_of_sum_eq_zero (transfer_invariant_valuation_predicate i hi).1
  have pm := fun i hi s (hs : s ⊆ Finset.range j) ↦ coordinate_matrix_mem hE (pc i hi)
    (fun k hk ↦ (transfer_invariant_valuation_predicate i hi).2.2.2.1 k hk _ (bounded_parameter_set_of_loc (hE.1.comp (admissible_ray_of_local_bounds p k)))) hs
  obtain ⟨o, measure_element, h_loc_8299, bp⟩ := admissible_polar_cone_estimate (Finset.range j) (fun i hi ↦ (transfer_invariant_valuation_predicate i hi).1)
    (fun i hi l hl ↦ ⟨by rw [residue_error_valuation_eq (Finset.mem_range.1 hl).le]; exact pm i hi _ (range_intermediate_field_map hl),
      (pc i hi).box _
        (by rw [residue_family_range_difference (Finset.mem_range.1 hl).le]; exact pm i hi _ Finset.sdiff_subset) _
        (transfer_invariant_valuation_predicate i hi).2.2.2.2.1⟩)
    (fun i hi ↦ (transfer_invariant_valuation_predicate i hi).2.1) fun i hi ↦ (transfer_invariant_valuation_predicate i hi).2.2.1
  refine ⟨o, ⟨measure_element, bounded_invariant_form_matrix hE⟩, ⟨h_loc_8299, (box_cone_and_is_closed B).1.prime_power_fiber_scaling_finset_sum fun i _ ↦ (box_cone_and_is_closed B).1.box _
    (((bounded_parameter_set_of_loc (hE.1.comp fun x : ZMod (p ^ j) ↦ x.val / p ^ i)).mono fun _ _ e ↦
        by simp [e]).on
      hB.ge) _ B.power_series_evaluation_conditions.2⟩, fun γ hγ ↦ (Mri_100.compatible_ring_filtrations.filtration_split_iff o _).2 (bp _ fun i hi ↦ (pc i hi).prime_power_fiber_scaling_finset_sum
          fun k hk ↦
    (transfer_invariant_valuation_predicate i hi).2.2.2.1 k (Finset.mem_range.1 hk) _ (bounded_indicator_transform_of_uniformization hE (Finset.mem_range.1 hk) (hγ k))),
    fun y hy ↦ (Mri_100.compatible_ring_filtrations.filtration_split_iff o _).2 (bp _ fun i hi ↦ (transfer_invariant_valuation_predicate i hi).2.2.2.2.2 y hy)⟩
theorem invariant_form_equiv (j : ℕ) : Eqv (invariant_form_matrix W j) := by
  intro g E hE
  simp only [invariant_form_matrix, smul_finset_sum_character_1]
  exact finset_sum_character_congr_1 fun i _ ↦ smul_local_observable g (hE.1.comp _)
private theorem uniform_independent_residue_digits {j : ℕ} {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L) :
    siegel_uniformization_1 (admissible_ray_of_local_bounds p 0 ∘ L) ∧ siegel_uniformization_1 (reduce_prime_power p j ∘ L) ∧ Indep (admissible_ray_of_local_bounds p 0 ∘ L) (reduce_prime_power p j ∘ L) :=
  uniform_pair_iff.1 (uniform_comp_bijective hL (bijective_residue_digit_split j))
omit [W.IsDense] in
private theorem residue_family_valuation_eq {i j : ℕ} (hi : i ≤ j) (L : characteristic_locus → ZMod (p ^ (j + 1))) :
    witt_lift_matrix_condition W (dist_le_of_rare_residue_error p i ∘ reduce_prime_power p j ∘ L) = witt_lift_matrix_condition W (residue_coordinate_family_1 p (Finset.Ico 1 (i + 1)) L) := by
  refine valuation_matrix_eq_of_same_fibers (observable_residue_family fun ω ω' h ↦ (reduction_eq_iff_digits_eq hi).2 fun l hl ↦ by
    simpa [residue_digit_reduce_prime_power] using h (l + 1) (by simp; omega)) (local_ray_eq_of_agree.2 fun ω ω' h k hk ↦ ?_)
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by simp at hk; omega⟩
  simpa [residue_digit_reduce_prime_power] using (reduction_eq_iff_digits_eq hi).1 h l (by simp at hk; omega)
omit [W.IsDense] in
private theorem valuation_reduction_sum {i j : ℕ} (hi : i ≤ j) {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L) :
    witt_lift_matrix_condition W (dist_le_of_rare_residue_error p (i + 1) ∘ L) = witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L) ⊞₂ witt_lift_matrix_condition W (dist_le_of_rare_residue_error p i ∘ reduce_prime_power p j ∘ L) := by
  rw [residue_family_valuation_eq hi, residue_error_valuation_eq (by omega : i + 1 ≤ j + 1), ← valuation_matrix_residue_family (s := Finset.Ico
      1 (i + 1)) hL
    (by simp) fun x ↦ by simp; omega, show Finset.range (i + 1) = insert 0 (Finset.Ico 1 (i + 1))
        by ext; simp; omega]
omit [W.IsDense] in
private theorem residual_additivity_exception {j : ℕ} {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L) :
    witt_lift_matrix_condition W L = witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L) ⊞₂ witt_lift_matrix_condition W (reduce_prime_power p j ∘ L) := by
  simpa [residue_comp_self, Function.comp_def] using valuation_reduction_sum le_rfl hL
theorem invariant_form_succ {j : ℕ} {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L) :
    invariant_form_matrix W (j + 1) L = (j : ℝ≥0) • witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L) ⊞₂ invariant_form_matrix W j (reduce_prime_power p j ∘ L) ∧
    invariant_form_matrix W (j + 1) L = invariant_form_matrix W j (dist_le_of_rare_residue_error p j ∘ L) ⊞₂ witt_lift_matrix_condition W (dist_le_of_rare_residue_error p j ∘ L) := by
  obtain ⟨𝒦, h_loc_5357, hd⟩ := exists_cone_of_valuation_matrices (W := W) hL
  have m := fun s (hs : s ⊆ Finset.range (j + 1)) ↦ coordinate_matrix_mem hL (box_cone_generated h_loc_5357) hd hs
  have hr : ∀ i ≤ j + 1, witt_lift_matrix_condition W (dist_le_of_rare_residue_error p i ∘ L) ∈ 𝒦 := fun i hi ↦ by
    rw [residue_error_valuation_eq hi]; exact m _ fun x ↦ by simp; omega
  unfold invariant_form_matrix
  refine ⟨?_, ?_⟩
  · rw [sum_character_range_succ h_loc_5357 fun i hi ↦ hr i hi.le, residue_error_valuation_eq (Nat.zero_le _), Finset.range_zero,
      empty_coordinate_matrix_zero, zero_box_add_1, finset_sum_character_congr_1 fun i hi ↦ valuation_reduction_sum (Finset.mem_range.1 hi).le hL,
      pair_finset_sum h_loc_5357 (fun _ _ ↦ hd 0 (by omega)) fun i hi ↦ by
        rw [residue_family_valuation_eq (Finset.mem_range.1 hi).le]; exact m _ fun x ↦ by simp at hi ⊢; omega,
      sum_character_const h_loc_5357 (hd 0 (by omega)), Finset.card_range]
  · rw [character_sum_range_succ h_loc_5357 fun i hi ↦ hr i hi.le]
    exact congrArg (· ⊞₂ _) (finset_sum_character_congr_1 fun i hi ↦ congrArg (witt_lift_matrix_condition W)
      (funext fun ω ↦ (residue_residue (Finset.mem_range.1 hi).le (Nat.le_succ j) (L ω)).symm))
private theorem exists_admissible_ray_in_polar (D : CommonMeasureFamily W) {j : ℕ} {E : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 E) :
    ∃ 𝒦 : Set W.M.F, AdditivePairingCone 𝒦 ∧ (∀ γ, measurable_bounded_on_fundamental_interval p γ → ∀ i < j, D.indicator_transform_at_six γ (admissible_ray_of_local_bounds p i ∘ E) ∈ 𝒦) ∧ ∀ x
        ∈ 𝒦, mem_polar_cone_1 x := by
  obtain ⟨𝒦, h_loc_5357, hb, hN, -⟩ := D.flat (σ := Fin j) (E := fun i ↦ admissible_ray_of_local_bounds p i ∘ E) (siegel_uniformization_digits hE)
  exact ⟨𝒦, h_loc_5357, fun γ hγ i hi ↦ hb γ ⟨i, hi⟩ hγ, fun x hx ↦ (hN x hx).1⟩
theorem residue_profile_equivariant {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) : EquivariantFiltrationAssignment (residue_profile_mem D j γ) := by
  refine ⟨fun g E hE ↦ ?_, fun E hE ↦ ?_⟩
  · simp only [residue_profile_mem, smul_finset_sum_character_1]
    exact finset_sum_character_congr_1 fun i hi ↦ D.eqv _ (h i) g _ (uniformization_reduce hE (Finset.mem_range.1 hi))
  · obtain ⟨𝒦, h_loc_5357, hb, hN⟩ := exists_admissible_ray_in_polar D hE
    exact hN _ ((PrimeAverages.box_cone_generated h_loc_5357).prime_power_fiber_scaling_finset_sum fun i hi ↦ hb _ (h i) i (Finset.mem_range.1 hi))
theorem residue_profile_add_smul {j : ℕ} {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (h' : ∀ i, measurable_bounded_on_fundamental_interval p (γ'
    i)) (c : ℝ≥0)
    {E : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 E) : residue_profile_mem D j (γ + γ') E = residue_profile_mem D j γ E ⊞₂ residue_profile_mem D j γ'
        E ∧
      residue_profile_mem D j (c • γ) E = c • residue_profile_mem D j γ E ∧
      matrix_family_bilinear_form (residue_profile_mem D j γ E) (residue_profile_mem D j γ' E) = ∑ i ∈ Finset.range j, ∫ μ, (γ i μ * γ' i μ : ℝ)
               ∂D.m := by
  obtain ⟨𝒦, h_loc_5357, hb, -⟩ := exists_admissible_ray_in_polar D hE
  have m := fun {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) i (hi : i ∈ Finset.range j) ↦
    hb _ (hγ i) i (Finset.mem_range.1 hi)
  have u := fun i (hi : i ∈ Finset.range j) ↦ uniformization_reduce hE (Finset.mem_range.1 hi)
  unfold residue_profile_mem
  refine ⟨(finset_sum_character_congr_1 fun i hi ↦ D.add (h i) (h' i) (u i hi)).trans (pair_finset_sum h_loc_5357 (m h) (m h')),
    (finset_sum_character_congr_1 fun i hi ↦ D.smul (h i) (u i hi) c).trans (smul_finset_sum_character _ _ _).symm, ?_⟩
  rw [polar_family_comparison_1 h_loc_5357 ((box_cone_generated h_loc_5357).prime_power_fiber_scaling_finset_sum (m h)) (m h')]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [matrix_family_pairing_comm, polar_family_comparison_1 h_loc_5357 (m h' k hk) (m h), Finset.sum_eq_single k (fun i hi hik ↦
    bilinear_form_eq_zero_of_indep (indep_rays_of_ne hE (Finset.mem_range.1 hk) (Finset.mem_range.1 hi) (Ne.symm hik))
      ((D.equivariant_filtration_assignment_of_approx (h' k)).preserved_under_nonneg_shift _ (u k hk)) (bounded_indicator_transform_of_uniformization hE (Finset.mem_range.1 hk) (h' k))
      (bounded_indicator_transform_of_uniformization hE (Finset.mem_range.1 hi) (h i))) (absurd hk), matrix_family_pairing_comm]
  exact D.independent_sum_matrix_estimate (h k) (h' k) (u k hk)
theorem residue_profile_one {j : ℕ} {E : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 E) : residue_profile_mem D j (fun _ => 1) E = witt_lift_matrix_condition W
    E := by
  obtain ⟨𝒦, h_loc_5357, hb, -⟩ := exists_admissible_ray_in_polar D hE
  have hd : ∀ i < j, witt_lift_matrix_condition W (admissible_ray_of_local_bounds p i ∘ E) ∈ 𝒦 := fun i hi ↦ D.one _ (uniformization_reduce hE hi) ▸ hb 1
      (measurable_bounded_on_fundamental_interval.const 1) i hi
  rw [valuation_condition_residue_invariant, valuation_character_eq_sum hE h_loc_5357 hd subset_rfl]
  exact finset_sum_character_congr_1 fun i hi ↦ D.one _ (uniformization_reduce hE (Finset.mem_range.1 hi))
theorem residue_profile_up {j n : ℕ} (h : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) {E : characteristic_locus → ZMod
    (p ^ n)}
    (hE : siegel_uniformization_1 E) : (residue_profile_mem D j γ).up n E = residue_profile_mem D n (fun i => if i < j then γ i else 0) E := by
  obtain ⟨𝒦, h_loc_5357, hb, -⟩ := exists_admissible_ray_in_polar D hE
  unfold ReductionCompatible.up residue_profile_mem
  rw [sum_range_eq_of_tail_zero h_loc_5357 h
    (fun i hi ↦ hb _ (by simp [hi, hγ i]) i (hi.trans_le h)) fun i hi combine_arithmetic_bounds ↦ by
      simp [not_lt.2 hi, D.exists_bounded_local_ideal_expansion (uniformization_reduce hE combine_arithmetic_bounds)]]
  exact finset_sum_character_congr_1 fun i hi ↦ by
    simp [Finset.mem_range.1 hi, Function.comp_def, ray_truncate_of_lt (Finset.mem_range.1 hi) h]
private theorem residue_profile_prime_power_split {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) {L : characteristic_locus → ZMod (p
    ^ (j + 1))}
    (hL : siegel_uniformization_1 L) : residue_profile_mem D (j + 1) γ L =
      D.indicator_transform_at_six (γ 0) (admissible_ray_of_local_bounds p 0 ∘ L) ⊞₂ residue_profile_mem D j (fun i => γ (i + 1)) (reduce_prime_power p j ∘ L) := by
  obtain ⟨𝒦, h_loc_5357, hb, -⟩ := exists_admissible_ray_in_polar D hL
  refine (sum_character_range_succ h_loc_5357 fun i hi ↦ hb _ (hγ i) i hi).trans ?_
  congr 1
  refine finset_sum_character_congr_1 fun i _ ↦ ?_
  congr 1
  exact funext fun ω ↦ (residue_digit_reduce_prime_power i j (L ω)).symm
theorem square_corner_bounds_of_form {j n : ℕ} (h : j ≤ n) {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) {x x' : W.M.F}
    (hx : bou_100 (dist_le_of_rare_residue_error p j ∘ E) x) (hx' : bou_100 (dist_le_of_rare_residue_error p j ∘ E) x') (hn : SquareCornerBounds (invariant_form_matrix W j (dist_le_of_rare_residue_error p j ∘ E)) x x')
        :
    SquareCornerBounds (invariant_form_matrix W n E) x x' := by
  have key : ∀ m, j ≤ m → m ≤ n → SquareCornerBounds (invariant_form_matrix W m (dist_le_of_rare_residue_error p m ∘ E)) x x' := fun m hjm ↦ by
    induction m, hjm using Nat.le_induction with
    | base => exact fun _ => hn
    | succ m hjm ih =>
      intro hmn
      have hm := Nat.le_of_succ_le hmn
      obtain ⟨B', hB'⟩ := exists_filtered_generators (hE.comp (residue_map_of_le hm))
      have exists_valuation_comparison_family : observable_relation (dist_le_of_rare_residue_error p j ∘ E) (dist_le_of_rare_residue_error p m ∘ E) := fun ω ω' e ↦ by
        simpa [residue_residue hjm hm] using congrArg (dist_le_of_rare_residue_error p j) e
      have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := FilteredNilpotentGenerators.weighted_condition_of_power_series ((bounded_invariant_form_matrix (W := W) (hE.comp (residue_map_of_le hm))).on hB'.ge)
      rw [(invariant_form_succ (hE.comp (residue_map_of_le hmn))).2, show dist_le_of_rare_residue_error p m ∘ dist_le_of_rare_residue_error p (m + 1) ∘ E = dist_le_of_rare_residue_error
          p m ∘ E from
        funext fun ω ↦ residue_residue (Nat.le_succ m) hmn (E ω), ← hB'.top]
      exact square_corner_weight_compatibility (ih hm) B'.adj_100 B'.adj_100 (FilteredNilpotentGenerators.weighted_condition_of_power_series ((hx.mono exists_valuation_comparison_family).on hB'.ge)) ad_mul_vec_eq_inclusion_mul_ad_mul_projection
        (FilteredNilpotentGenerators.weighted_condition_of_power_series ((hx'.mono exists_valuation_comparison_family).on hB'.ge)) ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  simpa [Function.comp_def, residue_comp_self] using key n h le_rfl
theorem SquareCornerBounds.admissible_ray_of_local_bounds {j : ℕ} {E : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 E) (hp : 3 ≤ p) {γ : ℕ → ℝ → ℝ≥0}
    (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) {x : W.M.F} (h : SquareCornerBounds (invariant_form_matrix W j E) x (residue_profile_mem D j γ E)) :
    (∀ t : ℝ≥0, mem_polar_cone_1 (x ⊞₂ t • invariant_form_matrix W j E)) ∧ filtration_integrability_condition x := by
  obtain ⟨B, hB⟩ := exists_filtered_generators hE
  obtain ⟨ho, ⟨measure_element, variable_mem_family⟩, -, hk, hoff⟩ := compatible_pair_and_cone_bounds (D := D) hE hB
  obtain ⟨𝒦, h_loc_5357, hb, -⟩ := exists_admissible_ray_in_polar D hE
  refine ⟨SquareCornerBounds.preserved_under_nonneg_shift ho (hk γ hγ) h ((residue_profile_equivariant hγ).preserved_under_nonneg_shift E hE)
    fun q hq ↦ ⟨hoff q ?_, measure_element.bilinear_form_eq_zero_of_polar (variable_mem_family.parameter_condition_of_loc hE.1) hq⟩, ?_⟩
  · show finite_prime_integrable_all_steps W B.I (B.g⁻¹ • q)
    rw [hq]; exact supported_on_variables.exists_common_exceptional_integer (fun g _ _ _ ↦ hq g) (Finset.disjoint_empty_right _)
  have hy : filtration_integrability_condition (residue_profile_mem D j γ E) :=
    (show residue_profile_mem D j γ E = _ from sum_character_range_eq_univ h_loc_5357 fun i hi ↦ hb _ (hγ i) i hi) ▸
    D.integrable_character_sum hp (siegel_uniformization_digits hE) (γ ·) fun i ↦ hγ i
  unfold filtration_integrability_condition at hy ⊢
  rwa [h.exists_computable_theta_level.1, h.exists_computable_theta_level.2.1]
private theorem window_indicator_eq_zero_or_one (η l μ : ℝ) : window_indicator η l μ = 0 ∨ window_indicator η l μ = 1 := by
  unfold window_indicator
  by_cases h : μ ∈ exists_group_factorization η l <;> simp [h]
private theorem window_complement_measurable (η l : ℝ) : measurable_bounded_on_fundamental_interval p (1 - window_indicator η l) :=
  (measurable_bounded_on_fundamental_interval.const 1).fg_adjoin_and_is_transcendence_basis (window_indicator_measurable_bounded_1 (p := p) η l).1
theorem measurable_bounded_transform {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : measurable_bounded_on_fundamental_interval p γ) (i : ℕ) : measurable_bounded_on_fundamental_interval p (localized_weight_1 η l j ϱ
    γ i) := by
  unfold localized_weight_1
  refine measurable_bounded_on_fundamental_interval.add (measurable_bounded_on_fundamental_interval.add ?_ ?_) ?_ <;> split_ifs
  exacts [(window_indicator_measurable_bounded_1 η l).smul ϱ, measurable_bounded_on_fundamental_interval.const 0, hγ.mul (window_complement_measurable η l), measurable_bounded_on_fundamental_interval.const 0,
    hγ.mul (window_indicator_measurable_bounded_1 η l), measurable_bounded_on_fundamental_interval.const 0]
private theorem integrable_of_bounded_on_interval_1 (D : CommonMeasureFamily W) {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) :
    Integrable (fun μ => (γ μ : ℝ)) D.m := by
  obtain ⟨hfin, hsupp, -⟩ := D.fundamental_measure_spec
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  have hae : ∀ᵐ μ ∂D.m, μ ∈ Set.Ico (1 : ℝ) p := by rw [ae_iff]; exact hsupp
  filter_upwards [hae] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
private theorem int_101 (D : CommonMeasureFamily W) {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p
    γ') :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) D.m := by
  simpa [Pi.mul_apply, NNReal.coe_mul] using integrable_of_bounded_on_interval_1 D (hγ.mul hγ')
private theorem localized_weight_formula (j : ℕ) (ϱ h_loc_11591 : ℝ≥0) (γ γ' : ℝ → ℝ≥0) (μ : ℝ) :
    ∑ i ∈ Finset.range (j + 1), (localized_weight_1 η l j ϱ γ i μ * localized_weight_1 η l j h_loc_11591 γ' i μ : ℝ) =
      ϱ * h_loc_11591 * (j * window_indicator η l μ) + γ μ * γ' μ := by
  have key : ∀ i ∈ Finset.range (j + 1), (localized_weight_1 η l j ϱ γ i μ * localized_weight_1 η l j h_loc_11591 γ' i μ : ℝ) =
      (if i < j then (ϱ : ℝ) * h_loc_11591 * window_indicator η l μ else 0) +
        ((if i = 0 then (γ μ : ℝ) * γ' μ * (1 - window_indicator η l μ) else 0) +
          if i = j then (γ μ : ℝ) * γ' μ * window_indicator η l μ else 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [localized_weight_1, Pi.add_apply]
    rcases window_indicator_eq_zero_or_one η l μ with h | h <;> split_ifs <;> simp_all <;> omega
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq', Finset.sum_range_succ, if_neg (lt_irrefl j), add_zero,
    Finset.sum_congr rfl fun i hi ↦ if_pos (Finset.mem_range.1 hi)]
  simp
  ring
private theorem HomogeneousEliminationData.prime_power_modulus_comparison (h : HomogeneousEliminationData p η l) : 3 ≤ p := by
  have := h.meromorphic_data
  omega
theorem pairing_same_level (h : HomogeneousEliminationData p η l) {j : ℕ} {ϱ h_loc_11591 : ℝ≥0} {γ γ'} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ')
    {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L) : matrix_family_bilinear_form (coefficient_bound_of_algebraic_independence D η l j ϱ γ L) (coefficient_bound_of_algebraic_independence D η l j h_loc_11591 γ' L) =
      ϱ * h_loc_11591 * (j * det_scaled_evaluations_eq_smul η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂rea_101 p := by
  have hA := integrable_of_bounded_on_interval_1 D (window_indicator_measurable_bounded_1 η l)
  unfold coefficient_bound_of_algebraic_independence
  rw [(residue_profile_add_smul (measurable_bounded_transform hγ) (measurable_bounded_transform (j := j) hγ') 0
      hL).2.2,
    ← integral_finset_sum _ fun i _ ↦ int_101 D (measurable_bounded_transform hγ i) (measurable_bounded_transform hγ' i)]
  simp_rw [localized_weight_formula]
  rw [integral_add ((hA.const_mul (j : ℝ)).const_mul ((ϱ : ℝ) * h_loc_11591)) (int_101 D hγ hγ'),
    integral_const_mul, integral_const_mul, D.measure_eq_real_line (HomogeneousEliminationData.prime_power_modulus_comparison h), (HomogeneousEliminationData.window_indicator_moments h).1]
section h_arg_2654
variable {j : ℕ} {E : characteristic_locus → ZMod (p ^ j)}
private theorem witt_lift_equivariant (D : CommonMeasureFamily W) (η l : ℝ) : EquivariantFiltrationAssignment (witt_lift_comparison D η l j) :=
  residue_profile_equivariant fun _ ↦ window_indicator_measurable_bounded_1 η l
private theorem convex_chart_equivariant (D : CommonMeasureFamily W) (η l : ℝ) : EquivariantFiltrationAssignment (ConvexCoordinateChart D η l j) :=
  residue_profile_equivariant fun _ ↦ window_complement_measurable η l
private theorem witt_chart_sum_eq_valuation_matrix (hE : siegel_uniformization_1 E) : witt_lift_comparison D η l j E ⊞₂ ConvexCoordinateChart D η l j E = witt_lift_matrix_condition W E := by
  unfold witt_lift_comparison ConvexCoordinateChart
  rw [← (residue_profile_add_smul (fun _ ↦ window_indicator_measurable_bounded_1 η l) (fun _ ↦ window_complement_measurable η l) 0 hE).1,
    show ((fun _ : ℕ ↦ window_indicator η l) + fun _ ↦ 1 - window_indicator η l) = fun _ ↦ 1 from funext fun _ ↦ funext
        fun μ ↦ by
      rcases window_indicator_eq_zero_or_one η l μ with h | h <;> simp [h], residue_profile_one hE]
private theorem witt_lift_chart_orthogonal (hE : siegel_uniformization_1 E) : matrix_family_bilinear_form (witt_lift_comparison D η l j E) (ConvexCoordinateChart D η l j E) = 0 := by
  unfold witt_lift_comparison ConvexCoordinateChart
  rw [(residue_profile_add_smul (fun _ ↦ window_indicator_measurable_bounded_1 η l) (fun _ ↦ window_complement_measurable η l) 0 hE).2.2]
  refine Finset.sum_eq_zero fun i _ ↦ integral_eq_zero_of_ae (Filter.Eventually.of_forall fun μ ↦
      ?_)
  rcases window_indicator_eq_zero_or_one η l μ with h | h <;> simp [h]
private theorem witt_lift_norm_sq (h : HomogeneousEliminationData p η l) (hE : siegel_uniformization_1 E) : isi_100 (witt_lift_comparison D η l j E) ^ 2 = j * det_scaled_evaluations_eq_smul η := by
  rw [← pairing_self_eq_norm_sq]
  unfold witt_lift_comparison
  rw [(residue_profile_add_smul (fun _ ↦ window_indicator_measurable_bounded_1 η l) (fun _ ↦ window_indicator_measurable_bounded_1 η l) 0 hE).2.2, D.measure_eq_real_line (HomogeneousEliminationData.prime_power_modulus_comparison
      h)]
  have e : ∀ μ, (window_indicator η l μ : ℝ) * window_indicator η l μ = window_indicator η l μ := fun μ ↦ by
    rcases window_indicator_eq_zero_or_one η l μ with h | h <;> simp [h]
  simp only [e, (HomogeneousEliminationData.window_indicator_moments h).1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
private theorem chart_pairing_eq_square (D : CommonMeasureFamily W) (η l : ℝ) (hE : siegel_uniformization_1 E) : matrix_family_bilinear_form (witt_lift_matrix_condition W E) (ConvexCoordinateChart D η l j E) = isi_100
    (ConvexCoordinateChart D η l j E) ^ 2 := by
  rw [← pairing_self_eq_norm_sq, ← residue_profile_one (D := D) hE]
  unfold ConvexCoordinateChart
  rw [(residue_profile_add_smul (γ := fun _ ↦ 1) (fun _ ↦ measurable_bounded_on_fundamental_interval.const 1) (fun _ ↦ window_complement_measurable η l) 0 hE).2.2,
    (residue_profile_add_smul (fun _ ↦ window_complement_measurable η l) (fun _ ↦ window_complement_measurable η l) 0 hE).2.2]
  refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun μ ↦ ?_)
  rcases window_indicator_eq_zero_or_one η l μ with h | h <;> simp [h]
end h_arg_2654

section F
variable {j : ℕ} {A A' : ReductionCompatible W j}
private theorem equivariant_assignment_successor (hA : EquivariantFiltrationAssignment A) : EquivariantFiltrationAssignment (reduction_compatible_succ A) := by
  refine ⟨fun g L hL ↦ ?_, fun L hL ↦ ?_⟩ <;> obtain ⟨h0, h1, hi⟩ := uniform_independent_residue_digits hL
  · simp only [reduction_compatible_succ, smul_box_add, smul_local_observable g h0.1, hA.eqv g _ h1] <;> rfl
  · exact (indep_sum_polar_properties hi (mem_polar_cone_of_local h0.1) (bounded_parameter_set_of_loc h0.1) (hA.eqv.exists_base_coordinates_of_galois_stable_line h1)).2 (hA.preserved_under_nonneg_shift _ h1)
private theorem reduction_succ_up {n : ℕ} (h : j ≤ n) (A : ReductionCompatible W j) : (reduction_compatible_succ A).up (n + 1) = reduction_compatible_succ (A.up n) := by
  funext L
  show witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ dist_le_of_rare_residue_error p (j + 1) ∘ L) ⊞₂ A (reduce_prime_power p j ∘ dist_le_of_rare_residue_error p (j + 1) ∘ L) =
    witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L) ⊞₂ A (dist_le_of_rare_residue_error p j ∘ reduce_prime_power p n ∘ L)
  simp only [Function.comp_def, ray_truncate_of_lt (Nat.succ_pos j) (by omega : j + 1 ≤ n + 1), reduce_prime_power_succ h]
private theorem valuation_pair_sum_identity_1 {L L' : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 (exi_114 L L')) {x y : W.M.F}
    (hx : bou_100 (reduce_prime_power p j ∘ L) x) (hy : bou_100 (reduce_prime_power p j ∘ L') y) :
    (witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L) ⊞₂ x) ⊞₂ (witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L') ⊞₂ y) =
      witt_lift_matrix_condition W (exi_114 (admissible_ray_of_local_bounds p 0 ∘ L) (admissible_ray_of_local_bounds p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    siegel_uniformization_1 (exi_114 (reduce_prime_power p j ∘ L) (reduce_prime_power p j ∘ L')) ∧
    Indep (exi_114 (admissible_ray_of_local_bounds p 0 ∘ L) (admissible_ray_of_local_bounds p 0 ∘ L')) (exi_114 (reduce_prime_power p j ∘ L) (reduce_prime_power p j ∘ L')) := by
  let e := Equiv.ofBijective _ (bijective_residue_digit_split (p := p) j)
  obtain ⟨hd, hh, hi⟩ := (uniform_pair_iff (E := exi_114 (admissible_ray_of_local_bounds p 0 ∘ L) (admissible_ray_of_local_bounds p 0 ∘ L'))
    (E' := exi_114 (reduce_prime_power p j ∘ L) (reduce_prime_power p j ∘ L'))).1
    (uniform_comp_bijective hL ((e.prodCongr e).trans (Equiv.prodProdProdComm _ _ _ _)).bijective)
  have h_diff_20 := (uniform_pair_iff.1 hd).2.2
  have fx := hx.mono (observable_relation_prime_power_zero_one _ (reduce_prime_power p j ∘ L'))
  have exists_map_of_commuting_action := hy.mono (coordinate_pair_relation (reduce_prime_power p j ∘ L) _)
  refine ⟨?_, hh, hi⟩
  rw [(independent_sum_and_orthogonality h_diff_20).1]
  exact (polar_cone_of_indep hi (mem_polar_cone_of_local h_diff_20.1) (mem_polar_cone_of_local h_diff_20.2.1) ((independent_sum_and_orthogonality (W := W) h_diff_20).1 ▸ mem_polar_cone_of_local hd.1)
    ((bounded_parameter_set_of_loc h_diff_20.1).mono (observable_relation_prime_power_zero_one _ _)) ((bounded_parameter_set_of_loc h_diff_20.2.1).mono (coordinate_pair_relation _ _)) fx exists_map_of_commuting_action).2.2
private theorem reduction_succ_mono (hA : Eqv A) (hF : Le A (witt_lift_matrix_condition W)) (hA' : Eqv A') (h : Le A A') : Le (reduction_compatible_succ A)
    (reduction_compatible_succ A') := by
  intro L L' h_le_2234
  obtain ⟨κ, hκ⟩ := residue_add_carry (p := p) j
  have u := uniform_independent_residue_digits (uniform_pair_iff.1 h_le_2234).1
  have exists_map_of_commuting_action := hA'.exists_base_coordinates_of_galois_stable_line (uniform_independent_residue_digits (uniform_pair_iff.1 h_le_2234).2.1).2.1
  have witt_pullback := valuation_pair_sum_identity_1 h_le_2234 (hA.exists_base_coordinates_of_galois_stable_line u.2.1) exists_map_of_commuting_action
  have hUV := uniform_pair_iff.1 witt_pullback.2.1
  have hU := (witt_pullback.2.2.indep_pair_reassoc hUV.2.2).2
  obtain ⟨h1, h2⟩ := Indep.finite_polynomial_system_estimate hUV.1 hU fun w ↦ Equiv.addRight (κ w.1.1 w.1.2)
  replace h1 : siegel_uniformization_1 fun ω ↦ reduce_prime_power p j (L ω) + κ (admissible_ray_of_local_bounds p 0 (L ω)) (admissible_ray_of_local_bounds p 0 (L' ω)) := h1
  have int_109 := witt_pullback.2.2.mono (fun _ _ ↦ id) (coordinate_pair_relation _ (reduce_prime_power p j ∘ L'))
  unfold reduction_compatible_succ
  rw [(valuation_pair_sum_identity_1 (uniformization_add_left h_le_2234) (hA.exists_base_coordinates_of_galois_stable_line (uniform_independent_residue_digits (uniform_pair_iff.1 (uniformization_add_left h_le_2234)).1).2.1)
      exists_map_of_commuting_action).1, witt_pullback.1,
    valuation_matrix_eq_of_same_fibers (Z := exi_114 (admissible_ray_of_local_bounds p 0 ∘ fun ω ↦ L ω + L' ω) (admissible_ray_of_local_bounds p 0 ∘ L')) (Z' := exi_114 (admissible_ray_of_local_bounds p 0 ∘ L)
        (admissible_ray_of_local_bounds p 0 ∘ L'))
      (fun _ _ e ↦ by simp_all [exi_114, residue_digit_zero_add]) fun _ _ e ↦ by
        simp only [exi_114, Prod.mk.injEq, Function.comp_apply, residue_digit_zero_add] at e ⊢
        exact ⟨by simpa [e.2] using e.1, e.2⟩,
    show reduce_prime_power p j ∘ (fun ω ↦ L ω + L' ω) = fun ω ↦ (reduce_prime_power p j (L ω) + κ (admissible_ray_of_local_bounds p 0 (L ω)) (admissible_ray_of_local_bounds p 0 (L'
        ω))) +
      (reduce_prime_power p j ∘ L') ω from funext fun ω ↦ (hκ _ _).trans (add_right_comm _ _ _),
    h _ _ (uniform_pair_iff.2 ⟨h1, hUV.2.1, h2.mono (fun _ _ ↦ id) (coordinate_pair_relation _ _)⟩),
    (indep_dist_and_assoc (h2.indep_pair_reassoc int_109).2 (mem_polar_cone_of_local int_109.1) (bounded_parameter_set_of_loc int_109.1) ((hA.exists_base_coordinates_of_galois_stable_line h1).mono (observable_relation_prime_power_zero_one _ _))
      (exists_map_of_commuting_action.mono (coordinate_pair_relation _ _))).2,
    (indep_dist_and_assoc witt_pullback.2.2 (mem_polar_cone_of_local int_109.1) (bounded_parameter_set_of_loc int_109.1) ((hA.exists_base_coordinates_of_galois_stable_line u.2.1).mono (observable_relation_prime_power_zero_one _ _)) (exists_map_of_commuting_action.mono
        (coordinate_pair_relation _ _))).2]
  exact congrArg (· ⊞₂ _) (matrix_invariant_under_shift hA hF u.2.1 (hU.mono (fun _ _ ↦ id) (observable_relation_prime_power_zero_one _ _)) fun z ↦ κ
      z.1 z.2)
end F

set_option linter.unusedVariables false in
theorem prime_power_window_zero (h : HomogeneousEliminationData p η l) : Num_100 D η l 0 fun _ => 0 := by
  refine ⟨⟨fun g E _ ↦ pri_109 g, fun _ _ ↦ zero_mem_polar_cone⟩, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun E _ ↦ ?_, fun E _ ↦ ?_, fun _ _ _ ↦ rfl⟩
  · have e : witt_lift_comparison D η l 0 E = 0 := by unfold witt_lift_comparison residue_profile_mem; rw [Finset.range_zero, sum_character_empty]
    rw [e]; exact zero_corner_bounds_of_eq (t := 0)        rfl
  · simp
namespace Num_100
variable (h : HomogeneousEliminationData p η l) {j : ℕ} {G : ReductionCompatible W j} (hG : Num_100 D η l j G)
include h hG
theorem norm_sq_eq_step_sum {E} (hE : siegel_uniformization_1 E) : isi_100 (G E) ^ 2 = j * det_scaled_evaluations_eq_smul η := by
  rw [(hG.mab_100 E hE).exists_computable_theta_level.2.1]; exact witt_lift_norm_sq h hE
theorem exists_coordinate_completion {E} (hE : siegel_uniformization_1 E) : G E ⊞₂ ConvexCoordinateChart D η l j E = witt_lift_matrix_condition W E ∧ matrix_family_bilinear_form (G E) (ConvexCoordinateChart D η l j E) = 0 := by
  obtain ⟨B, hB⟩ := exists_filtered_generators hE
  have X := compatible_pair_and_cone_bounds (D := D) hE hB
  have h0 : matrix_family_bilinear_form (G E) (ConvexCoordinateChart D η l j E) = 0 := le_antisymm ((bilinear_le_of_corner_bounds X.1 (X.2.2.2.1 _ fun _ ↦
      window_indicator_measurable_bounded_1 η l)
    (X.2.2.2.1 _ fun _ ↦ window_complement_measurable η l) (hG.mab_100 E hE) (zero_corner_bounds_of_eq (t := 0) rfl)).1.trans_eq
        (witt_lift_chart_orthogonal hE))
    (bilinear_form_nonneg_of_equivariant hG.equivariant_filtration_assignment_of_approx hG.flat hE (((convex_chart_equivariant D η l).eqv.exists_base_coordinates_of_galois_stable_line hE).parameter_condition_of_local hE.1))
  have e1 := norm_add_sq_1 (G E) (ConvexCoordinateChart D η l j E)
  have e2 := norm_add_sq_1 (witt_lift_comparison D η l j E) (ConvexCoordinateChart D η l j E)
  rw [witt_chart_sum_eq_valuation_matrix hE, witt_lift_chart_orthogonal hE, witt_lift_norm_sq h hE] at e2
  rw [hG.norm_sq_eq_step_sum h hE, h0] at e1
  refine ⟨(add_of_eventual_residue_model ?_ ?_).symm, h0⟩
  · nlinarith [matrix_norm_nonneg (witt_lift_matrix_condition W E), matrix_norm_nonneg (G E ⊞₂ ConvexCoordinateChart D η l j E)]
  · linarith [hG.mass E hE, chart_pairing_eq_square D η l hE]
theorem indicator_transform_le_smul : Le G (witt_lift_matrix_condition W) :=
  le_congr_on_uniformizations_1 (le_exp_neg_pos_log hG.equivariant_filtration_assignment_of_approx hG.equivariant_filtration_assignment_of_approx.eqv (convex_chart_equivariant D η l).eqv hG.flat)
    (fun _ _ ↦ rfl) fun E hE ↦ (hG.exists_coordinate_completion h hE).1
omit h hG in
private theorem reduced_valuation_le {n : ℕ} (hn : j ≤ n) :
    Le (fun E : characteristic_locus → ZMod (p ^ n) => witt_lift_matrix_condition W (dist_le_of_rare_residue_error p j ∘ E)) (witt_lift_matrix_condition W) := by
  intro E E' h
  show witt_lift_matrix_condition W (dist_le_of_rare_residue_error p j ∘ fun ω ↦ E ω + E' ω) ⊞₂ witt_lift_matrix_condition W E' = witt_lift_matrix_condition W (dist_le_of_rare_residue_error p j ∘ E) ⊞₂ witt_lift_matrix_condition W E'
  rw [← (independent_sum_and_orthogonality ((uniform_pair_iff.1 (uniformization_add_left h)).2.2.mono (Y := dist_le_of_rare_residue_error p j ∘ fun ω ↦ E ω + E' ω)
      (fun _ _ e ↦ congrArg (dist_le_of_rare_residue_error p j) e) fun _ _ e ↦ e)).1, ← (independent_sum_and_orthogonality ((uniform_pair_iff.1 h).2.2.mono
      (Y := dist_le_of_rare_residue_error p j ∘ E) (fun _ _ e ↦ congrArg (dist_le_of_rare_residue_error p j) e) fun _ _ e ↦ e)).1]
  exact valuation_matrix_eq_of_same_fibers (fun _ _ e ↦ by simp_all [exi_114, residue_reduction_add hn]) fun _ _ e ↦ by
    simp only [exi_114, Prod.mk.injEq, Function.comp_apply, residue_reduction_add hn] at e ⊢
    exact ⟨by simpa [e.2] using e.1, e.2⟩
omit h hG in
private theorem valuation_eq_residue_coordinates {n : ℕ} (hn : j ≤ n) {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) :
    witt_lift_matrix_condition W E = witt_lift_matrix_condition W (residue_coordinate_family_1 p (Finset.range n \ Finset.range j) E) ⊞₂ witt_lift_matrix_condition W (dist_le_of_rare_residue_error p j ∘ E) ∧
      Indep (residue_coordinate_family_1 p (Finset.range n \ Finset.range j) E) (dist_le_of_rare_residue_error p j ∘ E) := by
  have hi := (independent_disjoint_residue_coordinates (t := Finset.range j) hE Finset.sdiff_subset
    (fun x hx ↦ by simp at hx ⊢; omega) Finset.sdiff_disjoint).mono (fun _ _ e ↦ e)
    (observable_residue_family fun ω ω' h ↦ (reduction_eq_iff_digits_eq hn).2 fun l hl ↦ h l (by simpa using hl))
  refine ⟨(valuation_matrix_eq_of_same_fibers (Z' := exi_114 (residue_coordinate_family_1 p (Finset.range n \ Finset.range j) E) (dist_le_of_rare_residue_error p j ∘ E))
    (fun ω ω' e ↦ eq_of_digits_eq_2 fun i hi' ↦ ?_) fun _ _ e ↦ by unfold residue_coordinate_family_1; simp [e]).trans (independent_sum_and_orthogonality
        hi).1, hi⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 e
  by_cases hij : i < j
  · exact (reduction_eq_iff_digits_eq hn).1 h2 i hij
  · exact congrFun h1 ⟨i, by simp; omega⟩
theorem lifted_filtration_properties {n : ℕ} (hn : j ≤ n) : EquivariantFiltrationAssignment (G.up n) ∧ Le (G.up n) (G.up n) ∧ Le (G.up n) (witt_lift_matrix_condition W) ∧
    (∀ (β : (ZMod (p ^ n))ˣ) E, siegel_uniformization_1 E → G.up n (fun ω => β * E ω) = G.up n E) ∧
    (∀ E, siegel_uniformization_1 E → matrix_family_bilinear_form (witt_lift_matrix_condition W E) (G.up n E) = j * det_scaled_evaluations_eq_smul η) ∧
    ∀ E, siegel_uniformization_1 E → SquareCornerBounds (invariant_form_matrix W n E) (G.up n E) (residue_profile_mem D n (fun i => if i < j then window_indicator η l else 0)
        E) := by
  have b := residue_map_of_le (p := p) hn
  have hr : ∀ {E : characteristic_locus → ZMod (p ^ n)}, siegel_uniformization_1 E → siegel_uniformization_1 (dist_le_of_rare_residue_error p j ∘ E) := (·.comp b)
  refine ⟨equivariant_precomposition hG.equivariant_filtration_assignment_of_approx b, le_comp_add hG.flat b (residue_reduction_add hn), (le_comp_add (hG.indicator_transform_le_smul h) b (residue_reduction_add
      hn)).trans
    (hG.equivariant_filtration_assignment_of_approx.eqv.comp b) (equivariant_precomposition equivariant_valuation_assignment b) valuation_assignment_equivariant (reduced_valuation_le hn), fun β E hE ↦ ?_, fun E hE ↦ ?_,
    fun E hE ↦ ?_⟩
  · unfold ReductionCompatible.up
    rw [← hG.unit (is_unit_residue_reduction hn β.isUnit).unit _ (hr hE)]
    congr 1; funext ω; simp [reduce_prime_pow_mul hn]
  · obtain ⟨e, hi⟩ := valuation_eq_residue_coordinates (W := W) hn hE
    rw [e, pairing_add_of_indep hi (mem_polar_cone_of_local hi.1) (bounded_parameter_set_of_loc hi.1) (bounded_parameter_set_of_loc hi.2.1) (hG.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line (hr hE))]
    exact hG.mass _ (hr hE)
  · have := square_corner_bounds_of_form hn hE (hG.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line (hr hE)) ((witt_lift_equivariant D η l).eqv.exists_base_coordinates_of_galois_stable_line (hr hE)) (hG.mab_100 _ (hr
      hE))
    rwa [show witt_lift_comparison D η l j (dist_le_of_rare_residue_error p j ∘ E) = _ from residue_profile_up hn (fun _ ↦ window_indicator_measurable_bounded_1 η l) hE] at this
theorem filtration_assignment_equivariant : EquivariantFiltrationAssignment (reduction_compatible_succ G) :=
  equivariant_assignment_successor hG.equivariant_filtration_assignment_of_approx
theorem measure_decomposition {L} (hL : siegel_uniformization_1 L) : reduction_compatible_succ G L ⊞₂ val_166 D η l j L = witt_lift_matrix_condition W L := by
  obtain ⟨h0, h1, hi⟩ := uniform_independent_residue_digits hL
  unfold reduction_compatible_succ val_166
  rw [← (indep_dist_and_assoc hi (mem_polar_cone_of_local h0.1) (bounded_parameter_set_of_loc h0.1) (hG.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line h1)
      ((convex_chart_equivariant D η l).eqv.exists_base_coordinates_of_galois_stable_line h1)).2, (hG.exists_coordinate_completion h h1).1, residual_additivity_exception hL]
theorem reduction_log_scale_identity {L} (hL : siegel_uniformization_1 L) : matrix_family_bilinear_form (witt_lift_matrix_condition W L) (reduction_compatible_succ G L) = Real.log p + j * det_scaled_evaluations_eq_smul η ∧
    isi_100 (reduction_compatible_succ G L) ^ 2 = Real.log p + j * det_scaled_evaluations_eq_smul η := by
  obtain ⟨h0, h1, hi⟩ := uniform_independent_residue_digits hL
  have hH : isi_100 (witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L)) ^ 2 = Real.log p := by rw [local_value_sq_eq h0.1, h0.H, ZMod.card]
  have hN := bilinear_form_eq_zero_of_indep hi (mem_polar_cone_of_local h0.1) (bounded_parameter_set_of_loc h0.1) (hG.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line h1)
  have h2 : mem_polar_cone_1 (witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L) ⊞₂ witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L)) := by
    rw [← one_smul ℝ≥0 (witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L)), smul_add_smul_same]; exact (mem_polar_cone_of_local h0.1).smul _
  unfold reduction_compatible_succ
  constructor
  · rw [residual_additivity_exception hL, (polar_cone_of_indep hi (mem_polar_cone_of_local h0.1) (mem_polar_cone_of_local h0.1) h2 (bounded_parameter_set_of_loc h0.1) (bounded_parameter_set_of_loc h0.1)
      (bounded_parameter_set_of_loc h1.1) (hG.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line h1)).2.1, pairing_self_eq_norm_sq, hH, hG.mass _ h1]
  · rw [norm_add_sq_1, hH, hG.norm_sq_eq_step_sum h h1, hN]; ring
theorem valuation_eval_eq_one (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : siegel_uniformization_1 L) : reduction_compatible_succ G (fun ω => β * L ω) = reduction_compatible_succ G
    L := by
  obtain ⟨h0, h1, hi⟩ := uniform_independent_residue_digits hL
  obtain ⟨κ, hκ⟩ := reduce_prime_power_mul j β.1
  let u := (is_unit_residue_reduction (Nat.le_succ j) β.isUnit).unit
  unfold reduction_compatible_succ
  rw [show admissible_ray_of_local_bounds p 0 ∘ (fun ω ↦ β.1 * L ω) = fun ω ↦ admissible_ray_of_local_bounds p 0 (β : ZMod (p ^ (j +
      1))) * (admissible_ray_of_local_bounds p 0 ∘ L) ω from
      funext fun _ ↦ residue_zero_mul _ _, PrimeMeasureEstimates_1.valuation_condition_nonzero_smul ((is_unit_iff_reduction_ne_zero _).1 β.isUnit),
    show reduce_prime_power p j ∘ (fun ω ↦ β.1 * L ω) = fun ω ↦ u.1 * reduce_prime_power p j (L ω) + κ ((admissible_ray_of_local_bounds
        p 0 ∘ L) ω) from
      funext fun ω ↦ hκ (L ω), matrix_invariant_under_shift hG.equivariant_filtration_assignment_of_approx.eqv (hG.indicator_transform_le_smul h) (E := fun ω ↦ u.1 * reduce_prime_power p j (L ω))
          (uniform_comp_bijective h1 (Units.mulLeft u).bijective)
      (hi.symm.mono (fun _ _ e ↦ congrArg (u.1 * ·) e) fun _ _ e ↦ e) κ]
  exact congrArg (_ ⊞₂ ·) (hG.unit u _ h1)
theorem le_refl_2 : Le (reduction_compatible_succ G) (reduction_compatible_succ G) :=
  reduction_succ_mono hG.equivariant_filtration_assignment_of_approx.eqv (hG.indicator_transform_le_smul h) hG.equivariant_filtration_assignment_of_approx.eqv hG.flat
omit h hG in
private theorem equivariant_valuation_filtration (D : CommonMeasureFamily W) (η l : ℝ) (j : ℕ) : EquivariantFiltrationAssignment (val_166 D η l j) :=
  equivariant_precomposition (convex_chart_equivariant D η l) (padic_condition_reduce_prime_power j)
theorem measure_le_matrix_condition : Le (reduction_compatible_succ G) (witt_lift_matrix_condition W) :=
  le_congr_on_uniformizations_1 (le_exp_neg_pos_log (hG.filtration_assignment_equivariant h) (hG.filtration_assignment_equivariant h).eqv
    (equivariant_valuation_filtration D η l j).eqv
    (hG.le_refl_2 h)) (fun _ _ ↦ rfl) fun L hL ↦ hG.measure_decomposition h hL
theorem add_prime_mul_boxplus_up {L L' : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 (exi_114 L L')) :
    reduction_compatible_succ G (fun ω => L ω + p * L' ω) ⊞₂ G.up (j + 1) L' =
      reduction_compatible_succ G L ⊞₂ G.up (j + 1) L' := by
  obtain ⟨-, h_arg_3357, finite_configuration_data⟩ := (uniform_pair_iff (E := admissible_ray_of_local_bounds p 0 ∘ L) (E' := exi_114 (reduce_prime_power p j ∘ L) (dist_le_of_rare_residue_error p j ∘
      L'))).1
    (uniform_comp_bijective (uniformization_comp hL (uniform_fibers_of_equiv (.ofBijective _ (bijective_residue_digit_split j)))
      (residue_map_of_le (Nat.le_succ j))) (Equiv.prodAssoc _ _ _).bijective)
  have u := uniform_pair_iff.1 h_arg_3357
  have definable_relation_of_terms := (hG.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line u.2.1).mono (coordinate_pair_relation (reduce_prime_power p j ∘ L) _)
  unfold reduction_compatible_succ ReductionCompatible.up
  rw [show admissible_ray_of_local_bounds p 0 ∘ (fun ω ↦ L ω + (p : ZMod _) * L' ω) = admissible_ray_of_local_bounds p 0 ∘ L from
      funext fun ω ↦ by rw [Function.comp_apply, ← up_reduce_eq_prime_mul, (base_residue_add_up j _ _).2]; rfl,
    show reduce_prime_power p j ∘ (fun ω ↦ L ω + (p : ZMod _) * L' ω) =
      fun ω ↦ (reduce_prime_power p j ∘ L) ω + (dist_le_of_rare_residue_error p j ∘ L') ω from
      funext fun ω ↦ by rw [Function.comp_apply, ← up_reduce_eq_prime_mul, (base_residue_add_up j _ _).1]; rfl,
    ← (indep_dist_and_assoc finite_configuration_data (mem_polar_cone_of_local finite_configuration_data.1) (bounded_parameter_set_of_loc finite_configuration_data.1) ((hG.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 (uniformization_add_left
        h_arg_3357)).1).mono
      fun _ _ e ↦ congrArg (fun q ↦ q.1 + q.2) e) definable_relation_of_terms).2, hG.flat _ _ h_arg_3357,
    (indep_dist_and_assoc finite_configuration_data (mem_polar_cone_of_local finite_configuration_data.1) (bounded_parameter_set_of_loc finite_configuration_data.1) ((hG.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line u.1).mono (observable_relation_prime_power_zero_one _ _)) definable_relation_of_terms).2]
theorem exists_compatible_cone_pencil {L} (hL : siegel_uniformization_1 L) : matrix_family_bilinear_form (reduction_compatible_succ G L) (G.up (j + 1) L) = j * det_scaled_evaluations_eq_smul η ∧
    matrix_family_bilinear_form (val_166 D η l j L) (G.up (j + 1) L) = 0 ∧
    ∀ a b : ℝ≥0, mem_polar_cone_1 (a • reduction_compatible_succ G L ⊞₂ b • G.up (j + 1) L) := by
  obtain ⟨weighted_product_pos_and_bound, cusp_norm_bounds, eval_extra_variable_mul, -, matrix_map_mul_1, -⟩ := hG.lifted_filtration_properties h (Nat.le_succ j)
  have fN := hG.filtration_assignment_equivariant h
  have cN := equivariant_valuation_filtration D η l j
  have h1 := equivariant_filtration_local_estimate (δ := 0) (f := id) weighted_product_pos_and_bound
    (le_congr_on_uniformizations_1 eval_extra_variable_mul (fun _ _ ↦ rfl) fun E _ ↦ (one_smul ℝ≥0 (witt_lift_matrix_condition W E)).symm)
    hL.1 hL (fN.eqv.exists_base_coordinates_of_galois_stable_line hL) (finite_approximation_zero hG.up_le_1 hL)
  have h2 := bilinear_form_nonneg_of_equivariant weighted_product_pos_and_bound cusp_norm_bounds hL ((cN.eqv.exists_base_coordinates_of_galois_stable_line hL).parameter_condition_of_local hL.1)
  have h3 := pairing_box_add_of_opposite (G.up (j + 1) L) (reduction_compatible_succ G L) (val_166 D η l j L)
  rw [hG.measure_decomposition h hL, matrix_family_pairing_comm _ (witt_lift_matrix_condition W L), matrix_map_mul_1 L hL] at h3
  rw [zero_mul, sub_zero, Function.id_comp, show isi_100 (G.up (j + 1) L) ^ 2 = j * det_scaled_evaluations_eq_smul η from
    hG.norm_sq_eq_step_sum h (hL.comp (residue_map_of_le (Nat.le_succ j)))] at h1
  obtain ⟨B, hB⟩ := exists_filtered_generators hL
  have reindex_cast_complex := (fN.eqv.exists_base_coordinates_of_galois_stable_line hL).on hB.ge
  obtain ⟨ho, hle_103, h_mem_1318, hk⟩ := power_series_map_of_derivations ⟨fN.preserved_under_nonneg_shift L hL, reindex_cast_complex⟩ ⟨cN.preserved_under_nonneg_shift L hL, (cN.eqv.exists_base_coordinates_of_galois_stable_line hL).on hB.ge⟩
    ((hG.measure_decomposition h hL).trans hB.top.symm)
  refine ⟨by rw [matrix_family_pairing_comm]; linarith, by rw [matrix_family_pairing_comm]; linarith, fun a b ↦ ?_⟩
  rw [binary_sum_comm]
  refine (polar_cone_add_smul_pair ho ⟨fN.preserved_under_nonneg_shift L hL, reindex_cast_complex.parameter_condition_of_loc⟩ ⟨hle_103, h_mem_1318.parameter_condition_of_loc⟩ ((weighted_product_pos_and_bound.preserved_under_nonneg_shift L hL).smul b)
    ((hk _ ((box_cone_and_is_closed B).1.smul b _ ((weighted_product_pos_and_bound.eqv.exists_base_coordinates_of_galois_stable_line hL).on hB.ge))).2 ?_) a).1
  rw [hB.top, bilinear_form_smul_left, bilinear_form_smul_left, bilinear_form_smul_left, matrix_family_pairing_comm _ (witt_lift_matrix_condition W L), matrix_map_mul_1 L hL]
  nlinarith [mul_nonneg b.2 (sub_nonneg.2 h1), mul_nonneg b.2 h2]
theorem invariant_valuation_filtration : EquivariantFiltrationAssignment (val_166 D η l j) :=
  equivariant_valuation_filtration D η l j
theorem square_corner_bounds_succ {L} (hL : siegel_uniformization_1 L) : SquareCornerBounds (invariant_form_matrix W (j + 1) L) (reduction_compatible_succ G L) (coefficient_bound_of_algebraic_independence D η l j 1 1 L) ∧
    SquareCornerBounds (invariant_form_matrix W (j + 1) L) (G.up (j + 1) L) (coefficient_bound_of_algebraic_independence D η l j 1 0 L) := by
  obtain ⟨h0, h1, hi⟩ := uniform_independent_residue_digits hL
  refine ⟨?_, ?_⟩
  · rw [(invariant_form_succ hL).1, show coefficient_bound_of_algebraic_independence D η l j 1 1 L = witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ L) ⊞₂ witt_lift_comparison D η l j (reduce_prime_power p j ∘ L) by
      rw [coefficient_bound_of_algebraic_independence, residue_profile_prime_power_split (measurable_bounded_transform (γ := 1) (.const 1)) hL, show localized_weight_1 η l j 1 1
          0 = 1 by
        funext μ; simp only [localized_weight_1, Pi.add_apply]; rcases window_indicator_eq_zero_or_one η l μ with h | h <;>
            split_ifs <;> simp_all,
        D.one _ h0]
      congr 1
      exact finset_sum_character_congr_1 fun i hi ↦ congrArg (D.indicator_transform_at_six · _) (funext fun μ ↦ by
        simp only [localized_weight_1, Pi.add_apply]; split_ifs <;> simp_all <;> omega)]
    exact square_bounds_translate hi (mem_polar_cone_of_local h0.1) (bounded_parameter_set_of_loc h0.1) (bounded_invariant_form_matrix h1) (hG.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line h1) ((witt_lift_equivariant D η
        l).eqv.exists_base_coordinates_of_galois_stable_line h1) _
      (hG.mab_100 _ h1)
  · convert (hG.lifted_filtration_properties h (Nat.le_add_right j 1)).2.2.2.2.2 L hL using 2
    unfold coefficient_bound_of_algebraic_independence; congr 1; funext i μ; simp only [localized_weight_1, Pi.add_apply]; split_ifs <;> simp_all <;>
        omega
set_option linter.unusedVariables false in
theorem up_le_reduction_succ {G' : ReductionCompatible W (j + 1)} (hG' : EquivariantFiltrationAssignment G') (hF : Le G' (witt_lift_matrix_condition W)) (h₁ : Le (G.up (j + 1)) G')
    (h₂ : Le G' (reduction_compatible_succ G)) : Le (G'.up (j + 2)) (reduction_compatible_succ G') := by
  obtain ⟨weighted_product_pos_and_bound, -, eval_extra_variable_mul, -⟩ := hG.lifted_filtration_properties h (Nat.le_succ j)
  have h' : Le ((reduction_compatible_succ G).up (j + 1 + 1)) (reduction_compatible_succ G') := by
    rw [reduction_succ_up (Nat.le_succ j) G]; exact reduction_succ_mono weighted_product_pos_and_bound.eqv eval_extra_variable_mul hG'.eqv h₁
  exact Le.trans (hG'.eqv.comp (residue_map_of_le (Nat.le_succ (j + 1))))
    (equivariant_precomposition (hG.filtration_assignment_equivariant h) (residue_map_of_le (Nat.le_succ (j + 1)))) (equivariant_assignment_successor hG').eqv
    (le_comp_add h₂ (residue_map_of_le (Nat.le_succ (j + 1))) (residue_reduction_add (Nat.le_succ (j + 1)))) h'
end Num_100

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
