module

public import P.ExistsBoundedReductionOfLocalBounds_M69405
import P.MapPreservesBilinearForm_M69934

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ModularMatrixActions
open MetricCone weighted_atlas_transform int_102 Fin_101
variable {K : Type} [Field K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

omit [CharP K p] [IsAlgClosed K] in
theorem residue_fixed_representative (a : ZMod p) : exists_intermediate_field_with_indep_generators (K := K) p (a : OnePoint (ZMod p)) = (algebraMap (ZMod p) K a : K) := rfl
omit [CharP K p] [IsAlgClosed K] in
theorem one_point_map_zero : exists_intermediate_field_with_indep_generators (K := K) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : K) := by rw [residue_fixed_representative, map_zero]
omit [CharP K p] [IsAlgClosed K] in
theorem exists_polynomial_multiplier_of_growth : exists_intermediate_field_with_indep_generators (K := K) p ((1 : ZMod p) : OnePoint (ZMod p)) = (1 : K) := by rw [residue_fixed_representative, map_one]
omit [CharP K p] [IsAlgClosed K] in
theorem representative_infty : exists_intermediate_field_with_indep_generators (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
abbrev filtration_data_of_injective_cast (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), .infty}

omit [CharP K p] [IsAlgClosed K] in
theorem marked_fiber_embedding_map : filtration_data_of_injective_cast K = (filtration_data_of_injective_cast (ZMod p)).map (exists_intermediate_field_with_indep_generators p) := by
  classical
  rw [filtration_data_of_injective_cast, filtration_data_of_injective_cast, Finset.map_insert, Finset.map_insert, Finset.map_singleton, one_point_map_zero, exists_polynomial_multiplier_of_growth, representative_infty]

theorem card_one_point_triple (K : Type) [Field K] : (filtration_data_of_injective_cast K).card = 3 := by
  classical
  exact Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩

theorem rescaled_lattice_map {L : OnePoint K → BoundedLieFiltration M} (hL : CompatibleProjectiveFiltrations p L) (i : ℕ) :
    CompatibleProjectiveFiltrations p fun s => ((p : ℝ≥0) ^ i)⁻¹ • L s where
  adj_100 s s' h := compatible_pair_smul_1 (hL.adj_100 s s' h) _
  place_outside s := by
    have ne : (p : ℝ≥0) ^ i ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    have h := rectification_map p (fun v => ((p : ℝ≥0) ^ i)⁻¹ • L v) (exists_intermediate_field_with_indep_generators p s) (filtration_data_of_injective_cast (ZMod p)) i
    simp only [← mul_smul, mul_inv_cancel₀ ne, one_smul, (specialization_independent p i s).1, ← marked_fiber_embedding_map] at h
    rw [← hL.place_outside s, h, ← mul_smul, inv_mul_cancel₀ ne, one_smul]

omit [Algebra (ZMod p) K] in
theorem filtration_step_one_eq_top {Λ : OnePoint K → M.Sub Unit} (h : Λ (0 : K) ⊔ Λ .infty = ⊤) (s : OnePoint K) :
    (finite_point_modification p (filtration_data_of_injective_cast K) (fun v => Mri_100.algebraic_independent_of_adjoin_eq_top (Λ v)) s).step 1 = ⊤ := by
  classical
  let z : OnePoint K → BoundedLieFiltration M := fun v => if v = (1 : K) then 0 else Mri_100.algebraic_independent_of_adjoin_eq_top (Λ v)
  have drop : finite_point_modification p (filtration_data_of_injective_cast K) z s = z (0 : K) ⊞₂ z .infty := by
    rw [← finite_modification_pair p z s (by simp)]
    exact finite_point_modification_stable p z s (by simp [Finset.subset_iff]) (by simp [z])
  refine top_unique (le_trans ?_ (finite_point_step_mono p (filtration_data_of_injective_cast K) z _ s (fun v _ a => ?_) 1))
  · rw [drop, ← h]
    refine sup_le ?_ ?_
    · simpa [z, Mri_100.residual_filtration_step_one, Mri_100.step_eq_top_of_nonpos] using Mri_100.inf_step_le_sum_step_1 (z (0 : K)) (z .infty) 1 0
    · simpa [z, Mri_100.residual_filtration_step_one, Mri_100.step_eq_top_of_nonpos] using Mri_100.inf_step_le_sum_step_1 (z (0 : K)) (z .infty) 0 1
  · by_cases wed_100 : v = (1 : K)
    · simp only [z, wed_100, ite_true, Mri_100.zero_step, Mri_100.single_step_apply]
      split_ifs <;> simp
    · simp [z, wed_100]

variable (hM : M.paired_integrals_eq_diagonal = 1)
include hM

omit [Algebra (ZMod p) K] in
theorem fiber_scalar_action_at_one (s : OnePoint K) :
    finite_point_modification p (filtration_data_of_injective_cast K) (fun v => Mri_100.algebraic_independent_of_adjoin_eq_top (exists_branched_fibers_and_pullback M v)) s = (Mri_100.algebraic_independent_of_adjoin_eq_top (exists_branched_fibers_and_pullback M s)).represents_ultralimit_scalar_action 1 := by
  have sup : exists_branched_fibers_and_pullback M (0 : K) ⊔ exists_branched_fibers_and_pullback M .infty = ⊤ := CompleteValuedLattice.eq_top_of_le_val <| by
    have := weight_sup_add_weight_inf (exists_branched_fibers_and_pullback M (0 : K)) (exists_branched_fibers_and_pullback M .infty)
    rw [distinct_fibers_inf_eq_bot (by simp), bottom_weight_eq_zero, fiber_measure_eq_half hM, fiber_measure_eq_half hM] at this
    change (energy_gap_le_perturbed_norm_sq M).paired_integrals_eq_diagonal ≤ eta_100 _
    rw [energy_gap_preserves_normalization hM]
    linarith
  refine (Mri_100.eq_of_step_and_mass_bounds (fun a => ?_) ?_).symm
  · rw [Mri_100.shift_step, Mri_100.single_step_apply]
    split_ifs with h₁ h₂
    · exact (filtration_step_one_eq_top p sup s).ge.trans (Mri_100.anti _ (by linarith))
    · refine (lattice_filtration_compatibility p (filtration_data_of_injective_cast K) (exists_branched_fibers_and_pullback M) (fun _ _ => le_rfl) s).trans (Mri_100.anti _ ?_)
      rw [card_one_point_triple]
      push_cast
      linarith
    · exact bot_le
  · have : Ari_102.paired_integrals_eq_diagonal ((energy_gap_le_perturbed_norm_sq M).Sub Unit) = 1 := energy_gap_preserves_normalization hM
    simp only [projection_finite_modification, Mri_100.first_moment_translate, Mri_100.residual_total_eq_val, val_eq_ratio_multiplier, fiber_measure_eq_half hM, this, Finset.sum_const, card_one_point_triple]
    norm_num

omit hM in
def exists_monic_annihilator_of_commute (M : Fin_101.{0} K) (s : OnePoint K) : BoundedLieFiltration (energy_gap_le_perturbed_norm_sq M) := mat_110 (exists_branched_fibers_and_pullback M s)

omit [IsAlgClosed K] in
theorem compatible_pair_of_ne {s s' : OnePoint K} (h : s ≠ s') : Mri_100.compatible_ring_filtrations (exists_monic_annihilator_of_commute M s) (exists_monic_annihilator_of_commute M s') :=
  matrix_estimates_form_compatible_pair (L := PeriodPairCorrespondence (energy_gap_le_perturbed_norm_sq M)) (energy_gap_preserves_normalization hM) (fiber_measure_eq_half hM s) (fiber_measure_eq_half hM s') (distinct_fibers_inf_eq_bot h)

theorem annihilator_submodule_map : CompatibleProjectiveFiltrations p (exists_monic_annihilator_of_commute M) where
  adj_100 s s' h := compatible_pair_of_ne hM ((exists_intermediate_field_with_indep_generators p).injective.ne h)
  place_outside s := by
    refine (finite_modification_translate_sum p (filtration_data_of_injective_cast K) (fun v => Mri_100.algebraic_independent_of_adjoin_eq_top (exists_branched_fibers_and_pullback M v)) (exists_intermediate_field_with_indep_generators p s) fun _ => -(1 / 2)).trans ?_
    rw [fiber_scalar_action_at_one p hM, Mri_100.shift_shift_1, Finset.sum_const, card_one_point_triple, exists_monic_annihilator_of_commute, mat_110]
    norm_num

omit [IsAlgClosed K] in
theorem filtration_steps_generated : Indep (Set.range ((weighted_linear_operator M).app Unit)) {U | ∃ s a, U = (exists_monic_annihilator_of_commute M s).step a} := by
  refine weighted_operator_range_independent hM ?_
  rintro f _ ⟨s, a, rfl⟩
  rw [exists_monic_annihilator_of_commute, filtration_step_eq_piecewise]
  split_ifs
  · exact fun _ _ => trivial
  · exact fiber_uniform_test_bounds f s
  · exact (GeneratedSublattice.bot (𝒰 := ∅) Unit).der_100 (by simp)

omit [IsAlgClosed K] in
theorem weighted_operator_generator_formula (s s' : OnePoint K) (x : BoundedLieFiltration M) :
    Mri_100.weighted_witt_matrix_condition (exists_monic_annihilator_of_commute M s) (exists_monic_annihilator_of_commute M s') (map_mem_cone_of_maps_generators (weighted_linear_operator M) eventually_bounded_ratio_subspace x) := fun a => by
  have meet : ∀ s, val (L := (energy_gap_le_perturbed_norm_sq M).Sub Unit) ((weighted_linear_operator M).app Unit (x.step a) ⊓ exists_branched_fibers_and_pullback M s) =
      val (L := (energy_gap_le_perturbed_norm_sq M).Sub Unit) ((weighted_linear_operator M).app Unit (x.step a)) / 2 := fun s => by
    have := independent_subspace_product (filtration_steps_generated hM) ⟨x.step a, rfl⟩ (T := exists_branched_fibers_and_pullback M s) ⟨s, 0, by simp [exists_monic_annihilator_of_commute, filtration_step_eq_piecewise]⟩
    rw [val_eq_ratio_multiplier, val_eq_ratio_multiplier, this, fiber_measure_eq_half hM]
    ring
  exact matrix_estimates_compatible (meet s) (meet s')
end Ari_102.PrimeLocalAnalysis.ModularMatrixActions
