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
theorem one_point_map_zero : exists_intermediate_field_with_indep_generators (K := K) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : K) := by
  rw [residue_fixed_representative, map_zero]
omit [CharP K p] [IsAlgClosed K] in
theorem exists_polynomial_multiplier_of_growth : exists_intermediate_field_with_indep_generators (K := K) p ((1 : ZMod p) : OnePoint (ZMod p)) = (1 : K) := by
  rw [residue_fixed_representative, map_one]
omit [CharP K p] [IsAlgClosed K] in
theorem representative_infty : exists_intermediate_field_with_indep_generators (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
abbrev filtration_data_of_injective_cast (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), .infty}

omit [CharP K p] [IsAlgClosed K] in
theorem marked_fiber_embedding_map : filtration_data_of_injective_cast K = (filtration_data_of_injective_cast (ZMod p)).map (exists_intermediate_field_with_indep_generators p) := by
  classical
  ext v
  simp [filtration_data_of_injective_cast, one_point_map_zero, exists_polynomial_multiplier_of_growth, representative_infty]

theorem card_one_point_triple (K : Type) [Field K] : (filtration_data_of_injective_cast K).card = 3 := by
  classical
  exact Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩

theorem rescaled_lattice_map {L : OnePoint K → BoundedLieFiltration M} (hL : CompatibleProjectiveFiltrations p L) (i : ℕ) :
    CompatibleProjectiveFiltrations p fun s => ((p : ℝ≥0) ^ i)⁻¹ • L s := by
  have hp : ((p : ℝ≥0) ^ i) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ⟨fun s s' h => (hL.adj_100 s s' h).smul _, fun s => ?_⟩
  have h := rectification_map p (fun v => ((p : ℝ≥0) ^ i)⁻¹ • L v) (exists_intermediate_field_with_indep_generators p s) (filtration_data_of_injective_cast (ZMod p)) i
  simp only [smul_smul, mul_inv_cancel₀ hp, one_smul, (specialization_independent p i s).1, ← marked_fiber_embedding_map] at h
  rw [← hL.place_outside s, h, smul_smul, inv_mul_cancel₀ hp, one_smul]

omit [Algebra (ZMod p) K] in
theorem filtration_step_one_eq_top {Λ : OnePoint K → M.Sub Unit} (h : Λ (0 : K) ⊔ Λ .infty = ⊤) (s : OnePoint K) :
    (finite_point_modification p (filtration_data_of_injective_cast K) (fun v => Mri_100.algebraic_independent_of_adjoin_eq_top (Λ v)) s).step 1 = ⊤ := by
  classical
  let Λ' v := if v = ((1 : K) : OnePoint K) then ⊥ else Λ v
  have h0 : ((0 : K) : OnePoint K) ≠ ((1 : K) : OnePoint K) := by simp
  have h1 : ((1 : K) : OnePoint K) ≠ .infty := by simp
  have h_loc_20888 : Λ' (0 : K) = Λ (0 : K) ∧ Λ' .infty = Λ .infty :=
      ⟨by simp [Λ', h0], by simp [Λ', h1.symm]⟩
  have hle := finite_point_step_mono p (filtration_data_of_injective_cast K) (fun v => Mri_100.algebraic_independent_of_adjoin_eq_top (Λ' v)) (fun v => Mri_100.algebraic_independent_of_adjoin_eq_top (Λ v)) s
      (fun v _ a => by
    by_cases wed_100 : v = ((1 : K) : OnePoint K) <;> simp only [Λ', wed_100, ↓reduceIte, Mri_100.single_step_apply] <;>
      split_ifs <;> simp) 1
  rw [finite_point_modification_stable p _ s (N := {((0 : K) : OnePoint K), .infty})
      (by simp [filtration_data_of_injective_cast, Finset.insert_subset_iff])
    (fun v wed_100 hv' =>
        by simp_all [filtration_data_of_injective_cast, Λ', Mri_100.residual_bot]), finite_modification_pair p _ s (by simp), Mri_100.sum_step_eq_finset_sup] at hle
  refine eq_top_iff.2 (le_trans (le_iInf₂ fun c hc => ?_) hle)
  rw [← h, ← h_loc_20888.1, ← h_loc_20888.2]
  have hc1 : c ≤ 1 := le_of_lt hc
  refine sup_le (le_trans ?_ (le_iSup _ 1)) (le_trans ?_ (le_iSup _ (c - 1)))
  · norm_num [Mri_100.single_step_apply, hc1]
  · norm_num [Mri_100.single_step_apply, hc1]

variable (hM : M.paired_integrals_eq_diagonal = 1)
include hM

omit [Algebra (ZMod p) K] in
theorem fiber_scalar_action_at_one (s : OnePoint K) :
    finite_point_modification p (filtration_data_of_injective_cast K) (fun v => Mri_100.algebraic_independent_of_adjoin_eq_top (exists_branched_fibers_and_pullback M v)) s = (Mri_100.algebraic_independent_of_adjoin_eq_top (exists_branched_fibers_and_pullback M s)).represents_ultralimit_scalar_action 1 := by
  have h0 : ((0 : K) : OnePoint K) ≠ .infty := by simp
  have top : exists_branched_fibers_and_pullback M (0 : K) ⊔ exists_branched_fibers_and_pullback M .infty = ⊤ := CompleteValuedLattice.eq_top_of_le_val (le_of_eq (by
    have := Con_101.sym_101 (exists_branched_fibers_and_pullback M (0 : K)) (exists_branched_fibers_and_pullback M .infty)
    rw [distinct_fibers_inf_eq_bot h0, CompleteValuedLattice.val_bot, add_zero] at this
    rw [this]
    change (energy_gap_le_perturbed_norm_sq M).paired_integrals_eq_diagonal = eta_100 (exists_branched_fibers_and_pullback M _) + eta_100 (exists_branched_fibers_and_pullback M _)
    rw [energy_gap_preserves_normalization hM, fiber_measure_eq_half hM, fiber_measure_eq_half hM]
    norm_num))
  refine (Mri_100.eq_of_step_and_mass_bounds (fun a => ?_) (le_of_eq ?_)).symm
  · rw [Mri_100.shift_step, Mri_100.single_step_apply]
    split_ifs with h1 h2
    · rw [← filtration_step_one_eq_top p top s]
      exact (finite_point_modification p _ _ s).anti (by linarith : a ≤ 1)
    · have := lattice_filtration_compatibility p (filtration_data_of_injective_cast K) (exists_branched_fibers_and_pullback M) (X := binary_measure_subspace M) (fun v _ => le_rfl) s
      rw [card_one_point_triple] at this
      exact le_trans this ((finite_point_modification p _ _ s).anti (by norm_num; linarith))
    · exact bot_le
  · rw [projection_finite_modification, Mri_100.first_moment_translate, Mri_100.residual_total_eq_val, Finset.sum_congr rfl fun v _ => Mri_100.residual_total_eq_val _]
    change ∑ v ∈ filtration_data_of_injective_cast K, eta_100 (exists_branched_fibers_and_pullback M v) = eta_100 (exists_branched_fibers_and_pullback M s) + 1 * (energy_gap_le_perturbed_norm_sq M).paired_integrals_eq_diagonal
    simp [fiber_measure_eq_half hM, energy_gap_preserves_normalization hM]
    norm_num

omit hM in
def exists_monic_annihilator_of_commute (M : Fin_101.{0} K) (s : OnePoint K) : BoundedLieFiltration (energy_gap_le_perturbed_norm_sq M) := mat_110 (exists_branched_fibers_and_pullback M s)

omit [IsAlgClosed K] in
theorem compatible_pair_of_ne {s s' : OnePoint K} (h : s ≠ s') : Mri_100.compatible_ring_filtrations (exists_monic_annihilator_of_commute M s) (exists_monic_annihilator_of_commute M s') :=
  matrix_estimates_form_compatible_pair (L := PeriodPairCorrespondence (energy_gap_le_perturbed_norm_sq M)) (energy_gap_preserves_normalization hM) (fiber_measure_eq_half hM s) (fiber_measure_eq_half hM s') (distinct_fibers_inf_eq_bot h)

theorem annihilator_submodule_map : CompatibleProjectiveFiltrations p (exists_monic_annihilator_of_commute M) := by
  refine ⟨fun s s' h => compatible_pair_of_ne hM ((exists_intermediate_field_with_indep_generators p).injective.ne h), fun s => ?_⟩
  change finite_point_modification p (filtration_data_of_injective_cast K) (fun v => (Mri_100.algebraic_independent_of_adjoin_eq_top (exists_branched_fibers_and_pullback M v)).represents_ultralimit_scalar_action (-(1 / 2))) _ = _
  rw [finite_modification_translate_sum, fiber_scalar_action_at_one p hM, Mri_100.shift_shift_1, Finset.sum_const, card_one_point_triple]
  simp only [exists_monic_annihilator_of_commute, mat_110]
  norm_num

omit [IsAlgClosed K] in
theorem filtration_steps_generated : Indep (Set.range ((weighted_linear_operator M).app Unit)) {U | ∃ s a, U = (exists_monic_annihilator_of_commute M s).step a} := by
  refine weighted_operator_range_independent hM fun f U hU => ?_
  obtain ⟨s, a, rfl⟩ := hU
  rw [exists_monic_annihilator_of_commute, filtration_step_eq_piecewise]
  split_ifs
  · exact fun x _ => by simp
  · exact fiber_uniform_test_bounds f s
  · exact fun x hx => by simp_all; exact funext fun _ => map_zero _

omit [IsAlgClosed K] in
theorem weighted_operator_generator_formula (s s' : OnePoint K) (x : BoundedLieFiltration M) :
    Mri_100.weighted_witt_matrix_condition (exists_monic_annihilator_of_commute M s) (exists_monic_annihilator_of_commute M s') (map_mem_cone_of_maps_generators (weighted_linear_operator M) eventually_bounded_ratio_subspace x) := fun a => by
  have h t : val ((weighted_linear_operator M).app Unit (x.step a) ⊓ exists_branched_fibers_and_pullback M t) =
      val ((weighted_linear_operator M).app Unit (x.step a)) / 2 := by
    have := independent_subspace_product (S := (weighted_linear_operator M).app Unit (x.step a)) (T := exists_branched_fibers_and_pullback M t) (filtration_steps_generated hM)
      ⟨_, rfl⟩ ⟨t, 1 / 2, by rw [exists_monic_annihilator_of_commute, filtration_step_eq_piecewise]; norm_num⟩
    rw [fiber_measure_eq_half hM] at this
    change eta_100 _ = eta_100 _ / 2
    rw [this]
    ring
  exact matrix_estimates_compatible (h s) (h s')
end Ari_102.PrimeLocalAnalysis.ModularMatrixActions
