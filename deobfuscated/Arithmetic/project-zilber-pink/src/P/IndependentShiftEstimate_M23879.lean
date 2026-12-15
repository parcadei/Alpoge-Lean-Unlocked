module
public import P.EventuallyNormSubFderivLeSecondVariabl_M23836
public import P.ObservableRelationPrimePowerZeroOne_M72875
public import P.EventFunctionalMono_M01722

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

theorem independent_shift_estimate {q : ℕ} [NeZero q] {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) {Δ : Type} {Z : characteristic_locus → Δ}
    (hXZ : Indep X Z) (infinite_place_bounds_1 : Δ → ℤ) {b : ℝ} (hκ : ∀ c, |(infinite_place_bounds_1 c : ℝ)| ≤ b) (m : ℕ) [NeZero m] :
    ∃ E : characteristic_locus → ZMod m, siegel_uniformization_1 E ∧ Indep E Z ∧ thi_100 (fun ω => E ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound X) ω) ≤ (m : ℝ) / q ∧
      thi_100 (fun ω => E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod m) ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X (infinite_place_bounds_1 ∘ Z))) ω) ≤ (m : ℝ) / q + b / q := by
  obtain ⟨E₀, h_loc_16118⟩ := exists_prime_power_coordinate_pair (m := m) hX
  obtain ⟨E, h_loc_22855, h_loc_24041, h_arg_6789⟩ := ModularMeasure_3.exists_independent_uniform_coupling (V := derivation_residue_set m (exists_uniform_adjoint_residual_bound X)) hXZ
    (fun ω ω' h => by simp only [derivation_residue_set, exists_uniform_adjoint_residual_bound, h]) h_loc_16118.eventually_norm_sub_fderiv_le_second_variable
  have h_subset_72 : Indep E Z := ResidueSums.indep_of_observable_left (Y := E) h_loc_24041 (fun ω ω' h => congrArg Prod.fst h)
  have hE : thi_100 (fun ω => E ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound X) ω) ≤ (m : ℝ) / q := le_trans h_arg_6789 h_loc_16118.2
  refine ⟨E, h_loc_22855, h_subset_72, hE, ?_⟩
  have hw := Ari_102.PrimeLocalAnalysis.measure_lift_add_error_le hX (ResidueSums.indep_of_observable_relation (Y := infinite_place_bounds_1 ∘ Z) hXZ (fun ω ω' h => by simp only [Function.comp_apply, h]))
    (fun ω => hκ (Z ω))
  refine le_trans (ResidueSums.measure_le_add_of_cover (B := fun ω => E ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound X) ω)
    (C := fun ω => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X (infinite_place_bounds_1 ∘ Z)) ω ≠ exists_uniform_adjoint_residual_bound X ω + (infinite_place_bounds_1 ∘ Z) ω) ?_) (add_le_add hE hw)
  intro ω hB hC hA
  apply hA
  push_neg at hB hC
  simp only [derivation_residue_set] at hB ⊢
  rw [hB, hC, Int.cast_add, Function.comp_apply]

theorem uniformization_nonzero_frame {q q' : ℕ} [NeZero q] [NeZero q'] {X : characteristic_locus → ZMod q} {Y' : characteristic_locus → ZMod q'}
    (hXY : siegel_uniformization_1 (exi_114 X Y')) (m : ℕ) [NeZero m] :
    ∃ E h_arg_9144 : characteristic_locus → ZMod m, siegel_uniformization_1 (exi_114 E h_arg_9144) ∧ thi_100 (fun ω => E ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound X) ω) ≤ (m : ℝ) / q ∧
      thi_100 (fun ω => h_arg_9144 ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound Y') ω) ≤ (m : ℝ) / q' ∧
      thi_100 (fun ω => E ω + h_arg_9144 ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound Y'))) ω) ≤ (m : ℝ) / q + (m : ℝ) / q' + (q' : ℝ) / q := by
  obtain ⟨hX, hY, h_arg_29⟩ := uniform_pair_iff.1 hXY
  obtain ⟨F₀, hF₀⟩ := exists_prime_power_coordinate_pair (m := m) hY
  obtain ⟨h_arg_9144, h_arg_7935, h_arg_4305, h_arg_5476⟩ := ModularMeasure_3.exists_independent_uniform_coupling (V := derivation_residue_set m (exists_uniform_adjoint_residual_bound Y')) h_arg_29.symm
    (fun ω ω' h => by simp only [derivation_residue_set, exists_uniform_adjoint_residual_bound, h]) hF₀.eventually_norm_sub_fderiv_le_second_variable
  obtain ⟨E₀, h_loc_16118⟩ := exists_prime_power_coordinate_pair (m := m) hX
  obtain ⟨E, h_loc_22855, h_loc_24041, h_arg_6789⟩ := ModularMeasure_3.exists_independent_uniform_coupling (V := derivation_residue_set m (exists_uniform_adjoint_residual_bound X)) h_arg_4305.symm
    (fun ω ω' h => by simp only [derivation_residue_set, exists_uniform_adjoint_residual_bound, h]) h_loc_16118.eventually_norm_sub_fderiv_le_second_variable
  have hind : Indep E h_arg_9144 :=
    ResidueSums.indep_of_observable_relation (Y := h_arg_9144) (ResidueSums.indep_of_observable_left (Y := E) h_loc_24041 (fun ω ω' h => congrArg Prod.fst h))
      (fun ω ω' h => congrArg Prod.fst h)
  have hE : thi_100 (fun ω => E ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound X) ω) ≤ (m : ℝ) / q := le_trans h_arg_6789 h_loc_16118.2
  have h_loc_17103 : thi_100 (fun ω => h_arg_9144 ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound Y') ω) ≤ (m : ℝ) / q' := le_trans h_arg_5476 hF₀.2
  refine ⟨E, h_arg_9144, uniform_pair_iff.2 ⟨h_loc_22855, h_arg_7935, hind⟩, hE, h_loc_17103, ?_⟩
  have hw := Ari_102.PrimeLocalAnalysis.measure_lift_add_error_le hX (ResidueSums.indep_of_observable_relation (Y := exists_uniform_adjoint_residual_bound Y') h_arg_29 (fun ω ω' h => by simp only [exists_uniform_adjoint_residual_bound, h]))
    (fun ω => by rw [abs_of_nonneg (ModularMeasure_3.residual_bound_nonneg Y' ω)]; exact ModularMeasure_3.residual_bound_le_modulus Y' ω)
  have h2 : thi_100 (fun ω => h_arg_9144 ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound Y') ω ∨ exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound Y')) ω ≠ exists_uniform_adjoint_residual_bound X ω + exists_uniform_adjoint_residual_bound Y' ω) ≤
      (m : ℝ) / q' + (q' : ℝ) / q :=
    le_trans (ResidueSums.measure_le_add_of_cover (fun ω h1 h2 h => h.elim h1 h2)) (add_le_add h_loc_17103 hw)
  refine le_trans (ResidueSums.measure_le_add_of_cover (B := fun ω => E ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound X) ω)
    (C := fun ω => h_arg_9144 ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound Y') ω ∨ exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound Y')) ω ≠ exists_uniform_adjoint_residual_bound X ω + exists_uniform_adjoint_residual_bound Y' ω) ?_) ?_
  · intro ω hB hC hA
    apply hA
    push_neg at hB hC
    simp only [derivation_residue_set] at hB hC ⊢
    rw [hB, hC.1, hC.2, Int.cast_add]
  · linarith

end com_125
