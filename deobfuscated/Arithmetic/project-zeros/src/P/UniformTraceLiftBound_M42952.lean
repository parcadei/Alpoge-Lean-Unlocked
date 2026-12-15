module

public import P.FlatUltrafilterModel_M04735
public import P.ResidueSizeLt_M18355

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

theorem uniform_trace_lift_bound {q D Ω P : ℕ} [NeZero q] [NeZero D] (hP : 1 ≤ P) (h_mem_2487 : 1 ≤ Ω) {X'' : characteristic_locus → ZMod q}
    {Y₀ : characteristic_locus → ZMod D} (hU : siegel_uniformization_1 (exi_114 X'' Y₀)) :
    let X : characteristic_locus → ZMod q := fun ω => X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)
    let τ₀ : ℝ := 10 * ((P : ℝ) * D / q + (Ω : ℝ) / D + (P : ℝ) / Ω)
    ∃ (C : characteristic_locus → ℕ) (Y' : characteristic_locus → ZMod D), observable_relation C (exi_114 X'' Y₀) ∧ Indep C X'' ∧ observable_relation Y' (exi_114 X Y₀) ∧
      observable_relation Y₀ (exi_114 X Y') ∧ siegel_uniformization_1 (exi_114 X Y') ∧
      ∃ (f : ZMod q × ℕ → ZMod P × ℕ × ZMod D) (g : ZMod P × ℕ × ZMod D → ZMod q × ℕ),
        thi_100 (fun ω => f (X'' ω, C ω) ≠ (((X ω).val : ZMod P), (X ω).val / Ω, Y' ω)) ≤ τ₀ ∧
        thi_100 (fun ω => g (((X ω).val : ZMod P), (X ω).val / Ω, Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀ := by
  intro X τ₀
  have hPp : 0 < P := hP
  have h_lt_1045 : 0 < Ω := h_mem_2487
  refine ⟨fun ω => ModularIntegration.one_le_valuation_of_integral_ratios P Ω (X'' ω) (Y₀ ω), fun ω => ModularIntegration.residue_shift_1 P Ω (X'' ω) (Y₀ ω),
    ?_, ?_, ?_, ?_, ?_, ModularIntegration.exists_local_pairing_coordinates P Ω, ModularIntegration.derivative_of_vanishing_curve P Ω, ?_, ?_⟩
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show ModularIntegration.one_le_valuation_of_integral_ratios P Ω (X'' ω) (Y₀ ω) = ModularIntegration.one_le_valuation_of_integral_ratios P Ω (X'' ω') (Y₀ ω')
    rw [h1, h2]
  · have double_block_equiv_1 : siegel_uniformization_1 (exi_114 X'' fun ω => ModularIntegration.residue_shift P Ω (X'' ω) (Y₀ ω)) :=
      hU.comp (uniform_fibers_of_equiv (ModularIntegration.residue_pair_equiv_3 P Ω))
    obtain ⟨-, -, hind⟩ := uniform_pair_iff.1 double_block_equiv_1
    refine hind.symm.mono ?_ (FiniteMeasureModels.random_variable_relation_refl X'')
    intro ω ω' h
    have h' : ModularIntegration.residue_shift P Ω (X'' ω) (Y₀ ω) = ModularIntegration.residue_shift P Ω (X'' ω') (Y₀ ω') := h
    show ModularIntegration.one_le_valuation_of_integral_ratios P Ω (X'' ω) (Y₀ ω) = ModularIntegration.one_le_valuation_of_integral_ratios P Ω (X'' ω') (Y₀ ω')
    unfold ModularIntegration.one_le_valuation_of_integral_ratios
    rw [h']
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h_loc_21736 : ModularIntegration.combine_residues P (X'' ω) (Y₀ ω) = ModularIntegration.combine_residues P (X'' ω') (Y₀ ω') := h1
    show ModularIntegration.residue_shift_1 P Ω (X'' ω) (Y₀ ω) = ModularIntegration.residue_shift_1 P Ω (X'' ω') (Y₀ ω')
    unfold ModularIntegration.residue_shift_1
    rw [h_loc_21736, h2]
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h_loc_21736 : ModularIntegration.combine_residues P (X'' ω) (Y₀ ω) = ModularIntegration.combine_residues P (X'' ω') (Y₀ ω') := h1
    have h2' : ModularIntegration.residue_shift_1 P Ω (X'' ω) (Y₀ ω) = ModularIntegration.residue_shift_1 P Ω (X'' ω') (Y₀ ω') := h2
    unfold ModularIntegration.residue_shift_1 at h2'
    rw [h_loc_21736] at h2'
    exact add_right_cancel h2'
  · exact (hU.comp (uniform_fibers_of_equiv (ModularIntegration.residue_pair_sub_mul_equiv P))).comp (uniform_fibers_of_equiv (ModularIntegration.residue_pair_add_size_equiv P Ω))
  · refine le_trans (ModularIntegration.frame_matrix_mul_apply_mono_1 ?_) (ModularIntegration.prime_power_failure_probability_le P Ω hP h_mem_2487 hU)
    intro ω hω hg
    exact hω (ModularIntegration.combine_residues_decomposition P Ω hPp h_lt_1045 hg).1
  · refine le_trans (ModularIntegration.frame_matrix_mul_apply_mono_1 ?_) (ModularIntegration.prime_power_failure_probability_le P Ω hP h_mem_2487 hU)
    intro ω hω hg
    exact hω (ModularIntegration.combine_residues_decomposition P Ω hPp h_lt_1045 hg).2

end com_125
