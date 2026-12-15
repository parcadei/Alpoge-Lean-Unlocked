import P.RadicalModuleHypotheses_M20782
import P.FieldRangeLeOfRatiosGenerate_M07859

set_option autoImplicit false

open TensorProduct

namespace ProjectiveVarieties_1

theorem analytic_metric_of_regular_derivation : SmoothHypersurfaces_1.RegularDerivation → analytic_curve_with_prescribed_derivation := by
  intro hF p k A _ _ _ _ _ δ φ v
  obtain ⟨t, ht⟩ := coefficientNorm_1.exists_finite_bihomogeneous_relations k A
  obtain ⟨c, B, hB, h⟩ := hF ℂ (ℂ ⊗[k] A) t (fun z => (z : ℂ ⊗[k] A)) (∑ i, v i • coefficientNorm_1.eval_eq_zero_of_aeval_eq_zero_of_indep (δ i))
    (by convert ht using 2; ext z; simp)
  set R : ℝ := 1 + ∑ i : t, ‖coefficientNorm_1.field_range_le_of_ratios_generate φ (i : ℂ ⊗[k] A)‖ with h_loc_18331
  have hs0 : 0 ≤ ∑ i : t, ‖coefficientNorm_1.field_range_le_of_ratios_generate φ (i : ℂ ⊗[k] A)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hR : 1 ≤ R := le_add_of_nonneg_right hs0
  have hy : ∀ i : t, ‖coefficientNorm_1.field_range_le_of_ratios_generate φ (i : ℂ ⊗[k] A)‖ ≤ R := fun i =>
    le_add_of_nonneg_of_le zero_le_one
      (Finset.single_le_sum (f := fun j : t => ‖coefficientNorm_1.field_range_le_of_ratios_generate φ (j : ℂ ⊗[k] A)‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ i))
  obtain ⟨Φ', h0, hs⟩ := h (coefficientNorm_1.field_range_le_of_ratios_generate φ) R hR hy
  have hr : 0 < (B * R ^ c)⁻¹ := inv_pos.mpr (mul_pos hB (pow_pos (by linarith) c))
  refine ⟨(B * R ^ c)⁻¹, fun y => ((Φ' (y 0)).restrictScalars k).comp Algebra.TensorProduct.includeRight,
    hr, ?_, ?_⟩
  · ext x
    simp [h0, coefficientNorm_1.scalar_extension_apply_tmul]
  · intro x
    have hg : ∀ s ∈ Metric.ball (0 : ℂ) (B * R ^ c)⁻¹,
        HasDerivAt (fun t => Φ' t (1 ⊗ₜ x)) (Φ' s ((∑ i, v i • coefficientNorm_1.eval_eq_zero_of_aeval_eq_zero_of_indep (δ i)) (1 ⊗ₜ x))) s :=
      fun s hs' => (hs s hs').1 _
    obtain ⟨ha, hd⟩ := coefficientNorm_1.scaled_ball_mean_le_integral hg hr
    refine ⟨ha, hd.trans ?_⟩
    rw [h0]
    exact coefficientNorm_1.eval_sum_base_change_derivations δ v φ x

end ProjectiveVarieties_1
