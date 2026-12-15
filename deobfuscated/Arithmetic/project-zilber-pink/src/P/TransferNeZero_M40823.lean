module

public import P.ExistsUniformWitnesses_M41636
public import P.ProductTransferLeft_M99404
import P.HomogeneousGradientEstimate_M57247

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations
open FiniteEnumeration_1
set_option linter.unusedSectionVars false

variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (c : Moc_101 A) (n : ℕ)
  {δ h R : ℝ}

theorem transfer_cover_bound (hδ : 0 ≤ δ) (hh : 0 ≤ h) : (refine_local_transfer c n δ h).inv_product_pos_and_le_inv_mul_pow ≤ δ + h + c.inv_product_pos_and_le_inv_mul_pow := by
  have : 0 ≤ c.inv_product_pos_and_le_inv_mul_pow := Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun v => ?_) (by linarith)
  rcases v with (_ | _) | ⟨p, v⟩
  iterate 2 (simp [refine_local_transfer, norm_vertical_pair hh]; linarith)
  · have : ‖c.d v‖ ≤ c.inv_product_pos_and_le_inv_mul_pow := le_ciSup (f := fun v => ‖c.d v‖) (Finite.bddAbove_range _) v
    have := norm_sub_le (c.d v) !₂[0, δ]
    simp [refine_local_transfer, norm_vertical_pair hδ] at *; linarith

theorem transfer_ne_zero (hc : ∃ ω, c.T ω ≠ 0) {u : Moc_101 A} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (exi_114 s (refine_local_transfer c n δ h) u).T ≠ 0 :=
  sym_nonzero n 0 0 hc hu

private theorem pi_mul_log_le_seven_mul_log (hR : c.inv_product_pos_and_le_inv_mul_pow ≤ R) :
    Real.pi * R * Real.log (n + 1) ≤ 7 * R * Real.log (n + 1) := by
  have := (Real.iSup_nonneg fun _ => norm_nonneg _).trans hR
  have := Real.log_nonneg (x := n + 1) (by simp)
  gcongr
  linarith [Real.pi_le_four]

theorem transfer_linear_forms_bound (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (refine_local_transfer c n δ h).local_exponent_sum_sub_correction F ≤ h * Real.log (n + 1) + h * Real.log (Fintype.card A) +
      n * ((exi_114 (δ + h) (Moc_101.finite_family_of_curried_bounds A) c).is_analytic_over_of_involution_preserving F + (δ + h) * Real.log (Fintype.card A)) := by
  have hu : ∃ ω, ((Moc_101.finite_family_of_curried_bounds A).shift !₂[0, δ]).T ω ≠ 0 := exists_nonzero_transfer_value
  have h1 := FiniteVariableFamily.shift_preserves_linear_forms F (modular_coefficient 0 (refine_local_transfer c n δ h) _) (sym_nonzero n 0 0 hc exists_nonzero_transfer_value) !₂[0, δ]
  have h2 := symmetric_value_le_add_dist F n (δ + h) !₂[0, δ + h] hc hu !₂[0, δ]
  have h3 := symmetric_value_transfer_bound F n (δ + h) hc hu
  rw [transfer_shift_eq_sym] at h1
  rw [dist_eq_norm, show (!₂[0, δ + h] : double_block_equiv) - !₂[0, δ] = !₂[0, h] by
    ext i; fin_cases i <;> simp, norm_vertical_pair hh] at h2
  rw [show modular_coefficient (δ + h) (Moc_101.finite_family_of_curried_bounds A) ((Moc_101.finite_family_of_curried_bounds A).shift !₂[0, δ]) =
      (modular_coefficient h (Moc_101.finite_family_of_curried_bounds A) (Moc_101.finite_family_of_curried_bounds A)).shift !₂[0, δ] from etale_solution_congr_1 (modular_coefficient h _ _) (by
        funext v; rcases v with v | v <;> ext i <;> fin_cases i <;>
          simp [modular_coefficient, matrix_relation_of_modular_compatibility, Moc_101.finite_family_of_curried_bounds, Moc_101.shift, Sum.elim, add_comm]) rfl rfl,
    FiniteVariableFamily.shift_preserves_linear_forms F _ (modular_coefficient_ne_zero h exists_nonzero_transfer_value), constant_linear_forms_eq_log_card F hh, ← weight_add_log_eq_modular] at h3
  unfold Moc_101.local_exponent_sum_sub_correction
  linarith [weight_add_log_eq_modular F 0 (refine_local_transfer c n δ h) (Moc_101.finite_family_of_curried_bounds A)]

open Classical in
theorem weighted_coordinate_product_estimate (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.inv_product_pos_and_le_inv_mul_pow ≤ R) :
    (homogeneous_zero_of_linear_tests (δ + h) (fun _ : Unit => Moc_101.wei_100 fun _ : Fin (n + 1) => Moc_101.finite_family_of_curried_bounds A)
        (fun i : Fin (n + 1) => Moc_101.wei_100 fun p => if p = i then Moc_101.finite_family_of_curried_bounds A else c)
        fun _ _ => 1).is_analytic_over_of_involution_preserving F +
      (δ + h) * (n + 1) * Real.log (Fintype.card A) ≤
    (exi_114 δ (refine_local_transfer c n δ h) (Moc_101.finite_family_of_curried_bounds A)).is_analytic_over_of_involution_preserving F + δ * Real.log (Fintype.card A) +
      (δ + 7 * R) * Real.log (n + 1) := by
  have h2 := symmetric_value_le_add_dist F n (δ + h) !₂[0, δ] hc exists_nonzero_transfer_value 0
  rw [dist_zero_right, norm_vertical_pair hδ] at h2
  rw [weight_add_log_eq_modular, modular_coefficient_refine]
  linarith [symmetric_linear_forms_log_bound F n (δ + h) hc hR, pi_mul_log_le_seven_mul_log c n hR]

theorem refined_trace_entropy_bound (hδ : 0 < δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.inv_product_pos_and_le_inv_mul_pow ≤ R) :
    (exi_114 δ (refine_local_transfer c n δ h) (c.eval_weighted_homogeneous_scale (h / (δ + h)))).is_analytic_over_of_involution_preserving F + δ * Real.log (Fintype.card A) ≤
      h / (δ + h) *
          ((n + 1) * ((exi_114 (δ + h) (Moc_101.finite_family_of_curried_bounds A) c).is_analytic_over_of_involution_preserving F + (δ + h) * Real.log (Fintype.card A)) +
            7 * R * Real.log (n + 1)) +
      δ / (δ + h) *
          (n * ((exi_114 (δ + h) (Moc_101.finite_family_of_curried_bounds A) c).is_analytic_over_of_involution_preserving F + (δ + h) * Real.log (Fintype.card A)) +
            ((exi_114 (δ + h) (Moc_101.finite_family_of_curried_bounds A) (c.eval_weighted_homogeneous_scale 0)).is_analytic_over_of_involution_preserving F +
              (δ + h) * Real.log (Fintype.card A))) := by
  have hl : δ + h ≠ 0 := by linarith
  have hs : 0 ≤ h / (δ + h) := by positivity
  have ht : 0 ≤ δ / (δ + h) := by positivity
  have h2 := symmetric_trace_convex_bound F n (δ + h) hc hs ht (by field_simp <;> ring)
  rw [show δ / (δ + h) * (δ + h) = δ by field_simp] at h2
  simp only [weight_add_log_eq_modular, modular_coefficient_refine]
  linarith [mul_le_mul_of_nonneg_left (pi_mul_log_le_seven_mul_log c n hR) hs,
    mul_le_mul_of_nonneg_left (symmetric_trace_log_bound F n (δ + h) hc hR) hs,
    mul_le_mul_of_nonneg_left (symmetric_value_transfer_bound F n (δ + h) hc (u := c.eval_weighted_homogeneous_scale 0) hc) ht]

end Ari_102.FiniteConfigurations
