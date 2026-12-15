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

variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (c : Moc_101 A) (n : ℕ) {δ h R : ℝ}

theorem transfer_cover_bound (hδ : 0 ≤ δ) (hh : 0 ≤ h) : (refine_local_transfer c n δ h).inv_product_pos_and_le_inv_mul_pow ≤ δ + h + c.inv_product_pos_and_le_inv_mul_pow := by
  have h0 := c.valuation_cover_nonneg
  refine Real.iSup_le ?_ (by positivity)
  rintro ((_ | _) | p)
  · exact norm_zero.trans_le (by positivity)
  · exact (norm_vertical_pair hh).trans_le (by linarith)
  · refine (norm_sub_le (c.d p.2) !₂[0, δ]).trans ?_
    linarith [c.norm_component_le_bound p.2, norm_vertical_pair hδ]

theorem transfer_ne_zero (hc : ∃ ω, c.T ω ≠ 0) {u : Moc_101 A} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (exi_114 s (refine_local_transfer c n δ h) u).T ≠ 0 := sym_nonzero n 0 0 hc hu

private theorem pi_mul_log_le_seven_mul_log (hR : c.inv_product_pos_and_le_inv_mul_pow ≤ R) : Real.pi * R * Real.log (n + 1) ≤ 7 * R * Real.log (n + 1) :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.pi_le_four.trans (by norm_num)) (c.valuation_cover_nonneg.trans hR))
    (Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg))

theorem transfer_linear_forms_bound (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (refine_local_transfer c n δ h).local_exponent_sum_sub_correction F ≤ h * Real.log (n + 1) + h * Real.log (Fintype.card A) +
      n * ((exi_114 (δ + h) (Moc_101.finite_family_of_curried_bounds A) c).is_analytic_over_of_involution_preserving F + (δ + h) * Real.log (Fintype.card A)) := by
  have _ := hδ
  have hu : ∃ ω, ((Moc_101.finite_family_of_curried_bounds A).shift !₂[0, δ]).T ω ≠ 0 := exists_nonzero_transfer_value
  have hd : dist (!₂[0, δ + h] : double_block_equiv) !₂[0, δ] = h := by
    rw [dist_eq_norm, ← second_block_add, add_sub_cancel_left, norm_vertical_pair hh]
  have h_loc_15613 : modular_coefficient (δ + h) (Moc_101.finite_family_of_curried_bounds A) ((Moc_101.finite_family_of_curried_bounds A).shift !₂[0, δ]) =
      (modular_coefficient h (Moc_101.finite_family_of_curried_bounds A) (Moc_101.finite_family_of_curried_bounds A)).shift !₂[0, δ] := by
    refine etale_solution_congr_1 (modular_coefficient h (Moc_101.finite_family_of_curried_bounds A) (Moc_101.finite_family_of_curried_bounds A)) (funext ?_) rfl rfl
    rintro (v | v)
    · change (0 : double_block_equiv) + !₂[0, δ + h] = 0 + !₂[0, h] + !₂[0, δ]
      rw [add_assoc, second_block_add, add_comm h]
    · rfl
  have h₀ := weight_add_log_eq_modular F 0 (refine_local_transfer c n δ h) (Moc_101.finite_family_of_curried_bounds A)
  have h₁ := symmetric_value_le_add_dist F n (δ + h) !₂[0, δ + h] hc hu !₂[0, δ]
  have h₂ := symmetric_value_transfer_bound F n (δ + h) hc hu
  have eva_108 : (modular_coefficient 0 (refine_local_transfer c n δ h) (Moc_101.finite_family_of_curried_bounds A)).T ≠ 0 := sym_nonzero n 0 0 hc exists_nonzero_transfer_value
  rw [← transfer_shift_eq_sym, FiniteVariableFamily.shift_preserves_linear_forms F _ eva_108, hd] at h₁
  rw [h_loc_15613, FiniteVariableFamily.shift_preserves_linear_forms F _ (modular_coefficient_ne_zero h exists_nonzero_transfer_value), constant_linear_forms_eq_log_card F hh] at h₂
  rw [weight_add_log_eq_modular, Moc_101.local_exponent_sum_sub_correction]
  linarith

open Classical in
theorem weighted_coordinate_product_estimate (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.inv_product_pos_and_le_inv_mul_pow ≤ R) :
    (homogeneous_zero_of_linear_tests (δ + h) (fun _ : Unit => Moc_101.wei_100 fun _ : Fin (n + 1) => Moc_101.finite_family_of_curried_bounds A)
        (fun i : Fin (n + 1) => Moc_101.wei_100 fun p => if p = i then Moc_101.finite_family_of_curried_bounds A else c) fun _ _ => 1).is_analytic_over_of_involution_preserving F +
      (δ + h) * (n + 1) * Real.log (Fintype.card A) ≤
    (exi_114 δ (refine_local_transfer c n δ h) (Moc_101.finite_family_of_curried_bounds A)).is_analytic_over_of_involution_preserving F + δ * Real.log (Fintype.card A) +
      (δ + 7 * R) * Real.log (n + 1) := by
  have _ := hh
  have h₁ := symmetric_linear_forms_log_bound F n (δ + h) hc hR
  have h₂ := symmetric_value_le_add_dist F n (δ + h) !₂[0, δ] hc exists_nonzero_transfer_value 0
  rw [dist_zero_right, norm_vertical_pair hδ] at h₂
  rw [weight_add_log_eq_modular, modular_coefficient_refine]
  refine h₁.trans ?_
  linarith [pi_mul_log_le_seven_mul_log c n hR]

theorem refined_trace_entropy_bound (hδ : 0 < δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.inv_product_pos_and_le_inv_mul_pow ≤ R) :
    (exi_114 δ (refine_local_transfer c n δ h) (c.eval_weighted_homogeneous_scale (h / (δ + h)))).is_analytic_over_of_involution_preserving F + δ * Real.log (Fintype.card A) ≤
      h / (δ + h) * ((n + 1) * ((exi_114 (δ + h) (Moc_101.finite_family_of_curried_bounds A) c).is_analytic_over_of_involution_preserving F + (δ + h) * Real.log (Fintype.card A)) +
        7 * R * Real.log (n + 1)) +
      δ / (δ + h) * (n * ((exi_114 (δ + h) (Moc_101.finite_family_of_curried_bounds A) c).is_analytic_over_of_involution_preserving F + (δ + h) * Real.log (Fintype.card A)) +
        ((exi_114 (δ + h) (Moc_101.finite_family_of_curried_bounds A) (c.eval_weighted_homogeneous_scale 0)).is_analytic_over_of_involution_preserving F + (δ + h) * Real.log (Fintype.card A))) := by
  have hl : 0 < δ + h := add_pos_of_pos_of_nonneg hδ hh
  have hs : 0 ≤ h / (δ + h) := div_nonneg hh hl.le
  have ht : 0 ≤ δ / (δ + h) := div_nonneg hδ.le hl.le
  have h₁ := symmetric_trace_convex_bound F n (δ + h) hc hs ht (by rw [← add_div, add_comm h, div_self hl.ne'])
  have hA := (symmetric_trace_log_bound F n (δ + h) hc hR).trans (add_le_add_right (pi_mul_log_le_seven_mul_log c n hR) _)
  have hB := (symmetric_value_transfer_bound F n (δ + h) (u := c.eval_weighted_homogeneous_scale 0) hc hc).trans_eq (add_comm ..)
  rw [div_mul_cancel₀ _ hl.ne'] at h₁
  rw [weight_add_log_eq_modular, weight_add_log_eq_modular, weight_add_log_eq_modular, modular_coefficient_refine]
  exact h₁.trans (add_le_add (mul_le_mul_of_nonneg_left hA hs) (mul_le_mul_of_nonneg_left hB ht))

end Ari_102.FiniteConfigurations
