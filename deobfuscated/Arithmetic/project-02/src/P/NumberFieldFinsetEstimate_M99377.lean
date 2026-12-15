module
public import P.LogResidueNormNonneg_M68802

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.valuation_criterion_reduction
open NumberField Module TopologicalSpace ProperIntegralVariety

theorem number_field_finset_estimate_2 (hW : finite_support_of_divisor_place_condition) (hU : local_number_field_condition) (hS : fiber_sum_absolute_value_condition)
    (h : finite_arithmetic_condition_2) : finite_arithmetic_family_condition := by
  intro k _ _ V K D A hK hD hA r ε hε
  obtain ⟨Z₀, h_le_8020, h_mem_588⟩ := h k V K A 1 (fun _ => D) hK hA (fun _ => hD) r ε hε
  obtain ⟨Z, int_109, h_arg_7786, analytic_continuity_21⟩ := exists_proper_closed_superset hU D Z₀ h_le_8020
  refine ⟨Z, int_109, fun S h_loc_24946 number_field_log_bound legendre_parameter h_loc_4966 h_le_8600 h_loc_10252 => ?_⟩
  obtain ⟨C₀, hC₀⟩ := h_mem_588 h_loc_24946 legendre_parameter (fun _ => number_field_log_bound) h_loc_4966 h_loc_10252 (fun _ => h_le_8600)
  obtain ⟨C, hC⟩ := hS k S
  refine ⟨C₀ + max C 0, fun F _ _ _ hF P hP => ?_⟩
  have h_loc_22298 : P.pt ∉ D.log_has_finite_support_of_finite_ne_one := fun hx => hP (analytic_continuity_21 hx)
  obtain ⟨T, hTS, hT⟩ := finsum_eq_sum_on_finset (hW k V D number_field_log_bound h_le_8600 F P h_loc_22298)
    (fun w : Place_1 F => ∃ v ∈ S, w.height_one_prime_extension_condition v)
  have key := hC₀ F hF P (fun hx => hP (h_arg_7786 hx)) T (fun _ => 0)
  beta_reduce at key
  rw [Finset.sum_coe_sort T (fun w => number_field_log_bound F P w - w.log_residue_norm), Finset.sum_sub_distrib, sub_div] at key
  have hN : (∑ w ∈ T, w.log_residue_norm) / finrank k F ≤ max C 0 := by
    rcases (Nat.cast_nonneg (finrank k F) : (0 : ℝ) ≤ _).eq_or_lt with h0 | h0
    · rw [← h0, div_zero]
      exact le_max_right _ _
    · rw [div_le_iff₀ h0]
      exact (hC F T hTS).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0.le)
  have h_exists_126 : number_field_log_bound.finite_place_height P S = (∑ w ∈ T, number_field_log_bound F P w) / finrank k F := by
    rw [local_model.finite_place_height, hT]
  rw [h_exists_126]
  linarith

end w_arith.MonotoneChainCompleteness.valuation_criterion_reduction
