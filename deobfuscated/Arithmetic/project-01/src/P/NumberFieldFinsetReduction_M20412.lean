module
public import P.NumberFieldValuationHypothesis_M79652

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.valuation_criterion_reduction
open NumberField Module TopologicalSpace ProperIntegralVariety

theorem number_field_finset_reduction (h : finite_number_field_condition_8) : number_field_finite_set_condition_2 := by
  intro k _ _ V K D A hK hD hA ε hε
  obtain ⟨Z, int_109, H⟩ := h k V K A 1 (fun _ => D) hK hA (fun _ => hD) ε hε
  refine ⟨Z, int_109, fun F _ _ _ S h_loc_24946 number_field_log_bound legendre_parameter hK' hD' hA' => ?_⟩
  obtain ⟨C, hC⟩ := H h_loc_24946 legendre_parameter (fun _ => number_field_log_bound) hK' hA' (fun _ => hD') (finrank k F)
  refine ⟨C * (1 + Real.log |(discr F : ℝ)|) + (∑ w ∈ S, w.log_residue_norm) / finrank k F,
    fun P hP => ?_⟩
  have key := hC F le_rfl P hP S (fun _ => 0)
  beta_reduce at key
  rw [Finset.sum_coe_sort S (fun w => number_field_log_bound F P w - Place_1.log_residue_norm w), Finset.sum_sub_distrib,
    sub_div] at key
  linarith

end w_arith.MonotoneChainCompleteness.valuation_criterion_reduction
