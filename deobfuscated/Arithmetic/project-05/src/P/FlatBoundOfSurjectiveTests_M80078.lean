module
public import P.PoleBoundData_M68380

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights
open w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds

theorem flat_bound_of_surjective_tests : PoleBoundData := by
  intro global_valuation_condition_holds_1 transfer sections h_arg_14020 regular polynomial_solution_condition_holds height_bound_of_error_estimate lang h_arg_7110 count number_field_complexity_bound
  refine ⟨fun ⟨h₀, hc, growth_duality_hypotheses_of_size_bounds⟩ => ?_, fun ⟨h₀, hc, growth_duality_hypotheses_of_size_bounds⟩ => ?_⟩
  · have tendsto_coeff_sum_smul := stable_lift_iterate_one growth_duality_hypotheses_of_size_bounds
    have ce := h₀.stable_lift_family_succ 0 fun _ h => global_valuation_condition_holds_1 _ _ h
    have filtered_prime_power_condition := h₀.stable_lift_family_succ 0 fun _ h =>
      transfer _ _ h (tendsto_coeff_sum_smul.at h₀ 0).stable_lift_resolution_of_section_frames.1 (tendsto_coeff_sum_smul.at h₀ 0).stable_lift_resolution_of_section_frames.2.2.2.2.2.2.1
    have finite_closure_of_mul_sub_mul := h₀.stable_lift_family_succ 1 fun _ h =>
      polynomial_solution_condition_holds _ _ h (tendsto_coeff_sum_smul.at h₀ 1).stable_lift_resolution_of_section_frames.1 (ce.at h₀ 1) (filtered_prime_power_condition.at h₀ 1)
    have exists_witness_of_auxiliary_minor := h₀.stable_lift_family_succ 2 fun _ h =>
      (height_bound_of_error_estimate _ _ h (tendsto_coeff_sum_smul.at h₀ 2).stable_lift_resolution_of_section_frames.1 (tendsto_coeff_sum_smul.at h₀ 2).stable_lift_resolution_of_section_frames.2.2.2.2.2.2.2.1 (finite_closure_of_mul_sub_mul.at h₀ 2)).1
        (tendsto_coeff_sum_smul.at h₀ 2).number_field_polynomial_theorem_1
    have hs := h₀.stable_lift_family_succ 0 fun _ h => sections _ _ h (tendsto_coeff_sum_smul.at h₀ 0).stable_lift_resolution_of_section_frames.1
      (tendsto_coeff_sum_smul.at h₀ 0).stable_lift_resolution_of_section_frames.2.2.2.2.2.2.2.1 (tendsto_coeff_sum_smul.at h₀ 0).finite_tuple_height
    have la := h₀.stable_lift_family_succ 3 fun _ h => (lang _ _ h (hs.at h₀ 3)).1 (exists_witness_of_auxiliary_minor.at h₀ 3)
    have block_diagonal_adjoint := h₀.stable_lift_family_succ 4 fun _ h => h_arg_7110 regular _ _ h (la.at h₀ 4)
    have pc := h₀.stable_lift_family_succ 0 fun _ h => count _ _ h
    have lc := h₀.stable_lift_family_succ 5 fun _ h =>
      number_field_complexity_bound _ _ h (pc.at h₀ 5) (la.at h₀ 5) (block_diagonal_adjoint.at h₀ 5)
    have top : ∀ b, (jump_1 field_computation_bound_1)^[99 ^ 0] b ≤ weierstrass_scale b := fun b => by
      rw [pow_zero, Function.iterate_one]; exact le_rfl
    exact ⟨h_arg_14020 _ hc, (exists_witness_of_auxiliary_minor.next h₀) _ top, (la.next h₀) _ top, (block_diagonal_adjoint.next h₀) _ top,
      (lc.next h₀) _ top⟩
  · have tendsto_coeff_sum_smul := stable_lift_iterate_one growth_duality_hypotheses_of_size_bounds
    have finite_closure_of_mul_sub_mul := h₀.stable_lift_family_succ 0 fun _ h =>
      polynomial_solution_condition_holds _ _ h (tendsto_coeff_sum_smul.at h₀ 0).weak.stable_lift_resolution_of_section_frames.1 (tendsto_coeff_sum_smul.at h₀ 0).global_valuation_condition_holds_1 (tendsto_coeff_sum_smul.at h₀ 0).transfer
    have exists_witness_of_auxiliary_minor := h₀.stable_lift_family_succ 1 fun _ h => (height_bound_of_error_estimate _ _ h (tendsto_coeff_sum_smul.at h₀ 1).weak.stable_lift_resolution_of_section_frames.1
      (tendsto_coeff_sum_smul.at h₀ 1).weak.stable_lift_resolution_of_section_frames.2.2.2.2.2.2.2.1 (finite_closure_of_mul_sub_mul.at h₀ 1)).2 (tendsto_coeff_sum_smul.at h₀ 1).number_field_polynomial_theorem_1
    have hs := h₀.stable_lift_family_succ 0 fun _ h => sections _ _ h (tendsto_coeff_sum_smul.at h₀ 0).weak.stable_lift_resolution_of_section_frames.1
      (tendsto_coeff_sum_smul.at h₀ 0).weak.stable_lift_resolution_of_section_frames.2.2.2.2.2.2.2.1 (tendsto_coeff_sum_smul.at h₀ 0).weak.finite_tuple_height
    have la := h₀.stable_lift_family_succ 2 fun _ h => (lang _ _ h (hs.at h₀ 2)).2 (exists_witness_of_auxiliary_minor.at h₀ 2)
    have top : ∀ b, (jump_1 field_computation_bound)^[99 ^ 0] b ≤ height_growth_bound b := fun b => by
      rw [pow_zero, Function.iterate_one]; exact le_rfl
    exact ⟨h_arg_14020 _ hc, (exists_witness_of_auxiliary_minor.next h₀) _ top, (la.next h₀) _ top⟩

end w_arith.NumberFieldProjectiveHeights
