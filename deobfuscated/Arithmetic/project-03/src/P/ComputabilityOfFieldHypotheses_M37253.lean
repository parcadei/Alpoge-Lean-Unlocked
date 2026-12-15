module
public import P.SkolemZerosPeriodic_M75280

@[expose] public section

namespace w_arith.Roth_1.Subspace_1

theorem computability_of_field_hypotheses (h_loc_3650 : skolem_zero_problem)
    (h_arg_82 : recurrence_of_characteristic_root_multiplicity) (h_arg_12437 : skolem_decision_condition) (hRoot : skolem_problem_hypothesis)
    (h_arg_6741 : skolem_decidability_condition_1) (h_arg_4890 : skolem_problem_condition_1) (h_arg_2101 : skolem_problem_reduction)
    (h_le_7042 : skolem_problem_bound) (h_loc_667 : skolem_recurrence_condition) (h_loc_21157 : skolem_recurrence_condition_2)
    (h_arg_3273 : skolem_zero_problem_1) (h_loc_2468 : skolem_problem_conclusion) (h_loc_2019 : skolem_decidability)
    (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : skolem_bound_condition_1 A C := fun hA hC =>
  h_loc_2019 A C h_loc_2468 <| h_arg_3273 A C (h_arg_4890 h_arg_82 h_arg_12437 hRoot (h_arg_6741 h_loc_3650)) <|
    h_loc_21157 A C h_arg_2101 h_le_7042 h_loc_667 hA hC

theorem computable_bounds_of_field_estimates (h_loc_3650 : skolem_zero_problem)
    (h_arg_82 : recurrence_of_characteristic_root_multiplicity) (h_arg_12437 : skolem_decision_condition) (hRoot : skolem_problem_hypothesis)
    (h_arg_6741 : skolem_decidability_condition_1) (h_arg_4890 : skolem_problem_condition_1) (h_arg_2101 : skolem_problem_reduction)
    (h_le_7042 : skolem_problem_bound) (h_loc_667 : skolem_recurrence_condition) (h_loc_21157 : skolem_recurrence_condition_2)
    (h_arg_3273 : skolem_zero_problem_1) (h_loc_2468 : skolem_problem_conclusion) (h_loc_2019 : skolem_decidability)
    (h_loc_17475 : skolem_bound_of_periodic_zeros) (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) :
    skolem_period_condition A C := fun hA hC =>
  h_loc_17475 _ _ (computability_of_field_hypotheses h_loc_3650 h_arg_82 h_arg_12437 hRoot h_arg_6741 h_arg_4890
    h_arg_2101 h_le_7042 h_loc_667 h_loc_21157 h_arg_3273 h_loc_2468 h_loc_2019 A C hA hC)

private theorem computable_uncurry_triple {A : ℕ × ℕ × ℕ → ℕ} (hA : Computable A) :
    Computable fun q : ℕ × ℕ × ℕ => (fun n e d => A (n, e, d)) q.1 q.2.1 q.2.2 :=
  hA.of_eq fun _ => rfl

private theorem computable_uncurry_pair {C : ℕ × ℕ → ℕ} (hC : Computable C) :
    Computable fun q : ℕ × ℕ => (fun n d => C (n, d)) q.1 q.2 :=
  hC.of_eq fun _ => rfl

theorem effective_bounds_of_field_estimates (h_loc_3650 : skolem_zero_problem)
    (h_arg_82 : recurrence_of_characteristic_root_multiplicity) (h_arg_12437 : skolem_decision_condition) (hRoot : skolem_problem_hypothesis)
    (h_arg_6741 : skolem_decidability_condition_1) (h_arg_4890 : skolem_problem_condition_1) (h_arg_2101 : skolem_problem_reduction)
    (h_le_7042 : skolem_problem_bound) (h_loc_667 : skolem_recurrence_condition) (h_loc_21157 : skolem_recurrence_condition_2)
    (h_arg_3273 : skolem_zero_problem_1) (h_loc_2468 : skolem_problem_conclusion) (h_loc_2019 : skolem_decidability)
    (h_loc_17475 : skolem_bound_of_periodic_zeros) (hComp : skolem_recurrence_condition_1) : skolem_zero_condition_4 := by
  rintro ⟨A, h_loc_13737, hA⟩ ⟨C, h_loc_4856, hC⟩
  exact ⟨combined_degree_bound_of_two_parameters (fun n e d => A (n, e, d)) (fun n d => C (n, d)),
    (hComp (fun n e d => A (n, e, d)) (fun n d => C (n, d))
      (computable_uncurry_triple h_loc_13737) (computable_uncurry_pair h_loc_4856)).2.2,
    computable_bounds_of_field_estimates h_loc_3650 h_arg_82 h_arg_12437 hRoot h_arg_6741 h_arg_4890 h_arg_2101 h_le_7042 h_loc_667
      h_loc_21157 h_arg_3273 h_loc_2468 h_loc_2019 h_loc_17475 _ _ hA hC⟩

theorem effective_intermediate_field_reduction (h_loc_3650 : skolem_zero_problem)
    (h_arg_82 : recurrence_of_characteristic_root_multiplicity) (h_arg_12437 : skolem_decision_condition) (hRoot : skolem_problem_hypothesis)
    (h_arg_6741 : skolem_decidability_condition_1) (h_arg_4890 : skolem_problem_condition_1) (h_arg_2101 : skolem_problem_reduction)
    (h_le_7042 : skolem_problem_bound) (h_loc_667 : skolem_recurrence_condition) (h_loc_21157 : skolem_recurrence_condition_2)
    (h_arg_3273 : skolem_zero_problem_1) (h_loc_2468 : skolem_problem_conclusion) (h_loc_2019 : skolem_decidability)
    (h_loc_17475 : skolem_bound_of_periodic_zeros) (hComp : skolem_recurrence_condition_1)
    (listHeight_1 : skolem_sequence_condition) (h_arg_6127 : skolem_decidability_condition) : skolem_periodicity :=
  fun hA hC => by
    obtain ⟨B, hBc, hB⟩ := effective_bounds_of_field_estimates h_loc_3650 h_arg_82 h_arg_12437 hRoot h_arg_6741 h_arg_4890
      h_arg_2101 h_le_7042 h_loc_667 h_loc_21157 h_arg_3273 h_loc_2468 h_loc_2019 h_loc_17475 hComp hA hC
    exact h_arg_6127 listHeight_1 B hBc hB

theorem effective_field_consequence (h_loc_3650 : skolem_zero_problem)
    (h_arg_82 : recurrence_of_characteristic_root_multiplicity) (h_arg_12437 : skolem_decision_condition) (hRoot : skolem_problem_hypothesis)
    (h_arg_6741 : skolem_decidability_condition_1) (h_arg_4890 : skolem_problem_condition_1) (h_arg_2101 : skolem_problem_reduction)
    (h_le_7042 : skolem_problem_bound) (h_loc_667 : skolem_recurrence_condition) (h_loc_21157 : skolem_recurrence_condition_2)
    (h_arg_3273 : skolem_zero_problem_1) (h_loc_2468 : skolem_problem_conclusion) (h_loc_2019 : skolem_decidability)
    (hComp : skolem_recurrence_condition_1) (listHeight_1 : skolem_sequence_condition)
    (h_loc_22327 : skolem_effectivity) : skolem_uniform_bound := by
  rintro ⟨A, h_loc_13737, hA⟩ ⟨C, h_loc_4856, hC⟩
  have hc := hComp (fun n e d => A (n, e, d)) (fun n d => C (n, d))
      (computable_uncurry_triple h_loc_13737) (computable_uncurry_pair h_loc_4856)
  exact h_loc_22327 listHeight_1 _ _ hc.1 hc.2.1
    (computability_of_field_hypotheses h_loc_3650 h_arg_82 h_arg_12437 hRoot h_arg_6741 h_arg_4890 h_arg_2101
      h_le_7042 h_loc_667 h_loc_21157 h_arg_3273 h_loc_2468 h_loc_2019 _ _ hA hC)

end w_arith.Roth_1.Subspace_1
