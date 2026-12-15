import P.CoreDegreeBoundSpec_M21545
import P.SkolemParameterBound_M85133

namespace w_arith.Roth_1.Subspace_1

noncomputable def primitive_recursion_bound (N M : ℕ) : ℕ :=
  combined_degree_bound_of_two_parameters (extension_degree_budget (kappa40_1 exponential_parameter) degree_complexity_bound) core_degree_bound N M

private theorem computable_extension_degree_budget :
    Computable fun q : ℕ × ℕ × ℕ => extension_degree_budget (kappa40_1 exponential_parameter) degree_complexity_bound q.1 q.2.1 q.2.2 :=
  (number_field_uniformity_condition_holds _ degree_complexity_bound (number_field_embedding_condition_holds_1 _ computable_kappa_bound_on_triples)
    computable_degree_complexity_bound).of_eq fun _ => rfl

private theorem computable_core_degree_bound : Computable fun q : ℕ × ℕ => core_degree_bound q.1 q.2 :=
  (Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.snd Computable.snd)
      Computable.snd)).of_eq fun p => by simp only [core_degree_bound]; ring

theorem skolem_zeros_periodic_combined_parameter_bound :
    SkolemZerosPeriodic_1 skolemPeriod_1
      (combined_parameter_bound_1 (extension_degree_budget (kappa40_1 exponential_parameter) degree_complexity_bound) core_degree_bound) :=
  skolem_parameter_bound _ _ abc_bound_extension_degree_budget_1 core_degree_bound_spec_1

theorem skolem_bound_of_primitive_recursion : SkolemBound_1 primitive_recursion_bound :=
  skolem_period_condition_holds _ _ abc_bound_extension_degree_budget_1 core_degree_bound_spec_1

theorem computable_primitive_recursion_bound : Computable₂ primitive_recursion_bound :=
  (skolem_recurrence_condition_holds_1 _ _ computable_extension_degree_budget computable_core_degree_bound).2.2

theorem skolem_problem_condition_holds : skolem_problem_condition :=
  ⟨primitive_recursion_bound, computable_primitive_recursion_bound, skolem_bound_of_primitive_recursion⟩

theorem skolem_decidable : SkolemDecidable_1 :=
  skolem_decidability_condition_holds_1 skolem_sequence_condition_holds _ computable_primitive_recursion_bound skolem_bound_of_primitive_recursion

theorem skolem_zero_set : SkolemZeroSet_1 := by
  have hc := skolem_recurrence_condition_holds_1 _ _ computable_extension_degree_budget computable_core_degree_bound
  exact skolem_effectivity_holds skolem_sequence_condition_holds _ _ hc.1 hc.2.1 skolem_zeros_periodic_combined_parameter_bound

end w_arith.Roth_1.Subspace_1
