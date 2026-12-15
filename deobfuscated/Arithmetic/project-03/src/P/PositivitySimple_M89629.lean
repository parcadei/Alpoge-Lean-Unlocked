import P.CoreDegreeBoundSpec_M21545
import P.RationalAbcInequality_M96370
import P.SkolemBoundHolds_M01656

namespace w_arith.Roth_1.Subspace_1

noncomputable def positivity_parameter_bound (k H : ℕ) : ℕ := positivity_search_bound_1 ambient_type core_degree_bound k H

noncomputable def primitive_recursive_majorant (k H : ℕ) : ℕ := combined_growth_bound ambient_type core_degree_bound k H

private theorem computable_core_degree_bound_uncurried : Computable fun q : ℕ × ℕ => core_degree_bound q.1 q.2 :=
  (Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.snd Computable.snd)
      Computable.snd)).of_eq fun p => by simp only [core_degree_bound]; ring

theorem positivity_threshold_bound : PositivityThresholdWith_1 positivity_parameter_bound :=
  (skolem_bound_holds_1 _ _ auxiliary_bound_condition_ambient_type core_degree_bound_spec_1).1

theorem finite_positivity_bound : PositivityFiniteWith_1 primitive_recursive_majorant :=
  (skolem_bound_holds_1 _ _ auxiliary_bound_condition_ambient_type core_degree_bound_spec_1).2

theorem exists_computable_positivity_bounds :
    ∃ N N' : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ N' ∧ PositivityThresholdWith_1 N ∧
      PositivityFiniteWith_1 N' :=
  skolem_condition_holds rational_abc_inequality_3 _ computable_core_degree_bound_uncurried core_degree_bound_spec_1

theorem positivitySimple_1 :
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleList_1 a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence_1 a init m) :=
  simple_recurrence_positivity_computable rational_abc_inequality_3 _ computable_core_degree_bound_uncurried core_degree_bound_spec_1

end w_arith.Roth_1.Subspace_1
