import P.NatPowLePowOfLe_M74068

namespace w_arith.Roth_1.Subspace_1

theorem skolem_zeros_periodic : SkolemZerosPeriodic_1 skolemPeriod_1 skolemExplicit_1 := fun N M c u0 hc hu => by
  obtain ⟨h0, h⟩ := skolem_parameter_bound exponent_count core_degree_bound abc_bound_exponent_count core_degree_bound_spec_1
    N M c u0 hc hu
  have h1 := ExplicitConstantsForm_1.skolem_core_le_explicit N M
  unfold combined_degree_bound_of_two_parameters at h1
  have hB : combined_parameter_bound_1 exponent_count core_degree_bound N M ≤ skolemExplicit_1 N M :=
    (Nat.le_add_right _ _).trans h1
  exact ⟨h0, fun k k' hk hk' => h k k' (hB.trans_lt hk) (hB.trans_lt hk')⟩

end w_arith.Roth_1.Subspace_1
