import P.FinitePlacesGeTwo_M71641

namespace PairedCoreHypotheses

open NumberField int_106
variable {K : Equ_100}
section
variable {R M M' Γ : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [Group Γ] {ρ : Representation R (compatible_group_actions K) M} {ρ' : Representation R (compatible_group_actions K) M'}
  {e : M →+ M' →+ Additive Alg_100ˣ} {i : Γ →* compatible_group_actions K}
variable [NumberField K] [Finite M] {w : Pad_200 K} {E : TaggedMatrixPreservation w}

theorem finite_places_ge_two {N : Subgroup (compatible_group_actions K)} (ho : subgroup_action_condition N) :
    {w : Pad_200 K | ∃ g, preserves_valuation_subring w g ∧ g ∉ N}.Finite :=
  polynomial_elimination_condition_11.finite_places_ge_two ho

end

end PairedCoreHypotheses
