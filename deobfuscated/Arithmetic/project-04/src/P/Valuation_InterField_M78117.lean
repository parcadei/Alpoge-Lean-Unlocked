import P.ValuationConditionOfHeights_M37789
import P.ExistsMonicDivisionDegreeBound_M21288
set_option autoImplicit false

namespace ValuedFieldExtensions_3.DifferentialGeneratingSystem

theorem move : valuation_subring_extension_condition := by
  intro E L σ _ weierstrass_invariants_and_torsion_mem _ _ _ _ _ ψ Z D₀ n D y int_109 cr hy
  let _ := ψ.toAlgebra
  have := int_109.fin
  have maps_to_sup : IsTranscendenceBasis ℚ Z := int_109.ind.isTranscendenceBasis_iff_isAlgebraic.2
    (IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance)
  obtain ⟨al, e, j, eventually_eq_of_equal_invariants, hj⟩ := ExtensionPlace.exists_normal_closure_valuations maps_to_sup int_109.dual cr.tb cr.dual hy
  refine ⟨j, eventually_eq_of_equal_invariants, fun O u ⟨hk, u0, ht, hw⟩ => ?_⟩
  have local_condition_of_not_dvd := ExtensionPlace.transcendence_basis_of_valuation cr.tb u0 ht hw
  obtain ⟨u', h_loc_16790, h1, h2, pr⟩ := ExtensionPlace.exists_independent_subfamily_span_eq maps_to_sup e hk u0 ht hw
  obtain ⟨D', hD'⟩ := (valuation_condition_of_heights E σ u' weierstrass_invariants_and_torsion_mem.fg h_loc_16790).1
  refine ⟨ExtensionPlace.det_log_deriv_ne_zero local_condition_of_not_dvd cr.dual, u', e 0, D', hD', ⟨fun c => ?_, h1, h2⟩, (congrArg O.valuation hj).trans_le
    (ExtensionPlace.valuation_specialization local_condition_of_not_dvd hk u0 ht hw (fun N K h c hc => ?_) e h_loc_16790 hD'.dual pr)⟩
  · have := hk c
    rw [ValuationSubring.mem_comap]
    simpa using this
  · exact Val.inertia_action_of_finite_order (D := D) (fun m => by simpa using hk (m : ℚ)⁻¹) (K := K) (fun a => h a a.2) hc

end ValuedFieldExtensions_3.DifferentialGeneratingSystem
