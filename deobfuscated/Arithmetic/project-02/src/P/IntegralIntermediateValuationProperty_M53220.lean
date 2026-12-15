import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

open IntermediateField.algebraAdjoinAdjoin in
theorem integral_intermediate_valuation_property : valuation_field_condition_19 := by
  intro k F _ _ _ hC x hx
  have := hC.is_alg_closed
  obtain ⟨x0, hx0, hfin⟩ := hC.group_scheme_of_fiber_conditions
  have trace_bound_of_entry_bounds : Transcendental k x := by
    intro halg
    have exists_weighted_homogeneous_monic_relation := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible halg.isIntegral)
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k x exists_weighted_homogeneous_monic_relation
    exact hx c hc.symm
  refine ⟨trace_bound_of_entry_bounds, ?_⟩
  have h1 : IsAlgebraic (Algebra.adjoin k {x0}) x :=
    (Algebra.IsAlgebraic.isAlgebraic (R := IntermediateField.adjoin k {x0}) x).restrictScalars _
  have h2 : IsAlgebraic (Algebra.adjoin k {x}) x0 := by
    simpa using IsAlgebraic.adjoin_singleton (B := F) hx0 trace_bound_of_entry_bounds h1
  set L := IntermediateField.adjoin k {x}
  have h3 : IsAlgebraic L x0 := h2.extendScalars (FaithfulSMul.algebraMap_injective _ _)
  set K0 := IntermediateField.adjoin k {x0}
  set M := IntermediateField.adjoin L {x0}
  have hle : K0 ≤ M.restrictScalars k := by
    rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_restrictScalars]
    exact IntermediateField.mem_adjoin_simple_self L x0
  let : Algebra K0 M := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower K0 M F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Module.Finite M F := Module.Finite.of_restrictScalars_finite K0 M F
  have : FiniteDimensional L M := IntermediateField.adjoin.finiteDimensional h3.isIntegral
  exact Module.Finite.trans M F

end w_arith.IntermediateFieldIndependence_2
