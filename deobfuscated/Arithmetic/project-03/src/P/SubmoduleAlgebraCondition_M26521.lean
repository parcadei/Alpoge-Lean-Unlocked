module
public import P.EvalSectionAtPoint_M88671
public import P.PrimeIdealOfPrincipalKernel_M70103

@[expose] public section

namespace Corollaries_1.ArithmeticHeights_1

open IntermediateField

theorem submodule_algebra_condition : finite_valuation_condition_34 := by
  intro k K _ _ _ _ t ht _
  obtain ⟨δ, -, hD⟩ := Corollaries_1.Curves_1.IntegralIntermediateField_2.place_compatibility.exists_derivation_normalized_at_parameter k K t ht
  intro ω
  have hω : ω ∈ Submodule.span K (Set.range (KaehlerDifferential.D k K)) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  have hle : Submodule.span K (Set.range (KaehlerDifferential.D k K)) ≤
      K ∙ KaehlerDifferential.D k K t := by
    rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    rw [hD u]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  exact Submodule.mem_span_singleton.mp (hle hω)

end Corollaries_1.ArithmeticHeights_1
