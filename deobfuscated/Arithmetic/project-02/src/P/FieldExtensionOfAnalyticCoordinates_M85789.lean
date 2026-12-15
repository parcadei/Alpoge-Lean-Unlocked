import P.PrincipalIdealRingAdjoinTranscendental_M92422
import P.BoundedDegreeIffValuationBound_M00832

noncomputable section

open Module Filter IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

namespace w_arith.PolynomialLinearAlgebra_1.Field

theorem field_extension_of_analytic_coordinates : field_extension_type := by
  intro k K _ _ _ _ φ hφ hfin
  have := principal_ideal_ring_adjoin_transcendental hφ
  have hR := integral_closure_finite_over_adjoin hφ
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k {φ}) K :=
    (IsFractionRing.comap_isAlgebraic_iff (K := k⟮φ⟯)).2 inferInstance
  refine ⟨hR, ?_, fun f => ?_, bounded_degree_iff_valuation_bound φ, fun f hf => eventually_mem_bounded_degree ?_ hf⟩
  · have := IsNoetherianRing.of_finite (Algebra.adjoin k {φ}) (integralClosure (Algebra.adjoin k {φ}) K)
    have := Ring.DimensionLEOne.integralClosure (Algebra.adjoin k {φ}) K
    have := integralClosure.isIntegrallyClosedOfFiniteExtension (R := Algebra.adjoin k {φ}) k⟮φ⟯ (L := K)
    exact {}
  · obtain ⟨c, hc, h⟩ := (halg.isAlgebraic f).exists_integral_multiple
    exact ⟨c, c.2, by simpa using hc, h⟩
  · rintro rfl
    exact hφ isAlgebraic_zero

end w_arith.PolynomialLinearAlgebra_1.Field
