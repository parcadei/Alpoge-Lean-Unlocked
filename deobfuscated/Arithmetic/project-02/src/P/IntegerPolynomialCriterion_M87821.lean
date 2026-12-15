import P.ResidueBasisLifts_M35447
import P.AevalSumElimEqAevalMap_M80764
import P.TranscendenceBasisComparison_M63968

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle

theorem integer_polynomial_criterion_1 : polynomial_descent_condition_14 := by
  intro K Ω _ _ _ _ M E
  refine ⟨fun h_le_5382 hE => ?_, fun _ x hx => ?_⟩
  · let : Algebra M E := (IntermediateField.inclusion h_le_5382).toRingHom.toAlgebra
    have : IsScalarTower K M E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.EssFiniteType K E := IntermediateField.essFiniteType_iff.mpr hE
    have := PolynomialBaseChange.ess_finite_type_intermediate K M E
    exact IntermediateField.essFiniteType_iff.mp this
  · have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
    obtain ⟨c, hc⟩ := PolynomialBaseChange.mem_range_of_galois_fixed x hx
    rw [← hc]
    exact c.2

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle
