import P.WeightedIrreducibilityBounds_M34828
import P.MapNeZeroAndDegreeEq_M52424

set_option autoImplicit false
namespace evaluation_unit_subgroup.MonomialSupport_1

theorem exists_polynomial_lower_bound : evaluation_unit_subgroup.PolynomialLocusMeasures.weighted_polynomial_measure_condition := fun _ k _ _ _ _ _ m J => by
  obtain ⟨G, f, h⟩ := exists_finite_specialization_basis (k := k) m J ⊥
  exact ⟨f.toFinset, fun φ p q z => (h φ bot_le p q z).imp fun _ a => ⟨f.mem_toFinset.2 a.1, a.2⟩⟩

end evaluation_unit_subgroup.MonomialSupport_1
