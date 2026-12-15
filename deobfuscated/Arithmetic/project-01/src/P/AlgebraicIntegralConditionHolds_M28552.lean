import P.FrobeniusLiftCondition_M58533
import P.TenVariableDegreeInduction_M48934
import P.NumberFieldFiniteTypeProperty_M89115
import P.ExistsBoundAfterMatrixMap_M83951
import P.GroupIsoOfAbelianVarietyIso_M45561
import P.MapReindexedChainEq_M62886
import P.ExistsContinuousLinearReindexing_M59455
import P.LocalIntegralityBound_M10204
import P.ExistsSurjectiveChartIsomorphism_M01198
import P.GeometricallyConnectedOfBaseChange_M00543

namespace NumberFieldEmbeddings_1

open Eff_100

theorem algebraic_integral_condition_holds : algebraic_integral_condition := by
  refine fun K _ A w => ⟨fun good => ?_, fun ⟨G, p, _, _, φ⟩ => iterated_derivative_bound_of_abelian_condition K A w ⟨G, p, φ⟩⟩
  have model {r : ℕ} (hr : r.Prime) := field_property_away_from_prime hr number_field_finite_type_property integral_cover_of_local_compatibility frobenius_lift_compatible_of_iso
    (matrix_ring_condition_of_two_le hr.two_le) (prime_property_of_two_le hr.two_le) number_field_descent_property
    (prime_condition_of_two_le hr.two_le) number_field_prime_property_1 K A w
  obtain ⟨E⟩ : Nonempty (TaggedMatrixPreservation w) := (PairedCoreHypotheses.nonempty_tagged_preservation w).map fun E => ⟨E.p, E.e, E.above⟩
  obtain ⟨G, _, _, ⟨φ⟩⟩ := (Ne.ne_or_ne E.p (show 2 ≠ 3 by decide)).elim
    (fun h => model Nat.prime_two E h.symm good) fun h => model Nat.prime_three E h.symm good
  exact ⟨G, ‹_›, ‹_›, geometrically_connected_of_base_change φ, ⟨φ⟩⟩

end NumberFieldEmbeddings_1
