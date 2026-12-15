import P.ArithmeticGeometryCondition_M56513
import P.DifferentialMembershipIff_M55037
import P.EffectiveBoundConditionHolds_M32890

namespace AbelianSetting_1

open NumberField

theorem number_field_condition_holds_1 : abelian_variety_affine_ratio_cover := by
  intro K _ A
  obtain ⟨differential_membership_iff, lists⟩ := integer_ring_of_bounds
  obtain ⟨⟨⟨n, β, T, table⟩, divisors⟩, matrix_bound_of_analytic_bound⟩ := differential_membership_iff.1 K
  obtain ⟨δ, δ₀, hδ⟩ := divisors (matrix_bound_of_analytic_bound A).2.2.1.toFinset
  have good : A.ThetaValueCompatibility A.relative_dimension_eq_one δ :=
    ⟨le_rfl, fun w hw => by_contra fun h => hw ((hδ w).1 (by simpa using h))⟩
  obtain ⟨_, -, compatible_presentation_of_gap_basis⟩ :=
    (((lists _ _).1 w_arith.VojtaEffective_1.vojta_coefficient_bounds).2.2.2.1 K n β T δ _ table δ₀).2 A good
  obtain ⟨c, -⟩ := compatible_presentation_of_gap_basis
  exact ⟨_, ⟨c⟩⟩

end AbelianSetting_1
