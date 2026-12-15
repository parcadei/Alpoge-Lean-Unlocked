import P.IntegralityAndDegreeGrowthBounds_M92690
import P.DifferentialMembershipIff_M38697

namespace w_arith.SmoothCurve_1
open Corollaries_1.Curves_1 Module NumberField Polynomial

theorem curve_point_cardinality {F : Type} [Field F] [NumberField F] (C : SmoothCurve_1 F) : IsCurveFunctionField F C.field ∧
    C.prime_matrix_condition_of_siegel_geometry = Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry F C.field ∧ ENat.card C.FieldValuedPoint = (poi_100 F C.field).encard := by
  obtain ⟨h, filtered_piece_le_homogeneous_image, -, e, -⟩ := differential_membership_iff F C
  exact ⟨h, congrArg (fun N : Submodule F _ => finrank F N) filtered_piece_le_homogeneous_image, ENat.card_congr e⟩

theorem uniform_mordell_count_bound_of_growth {G : ℕ → ℕ} (h : unary_growth_condition_1 G) : uniform_mordell_count_bound G := fun F _ _ C two => by
  obtain ⟨has_100, gen, card⟩ := curve_point_cardinality C
  rw [gen] at two ⊢
  exact card ▸ h F _ has_100 two

theorem uniform_mordell_count_bound_ackermann : uniform_mordell_count_bound fun b => ack 11 (b + 5) := uniform_mordell_count_bound_of_growth IntegerArithmetic.ackermann_growth_condition

end w_arith.SmoothCurve_1
