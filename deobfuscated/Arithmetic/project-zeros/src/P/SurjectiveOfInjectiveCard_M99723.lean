import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.UnitSubgroup_M63431
import P.ExistsRightInverseOfIndependentRows_M62525

namespace Deduction_1.IdealSeries.differential_continuity_condition_2

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem surjective_of_injective_card {Q G : Type*} [CommGroup Q] [Finite Q] [Group G] [Finite G]
    (hab : ∀ a b : G, a * b = b * a) (θ : (G →* ℂˣ) → (Q →* ℂˣ)) (hθ : Function.Injective θ)
    (hcard : Nat.card Q ≤ Nat.card G) : Function.Surjective θ := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := hab }
  have : Finite (Q →* ℂˣ) := Deduction_1.two_operator_vanishing_principle.valuation_matches_extension.finite_unramified_algebra_homs
  have hQ : Nat.card (Q →* ℂˣ) = Nat.card Q := Deduction_1.two_operator_vanishing_principle.valuation_matches_extension.card_complex_characters
  have hG : Nat.card (G →* ℂˣ) = Nat.card G := Deduction_1.two_operator_vanishing_principle.valuation_matches_extension.card_complex_characters
  have hle : Nat.card (G →* ℂˣ) ≤ Nat.card (Q →* ℂˣ) := Nat.card_le_card_of_injective θ hθ
  exact (hθ.bijective_of_nat_card_le (by omega)).2

end

end Deduction_1.IdealSeries.differential_continuity_condition_2
