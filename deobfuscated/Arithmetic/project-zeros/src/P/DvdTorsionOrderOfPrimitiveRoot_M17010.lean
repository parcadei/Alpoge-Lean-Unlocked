import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.UnitSubgroup_M63431

namespace Deduction_1.IdealSeries.differential_continuity_condition_2

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem dvd_torsion_order_of_primitive_root {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    n ∣ Units.torsionOrder K := by
  have : NeZero n := ⟨hn.ne'⟩
  exact NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot hζ

end

end Deduction_1.IdealSeries.differential_continuity_condition_2
