import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.UnitSubgroup_M63431

namespace Deduction_1.IdealSeries.differential_continuity_condition_2

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem index_sup_mul_index_subgroup_of {G : Type*} [CommGroup G] (H U : Subgroup G) :
    (H ⊔ U).index * (H.subgroupOf U).index = H.index := by
  have h := Subgroup.relIndex_mul_index (le_sup_left : H ≤ H ⊔ U)
  rw [Subgroup.relIndex_sup_left] at h
  rw [mul_comm]
  exact h

end

end Deduction_1.IdealSeries.differential_continuity_condition_2
