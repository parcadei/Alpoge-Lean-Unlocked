module
public import P.IsScalarMatrix_M39924
import P.JInvariantNeZero_M30986
import P.ExistsNumberFieldPeriodData_M67684
import P.RepApplyOfDifferentialAction_M70419

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem uniform_arithmetic_estimate_holds : frame_nonempty_of_pos := by
  intro F _ _ W p _ _ h
  obtain ⟨hΔ, h_loc_15807, -, hN⟩ := h
  obtain ⟨L, _, _, ⟨f⟩⟩ := exists_number_field_period_data W p hΔ
  exact ⟨L, inferInstance, inferInstance,
    f.exists_model_of_prime_reduction ⟨j_invariant_ne_zero hΔ h_loc_15807, j_invariant_ne_exceptional_value hΔ h_loc_15807⟩ hN⟩

end Corollaries_1.SubspaceDegree
