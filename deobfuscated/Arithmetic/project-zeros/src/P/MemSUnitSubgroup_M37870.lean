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

theorem mem_s_unit_subgroup (S : Finset (Ideal (𝓞 K))) (x : 𝓞 K) (u : Kˣ) (hu : (u : K) = (x : K))
    (hx : ∀ q : Ideal (𝓞 K), q.IsMaximal → Ideal.span {x} ≤ q → q ∈ S) :
    u ∈ two_operator_vanishing_principle.submodule_group_condition_8.s_unit_subgroup K S := by
  classical
  simp only [two_operator_vanishing_principle.submodule_group_condition_8.s_unit_subgroup, Subgroup.mem_iInf]
  rintro q ⟨hqm, h_mem_1460⟩
  apply Subgroup.subset_closure
  refine ⟨x, 1, ?_, ?_, ?_, ?_⟩
  · intro hxq
    exact h_mem_1460 (hx q hqm ((Ideal.span_singleton_le_iff_mem q).2 hxq))
  · intro h1
    exact hqm.ne_top ((Ideal.eq_top_iff_one q).2 h1)
  · simp [hu]
  · simp

end

end Deduction_1.IdealSeries.differential_continuity_condition_2
