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

theorem exists_uniform_principal_power :
    ∃ m : ℕ, 0 < m ∧ ∀ p : Ideal (𝓞 K), p ≠ ⊥ → ∃ x : 𝓞 K, Ideal.span {x} = p ^ m := by
  classical
  refine ⟨Fintype.card (ClassGroup (𝓞 K)), Fintype.card_pos, fun p hp => ?_⟩
  have hp0 : p ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero hp
  have projection_intertwines_matrix : p ^ Fintype.card (ClassGroup (𝓞 K)) ∈ nonZeroDivisors (Ideal (𝓞 K)) := pow_mem hp0 _
  have h1 : ClassGroup.mk0 ⟨p ^ Fintype.card (ClassGroup (𝓞 K)), projection_intertwines_matrix⟩ = 1 := by
    have e : (⟨p ^ Fintype.card (ClassGroup (𝓞 K)), projection_intertwines_matrix⟩ : nonZeroDivisors (Ideal (𝓞 K))) =
        (⟨p, hp0⟩ : nonZeroDivisors (Ideal (𝓞 K))) ^ Fintype.card (ClassGroup (𝓞 K)) := rfl
    rw [e, map_pow]
    exact pow_card_eq_one
  have h_loc_7585 := (ClassGroup.mk0_eq_one_iff projection_intertwines_matrix).mp h1
  exact ⟨Submodule.IsPrincipal.generator _, Ideal.span_singleton_generator _⟩

end

end Deduction_1.IdealSeries.differential_continuity_condition_2
