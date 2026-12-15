import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.UnitSubgroup_M63431
import P.WittMatrixEstimate_M21923
import P.IndexIinfEqProd_M62237

namespace Deduction_1.IdealSeries.differential_continuity_condition_2

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem unit_join_index_le_prod (n : ℕ) (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (k : ℕ) :
    (unit_subgroup K n ⊔ ideal_unit_subgroup K S k).index ≤
      ∏ p ∈ S, (unit_subgroup K n ⊔ two_operator_vanishing_principle.submodule_group_condition_8.prime_congruence_subgroup K p k).index := by
  classical
  have hle : (⨅ p ∈ S, (unit_subgroup K n ⊔ two_operator_vanishing_principle.submodule_group_condition_8.prime_congruence_subgroup K p k)) ≤ unit_subgroup K n ⊔ ideal_unit_subgroup K S k := by
    intro x hx
    have hx' : ∀ p ∈ S, x ∈ unit_subgroup K n ⊔ two_operator_vanishing_principle.submodule_group_condition_8.prime_congruence_subgroup K p k := by
      intro p hp
      exact (Subgroup.mem_iInf.mp ((Subgroup.mem_iInf.mp hx) p)) hp
    have hw : ∀ p : Ideal (𝓞 K), ∃ w : Kˣ,
        p ∈ S → x * (w ^ n)⁻¹ ∈ two_operator_vanishing_principle.submodule_group_condition_8.prime_congruence_subgroup K p k := by
      intro p
      by_cases hp : p ∈ S
      · obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.mp (hx' p hp)
        obtain ⟨w, rfl⟩ := hy
        refine ⟨w, fun _ => ?_⟩
        rw [← hyz]
        have e : (powMonoidHom n : Kˣ →* Kˣ) w * z * (w ^ n)⁻¹ = z := by
          rw [powMonoidHom_apply, mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]
        rw [e]
        exact hz
      · exact ⟨1, fun h => absurd h hp⟩
    choose w hw using hw
    obtain ⟨b, hb, -⟩ := two_operator_vanishing_principle.submodule_group_condition_8.witt_matrix_estimate S hS (fun _ => k) w (fun _ => 1)
    have hc : x * (b ^ n)⁻¹ ∈ ideal_unit_subgroup K S k := by
      refine Subgroup.mem_iInf.mpr fun p => Subgroup.mem_iInf.mpr fun hp => ?_
      have h1 := hw p hp
      have h2 : (b * (w p)⁻¹) ^ n ∈ two_operator_vanishing_principle.submodule_group_condition_8.prime_congruence_subgroup K p k := Subgroup.pow_mem _ (hb p hp) n
      have e : x * (b ^ n)⁻¹ = (x * (w p ^ n)⁻¹) * ((b * (w p)⁻¹) ^ n)⁻¹ := by
        rw [mul_pow, inv_pow, mul_inv, inv_inv, mul_assoc, mul_left_comm ((w p ^ n)⁻¹),
          inv_mul_cancel, mul_one]
      rw [e]
      exact mul_mem h1 (inv_mem h2)
    have e : x = b ^ n * (x * (b ^ n)⁻¹) := by
      rw [mul_comm x, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [e]
    exact Subgroup.mul_mem_sup ⟨b, rfl⟩ hc
  have has_independent_restrictions : unit_subgroup K n ⊔ ideal_unit_subgroup K S k ≤ ⨅ p ∈ S, (unit_subgroup K n ⊔ two_operator_vanishing_principle.submodule_group_condition_8.prime_congruence_subgroup K p k) :=
    le_iInf₂ fun p hp => sup_le_sup_left (iInf₂_le p hp) _
  rw [le_antisymm has_independent_restrictions hle]
  refine (two_operator_vanishing_principle.submodule_group_condition_8.index_iinf_eq_prod S _ ?_).le
  intro g
  obtain ⟨b, hb, -⟩ := two_operator_vanishing_principle.submodule_group_condition_8.witt_matrix_estimate S hS (fun _ => k) g (fun _ => 1)
  exact ⟨b, fun p hp => Subgroup.mem_sup_right (hb p hp)⟩

end

end Deduction_1.IdealSeries.differential_continuity_condition_2
