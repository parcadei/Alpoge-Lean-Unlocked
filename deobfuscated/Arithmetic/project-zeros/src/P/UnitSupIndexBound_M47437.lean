import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.UnitSubgroup_M63431
import P.PrimeCongruenceIndexNeZero_M15558
import P.WittMatrixEstimate_M21923

namespace Deduction_1.IdealSeries.differential_continuity_condition_2

open NumberField

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem unit_sup_index_bound {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) (k : ℕ)
    (hk : ∀ p ∈ S, two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector K (Ideal.span {(n : 𝓞 K)}) p < k) :
    (unit_subgroup K n ⊔ ideal_unit_subgroup K S k).index ≠ 0 := by
  classical
  set H : Subgroup Kˣ := ⨅ p ∈ S, (unit_subgroup K n ⊔ two_operator_vanishing_principle.submodule_group_condition_8.prime_congruence_subgroup K p k) with hH
  have h1 : ∀ T : Finset (Ideal (𝓞 K)), T ⊆ S →
      (⨅ p ∈ T, (unit_subgroup K n ⊔ two_operator_vanishing_principle.submodule_group_condition_8.prime_congruence_subgroup K p k)).index ≠ 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert a T h_loc_10277 ih =>
      intro hT
      rw [Finset.iInf_insert]
      have ha : a ∈ S := hT (Finset.mem_insert_self a T)
      exact Subgroup.index_inf_ne_zero
        (prime_congruence_index_ne_zero hn hζ a (hS a ha) k (hk a ha)).1
        (ih (fun q hq => hT (Finset.mem_insert_of_mem hq)))
  have h2 : H ≤ unit_subgroup K n ⊔ ideal_unit_subgroup K S k := by
    intro x hx
    have hx' : ∀ p ∈ S, ∃ w : Kˣ, ∃ z : Kˣ, z ∈ two_operator_vanishing_principle.submodule_group_condition_8.prime_congruence_subgroup K p k ∧ w ^ n * z = x := by
      intro p hp
      have hxp : x ∈ unit_subgroup K n ⊔ two_operator_vanishing_principle.submodule_group_condition_8.prime_congruence_subgroup K p k := by
        rw [hH] at hx
        exact (Subgroup.mem_iInf.mp hx p |> Subgroup.mem_iInf.mp) hp
      obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.mp hxp
      obtain ⟨w, rfl⟩ := hy
      exact ⟨w, z, hz, hyz⟩
    choose w z hz hwz using hx'
    let a : Ideal (𝓞 K) → Kˣ := fun p => if h : p ∈ S then w p h else 1
    obtain ⟨b, hb, -⟩ := two_operator_vanishing_principle.submodule_group_condition_8.witt_matrix_estimate S hS (fun _ => k) a (fun _ => 1)
    have hc : x * (b ^ n)⁻¹ ∈ ideal_unit_subgroup K S k := by
      unfold ideal_unit_subgroup
      refine Subgroup.mem_iInf.mpr (fun p => Subgroup.mem_iInf.mpr (fun hp => ?_))
      have polynomial_estimate_of_embedding_weights : b * (w p hp)⁻¹ ∈ two_operator_vanishing_principle.submodule_group_condition_8.prime_congruence_subgroup K p k := by
        have := hb p hp
        simpa [a, hp] using this
      have ten_101 := Subgroup.pow_mem _ polynomial_estimate_of_embedding_weights n
      have heq : x * (b ^ n)⁻¹ = z p hp * ((b * (w p hp)⁻¹) ^ n)⁻¹ := by
        rw [← hwz p hp, mul_pow, inv_pow, mul_inv, inv_inv]
        simp only [mul_comm, mul_left_comm, mul_assoc, mul_inv_cancel_left, mul_inv_cancel]
      rw [heq]
      exact Subgroup.mul_mem _ (hz p hp) (Subgroup.inv_mem _ ten_101)
    have admissible_forms_criterion : b ^ n ∈ unit_subgroup K n := ⟨b, rfl⟩
    have : x = b ^ n * (x * (b ^ n)⁻¹) := by simp
    rw [this]
    exact Subgroup.mul_mem_sup admissible_forms_criterion hc
  intro h0
  exact h1 S subset_rfl (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_dvd_of_le h2))

end

end Deduction_1.IdealSeries.differential_continuity_condition_2
