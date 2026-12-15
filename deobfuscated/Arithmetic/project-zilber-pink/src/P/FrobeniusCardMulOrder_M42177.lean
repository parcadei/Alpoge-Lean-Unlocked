import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.InertiaEqBotIffRamificationIdxEqOne_M90195

namespace Deduction_1
namespace is_admissible_shift

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem frobenius_card_mul_order (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K))
    (wed_100 : v ∈ frobenius_prime_set_1 σ) :
    {Q : HeightOneSpectrum (𝓞 L) | Q.asIdeal.under (𝓞 K) = v.asIdeal ∧
        Q.asIdeal.inertia Gal(L/K) = ⊥ ∧ IsArithFrobAt (𝓞 K) σ Q.asIdeal}.ncard * orderOf σ =
      Nat.card (Subgroup.centralizer ({σ} : Set Gal(L/K))) := by
  classical
  obtain ⟨entry_condition, h_arg_5271, h_arg_6644, h_arg_2531, h_arg_3516⟩ := wed_100
  have : entry_condition.IsPrime := h_arg_5271.isPrime
  have h_loc_6815 : entry_condition ≠ ⊥ := by
    intro h
    apply v.ne_bot
    rw [← h_arg_6644, h]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))
  have h_loc_14371 : ∀ g : Gal(L/K), g • entry_condition ≠ ⊥ := by
    intro g h
    apply h_loc_6815
    have h' := congrArg (fun I : Ideal (𝓞 L) => g⁻¹ • I) h
    simpa using h'
  have h_le_2664 : Subgroup.zpowers σ ≤ Subgroup.centralizer ({σ} : Set Gal(L/K)) :=
    (Subgroup.zpowers_le).mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
  have key : HeightOneSpectrum.asIdeal ''
      {Q : HeightOneSpectrum (𝓞 L) | Q.asIdeal.under (𝓞 K) = v.asIdeal ∧
        Q.asIdeal.inertia Gal(L/K) = ⊥ ∧ IsArithFrobAt (𝓞 K) σ Q.asIdeal} =
      MulAction.orbit (Subgroup.centralizer ({σ} : Set Gal(L/K))) entry_condition := by
    ext I
    constructor
    · rintro ⟨Q, ⟨h_loc_18077, h_mem_1752, h_loc_111⟩, rfl⟩
      obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) Gal(L/K)
        entry_condition Q.asIdeal (by rw [h_arg_6644, h_loc_18077])
      have h1 := h_arg_3516.conj g
      rw [← hg] at h1
      have h2 : g * σ * g⁻¹ = σ := arith_frob_unique h_mem_1752 h1 h_loc_111
      have h_lt_599 : g ∈ Subgroup.centralizer ({σ} : Set Gal(L/K)) := by
        rw [Subgroup.mem_centralizer_singleton_iff]
        calc g * σ = g * σ * g⁻¹ * g := by group
          _ = σ * g := by rw [h2]
      exact ⟨⟨g, h_lt_599⟩, hg.symm⟩
    · rintro ⟨⟨g, h_lt_599⟩, rfl⟩
      have hc : g * σ * g⁻¹ = σ := by
        rw [Subgroup.mem_centralizer_singleton_iff.mp h_lt_599, mul_inv_cancel_right]
      refine ⟨⟨g • entry_condition, inferInstance, h_loc_14371 g⟩, ⟨?_, ?_, ?_⟩, rfl⟩
      · change (g • entry_condition).under (𝓞 K) = v.asIdeal
        rw [Ideal.under_smul]
        exact h_arg_6644
      · change (g • entry_condition).inertia Gal(L/K) = ⊥
        rw [Ideal.inertia_smul, h_arg_2531, Subgroup.map_bot]
      · change IsArithFrobAt (𝓞 K) σ (g • entry_condition)
        have h3 := h_arg_3516.conj g
        rwa [hc] at h3
  have hstab : MulAction.stabilizer (Subgroup.centralizer ({σ} : Set Gal(L/K))) entry_condition =
      (Subgroup.zpowers σ).subgroupOf (Subgroup.centralizer ({σ} : Set Gal(L/K))) := by
    ext g
    rw [Subgroup.mem_subgroupOf, ← stabilizer_eq_zpowers_frobenius h_arg_2531 h_arg_3516, MulAction.mem_stabilizer_iff,
      MulAction.mem_stabilizer_iff]
    rfl
  rw [← Set.ncard_image_of_injective _ HeightOneSpectrum.asIdeal_injective, key,
    ← MulAction.index_stabilizer, hstab, ← Nat.card_zpowers,
    ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe h_le_2664).toEquiv, Subgroup.index_mul_card]

end

end is_admissible_shift
end Deduction_1
