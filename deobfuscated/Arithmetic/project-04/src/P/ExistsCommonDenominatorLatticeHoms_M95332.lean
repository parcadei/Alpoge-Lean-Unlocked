module
public import P.RootRelationSubgroup_M82107
public import P.ExistsPeriodLatticeMultiplier_M16274
public import P.ExistsScaledPeriodPair_M58944

@[expose] public section

namespace Corollaries_1

theorem exists_common_denominator_lattice_homs {L₁ L₂ : PeriodPair} {ω : ℂ}
    (hω : ∀ γ ∈ root_relation_subgroup L₁ L₁, ∃ a b : ℤ, γ = a + b * ω) {β₀ : ℂ}
    (hβ₀ : β₀ ∈ root_relation_subgroup L₁ L₂) (h_arg_8225 : β₀ ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ β ∈ root_relation_subgroup L₁ L₂, ∃ a b : ℤ, (N : ℂ) * β = (a + b * ω) * β₀ := by
  obtain ⟨L', hL', -⟩ := exists_scaled_period_pair L₂ h_arg_8225
  obtain ⟨N, hN, h_loc_4797⟩ := exists_period_lattice_multiplier (L := L₁) (L' := L') fun z hz ↦
    (hL' z).mpr (hβ₀ z hz)
  refine ⟨N, hN, fun β hβ ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := hω (N * β / β₀) fun z hz ↦ by
    have hmem : β * z / β₀ ∈ L'.lattice := (hL' _).mpr (by
      rw [mul_div_cancel₀ _ h_arg_8225]; exact hβ z hz)
    have := h_loc_4797 _ hmem
    rwa [show (N : ℂ) * β / β₀ * z = N * (β * z / β₀) by ring]
  refine ⟨a, b, ?_⟩
  rw [← hab]
  field_simp

end Corollaries_1
