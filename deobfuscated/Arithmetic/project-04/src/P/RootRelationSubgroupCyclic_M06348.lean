module
public import P.RootRelationSubgroup_M82107
public import P.ExistsPeriodLatticeMultiplier_M16274
public import P.ExistsScaledPeriodPair_M58944

@[expose] public section

namespace Corollaries_1

theorem root_relation_subgroup_cyclic {L₁ L₂ : PeriodPair}
    (product_index_transfer : ∀ γ : ℂ, (∀ ω ∈ L₁.lattice, γ * ω ∈ L₁.lattice) → ∃ n : ℤ, γ = n) {α : ℂ}
    (hα : α ∈ root_relation_subgroup L₁ L₂) (hα0 : α ≠ 0) :
    ∃ β₀ ∈ root_relation_subgroup L₁ L₂, β₀ ≠ 0 ∧ ∀ β ∈ root_relation_subgroup L₁ L₂, ∃ n : ℤ, β = n * β₀ := by
  obtain ⟨L', hL', -⟩ := exists_scaled_period_pair L₂ hα0
  obtain ⟨n, hn, four_mul_sq_le_size⟩ := exists_period_lattice_multiplier (L := L₁) (L' := L') fun ω hω ↦
    (hL' ω).mpr (hα ω hω)
  have form_nonneg_of_mem : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set u : ℂ := α / n with hu
  have hu0 : u ≠ 0 := div_ne_zero hα0 form_nonneg_of_mem
  have hint : ∀ β ∈ root_relation_subgroup L₁ L₂, ∃ k : ℤ, β = k * u := by
    intro β hβ
    obtain ⟨k, hk⟩ := product_index_transfer (n * β / α) fun ω hω ↦ by
      have hmem : β * ω / α ∈ L'.lattice := (hL' _).mpr (by
        rw [mul_div_cancel₀ _ hα0]; exact hβ ω hω)
      have := four_mul_sq_le_size _ hmem
      rwa [show (n : ℂ) * β / α * ω = n * (β * ω / α) by ring]
    refine ⟨k, ?_⟩
    rw [← hk, hu]
    field_simp
  let f : ℤ →+ ℂ := (AddMonoidHom.mulRight u).comp (Int.castAddHom ℂ)
  have hf : ∀ k : ℤ, f k = k * u := fun k ↦ rfl
  obtain ⟨k₀, hk₀⟩ := Int.subgroup_cyclic ((root_relation_subgroup L₁ L₂).comap f)
  rw [← AddSubgroup.zmultiples_eq_closure] at hk₀
  have h_mem_1468 : k₀ ∈ (root_relation_subgroup L₁ L₂).comap f := hk₀ ▸ AddSubgroup.mem_zmultiples k₀
  refine ⟨k₀ * u, by simpa [hf] using h_mem_1468, ?_, ?_⟩
  · refine mul_ne_zero ?_ hu0
    rintro h0
    have h_loc_17029 : (n : ℤ) ∈ (root_relation_subgroup L₁ L₂).comap f := by
      rw [AddSubgroup.mem_comap, hf]
      have : ((n : ℤ) : ℂ) * u = α := by rw [hu]; push_cast; field_simp
      rwa [this]
    rw [hk₀, Int.cast_eq_zero.mp h0, AddSubgroup.mem_zmultiples_iff] at h_loc_17029
    obtain ⟨m, hm⟩ := h_loc_17029
    simp at hm
    omega
  · intro β hβ
    obtain ⟨k, rfl⟩ := hint β hβ
    have h_mem_907 : k ∈ (root_relation_subgroup L₁ L₂).comap f := by simpa [hf] using hβ
    rw [hk₀, AddSubgroup.mem_zmultiples_iff] at h_mem_907
    obtain ⟨m, rfl⟩ := h_mem_907
    exact ⟨m, by push_cast [smul_eq_mul]; ring⟩

end Corollaries_1
