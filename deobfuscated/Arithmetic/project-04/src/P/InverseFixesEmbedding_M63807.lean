module
public import P.RootRelationSubgroup_M82107

@[expose] public section

namespace Corollaries_1

private lemma quadratic_root_ne_conjugate {ω : ℂ} {t n : ℤ} (h_loc_7827 : ω ^ 2 = t * ω - n)
    (ht : t ^ 2 < 4 * n) : ω ≠ t - ω := by
  intro h
  have h0 : ((t ^ 2 - 4 * n : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (2 * ω - t) * h - 4 * h_loc_7827
  have : t ^ 2 - 4 * n = 0 := by exact_mod_cast h0
  omega

private lemma inverse_fixes_embedding {F : Type} [Field F] {σ : F →+* ℂ} {τ : ℂ ≃+* ℂ}
    (hτ : (τ : ℂ →+* ℂ).comp σ = σ) : (τ.symm : ℂ →+* ℂ).comp σ = σ := by
  ext x
  have h : τ (σ x) = σ x := by simpa using RingHom.congr_fun hτ x
  simpa using τ.symm_apply_eq.mpr h.symm

private lemma trans_fixes_embedding {F : Type} [Field F] {σ : F →+* ℂ} {τ ρ : ℂ ≃+* ℂ}
    (hτ : (τ : ℂ →+* ℂ).comp σ = σ) (hρ : (ρ : ℂ →+* ℂ).comp σ = σ) :
    ((τ.trans ρ : ℂ ≃+* ℂ) : ℂ →+* ℂ).comp σ = σ := by
  ext x
  have h1 : τ (σ x) = σ x := by simpa using RingHom.congr_fun hτ x
  have h2 : ρ (σ x) = σ x := by simpa using RingHom.congr_fun hρ x
  simp [h1, h2]

theorem lattice_hom_module_of_complex_multiplication {F : Type} [Field F] (σ : F →+* ℂ) {L₁ L₂ : PeriodPair} {ω : ℂ}
    {t n : ℤ} (h_loc_7827 : ω ^ 2 = t * ω - n) (ht : t ^ 2 < 4 * n)
    (h_mem_2007 : ∀ β ∈ root_relation_subgroup L₁ L₂, β * ω ∈ root_relation_subgroup L₁ L₂) {β₀ : ℂ}
    (hβ₀ : β₀ ∈ root_relation_subgroup L₁ L₂) (h_arg_8225 : β₀ ≠ 0)
    (hH : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ →
      ∀ β ∈ root_relation_subgroup L₁ L₂, τ β ∈ root_relation_subgroup L₁ L₂)
    (hω : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω ∨ τ ω = t - ω)
    (standard_coordinate_data : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω → ∀ β ∈ root_relation_subgroup L₁ L₂, τ β = β) :
    ∃ x ∈ root_relation_subgroup L₁ L₂, x ≠ 0 ∧ ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ x = x := by
  by_cases szp_100 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω
  · exact ⟨β₀, hβ₀, h_arg_8225, fun τ hτ => standard_coordinate_data τ hτ (szp_100 τ hτ) β₀ hβ₀⟩
  simp only [not_forall] at szp_100
  obtain ⟨τ₁, hτ₁, h_arg_13031⟩ := szp_100
  have eva_108 := quadratic_root_ne_conjugate h_loc_7827 ht
  have h_loc_24141 : τ₁ ω = t - ω := (hω τ₁ hτ₁).resolve_left h_arg_13031
  have homogeneous_component_mem_move : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = t - ω →
      ∀ β ∈ root_relation_subgroup L₁ L₂, τ β = τ₁ β := by
    intro τ hτ h_loc_23833 β hβ
    have hfix : (τ.trans τ₁.symm) ω = ω := by
      rw [RingEquiv.trans_apply, RingEquiv.symm_apply_eq, h_loc_23833, h_loc_24141]
    have := standard_coordinate_data _ (trans_fixes_embedding hτ (inverse_fixes_embedding hτ₁)) hfix β hβ
    rwa [RingEquiv.trans_apply, RingEquiv.symm_apply_eq] at this
  have hinv : ∀ β ∈ root_relation_subgroup L₁ L₂, τ₁ (τ₁ β) = β := by
    intro β hβ
    have hfix : (τ₁.trans τ₁) ω = ω := by
      rw [RingEquiv.trans_apply, h_loc_24141, map_sub, map_intCast, h_loc_24141]
      ring
    simpa using standard_coordinate_data _ (trans_fixes_embedding hτ₁ hτ₁) hfix β hβ
  have hsum : ∀ β ∈ root_relation_subgroup L₁ L₂, β + τ₁ β ∈ root_relation_subgroup L₁ L₂ ∧
      ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ (β + τ₁ β) = β + τ₁ β := by
    intro β hβ
    have hβ' := hH τ₁ hτ₁ β hβ
    refine ⟨add_mem hβ hβ', fun τ hτ => ?_⟩
    rcases hω τ hτ with h_loc_23833 | h_loc_23833
    · rw [map_add, standard_coordinate_data τ hτ h_loc_23833 β hβ, standard_coordinate_data τ hτ h_loc_23833 _ hβ']
    · rw [map_add, homogeneous_component_mem_move τ hτ h_loc_23833 β hβ, homogeneous_component_mem_move τ hτ h_loc_23833 _ hβ', hinv β hβ, add_comm]
  by_cases h0 : β₀ + τ₁ β₀ = 0
  · have h_loc_8199 := h_mem_2007 β₀ hβ₀
    obtain ⟨hmem, hfix⟩ := hsum _ h_loc_8199
    refine ⟨_, hmem, ?_, hfix⟩
    have h_loc_15369 : τ₁ β₀ = -β₀ := by linear_combination h0
    rw [map_mul, h_loc_15369, h_loc_24141]
    have h2 : (2 : ℂ) * ω - t ≠ 0 := fun h => eva_108 (by linear_combination h)
    have : β₀ * ω + -β₀ * (t - ω) = β₀ * (2 * ω - t) := by ring
    rw [this]
    exact mul_ne_zero h_arg_8225 h2
  · obtain ⟨hmem, hfix⟩ := hsum _ hβ₀
    exact ⟨_, hmem, h0, hfix⟩

end Corollaries_1
