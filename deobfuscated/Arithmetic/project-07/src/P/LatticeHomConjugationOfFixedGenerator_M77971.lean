module
public import P.EqZeroOfSmallNormRelation_M28826

@[expose] public section

namespace Corollaries_1

theorem lattice_hom_conjugation_of_fixed_generator {L₁ L₂ : PeriodPair} {ω : ℂ} {β₀ : ℂ}
    (hβ₀ : β₀ ∈ root_relation_subgroup L₁ L₂)
    (h_arg_8225 : β₀ ≠ 0) {N : ℕ} (hN : 0 < N)
    (h_loc_12721 : ∀ β ∈ root_relation_subgroup L₁ L₂, ∃ a b : ℤ, (N : ℂ) * β = (a + b * ω) * β₀)
    (τ : ℂ ≃+* ℂ) (h_loc_23833 : τ ω = ω)
    (h_loc_3988 : ∀ β ∈ root_relation_subgroup L₁ L₂, τ β ∈ root_relation_subgroup L₁ L₂)
    (h_mem_711 : ∀ β ∈ root_relation_subgroup L₁ L₂, τ.symm β ∈ root_relation_subgroup L₁ L₂) :
    ∃ u : ℂ, u ^ 12 = 1 ∧ ∀ β ∈ root_relation_subgroup L₁ L₂, τ β = u * β := by
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = τ β₀ / β₀ := ⟨_, rfl⟩
  have h_ne_zero_1077 : τ β₀ ≠ 0 := fun h => h_arg_8225 (τ.injective (h.trans (map_zero τ).symm))
  have hu0 : u ≠ 0 := hu ▸ div_ne_zero h_ne_zero_1077 h_arg_8225
  have h_ne_zero_351 : τ β₀ = u * β₀ := by rw [hu, div_mul_cancel₀ _ h_arg_8225]
  have h_loc_15369 : ∀ β ∈ root_relation_subgroup L₁ L₂, τ β = u * β := by
    intro β hβ
    obtain ⟨a, b, hab⟩ := h_loc_12721 β hβ
    have h1 := congrArg τ hab
    simp only [map_mul, map_add, map_natCast, map_intCast, h_loc_23833, h_ne_zero_351] at h1
    have lie_103 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    apply mul_left_cancel₀ lie_103
    linear_combination h1 - u * hab
  have h_mem_856 : ∀ β ∈ root_relation_subgroup L₁ L₂, u * β ∈ root_relation_subgroup L₁ L₂ := fun β hβ =>
    h_loc_15369 β hβ ▸ h_loc_3988 β hβ
  have h_loc_12425 : ∀ β ∈ root_relation_subgroup L₁ L₂, u⁻¹ * β ∈ root_relation_subgroup L₁ L₂ := by
    intro β hβ
    have hγ := h_mem_711 β hβ
    have h1 : β = u * τ.symm β := by rw [← h_loc_15369 _ hγ, RingEquiv.apply_symm_apply]
    have h2 : u⁻¹ * β = τ.symm β := by
      rw [eq_comm, eq_inv_mul_iff_mul_eq₀ hu0]
      exact h1.symm
    rw [h2]
    exact hγ
  have hnorm : ‖u‖ = 1 := by
    rcases lt_trichotomy ‖u‖ 1 with h | h | h
    · exact absurd (eq_zero_of_small_norm_relation h_mem_856 h hβ₀ h_arg_8225) hu0
    · exact h
    · have h' : ‖u⁻¹‖ < 1 := by
        rw [norm_inv]
        exact inv_lt_one_of_one_lt₀ h
      exact absurd (eq_zero_of_small_norm_relation h_loc_12425 h' hβ₀ h_arg_8225) (inv_ne_zero hu0)
  have hconj : u⁻¹ = (starRingEnd ℂ) u := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]
    simp
  have hs : u + u⁻¹ = ((2 * u.re : ℝ) : ℂ) := by rw [hconj, Complex.add_conj]
  have h_le_8393 : ∀ β ∈ root_relation_subgroup L₁ L₂, (u + u⁻¹) * β ∈ root_relation_subgroup L₁ L₂ := fun β hβ => by
    rw [add_mul]
    exact add_mem (h_mem_856 β hβ) (h_loc_12425 β hβ)
  obtain ⟨m, twisted_real_part_cosine_bound⟩ : ∃ m : ℤ, 2 * u.re = m := by
    refine ⟨round (2 * u.re), ?_⟩
    have hc : ∀ β ∈ root_relation_subgroup L₁ L₂,
        ((2 * u.re - round (2 * u.re) : ℝ) : ℂ) * β ∈ root_relation_subgroup L₁ L₂ := by
      intro β hβ
      have h1 : ((2 * u.re - round (2 * u.re) : ℝ) : ℂ) * β
          = (u + u⁻¹) * β - round (2 * u.re) • β := by
        rw [hs, zsmul_eq_mul]
        push_cast
        ring
      rw [h1]
      exact sub_mem (h_le_8393 β hβ) (zsmul_mem hβ _)
    have hc1 : ‖((2 * u.re - round (2 * u.re) : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have := abs_sub_round (2 * u.re)
      linarith
    have h0 := Complex.ofReal_eq_zero.1 (eq_zero_of_small_norm_relation hc hc1 hβ₀ h_arg_8225)
    linarith
  have par_101 : |(m : ℝ)| ≤ 2 := by
    rw [← twisted_real_part_cosine_bound, abs_mul, abs_two]
    have := Complex.abs_re_le_norm u
    rw [hnorm] at this
    linarith
  have hlo : -2 ≤ m := by
    have := (abs_le.1 par_101).1
    exact_mod_cast this
  have hhi : m ≤ 2 := by
    have := (abs_le.1 par_101).2
    exact_mod_cast this
  have h_loc_13741 : u ^ 2 - (m : ℂ) * u + 1 = 0 := by
    have hs' : u + u⁻¹ = (m : ℂ) := by
      rw [hs, twisted_real_part_cosine_bound]
      push_cast
      rfl
    have h1 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
    linear_combination u * hs' - h1
  refine ⟨u, ?_, h_loc_15369⟩
  interval_cases m
  · push_cast at h_loc_13741
    have h1 : u + 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h_loc_13741)
    rw [eq_neg_of_add_eq_zero_left h1]
    norm_num
  · push_cast at h_loc_13741
    linear_combination (u - 1) * (u ^ 3 + 1) * (u ^ 6 + 1) * h_loc_13741
  · push_cast at h_loc_13741
    linear_combination (u ^ 10 - u ^ 8 + u ^ 6 - u ^ 4 + u ^ 2 - 1) * h_loc_13741
  · push_cast at h_loc_13741
    linear_combination (u + 1) * (u ^ 3 - 1) * (u ^ 6 + 1) * h_loc_13741
  · push_cast at h_loc_13741
    have h1 : u - 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h_loc_13741)
    rw [sub_eq_zero.1 h1]
    norm_num

end Corollaries_1
