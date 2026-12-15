module
public import P.PeriodSumEqOfLatticeEq_M35214
public import P.ScaledPeriodGTwoEqEisenstein_M84541

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane

theorem j_invariant_of_scaled_lattice {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : is_period_pair W L) {τ : ℍ} {μ : ℂ} (hμ : μ ≠ 0)
    (h : L.lattice = (period_pair_of_scale τ μ hμ).lattice) : W.c₄ ^ 3 / W.Δ = modular_discriminant τ := by
  obtain ⟨h₂, h₃⟩ := hL
  have hP : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  have hD : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  have hg₂ : L.g₂ = (period_pair_of_scale τ μ hμ).g₂ := by
    rw [PeriodPair.g₂, PeriodPair.g₂, period_sum_eq_of_lattice_eq h]
  have hg₃ : L.g₃ = (period_pair_of_scale τ μ hμ).g₃ := by
    rw [PeriodPair.g₃, PeriodPair.g₃, period_sum_eq_of_lattice_eq h]
  have hc₄ : W.c₄ = (2 * (Real.pi : ℂ)) ^ 4 * ModularForm.E₄ τ / μ ^ 4 := by
    have := h₂.symm.trans (hg₂.trans (scaled_period_g_two_eq_eisenstein τ μ hμ))
    field_simp at this ⊢
    linear_combination this
  have h_loc_21644 : W.c₆ = (2 * (Real.pi : ℂ)) ^ 6 * ModularForm.E₆ τ / μ ^ 6 := by
    have := h₃.symm.trans (hg₃.trans (scaled_period_g_three_eq_eisenstein τ μ hμ))
    field_simp at this ⊢
    linear_combination this
  have hΔ : W.Δ = (2 * (Real.pi : ℂ)) ^ 12 * ModularForm.discriminant τ / μ ^ 12 := by
    apply mul_left_cancel₀ (by norm_num : (1728 : ℂ) ≠ 0)
    rw [W.c_relation, hc₄, h_loc_21644, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    field_simp
  rw [modular_discriminant, hc₄, hΔ]
  field_simp

end Corollaries_1
