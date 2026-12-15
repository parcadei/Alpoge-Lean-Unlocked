module
public import P.MultivariatePolynomialCondition_M84517

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix

theorem matrix_polynomial_relation_2 : theta_equivalence_of_symplectic_criteria := by
  intro h_mem_990 hT hC g
  obtain ⟨K, hK, h_mem_990⟩ := h_mem_990 g
  obtain ⟨K₂, hK₂, hT'⟩ := hT g 2 le_rfl
  refine ⟨2 * K * K₂, by positivity, fun M hM height_ratio_le τ₁ τ₂ h₁ h₂ h_loc_758 z => ?_⟩
  obtain ⟨γ, hγ, hcong, hτ⟩ := h_mem_990 M hM (dvd_trans ⟨K₂, rfl⟩ height_ratio_le) τ₁ τ₂ h₁ h₂ h_loc_758
  have h_ne_209 : 2 ∣ M := dvd_trans ⟨K * K₂, by ring⟩ height_ratio_le
  obtain ⟨ε, h_loc_4254, h_arg_5293⟩ := hT' M hM (dvd_trans ⟨2 * K, by ring⟩ height_ratio_le) h_ne_209 γ hγ hcong
  obtain ⟨A, h, hh, hθ⟩ := h_arg_5293 τ₁ h₁
  obtain ⟨κ, hκ, h_loc_8836⟩ := h_loc_758
  subst hτ
  have key : ∀ c, h 0 * ε c = κ := by
    intro c
    obtain ⟨c', h_loc_19963, eva_108⟩ := hC g M τ₁ c hM h_ne_209 h₁
    have e₁ := congrFun h_loc_8836 c'
    have e₂ := hθ 0 c'
    rw [mulVec_zero] at e₂
    simp only [theta_value_at_level, Pi.smul_apply, smul_eq_mul] at e₁ eva_108
    rw [h_loc_4254 c c' h_loc_19963]
    apply mul_right_cancel₀ eva_108
    rw [← e₁, e₂]
  refine ⟨A *ᵥ z, h z * (κ / h 0), mul_ne_zero (hh z) (div_ne_zero hκ (hh 0)), ?_⟩
  funext c
  simp only [theta_coordinates, Pi.smul_apply, smul_eq_mul]
  rw [hθ z c, ← key c]
  field_simp [hh 0]

end w_arith.AbelianHeights_1
