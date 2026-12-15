module
public import P.CoefficientField_M36851
public import P.ExistsCommonMatrixLevel_M71760

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix

def matrix_group_generation_condition : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      matrix_congruence_condition_2 (M * N) γ → ∃ ε : Der_100 g M → ℂ,
        (∀ c c', chart_compatible M N c c' → ε c = ε c') ∧
        ∀ τ, Siegel_1 τ → ∃ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ), (∀ z, h z ≠ 0) ∧
          ∀ z c, the_102 M (siegel_action γ τ) (A *ᵥ z) c = h z * ε c * the_102 M τ z c

theorem polynomial_relation_of_matrix_conditions (hB : differential_continuity_condition_8)
    (hE : differential_continuity_condition_23) (h_le_8207 : exists_differentiable_theta_data_lift) (h_loc_3734 : theta_lift_period_increment_constant)
    (h_loc_19655 : affine_of_constant_period_increments) (hInj : theta_equiv_implies_scaled_period_shift) (blo_104 : differential_approximation)
    (hT : matrix_group_generation_condition) (hC : exists_compatible_nonzero_theta_value) :
    theta_data_equivalence_of_period_relation := by
  intro g
  obtain ⟨K, hK, h_mem_990⟩ := exists_common_matrix_level hB hE h_le_8207 h_loc_3734 h_loc_19655 hInj blo_104 g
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
    obtain ⟨c', h_loc_19963, eva_108⟩ := hC g 2 M τ₁ c le_rfl hM h_ne_209 h₁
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
