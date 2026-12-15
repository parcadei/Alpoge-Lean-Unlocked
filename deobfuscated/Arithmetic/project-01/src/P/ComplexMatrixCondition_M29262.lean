module
public import P.NumberFieldDifferentialCondition_M52630

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

private lemma theta_value_eq_zero_of_twist {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {σ : Der_100 g M ≃ Der_100 g M} {ε : Der_100 g M → ℂ}
    (hε : ∀ c, ‖ε c‖ = 1) (h : ∀ c, ε c * theta_value_at_level M τ (σ c) = 0) (c : Der_100 g M) :
    theta_value_at_level M τ c = 0 := by
  have eva_108 : ε (σ.symm c) ≠ 0 := by
    intro h0
    have := hε (σ.symm c)
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have := h (σ.symm c)
  rw [Equiv.apply_symm_apply] at this
  exact (mul_eq_zero.mp this).resolve_left eva_108

theorem complex_matrix_condition_22 : arithmetic_differential_condition := by
  intro g M τ σ ε v κ b₀ hb₀ hε hb wed_100 hκ
  subst hκ
  have h : ∀ c, ε c * theta_value_at_level M τ (σ c) = 0 := fun c => by
    simpa using congrFun wed_100 c
  have hsup : (⨆ c, ‖theta_value_at_level M τ c‖) = 0 := by
    simp only [theta_value_eq_zero_of_twist hε h, norm_zero, Real.iSup_const_zero]
  rw [hsup] at hb
  norm_num at hb
  linarith

end w_arith.AbelianHeights_1
