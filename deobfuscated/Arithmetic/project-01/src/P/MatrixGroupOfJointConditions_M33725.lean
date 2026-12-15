module
public import P.MatrixGroupCondition_M75400

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix

theorem matrix_group_of_joint_conditions (hL : matrix_group_condition_2)
    (hN : matrix_group_condition) : theta_multiplier_sq_mul_det_eq_one := by
  intro g
  obtain ⟨K₁, hK₁, hL'⟩ := hL g
  obtain ⟨K₂, hK₂, hN'⟩ := hN g
  refine ⟨K₁ * K₂, Nat.mul_pos hK₁ hK₂, fun M hM height_ratio_le γ hγ hcong τ hτ A h hθ => ?_⟩
  obtain ⟨hunit, rfl⟩ :=
    hL' M hM (dvd_trans (Dvd.intro K₂ rfl) height_ratio_le) γ hγ hcong τ hτ A h hθ
  have h0 := hN' M hM (dvd_trans (Dvd.intro_left K₁ rfl) height_ratio_le) γ hγ hcong τ hτ _ h hθ
  rw [h0, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv', mul_inv_cancel₀ hunit.ne_zero]

end w_arith.AbelianHeights_1
