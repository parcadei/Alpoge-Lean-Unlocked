module
public import P.ConjugateProjectorIntertwining_M38376

@[expose] public section

noncomputable section
namespace com_125
namespace FiniteExponentialSum_1

theorem projector_weight_le_one (A α : ℕ) (x : ℝ) : conjugate_projector_intertwining A α x ≤ 1 := min_le_left _ _

theorem projector_zero (A α : ℕ) : conjugate_projector_intertwining A α 0 = 0 := by
  unfold conjugate_projector_intertwining
  rw [mul_zero, zero_sub, max_eq_right (by have : (0 : ℝ) ≤ α := Nat.cast_nonneg α; linarith), min_eq_right zero_le_one]

theorem measurable_projector_comp (A α : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) : Measurable fun μ => conjugate_projector_intertwining A α (φ μ) := by
  unfold conjugate_projector_intertwining
  exact measurable_const.min (((measurable_const.mul hφ).sub measurable_const).max measurable_const)

end FiniteExponentialSum_1
end com_125
