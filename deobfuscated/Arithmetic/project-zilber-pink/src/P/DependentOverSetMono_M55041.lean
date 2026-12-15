import Mathlib
import P.RelationWitnessCompatible_M79764
import P.FinrankAdjoinLeCardOfGaloisLabels_M51324

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.PolynomialGrowth

theorem dependent_over_set_mono_3 {R R' : ℕ} {x : ℂ} (h : is_dependent_over_set R x) (l : R ≤ R') : is_dependent_over_set R' x := by
  obtain ⟨P, p0, p1, p2, projection_eq_of_bracket_eq_zero⟩ := h
  exact ⟨P, p0, p1.trans l, fun i => (p2 i).trans (by exact_mod_cast l), projection_eq_of_bracket_eq_zero⟩

theorem scale_one_le_scale_three (R : ℕ) : A 1 R ≤ A 3 R := by
  show ack 6 R ≤ ack 6 (ack 6 (ack 6 R))
  exact ack_mono_right 6 ((lt_ack_right 6 R).le.trans (lt_ack_right 6 _).le)

theorem intermediate_field_integer_bound : intermediate_field_matrix_condition_5 := by
  intro R k z _ hf hr hz hH
  haveI := hf
  have l : (Module.finrank ℚ k : ℝ) ≤ Real.exp R :=
    (Nat.cast_le.2 hr).trans (by linarith [Real.add_one_le_exp (R : ℝ)])
  exact dependent_over_set_mono_3 (finite_scale_index.smooth_action_condition_1.P.exists_bounded_projective_scaling (finite_scale_index.smooth_action_condition_1.P.finrank_adjoin_le_card_of_galois_labels hH hz l) le_rfl) (scale_one_le_scale_three R)

end PolynomialMethods.PolynomialGrowth
