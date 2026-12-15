module
public import P.ExistsInvariantLeftIdentity_M93393

@[expose] public section

namespace w_arith.exists_symplectic_action_with_shift.DifferentialExactness

theorem number_field_integral_bound_4 : number_field_integral_condition_2 := by
  intro a lam n W hW ha hn
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have han := abs_le.1 ha
  have homogeneous_pred : 0 < lam := by
    by_contra hl
    push_neg at hl
    nlinarith [abs_nonneg a]
  have h1 := Int.floor_le (a / lam)
  have h2 := Int.lt_floor_add_one (a / lam)
  have height_linear_forms_le : a / lam < W := (div_lt_iff₀ homogeneous_pred).2 (by linarith [han.2])
  have hlo : -(W : ℝ) < a / lam := (lt_div_iff₀ homogeneous_pred).2 (by linarith [han.1])
  refine ⟨⌊a / lam⌋, ?_, ?_, ?_⟩
  · have e1 : (⌊a / lam⌋ : ℝ) < W := lt_of_le_of_lt h1 height_linear_forms_le
    have e2 : -(W : ℝ) - 1 < ⌊a / lam⌋ := by linarith
    have h_loc_19995 : ⌊a / lam⌋ < (W : ℤ) := by exact_mod_cast e1
    have h_loc_9570 : -(W : ℤ) - 1 < ⌊a / lam⌋ := by exact_mod_cast e2
    rw [abs_le]
    constructor <;> omega
  · have := (le_div_iff₀ homogeneous_pred).1 h1
    linarith
  · have := (div_lt_iff₀ homogeneous_pred).1 h2
    linarith

end w_arith.exists_symplectic_action_with_shift.DifferentialExactness
