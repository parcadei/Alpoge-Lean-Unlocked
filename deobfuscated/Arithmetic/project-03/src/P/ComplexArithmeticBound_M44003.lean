module
public import P.ComplexLevelCoefficient_M43957

@[expose] public section

namespace w_arith.AbelianHeights_1

private lemma complex_sum_eq_of_real_sum {g : ℕ} (M k : ℕ) (c : Der_100 g M) :
    (∑ j, ((c.1 j : ℕ) : ℂ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℂ) / M) =
      ((∑ j, ((c.1 j : ℕ) : ℝ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  push_cast
  rfl

private lemma norm_phase_eq_one {g : ℕ} (M k : ℕ) (c : Der_100 g M) :
    ‖rank_condition_coefficient M k c‖ = 1 := by
  rw [rank_condition_coefficient, complex_sum_eq_of_real_sum]
  set r : ℝ := ∑ j, ((c.1 j : ℕ) : ℝ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℝ) / M
  have h : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma shift_derivation_index_one {g M : ℕ} (hM : 0 < M) (c : Der_100 g M) :
    shift_derivation_index hM 1 c = c := by
  refine Prod.ext rfl ?_
  funext j
  exact Fin.ext (by simp [shift_derivation_index, Nat.mod_eq_of_lt (c.2 j).isLt])

private lemma rank_condition_coefficient_one {g M : ℕ} (c : Der_100 g M) : rank_condition_coefficient M 1 c = 1 := by
  have h : ∀ j, ((c.2 j : ℕ) / M : ℕ) = 0 := fun j => Nat.div_eq_of_lt (c.2 j).isLt
  simp [rank_condition_coefficient, h]

theorem complex_arithmetic_bound : level_coefficient_degree_condition :=
  fun _ _ hM k => ⟨norm_phase_eq_one _ k, shift_derivation_index_one hM, rank_condition_coefficient_one⟩

end w_arith.AbelianHeights_1
