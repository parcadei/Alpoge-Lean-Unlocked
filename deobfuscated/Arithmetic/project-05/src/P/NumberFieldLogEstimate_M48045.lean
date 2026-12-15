module
public import P.BoundedIntegralPolynomialData_M73293

@[expose] public section

namespace Corollaries_1

open NumberField Module Height AbcStatement_1

theorem number_field_log_estimate_14 : nat_cast_height_le_log_succ := by
  intro F _ _ n
  have hd : (0 : ℝ) < finrank ℚ F := mod_cast finrank_pos
  have hsum := logHeight₁_sum_le (K := F) (Finset.range n) fun _ ↦ 1
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, logHeight₁_one,
    mul_zero, add_zero, totalWeight_eq_finrank] at hsum
  rw [ht, div_le_iff₀ hd, mul_comm]
  refine hsum.trans (mul_le_mul_of_nonneg_left ?_ hd.le)
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · exact Real.log_le_log (mod_cast hn) (by linarith)

end Corollaries_1
