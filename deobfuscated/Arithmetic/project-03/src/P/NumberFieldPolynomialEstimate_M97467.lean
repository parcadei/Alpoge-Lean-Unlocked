module
public import P.ExtensionDegreeBudget_M35475
public import P.FinitePlaceVectorValueNonneg_M79316
public import P.FormHeightNonneg_M52458

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

theorem number_field_polynomial_estimate_47 : number_field_polynomial_condition_154 := by
  intro K _ _ e P hP k
  set x : Fin (e + 1) → ℤ := fun j => k ^ (j : ℕ) with hx
  have hx0 : x ≠ 0 := fun h => by simpa [hx] using congrFun h 0
  have hsum : P.eval (k : K) = ∑ j : Fin (e + 1), P.coeff j * ((x j : ℤ) : K) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
    simp only [hx, Int.cast_pow]
    exact (Fin.sum_univ_eq_sum_range (fun i => P.coeff i * (k : K) ^ i) (e + 1)).symm
  have h_loc_22623 : formHeight_1 ![P.eval (k : K)] ≤
      formHeight_1 (fun j : Fin (e + 1) => P.coeff j) + Real.log (((e + 1 : ℕ) : ℝ) * integer_vector_height x) := by
    rw [hsum]
    exact linear_independence_condition_holds_1 K (e + 1) _ x hx0
  have hk : 0 ≤ |(k : ℝ)| := abs_nonneg _
  have hsup : integer_vector_height x ≤ (|(k : ℝ)| + 1) ^ e := by
    unfold integer_vector_height
    refine ciSup_le fun j => ?_
    simp only [hx, Int.cast_pow, abs_pow]
    calc |(k : ℝ)| ^ (j : ℕ) ≤ (|(k : ℝ)| + 1) ^ (j : ℕ) := pow_le_pow_left₀ hk (by linarith) _
      _ ≤ (|(k : ℝ)| + 1) ^ e := pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp j.isLt)
  have h_loc_4243 : 1 ≤ integer_vector_height x := one_le_integer_vector_height x hx0
  have exh_100 : Real.log (((e + 1 : ℕ) : ℝ) * integer_vector_height x) ≤
      e * Real.log (|(k : ℝ)| + 1) + Real.log ((e : ℝ) + 1) := by
    have he : (0 : ℝ) < ((e + 1 : ℕ) : ℝ) := by positivity
    have h1 : Real.log (integer_vector_height x) ≤ Real.log ((|(k : ℝ)| + 1) ^ e) :=
      Real.log_le_log (by linarith) hsup
    rw [Real.log_pow] at h1
    rw [Real.log_mul he.ne' (by linarith)]
    push_cast
    linarith
  linarith

end w_arith.Roth_1.Subspace_1
