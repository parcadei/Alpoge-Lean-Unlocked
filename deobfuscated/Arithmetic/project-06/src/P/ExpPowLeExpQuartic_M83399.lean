import P.ReducedPeriodMatrix_M04187
import P.MulPowLeOfMulLe_M16000

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open NumberField Module
open AbcStatement_1 (ht)

namespace integral_generator_condition_2

theorem mul_height_le_exp_of_height_bound {E : Type} [Field E] [NumberField E] {N : ℕ} {h : ℝ} (hd : finrank ℚ E ≤ N)
    (h0 : 0 ≤ h) {x : E} (hx : ht x ≤ h) : Height.mulHeight₁ x ≤ Real.exp (N * h) := by
  rw [← Real.exp_log (Height.mulHeight₁_pos x), ← Height.logHeight₁_eq_log_mulHeight₁]
  apply Real.exp_le_exp.2
  rw [ht, div_le_iff₀ (by exact_mod_cast Module.finrank_pos)] at hx
  have : (finrank ℚ E : ℝ) * h ≤ N * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) h0
  linarith

theorem exp_pow_le_exp_quartic {N k : ℕ} {h : ℝ} (h0 : 0 ≤ h) (hk : k ≤ N + 1) :
    Real.exp (N * h) ^ k ≤ Real.exp ((N + 2) ^ 4 * h) := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  have hn : k * N ≤ (N + 2) ^ 4 :=
    calc k * N ≤ (N + 2) * (N + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = (N + 2) ^ 2 := (sq _).symm
      _ ≤ (N + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hr : ((k * N : ℕ) : ℝ) ≤ ((N + 2) ^ 4 : ℕ) := by exact_mod_cast hn
  push_cast at hr
  calc (k : ℝ) * (N * h) = (k * N) * h := by ring
    _ ≤ (N + 2) ^ 4 * h := mul_le_mul_of_nonneg_right hr h0

end integral_generator_condition_2

open integral_generator_condition_2 in
theorem integral_generator_property : integral_generator_condition_2 := by
  intro E _ _ N h y hd hy h1 hyh
  classical
  have h0 : (0 : ℝ) ≤ h := by linarith
  set R : ℝ := Real.exp (N * h) with h_loc_18331
  have hR1 : 1 ≤ R := Real.one_le_exp (by positivity)
  have hmul : ∀ x ∈ y, Height.mulHeight₁ x ≤ R := fun x hx => mul_height_le_exp_of_height_bound hd h0 (hyh x hx)
  have hconj : ∀ x ∈ y, ∀ τ : E →+* ℂ, ‖τ x‖ ≤ R := fun x hx τ =>
    (w_arith.V.CoprimeSumHypotheses.dedekind_extension_property.norm_embedding_le_mul_height_one x τ).trans (hmul x hx)
  choose mem_succ_of_bounded_iteration h_le_8679 h_arg_3084 h_arg_6192 using fun x : E => NumberField.exists_nat_le_mulHeight₁ x
  set D : ℕ := ∏ x ∈ y, mem_succ_of_bounded_iteration x with h_arg_1973
  have hD0 : 0 < D := Finset.prod_pos fun x _ => Nat.pos_of_ne_zero (h_le_8679 x)
  have h_le_487 : (D : ℝ) ≤ R ^ N := by
    rw [h_arg_1973, Nat.cast_prod]
    calc ∏ x ∈ y, (mem_succ_of_bounded_iteration x : ℝ) ≤ ∏ _x ∈ y, R :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun x hx => (h_arg_3084 x).trans (hmul x hx)
      _ = R ^ y.card := Finset.prod_const R
      _ ≤ R ^ N := pow_le_pow_right₀ hR1 hy
  refine ⟨D, hD0, ?_, fun x hx => ⟨?_, fun τ => ?_⟩⟩
  ·
    have hlt_101 : (0 : ℝ) < D := by exact_mod_cast hD0
    rw [← Real.exp_le_exp, Real.exp_log hlt_101]
    exact h_le_487.trans (exp_pow_le_exp_quartic h0 (by omega))
  ·
    rw [h_arg_1973, ← Finset.mul_prod_erase y mem_succ_of_bounded_iteration hx, Nat.cast_mul, mul_comm (mem_succ_of_bounded_iteration x : E), mul_assoc]
    have hi : IsIntegral ℤ (((∏ x' ∈ y.erase x, mem_succ_of_bounded_iteration x' : ℕ) : ℤ) : E) := isIntegral_algebraMap
    push_cast at hi ⊢
    exact hi.mul (h_arg_6192 x)
  ·
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    calc (D : ℝ) * ‖τ x‖ ≤ R ^ N * R := mul_le_mul h_le_487 (hconj x hx τ) (norm_nonneg _) (by positivity)
      _ = R ^ (N + 1) := (pow_succ R N).symm
      _ ≤ Real.exp ((N + 2) ^ 4 * h) := exp_pow_le_exp_quartic h0 le_rfl

end w_arith.V.number_field_polynomial_2
