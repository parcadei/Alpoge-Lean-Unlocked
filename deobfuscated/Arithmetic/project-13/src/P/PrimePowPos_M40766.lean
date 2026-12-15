import P.FieldRangeLeOfRatiosGenerate_M79294

noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1.BlockMatrixModel.ScaleSeparationBounds_1
open Ari_102

variable {A : MaskedCoefficientBounds} {n : ℕ} {K : BlockMatrixModel A n} (h : K.ScaleSeparationBounds_1)
include h

theorem hundred_le_scale_1 : (100 : ℝ) ≤ K.Q := by exact_mod_cast h.hundred_le_Q
theorem one_le_scale_q : (1 : ℝ) ≤ K.Q := le_trans (by norm_num) h.hundred_le_scale_1
theorem re_quadratic_form_pos : (0 : ℝ) < K.Q := one_pos.trans_le h.one_le_scale_q
theorem nat_cast_le_q : (n : ℝ) ≤ K.Q := by exact_mod_cast h.scale_error_le_fourth_pow
theorem prime_pow_pos (i : ℕ) : (0 : ℝ) < (K.Q : ℝ) ^ i := pow_pos h.re_quadratic_form_pos i
theorem one_le_relation_prime_pow (i : ℕ) : (1 : ℝ) ≤ (K.Q : ℝ) ^ i := one_le_pow₀ h.one_le_scale_q
theorem base_pow_mono {i j : ℕ} (hij : i ≤ j) : (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  pow_le_pow_right₀ h.one_le_scale_q hij
theorem mul_pow_le_of_mul_le {i j : ℕ} (hij : i < j) : 100 * (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  calc 100 * (K.Q : ℝ) ^ i ≤ K.Q * (K.Q : ℝ) ^ i :=
        mul_le_mul_of_nonneg_right h.hundred_le_scale_1 (h.prime_pow_pos i).le
    _ = (K.Q : ℝ) ^ (i + 1) := (pow_succ' _ _).symm
    _ ≤ (K.Q : ℝ) ^ j := h.base_pow_mono hij
theorem mul_pow_le_geometric_moment {i j : ℕ} (hij : i < j) : 100 * K.Q ^ i ≤ K.Q ^ j := by
  exact_mod_cast h.mul_pow_le_of_mul_le hij
theorem one_le_q_pow (i : ℕ) : 1 ≤ K.Q ^ i := by exact_mod_cast h.one_le_relation_prime_pow i
theorem eventually_one_le_scale : 1 ≤ K.J := (h.one_le_relation_prime_pow 60).trans h.scale_power_mul_succ_le
theorem scale_j_pos : 0 < K.J := one_pos.trans_le h.eventually_one_le_scale
theorem eventually_one_le_scale_1 : 1 ≤ K.lam := (h.one_le_relation_prime_pow 60).trans h.scale_product_le_lambda
theorem eventually_lambda_pos : 0 < K.lam := one_pos.trans_le h.eventually_one_le_scale_1
theorem scaled_div_pow_le {x : ℝ} (hx : 0 ≤ x) {i j : ℕ} (hij : i < j) : 100 * (x / (K.Q : ℝ) ^ j) ≤
    x / (K.Q : ℝ) ^ i := by
  rw [← mul_div_assoc, div_le_div_iff₀ (h.prime_pow_pos j) (h.prime_pow_pos i)]
  calc 100 * x * (K.Q : ℝ) ^ i = x * (100 * (K.Q : ℝ) ^ i) := by ring
    _ ≤ x * (K.Q : ℝ) ^ j := mul_le_mul_of_nonneg_left (h.mul_pow_le_of_mul_le hij) hx
theorem pow_mul_div_pow (x : ℝ) {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * (x / (K.Q : ℝ) ^ j) =
    x / (K.Q : ℝ) ^ i := by
  have h₁ := (h.prime_pow_pos a).ne'
  have h₂ := (h.prime_pow_pos i).ne'
  rw [e, pow_add]
  field_simp
omit h in
theorem scale_eq_div_pow (i : ℕ) : K.eval_append_rename_right i = K.lam / (K.Q : ℝ) ^ i := rfl
omit h in
theorem eval_zero_1 : K.eval_append_rename_right 0 = K.lam := by rw [scale_eq_div_pow, pow_zero, div_one]
theorem scale_function_pos (i : ℕ) : 0 < K.eval_append_rename_right i := div_pos h.eventually_lambda_pos (h.prime_pow_pos i)
theorem weighted_valuation_bound {i j : ℕ} (hij : i ≤ j) : K.eval_append_rename_right j ≤ K.eval_append_rename_right i :=
  div_le_div_of_nonneg_left h.eventually_lambda_pos.le (h.prime_pow_pos i) (h.base_pow_mono hij)
theorem hundred_mul_later_le_earlier {i j : ℕ} (hij : i < j) : 100 * K.eval_append_rename_right j ≤ K.eval_append_rename_right i := h.scaled_div_pow_le h.eventually_lambda_pos.le hij
theorem scale_pow_mul_shift {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * K.eval_append_rename_right j = K.eval_append_rename_right i :=
  h.pow_mul_div_pow _ e
theorem scale_mul_successor (i : ℕ) : K.Q * K.eval_append_rename_right (i + 1) = K.eval_append_rename_right i := by
  simpa using h.scale_pow_mul_shift (a := 1) (i := i) rfl
omit h in
theorem scale_product_identity (i j : ℕ) : K.eval_append_rename_right i * K.eval_append_rename_right j = K.eval_append_rename_right (i + j) * K.lam := by
  simp only [scale_eq_div_pow, pow_add]
  ring
theorem one_le_eval_append_rename_right_of_le_sixty {i : ℕ} (hi : i ≤ 60) : 1 ≤ K.eval_append_rename_right i :=
  le_trans ((one_le_div (h.prime_pow_pos 60)).2 h.scale_product_le_lambda) (h.weighted_valuation_bound hi)
theorem length_pos_1 : 0 < K.L := div_pos h.scale_j_pos (h.prime_pow_pos 13)
theorem pow_mul_length_eq_scale : (K.Q : ℝ) ^ 13 * K.L = K.J := mul_div_cancel₀ _ (h.prime_pow_pos 13).ne'
omit h in
theorem intertwine_shifted_evaluation (i : ℕ) : K.L * K.eval_append_rename_right i = K.eval_append_rename_right (i + 13) * K.J := by
  simp only [scale_eq_div_pow, BlockMatrixModel.L, pow_add]
  ring
theorem valuation_bound_le_one : K.S.trdeg_of_independent_coordinate_polynomials ≤ 1 := h.tr.1.trans ((div_le_one (h.prime_pow_pos 60)).2 (h.one_le_relation_prime_pow 60))
theorem eta_le_one : K.S.η ≤ 1 := h.tr.2.trans ((div_le_one (h.prime_pow_pos 60)).2 (h.one_le_relation_prime_pow 60))
theorem base_constant_pos : 0 < K.D₀ := h.scale_j_pos.trans_le h.low.2.2.1
theorem prime_density_constant_le : K.S.prime_density_constant ≤ K.μ := (le_mul_of_one_le_left h.prime_density_constant.1 (h.one_le_relation_prime_pow 20)).trans
    h.prime_density_constant.2.1
theorem first_scale_nonneg : 0 ≤ K.μ := h.prime_density_constant.1.trans h.prime_density_constant_le
theorem scaled_parameter_le_eta_mul_mu : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ :=
  (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h.base_constant_pos.le (h.eventually_one_le_scale_1.trans h.low.2.2.2))
      (h.prime_pow_pos 20).le).trans
    h.prime_density_constant.2.2
theorem pow_mul_scale_le : (K.Q : ℝ) ^ 20 * K.J ≤ K.μ :=
  ((mul_le_mul_of_nonneg_left h.low.2.2.1 (h.prime_pow_pos 20).le).trans h.scaled_parameter_le_eta_mul_mu).trans
    (mul_le_of_le_one_left h.first_scale_nonneg h.eta_le_one)
theorem one_le_mu : 1 ≤ K.μ := (one_le_mul_of_one_le_of_one_le (h.one_le_relation_prime_pow 20) h.eventually_one_le_scale).trans
    h.pow_mul_scale_le
theorem lt_card_of_cons_linear_independent {x : ℝ} (hx : x ≤ (K.Q : ℝ) ^ 60 * K.μ) : x < K.S.card := hx.trans_lt h.log_terms_le_fractional_powers
theorem one_le_power_representation : 1 ≤ K.ρ := by exact_mod_cast h.eventually_one_le_scale_1.trans h.low.2.2.2
omit h in
theorem sigma_sq_eq_kappa : K.sig ^ 2 = K.S.κ := Real.sq_sqrt K.S.parameter_nonneg_4
theorem sigma_bounds_in_terms_of_lambda : 57 / 100 * K.lam ≤ K.sig ∧ K.sig ≤ 64 / 100 * K.lam := by
  have h₀ := h.eventually_lambda_pos
  obtain ⟨h₁, h₂⟩ := h.exists_integral_lift_of_integer
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩⟩
theorem one_le_signature : 0 < K.sig := lt_of_lt_of_le (by linarith [h.eventually_lambda_pos]) h.sigma_bounds_in_terms_of_lambda.1
theorem mul_kappa_le : n * K.S.κ ≤ 2 / 5 * K.Q * K.lam ^ 2 :=
  calc n * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) :=
        mul_le_mul h.nat_cast_le_q h.exists_integral_lift_of_integer.2 K.S.parameter_nonneg_4 h.re_quadratic_form_pos.le
    _ = _ := by ring
theorem ceiling_scale_bounds : K.eval_append_rename_right 4 ≤ (⌈K.eval_append_rename_right 4⌉₊ : ℝ) ∧ (⌈K.eval_append_rename_right 4⌉₊ : ℝ) ≤ 2 * K.eval_append_rename_right 4 ∧ 0 < ⌈K.eval_append_rename_right 4⌉₊ ∧
    ⌈K.eval_append_rename_right 4⌉₊ ≤ K.ρ := by
  refine ⟨Nat.le_ceil _, ?_, Nat.ceil_pos.2 (h.scale_function_pos 4), Nat.ceil_le.2 ?_⟩
  · linarith [Nat.ceil_lt_add_one (h.scale_function_pos 4).le, h.one_le_eval_append_rename_right_of_le_sixty (i := 4) (by norm_num)]
  · exact ((h.weighted_valuation_bound (Nat.zero_le 4)).trans_eq eval_zero_1).trans h.low.2.2.2

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1.BlockMatrixModel.ScaleSeparationBounds_1
