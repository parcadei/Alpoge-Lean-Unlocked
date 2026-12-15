module
public import P.ExistsUniformAdjointResidualBound_M84161
public import P.EvalAppendRenameRight_M50171
public import P.TwoLeTwiceFloorExpAddOne_M84917
public import P.ExistsRightInverseMinorBound_M22128

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain
variable [w_arith.Pri_100.Ari_100]
open MetricCone
structure _root_.w_arith.Pri_100.CountingScaleBounds (s : Sc) : Prop where
  t : 100 ≤ (w_arith.Pri_100.hom_200 s)
  lam : 100 * (w_arith.Pri_100.hom_200 s) ^ 2 ≤ s.lam
  J : s.lam ≤ s.J
theorem _root_.w_arith.Pri_100.eventually_counting_scale_bounds : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, w_arith.Pri_100.CountingScaleBounds s := by
  filter_upwards [w_arith.Pri_100.eval_threshold_atom 100 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.aeval_bind_of_aeval_eq 100 2 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_scale_bounds] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩
namespace CountingScaleBounds
variable {s : Sc} (h : w_arith.Pri_100.CountingScaleBounds s)
include h
theorem _root_.w_arith.Pri_100.CountingScaleBounds.prime_measure_estimate_pos : 0 < (w_arith.Pri_100.hom_200 s) := by linarith [h.t]
theorem _root_.w_arith.Pri_100.CountingScaleBounds.prime_measure_le_square : 100 * (w_arith.Pri_100.hom_200 s) ≤ (w_arith.Pri_100.hom_200 s) ^ 2 := by nlinarith [h.t]
theorem _root_.w_arith.Pri_100.CountingScaleBounds.exi_138 : 100 ≤ s.lam := by nlinarith [h.t, h.lam, h.prime_measure_le_square]
theorem _root_.w_arith.Pri_100.CountingScaleBounds.one_le_log_norm_discr_sum : 1 ≤ s.lam := by linarith [h.exi_138]
theorem _root_.w_arith.Pri_100.CountingScaleBounds.eventually_lambda_pos : 0 < s.lam := by linarith [h.exi_138]
theorem _root_.w_arith.Pri_100.CountingScaleBounds.scale_function_pos (a : ℕ) : 0 < (w_arith.Pri_100.eval_append_rename_right s) a := pow_pos (inv_pos.2 h.prime_measure_estimate_pos) a
theorem _root_.w_arith.Pri_100.CountingScaleBounds.inverse_unit_bound_pos (c : ℕ) : 0 < s.inu_100 c := pow_pos (inv_pos.2 h.eventually_lambda_pos) c
theorem _root_.w_arith.Pri_100.CountingScaleBounds.weighted_valuation_bound {a b : ℕ} (hab : a ≤ b) : (w_arith.Pri_100.eval_append_rename_right s) b ≤ (w_arith.Pri_100.eval_append_rename_right s) a :=
  pow_le_pow_of_le_one (inv_pos.2 h.prime_measure_estimate_pos).le (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
theorem _root_.w_arith.Pri_100.CountingScaleBounds.inverse_unit_intertwines_antitone {a b : ℕ} (hab : a ≤ b) : s.inu_100 b ≤ s.inu_100 a :=
  pow_le_pow_of_le_one (inv_pos.2 h.eventually_lambda_pos).le (inv_le_one_of_one_le₀ h.one_le_log_norm_discr_sum) hab
theorem _root_.w_arith.Pri_100.CountingScaleBounds.inverse_unit_weight_le_one (c : ℕ) : s.inu_100 c ≤ 1 := h.inverse_unit_intertwines_antitone (Nat.zero_le c)
theorem _root_.w_arith.Pri_100.CountingScaleBounds.scale_mul_inverse_one : s.lam * s.inu_100 1 = 1 := by rw [Sc.inu_100, pow_one, mul_inv_cancel₀ h.eventually_lambda_pos.ne']
theorem _root_.w_arith.Pri_100.CountingScaleBounds.pow_mul_shift (r a : ℕ) : (w_arith.Pri_100.hom_200 s) ^ r * (w_arith.Pri_100.eval_append_rename_right s) (a + r) = (w_arith.Pri_100.eval_append_rename_right s) a := by
  rw [w_arith.Pri_100.eval_append_rename_right, w_arith.Pri_100.eval_append_rename_right, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.prime_measure_estimate_pos.ne', one_pow, mul_one]
theorem _root_.w_arith.Pri_100.CountingScaleBounds.hundred_mul_succ_le (a : ℕ) : 100 * (w_arith.Pri_100.eval_append_rename_right s) (a + 1) ≤ (w_arith.Pri_100.eval_append_rename_right s) a := by
  rw [← h.pow_mul_shift 1 a, pow_one]
  exact mul_le_mul_of_nonneg_right h.t (h.scale_function_pos _).le
theorem _root_.w_arith.Pri_100.CountingScaleBounds.hundred_mul_le_of_lt {a b : ℕ} (hab : a < b) : 100 * (w_arith.Pri_100.eval_append_rename_right s) b ≤ (w_arith.Pri_100.eval_append_rename_right s) a :=
  le_trans (mul_le_mul_of_nonneg_left (h.weighted_valuation_bound hab) (by norm_num)) (h.hundred_mul_succ_le a)
theorem _root_.w_arith.Pri_100.CountingScaleBounds.scaled_evaluation_le_one {a : ℕ} (ha : 0 < a) : 100 * (w_arith.Pri_100.eval_append_rename_right s) a ≤ 1 := h.hundred_mul_le_of_lt ha
theorem _root_.w_arith.Pri_100.CountingScaleBounds.pow_le_span_bounded_monomials {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.one_le_log_norm_discr_sum hab
theorem _root_.w_arith.Pri_100.CountingScaleBounds.norm_pow_sub_pow_lt_one {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b :=
  calc 100 * s.lam ^ a ≤ s.lam * s.lam ^ a := mul_le_mul_of_nonneg_right h.exi_138 (pow_pos h.eventually_lambda_pos a).le
    _ = s.lam ^ (a + 1) := (pow_succ' _ _).symm
    _ ≤ s.lam ^ b := h.pow_le_span_bounded_monomials hab
theorem _root_.w_arith.Pri_100.CountingScaleBounds.one_le_relation_prime_pow (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.one_le_log_norm_discr_sum
theorem _root_.w_arith.Pri_100.CountingScaleBounds.abs_add_pow_le {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.norm_pow_sub_pow_lt_one ha, h.norm_pow_sub_pow_lt_one hb, h.one_le_relation_prime_pow m]
theorem _root_.w_arith.Pri_100.CountingScaleBounds.scaled_square_le_lambda_sq : 100 * (s.lam * (w_arith.Pri_100.hom_200 s) ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.eventually_lambda_pos]
theorem _root_.w_arith.Pri_100.CountingScaleBounds.le_cube : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.one_le_log_norm_discr_sum.trans h.J) three_ne_zero
theorem _root_.w_arith.Pri_100.CountingScaleBounds.parameter_le_twice_square : s.J ≤ 2 * s.J ^ 2 := by nlinarith [h.J, h.one_le_log_norm_discr_sum]
end CountingScaleBounds
theorem _root_.w_arith.Pri_100.uniform_log_bound_on_powers (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C₀ : ℝ)] (hm : m ≤ 2 * n + 51) : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ k ≤ m,
    400 * Real.log (s.exists_valuation_adapted_coordinates n C₀ ^ k + 2 : ℕ) ≤ (w_arith.Pri_100.hom_200 s) ^ 2 := by
  filter_upwards [w_arith.Pri_100.eventually_pairing_and_power_bounds n h,
    w_arith.Pri_100.eval_threshold_atom (400 * ((m + 1) * ((n + 4) * C₀ + 21))) (w_arith.Pri_100.arithmetic_family_scale_lower_bound n C₀ hm),
    w_arith.Pri_100.eval_threshold_atom 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.exists_valuation_adapted_coordinates n C₀ := by
    have := Real.log_le_self (x := s.exists_valuation_adapted_coordinates n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.FinitePlacePairing at this
    linarith
  have ten_101 : (1 : ℝ) ≤ s.exists_valuation_adapted_coordinates n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.exists_valuation_adapted_coordinates n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.exists_valuation_adapted_coordinates n C₀ ^ (m + 1) :=
    calc ((s.exists_valuation_adapted_coordinates n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.exists_valuation_adapted_coordinates n C₀ * s.exists_valuation_adapted_coordinates n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.exists_valuation_adapted_coordinates n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀       (by linarith) (by omega)
  calc 400 * Real.log (s.exists_valuation_adapted_coordinates n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.FinitePlacePairing n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.FinitePlacePairing
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * (w_arith.Pri_100.hom_200 s))) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * (w_arith.Pri_100.hom_200 s) := by ring
    _ ≤ (w_arith.Pri_100.hom_200 s) ^ 2 := by rw [sq]; gcongr
theorem _root_.w_arith.Pri_100.one_le_valuation_coordinate_bound (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, 1 ≤ s.exists_valuation_adapted_coordinates n C₀ := by
  filter_upwards [w_arith.Pri_100.eventually_pairing_and_power_bounds n h,
    w_arith.Pri_100.eval_threshold_atom 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.FinitePlacePairing, h0, Nat.cast_zero, Real.log_zero] at this
  linarith
end Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain
