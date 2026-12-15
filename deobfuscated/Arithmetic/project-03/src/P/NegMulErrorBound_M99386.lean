module
public import P.EventuallySiegelFamilyEstimate_M72616
public import P.EvalAppendRenameRight_M50171
public import P.EventuallySiegelFamilyEstimate_M71891
public import P.NegMulErrorBound_M34694

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.polynomial_point_condition
variable [w_arith.Pri_100.Ari_100]
open MetricCone
theorem _root_.w_arith.Pri_100.scale_le_geometric_power (C₁ : ℝ)
    [w_arith.Pri_100.has_normalized_inverse_data (C₁ : ℝ)] : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, C₁ * s.J ≤ (5 / 3) ^ ⌊5 * (w_arith.Pri_100.hom_200 s)⌋₊ := by
  filter_upwards [w_arith.Pri_100.log_index_upper_bound,
    w_arith.Pri_100.eventually_le_scale C₁ (w_arith.Pri_100.le_family_threshold C₁),
    w_arith.Pri_100.eventually_le_scale 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eval_threshold_atom 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))] with s h_le_8402 hC blo_104 ht
  have hN : 4 * (w_arith.Pri_100.hom_200 s) ≤ ⌊5 * (w_arith.Pri_100.hom_200 s)⌋₊ := by linarith [Nat.lt_floor_add_one (5 * (w_arith.Pri_100.hom_200 s))]
  have mat_110 : Real.exp (1 / 2) ≤ 5 / 3 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  calc C₁ * s.J ≤ s.J * s.J := by gcongr
    _ ≤ Real.exp ((w_arith.Pri_100.hom_200 s) + (w_arith.Pri_100.hom_200 s)) := by
        have e := (Real.log_le_iff_le_exp (by linarith)).1 h_le_8402
        rw [Real.exp_add]
        exact mul_le_mul e e (by linarith) (Real.exp_pos _).le
    _ ≤ Real.exp (⌊5 * (w_arith.Pri_100.hom_200 s)⌋₊ * (1 / 2)) := by gcongr; linarith
    _ ≤ _ := by rw [Real.exp_nat_mul]; gcongr
theorem _root_.w_arith.Pri_100.ceil_pow_le_twice {κ : ℕ} (hκ : 1 ≤ κ) : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, 5 ≤ ⌈(w_arith.Pri_100.hom_200 s) ^ κ⌉₊ ∧ (w_arith.Pri_100.hom_200 s) ^ κ ≤ ⌈(w_arith.Pri_100.hom_200 s) ^ κ⌉₊ ∧
    (⌈(w_arith.Pri_100.hom_200 s) ^ κ⌉₊ : ℝ) ≤ 2 * (w_arith.Pri_100.hom_200 s) ^ κ := by
  filter_upwards [w_arith.Pri_100.eval_threshold_atom 5 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))] with s ht
  have h : 5 ≤ (w_arith.Pri_100.hom_200 s) ^ κ := ht.trans (le_self_pow₀ (by linarith) (by omega))
  exact ⟨by exact_mod_cast h.trans (Nat.le_ceil _), Nat.le_ceil _,
    by linarith [Nat.ceil_lt_add_one (show 0 ≤ (w_arith.Pri_100.hom_200 s) ^ κ by linarith)]⟩
def _root_.w_arith.Pri_100.neg_mul_error_bound (s : Sc) (κ : ℕ) (k r : ℝ) : ℝ :=
  (w_arith.Pri_100.eval_append_rename_right s) (κ + 5) + r * ((w_arith.Pri_100.eval_append_rename_right s) (κ + 6) + 2 * (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) * √(det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) / k + (w_arith.Pri_100.eval_append_rename_right s) (κ + 5))
theorem _root_.w_arith.Pri_100.coefficient_error_le_sqrt {n : ℕ} (hn : 0 < n) (κ : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ k r : ℝ, 0 < k → k ≤ 2 * (w_arith.Pri_100.hom_200 s) ^ κ →
    r ≤ 5 * (w_arith.Pri_100.hom_200 s) → k * (w_arith.Pri_100.neg_mul_error_bound s κ k r + (w_arith.Pri_100.eval_append_rename_right s) (κ + 6)) ≤ √(det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) / (16 * √n * √(w_arith.Pri_100.hom_200 s)) := by
  filter_upwards [w_arith.Pri_100.eventually_half_inv_le_sqrt_and_sqrt_le_inv,
    w_arith.Pri_100.eval_threshold_atom ((928 * √n) ^ 2) (w_arith.Pri_100.scaled_sqrt_sq_le_threshold n),
    w_arith.Pri_100.eval_threshold_atom 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_pos_and_antitone]
    with s ⟨hw, _⟩ hn' ht ⟨pos, anti, _⟩ k r hk prime_condition_of_integral_matrix hr
  have ht₀ : 0 < (w_arith.Pri_100.hom_200 s) := by linarith
  have hn₀ : 0 < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hu : (w_arith.Pri_100.hom_200 s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have h₅ : k * (w_arith.Pri_100.eval_append_rename_right s) (κ + 5) ≤ 2 * (w_arith.Pri_100.hom_200 s)⁻¹ ^ 5 :=
    calc k * (w_arith.Pri_100.eval_append_rename_right s) (κ + 5) ≤ 2 * (w_arith.Pri_100.hom_200 s) ^ κ * (w_arith.Pri_100.eval_append_rename_right s) (κ + 5) := by gcongr; exact (pos _).le
      _ = 2 * ((w_arith.Pri_100.hom_200 s) * (w_arith.Pri_100.hom_200 s)⁻¹) ^ κ * (w_arith.Pri_100.hom_200 s)⁻¹ ^ 5 := by rw [w_arith.Pri_100.eval_append_rename_right]; ring
      _ = 2 * (w_arith.Pri_100.hom_200 s)⁻¹ ^ 5 := by rw [mul_inv_cancel₀ ht₀.ne', one_pow, mul_one]
  have h₆ : k * (w_arith.Pri_100.eval_append_rename_right s) (κ + 6) ≤ 2 * (w_arith.Pri_100.hom_200 s)⁻¹ ^ 5 := le_trans (by gcongr; exact anti (by omega)) h₅
  have h₀ : 0 ≤ k * (w_arith.Pri_100.eval_append_rename_right s) (κ + 6) + 2 * (w_arith.Pri_100.hom_200 s)⁻¹ ^ 2 * √(det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) + k * (w_arith.Pri_100.eval_append_rename_right s) (κ + 5) := by
    have := pos (κ + 5)
    have := pos (κ + 6)
    positivity
  have hp : (w_arith.Pri_100.hom_200 s)⁻¹ ^ 4 ≤ (w_arith.Pri_100.hom_200 s)⁻¹ * (2 * √(det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s))) :=
    calc (w_arith.Pri_100.hom_200 s)⁻¹ ^ 4 ≤ (w_arith.Pri_100.hom_200 s)⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
      _ ≤ _ := by rw [sq]; gcongr; linarith
  have hp' : (w_arith.Pri_100.hom_200 s)⁻¹ ^ 5 ≤ (w_arith.Pri_100.hom_200 s)⁻¹ ^ 4 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
  calc k * (w_arith.Pri_100.neg_mul_error_bound s κ k r + (w_arith.Pri_100.eval_append_rename_right s) (κ + 6)) = k * (w_arith.Pri_100.eval_append_rename_right s) (κ + 5) + k * (w_arith.Pri_100.eval_append_rename_right s) (κ + 6) +
        r * (k * (w_arith.Pri_100.eval_append_rename_right s) (κ + 6) + 2 * (w_arith.Pri_100.hom_200 s)⁻¹ ^ 2 * √(det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) + k * (w_arith.Pri_100.eval_append_rename_right s) (κ + 5)) := by
        rw [w_arith.Pri_100.neg_mul_error_bound, show (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) = (w_arith.Pri_100.hom_200 s)⁻¹ ^ 2 from rfl]
        generalize (w_arith.Pri_100.hom_200 s)⁻¹ = u
        field_simp
        ring
    _ ≤ 2 * (w_arith.Pri_100.hom_200 s)⁻¹ ^ 5 + 2 * (w_arith.Pri_100.hom_200 s)⁻¹ ^ 5 + 5 * (w_arith.Pri_100.hom_200 s) * (2 * (w_arith.Pri_100.hom_200 s)⁻¹ ^ 5 + 2 * (w_arith.Pri_100.hom_200 s)⁻¹ ^ 2 * √(det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) + 2 * (w_arith.Pri_100.hom_200 s)⁻¹ ^ 5) := by
        gcongr
    _ = 4 * (w_arith.Pri_100.hom_200 s)⁻¹ ^ 5 + 20 * (w_arith.Pri_100.hom_200 s)⁻¹ ^ 4 + 10 * ((w_arith.Pri_100.hom_200 s)⁻¹ * √(det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s))) := by field_simp; ring
    _ ≤ 58 * ((w_arith.Pri_100.hom_200 s)⁻¹ * √(det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s))) := by linarith
    _ = √(det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) / (16 * √n * √(w_arith.Pri_100.hom_200 s)) * (928 * √n / √(w_arith.Pri_100.hom_200 s)) := by
        rw [div_mul_div_comm, mul_assoc _ √(w_arith.Pri_100.hom_200 s), Real.mul_self_sqrt ht₀.le]
        field_simp
        ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (Real.le_sqrt_of_sq_le hn'))
theorem _root_.w_arith.Pri_100.prime_measure_error_bounds (a : ℕ) : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ k r : ℝ, (w_arith.Pri_100.hom_200 s) ^ (a + 3) ≤ k → 0 ≤ r → r ≤ 5 * (w_arith.Pri_100.hom_200 s) →
    r * (1 / k) ≤ 1 / 2 ∧ w_arith.Pri_100.neg_mul_error_bound s (a + 3) k r + r * (1 / k) * √(det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) ≤ (w_arith.Pri_100.eval_append_rename_right s) a := by
  filter_upwards [w_arith.Pri_100.eventually_half_inv_le_sqrt_and_sqrt_le_inv,
    w_arith.Pri_100.eval_threshold_atom 4 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_pos_and_antitone,
    w_arith.Pri_100.eventually_weighted_shift_le 26 0 (a + 2) (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))]
    with s ⟨_, hw⟩ ht ⟨pos, anti, _⟩ h_loc_12469 k r hk hr₀ hr
  have ht₀ : 0 < (w_arith.Pri_100.hom_200 s) := by linarith
  have hu : (w_arith.Pri_100.hom_200 s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hk' : 1 / k ≤ (w_arith.Pri_100.eval_append_rename_right s) (a + 3) := by rw [w_arith.Pri_100.eval_append_rename_right, inv_pow, one_div]; gcongr
  have hk₀ : 0 ≤ 1 / k := one_div_nonneg.2 (le_trans (by positivity) hk)
  have wed_100 := (pos (a + 3)).le
  constructor
  · calc r * (1 / k) ≤ 5 * (w_arith.Pri_100.hom_200 s) * (w_arith.Pri_100.eval_append_rename_right s) 3 := by gcongr; exact hk'.trans (anti (by omega))
      _ = 5 / (w_arith.Pri_100.hom_200 s) ^ 2 := by rw [w_arith.Pri_100.eval_append_rename_right]; field_simp
      _ ≤ 5 / 4 ^ 2 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  · have next : ∀ b, a + 4 ≤ b → (w_arith.Pri_100.eval_append_rename_right s) b ≤ (w_arith.Pri_100.hom_200 s)⁻¹ * (w_arith.Pri_100.eval_append_rename_right s) (a + 3) := fun b hb => (anti hb).trans_eq (pow_succ' _ _)
    have hη : (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) ≤ 1 := pow_le_one₀ (show 0 ≤ (w_arith.Pri_100.hom_200 s)⁻¹ by positivity) hu
    have h₁ : 2 * (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) * √(det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) / k ≤ 2 * 1 * (w_arith.Pri_100.hom_200 s)⁻¹ * (w_arith.Pri_100.eval_append_rename_right s) (a + 3) := by
      rw [div_eq_mul_one_div]
      gcongr
    rw [pow_zero, mul_one] at h_loc_12469
    calc w_arith.Pri_100.neg_mul_error_bound s (a + 3) k r + r * (1 / k) * √(det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) ≤ (w_arith.Pri_100.eval_append_rename_right s) (a + 3) + 5 * (w_arith.Pri_100.hom_200 s) * ((w_arith.Pri_100.hom_200 s)⁻¹ * (w_arith.Pri_100.eval_append_rename_right s) (a + 3) +
          2 * 1 * (w_arith.Pri_100.hom_200 s)⁻¹ * (w_arith.Pri_100.eval_append_rename_right s) (a + 3) + (w_arith.Pri_100.hom_200 s)⁻¹ * (w_arith.Pri_100.eval_append_rename_right s) (a + 3)) + 5 * (w_arith.Pri_100.hom_200 s) * (w_arith.Pri_100.eval_append_rename_right s) (a + 3) * (w_arith.Pri_100.hom_200 s)⁻¹ := by
          have := mul_le_mul_of_nonneg_left (add_le_add_three (next (a + 3 + 6) (by omega)) h₁
            (next (a + 3 + 5) (by omega))) hr₀
          unfold w_arith.Pri_100.neg_mul_error_bound
          refine add_le_add (add_le_add (anti (by omega)) (this.trans ?_)) ?_ <;> gcongr
      _ = 26 * (w_arith.Pri_100.eval_append_rename_right s) (a + 3) := by field_simp; ring
      _ ≤ (w_arith.Pri_100.eval_append_rename_right s) a := h_loc_12469.trans (anti (by omega))
theorem _root_.w_arith.Pri_100.exists_residue_lift_scale (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (C₁ : ℝ) (c c' : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C₀ : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C₁ : ℝ)] (h_loc_7519 : c + c' + 6 ≤ w_arith.Pri_100.Ari_100.be) : ∃ M : ℕ, M = c + c' + 4 ∧ (∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data,
    s.lam ^ c + s.lam ^ c' + (w_arith.Pri_100.finsum_over_fiber_eq_base_add_ite s) * (n * (s.FinitePlacePairing n C₀ + 1)) ≤ s.lam ^ M ∧
    ∀ j z r : ℝ, j ≤ n → 0 ≤ z → z ≤ C₁ * s.J → r ≤ 5 * (w_arith.Pri_100.hom_200 s) →
      (r + 1) * s.lam ^ M ≤ s.lam ^ (M + 1) ∧ (w_arith.Pri_100.finsum_over_fiber_eq_base_add_ite s) * j * z + (r + 1) * s.lam ^ M ≤ s.J ^ 2 / 2) := by
  refine ⟨c + c' + 1 + 2 + 1, by omega, ?_⟩
  filter_upwards [w_arith.Pri_100.eventually_scaled_lower_bound,
    w_arith.Pri_100.eventually_pairing_and_power_bounds n (C₀ := C₀) (by omega),
    w_arith.Pri_100.aeval_bind_of_aeval_eq (n * ((n + 4) * C₀ + 22)) 1 (w_arith.Pri_100.dimension_cost_le_threshold n C₀) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.aeval_bind_of_aeval_eq 6 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_mul_pow_le_scale (4 * n * C₁) 1 (w_arith.Pri_100.four_mul_le_threshold n C₁) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_mul_pow_le_scale 1 (c + c' + 1 + 2 + 1 + 1) (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_scale_bounds,
    w_arith.Pri_100.eventually_le_scale 4 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))]
    with s ⟨σ₀, σ⟩ ⟨h_loc_20836, hΔ, _⟩ hn abv_100 hC hM ⟨ht, core_of_structural_hypotheses, _⟩ blo_104
  clear h_loc_7519
  have hl : 2 ≤ s.lam := ht.trans core_of_structural_hypotheses
  rw [pow_one] at hn abv_100 hC
  refine ⟨?_, fun j z r hj hz hzJ hr => ?_⟩
  · have h₁ : n * (s.FinitePlacePairing n C₀ + 1) ≤ s.lam := le_trans (by rw [mul_assoc]; gcongr; linarith) hn
    have h₂ : (w_arith.Pri_100.finsum_over_fiber_eq_base_add_ite s) * (n * (s.FinitePlacePairing n C₀ + 1)) ≤ s.lam * s.lam :=
      mul_le_mul σ h₁ (mul_nonneg n.cast_nonneg (by linarith)) (by linarith)
    linarith [add_powers_le_large_power hl c c', add_powers_le_large_power hl (c + c' + 1) 2]
  · have h₁ : (r + 1) * s.lam ^ (c + c' + 1 + 2 + 1) ≤ s.lam ^ (c + c' + 1 + 2 + 1 + 1) := by
      rw [pow_succ' _ (c + c' + 1 + 2 + 1)]
      gcongr
      linarith
    have h₂ : (w_arith.Pri_100.finsum_over_fiber_eq_base_add_ite s) * j * z ≤ s.lam * n * (C₁ * s.J) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj σ₀) hz).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right σ n.cast_nonneg) hzJ hz (mul_nonneg (by linarith) n.cast_nonneg))
    have h₃ : 4 * n * C₁ * s.lam * s.J ≤ s.J * s.J := by gcongr
    exact ⟨h₁, by nlinarith⟩
end Ari_102.PrimeLocalAnalysis.polynomial_point_condition
