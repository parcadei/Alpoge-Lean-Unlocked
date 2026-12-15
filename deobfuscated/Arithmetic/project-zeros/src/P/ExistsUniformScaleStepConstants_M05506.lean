module

public import P.UltrascaleModularBounds_M00699
public import P.ThetaParameterBound_M22552

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.FiniteResidueFamilies

open com_125

theorem rpow_fraction_eq_pow_root {T : ℝ} (hT : 0 ≤ T) (k : ℕ) (a : ℝ) (ha : a = (k : ℝ) / 10 ^ 5) :
    T ^ a = (T ^ (1 / 10 ^ 5 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT, ha]
  congr 1
  ring

set_option maxHeartbeats 800000 in
theorem exists_uniform_scale_step_constants : ∀ c' : ℕ, ∃ h_arg_3977 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ,
    ∀ {B x h_arg_11094 Θ : ℝ} {sc : RationalUltrascale} {h η : ℝ} {σ : Type} [Fintype σ] [Nonempty σ] {e ex N : ℕ}
      {D o ε Λ : ℝ} {W : σ → ℝ},
    1 ≤ x → ScaleStepHypotheses ce c C₀ B x h_arg_11094 Θ sc h η (2 * Fintype.card σ) → 0 ≤ D → D ≤ h * Θ → 0 ≤ o →
    o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 / 2 → 0 ≤ Λ → Λ ≤ Θ → ex ≤ e →
    3 * sc.n * Real.log sc.Y ≤ ex * Real.log 2 → (e : ℝ) * Real.log 2 ≤ h_arg_11094 → Θ ^ 25 ≤ N →
    (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → (∀ i, 0 ≤ W i ∧ W i ≤ sc.n) →
    h_arg_11094 ≤ sc.T / 4 ∧ (5 * sc.n : ℝ) * Real.log 2 ≤ sc.T / 4 ∧ 100 ≤ (e : ℝ) * Real.log 2 ∧ sc.n * Real.log sc.Y ≤ e * Real.log 2 ∧
      Θ ^ 20 ≤ N ∧ (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) ∧
      (5 : ℝ) ^ sc.n * sc.T ^ c' ≤ ((2 ^ (5 * sc.n) : ℕ) : ℝ) ∧
      ((2 ^ (5 * sc.n) : ℕ) : ℝ) * (h * sc.T) ^ (2 * c') ≤ ((2 ^ e : ℕ) : ℝ) ∧
      1 ≤ Θ ^ 3 * Real.sqrt N ∧ Θ ^ 3 * Real.sqrt N ≤ sc.T ∧ N * D + h ≤ h * sc.T ∧
      Real.sqrt N * o + 1 / sc.T ≤ (Θ ^ 10)⁻¹ ∧ ε + η ≤ 1 ∧ 1 ≤ h * sc.T ∧
      2 * (Θ ^ 3 * Real.sqrt N) + Θ ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * Real.log sc.T ≤ sc.T ∧
      (N * D + h) - N * ∑ i, h * W i *
          ((e : ℝ) * Real.log 2 - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * c' + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * h *
          (20 * (ε + η) * sc.n * ((e : ℝ) * Real.log 2) ^ 2 + 10 / ((e : ℝ) * Real.log 2)) ≤
        h * sc.T ^ 2 / 10 ^ 9 ∧
      2 * N * ∑ _i : σ, Real.log ((2 ^ e : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      N * Λ + 2 * Θ ^ 10 ≤ Θ ^ 11 * N ∧
      2 * (Θ ^ 3 * Real.sqrt N) + Θ ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * Real.log sc.T +
          sc.T⁻¹ ≤ Θ ^ 13 * Real.sqrt N ∧
      (N * D + h) - N * ∑ i, h * W i *
          ((e : ℝ) * Real.log 2 - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * c' + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * h *
          (20 * (ε + η) * sc.n * ((e : ℝ) * Real.log 2) ^ 2 + 10 / ((e : ℝ) * Real.log 2)) +
        sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤
        N * (D - h * (∑ i, W i) * e * Real.log 2) +
          C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2) ∧
      (Real.sqrt N * o + 1 / sc.T) + 2 / sc.T + 2 * sc.T⁻¹ ≤ Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ)) := by
  intro c'
  obtain ⟨h_arg_3977, hce⟩ := ultrascale_modular_bounds 20
  refine ⟨h_arg_3977, 20, 1000, by norm_num, fun ce h_le_1497 => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hce ce h_le_1497
  refine ⟨max c₁ (2 * c' + 1), ?_⟩
  intro B x h_arg_11094 Θ sc h η σ _ _ e ex N D o ε Λ W hx hS hD0 h_le_3096 h_le_1001 hole hε0 h_le_5723 h_le_3902 h_le_3539 hex h_loc_24771 he h_le_7624 h_loc_17465 hW
  obtain ⟨-, -, h_loc_2794, h_arg_13534, h_le_6472, -, -, -, h_arg_374, h_lt_1099⟩ :=
    hc₁ hx (hS.mono hx (le_max_left _ _) le_rfl le_rfl)
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_loc_18580 : (0 : ℝ) < sc.T := by linarith
  have adj_101 : (0 : ℝ) ≤ sc.T := h_loc_18580.le
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_3732 : (1 : ℝ) ≤ h := (one_le_pow₀ pol_110).trans h_lt_1099
  have log_height_linear_family : (0 : ℝ) < h := by linarith
  have h_loc_7234 : (100 : ℝ) ≤ Θ := hS.step.ge
  have h_le_3767 : (0 : ℝ) ≤ Θ := by linarith
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_loc_7677 : (100 : ℝ) ≤ h_arg_11094 := hS.hundred_le
  have h_le_881 : h_arg_11094 ≤ Θ := hS.theta_lower_bound
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hS.step.measure_eq_of_bound
  have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := by linarith
  have val_151 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ Fintype.card σ := by linarith
  have h_loc_9783 : 2 * (Fintype.card σ : ℝ) ≤ Θ := by
    have := hS.step.names
    push_cast at this
    linarith
  have hlt_103 : 0 < η := hS.inv_sq_pos
  have h_le_3447 : η ≤ 1 / 10000 := hS.step.error_le_inv_two_pow
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_le_2736 : Real.log (h * sc.T) = Real.log h + Real.log sc.T := Real.log_mul log_height_linear_family.ne' h_loc_18580.ne'
  have h_ne_zero_849 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_loc_1131 : 0 ≤ Real.log h := Real.log_nonneg h_le_3732
  have h_loc_2699 : Real.log (h * sc.T) ≤ h_arg_11094 := hS.hT
  have analytic_polynomial_condition_of_special_linear : 0 ≤ Real.log (h * sc.T) := by rw [h_le_2736]; linarith
  have hc : (2 * (c' : ℝ) + 1) * Real.log (h * sc.T) ≤ sc.n := by
    have h2 : (2 * (c' : ℝ) + 1) ≤ ((max c₁ (2 * c' + 1) : ℕ) : ℝ) := by
      exact_mod_cast le_max_right c₁ (2 * c' + 1)
    exact (mul_le_mul_of_nonneg_right h2 analytic_polynomial_condition_of_special_linear).trans hS.mul_log_height_le_dim
  have h_ne_zero_1275 : 0 ≤ (2 * (c' : ℝ) + 1) * Real.log (h * sc.T) := mul_nonneg (by positivity) analytic_polynomial_condition_of_special_linear
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = sc.T ^ (1 / 10 ^ 5 : ℝ) := ⟨_, rfl⟩
  rw [← hq] at h_arg_374
  have ten_101 : ∀ (k : ℕ) (a : ℝ), a = (k : ℝ) / 10 ^ 5 → sc.T ^ a = q ^ k := fun k a ha => by
    rw [hq]; exact rpow_fraction_eq_pow_root adj_101 k a ha
  have tan_101 : 0 ≤ q := by rw [hq]; exact Real.rpow_nonneg adj_101 _
  have h_loc_2425 : sc.T = q ^ 100000 := by
    rw [← ten_101 100000 1 (by norm_num), Real.rpow_one]
  have h_lt_450 : (10 : ℝ) ^ 40 ≤ q := by
    calc (10 : ℝ) ^ 40 = 100 ^ 20 := by norm_num
      _ ≤ Θ ^ 20 := pow_le_pow_left₀ (by norm_num) h_loc_7234 20
      _ ≤ q := h_arg_374
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := le_trans (by norm_num) h_lt_450
  have h_mem_1226 : (0 : ℝ) < q := by linarith
  have h_le_2393 : ∀ i j : ℕ, i ≤ j → q ^ i ≤ q ^ j := fun i j hij => pow_le_pow_right₀ tangent_size_one_of_height_axioms hij
  have h_le_419 : ∀ i j : ℕ, i ≤ j → Θ ^ i ≤ Θ ^ j := fun i j hij => pow_le_pow_right₀ h_le_5806 hij
  have h_loc_17165 : q ≤ sc.T := by rw [h_loc_2425]; exact le_self_pow₀ tangent_size_one_of_height_axioms (by norm_num)
  have h_loc_13988 : ∀ i : ℕ, i ≤ 20 → Θ ^ i ≤ q := fun i hi => (h_le_419 i 20 hi).trans h_arg_374
  have h_le_2777 : Θ ≤ q := by simpa using h_loc_13988 1 (by norm_num)
  have hN1 : (1 : ℝ) ≤ N := (one_le_pow₀ h_le_5806).trans h_le_7624
  have h_loc_21562 : (N : ℝ) ≤ q ^ 50 := h_loc_17465.trans (le_of_eq (ten_101 50 (1 / 2000) (by norm_num)))
  have h_le_7155 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have h_loc_13112 : (1 : ℝ) ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt hN1
  have h_le_7748 : Real.sqrt N ≤ q ^ 25 := by
    calc Real.sqrt N ≤ Real.sqrt ((q ^ 25) ^ 2) := Real.sqrt_le_sqrt (by convert h_loc_21562 using 1; ring)
      _ = q ^ 25 := Real.sqrt_sq (pow_nonneg tan_101 _)
  have exc_100 := Real.log_two_gt_d9
  have h_loc_11107 := Real.log_two_lt_d9
  have hTY : sc.T ≤ sc.Y := h_loc_2794.trans (h_arg_13534.trans h_le_6472)
  have hY : (2 : ℝ) ^ 25 ≤ sc.Y := by
    have : (2 : ℝ) ^ 25 ≤ q := le_trans (by norm_num) h_lt_450
    linarith
  have h_loc_2689 : 25 * Real.log 2 ≤ Real.log sc.Y := by
    have := Real.log_le_log (by norm_num) hY
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have h_loc_15650 : (sc.n : ℝ) * Real.log sc.Y ≤ h_arg_11094 := hS.log_growth_bound_1
  have h_loc_13909 : (sc.n : ℝ) * (25 * Real.log 2) ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h_loc_2689 form_nonneg_of_mem
  have h_loc_1916 : (sc.n : ℝ) ≤ Θ := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.log sc.Y by linarith) form_nonneg_of_mem
    linarith
  have h_loc_20743 : (ex : ℝ) * Real.log 2 ≤ e * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hex) (by linarith)
  have hE : (100 : ℝ) ≤ e * Real.log 2 := by
    have := mul_le_mul_of_nonneg_right hn2 (show (0 : ℝ) ≤ Real.log 2 by linarith)
    linarith
  have h_loc_1940 : (0 : ℝ) ≤ e * Real.log 2 := by linarith
  have h_loc_15010 : (e : ℝ) * Real.log 2 ≤ Θ := he.trans h_le_881
  have h_loc_24497 : (75 * sc.n : ℝ) * Real.log 2 ≤ e * Real.log 2 := by linarith
  have h7 : 7 * sc.n ≤ e := by
    have : (75 * sc.n : ℝ) ≤ e := le_of_mul_le_mul_right h_loc_24497 (by linarith)
    have : (7 * sc.n : ℝ) ≤ e := by linarith
    exact_mod_cast this
  have h_loc_16734 : η * ((e : ℝ) * Real.log 2) ^ 2 ≤ 1 := by
    have complex_coordinates := hS.scale_eq_4
    rw [Real.rpow_neg (by linarith), Real.rpow_natCast] at complex_coordinates
    have double_block_equiv_1 : ((e : ℝ) * Real.log 2) ^ 2 ≤ h_arg_11094 ^ 20 :=
      (pow_le_pow_left₀ h_loc_1940 he 2).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
    calc η * ((e : ℝ) * Real.log 2) ^ 2 ≤ (h_arg_11094 ^ 20)⁻¹ * h_arg_11094 ^ 20 :=
          mul_le_mul complex_coordinates double_block_equiv_1 (sq_nonneg _) (inv_nonneg.2 (pow_nonneg (by linarith) _))
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero _ (show (0 : ℝ) < h_arg_11094 by linarith).ne')
  have h_le_7425 : Real.log sc.T ≤ Θ := by rw [h_le_2736] at h_loc_2699; linarith
  have h_le_7980 : 4 * Θ ≤ sc.T := by
    have : Θ ^ 2 ≤ q := h_loc_13988 2 (by norm_num)
    have := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ Θ by linarith) h_le_3767
    linarith
  have hsum : ∀ X : ℝ, ∑ i, h * W i * X = h * (∑ i, W i) * X := fun X => by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  have h_le_8612 : 0 ≤ ∑ i, W i := Finset.sum_nonneg fun i _ => (hW i).1
  have h_le_4923 : ∑ i, W i ≤ (Fintype.card σ : ℝ) * sc.n := by
    calc ∑ i, W i ≤ ∑ _i : σ, (sc.n : ℝ) := Finset.sum_le_sum fun i _ => (hW i).2
      _ = (Fintype.card σ : ℝ) * sc.n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hA : Real.log ((2 : ℝ) ^ (5 * sc.n)) = 5 * sc.n * Real.log 2 := by
    rw [Real.log_pow]; push_cast; ring
  have h_loc_23078 : 5 * (sc.n : ℝ) * Real.log 2 + (2 * (c' : ℝ) + 1) * Real.log (h * sc.T) ≤ 5 * sc.n := by
    have := mul_le_mul_of_nonneg_left h_loc_11107.le form_nonneg_of_mem
    linarith
  have hQ : (N : ℝ) * h * ((∑ i, W i) * (5 * (sc.n : ℝ) * Real.log 2 + (2 * (c' : ℝ) + 1) * Real.log (h * sc.T))) ≤
      (N : ℝ) * h * (((Fintype.card σ : ℝ) * sc.n) * (5 * sc.n)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul h_le_4923 h_loc_23078 (add_nonneg (mul_nonneg (by positivity) (by linarith)) h_ne_zero_1275)
      (by positivity)) (mul_nonneg lie_103 log_height_linear_family.le)
  have hcard : (((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ) ≤ Θ * N := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) lie_103
  have h_loc_25162 : Real.sqrt Θ ≤ Θ / 10 := by
    rw [show Θ / 10 = Real.sqrt ((Θ / 10) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    have h_loc_18083 : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h_loc_7234 h_le_3767
    exact Real.sqrt_le_sqrt (by rw [div_pow, show (10 : ℝ) ^ 2 = 100 by norm_num]; linarith)
  have h_loc_24654 : Real.sqrt ((((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ)) ≤ Θ / 10 * Real.sqrt N := by
    calc Real.sqrt ((((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ)) ≤ Real.sqrt (Θ * N) := Real.sqrt_le_sqrt hcard
      _ = Real.sqrt Θ * Real.sqrt N := Real.sqrt_mul h_le_3767 _
      _ ≤ Θ / 10 * Real.sqrt N := mul_le_mul_of_nonneg_right h_loc_25162 h_le_7155
  have hX : Θ ^ 11 * Real.sqrt ((((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ)) * Real.log sc.T ≤
      Θ ^ 13 * Real.sqrt N / 10 := by
    calc Θ ^ 11 * Real.sqrt ((((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ)) * Real.log sc.T
        ≤ Θ ^ 11 * (Θ / 10 * Real.sqrt N) * Θ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h_loc_24654 (pow_nonneg h_le_3767 _)) h_le_7425 h_ne_zero_849
            (mul_nonneg (pow_nonneg h_le_3767 _) (mul_nonneg (by linarith) h_le_7155))
      _ = Θ ^ 13 * Real.sqrt N / 10 := by ring
  have h_le_4798 : 0 ≤ Θ ^ 13 * Real.sqrt N := mul_nonneg (pow_nonneg h_le_3767 _) h_le_7155
  have h_le_5709 : 20 * (Θ ^ 3 * Real.sqrt N) ≤ Θ ^ 13 * Real.sqrt N := by
    have h_le_6587 : (20 : ℝ) ≤ Θ ^ 10 := by
      have := h_le_419 1 10 (by norm_num); simp only [pow_one] at this; linarith
    have := mul_le_mul_of_nonneg_right h_le_6587 (mul_nonneg (pow_nonneg h_le_3767 3) h_le_7155)
    linarith
  have h_le_7782 : Θ ^ 13 * Real.sqrt N ≤ q * q ^ 25 := mul_le_mul (h_loc_13988 13 (by norm_num)) h_le_7748 h_le_7155 tan_101
  have h_iff_20 : sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ h := by
    have hl : Real.log (h * sc.T ^ 2) ≤ sc.T := by
      rw [Real.log_mul log_height_linear_family.ne' (pow_pos h_loc_18580 2).ne', Real.log_pow]
      push_cast
      rw [h_le_2736] at h_loc_2699
      linarith
    calc sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 6 * sc.T := mul_le_mul_of_nonneg_left hl (pow_nonneg adj_101 6)
      _ = sc.T ^ 7 := by ring
      _ ≤ sc.T ^ 20 := pow_le_pow_right₀ pol_110 (by norm_num)
      _ ≤ h := h_lt_1099
  refine ⟨?_, ?_, hE, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    linarith
  ·
    have := mul_le_mul_of_nonneg_left (show 5 * Real.log 2 ≤ Real.log sc.Y by linarith) form_nonneg_of_mem
    linarith
  ·
    have : 0 ≤ (sc.n : ℝ) * Real.log sc.Y := mul_nonneg form_nonneg_of_mem (by linarith)
    linarith
  ·
    exact (h_le_419 20 25 (by norm_num)).trans h_le_7624
  ·
    rw [ten_101 10000 (1 / 10) (by norm_num)]
    exact h_loc_21562.trans (h_le_2393 50 10000 (by norm_num))
  ·
    have h_loc_10516 : Real.log sc.T ≤ Real.log (h * sc.T) := by rw [h_le_2736]; linarith
    have exh_100 : (c' : ℝ) * Real.log sc.T ≤ sc.n * 1 := by
      have : (c' : ℝ) ≤ 2 * c' + 1 := by linarith [(Nat.cast_nonneg c' : (0 : ℝ) ≤ c')]
      have := mul_le_mul this h_loc_10516 h_ne_zero_849 (by positivity)
      linarith
    have hme_102 : sc.T ^ c' ≤ Real.exp 1 ^ sc.n := by
      rw [← Real.log_le_log_iff (pow_pos h_loc_18580 _) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
      exact exh_100
    have he1 : Real.exp 1 ≤ 32 / 5 := by linarith [Real.exp_one_lt_d9]
    push_cast
    calc (5 : ℝ) ^ sc.n * sc.T ^ c' ≤ 5 ^ sc.n * (32 / 5) ^ sc.n :=
          mul_le_mul_of_nonneg_left (hme_102.trans (pow_le_pow_left₀ (Real.exp_pos 1).le he1 _)) (by positivity)
      _ = 2 ^ (5 * sc.n) := by rw [← mul_pow, pow_mul]; norm_num
  ·
    have exh_100 : ((2 * c' : ℕ) : ℝ) * Real.log (h * sc.T) ≤ sc.n * 1 := by
      push_cast
      linarith
    have hme_102 : (h * sc.T) ^ (2 * c') ≤ Real.exp 1 ^ sc.n := by
      rw [← Real.log_le_log_iff (pow_pos (mul_pos log_height_linear_family h_loc_18580) _) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_exp]
      exact exh_100
    have he1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    push_cast
    calc (2 : ℝ) ^ (5 * sc.n) * (h * sc.T) ^ (2 * c') ≤ 2 ^ (5 * sc.n) * 4 ^ sc.n :=
          mul_le_mul_of_nonneg_left (hme_102.trans (pow_le_pow_left₀ (Real.exp_pos 1).le he1 _)) (by positivity)
      _ = 2 ^ (7 * sc.n) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
          congr 1
          ring
      _ ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) h7
  ·
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_le_5806) h_loc_13112
  ·
    calc Θ ^ 3 * Real.sqrt N ≤ q * q ^ 25 := mul_le_mul (h_loc_13988 3 (by norm_num)) h_le_7748 h_le_7155 tan_101
      _ = q ^ 26 := by ring
      _ ≤ sc.T := by rw [h_loc_2425]; exact h_le_2393 26 100000 (by norm_num)
  ·
    have hD' : D ≤ h * q := h_le_3096.trans (mul_le_mul_of_nonneg_left h_le_2777 log_height_linear_family.le)
    have h_loc_9999 : (N : ℝ) * D ≤ q ^ 50 * (h * q) := mul_le_mul h_loc_21562 hD' hD0 (pow_nonneg tan_101 _)
    have h_le_8005 : (1 : ℝ) ≤ q ^ 51 := one_le_pow₀ tangent_size_one_of_height_axioms
    have h_loc_21054 : 2 * q ^ 51 ≤ q ^ 100000 := by
      calc 2 * q ^ 51 ≤ q * q ^ 51 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg tan_101 _)
        _ = q ^ 52 := by ring
        _ ≤ q ^ 100000 := h_le_2393 52 100000 (by norm_num)
    rw [h_loc_2425]
    calc (N : ℝ) * D + h ≤ q ^ 50 * (h * q) + h * q ^ 51 := add_le_add h_loc_9999 (le_mul_of_one_le_right log_height_linear_family.le h_le_8005)
      _ = h * (2 * q ^ 51) := by ring
      _ ≤ h * q ^ 100000 := mul_le_mul_of_nonneg_left h_loc_21054 log_height_linear_family.le
  ·
    have ho' : o ≤ (q ^ 50000)⁻¹ := hole.trans (le_of_eq (by rw [Real.rpow_neg adj_101, ten_101 50000 (1 / 2) (by norm_num)]))
    have hA1 : q ^ 25 * (q ^ 50000)⁻¹ ≤ (2 * q)⁻¹ := by
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (pow_pos h_mem_1226 _) (by linarith)]
      calc q ^ 25 * (2 * q) = 2 * q ^ 26 := by ring
        _ ≤ q * q ^ 26 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg tan_101 _)
        _ = q ^ 27 := by ring
        _ ≤ 1 * q ^ 50000 := by rw [one_mul]; exact h_le_2393 27 50000 (by norm_num)
    have hB1 : (q ^ 100000)⁻¹ ≤ (2 * q)⁻¹ := inv_anti₀ (by linarith) (by
      calc 2 * q ≤ q * q := mul_le_mul_of_nonneg_right (by linarith) tan_101
        _ = q ^ 2 := by ring
        _ ≤ q ^ 100000 := h_le_2393 2 100000 (by norm_num))
    have hso : Real.sqrt N * o ≤ q ^ 25 * (q ^ 50000)⁻¹ := mul_le_mul h_le_7748 ho' h_le_1001 (pow_nonneg tan_101 _)
    have h_loc_24483 : (2 * q)⁻¹ + (2 * q)⁻¹ = q⁻¹ := by
      rw [← two_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
    have h_le_6669 : q⁻¹ ≤ (Θ ^ 10)⁻¹ := inv_anti₀ (pow_pos (by linarith) _) (h_loc_13988 10 (by norm_num))
    rw [one_div, h_loc_2425]
    linarith
  ·
    linarith
  ·
    exact one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
  ·
    rw [Fintype.card_sum]
    have h3 : 3 * (q * q ^ 25) ≤ sc.T := by
      rw [h_loc_2425]
      calc 3 * (q * q ^ 25) ≤ q * (q * q ^ 25) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg tan_101 (pow_nonneg tan_101 _))
        _ = q ^ 27 := by ring
        _ ≤ q ^ 100000 := h_le_2393 27 100000 (by norm_num)
    linarith
  ·
    have h_loc_20339 : (N : ℝ) * Θ ^ 4 ≤ q ^ 51 := by
      have := mul_le_mul h_loc_21562 (h_loc_13988 4 (by norm_num)) (pow_nonneg h_le_3767 _) (pow_nonneg tan_101 _)
      calc (N : ℝ) * Θ ^ 4 ≤ q ^ 50 * q := this
        _ = q ^ 51 := by ring
    have h_loc_22882 : (10 : ℝ) ^ 11 * q ^ 51 ≤ sc.T ^ 2 := by
      rw [h_loc_2425]
      calc (10 : ℝ) ^ 11 * q ^ 51 ≤ q * q ^ 51 :=
            mul_le_mul_of_nonneg_right (le_trans (by norm_num) h_lt_450) (pow_nonneg tan_101 _)
        _ = q ^ 52 := by ring
        _ ≤ (q ^ 100000) ^ 2 := by rw [← pow_mul]; exact h_le_2393 _ _ (by norm_num)
    rw [hsum, Fintype.card_sum]
    push_cast
    rw [hA]
    exact WeightCutoffBounds.theta_parameter_bound hN1 log_height_linear_family h_le_3096 h_le_5806 matrix_comparison_of_local_data h_loc_9783 form_nonneg_of_mem h_loc_1916 h_le_8612 hE h_loc_15010 hε0 h_le_5723 hlt_103.le h_le_3447 hQ h_loc_20339 h_loc_22882
  ·
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ten_101 100 (1 / 1000) (by norm_num)]
    push_cast
    rw [Real.log_pow]
    have h_le_274 : (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) ≤ q :=
      (mul_le_mul (by linarith) h_loc_15010 h_loc_1940 h_le_3767).trans (by simpa [sq] using h_loc_13988 2 (by norm_num))
    have h_loc_15795 : (N : ℝ) * ((Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2)) ≤ q ^ 50 * q :=
      mul_le_mul h_loc_21562 h_le_274 (mul_nonneg matrix_comparison_of_local_data h_loc_1940) (pow_nonneg tan_101 _)
    have h_loc_21054 : 2 * (q ^ 50 * q) ≤ q ^ 100 := by
      calc 2 * (q ^ 50 * q) ≤ q * (q ^ 50 * q) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (pow_nonneg tan_101 _) tan_101)
        _ = q ^ 52 := by ring
        _ ≤ q ^ 100 := h_le_2393 52 100 (by norm_num)
    linarith
  ·
    have g1 : (N : ℝ) * Λ ≤ N * Θ := mul_le_mul_of_nonneg_left h_le_3539 lie_103
    have g2 : 2 * Θ ^ 10 ≤ Θ * Θ ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h_le_3767 _)
    have lift_compatibility_of_intertwining : Θ ^ 11 ≤ Θ ^ 25 := h_le_419 11 25 (by norm_num)
    have level_subgroup_of_matrix_and_polynomial : (N : ℝ) ≤ N * Θ := le_mul_of_one_le_right lie_103 h_le_5806
    have polynomial_bound_of_joint_filtration : 2 * Θ ≤ Θ ^ 11 := by
      have : Θ ^ 2 ≤ Θ ^ 11 := h_le_419 2 11 (by norm_num)
      have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ Θ by linarith) h_le_3767
      linarith
    have determinant_bounds_of_local_subgroups : (N : ℝ) * (2 * Θ) ≤ N * Θ ^ 11 := mul_le_mul_of_nonneg_left polynomial_bound_of_joint_filtration lie_103
    have continuous_polynomial_of_lie_reduction : Θ * Θ ^ 10 = Θ ^ 11 := by ring
    linarith
  ·
    rw [Fintype.card_sum]
    have hTi : sc.T⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos pol_110
    have h_le_5064 : Θ ≤ Θ ^ 13 := by simpa using h_le_419 1 13 (by norm_num)
    have h_loc_22141 : Θ ^ 13 ≤ Θ ^ 13 * Real.sqrt N := le_mul_of_one_le_right (pow_nonneg h_le_3767 _) h_loc_13112
    linarith
  ·
    rw [hsum, Fintype.card_sum]
    push_cast
    rw [hA]
    exact WeightCutoffBounds.small_product_error_bound hN1 log_height_linear_family val_151 (by linarith) hε0 hE h_loc_16734 hQ h_iff_20
  ·
    rw [Real.rpow_neg adj_101, ten_101 90000 (9 / 10) (by norm_num), one_div, div_eq_mul_inv]
    have h5 : 5 * (q ^ 100000)⁻¹ ≤ (q ^ 90000)⁻¹ := by
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (pow_pos h_mem_1226 _) (pow_pos h_mem_1226 _)]
      calc 5 * q ^ 90000 ≤ q * q ^ 90000 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg tan_101 _)
        _ = q ^ 90001 := by ring
        _ ≤ 1 * q ^ 100000 := by rw [one_mul]; exact h_le_2393 _ _ (by norm_num)
    have hTi : sc.T⁻¹ = (q ^ 100000)⁻¹ := by rw [h_loc_2425]
    linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.FiniteResidueFamilies
