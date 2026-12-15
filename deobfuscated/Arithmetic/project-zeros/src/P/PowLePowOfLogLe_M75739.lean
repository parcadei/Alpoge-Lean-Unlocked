module

public import P.UltrascaleModularBounds_M00699

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.ResidueCardinality

open com_125

private theorem pow_le_pow_of_log_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k m : ℕ)
    (h : (k : ℝ) * Real.log a ≤ (m : ℝ) * Real.log b) : a ^ k ≤ b ^ m := by
  rw [← Real.exp_log (pow_pos ha k), ← Real.exp_log (pow_pos hb m), Real.log_pow, Real.log_pow]
  exact Real.exp_le_exp.mpr h

set_option maxHeartbeats 800000 in
theorem exists_weighted_scale_bound : ∀ c' : ℕ, ∃ h_arg_3977 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ,
    ∀ {B x h_arg_11094 Θ : ℝ} {sc : RationalUltrascale} {h η : ℝ} {σ : Type} [Fintype σ] [Nonempty σ] {e N : ℕ} {f : σ → ℕ}
      {D o ε : ℝ} {W : σ → ℝ},
    1 ≤ x → ScaleStepHypotheses ce c C₀ B x h_arg_11094 Θ sc h η (Fintype.card σ) → 0 ≤ D → D ≤ h * Θ → 0 ≤ o →
    o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 / 2 → 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
    (e : ℝ) * Real.log 2 ≤ h_arg_11094 → (∀ α, 5 * sc.n ≤ f α) → (∀ α, f α + 2 * sc.n ≤ e) → Θ ^ 25 ≤ N →
    (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → (∀ α, 0 ≤ W α ∧ W α ≤ sc.n) →
    h_arg_11094 ≤ sc.T / 4 ∧ (5 * sc.n : ℝ) * Real.log 2 ≤ sc.T / 4 ∧ 100 ≤ (e : ℝ) * Real.log 2 ∧ sc.n * Real.log sc.Y ≤ e * Real.log 2 ∧
      Θ ^ 20 ≤ N ∧ (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) ∧
      (∀ α, (5 : ℝ) ^ sc.n * sc.T ^ c' ≤ ((2 ^ f α : ℕ) : ℝ)) ∧
      (∀ α, ((2 ^ f α : ℕ) : ℝ) * (h * sc.T) ^ (2 * c') ≤ ((2 ^ e : ℕ) : ℝ)) ∧
      1 ≤ Θ ^ 3 * Real.sqrt N ∧ Θ ^ 3 * Real.sqrt N ≤ sc.T ∧ N * D + h ≤ h * sc.T ∧
      Real.sqrt N * o + 1 / sc.T ≤ (Θ ^ 10)⁻¹ ∧ ε + η ≤ 1 ∧
      2 * (Θ ^ 3 * Real.sqrt N) + Θ ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T ≤
        Θ ^ 13 * Real.sqrt N ∧
      (N * D + h) - N * ∑ α, h * W α *
          ((e : ℝ) * Real.log 2 - Real.log ((2 ^ f α : ℕ) : ℝ) - (2 * c' + 1) * Real.log (h * sc.T)) +
        ((Fintype.card σ * N : ℕ) : ℝ) * h *
          (20 * (ε + η) * sc.n * ((e : ℝ) * Real.log 2) ^ 2 + 10 / ((e : ℝ) * Real.log 2)) ≤
        N * (D - h * (∑ α, W α * ((e : ℝ) - f α)) * Real.log 2) +
          C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2) ∧
      (Real.sqrt N * o + 1 / sc.T) + 2 / sc.T ≤ Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ)) ∧
      (ε + η) + Θ ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) ≤ ε + 2 * η := by
  intro c'
  refine ⟨0, 2, 30, by norm_num, fun ce _ => ⟨4000 * (c' + 12), ?_⟩⟩
  intro B x h_arg_11094 Θ sc h η σ _ _ e N f D o ε W hx s hD0 h_loc_10102 h_le_1001 h_le_8337 hε0 congruent_one_pow h_loc_24771 h_loc_17068 h_loc_2073 hf2 h_le_7624 h_loc_17465 hW
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_loc_7234 : (100 : ℝ) ≤ Θ := s.step.ge
  have h_le_3767 : 0 < Θ := by linarith
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_loc_18456 : Θ ^ (4000 * (c' + 12)) ≤ sc.T := s.step.pow_le
  have h_le_3732 : (1 : ℝ) ≤ h := (one_le_pow₀ pol_110).trans s.exists_normal_closure_valuations.scale_pow_le_2
  have log_height_linear_family : 0 < h := by linarith
  have h_le_3076 : sc.T ≤ h * sc.T := le_mul_of_one_le_left adj_101.le h_le_3732
  have coefficient_norm_4 : 1 ≤ Real.log (h * sc.T) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (h * sc.T) :=
        Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have h_lt_325 : 0 ≤ Real.log (h * sc.T) := by linarith
  have h_loc_1099 := s.mul_log_height_le_dim
  push_cast at h_loc_1099
  have h_ne_zero_1184 : (0 : ℝ) ≤ c' := Nat.cast_nonneg c'
  have h_loc_12680 : (48000 : ℝ) ≤ sc.n := by
    linarith [mul_le_mul_of_nonneg_left coefficient_norm_4 (by positivity : (0 : ℝ) ≤ 4000 * ((c' : ℝ) + 12))]
  have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := by linarith
  have hn1 : (1 : ℝ) ≤ sc.n := by linarith
  have extension_size_le : (2 * (c' : ℝ) + 1) * Real.log (h * sc.T) ≤ sc.n := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : 2 * (c' : ℝ) + 1 ≤ 4000 * ((c' : ℝ) + 12)) h_lt_325]
  have h_le_6152 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log adj_101 h_le_3076
  have h_loc_3903 : Real.log sc.T ≤ Θ := h_le_6152.trans s.step.hT
  have h_le_5037 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_loc_5194 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have h_le_4077 : 1 ≤ Real.log 4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  obtain ⟨α₀⟩ := ‹Nonempty σ›
  have h_le_7387 : 2 * sc.n ≤ e := by have := hf2 α₀; omega
  have h_loc_19804 : 2 * (sc.n : ℝ) ≤ e := by exact_mod_cast h_le_7387
  have hnl : 2 * (sc.n : ℝ) * Real.log 2 ≤ e * Real.log 2 :=
    mul_le_mul_of_nonneg_right h_loc_19804 (by linarith)
  have h_le_1351 : 48000 * Real.log 2 ≤ (sc.n : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right h_loc_12680 (by linarith)
  have h_le_7761 : 100 ≤ (e : ℝ) * Real.log 2 := by linarith
  have h_le_881 : h_arg_11094 ≤ Θ := s.theta_lower_bound
  have hlt_103 : 0 < η := s.inv_sq_pos
  have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have h_loc_20499 : (Fintype.card σ : ℝ) ≤ Θ := s.step.names
  have hN1 : (1 : ℝ) ≤ N := (one_le_pow₀ h_le_5806).trans h_le_7624
  have lie_103 : (0 : ℝ) ≤ N := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sc.T ^ (1 / 4000 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; exact Real.rpow_pos_of_pos adj_101 _
  have h_mem_1506 : ∀ k : ℕ, u ^ k = sc.T ^ ((k : ℝ) / 4000) := by
    intro k
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    congr 1; ring
  have h_loc_23 : sc.T = u ^ 4000 := by rw [h_mem_1506]; norm_num
  have hN2 : (N : ℝ) ≤ u ^ 2 := by
    have h2 : ((2 : ℕ) : ℝ) / 4000 = 1 / 2000 := by norm_num
    rw [h_mem_1506, h2]; exact h_loc_17465
  have h_loc_11533 : Real.sqrt sc.T = u ^ 2000 := by
    rw [Real.sqrt_eq_rpow, h_mem_1506]; congr 1; norm_num
  have h_le_5124 : Θ ^ (c' + 12) ≤ u := by
    have h1 : (Θ ^ (c' + 12)) ^ 4000 ≤ u ^ 4000 := by
      rw [← pow_mul, ← h_loc_23, show (c' + 12) * 4000 = 4000 * (c' + 12) by ring]; exact h_loc_18456
    exact le_of_pow_le_pow_left₀ (by norm_num) hu0.le h1
  have h_le_999 : ∀ k : ℕ, k ≤ 12 → Θ ^ k ≤ u := fun k hk =>
    (pow_le_pow_right₀ h_le_5806 (by omega)).trans h_le_5124
  have h_le_4845 : Θ ≤ u := by simpa using h_le_999 1 (by norm_num)
  have h_le_7587 : (100 : ℝ) ≤ u := h_loc_7234.trans h_le_4845
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have h_le_4654 : u ^ 2 ≤ sc.T := by rw [h_loc_23]; exact pow_le_pow_right₀ hu1 (by norm_num)
  have hu2 : 100 * u ≤ u ^ 2 := by nlinarith
  have height_cons_one_le_sum : 0 < u⁻¹ := inv_pos.2 hu0
  have hv1 : u⁻¹ ≤ 1 / 100 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 100) h_le_7587; linarith
  have hsN : Real.sqrt N ≤ u := by
    calc Real.sqrt N ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt hN2
      _ = u := Real.sqrt_sq hu0.le
  have h_loc_13112 : 1 ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN1
  have hTi : 1 / sc.T = u⁻¹ ^ 4000 := by rw [h_loc_23, one_div, inv_pow]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    linarith
  ·
    linarith
  · exact h_le_7761
  ·
    by_cases h0 : 0 ≤ (sc.n : ℝ) * Real.log sc.Y
    · linarith
    · push_neg at h0; linarith
  · exact (pow_le_pow_right₀ h_le_5806 (by norm_num)).trans h_le_7624
  · exact h_loc_17465.trans (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num))
  ·
    intro α
    have hme_102 : sc.T ^ c' ≤ (4 : ℝ) ^ sc.n := by
      refine pow_le_pow_of_log_le adj_101 (by norm_num) c' sc.n ?_
      linarith [mul_le_mul_of_nonneg_left h_le_6152 h_ne_zero_1184, mul_nonneg h_ne_zero_1184 h_lt_325,
        mul_le_mul_of_nonneg_left h_le_4077 form_nonneg_of_mem]
    calc (5 : ℝ) ^ sc.n * sc.T ^ c' ≤ 5 ^ sc.n * 4 ^ sc.n :=
          mul_le_mul_of_nonneg_left hme_102 (by positivity)
      _ = 20 ^ sc.n := by rw [← mul_pow]; norm_num
      _ ≤ 32 ^ sc.n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = 2 ^ (5 * sc.n) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ f α := pow_le_pow_right₀ (by norm_num) (h_loc_2073 α)
      _ = ((2 ^ f α : ℕ) : ℝ) := by push_cast; ring
  ·
    intro α
    have h4 : (h * sc.T) ^ (2 * c') ≤ (4 : ℝ) ^ sc.n := by
      refine pow_le_pow_of_log_le (by positivity) (by norm_num) (2 * c') sc.n ?_
      push_cast
      linarith [mul_le_mul_of_nonneg_left h_le_4077 form_nonneg_of_mem, mul_nonneg h_ne_zero_1184 h_lt_325]
    calc ((2 ^ f α : ℕ) : ℝ) * (h * sc.T) ^ (2 * c') ≤ 2 ^ f α * 4 ^ sc.n := by
          push_cast; exact mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 2 ^ (f α + 2 * sc.n) := by rw [pow_add, pow_mul]; norm_num
      _ ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) (hf2 α)
      _ = ((2 ^ e : ℕ) : ℝ) := by push_cast; ring
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_le_5806) h_loc_13112
  ·
    calc Θ ^ 3 * Real.sqrt N ≤ u * u :=
          mul_le_mul (h_le_999 3 (by norm_num)) hsN (Real.sqrt_nonneg _) hu0.le
      _ = u ^ 2 := by ring
      _ ≤ sc.T := h_le_4654
  ·
    have h_loc_14607 : D ≤ h * u := h_loc_10102.trans (mul_le_mul_of_nonneg_left h_le_4845 log_height_linear_family.le)
    have h_loc_9999 : (N : ℝ) * D ≤ u ^ 2 * (h * u) := mul_le_mul hN2 h_loc_14607 hD0 (by positivity)
    have hu3 : (1 : ℝ) ≤ u ^ 3 := one_le_pow₀ hu1
    have h_lt_332 : u ^ 4 ≤ u ^ 4000 := pow_le_pow_right₀ hu1 (by norm_num)
    have h_le_926 : u ^ 3 + 1 ≤ u ^ 4000 := by
      linarith [mul_le_mul_of_nonneg_right h_le_7587 (by positivity : (0 : ℝ) ≤ u ^ 3)]
    rw [h_loc_23]
    linarith [mul_le_mul_of_nonneg_left h_le_926 log_height_linear_family.le]
  ·
    have h_le_273 : o ≤ u⁻¹ ^ 2000 := by
      rw [inv_pow, ← h_loc_11533, Real.sqrt_eq_rpow, ← Real.rpow_neg adj_101.le]; exact h_le_8337
    have h_le_5043 : Real.sqrt N * o ≤ u * u⁻¹ ^ 2000 := mul_le_mul hsN h_le_273 h_le_1001 hu0.le
    have hw : u * u⁻¹ ^ 2000 = u⁻¹ ^ 1999 := by
      rw [show u * u⁻¹ ^ 2000 = u⁻¹ ^ 1999 * (u * u⁻¹) by ring, mul_inv_cancel₀ hu0.ne', mul_one]
    have h_loc_12274 : u⁻¹ ≤ (Θ ^ 10)⁻¹ := inv_anti₀ (pow_pos h_le_3767 10) (h_le_999 10 (by norm_num))
    have p1 : u⁻¹ ^ 1999 ≤ u⁻¹ ^ 2 := pow_le_pow_of_le_one height_cons_one_le_sum.le (by linarith) (by norm_num)
    have p2 : u⁻¹ ^ 4000 ≤ u⁻¹ ^ 2 := pow_le_pow_of_le_one height_cons_one_le_sum.le (by linarith) (by norm_num)
    have projection_eq_of_bracket_eq_zero : u⁻¹ ^ 2 ≤ u⁻¹ * (1 / 100) := by rw [sq]; exact mul_le_mul_of_nonneg_left hv1 height_cons_one_le_sum.le
    rw [hTi]
    linarith
  · linarith [s.step.error_le_inv_two_pow]
  ·
    have h_mem_1607 : Real.sqrt (Fintype.card σ : ℝ) ≤ Θ / 10 := by
      have h1 : Real.sqrt (Fintype.card σ : ℝ) ≤ Real.sqrt Θ := Real.sqrt_le_sqrt h_loc_20499
      have h2 := Real.mul_self_sqrt h_le_3767.le
      have h3 := Real.sqrt_nonneg Θ
      nlinarith [sq_nonneg (Real.sqrt Θ - 10)]
    have hcast : Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) =
        Real.sqrt (Fintype.card σ : ℝ) * Real.sqrt N := by
      push_cast; exact Real.sqrt_mul (Nat.cast_nonneg _) _
    rw [hcast]
    have hs0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    have h_le_4072 : 0 ≤ Θ ^ 11 := by positivity
    have shifted_commutator_sandwich_eq_zero : Θ ^ 11 * (Real.sqrt (Fintype.card σ : ℝ) * Real.sqrt N) * Real.log sc.T ≤
        Θ ^ 11 * (Θ / 10 * Real.sqrt N) * Θ := by
      apply mul_le_mul _ h_loc_3903 h_le_5037 (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_mem_1607 hs0) h_le_4072
    have mul_106 : 100 * Θ ^ 3 ≤ Θ ^ 13 := by
      have : 100 ≤ Θ ^ 10 := h_loc_7234.trans (le_self_pow₀ h_le_5806 (by norm_num))
      linarith [mul_le_mul_of_nonneg_left this (pow_pos h_le_3767 3).le, show Θ ^ 13 = Θ ^ 3 * Θ ^ 10 by ring]
    linarith [mul_le_mul_of_nonneg_right mul_106 hs0, mul_nonneg (pow_pos h_le_3767 13).le hs0]
  ·
    have h_loc_15409 : ∀ α, Real.log ((2 ^ f α : ℕ) : ℝ) = f α * Real.log 2 := by
      intro α; push_cast; exact Real.log_pow _ _
    have h_loc_5629 : ∀ α, h * (W α * ((e : ℝ) - f α)) * Real.log 2 -
        h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * sc.n ≤
        h * W α * ((e : ℝ) * Real.log 2 - Real.log ((2 ^ f α : ℕ) : ℝ) -
          (2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) := by
      intro α
      rw [h_loc_15409]
      have local_valuation_transfer_of_variable_family : h * W α * ((e : ℝ) * Real.log 2 - f α * Real.log 2 -
          (2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) -
          (h * (W α * ((e : ℝ) - f α)) * Real.log 2 -
            h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * sc.n) =
          h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * (sc.n - W α) := by ring
      have hnn : 0 ≤ h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * (sc.n - W α) :=
        mul_nonneg (mul_nonneg log_height_linear_family.le (mul_nonneg (by positivity) h_lt_325)) (sub_nonneg.2 (hW α).2)
      linarith
    have key : h * (∑ α, W α * ((e : ℝ) - f α)) * Real.log 2 -
        (Fintype.card σ : ℝ) * (h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * sc.n) ≤
        ∑ α, h * W α * ((e : ℝ) * Real.log 2 - Real.log ((2 ^ f α : ℕ) : ℝ) -
          (2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) := by
      calc _ = ∑ α, (h * (W α * ((e : ℝ) - f α)) * Real.log 2 -
            h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * sc.n) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum fun α _ => h_loc_5629 α
    have hK := mul_le_mul_of_nonneg_left key lie_103
    have h_loc_17529 : ((Fintype.card σ * N : ℕ) : ℝ) = (Fintype.card σ : ℝ) * N := by push_cast; ring
    rw [h_loc_17529]
    have h_lt_360 : 0 < h_arg_11094 := by linarith [s.hundred_le]
    have h_loc_13417 : η ≤ (h_arg_11094 ^ 2)⁻¹ := by
      have := s.scale_eq_4
      simp only [Nat.cast_ofNat] at this
      rwa [Real.rpow_neg h_lt_360.le, Real.rpow_two] at this
    have h_loc_1940 : 0 ≤ (e : ℝ) * Real.log 2 := by linarith
    have h_loc_15010 : ((e : ℝ) * Real.log 2) ^ 2 ≤ h_arg_11094 ^ 2 := pow_le_pow_left₀ h_loc_1940 h_loc_17068 2
    have h_loc_16734 : η * ((e : ℝ) * Real.log 2) ^ 2 ≤ 1 := by
      calc η * ((e : ℝ) * Real.log 2) ^ 2 ≤ (h_arg_11094 ^ 2)⁻¹ * h_arg_11094 ^ 2 :=
            mul_le_mul h_loc_13417 h_loc_15010 (sq_nonneg _) (inv_nonneg.2 (sq_nonneg _))
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 h_lt_360.ne')
    have h_le_1157 : 1 ≤ (sc.n : ℝ) * sc.n := one_le_mul_of_one_le_of_one_le hn1 hn1
    have hP0 : 0 ≤ (Fintype.card σ : ℝ) * N * h := mul_nonneg (mul_nonneg (by positivity) lie_103) log_height_linear_family.le
    have hA : (Fintype.card σ : ℝ) * N * h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T) * sc.n) ≤
        (Fintype.card σ : ℝ) * N * h * (sc.n * sc.n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right extension_size_le form_nonneg_of_mem) hP0
    have hB : (Fintype.card σ : ℝ) * N * h * (η * ((e : ℝ) * Real.log 2) ^ 2 * sc.n) ≤
        (Fintype.card σ : ℝ) * N * h * (sc.n * sc.n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h_loc_16734.trans hn1) form_nonneg_of_mem) hP0
    have hlo_156 : 10 / ((e : ℝ) * Real.log 2) ≤ sc.n * sc.n := by
      rw [div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_right h_le_1157 h_loc_1940]
    have hC : (Fintype.card σ : ℝ) * N * h * (10 / ((e : ℝ) * Real.log 2)) ≤
        (Fintype.card σ : ℝ) * N * h * (sc.n * sc.n) := mul_le_mul_of_nonneg_left hlo_156 hP0
    have hMN : 1 ≤ (Fintype.card σ : ℝ) * N * (sc.n * sc.n) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 hN1) h_le_1157
    have hD := mul_le_mul_of_nonneg_left hMN log_height_linear_family.le
    have hE : 0 ≤ (Fintype.card σ : ℝ) * N * h * (ε * sc.n * ((e : ℝ) * Real.log 2) ^ 2) :=
      mul_nonneg hP0 (mul_nonneg (mul_nonneg hε0 form_nonneg_of_mem) (sq_nonneg _))
    linarith [hK, hA, hB, hC, hD, hE]
  ·
    have h_loc_15072 : sc.T ^ (-(9 / 10 : ℝ)) = u⁻¹ ^ 3600 := by
      rw [Real.rpow_neg adj_101.le, inv_pow]; congr 1; rw [h_mem_1506]; congr 1; norm_num
    have h_loc_20011 : 2 / sc.T = 2 * u⁻¹ ^ 4000 := by rw [div_eq_mul_inv, h_loc_23, inv_pow]
    have q : u⁻¹ ^ 4000 = u⁻¹ ^ 3600 * u⁻¹ ^ 400 := by rw [← pow_add]
    have definable_formula_exists_arrays : u⁻¹ ^ 400 ≤ u⁻¹ := pow_le_of_le_one height_cons_one_le_sum.le (by linarith) (by norm_num)
    have eva_104 := mul_le_mul_of_nonneg_left (definable_formula_exists_arrays.trans hv1) (pow_nonneg height_cons_one_le_sum.le 3600)
    rw [hTi, h_loc_20011, h_loc_15072, q]
    linarith [pow_nonneg height_cons_one_le_sum.le 3600]
  ·
    have h_le_6690 : sc.T ^ (-(1 / 4 : ℝ)) = u⁻¹ ^ 1000 := by
      rw [Real.rpow_neg adj_101.le, inv_pow]; congr 1; rw [h_mem_1506]; congr 1; norm_num
    have h_le_2539 : Θ⁻¹ ≤ η := (inv_le_comm₀ hlt_103 h_le_3767).1 s.step.eta
    have r1 : u⁻¹ ^ 1000 ≤ (Θ ^ 11)⁻¹ :=
      (pow_le_of_le_one height_cons_one_le_sum.le (by linarith) (by norm_num)).trans
        (inv_anti₀ (pow_pos h_le_3767 11) (h_le_999 11 (by norm_num)))
    have h_loc_8636 : Θ ^ 10 * (Θ ^ 11)⁻¹ = Θ⁻¹ := by
      rw [show Θ ^ 11 = Θ ^ 10 * Θ by ring, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero 10 h_le_3767.ne'), one_mul]
    have r2 : Θ ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) ≤ Θ⁻¹ := by
      rw [h_le_6690, ← h_loc_8636]; exact mul_le_mul_of_nonneg_left r1 (by positivity)
    linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.ResidueCardinality
