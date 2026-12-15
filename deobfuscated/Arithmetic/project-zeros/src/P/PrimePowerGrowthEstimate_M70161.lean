module
public import Mathlib

@[expose] public section

namespace com_125

theorem prime_power_growth_estimate (c : ℕ) (q₀ : Nat.Primes) {n n₁ k : ℕ} {T τ Y β : ℝ} (hn : n ≤ n₁)
    (hT : (n : ℝ) + 2 ≤ T) (hq₀ : ((q₀ : ℕ) : ℝ) ≤ T) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hβ : 1 ≤ β) (h_mem_1684 : β⁻¹ ≤ τ)
    (hY : 1 ≤ Y) (hei_109 : Y ^ n₁ * (β * T) ^ (10 * (c + 5) * (n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k)
    (height_linear_forms_le : ((q₀ : ℕ) : ℝ) ^ (2 * k * (n₁ + 2)) ≤ Real.exp T) :
    ∃ b b₀ b₁ : ℕ, 1 ≤ b ∧ 2 * b * n ≤ b₁ ∧ b₁ + 2 * b * n + b ≤ b₀ ∧ 2 * b * n + n + 4 * b ≤ b₀ ∧
      2 * b * n + b₀ = k ∧ T ^ c ≤ ((q₀ : ℕ) : ℝ) ^ b ∧ 8 * ((n : ℝ) + 1) / ((q₀ : ℕ) : ℝ) ^ b ≤ τ ∧
      32 * ((n : ℝ) + 1) * Y ^ n₁ ≤ τ * ((q₀ : ℕ) : ℝ) ^ b₁ ∧ Y ^ n₁ * (β * T) ^ c ≤ ((q₀ : ℕ) : ℝ) ^ b₁ ∧
      ((n : ℝ) + 2) * (2 * b * n + b + b₀ + b₁) * Real.log (q₀ : ℕ) ≤ T := by
  classical
  set q : ℝ := ((q₀ : ℕ) : ℝ) with h_arg_1052
  set B : ℝ := β * T with h_arg_4920
  have rat_norm_inv_two_le_one : (2 : ℝ) ≤ q := by
    have h := q₀.2.two_le
    rw [h_arg_1052]
    exact_mod_cast h
  have tangent_size_one_of_height_axioms : (1 : ℝ) < q := by linarith
  have tan_101 : (0 : ℝ) < q := by linarith
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := n.cast_nonneg
  have polynomial_relation_iff : (2 : ℝ) ≤ T := by linarith
  have adj_101 : (0 : ℝ) < T := by linarith
  have h_ne_zero_1056 : (0 : ℝ) < β := by linarith
  have h_loc_17789 : T ≤ B := le_mul_of_one_le_left adj_101.le hβ
  have submodule_independence : (2 : ℝ) ≤ B := le_trans polynomial_relation_iff h_loc_17789
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB0 : (0 : ℝ) ≤ B := by linarith
  have h_loc_18040 : q ≤ B := le_trans hq₀ h_loc_17789
  have h_loc_15369 : 1 ≤ τ * β := by
    have h := mul_le_mul_of_nonneg_right h_mem_1684 h_ne_zero_1056.le
    rwa [inv_mul_cancel₀ h_ne_zero_1056.ne'] at h
  have h_le_6454 : (1 : ℝ) ≤ Y ^ n₁ := one_le_pow₀ hY
  obtain ⟨b, hb, h_le_8748⟩ : ∃ b : ℕ, B ^ (c + 4) ≤ q ^ b ∧ ∀ m < b, ¬ B ^ (c + 4) ≤ q ^ m := by
    have hex : ∃ b : ℕ, B ^ (c + 4) ≤ q ^ b := by
      obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (B ^ (c + 4)) tangent_size_one_of_height_axioms
      exact ⟨b, hb.le⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · exfalso
      rw [h, pow_zero] at hb
      have h1 : (2 : ℝ) ^ (c + 4) ≤ B ^ (c + 4) := pow_le_pow_left₀ (by norm_num) submodule_independence _
      have h2 : (1 : ℝ) < 2 ^ (c + 4) := one_lt_pow₀ (by norm_num) (by omega)
      linarith
    · exact h
  have h_loc_11041 : q ^ b ≤ B ^ (c + 5) := by
    have hlt : q ^ (b - 1) < B ^ (c + 4) := not_le.mp (h_le_8748 (b - 1) (by omega))
    have hsplit : q ^ b = q ^ (b - 1) * q := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hsplit, pow_succ]
    exact mul_le_mul hlt.le h_loc_18040 tan_101.le (by positivity)
  obtain ⟨b₁', h_le_6015, h_arg_9360⟩ : ∃ b : ℕ, Y ^ n₁ * B ^ (c + 6) ≤ q ^ b ∧
      ∀ m < b, ¬ Y ^ n₁ * B ^ (c + 6) ≤ q ^ m := by
    have hex : ∃ b : ℕ, Y ^ n₁ * B ^ (c + 6) ≤ q ^ b := by
      obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (Y ^ n₁ * B ^ (c + 6)) tangent_size_one_of_height_axioms
      exact ⟨b, hb.le⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hX₁ : (1 : ℝ) ≤ Y ^ n₁ * B ^ (c + 6) := one_le_mul_of_one_le_of_one_le h_le_6454 (one_le_pow₀ hB1)
  have h_le_4523 : q ^ b₁' ≤ q * (Y ^ n₁ * B ^ (c + 6)) := by
    rcases Nat.eq_zero_or_pos b₁' with h | h
    · rw [h, pow_zero]
      nlinarith
    · have hlt : q ^ (b₁' - 1) < Y ^ n₁ * B ^ (c + 6) := not_le.mp (h_arg_9360 (b₁' - 1) (by omega))
      have hsplit : q ^ b₁' = q * q ^ (b₁' - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left hlt.le tan_101.le
  set b₁ := max b₁' (2 * b * n) with h_arg_5928
  have h_le_1359 : q ^ b₁ ≤ B * (Y ^ n₁ * B ^ (c + 6)) * B ^ (2 * n * (c + 5)) := by
    have ten_101 : (1 : ℝ) ≤ B ^ (2 * n * (c + 5)) := one_le_pow₀ hB1
    rcases le_total b₁' (2 * b * n) with h | h
    · rw [h_arg_5928, max_eq_right h]
      have h1 : q ^ (2 * b * n) = (q ^ b) ^ (2 * n) := by rw [← pow_mul]; ring_nf
      have h2 : (q ^ b) ^ (2 * n) ≤ (B ^ (c + 5)) ^ (2 * n) := pow_le_pow_left₀ (by positivity) h_loc_11041 _
      have h3 : (B ^ (c + 5)) ^ (2 * n) = B ^ (2 * n * (c + 5)) := by rw [← pow_mul]; ring_nf
      have h4 : (1 : ℝ) ≤ B * (Y ^ n₁ * B ^ (c + 6)) := one_le_mul_of_one_le_of_one_le hB1 hX₁
      rw [h1]
      calc (q ^ b) ^ (2 * n) ≤ B ^ (2 * n * (c + 5)) := h3 ▸ h2
        _ = 1 * B ^ (2 * n * (c + 5)) := by ring
        _ ≤ B * (Y ^ n₁ * B ^ (c + 6)) * B ^ (2 * n * (c + 5)) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
    · rw [h_arg_5928, max_eq_left h]
      calc q ^ b₁' ≤ q * (Y ^ n₁ * B ^ (c + 6)) := h_le_4523
        _ ≤ B * (Y ^ n₁ * B ^ (c + 6)) := mul_le_mul_of_nonneg_right h_loc_18040 (by positivity)
        _ = B * (Y ^ n₁ * B ^ (c + 6)) * 1 := by ring
        _ ≤ B * (Y ^ n₁ * B ^ (c + 6)) * B ^ (2 * n * (c + 5)) :=
          mul_le_mul_of_nonneg_left ten_101 (by positivity)
  have val_151 : 4 * b * n + b₁ + b ≤ k := by
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : (c + 5) * (4 * n + 1) + (1 + (c + 6) + 2 * n * (c + 5)) ≤ 10 * (c + 5) * (n + 1) := by
      nlinarith [Nat.zero_le (c * n)]
    have hle : q ^ (4 * b * n + b₁ + b) ≤ q ^ k := by
      calc q ^ (4 * b * n + b₁ + b) = (q ^ b) ^ (4 * n + 1) * q ^ b₁ := by
            rw [← pow_mul, ← pow_add]; ring_nf
        _ ≤ (B ^ (c + 5)) ^ (4 * n + 1) * (B * (Y ^ n₁ * B ^ (c + 6)) * B ^ (2 * n * (c + 5))) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) h_loc_11041 _) h_le_1359 (by positivity) (by positivity)
        _ = Y ^ n₁ * B ^ ((c + 5) * (4 * n + 1) + (1 + (c + 6) + 2 * n * (c + 5))) := by
            rw [← pow_mul]; ring
        _ ≤ Y ^ n₁ * B ^ (10 * (c + 5) * (n + 1)) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 parabolic_lie_automorphism_exp_of_nilpotent_ad) (by positivity)
        _ ≤ q ^ k := hei_109
    exact (pow_le_pow_iff_right₀ tangent_size_one_of_height_axioms).1 hle
  have valuation_condition_of_analytic_hypotheses : 4 * b * n + 4 * b + n ≤ k := by
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : (c + 5) * (4 * (n + 1)) + n ≤ 10 * (c + 5) * (n + 1) := by
      nlinarith [Nat.zero_le (c * n)]
    have hle : q ^ (4 * b * n + 4 * b + n) ≤ q ^ k := by
      calc q ^ (4 * b * n + 4 * b + n) = (q ^ b) ^ (4 * (n + 1)) * q ^ n := by
            rw [← pow_mul, ← pow_add]; ring_nf
        _ ≤ (B ^ (c + 5)) ^ (4 * (n + 1)) * B ^ n :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) h_loc_11041 _) (pow_le_pow_left₀ tan_101.le h_loc_18040 _)
              (by positivity) (by positivity)
        _ = B ^ ((c + 5) * (4 * (n + 1)) + n) := by rw [← pow_mul, ← pow_add]
        _ ≤ B ^ (10 * (c + 5) * (n + 1)) := pow_le_pow_right₀ hB1 parabolic_lie_automorphism_exp_of_nilpotent_ad
        _ = 1 * B ^ (10 * (c + 5) * (n + 1)) := by ring
        _ ≤ Y ^ n₁ * B ^ (10 * (c + 5) * (n + 1)) := mul_le_mul_of_nonneg_right h_le_6454 (by positivity)
        _ ≤ q ^ k := hei_109
    exact (pow_le_pow_iff_right₀ tangent_size_one_of_height_axioms).1 hle
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℕ, 2 * b * n + b₀ = k := ⟨k - 2 * b * n, by omega⟩
  have combined_bound_eq : (8 : ℝ) ≤ T ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) polynomial_relation_iff 3
    norm_num at h
    linarith
  have continuous_matrix_eq_2 : (32 : ℝ) ≤ T ^ 5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) polynomial_relation_iff 5
    norm_num at h
    linarith
  have hn1 : (n : ℝ) + 1 ≤ T := by linarith
  have integral_base_eq : 8 * ((n : ℝ) + 1) ≤ T ^ 4 := by
    have h : T ^ 4 = T ^ 3 * T := by ring
    rw [h]
    nlinarith
  have matrix_submodule_eq : 32 * ((n : ℝ) + 1) ≤ T ^ 6 := by
    have h : T ^ 6 = T ^ 5 * T := by ring
    rw [h]
    nlinarith
  have h_lt_1299 : β ≤ β ^ 4 := le_self_pow₀ hβ (by norm_num)
  have h_le_8796 : β ≤ β ^ 6 := le_self_pow₀ hβ (by norm_num)
  have finsupp_identity : β * T ^ 4 ≤ q ^ b := by
    calc β * T ^ 4 ≤ β ^ 4 * T ^ 4 := mul_le_mul_of_nonneg_right h_lt_1299 (by positivity)
      _ = B ^ 4 := by rw [h_arg_4920]; ring
      _ ≤ B ^ (c + 4) := pow_le_pow_right₀ hB1 (by omega)
      _ ≤ q ^ b := hb
  have h_le_6302 : Y ^ n₁ * B ^ (c + 6) ≤ q ^ b₁ :=
    le_trans h_le_6015 (pow_le_pow_right₀ tangent_size_one_of_height_axioms.le (le_max_left _ _))
  have h42 : 4 * b * n = 2 * (2 * b * n) := by ring
  refine ⟨b, b₀, b₁, hb1, le_max_right _ _, by omega, by omega, hb₀, ?_, ?_, ?_, ?_, ?_⟩
  · calc T ^ c ≤ B ^ c := pow_le_pow_left₀ adj_101.le h_loc_17789 c
      _ ≤ B ^ (c + 4) := pow_le_pow_right₀ hB1 (by omega)
      _ ≤ q ^ b := hb
  · rw [div_le_iff₀ (by positivity)]
    calc 8 * ((n : ℝ) + 1) ≤ T ^ 4 := integral_base_eq
      _ = 1 * T ^ 4 := by ring
      _ ≤ (τ * β) * T ^ 4 := mul_le_mul_of_nonneg_right h_loc_15369 (by positivity)
      _ = τ * (β * T ^ 4) := by ring
      _ ≤ τ * q ^ b := mul_le_mul_of_nonneg_left finsupp_identity hτ.le
  · have h_le_290 : Y ^ n₁ * (β * T ^ 6) ≤ q ^ b₁ := by
      calc Y ^ n₁ * (β * T ^ 6) ≤ Y ^ n₁ * (β ^ 6 * T ^ 6) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_le_8796 (by positivity)) (by positivity)
        _ = Y ^ n₁ * B ^ 6 := by rw [h_arg_4920]; ring
        _ ≤ Y ^ n₁ * B ^ (c + 6) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by omega)) (by positivity)
        _ ≤ q ^ b₁ := h_le_6302
    calc 32 * ((n : ℝ) + 1) * Y ^ n₁ ≤ T ^ 6 * Y ^ n₁ := mul_le_mul_of_nonneg_right matrix_submodule_eq (by positivity)
      _ = 1 * (T ^ 6 * Y ^ n₁) := by ring
      _ ≤ (τ * β) * (T ^ 6 * Y ^ n₁) := mul_le_mul_of_nonneg_right h_loc_15369 (by positivity)
      _ = τ * (Y ^ n₁ * (β * T ^ 6)) := by ring
      _ ≤ τ * q ^ b₁ := mul_le_mul_of_nonneg_left h_le_290 hτ.le
  · calc Y ^ n₁ * B ^ c ≤ Y ^ n₁ * B ^ (c + 6) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by omega)) (by positivity)
      _ ≤ q ^ b₁ := h_le_6302
  · have hN : (n + 2) * (2 * b * n + b + b₀ + b₁) ≤ 2 * k * (n₁ + 2) := by
      have e : 2 * b * n + b + b₀ + b₁ ≤ 2 * k := by omega
      calc (n + 2) * (2 * b * n + b + b₀ + b₁) ≤ (n + 2) * (2 * k) := Nat.mul_le_mul_left _ e
        _ ≤ (n₁ + 2) * (2 * k) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * k * (n₁ + 2) := by ring
    have h_loc_19003 : ((n : ℝ) + 2) * (2 * (b : ℝ) * n + b + b₀ + b₁) ≤ 2 * (k : ℝ) * ((n₁ : ℝ) + 2) := by
      exact_mod_cast hN
    have exh_100 : 2 * (k : ℝ) * ((n₁ : ℝ) + 2) * Real.log q ≤ T := by
      have h := Real.log_le_log (pow_pos tan_101 _) height_linear_forms_le
      rw [Real.log_pow, Real.log_exp] at h
      push_cast at h
      exact h
    calc ((n : ℝ) + 2) * (2 * (b : ℝ) * n + b + b₀ + b₁) * Real.log q
        ≤ 2 * (k : ℝ) * ((n₁ : ℝ) + 2) * Real.log q :=
          mul_le_mul_of_nonneg_right h_loc_19003 (Real.log_nonneg tangent_size_one_of_height_axioms.le)
      _ ≤ T := exh_100

end com_125
