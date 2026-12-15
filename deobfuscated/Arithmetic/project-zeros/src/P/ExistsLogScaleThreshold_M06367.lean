module

public import P.PrimeEndpointReduction_M30025
public import P.LogParameterErrorBound_M53832
public import P.ExpParameterBound_M64488

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound

open ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound.RealLogEstimates

set_option maxHeartbeats 800000 in
theorem exists_log_scale_threshold (C : ℝ) (tot_100 cN : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ {T Θ h η ϖ J o ε hle_112 R D z ℓ Hn def_101 A h_arg_1149 : ℝ} {t : ℝ≥0} {k M m a : ℕ},
    100 ≤ Real.log T → Real.log T ≤ Θ → Θ ^ c ≤ T → T ^ c ≤ h → T ^ c ≤ (t : ℝ) → (t : ℝ) ≤ h →
    16 * h ≤ k * (t : ℝ) → 3 ≤ k → (k : ℝ) ≤ T ^ (1 / 1000 : ℝ) →
    T ^ (-(1 / 2 : ℝ)) ≤ η → η ≤ Θ ^ (-(c : ℝ)) →
    4 ≤ J → J ≤ T → 0 ≤ ϖ → ϖ ^ 2 = 10 * Real.log J / J → (k : ℝ) * Θ ^ c * ϖ ≤ 1 →
    0 ≤ o → o ≤ T ^ (-(1 / 2 : ℝ)) → 0 ≤ hle_112 → hle_112 ≤ T⁻¹ → 0 ≤ ε → ε ≤ 1 →
    1 ≤ M → (M : ℝ) * z ≤ T ^ (1 / 1000 : ℝ) → 1 ≤ z → z ≤ Θ → (m : ℝ) ≤ Θ →
    0 ≤ R → R / Real.sqrt M ≤ Θ → 1 ≤ ℓ → ℓ ≤ Θ → 1 ≤ Hn → Real.log (2 * Hn) ≤ Θ →
    0 ≤ def_101 → def_101 ≤ 1 → 1 / 2 ≤ A → A ≤ 1 → 0 ≤ h_arg_1149 → 1 ≤ a → a ≤ 2 →
    ∃ b R₀ : ℕ, 1 ≤ b ∧ b ∣ R₀ ∧
      (t : ℝ) * (R + 100 * Real.sqrt (M * z) * ℓ + 5) ≤ R₀ ∧
      (R₀ : ℝ) ≤ (t : ℝ) * (R + 200 * Real.sqrt (M * z) * ℓ + 6) ∧
      R₀ / (t : ℝ) + o + 3 * hle_112 + 5 / t + 300 * Real.sqrt (M * z) * ℓ ≤ R + 600 * Real.sqrt (M * z) * ℓ ∧
      ∀ (h_loc_14320 monodromy_comparison_condition η' S S' h_arg_13099 : ℝ),
        h_loc_14320 ≤ k * t * (D + h_arg_13099) →
        monodromy_comparison_condition ≤ (k * ((t : ℝ) * (Real.sqrt S + (ε + 2 * ϖ + def_101) * Real.sqrt M)) - η') * η' +
          (k * ((t : ℝ) * (Real.sqrt S + (ε + 2 * ϖ + def_101) * Real.sqrt M)) - η') ^ 2 / (2 * k) →
        0 ≤ η' →
        k * t * (Real.sqrt S' - (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt def_101)) * Real.sqrt M) ≤ η' →
        3 / 4 * Real.sqrt S ≤ Real.sqrt S' → Real.sqrt S' ≤ Real.sqrt S → S ≤ m * M →
        k * t * (S - S') / 2 ≤ A * h * h_arg_1149 + 2 * h * η * M →
        (h_loc_14320 + Real.log a * monodromy_comparison_condition +
                 12 * R₀ * k ^ 2 * Real.log (2 * ⌈Hn⌉₊) *
                   (2 * ((t : ℝ) * (o + 3 * hle_112) + 4 + t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M +
                     Real.sqrt (prime_measure_error tot_100 Θ M ⌊T ^ (1 / 100 : ℝ)⌋₊ h ϖ t T) / ⌊T ^ (1 / 100 : ℝ)⌋₊) + b) +
                 4 * R₀ * k ^ 2 * Real.log (2 * ⌈Hn⌉₊) * prime_measure_error tot_100 Θ M ⌊T ^ (1 / 100 : ℝ)⌋₊ h ϖ t T /
                   ((⌊T ^ (1 / 100 : ℝ)⌋₊ : ℝ) * b) +
                 C * k * (2 * R₀ : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
                 C * k ^ 2 * (2 * R₀ : ℕ) * Real.log (2 * a * ⌈Hn⌉₊ * k * (2 * R₀ : ℕ))) / (k * t) ≤
          D + h_arg_13099 + A * h * h_arg_1149 * Real.log a +
            M * Θ ^ c * (k * t * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt def_101) + t + Real.sqrt (k * (k * t) * h * ϖ) +
              (k * t + h) * T ^ (-(1 / 300 : ℝ))) := by
  obtain ⟨ideal_variable_locus, h_loc_10562⟩ : ∃ n : ℕ, |C| ≤ n := ⟨⌈|C|⌉₊, Nat.le_ceil _⟩
  refine ⟨3000 * (tot_100 + cN + ideal_variable_locus + 20), fun c hc => ?_⟩
  intro T Θ h η ϖ J o ε hle_112 R D z ℓ Hn def_101 A h_arg_1149 t k M m a h_loc_3903 hΘ h_loc_18456 h_loc_2794 h_loc_10696 h_loc_3150 hhk prime_measure_eq_4 h_mem_1543 h_le_3447 h_loc_13417
    differential_compatibility_5 admissible_polynomial_condition_1 h_ne_zero_1094 h_arg_6470 h_arg_12878 h_le_1001 ho prime_bound_le hδ hε0 congruent_one_pow hM1 h_loc_5860 coordinate_height_bound_one h_arg_13508 h_loc_10017 hlo_118 h_loc_6413 h_le_7570 h_arg_139 h_loc_5617 h_arg_11523 h_le_571 h_arg_5391
    hA1 hA2 h_ne_zero_249 harnack_imaginary_part polynomial_differentiation
  have h_le_8713 : (tot_100 + cN + ideal_variable_locus + 20) * 3000 ≤ c := (Nat.mul_comm _ _).trans_le hc
  have hc1 : tot_100 + cN + ideal_variable_locus + 20 ≤ c := le_trans (Nat.le_mul_of_pos_right _ (by norm_num)) h_le_8713
  clear hc
  have h_loc_7234 : (100 : ℝ) ≤ Θ := le_trans h_loc_3903 hΘ
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_3767 : (0 : ℝ) < Θ := by linarith
  have adj_101 : 0 < T := lt_of_lt_of_le (pow_pos h_le_3767 c) h_loc_18456
  have h_loc_3568 : ∀ j : ℕ, j ≤ c → Θ ^ j ≤ Θ ^ c := fun j hj => pow_le_pow_right₀ h_le_5806 hj
  have h_loc_15676 : ∀ j : ℕ, j + 4 ≤ c → 10 ^ 8 * Θ ^ j ≤ Θ ^ c := by
    intro j hj
    have e1 : (10 : ℝ) ^ 8 ≤ Θ ^ 4 := by
      calc (10 : ℝ) ^ 8 = 100 ^ 4 := by norm_num
        _ ≤ Θ ^ 4 := pow_le_pow_left₀ (by norm_num) h_loc_7234 4
    calc (10 : ℝ) ^ 8 * Θ ^ j ≤ Θ ^ 4 * Θ ^ j := mul_le_mul_of_nonneg_right e1 (pow_nonneg h_le_3767.le _)
      _ = Θ ^ (j + 4) := by ring
      _ ≤ Θ ^ c := h_loc_3568 _ hj
  set u := T ^ (1 / 3000 : ℝ) with h_arg_6372
  have hu0 : 0 < u := Real.rpow_pos_of_pos adj_101 _
  have h_loc_23147 : ∀ n : ℕ, u ^ n = T ^ ((n : ℝ) / 3000) := by
    intro n
    rw [h_arg_6372, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    congr 1
    ring
  have h_loc_23 : T = u ^ 3000 := by rw [h_loc_23147]; norm_num
  have h_loc_21473 : T ^ (1 / 1000 : ℝ) = u ^ 3 := by rw [h_loc_23147]; norm_num
  have h_loc_18083 : T ^ (1 / 100 : ℝ) = u ^ 30 := by rw [h_loc_23147]; norm_num
  have h_lt_15 : T ^ (-(1 / 300 : ℝ)) = (u ^ 10)⁻¹ := by rw [Real.rpow_neg adj_101.le, h_loc_23147]; norm_num
  have h2 : T ^ (-(1 / 2 : ℝ)) = (u ^ 1500)⁻¹ := by rw [Real.rpow_neg adj_101.le, h_loc_23147]; norm_num
  have h_le_5124 : Θ ^ (tot_100 + cN + ideal_variable_locus + 20) ≤ u := by
    have e1 : (Θ ^ (tot_100 + cN + ideal_variable_locus + 20)) ^ 3000 ≤ u ^ 3000 := by
      calc (Θ ^ (tot_100 + cN + ideal_variable_locus + 20)) ^ 3000 = Θ ^ ((tot_100 + cN + ideal_variable_locus + 20) * 3000) := (pow_mul Θ _ 3000).symm
        _ ≤ Θ ^ c := h_loc_3568 _ h_le_8713
        _ ≤ T := h_loc_18456
        _ = u ^ 3000 := h_loc_23
    exact (pow_le_pow_iff_left₀ (pow_nonneg h_le_3767.le _) hu0.le (by norm_num)).1 e1
  clear h_le_8713
  have h_le_4845 : Θ ≤ u := le_trans (le_self_pow₀ h_le_5806 (by omega)) h_le_5124
  have h_le_7587 : (100 : ℝ) ≤ u := le_trans h_loc_7234 h_le_4845
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have pol_110 : (1 : ℝ) ≤ T := by rw [h_loc_23]; exact one_le_pow₀ hu1
  have h_le_3212 : (4 : ℝ) ≤ u ^ 30 := le_trans (by norm_num) (le_trans h_le_7587 (le_self_pow₀ hu1 (by norm_num)))
  have exc_101 : (0 : ℝ) < t := lt_of_lt_of_le (pow_pos adj_101 c) h_loc_10696
  have h_le_6897 : T ≤ (t : ℝ) := le_trans (by simpa using pow_le_pow_right₀ pol_110 (by omega : 1 ≤ c)) h_loc_10696
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hku : (k : ℝ) ≤ u ^ 3 := by rw [← h_loc_21473]; exact h_mem_1543
  have h_loc_21332 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have h_loc_8730 : (M : ℝ) ≤ u ^ 3 := by
    rw [← h_loc_21473]; exact le_trans (le_mul_of_one_le_right (by positivity) coordinate_height_bound_one) h_loc_5860
  have h_le_4340 : u ^ 3 ≤ T := by rw [h_loc_23]; exact pow_le_pow_right₀ hu1 (by norm_num)
  have prime_condition_of_integral_matrix : (k : ℝ) ≤ t := le_trans (le_trans hku h_le_4340) h_le_6897
  have log_height_linear_family : 0 ≤ h := le_trans exc_101.le h_loc_3150
  set s := Real.sqrt (t : ℝ) with h_arg_4937
  have polynomial_criterion_of_level_bounds : (t : ℝ) = s ^ 2 := (Real.sq_sqrt (NNReal.coe_nonneg t)).symm
  have hs : u ^ 3000 ≤ s := by
    rw [h_arg_4937, ← h_loc_23]
    calc T = Real.sqrt (T ^ 2) := (Real.sqrt_sq adj_101.le).symm
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt (le_trans (pow_le_pow_right₀ pol_110 (by omega)) h_loc_10696)
  set valuation_specialization_of_integral_generator := ⌊T ^ (1 / 100 : ℝ)⌋₊ with hkp
  have h_le_5747 : (valuation_specialization_of_integral_generator : ℝ) ≤ u ^ 30 := by rw [hkp, h_loc_18083]; exact Nat.floor_le (by positivity)
  have h_lt_826 : u ^ 30 / 4 ≤ (valuation_specialization_of_integral_generator : ℝ) := by
    have e := Nat.lt_floor_add_one (u ^ 30)
    rw [hkp, h_loc_18083]
    linarith
  have h_loc_13346 : (0 : ℝ) < valuation_specialization_of_integral_generator := lt_of_lt_of_le (by positivity) h_lt_826
  have h_loc_10602 : (1 : ℝ) ≤ valuation_specialization_of_integral_generator := by linarith
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ Θ ^ tot_100 := one_le_pow₀ h_le_5806
  have h_loc_10071 : Θ ^ tot_100 ≤ u := le_trans (pow_le_pow_right₀ h_le_5806 (by omega)) h_le_5124
  have h_le_1220 : Θ ^ tot_100 * k * ϖ ≤ 1 := by
    calc Θ ^ tot_100 * k * ϖ ≤ Θ ^ c * k * ϖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h_loc_3568 _ (by omega)) (Nat.cast_nonneg _)) h_ne_zero_1094
      _ = k * Θ ^ c * ϖ := by ring
      _ ≤ 1 := h_arg_12878
  have h32 : (t : ℝ) ^ ((3 : ℝ) / 2) = s ^ 3 := by
    rw [h_arg_4937, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (NNReal.coe_nonneg t)]
    norm_num
  set err := prime_measure_error tot_100 Θ M valuation_specialization_of_integral_generator h ϖ t T with h_arg_9373
  have hlo_101 : err = Θ ^ tot_100 * M * (valuation_specialization_of_integral_generator * h * t * ϖ + h ^ 2 + M * valuation_specialization_of_integral_generator ^ 2 * s ^ 3 + valuation_specialization_of_integral_generator ^ 2 * t ^ 2 / T) := by
    rw [h_arg_9373, prime_measure_error, h32]
  have h_loc_20242 : 0 ≤ err := by
    rw [hlo_101]
    apply mul_nonneg (mul_nonneg (pow_nonneg h_le_3767.le _) (Nat.cast_nonneg _))
    have a1 : 0 ≤ (valuation_specialization_of_integral_generator : ℝ) * h * t * ϖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg valuation_specialization_of_integral_generator) log_height_linear_family) exc_101.le) h_ne_zero_1094
    have a3 : 0 ≤ (M : ℝ) * valuation_specialization_of_integral_generator ^ 2 * s ^ 3 := mul_nonneg (by positivity) (pow_nonneg (Real.sqrt_nonneg _) 3)
    have le_one_sub_inv_mul : 0 ≤ (valuation_specialization_of_integral_generator : ℝ) ^ 2 * t ^ 2 / T := div_nonneg (by positivity) adj_101.le
    have a2 := sq_nonneg h
    linarith
  set w := Real.sqrt (err / valuation_specialization_of_integral_generator) with h_arg_482
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  obtain ⟨polynomial_condition_6, polynomial_compatibility_6⟩ := power_scale_comparison (q := Θ ^ tot_100) (u := u) (M := (M : ℝ)) (k := (k : ℝ)) (k' := (valuation_specialization_of_integral_generator : ℝ))
    (T := T) (h := h) (ϖ := ϖ) (t := (t : ℝ)) (s := s) (pow_nonneg h_le_3767.le _) h_loc_10071 h_le_1220 h_ne_zero_1094 h_le_7587 h_loc_21332 h_loc_8730
    val_151 hku h_lt_826 h_le_5747 h_loc_23 log_height_linear_family hhk polynomial_criterion_of_level_bounds hs
  rw [← hlo_101, ← h_arg_482] at polynomial_condition_6 polynomial_compatibility_6
  set b : ℕ := max 1 ⌈w⌉₊ with h_arg_11181
  have hb1 : 1 ≤ b := le_max_left _ _
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hne_101 : (b : ℝ) ≠ 0 := analytic_polynomial_condition_of_special_linear.ne'
  have h_mem_1178 : (b : ℝ) ≤ w + 1 := by
    rw [h_arg_11181, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one hw0).le
  have hbw : w ≤ b := by
    have e : (⌈w⌉₊ : ℝ) ≤ b := by exact_mod_cast (le_max_right 1 ⌈w⌉₊ : ⌈w⌉₊ ≤ b)
    exact le_trans (Nat.le_ceil w) e
  have h_loc_15991 := Real.sqrt_nonneg (M : ℝ)
  have h_le_7330 : Real.sqrt M ≤ Real.sqrt (M * z) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right (Nat.cast_nonneg _) coordinate_height_bound_one)
  have h_loc_18622 : (1 : ℝ) ≤ Real.sqrt (M * z) := by
    have e := Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le h_loc_21332 coordinate_height_bound_one)
    rwa [Real.sqrt_one] at e
  have h_loc_9174 : (1 : ℝ) ≤ Real.sqrt (M * z) * ℓ := one_le_mul_of_one_le_of_one_le h_loc_18622 h_le_7570
  have h_le_1505 : Real.sqrt M ≤ 100 * Real.sqrt (M * z) * ℓ := by
    have := mul_le_mul_of_nonneg_left h_le_7570 (Real.sqrt_nonneg ((M : ℝ) * z))
    linarith
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ t := le_trans pol_110 h_le_6897
  have hbt : (b : ℝ) ≤ t * (100 * Real.sqrt (M * z) * ℓ + 1) := by
    have e := mul_le_mul_of_nonneg_left h_le_1505 exc_101.le
    linarith
  set F := (t : ℝ) * (R + 100 * Real.sqrt (M * z) * ℓ + 5) with h_arg_6082
  have hF0 : 0 ≤ F := by
    have := Real.sqrt_nonneg ((M : ℝ) * z)
    have : 0 ≤ R + 100 * Real.sqrt (M * z) * ℓ + 5 := by linarith only [hlo_118, h_loc_9174]
    exact mul_nonneg exc_101.le this
  set R₀ : ℕ := b * ⌈F / b⌉₊ with h_arg_2871
  have h_loc_10823 : (R₀ : ℝ) = b * ⌈F / b⌉₊ := by rw [h_arg_2871, Nat.cast_mul]
  have hne_107 : F ≤ R₀ := by
    rw [h_loc_10823]
    calc F = b * (F / b) := by field_simp
      _ ≤ b * ⌈F / b⌉₊ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) analytic_polynomial_condition_of_special_linear.le
  have h_loc_21359 : (R₀ : ℝ) ≤ F + b := by
    rw [h_loc_10823]
    have e := Nat.ceil_lt_add_one (div_nonneg hF0 analytic_polynomial_condition_of_special_linear.le)
    calc (b : ℝ) * ⌈F / b⌉₊ ≤ b * (F / b + 1) := mul_le_mul_of_nonneg_left e.le analytic_polynomial_condition_of_special_linear.le
      _ = F + b := by field_simp
  have h_loc_24268 : (R₀ : ℝ) ≤ t * (R + 200 * Real.sqrt (M * z) * ℓ + 6) := by
    have : F + t * (100 * Real.sqrt (M * z) * ℓ + 1) = t * (R + 200 * Real.sqrt (M * z) * ℓ + 6) := by
      rw [h_arg_6082]; ring
    linarith
  refine ⟨b, R₀, hb1, ⟨_, rfl⟩, hne_107, h_loc_24268, ?_, ?_⟩
  · have h_loc_7742 : (R₀ : ℝ) / t ≤ R + 200 * Real.sqrt (M * z) * ℓ + 6 := by
      rw [div_le_iff₀ exc_101]; linarith
    have h_le_1058 : o ≤ 1 := by
      have : T ^ (-(1 / 2 : ℝ)) ≤ 1 := by rw [h2]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
      linarith
    have hδ1 : hle_112 ≤ 1 := le_trans hδ (inv_le_one_of_one_le₀ pol_110)
    have h_loc_2061 : 5 / (t : ℝ) ≤ 1 := by
      rw [div_le_one exc_101]
      have : (100 : ℝ) ≤ T := le_trans h_le_7587 (by rw [h_loc_23]; exact le_self_pow₀ hu1 (by norm_num))
      linarith
    linarith
  · intro h_loc_14320 monodromy_comparison_condition η' S S' h_arg_13099 h_loc_15195 h_subset_119 complex_coordinates hei_109 neg_three_quarters_lt_im hle h_loc_22687 h_loc_3952
    have h_loc_11054 : (0 : ℝ) < k * t := mul_pos (by linarith) exc_101
    rw [div_le_iff₀ h_loc_11054]
    have h_le_7373 : 1 ≤ k := by omega
    have h_loc_19816 : ϖ ≤ 1 := by
      have e1 : (1 : ℝ) ≤ k * Θ ^ c := one_le_mul_of_one_le_of_one_le val_151 (one_le_pow₀ h_le_5806)
      have e2 := mul_le_mul_of_nonneg_right e1 h_ne_zero_1094
      linarith
    have h_lt_154 : 0 < η := lt_of_lt_of_le (by rw [h2]; exact inv_pos.2 (pow_pos hu0 _)) h_le_3447
    have h_le_1632 : η ≤ 1 := le_trans h_loc_13417 (Real.rpow_le_one_of_one_le_of_nonpos h_le_5806 (by simp))
    have h_le_3927 : (1 : ℝ) ≤ a := by exact_mod_cast harnack_imaginary_part
    have h_loc_25168 : (a : ℝ) ≤ 2 := by exact_mod_cast polynomial_differentiation
    have h_loc_11469 := log_parameter_error_bound (c := c) (a := (a : ℝ)) h_le_7373 exc_101 log_height_linear_family hhk h_ne_zero_1094 h_loc_19816 hε0 congruent_one_pow h_le_571 h_arg_5391 h_lt_154 h_le_1632 h_le_5806
      (h_loc_15676 (cN + 1) (by omega)) h_loc_21332 h_loc_10017 hA1 h_ne_zero_249 h_le_3927 h_loc_25168 complex_coordinates hei_109 h_subset_119 neg_three_quarters_lt_im hle h_loc_22687 h_loc_3952
    have h_loc_1738 : (⌈Hn⌉₊ : ℝ) < Hn + 1 := Nat.ceil_lt_add_one (by linarith)
    have h_loc_11594 : Hn ≤ (⌈Hn⌉₊ : ℝ) := Nat.le_ceil Hn
    have h_loc_11313 : (0 : ℝ) < 2 * ⌈Hn⌉₊ := by linarith
    have h_lt_325 : 0 ≤ Real.log (2 * ⌈Hn⌉₊) := Real.log_nonneg (by linarith)
    have h_loc_5194 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hL : Real.log (2 * ⌈Hn⌉₊) ≤ 2 * Θ := by
      have e1 : Real.log (2 * ⌈Hn⌉₊) ≤ Real.log (2 * (2 * Hn)) := Real.log_le_log h_loc_11313 (by linarith)
      rw [Real.log_mul (x := 2) (y := 2 * Hn) (by norm_num) (ne_of_gt (by linarith))] at e1
      linarith
    have first_period_eq : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have h_loc_3530 : Real.sqrt (M : ℝ) ≤ M := sqrt_le_self_of_one_le h_loc_21332
    have h_loc_5105 : R ≤ Θ * Real.sqrt M := by
      have h_mem_1607 : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 (by linarith)
      have := (div_le_iff₀ h_mem_1607).1 h_loc_6413
      linarith
    have log_height_le_of_size_bound : Real.sqrt z ≤ Θ := le_trans (sqrt_le_self_of_one_le coordinate_height_bound_one) h_arg_13508
    have h_le_8588 : Real.sqrt (M * z) * ℓ ≤ Θ ^ 2 * Real.sqrt M := by
      rw [Real.sqrt_mul first_period_eq]
      have := mul_le_mul (mul_le_mul_of_nonneg_left log_height_le_of_size_bound h_loc_15991) h_arg_139 (by linarith) (mul_nonneg h_loc_15991 h_le_3767.le)
      have e : Real.sqrt (M : ℝ) * Θ * Θ = Θ ^ 2 * Real.sqrt M := by ring
      linarith
    have hρ : (R₀ : ℝ) ≤ 207 * Θ ^ 2 * Real.sqrt M * t := by
      have h_loc_16632 : (1 : ℝ) ≤ Real.sqrt M := by
        have e := Real.sqrt_le_sqrt h_loc_21332
        rwa [Real.sqrt_one] at e
      have h_le_1350 : (1 : ℝ) ≤ Θ ^ 2 := one_le_pow₀ h_le_5806
      have i0 : Θ * Real.sqrt M ≤ Θ ^ 2 * Real.sqrt M :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_5806 (by norm_num)) h_loc_15991
      have ist_101 : (1 : ℝ) ≤ Θ ^ 2 * Real.sqrt M := one_le_mul_of_one_le_of_one_le h_le_1350 h_loc_16632
      have ite_101 : R + 200 * Real.sqrt (M * z) * ℓ + 6 ≤ 207 * Θ ^ 2 * Real.sqrt M := by linarith
      have := mul_le_mul_of_nonneg_left ite_101 exc_101.le
      linarith
    have hτ : (R₀ : ℝ) * k ^ 2 * Real.log (2 * ⌈Hn⌉₊) ≤ 414 * Θ ^ 3 * Real.sqrt M * k ^ 2 * t := by
      have ist_101 := mul_le_mul hρ hL h_lt_325 (by positivity)
      have ite_101 := mul_le_mul_of_nonneg_left ist_101 (sq_nonneg (k : ℝ))
      have e : (k : ℝ) ^ 2 * (207 * Θ ^ 2 * Real.sqrt M * t * (2 * Θ)) =
          414 * Θ ^ 3 * Real.sqrt M * k ^ 2 * t := by ring
      linarith
    have h_mem_1528 : 0 ≤ (t : ℝ) * (o + 3 * hle_112) + 4 + t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M := by
      have := mul_nonneg exc_101.le (by linarith : 0 ≤ o + 3 * hle_112)
      have h_le_6587 : 0 ≤ 20 / T := div_nonneg (by norm_num) adj_101.le
      have := mul_nonneg (mul_nonneg exc_101.le (by linarith : 0 ≤ ε + 9 * ϖ + 20 / T)) h_loc_15991
      linarith
    have he₁ : Real.sqrt err / valuation_specialization_of_integral_generator ≤ w := by
      rw [h_arg_482, Real.sqrt_div h_loc_20242]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.2 h_loc_13346) (sqrt_le_self_of_one_le h_loc_10602)
    have he₂ : err / (valuation_specialization_of_integral_generator * b) ≤ w := by
      have e1 : err / (valuation_specialization_of_integral_generator * b) = w ^ 2 / b := by
        rw [h_arg_482, Real.sq_sqrt (div_nonneg h_loc_20242 h_loc_13346.le), div_div]
      rw [e1, div_le_iff₀ analytic_polynomial_condition_of_special_linear]
      have := mul_le_mul_of_nonneg_left hbw hw0
      linarith
    have hV0 : 0 ≤ T ^ (-(1 / 300 : ℝ)) := by rw [h_lt_15]; exact inv_nonneg.2 (pow_nonneg hu0.le _)
    have h_le_1850 : ∀ n : ℕ, 10 ≤ n → (u ^ n)⁻¹ ≤ T ^ (-(1 / 300 : ℝ)) := fun n hn => by
      rw [h_lt_15]; exact inv_anti₀ (pow_pos hu0 10) (pow_le_pow_right₀ hu1 hn)
    have h_loc_8341 : o + 3 * hle_112 ≤ 4 * T ^ (-(1 / 300 : ℝ)) := by
      have ist_101 : o ≤ T ^ (-(1 / 300 : ℝ)) := le_trans (by rw [← h2]; exact ho) (h_le_1850 1500 (by norm_num))
      have ite_101 : hle_112 ≤ T ^ (-(1 / 300 : ℝ)) := le_trans (by rw [← h_loc_23]; exact hδ) (h_le_1850 3000 (by norm_num))
      linarith
    have h_lt_1271 : 20 / T ≤ 20 * T ^ (-(1 / 300 : ℝ)) := by
      have e : T⁻¹ ≤ T ^ (-(1 / 300 : ℝ)) := by
        calc T⁻¹ = (u ^ 3000)⁻¹ := by rw [← h_loc_23]
          _ ≤ _ := h_le_1850 3000 (by norm_num)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left e (by norm_num)
    have h_le_4286 : ϖ ≤ Real.sqrt ϖ := le_sqrt_of_le_one h_ne_zero_1094 h_loc_19816
    have h_loc_23530 : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg h_lt_154.le _
    have hso := Real.sqrt_nonneg def_101
    have h_loc_1940 : 0 ≤ ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt def_101 := by
      have := Real.sqrt_nonneg ϖ
      linarith
    have h_le_1118 : ε + 9 * ϖ ≤ 9 * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt def_101) := by linarith
    have h_loc_16922 : Real.sqrt (k * (k * t) * h * ϖ) = k * Real.sqrt (t * h * ϖ) := by
      rw [show (k : ℝ) * (k * t) * h * ϖ = k ^ 2 * (t * h * ϖ) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (Nat.cast_nonneg _)]
    have h_loc_2697 : ((k : ℝ) * t + h) / u ^ 10 = (k * t + h) * T ^ (-(1 / 300 : ℝ)) := by
      rw [h_lt_15, div_eq_mul_inv]
    have h_le_2414 : (k : ℝ) * Real.sqrt M * w ≤ Real.sqrt (Θ ^ tot_100) * M *
        (Real.sqrt (k * (k * t) * h * ϖ) + 2 * ((k * t + h) * T ^ (-(1 / 300 : ℝ)))) := by
      rw [h_loc_16922, ← h_loc_2697]
      exact polynomial_compatibility_6
    have h_loc_3705 := log_weight_scale_bound h_le_7373 exc_101 log_height_linear_family h_loc_21332 h_le_5806 prime_condition_of_integral_matrix hw0 hV0 h_le_1001 prime_bound_le h_loc_8341 h_lt_1271 h_le_1118 h_loc_1940 h_le_2414
    have h_le_5376 : 0 ≤ ((k : ℝ) * t + h) * T ^ (-(1 / 300 : ℝ)) :=
      mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) exc_101.le) log_height_linear_family) hV0
    have h_loc_19450 := auxiliary_radius_error_bound (c := c) h_le_7373 exc_101 h_le_3767 first_period_eq (Nat.cast_nonneg R₀) h_lt_325 h_mem_1528 hw0 he₁ he₂ h_mem_1178 hτ h_loc_3705 h_loc_1940
      (Real.sqrt_nonneg _) h_le_5376 (h_loc_15676 (tot_100 + 3) (by omega))
    have h_le_5179 : C ≤ Θ ^ ideal_variable_locus := by
      have e1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) ideal_variable_locus
      rw [show (1 : ℝ) + (Θ - 1) = Θ by ring] at e1
      have e2 : (0 : ℝ) ≤ ideal_variable_locus := Nat.cast_nonneg ideal_variable_locus
      have spe_100 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Θ - 1 by linarith) e2
      linarith [le_abs_self C]
    have dimension_eq : (1 : ℝ) ≤ F := by
      rw [h_arg_6082]
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ R + 100 * Real.sqrt (M * z) * ℓ + 5 by linarith) exc_101.le
      linarith
    have hs1 : (1 : ℝ) ≤ s := le_trans (one_le_pow₀ hu1) hs
    have galois_compatibility_of_surjective_hom : (k : ℝ) ≤ s := le_trans (le_trans hku (pow_le_pow_right₀ hu1 (by norm_num))) hs
    have h_loc_15566 : (k : ℝ) * (2 * (207 * Θ ^ 2 * Real.sqrt M)) ≤ t := by
      have a1 : Θ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ h_le_3767.le h_le_4845 2
      have a2 : Real.sqrt M ≤ u ^ 3 := le_trans h_loc_3530 h_loc_8730
      have a3 : (414 : ℝ) ≤ u ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_le_7587 2)
      have le_one_sub_inv_mul : u ^ 10 ≤ T := by rw [h_loc_23]; exact pow_le_pow_right₀ hu1 (by norm_num)
      have hu2 : (0 : ℝ) ≤ u ^ 2 := sq_nonneg u
      have hu3 : (0 : ℝ) ≤ u ^ 3 := pow_nonneg hu0.le 3
      calc (k : ℝ) * (2 * (207 * Θ ^ 2 * Real.sqrt M)) = 414 * (k * Θ ^ 2 * Real.sqrt M) := by ring
        _ ≤ u ^ 2 * (u ^ 3 * u ^ 2 * u ^ 3) :=
          mul_le_mul a3 (mul_le_mul (mul_le_mul hku a1 (sq_nonneg _) hu3) a2 h_loc_15991
            (mul_nonneg hu3 hu2)) (by positivity) hu2
        _ = u ^ 10 := by ring
        _ ≤ T := le_one_sub_inv_mul
        _ ≤ t := h_le_6897
    obtain ⟨period_coordinates_2, exponential_coordinates⟩ := exp_parameter_bound (c := c) (C := C) (a := (a : ℝ)) (H := (⌈Hn⌉₊ : ℝ)) h_le_7373 exc_101 polynomial_criterion_of_level_bounds hs1 galois_compatibility_of_surjective_hom
      h_loc_7234 h_loc_21332 h_le_5179 (h_loc_15676 (ideal_variable_locus + 3) (by omega)) (h_loc_15676 (ideal_variable_locus + 5) (by omega)) (le_trans hku h_le_4340) hΘ hρ
      (le_trans dimension_eq hne_107) h_le_3927 h_loc_25168 (by linarith) hL h_loc_15566
    have h_loc_3341 : ((2 * R₀ : ℕ) : ℝ) = 2 * R₀ := by rw [Nat.cast_mul, Nat.cast_ofNat]
    rw [h_loc_3341]
    have h_loc_21351 : (D + h_arg_13099 + A * h * h_arg_1149 * Real.log a + M * Θ ^ c * (k * t * (ε + Real.sqrt ϖ +
        η ^ (1 / 4 : ℝ) + Real.sqrt def_101) + t + Real.sqrt (k * (k * t) * h * ϖ) +
        (k * t + h) * T ^ (-(1 / 300 : ℝ)))) * (k * t) =
        k * t * (D + h_arg_13099) + k * t * (A * h * h_arg_1149 * Real.log a) +
          k * t * (M * Θ ^ c * (k * t * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt def_101))) / 2 +
          k * t * (Θ ^ c * (M * (k * t * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt def_101) / 2 + t / 2 +
            Real.sqrt (k * (k * t) * h * ϖ) + (k * t + h) * T ^ (-(1 / 300 : ℝ))))) +
          k * t * (M * Θ ^ c * t) / 4 + k * t * (M * Θ ^ c * t) / 4 := by ring
    rw [h_loc_21351]
    linarith only [h_loc_15195, h_loc_11469, h_loc_19450, period_coordinates_2, exponential_coordinates]

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound
