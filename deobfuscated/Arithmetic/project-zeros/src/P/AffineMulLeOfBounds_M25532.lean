module

public import Mathlib

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteResidueWeights.RealLogarithm_4

private theorem affine_mul_le_of_bounds {x E e A B s C : ℝ} (hx : 0 ≤ x) (hE : 0 ≤ E) (hA : A ≤ s * B)
    (hB : 0 ≤ B) (hs : 0 ≤ s) (h_le_329 : s * E ≤ e) (hC : 2 * s ≤ C) :
    (2 * x + E) * A ≤ (C * x + e) * B := by
  calc (2 * x + E) * A ≤ (2 * x + E) * (s * B) := mul_le_mul_of_nonneg_left hA (by positivity)
    _ = (2 * s * x + s * E) * B := by ring
    _ ≤ (C * x + e) * B :=
        mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_right hC hx]) hB

private theorem combined_scale_error_bound_1 {T Θ N C : ℝ} {M : ℕ} (pol_110 : 1 ≤ T) (hΘ : 100 ≤ Θ) (hN1 : 1 ≤ N)
    (hM : (M : ℝ) ≤ Θ) (h_le_2366 : Real.log T ≤ Θ) (hC : 15 ≤ C) :
    2 * (Θ ^ 5 * Real.sqrt N) + (2 * Θ) ^ 11 * Real.sqrt ((M : ℝ) * N) * Real.log T + 1 / T ≤
      Θ ^ C * N := by
  have adj_101 : 0 < T := by linarith
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_3767 : (0 : ℝ) ≤ Θ := by linarith
  have lie_103 : (0 : ℝ) ≤ N := by linarith
  have hsN : Real.sqrt N ≤ N := by
    calc Real.sqrt N ≤ Real.sqrt (N ^ 2) := Real.sqrt_le_sqrt (le_self_pow₀ hN1 (by norm_num))
      _ = N := Real.sqrt_sq lie_103
  have h_le_8189 : 0 ≤ Θ * N := mul_nonneg h_le_3767 lie_103
  have h_le_7624 : 1 ≤ Θ * N := by
    have h := mul_le_mul h_le_5806 hN1 zero_le_one h_le_3767
    linarith
  have h_loc_13760 : Real.sqrt ((M : ℝ) * N) ≤ Θ * N := by
    calc Real.sqrt ((M : ℝ) * N) ≤ Real.sqrt ((Θ * N) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_right hM lie_103,
            mul_le_mul_of_nonneg_left h_le_7624 h_le_8189])
      _ = Θ * N := Real.sqrt_sq h_le_8189
  have h_le_5037 : 0 ≤ Real.log T := Real.log_nonneg pol_110
  have h_loc_3384 : 1 / T ≤ N := by
    rw [div_le_iff₀ adj_101]
    have h := mul_le_mul hN1 pol_110 zero_le_one lie_103
    linarith
  have h_loc_987 : (0 : ℝ) ≤ (2 * Θ) ^ 11 := pow_nonneg (by linarith) 11
  have ha := mul_le_mul_of_nonneg_left hsN (pow_nonneg h_le_3767 5)
  have hb : (2 * Θ) ^ 11 * Real.sqrt ((M : ℝ) * N) * Real.log T ≤ (2 * Θ) ^ 11 * (Θ * N) * Θ :=
    mul_le_mul (mul_le_mul_of_nonneg_left h_loc_13760 h_loc_987) h_le_2366 h_le_5037 (mul_nonneg h_loc_987 h_le_8189)
  have h_le_3928 : Θ ^ 15 ≤ Θ ^ C := by
    have h := Real.rpow_le_rpow_of_exponent_le h_le_5806 hC
    rwa [show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  have closed_pair_orbit_bound : Θ ^ 5 ≤ Θ ^ 13 := pow_le_pow_right₀ h_le_5806 (by norm_num)
  have p0 : 1 ≤ Θ ^ 13 := one_le_pow₀ h_le_5806
  have p2 : 10000 ≤ Θ ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 2
    norm_num at h
    linarith
  have hPN : 0 ≤ Θ ^ 13 * N := mul_nonneg (zero_le_one.trans p0) lie_103
  have key : 2 * (Θ ^ 5 * N) + (2 * Θ) ^ 11 * (Θ * N) * Θ + N ≤ Θ ^ 15 * N := by
    have e1 : (2 * Θ) ^ 11 * (Θ * N) * Θ = 2048 * (Θ ^ 13 * N) := by ring
    have e2 : Θ ^ 15 * N = Θ ^ 2 * (Θ ^ 13 * N) := by ring
    rw [e1, e2]
    linarith [mul_le_mul_of_nonneg_right closed_pair_orbit_bound lie_103, mul_le_mul_of_nonneg_right p0 lie_103,
      mul_le_mul_of_nonneg_right p2 hPN]
  calc _ ≤ 2 * (Θ ^ 5 * N) + (2 * Θ) ^ 11 * (Θ * N) * Θ + N := by linarith
    _ ≤ Θ ^ 15 * N := key
    _ ≤ Θ ^ C * N := mul_le_mul_of_nonneg_right h_le_3928 lie_103

private theorem theta_power_mul_rpow_le {T Θ : ℝ} {c : ℕ} (hc : 20000 ≤ c) (pol_110 : 1 ≤ T) (hΘ : 100 ≤ Θ)
    (theta_pow_le_scale_1 : Θ ^ c ≤ T) : (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) := by
  have adj_101 : 0 < T := by linarith
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_3767 : (0 : ℝ) ≤ Θ := by linarith
  have hu : Θ ^ 20 ≤ T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 20) ^ 1000 ≤ (T ^ (1 / 1000 : ℝ)) ^ 1000 := by
      rw [← pow_mul, ← Real.rpow_natCast (T ^ (1 / 1000 : ℝ)), ← Real.rpow_mul adj_101.le]
      have h3 : (1 / 1000 : ℝ) * ((1000 : ℕ) : ℝ) = 1 := by norm_num
      rw [h3, Real.rpow_one]
      exact (pow_le_pow_right₀ h_le_5806 (by omega)).trans theta_pow_le_scale_1
    exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg adj_101.le _) h1
  have h2 : (2 * Θ) ^ 10 ≤ Θ ^ 20 := by
    have h_loc_5346 : 2 * Θ ≤ Θ ^ 2 := by
      have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ Θ) h_le_3767
      linarith
    calc (2 * Θ) ^ 10 ≤ (Θ ^ 2) ^ 10 := pow_le_pow_left₀ (by linarith) h_loc_5346 10
      _ = Θ ^ 20 := by rw [← pow_mul]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (1 / 1000 : ℝ) + -(1 / 4 : ℝ) ≤ -((1 / 3 : ℝ) ^ 6) := by norm_num
  calc (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ)) ≤ T ^ (1 / 1000 : ℝ) * T ^ (-(1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right (h2.trans hu) (Real.rpow_nonneg adj_101.le _)
    _ = T ^ ((1 / 1000 : ℝ) + -(1 / 4 : ℝ)) := (Real.rpow_add adj_101 _ _).symm
    _ ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) := Real.rpow_le_rpow_of_exponent_le pol_110 parabolic_lie_automorphism_exp_of_nilpotent_ad

private theorem sqrt_mul_rpow_le {T is_admissible_complex_vector : ℝ} {c : ℕ} (hT : (100 : ℝ) ^ c ≤ T)
    (h_le_8713 : 1000 * Real.sqrt is_admissible_complex_vector ≤ c) :
    3 * Real.sqrt is_admissible_complex_vector * T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) := by
  have pol_110 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have adj_101 : 0 < T := by linarith
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h_le_8448 : 6 * Real.log 2 ≤ Real.log 100 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 6) (by norm_num : (2 : ℝ) ^ 6 ≤ 100)
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have h_loc_4601 : (c : ℝ) * Real.log 100 ≤ Real.log T := by
    have h := Real.log_le_log (by positivity) hT
    rwa [Real.log_pow] at h
  have hw : 3 * Real.sqrt is_admissible_complex_vector ≤ T ^ (26 / 19683 : ℝ) := by
    rw [Real.rpow_def_of_pos adj_101]
    have h := Real.add_one_le_exp (Real.log T * (26 / 19683))
    linarith [mul_le_mul_of_nonneg_left h_le_8448 hc0,
      mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hc0]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : -((1 / 3 : ℝ) ^ 9) = -((1 / 3 : ℝ) ^ 6) + 26 / 19683 := by norm_num
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, Real.rpow_add adj_101, mul_comm (T ^ (-((1 / 3 : ℝ) ^ 6)))]
  exact mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg adj_101.le _)

theorem large_scale_dimension_estimate {T Θ N ε δ C is_admissible_complex_vector : ℝ} {M M₁ c : ℕ} (hc : 20000 ≤ c) (hT : (100 : ℝ) ^ c ≤ T)
    (hΘ : 100 ≤ Θ) (theta_pow_le_scale_1 : Θ ^ c ≤ T) (hN1 : 1 ≤ N) (hM : (M : ℝ) ≤ Θ) (hM₁ : 1 ≤ (M₁ : ℝ))
    (hKc : 0 < is_admissible_complex_vector) (h_loc_7959 : (M : ℝ) ≤ is_admissible_complex_vector * M₁) (h_le_2366 : Real.log T ≤ Θ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hC : 15 ≤ C) (hCK : 2 * Real.sqrt is_admissible_complex_vector ≤ C) (h_le_8713 : 1000 * Real.sqrt is_admissible_complex_vector ≤ c) :
    2 * (Θ ^ 5 * Real.sqrt N) + (2 * Θ) ^ 11 * Real.sqrt ((M : ℝ) * N) * Real.log T + 1 / T ≤ Θ ^ C * N ∧
    ((2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) + (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ))) *
        Real.sqrt ((M : ℝ) * N) ≤ (C * ε + T ^ (-((1 / 3 : ℝ) ^ 9))) * Real.sqrt ((M₁ : ℝ) * N) ∧
    (2 * δ + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * Real.sqrt ((M : ℝ) * N) ≤
        (C * δ + T ^ (-((1 / 3 : ℝ) ^ 9))) * Real.sqrt ((M₁ : ℝ) * N) := by
  have pol_110 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have adj_101 : 0 < T := by linarith
  have lie_103 : (0 : ℝ) ≤ N := by linarith
  have hsK : 0 ≤ Real.sqrt is_admissible_complex_vector := Real.sqrt_nonneg is_admissible_complex_vector
  have hB0 : 0 ≤ Real.sqrt ((M₁ : ℝ) * N) := Real.sqrt_nonneg _
  have hA : Real.sqrt ((M : ℝ) * N) ≤ Real.sqrt is_admissible_complex_vector * Real.sqrt ((M₁ : ℝ) * N) := by
    rw [← Real.sqrt_mul hKc.le]
    apply Real.sqrt_le_sqrt
    linarith [mul_le_mul_of_nonneg_right h_loc_7959 lie_103]
  have h_le_82 : 0 ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_nonneg adj_101.le _
  have h_loc_3348 : 0 ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) := Real.rpow_nonneg adj_101.le _
  have h_loc_23358 : T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) :=
    Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_loc_24386 : 0 ≤ (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ)) :=
    mul_nonneg (pow_nonneg (by linarith) 10) (Real.rpow_nonneg adj_101.le _)
  have hX := theta_power_mul_rpow_le hc pol_110 hΘ theta_pow_le_scale_1
  have h_le_5332 := sqrt_mul_rpow_le hT h_le_8713
  refine ⟨combined_scale_error_bound_1 pol_110 hΘ hN1 hM h_le_2366 hC, ?_, ?_⟩
  · have hE : Real.sqrt is_admissible_complex_vector * (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6)) +
        (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ))) ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) := by
      have h := mul_le_mul_of_nonneg_left (show T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6)) +
        (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ)) ≤ 3 * T ^ (-((1 / 3 : ℝ) ^ 6)) by linarith) hsK
      linarith
    calc _ = (2 * ε + (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6)) +
          (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ)))) * Real.sqrt ((M : ℝ) * N) := by ring
      _ ≤ _ := affine_mul_le_of_bounds hε (by linarith) hA hB0 hsK hE hCK
  · have hE : Real.sqrt is_admissible_complex_vector * (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) ≤
        T ^ (-((1 / 3 : ℝ) ^ 9)) := by
      have h := mul_le_mul_of_nonneg_left (show T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))
        ≤ 3 * T ^ (-((1 / 3 : ℝ) ^ 6)) by linarith) hsK
      linarith
    calc _ = (2 * δ + (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6)))) *
          Real.sqrt ((M : ℝ) * N) := by ring
      _ ≤ _ := affine_mul_le_of_bounds hδ (by linarith) hA hB0 hsK hE hCK

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteResidueWeights.RealLogarithm_4
