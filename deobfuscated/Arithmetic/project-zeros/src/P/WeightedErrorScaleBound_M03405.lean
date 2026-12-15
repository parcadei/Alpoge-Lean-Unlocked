module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.ResidueMeasureOfGalois_M86618

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.NonnegativeLogBounds_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.SignedPairingIdentities

open Classical

theorem weighted_error_scale_bound (differentiability_condition_6 differential_continuity_condition_35 : ℕ) (C₁ : ℝ) : ∃ C₀ : ℝ, ∃ c₀ : ℕ, ∀ C : ℝ, C₀ ≤ C → ∀ c : ℕ, c₀ ≤ c →
    ∀ (sc : RationalUltrascale) (Θ : ℝ) (r : ℕ) (ε₁ o M a : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T → 1 ≤ r → 0 < ε₁ → 0 ≤ o → 0 ≤ M →
    0 ≤ a → a ≤ 1 →
    a * ((differentiability_condition_6 : ℝ) * ((differential_continuity_condition_35 : ℝ) * (r : ℝ) ^ 3 * √ε₁ + prime_power_residue_family_condition.neg_mul_error_bound sc 5 + 0 + (C₁ * (r : ℝ) ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) +
        prime_power_residue_family_condition.neg_mul_error_bound sc 7) * √M) + 2 * 0 ≤ (C * (r : ℝ) ^ 3 * √ε₁ + C * (r : ℝ) ^ 2 * o + prime_power_residue_family_condition.neg_mul_error_bound sc 9) * √M := by
  refine ⟨(differentiability_condition_6 : ℝ) * differential_continuity_condition_35 + (differentiability_condition_6 : ℝ) * |C₁|, (3 * differentiability_condition_6 + 1) ^ 19683, ?_⟩
  intro C hC c hc sc Θ r ε₁ o M a hΘ hT hr hε ho hM ha0 harnack_imaginary_part
  have h_loc_1945 : (0 : ℝ) ≤ differentiability_condition_6 := Nat.cast_nonneg _
  have h_le_3236 : (0 : ℝ) ≤ differential_continuity_condition_35 := Nat.cast_nonneg _
  have analytic_geometry : 0 ≤ C := le_trans (by positivity) hC
  have h_loc_6340 : (((3 * differentiability_condition_6 + 1) ^ 19683 : ℕ) : ℝ) ≤ sc.T := by
    have h1 : (3 * differentiability_condition_6 + 1) ^ 19683 ≤ c := hc
    have h2 : c < 100 ^ c := by
      first
        | exact Nat.lt_pow_self (by norm_num)
        | exact Nat.lt_pow_self (by norm_num) c
    have h3 : (100 : ℝ) ^ c ≤ Θ ^ c := pow_le_pow_left₀ (by norm_num) hΘ c
    calc (((3 * differentiability_condition_6 + 1) ^ 19683 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast h1
      _ ≤ ((100 ^ c : ℕ) : ℝ) := by exact_mod_cast h2.le
      _ = (100 : ℝ) ^ c := by norm_cast
      _ ≤ Θ ^ c := h3
      _ ≤ sc.T := hT
  have pol_110 : 1 ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : 0 < sc.T := by linarith
  have hlo_101 : ∀ k : ℕ, prime_power_residue_family_condition.neg_mul_error_bound sc k = sc.T ^ (-((1 / 3 : ℝ) ^ k)) := fun k => rfl
  have hmono : ∀ x y : ℝ, x ≤ y → sc.T ^ x ≤ sc.T ^ y := fun x y h =>
    Real.rpow_le_rpow_of_exponent_le pol_110 h
  have integral_polynomial_hypothesis_of_aux_conditions : prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ sc.T ^ (-(1 / 2187 : ℝ)) := by
    rw [hlo_101]; exact hmono _ _ (by norm_num)
  have h_loc_14860 : prime_power_residue_family_condition.neg_mul_error_bound sc 7 ≤ sc.T ^ (-(1 / 2187 : ℝ)) := by
    rw [hlo_101]; exact hmono _ _ (by norm_num)
  have h_loc_7106 : sc.T ^ (-(9 / 10 : ℝ)) ≤ sc.T ^ (-(1 / 2187 : ℝ)) := hmono _ _ (by norm_num)
  have hs0 : 0 ≤ sc.T ^ (-(1 / 2187 : ℝ)) := Real.rpow_nonneg adj_101.le _
  have hy0 : 0 ≤ sc.T ^ ((8 : ℝ) / 19683) := Real.rpow_nonneg adj_101.le _
  have hy : (3 * (differentiability_condition_6 : ℝ) + 1) ≤ sc.T ^ ((8 : ℝ) / 19683) := by
    have ten_101 : (sc.T ^ ((8 : ℝ) / 19683)) ^ (19683 : ℕ) = sc.T ^ (8 : ℕ) := by
      rw [← Real.rpow_mul_natCast adj_101.le,
        show (8 : ℝ) / 19683 * ((19683 : ℕ) : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hle : (3 * (differentiability_condition_6 : ℝ) + 1) ^ (19683 : ℕ) ≤ (sc.T ^ ((8 : ℝ) / 19683)) ^ (19683 : ℕ) := by
      rw [ten_101]
      calc (3 * (differentiability_condition_6 : ℝ) + 1) ^ (19683 : ℕ) = (((3 * differentiability_condition_6 + 1) ^ 19683 : ℕ) : ℝ) := by norm_cast
        _ ≤ sc.T := h_loc_6340
        _ ≤ sc.T ^ (8 : ℕ) := le_self_pow₀ pol_110 (by norm_num)
    exact (pow_le_pow_iff_left₀ (by positivity) hy0 (by norm_num)).1 hle
  have h_le_6118 : prime_power_residue_family_condition.neg_mul_error_bound sc 9 = sc.T ^ ((8 : ℝ) / 19683) * sc.T ^ (-(1 / 2187 : ℝ)) := by
    rw [hlo_101, ← Real.rpow_add adj_101]
    congr 1
    norm_num
  have hE : (differentiability_condition_6 : ℝ) * (prime_power_residue_family_condition.neg_mul_error_bound sc 5 + sc.T ^ (-(9 / 10 : ℝ)) + prime_power_residue_family_condition.neg_mul_error_bound sc 7) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by
    calc (differentiability_condition_6 : ℝ) * (prime_power_residue_family_condition.neg_mul_error_bound sc 5 + sc.T ^ (-(9 / 10 : ℝ)) + prime_power_residue_family_condition.neg_mul_error_bound sc 7)
        ≤ (differentiability_condition_6 : ℝ) * (3 * sc.T ^ (-(1 / 2187 : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) h_loc_1945
      _ ≤ (3 * (differentiability_condition_6 : ℝ) + 1) * sc.T ^ (-(1 / 2187 : ℝ)) := by nlinarith
      _ ≤ sc.T ^ ((8 : ℝ) / 19683) * sc.T ^ (-(1 / 2187 : ℝ)) :=
          mul_le_mul_of_nonneg_right hy hs0
      _ = prime_power_residue_family_condition.neg_mul_error_bound sc 9 := h_le_6118.symm
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  have hA : (0 : ℝ) ≤ (r : ℝ) ^ 3 * √ε₁ := by positivity
  have hB : (0 : ℝ) ≤ (r : ℝ) ^ 2 * o := by positivity
  have h1 : (differentiability_condition_6 : ℝ) * differential_continuity_condition_35 * ((r : ℝ) ^ 3 * √ε₁) ≤ C * ((r : ℝ) ^ 3 * √ε₁) :=
    mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right (by positivity)) hC) hA
  have h2 : (differentiability_condition_6 : ℝ) * C₁ * ((r : ℝ) ^ 2 * o) ≤ C * ((r : ℝ) ^ 2 * o) := by
    have hc1 : (differentiability_condition_6 : ℝ) * C₁ ≤ C := by
      have : (differentiability_condition_6 : ℝ) * C₁ ≤ (differentiability_condition_6 : ℝ) * |C₁| := mul_le_mul_of_nonneg_left (le_abs_self _) h_loc_1945
      have : (0 : ℝ) ≤ (differentiability_condition_6 : ℝ) * differential_continuity_condition_35 := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right hc1 hB
  have h_loc_24087 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by rw [hlo_101]; exact Real.rpow_nonneg adj_101.le _
  have hY : (differentiability_condition_6 : ℝ) * ((differential_continuity_condition_35 : ℝ) * (r : ℝ) ^ 3 * √ε₁ + prime_power_residue_family_condition.neg_mul_error_bound sc 5 + 0 +
        (C₁ * (r : ℝ) ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) + prime_power_residue_family_condition.neg_mul_error_bound sc 7) ≤
      C * (r : ℝ) ^ 3 * √ε₁ + C * (r : ℝ) ^ 2 * o + prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by
    nlinarith [h1, h2, hE]
  have hR : 0 ≤ C * (r : ℝ) ^ 3 * √ε₁ + C * (r : ℝ) ^ 2 * o + prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by
    have : 0 ≤ C * ((r : ℝ) ^ 3 * √ε₁) := mul_nonneg analytic_geometry hA
    have : 0 ≤ C * ((r : ℝ) ^ 2 * o) := mul_nonneg analytic_geometry hB
    nlinarith
  have h_mem_1607 : 0 ≤ √M := Real.sqrt_nonneg _
  have h_le_1457 := mul_le_mul_of_nonneg_right hY h_mem_1607
  have h_loc_6413 : 0 ≤ (C * (r : ℝ) ^ 3 * √ε₁ + C * (r : ℝ) ^ 2 * o + prime_power_residue_family_condition.neg_mul_error_bound sc 9) * √M := mul_nonneg hR h_mem_1607
  rcases le_or_gt 0 ((differentiability_condition_6 : ℝ) * ((differential_continuity_condition_35 : ℝ) * (r : ℝ) ^ 3 * √ε₁ + prime_power_residue_family_condition.neg_mul_error_bound sc 5 + 0 +
        (C₁ * (r : ℝ) ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) + prime_power_residue_family_condition.neg_mul_error_bound sc 7) * √M) with h | h
  · have := mul_le_of_le_one_left h harnack_imaginary_part
    linarith
  · have := mul_nonpos_of_nonneg_of_nonpos ha0 h.le
    linarith

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.NonnegativeLogBounds_1
