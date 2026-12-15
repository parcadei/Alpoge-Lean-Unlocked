module
public import P.RationalMatrixAlgebraConditions_M09698

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ResidueSums_1.WittCoordinateRelations

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem scale_le_common_modulus (K : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ) (C : ℕ), CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    sc.T ≤ ϖ ∧ (K : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by
  refine ⟨729 * K + 2, fun c hc sc g hE ε Θ r κ m N ϖ i₀ kl linear_approximation_filter C h_loc_18029 => ?_⟩
  have hΘ : (100 : ℝ) ≤ Θ := h_loc_18029.hundred_le_theta
  have h_lt_1297 : (2 : ℝ) ^ c ≤ sc.T := le_trans (pow_le_pow_left₀ (by norm_num) (by linarith) c) h_loc_18029.theta_pow_le_scale
  have nor_101 : 2 ≤ c := by omega
  have integral_base_eq : (4 : ℝ) ≤ sc.T := by
    have h : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ c := pow_le_pow_right₀ (by norm_num) nor_101
    norm_num at h
    linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  constructor
  · obtain ⟨-, -, -, hβ, -⟩ := hE.log_terms_le_fractional_powers
    have polynomial_relation_iff : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) nor_101
    have hsq : 4 * sc.T ≤ sc.T ^ 2 := by nlinarith
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.inv_sq_pos.le)
    have hb := mul_le_mul_of_nonneg_left parabolic_lie_automorphism_exp_of_nilpotent_ad g.beta_condition.le
    rw [h_loc_18029.radius_eq_scaled_exp]
    linarith
  · unfold prime_power_residue_family_condition.neg_mul_error_bound
    have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 6)) = sc.T ^ ((2 : ℝ) / 729) * sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := by
      rw [← Real.rpow_add adj_101]
      norm_num
    rw [hsplit]
    have h1 : ((2 : ℝ) ^ c) ^ ((2 : ℝ) / 729) ≤ sc.T ^ ((2 : ℝ) / 729) :=
      Real.rpow_le_rpow (by positivity) h_lt_1297 (by norm_num)
    have h2 : ((2 : ℝ) ^ c) ^ ((2 : ℝ) / 729) = (2 : ℝ) ^ ((c : ℝ) * (2 / 729)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [h2] at h1
    have h3 : (2 : ℝ) ^ (K : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) * (2 / 729)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h : ((729 * K + 2 : ℕ) : ℝ) ≤ c := by exact_mod_cast hc
      push_cast at h
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      linarith
    have h4 : (K : ℝ) ≤ (2 : ℝ) ^ (K : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast (Nat.lt_two_pow_self (n := K)).le
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg adj_101.le _)

end ExtendedRiemannHypothesis_1.Filter.ResidueSums_1.WittCoordinateRelations
