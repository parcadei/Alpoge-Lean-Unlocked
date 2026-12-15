module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.ExistsBoundedProjectiveScaling_M83858

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

theorem scaled_dimension_lower_bound (ε : ℝ) (κ m : ℕ) (hε : 0 < ε) (h_le_2125 : ε ≤ 1 / 10) (hκ : κ = ⌈ε⁻¹ ^ 2⌉₊) (hm : 1 ≤ m) :
    25 ≤ 5 * κ * (rational_matrix_point_condition m : ℝ) * ε / 2 := by
  have hκ' : ε⁻¹ ^ 2 ≤ (κ : ℝ) := hκ ▸ Nat.le_ceil _
  have hN : (1 : ℝ) ≤ (rational_matrix_point_condition m : ℝ) := by
    have h : 1 ≤ rational_matrix_point_condition m := by
      unfold rational_matrix_point_condition
      exact Nat.choose_pos (by omega)
    exact_mod_cast h
  have mul_vec_mem_kernel : 0 < ε⁻¹ := inv_pos.mpr hε
  have h1 : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  have hinv : 10 ≤ ε⁻¹ := by nlinarith
  have h_le_6994 : 10 ≤ (κ : ℝ) * ε := by
    have h2 : ε⁻¹ ^ 2 * ε = ε⁻¹ := by
      rw [pow_two, mul_assoc, inv_mul_cancel₀ hε.ne', mul_one]
    have h3 : ε⁻¹ ^ 2 * ε ≤ (κ : ℝ) * ε := mul_le_mul_of_nonneg_right hκ' hε.le
    linarith
  have h4 : 10 * 1 ≤ ((κ : ℝ) * ε) * (rational_matrix_point_condition m : ℝ) :=
    mul_le_mul h_le_6994 hN (by norm_num) (by linarith)
  have h5 : 5 * (κ : ℝ) * (rational_matrix_point_condition m : ℝ) * ε / 2 = 5 / 2 * (((κ : ℝ) * ε) * (rational_matrix_point_condition m : ℝ)) := by ring
  rw [h5]
  linarith

theorem scaled_negative_error_le_one (a b : ℕ) : ∃ c : ℕ, ∀ (sc : RationalUltrascale) (Θ : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T →
    prime_power_residue_family_condition.neg_mul_error_bound sc 5 * (1 + Θ ^ a + 2 * Θ ^ b) ≤ 1 := by
  refine ⟨243 * (a + b + 2), fun sc Θ hΘ hT => ?_⟩
  have adj_101 : 0 < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_le_3767 : 0 < Θ := by linarith
  have h_le_5806 : 1 ≤ Θ := by linarith
  have hX : 1 + Θ ^ a + 2 * Θ ^ b ≤ Θ ^ (a + b + 2) := by
    have ha : Θ ^ a ≤ Θ ^ (a + b) := pow_le_pow_right₀ h_le_5806 (by omega)
    have hb : Θ ^ b ≤ Θ ^ (a + b) := pow_le_pow_right₀ h_le_5806 (by omega)
    have h1 : 1 ≤ Θ ^ (a + b) := one_le_pow₀ h_le_5806
    have hsq : (4 : ℝ) ≤ Θ ^ 2 := by nlinarith
    have h2 : Θ ^ (a + b + 2) = Θ ^ (a + b) * Θ ^ 2 := pow_add _ _ _
    have h3 : Θ ^ (a + b) * 4 ≤ Θ ^ (a + b) * Θ ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by linarith)
    linarith
  have scaled_root_bound : Θ ^ (a + b + 2) ≤ sc.T ^ ((1 : ℝ) / 243) := by
    have h : Θ ^ (a + b + 2) = (Θ ^ (243 * (a + b + 2))) ^ ((1 : ℝ) / 243) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h_le_3767.le]
      congr 1
      push_cast
      ring
    rw [h]
    exact Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have hpos : 0 < sc.T ^ ((1 : ℝ) / 243) := Real.rpow_pos_of_pos adj_101 _
  have hlo_101 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 = (sc.T ^ ((1 : ℝ) / 243))⁻¹ := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [show ((1 : ℝ) / 3) ^ 5 = 1 / 243 by norm_num, Real.rpow_neg adj_101.le]
  rw [hlo_101, inv_mul_le_iff₀ hpos, mul_one]
  linarith

end ExtendedRiemannHypothesis_1.Filter
