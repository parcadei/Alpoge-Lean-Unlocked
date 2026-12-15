module

public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.MidpointApproximationComparison_M84415

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

private theorem profile_comparison_smul_left (n : ℕ) (c : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    profile_comparison n (c • a) b = c * profile_comparison n a b := by
  unfold profile_comparison
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem profile_comparison_smul_right (n : ℕ) (c : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    profile_comparison n a (c • b) = c * profile_comparison n a b := by
  unfold profile_comparison
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem invariant_pair_midpoint_estimate (c : ℝ≥0) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : modular_divisibility_data_condition_1 sc)
    (h_arg_127 : w.InvariantPairApproximation sc Q a) (h_arg_6756 : w.InvariantPairApproximation sc Q (c • a))
    (h_arg_285 : w.InvariantPairApproximation sc Q ((1 / 2 : ℝ≥0) • (a + c • a))) {h_arg_13010 : ResidueCellEstimate w sc q ((1 / 2 : ℝ≥0) • (a + c • a))}
    (h_loc_3135 : ResidueMomentBounds h_arg_13010) {h_arg_12272 : ResidueCellEstimate w sc q a} {h_arg_6642 : ResidueCellEstimate w sc q (c • a)}
    (ha : ResidueMomentBounds h_arg_12272) (hca : ResidueMomentBounds h_arg_6642) : SquareCornerBounds (Inv_100.smul c h_arg_12272.toInv_100) h_arg_6642.toInv_100 ((1 + c) * neg_mul_error_bound sc 2) := by
  intro X hX
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : 0 < sc.T := by linarith
  have hc : (0 : ℝ) ≤ c := c.2
  obtain ⟨u, h_arg_6372⟩ : ∃ u : ℝ, u = sc.T ^ (-(1 / 9 : ℝ)) := ⟨_, rfl⟩
  have hu0 : 0 < u := h_arg_6372 ▸ Real.rpow_pos_of_pos adj_101 _
  have hu1 : u ≤ 1 := h_arg_6372 ▸ Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num)
  have ten_101 : ∀ k : ℕ, u ^ k = sc.T ^ (-(1 / 9 : ℝ) * k) := fun k => by
    rw [h_arg_6372, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
  have h_le_6657 : 1 / sc.T = u ^ 9 := by
    rw [ten_101]
    norm_num [Real.rpow_neg_one]
  have he1 : neg_mul_error_bound sc 1 = u ^ 3 := by
    rw [ten_101, neg_mul_error_bound]
    norm_num
  have intertwine_transformed_operator : neg_mul_error_bound sc 2 = u := by
    rw [h_arg_6372, neg_mul_error_bound]
    norm_num
  have h_le_3094 : u ^ 9 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have h_le_2205 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have hna := abs_le.mp (ha.norm_sq_eq_step_sum X hX)
  have hnca := abs_le.mp (hca.norm_sq_eq_step_sum X hX)
  have hip := abs_le.mp (midpoint_approximation_comparison hQ h_loc_21966 hT h_arg_127 h_arg_6756 h_arg_285 h_loc_3135 ha hca hX)
  rw [profile_comparison_smul_left, profile_comparison_smul_right] at hnca
  rw [profile_comparison_smul_right] at hip
  rw [h_le_6657] at hna hnca
  rw [intertwine_transformed_operator] at hip
  set g := profile_comparison sc.n a a
  set A := isi_100 (h_arg_12272.Y X)
  set B := isi_100 (h_arg_6642.Y X)
  set P := matrix_family_bilinear_form (h_arg_12272.Y X) (h_arg_6642.Y X)
  have hd : dist ((Inv_100.smul c h_arg_12272.toInv_100).Y X) (h_arg_6642.toInv_100.Y X) ^ 2 = (c : ℝ) ^ 2 * A ^ 2 + B ^ 2 - 2 * c * P := by
    show dist (c • h_arg_12272.Y X) (h_arg_6642.Y X) ^ 2 = _
    rw [dist_sq_eq_symm_integral, gauss_valuation_smul, bilinear_form_smul_left]
    ring
  have h1 : (c : ℝ) ^ 2 * A ^ 2 ≤ (c : ℝ) ^ 2 * (g + u ^ 9) :=
    mul_le_mul_of_nonneg_left (by linarith [hna.2]) (sq_nonneg _)
  have h3 : 2 * c * ((c : ℝ) * g - u ^ 2 / 100) ≤ 2 * c * P :=
    mul_le_mul_of_nonneg_left (by linarith [hip.1]) (by positivity)
  have hsq : dist ((Inv_100.smul c h_arg_12272.toInv_100).Y X) (h_arg_6642.toInv_100.Y X) ^ 2 ≤ ((1 + c) * neg_mul_error_bound sc 2) ^ 2 := by
    rw [hd, intertwine_transformed_operator]
    have shifted_commutator_sandwich_eq_zero : ((c : ℝ) ^ 2 + 1) * u ^ 9 ≤ ((c : ℝ) ^ 2 + 1) * u ^ 2 :=
      mul_le_mul_of_nonneg_left h_le_3094 (by positivity)
    have mul_106 : (c : ℝ) * (u ^ 2 / 100) ≤ (c : ℝ) * u ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg u]) hc
    nlinarith [hnca.2]
  have hK : 0 ≤ (1 + (c : ℝ)) * neg_mul_error_bound sc 2 := by rw [intertwine_transformed_operator]; positivity
  exact (pow_le_pow_iff_left₀ dist_nonneg hK two_ne_zero).mp hsq

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition
