module
public import P.EvalSumElimEqAlgebraMapMul_M19241

@[expose] public section

noncomputable section
namespace com_125.prime_power_residue_family_condition

theorem weighted_lower_bound_le_one {t lam : ℝ} (ht : 0 < t) (core_of_structural_hypotheses : t ≤ lam) (μ : ℝ) : local_exponent_sum_sub_correction t lam μ ≤ 1 := by
  unfold local_exponent_sum_sub_correction
  have hl : 0 < lam := ht.trans_le core_of_structural_hypotheses
  rcases le_or_gt 0 μ with hμ | hμ
  · have h1 : min 1 (μ / t) ≤ 1 := min_le_left _ _
    have h2 : 0 ≤ 2 * μ / lam := by positivity
    linarith
  · have h1 : min 1 (μ / t) ≤ μ / t := min_le_right _ _
    have hinv : 1 / lam ≤ 1 / t := one_div_le_one_div_of_le ht core_of_structural_hypotheses
    have hm : μ * (1 / t) ≤ μ * (1 / lam) := mul_le_mul_of_nonpos_left hinv hμ.le
    have e1 : μ / t = μ * (1 / t) := by ring
    have e2 : 2 * μ / lam = 2 * (μ * (1 / lam)) := by ring
    linarith

private theorem one_sub_div_le_log_sub_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 1 - a / b ≤ Real.log b - Real.log a := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne', inv_div] at h
  exact h

private theorem positive_part_sub_le_log_ratio {t lam μ μ' : ℝ} (ht : 0 < t) (hl : 0 < lam) (hμ : 0 < μ) (hle : μ ≤ μ') :
    max (local_exponent_sum_sub_correction t lam μ') 0 - max (local_exponent_sum_sub_correction t lam μ) 0 ≤ 2 * (Real.log μ' - Real.log μ) := by
  have hμ' : 0 < μ' := hμ.trans_le hle
  have hL : 0 ≤ Real.log μ' - Real.log μ := sub_nonneg.2 (Real.log_le_log hμ hle)
  have stable_subspace_of_commuting_span : min 1 (μ' / t) - min 1 (μ / t) ≤ Real.log μ' - Real.log μ := by
    rcases le_or_gt t μ with htμ | htμ
    · have h1 : min 1 (μ / t) = 1 := min_eq_left ((one_le_div ht).2 htμ)
      have h2 : min 1 (μ' / t) ≤ 1 := min_le_left _ _
      linarith
    · have hμt : min 1 (μ / t) = μ / t := min_eq_right ((div_le_one ht).2 htμ.le)
      set b := min t μ' with hb
      have analytic_polynomial_condition_of_special_linear : 0 < b := lt_min ht hμ'
      have hbt : b ≤ t := min_le_left _ _
      have h_le_966 : b ≤ μ' := min_le_right _ _
      have h_loc_15469 : μ ≤ b := le_min htμ.le hle
      have hbe : min 1 (μ' / t) = b / t := by
        rcases le_total t μ' with h | h
        · rw [min_eq_left ((one_le_div ht).2 h), hb, min_eq_left h, div_self ht.ne']
        · rw [min_eq_right ((div_le_one ht).2 h), hb, min_eq_right h]
      rw [hbe, hμt]
      have shifted_commutator_sandwich_eq_zero : b / t - μ / t ≤ 1 - μ / b := by
        rw [← sub_div, one_sub_div analytic_polynomial_condition_of_special_linear.ne']
        exact div_le_div_of_nonneg_left (sub_nonneg.2 h_loc_15469) analytic_polynomial_condition_of_special_linear hbt
      have mul_106 := one_sub_div_le_log_sub_log hμ analytic_polynomial_condition_of_special_linear
      have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : Real.log b ≤ Real.log μ' := Real.log_le_log analytic_polynomial_condition_of_special_linear h_le_966
      linarith
  have hg : local_exponent_sum_sub_correction t lam μ' - local_exponent_sum_sub_correction t lam μ ≤ 2 * (min 1 (μ' / t) - min 1 (μ / t)) - 2 * (μ' - μ) / lam := by
    unfold local_exponent_sum_sub_correction; ring_nf; linarith
  have hm := max_sub_max_le_max (local_exponent_sum_sub_correction t lam μ') 0 (local_exponent_sum_sub_correction t lam μ) 0
  rw [sub_zero] at hm
  have hq : 0 ≤ 2 * (μ' - μ) / lam := div_nonneg (by linarith) hl.le
  have h1 : local_exponent_sum_sub_correction t lam μ' - local_exponent_sum_sub_correction t lam μ ≤ 2 * (Real.log μ' - Real.log μ) := by linarith
  exact hm.trans (max_le h1 (by linarith))

private theorem weighted_lower_bound_sub_le {t lam μ μ' : ℝ} (ht : 0 < t) (hl : 0 < lam) (hμ : 0 < μ) (hle : μ ≤ μ') :
    max (local_exponent_sum_sub_correction t lam μ) 0 - max (local_exponent_sum_sub_correction t lam μ') 0 ≤ 2 * (Real.log μ' - Real.log μ) := by
  have hμ' : 0 < μ' := hμ.trans_le hle
  have hL : 0 ≤ Real.log μ' - Real.log μ := sub_nonneg.2 (Real.log_le_log hμ hle)
  rcases le_or_gt (local_exponent_sum_sub_correction t lam μ) 0 with hg | hg
  · rw [max_eq_right hg]
    have : 0 ≤ max (local_exponent_sum_sub_correction t lam μ') 0 := le_max_right _ _
    linarith
  rw [max_eq_left hg.le]
  have h_monic_17 : min 1 (μ / t) ≤ min 1 (μ' / t) := min_le_min_left _ (div_le_div_of_nonneg_right hle ht.le)
  have hdiff : local_exponent_sum_sub_correction t lam μ - local_exponent_sum_sub_correction t lam μ' ≤ 2 * (μ' - μ) / lam := by
    have e : 2 * (μ' - μ) / lam = 2 * μ' / lam - 2 * μ / lam := by ring
    unfold local_exponent_sum_sub_correction
    linarith
  have htop : local_exponent_sum_sub_correction t lam μ ≤ 1 - 2 * μ / lam := by
    unfold local_exponent_sum_sub_correction
    have : min 1 (μ / t) ≤ 1 := min_le_left _ _
    linarith
  have h_le_8669 : local_exponent_sum_sub_correction t lam μ' ≤ max (local_exponent_sum_sub_correction t lam μ') 0 := le_max_left _ _
  have h_lt_948 : 0 ≤ max (local_exponent_sum_sub_correction t lam μ') 0 := le_max_right _ _
  rcases le_or_gt μ' lam with h_arg_5238 | h_arg_5238
  · have shifted_commutator_sandwich_eq_zero : (μ' - μ) / lam ≤ 1 - μ / μ' := by
      rw [one_sub_div hμ'.ne']
      exact div_le_div_of_nonneg_left (by linarith) hμ' h_arg_5238
    have mul_106 := one_sub_div_le_log_sub_log hμ hμ'
    have e : 2 * (μ' - μ) / lam = 2 * ((μ' - μ) / lam) := by ring
    linarith
  · have mul_106 := one_sub_div_le_log_sub_log hμ hl
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : Real.log lam ≤ Real.log μ' := Real.log_le_log hl h_arg_5238.le
    have e : 2 * μ / lam = 2 * (μ / lam) := by ring
    have hs : 0 ≤ μ / lam := div_nonneg hμ.le hl.le
    linarith

theorem positive_part_log_lipschitz {t lam : ℝ} (ht : 0 < t) (core_of_structural_hypotheses : t ≤ lam) {μ μ' : ℝ} (hμ : 0 < μ) (hμ' : 0 < μ') :
    |max (local_exponent_sum_sub_correction t lam μ) 0 - max (local_exponent_sum_sub_correction t lam μ') 0| ≤ 2 * |Real.log μ - Real.log μ'| := by
  have hl : 0 < lam := ht.trans_le core_of_structural_hypotheses
  wlog hle : μ ≤ μ' generalizing μ μ'
  · rw [abs_sub_comm, abs_sub_comm (Real.log μ)]
    exact this hμ' hμ (not_le.1 hle).le
  have hL : Real.log μ ≤ Real.log μ' := Real.log_le_log hμ hle
  rw [abs_sub_comm (Real.log μ), abs_of_nonneg (sub_nonneg.2 hL), abs_le]
  constructor
  · have := positive_part_sub_le_log_ratio ht hl hμ hle
    linarith
  · exact weighted_lower_bound_sub_le ht hl hμ hle

end com_125.prime_power_residue_family_condition
