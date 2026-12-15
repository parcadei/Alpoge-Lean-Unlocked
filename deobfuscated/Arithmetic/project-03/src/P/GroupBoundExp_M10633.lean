module
public import P.PrimeFamilyCompatibility_M64160
public import P.FiberEntropyFormula_M90936
public import P.WeightedSumProd_M79585
public import P.DedekindPrimeConditionHolds_M58859

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.ExplicitConstantsForm_1
open Finset Real

private lemma exp_log_two_le (ε : ℝ) (hε : 0 < ε) (congruent_one_pow : ε ≤ 1) :
    ε ^ 2 * Real.exp (-22 / ε) / 100 * (1 - Real.log (ε ^ 2 * Real.exp (-22 / ε) / 100)) +
        ε ^ 2 * Real.exp (-22 / ε) / 100 * Real.log 2 ≤ ε / 2 * Real.exp (-21 / ε) := by
  set κ : ℝ := ε ^ 2 * Real.exp (-22 / ε) / 100 with hκ
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 0 < Real.exp (-22 / ε) := Real.exp_pos _
  have h_lt_659 : 0 < κ := by positivity
  have h_le_6589 : Real.log κ = 2 * Real.log ε + -22 / ε - Real.log 100 := by
    rw [hκ, Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) parabolic_lie_automorphism_exp_of_nilpotent_ad.ne',
      Real.log_pow, Real.log_exp]
    push_cast
    ring
  have h_loc_9560 : 1 - ε⁻¹ ≤ Real.log ε := Real.one_sub_inv_le_log_of_pos hε
  have h_loc_18083 : Real.log 100 ≤ 7 * Real.log 2 := by
    have h7 : (7 : ℝ) * Real.log 2 = Real.log (2 ^ 7) := by
      rw [Real.log_pow]
      norm_num
    rw [h7]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h2 := Real.log_two_lt_d9
  have hinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 congruent_one_pow
  have hbound : 1 - Real.log κ + Real.log 2 ≤ 31 * ε⁻¹ := by
    rw [h_le_6589]
    have : (-22 : ℝ) / ε = -22 * ε⁻¹ := by ring
    rw [this]
    nlinarith
  have hmono : Real.exp (-22 / ε) ≤ Real.exp (-21 / ε) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by norm_num) hε.le)
  have heq : κ * (31 * ε⁻¹) = 31 / 100 * ε * Real.exp (-22 / ε) := by
    rw [hκ]
    field_simp
  calc κ * (1 - Real.log κ) + κ * Real.log 2 = κ * (1 - Real.log κ + Real.log 2) := by ring
    _ ≤ κ * (31 * ε⁻¹) := mul_le_mul_of_nonneg_left hbound h_lt_659.le
    _ = 31 / 100 * ε * Real.exp (-22 / ε) := heq
    _ ≤ ε / 2 * Real.exp (-21 / ε) := by nlinarith [Real.exp_pos (-21 / ε)]

theorem group_bound_exp (ε : ℝ) (hε : 0 < ε) (congruent_one_pow : ε ≤ 1) :
    real_parameter_pair_condition ε (ε ^ 2 * Real.exp (-22 / ε) / 100) := by
  have h_loc_5159 : joint_information_small_input_bound := finite_log_sum_bound_1 dedekind_field_condition_holds_3
  have h_loc_693 : joint_information_sqrt_error_bound := dedekind_prime_condition_holds_1 dedekind_field_condition_holds_3
  unfold real_parameter_pair_condition
  set κ : ℝ := ε ^ 2 * Real.exp (-22 / ε) / 100 with hκ
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 0 < Real.exp (-22 / ε) := Real.exp_pos _
  have h_le_5400 : Real.exp (-22 / ε) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 < 22 / ε := by positivity
    rw [neg_div]
    linarith)
  have h_lt_659 : 0 < κ := by positivity
  have h_le_4937 : κ ≤ ε ^ 2 / 100 := by
    rw [hκ]
    nlinarith [sq_nonneg ε]
  have h_le_1043 : κ ≤ 1 / 4 := by nlinarith
  have h_loc_24654 : Real.sqrt κ ≤ ε / 2 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  intro Ω₁ Ω₂ G α β γ _ μ₁ μ₂ x al y be W h₁ h₂ hW h_mem_832
  by_cases hH : μ₁.joint_information x al + μ₂.joint_information y be < Real.exp (-21 / ε)
  · exact h_loc_5159 ε hε congruent_one_pow μ₁ μ₂ x al y be W h₁ h₂ hW hH
  · push Not at hH
    have hL := h_loc_693 κ h_lt_659 h_le_1043 μ₁ μ₂ x al y be W h₁ h₂ hW h_mem_832
    have hT : κ * (1 - Real.log κ) + κ * Real.log 2 ≤ ε / 2 * Real.exp (-21 / ε) :=
      exp_log_two_le ε hε congruent_one_pow
    have h_lt_1015 : 0 ≤ μ₁.joint_information x al + μ₂.joint_information y be := le_trans (Real.exp_pos _).le hH
    have hS : Real.sqrt κ * (μ₁.joint_information x al + μ₂.joint_information y be) ≤
        ε / 2 * (μ₁.joint_information x al + μ₂.joint_information y be) :=
      mul_le_mul_of_nonneg_right h_loc_24654 h_lt_1015
    have hE : ε / 2 * Real.exp (-21 / ε) ≤ ε / 2 * (μ₁.joint_information x al + μ₂.joint_information y be) :=
      mul_le_mul_of_nonneg_left hH (by positivity)
    linarith


theorem group_bound_mono_1 {ε κ κ' : ℝ} (h : real_parameter_pair_condition ε κ) (hκ : κ' ≤ κ) : real_parameter_pair_condition ε κ' := by
  intro Ω₁ Ω₂ G α β γ _ μ₁ μ₂ x al y be W h₁ h₂ hW h_mem_832
  exact h μ₁ μ₂ x al y be W h₁ h₂ hW (h_mem_832.trans hκ)

theorem dyadic_le_exp_bound (s : ℕ) (ε : ℝ) (congruent_one_pow : ε ≤ 1) (h_loc_8476 : 1 ≤ ε * s) :
    1 / (2 : ℝ) ^ (50 * s) ≤ ε ^ 2 * Real.exp (-22 / ε) / 100 := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hε0 : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hs1 : (1 : ℝ) ≤ s := by nlinarith
  have hinv : 1 / (s : ℝ) ≤ ε := by rw [div_le_iff₀ (by linarith)]; linarith
  have exc_100 := Real.log_two_gt_d9
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 1 / (2 : ℝ) ^ (32 * s) ≤ Real.exp (-22 / ε) := by
    have e : (1 : ℝ) / 2 ^ (32 * s) = Real.exp (-(((32 * s : ℕ) : ℝ) * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
    rw [e, Real.exp_le_exp]
    have h1 : 1 / ε ≤ s := by rw [div_le_iff₀ hε0]; linarith
    have h2 : -22 / ε = -22 * (1 / ε) := by ring
    rw [h2]
    push_cast
    nlinarith
  have log_height_nat_cast_le_finrank_mul : 100 * s ^ 2 ≤ 2 ^ (18 * s) := by
    have h1 : s ^ 2 ≤ 2 ^ (2 * s) := by
      rw [pow_mul', pow_two, pow_two]
      exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    have h_le_8697 : 1 ≤ s := by exact_mod_cast hs1
    calc 100 * s ^ 2 ≤ 2 ^ 7 * 2 ^ (2 * s) := Nat.mul_le_mul (by norm_num) h1
      _ = 2 ^ (7 + 2 * s) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (18 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h_loc_17422 : 100 * (s : ℝ) ^ 2 ≤ 2 ^ (18 * s) := by exact_mod_cast log_height_nat_cast_le_finrank_mul
  have hsq : 1 / (s : ℝ) ^ 2 ≤ ε ^ 2 := by
    rw [← one_div_pow]
    exact pow_le_pow_left₀ (by positivity) hinv 2
  calc 1 / (2 : ℝ) ^ (50 * s) = 1 / (2 ^ (18 * s) * 2 ^ (32 * s)) := by
        rw [← pow_add]; ring_nf
    _ ≤ 1 / (100 * (s : ℝ) ^ 2 * 2 ^ (32 * s)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right h_loc_17422 (by positivity))
    _ = 1 / (s : ℝ) ^ 2 * (1 / 2 ^ (32 * s)) / 100 := by field_simp
    _ ≤ ε ^ 2 * Real.exp (-22 / ε) / 100 := by gcongr

theorem dedekind_reduction_condition_holds : dedekind_reduction_condition_4 := by
  intro s ε congruent_one_pow h_loc_8476
  have hε0 : 0 < ε := by
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  exact @group_bound_mono_1 ε _ _ (group_bound_exp ε hε0 congruent_one_pow) (dyadic_le_exp_bound s ε congruent_one_pow h_loc_8476)

end Corollaries_1.SumProduct_1.ExplicitConstantsForm_1
