module

public import P.FiniteMeasureCondition_M74365

@[expose] public section

namespace Corollaries_1.PrimeWeights_3

open MeasureTheory

private lemma twelfth_pow_rpow_eq_pow {u : ℝ} (hu : 0 ≤ u) {r : ℝ} {k : ℕ} (h : 12 * r = k) :
    (u ^ 12) ^ r = u ^ k := by
  rw [← Real.rpow_natCast u 12, ← Real.rpow_mul hu, ← Real.rpow_natCast u k]
  push_cast
  rw [h]

private lemma sum_inv_fourth_pow_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ d ∈ Finset.Icc 1 M, (17 : ℝ) / (d : ℝ) ^ 4 ≤ 20 - 3 / M := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have key : (17 : ℝ) / ((M + 1 : ℕ) : ℝ) ^ 4 ≤ 3 / M - 3 / ((M + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith [pow_pos (show (0 : ℝ) < M by positivity) 3, sq_nonneg (M : ℝ)]
    linarith

private lemma integer_pair_region_error (eval_weighted_homogeneous_smul_1 : finite_measure_hypothesis_1) (htail : planar_volume_tail_bound)
    (h_loc_3002 : finite_measure_condition_2) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    |(((integer_pair_region σ (u ^ 12) (v ^ 12)).ncard : ℕ) : ℝ) - real_weight_of_int σ * u ^ 10| ≤
      8 * (v ^ 4 + u ^ 6) + u ^ 12 / v ^ 2 := by
  have wed_100 : 1 ≤ v := hu.trans huv
  obtain ⟨-, hpos, -, h_arg_5853⟩ := eval_weighted_homogeneous_smul_1 σ hσ
  have h_loc_876 : (volume (signed_region_1 σ (u ^ 12))).toReal = real_weight_of_int σ * u ^ 10 := by
    rw [h_arg_5853 _ (by positivity), twelfth_pow_rpow_eq_pow (k := 10) (by positivity) (by norm_num)]
  have hfin : volume (signed_region_1 σ (u ^ 12)) ≠ ⊤ := by
    intro h
    rw [h, ENNReal.toReal_top] at h_loc_876
    have : 0 < real_weight_of_int σ * u ^ 10 := by positivity
    linarith
  have h_loc_11894 : signed_region σ (u ^ 12) (v ^ 12) ⊆ signed_region_1 σ (u ^ 12) := fun p hp => hp.1
  have h_ne_60 : volume (signed_region σ (u ^ 12) (v ^ 12)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono h_loc_11894)
  have hT := htail σ hσ (u ^ 12) (v ^ 12) (by positivity)
    (pow_le_pow_left₀ (by positivity) huv 12)
  have hT' : (v ^ 12) ^ (-(1 : ℝ) / 6) = 1 / v ^ 2 := by
    rw [neg_div, Real.rpow_neg (by positivity),
      twelfth_pow_rpow_eq_pow (k := 2) (by positivity) (by norm_num), one_div]
  rw [hT', ← div_eq_mul_one_div] at hT
  have h_loc_7700 : (volume (signed_region σ (u ^ 12) (v ^ 12))).toReal ≤ real_weight_of_int σ * u ^ 10 := by
    rw [← h_loc_876]
    exact ENNReal.toReal_mono hfin (measure_mono h_loc_11894)
  have h_loc_20391 : real_weight_of_int σ * u ^ 10 ≤
      (volume (signed_region σ (u ^ 12) (v ^ 12))).toReal + u ^ 12 / v ^ 2 := by
    rw [← h_loc_876]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    calc volume (signed_region_1 σ (u ^ 12))
        ≤ volume (signed_region σ (u ^ 12) (v ^ 12) ∪
            {p : ℝ × ℝ | p ∈ signed_region_1 σ (u ^ 12) ∧ v ^ 12 < |p.1| ^ 3}) := by
          refine measure_mono fun p hp => ?_
          rcases le_or_gt (|p.1| ^ 3) (v ^ 12) with h | h
          · exact Or.inl ⟨hp, h⟩
          · exact Or.inr ⟨hp, h⟩
      _ ≤ volume (signed_region σ (u ^ 12) (v ^ 12)) +
            volume {p : ℝ × ℝ | p ∈ signed_region_1 σ (u ^ 12) ∧ v ^ 12 < |p.1| ^ 3} :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (volume (signed_region σ (u ^ 12) (v ^ 12))).toReal +
            ENNReal.ofReal (u ^ 12 / v ^ 2) := by
          rw [ENNReal.ofReal_toReal h_ne_60]
          exact add_le_add le_rfl hT
      _ = ENNReal.ofReal ((volume (signed_region σ (u ^ 12) (v ^ 12))).toReal + u ^ 12 / v ^ 2) :=
          (ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)).symm
  have hL := h_loc_3002 σ hσ (u ^ 12) (v ^ 12) (one_le_pow₀ hu) (one_le_pow₀ wed_100)
  rw [twelfth_pow_rpow_eq_pow (by positivity) (show 12 * (1 / 3 : ℝ) = (4 : ℕ) by norm_num),
    twelfth_pow_rpow_eq_pow (by positivity) (show 12 * (1 / 2 : ℝ) = (6 : ℕ) by norm_num)] at hL
  rw [abs_le] at hL ⊢
  constructor <;> linarith [hL.1, hL.2]

theorem measure_finset_bound : finite_volume_condition := by
  intro eval_weighted_homogeneous_smul_1 htail h_loc_3002 _ h_loc_2849 h_arg_1611 σ hσ X hX
  set c := real_weight_of_int σ with hc
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 1 ≤ t ∧ X = t ^ 12 := by
    refine ⟨X ^ ((1 : ℝ) / 12), Real.one_le_rpow hX (by norm_num), ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  set M := ⌊t⌋₊ with h_arg_5284
  have hM1 : 1 ≤ M := Nat.le_floor (by simpa using ht)
  have h_le_2318 : t < M + 1 := Nat.lt_floor_add_one t
  have h_loc_6215 : (M : ℝ) ≤ t := Nat.floor_le (by positivity)
  have h_loc_21332 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have h_loc_13758 : t ^ 12 < ((M : ℝ) + 1) ^ 12 := pow_lt_pow_left₀ h_le_2318 (by positivity) (by norm_num)
  have h_loc_2391 := h_loc_2849 σ hσ (t ^ 12) ((t ^ 12) ^ 2) (by positivity) M h_loc_13758
  have h_loc_1785 := congrArg (Int.cast (R := ℝ)) h_loc_2391
  push_cast at h_loc_1785
  rw [twelfth_pow_rpow_eq_pow (by positivity) (show 12 * ((5 : ℝ) / 6) = (10 : ℕ) by norm_num),
    twelfth_pow_rpow_eq_pow (by positivity) (show 12 * ((2 : ℝ) / 3) = (8 : ℕ) by norm_num), h_loc_1785]
  have h_loc_5629 : ∀ d ∈ Finset.Icc 1 M,
      |(((integer_pair_region σ (t ^ 12 / (d : ℝ) ^ 12) ((t ^ 12) ^ 2 / (d : ℝ) ^ 12)).ncard : ℕ) : ℝ) -
          c * (t / d) ^ 10| ≤ t ^ 8 * (17 / (d : ℝ) ^ 4) := by
    intro d hd
    obtain ⟨exists_normalized_moment_derivative, h_loc_23842⟩ := Finset.mem_Icc.mp hd
    have h_loc_21462 : (1 : ℝ) ≤ d := by exact_mod_cast exists_normalized_moment_derivative
    have hdt : (d : ℝ) ≤ t := (Nat.cast_le.mpr h_loc_23842).trans h_loc_6215
    have hu : 1 ≤ t / d := (one_le_div (by positivity)).mpr hdt
    have huv : t / d ≤ t ^ 2 / d := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have h := integer_pair_region_error eval_weighted_homogeneous_smul_1 htail h_loc_3002 hσ hu huv
    rw [← hc] at h
    rw [show (t ^ 12) ^ 2 = (t ^ 2) ^ 12 by ring, ← div_pow, ← div_pow]
    refine h.trans ?_
    have h_le_409 : t ^ 6 ≤ t ^ 8 := pow_le_pow_right₀ ht (by norm_num)
    have h_loc_19758 : (d : ℝ) ^ 4 ≤ d ^ 6 := pow_le_pow_right₀ h_loc_21462 (by norm_num)
    have h_loc_124 : (d : ℝ) ^ 4 ≤ d ^ 10 := pow_le_pow_right₀ h_loc_21462 (by norm_num)
    have e1 : ((t ^ 2 / d) ^ 4 : ℝ) = t ^ 8 / d ^ 4 := by rw [div_pow]; ring
    have e2 : ((t / d) ^ 12 / (t ^ 2 / d) ^ 2 : ℝ) = t ^ 8 / d ^ 10 := by
      field_simp
    rw [e1, div_pow, e2]
    have abv_100 : t ^ 6 / (d : ℝ) ^ 6 ≤ t ^ 8 / d ^ 4 :=
      div_le_div₀ (by positivity) h_le_409 (by positivity) h_loc_19758
    have hlo_156 : t ^ 8 / (d : ℝ) ^ 10 ≤ t ^ 8 / d ^ 4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h_loc_124
    have : t ^ 8 * (17 / (d : ℝ) ^ 4) = 17 * (t ^ 8 / d ^ 4) := by ring
    linarith
  have hsplit : ∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) *
        (((integer_pair_region σ (t ^ 12 / (d : ℝ) ^ 12) ((t ^ 12) ^ 2 / (d : ℝ) ^ 12)).ncard : ℕ) : ℝ) -
        c / prime_measure_scale_1 * t ^ 10 =
      ∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) *
        ((((integer_pair_region σ (t ^ 12 / (d : ℝ) ^ 12) ((t ^ 12) ^ 2 / (d : ℝ) ^ 12)).ncard : ℕ) : ℝ) -
          c * (t / d) ^ 10) +
      c * t ^ 10 * (∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 10 -
        1 / prime_measure_scale_1) := by
    have h_loc_3471 : ∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) * (c * (t / d) ^ 10) =
        c * t ^ 10 * ∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 10 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [div_pow]
      ring
    simp only [mul_sub, Finset.sum_sub_distrib, h_loc_3471]
    ring
  rw [hsplit]
  have hlo_101 : |∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) *
        ((((integer_pair_region σ (t ^ 12 / (d : ℝ) ^ 12) ((t ^ 12) ^ 2 / (d : ℝ) ^ 12)).ncard : ℕ) : ℝ) -
          c * (t / d) ^ 10)| ≤ 20 * t ^ 8 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ d ∈ Finset.Icc 1 M, t ^ 8 * (17 / (d : ℝ) ^ 4) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [abs_mul]
          have h_loc_24055 : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          exact (mul_le_of_le_one_left (abs_nonneg _) h_loc_24055).trans (h_loc_5629 d hd)
      _ = t ^ 8 * ∑ d ∈ Finset.Icc 1 M, (17 : ℝ) / (d : ℝ) ^ 4 := (Finset.mul_sum _ _ _).symm
      _ ≤ t ^ 8 * 20 := by
          gcongr
          exact (sum_inv_fourth_pow_le M hM1).trans (by linarith [show (0 : ℝ) ≤ 3 / M by positivity])
      _ = 20 * t ^ 8 := by ring
  have h_mem_72 : |c * t ^ 10 * (∑ d ∈ Finset.Icc 1 M,
        (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 10 - 1 / prime_measure_scale_1)| ≤ 512 * c * t ^ 8 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have h_le_6932 : t ^ 2 ≤ 512 * (M : ℝ) ^ 9 := by
      have h_ne_209 : t ≤ 2 * M := by linarith
      have : (M : ℝ) ^ 2 ≤ M ^ 9 := pow_le_pow_right₀ h_loc_21332 (by norm_num)
      nlinarith
    calc c * t ^ 10 * |_| ≤ c * t ^ 10 * (1 / (M : ℝ) ^ 9) := by
          gcongr
          exact h_arg_1611 M hM1
      _ = c * t ^ 8 * t ^ 2 / (M : ℝ) ^ 9 := by ring
      _ ≤ c * t ^ 8 * (512 * (M : ℝ) ^ 9) / (M : ℝ) ^ 9 := by gcongr
      _ = 512 * c * t ^ 8 := by field_simp
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 20 * t ^ 8 + 512 * c * t ^ 8 := add_le_add hlo_101 h_mem_72
    _ = (512 * c + 20) * t ^ 8 := by ring

end Corollaries_1.PrimeWeights_3
