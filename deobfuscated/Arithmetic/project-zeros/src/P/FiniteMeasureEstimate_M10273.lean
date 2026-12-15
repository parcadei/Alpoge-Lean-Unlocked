module

public import P.FiniteMeasureScaleBounds_M03453

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteIndexMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory

def finite_measure_condition_8 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_arg_10194 US zc : ℝ} {S' : ℝ},
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 → 1 ≤ (Fintype.card (AdmissibleScale Φ β r) : ℝ) → 0 ≤ S' →
    S' ≤ Fintype.card (AdmissibleScale Φ β r) * sc.T ^ (1 / 1000 : ℝ) →
    2 / (scale_by_seven_fifths h * scale_threshold β r) + 2 * com_125.int_to_lex_product (Fintype.card (AdmissibleScale Φ β r) * sc.T ^ (-10 : ℝ)) S' ≤
      C * prime_power_residue_family_condition.neg_mul_error_bound sc 8 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r))

theorem finite_measure_estimate_4 : finite_measure_condition_8 := by
  refine ⟨1, 6, by norm_num, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc S' h_loc_21871 hR hM1 hS0 hS
  set M : ℝ := (Fintype.card (AdmissibleScale Φ β r) : ℝ) with h_arg_5284
  set T := sc.T with h_arg_14208
  have h_loc_22210 : (100 : ℝ) ≤ T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < T := by linarith
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have first_period_eq : 0 ≤ M := by linarith
  have h_loc_11725 : M ≤ T ^ (1 : ℝ) :=
    hR.card_le.trans (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num))
  have h_loc_2794 : T ≤ h := by simpa using hR.env.cubic_splitting_bound
  have ha : 2 / (scale_by_seven_fifths h * scale_threshold β r) ≤ 2 / T := by
    rcases Nat.eq_zero_or_pos (scale_threshold β r) with h0 | hpos
    · rw [h0, Nat.cast_zero, mul_zero, div_zero]
      positivity
    · have hρ : (1 : ℝ) ≤ (scale_threshold β r : ℝ) := by exact_mod_cast hpos
      have hle : T ≤ scale_by_seven_fifths h * scale_threshold β r := by
        unfold scale_by_seven_fifths
        nlinarith [mul_nonneg (le_trans adj_101.le h_loc_2794) (sub_nonneg.2 hρ)]
      exact div_le_div_of_nonneg_left (by norm_num) adj_101 hle
  have h_le_4907 : 0 ≤ M * T ^ (-10 : ℝ) := mul_nonneg first_period_eq (Real.rpow_nonneg adj_101.le _)
  have hτ : M * T ^ (-10 : ℝ) ≤ T ^ (-9 : ℝ) := by
    calc M * T ^ (-10 : ℝ) ≤ T ^ (1 : ℝ) * T ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right h_loc_11725 (Real.rpow_nonneg adj_101.le _)
      _ = T ^ (-9 : ℝ) := by rw [← Real.rpow_add adj_101]; norm_num
  have neg_three_quarters_lt_im : (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) ≤ T ^ (-6 : ℝ) := by
    calc (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) ≤ (T ^ (-9 : ℝ)) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow h_le_4907 hτ (by norm_num)
      _ = T ^ (-27 / 4 : ℝ) := by rw [← Real.rpow_mul adj_101.le]; norm_num
      _ ≤ T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hS2 : S' ≤ T ^ (2 : ℝ) := by
    calc S' ≤ M * T ^ (1 / 1000 : ℝ) := hS
      _ ≤ T ^ (1 : ℝ) * T ^ (1 : ℝ) :=
          mul_le_mul h_loc_11725 (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)) (Real.rpow_nonneg adj_101.le _)
            (Real.rpow_nonneg adj_101.le _)
      _ = T ^ (2 : ℝ) := by rw [← Real.rpow_add adj_101]; norm_num
  have h_mem_1138 : M * T ^ (-10 : ℝ) * S' ≤ T ^ (-6 : ℝ) := by
    calc M * T ^ (-10 : ℝ) * S' ≤ T ^ (-9 : ℝ) * T ^ (2 : ℝ) :=
          mul_le_mul hτ hS2 hS0 (Real.rpow_nonneg adj_101.le _)
      _ = T ^ (-7 : ℝ) := by rw [← Real.rpow_add adj_101]; norm_num
      _ ≤ T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hsq : (2 * T ^ (-3 : ℝ)) ^ 2 = 4 * T ^ (-6 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (T ^ (-3 : ℝ)), ← Real.rpow_mul adj_101.le]; norm_num
  have hk : com_125.int_to_lex_product (M * T ^ (-10 : ℝ)) S' ≤ 2 * T ^ (-3 : ℝ) := by
    unfold com_125.int_to_lex_product
    calc Real.sqrt (3 * (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) + M * T ^ (-10 : ℝ) * S')
        ≤ Real.sqrt ((2 * T ^ (-3 : ℝ)) ^ 2) := by
          apply Real.sqrt_le_sqrt; rw [hsq]; linarith
      _ = 2 * T ^ (-3 : ℝ) := Real.sqrt_sq (by positivity)
  have h3 : T ^ (-3 : ℝ) ≤ T ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hinv : T ^ (-1 : ℝ) = 1 / T := by rw [Real.rpow_neg_one, one_div]
  have he : T ^ (-1 : ℝ) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 8 := by
    show T ^ (-1 : ℝ) ≤ T ^ (-((1 / 3 : ℝ) ^ 8))
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have he0 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 8 := le_trans (Real.rpow_nonneg adj_101.le _) he
  have h_mem_1607 : 1 ≤ Real.sqrt M := Real.one_le_sqrt.2 hM1
  have h_loc_20011 : 2 / T = 2 * T ^ (-1 : ℝ) := by rw [hinv]; ring
  calc 2 / (scale_by_seven_fifths h * scale_threshold β r) + 2 * com_125.int_to_lex_product (M * T ^ (-10 : ℝ)) S'
      ≤ 2 / T + 2 * (2 * T ^ (-3 : ℝ)) := add_le_add ha (by linarith [hk])
    _ ≤ 6 * prime_power_residue_family_condition.neg_mul_error_bound sc 8 := by rw [h_loc_20011]; nlinarith
    _ = 6 * prime_power_residue_family_condition.neg_mul_error_bound sc 8 * 1 := by ring
    _ ≤ 6 * prime_power_residue_family_condition.neg_mul_error_bound sc 8 * Real.sqrt M := mul_le_mul_of_nonneg_left h_mem_1607 (by positivity)

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteIndexMeasure
