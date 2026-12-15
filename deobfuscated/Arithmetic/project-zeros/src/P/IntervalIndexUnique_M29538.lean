module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.SmoothHomogeneousPresentation_M40442
public import P.RankOneMeasureComparison_M91997
public import P.PrimeIntervalExponentialBound_M70164
public import P.SiegelProjectionBound_M30320
public import P.CoprimeUltrascaleEstimate_M41127
public import P.ExistsUniformWeightPowerBound_M38826
public import P.SumCharacterEqJointCondition_M70864
public import P.BoxConeOfObservable_M48550
public import P.LieRepresentationOfAdjointGeneration_M73837
public import P.PrimePowerLiftConditionReindex_M74183
public import P.FinsetSumCharacterCongr_M50030
public import P.BinEntropyLeThreeSqrt_M59847

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimeResidueMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

private theorem interval_index_unique_1 {g : FiniteSetWithZeroAndFinset} {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.tendsto_centered_value_log i) (h' : μ ∈ g.tendsto_centered_value_log i') : i = i' := by
  simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at h h'
  have hβ := g.beta_condition
  have hη := g.inv_sq_pos
  by_contra eva_108
  rcases Nat.lt_or_gt_of_ne eva_108 with hlt | hlt
  · have hle : ((i : ℝ) + 1) * g.η ≤ (i' : ℝ) * g.η := by
      have : (i : ℝ) + 1 ≤ i' := by exact_mod_cast hlt
      nlinarith
    have := Real.exp_le_exp.2 hle
    nlinarith [h.2, h'.1]
  · have hle : ((i' : ℝ) + 1) * g.η ≤ (i : ℝ) * g.η := by
      have : (i' : ℝ) + 1 ≤ i := by exact_mod_cast hlt
      nlinarith
    have := Real.exp_le_exp.2 hle
    nlinarith [h'.2, h.1]

private theorem filtered_weight_apply {g : FiniteSetWithZeroAndFinset} {κ m : ℕ} {i₀ kl linear_approximation_filter : ℕ} (α : NormalizedWeightCoordinates κ m) (j : ℕ) {i : ℕ} {μ : ℝ}
    (hμ : μ ∈ g.tendsto_centered_value_log i) :
    normalized_ball_weight g i₀ kl linear_approximation_filter α j μ = if i ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter) ∧
      ((i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m)) then 1 else 0 := by
  unfold normalized_ball_weight
  by_cases hi : i ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter)
  · rw [Finset.sum_eq_single_of_mem i hi]
    · by_cases hc : (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m)
      · rw [if_pos hc, if_pos ⟨hi, hc⟩, Set.indicator_of_mem hμ]; rfl
      · rw [if_neg hc, if_neg (fun h => hc h.2)]
    · intro b _ hb
      split_ifs
      · exact Set.indicator_of_notMem (fun h => hb (interval_index_unique_1 h hμ)) _
      · rfl
  · rw [if_neg (fun h => hi h.1)]
    refine Finset.sum_eq_zero (fun b hb => ?_)
    split_ifs
    · exact Set.indicator_of_notMem (fun h => hi (interval_index_unique_1 h hμ ▸ hb)) _
    · rfl

private theorem normalized_ball_weight_le_one {g : FiniteSetWithZeroAndFinset} {κ m : ℕ} {i₀ kl linear_approximation_filter : ℕ} (α : NormalizedWeightCoordinates κ m) (j : ℕ) (μ : ℝ) :
    normalized_ball_weight g i₀ kl linear_approximation_filter α j μ ≤ 1 := by
  by_cases h : ∃ i, μ ∈ g.tendsto_centered_value_log i
  · obtain ⟨i, hi⟩ := h
    rw [filtered_weight_apply α j hi]
    split_ifs <;> simp
  · push_neg at h
    unfold normalized_ball_weight
    rw [Finset.sum_eq_zero (fun b _ => by split_ifs <;> simp [Set.indicator_of_notMem (h b)])]
    exact zero_le_one

private theorem normalized_ball_family_bound {g : FiniteSetWithZeroAndFinset} {κ m : ℕ} {i₀ kl linear_approximation_filter : ℕ} (α : NormalizedWeightCoordinates κ m) :
    nonnegative_function_family_bound m (normalized_ball_weight g i₀ kl linear_approximation_filter α) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => normalized_ball_weight_le_one α j μ⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold normalized_ball_weight
    refine Finset.measurable_sum _ (fun i _ => ?_)
    split_ifs
    · exact measurable_const.indicator measurableSet_Ioc
    · exact measurable_const
  · unfold normalized_ball_weight
    refine Finset.sum_le_sum (fun i _ => ?_)
    by_cases h1 : (i₀ ≤ i ∧ (α.2 : ℕ) + (j + 1) < m) ∨ (i < i₀ ∧ j + 1 < m)
    · have h2 : (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m) := by omega
      rw [if_pos h1, if_pos h2]
    · rw [if_neg h1]; positivity
  · funext μ
    unfold normalized_ball_weight
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [if_neg (by omega)]

private theorem normalized_ball_weight_bound_1 {g : FiniteSetWithZeroAndFinset} {κ m : ℕ} {i₀ kl linear_approximation_filter : ℕ} (hK : i₀ + linear_approximation_filter ≤ g.K) (α : NormalizedWeightCoordinates κ m) :
    g.is_ball_bound (normalized_ball_weight g i₀ kl linear_approximation_filter α) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => by rw [filtered_weight_apply α j hμ, filtered_weight_apply α j hμ'], fun j μ h => ?_⟩
  unfold normalized_ball_weight
  refine Finset.sum_eq_zero (fun i hi => ?_)
  have h_loc_21171 : i < g.K := by
    have := (Finset.mem_Ico.1 hi).2
    omega
  split_ifs
  · exact Set.indicator_of_notMem (h i h_loc_21171) _
  · rfl

private theorem mem_centered_interval_of_support {g : FiniteSetWithZeroAndFinset} {κ m : ℕ} {i₀ kl linear_approximation_filter : ℕ} (exists_compatible_local_transform : kl ≤ i₀) (α : NormalizedWeightCoordinates κ m) (j : ℕ) (μ : ℝ)
    (h : normalized_ball_weight g i₀ kl linear_approximation_filter α j μ ≠ 0) :
    ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ - kl + (kl + linear_approximation_filter)), μ ∈ g.tendsto_centered_value_log i := by
  unfold normalized_ball_weight at h
  obtain ⟨i, hi, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have heq : i₀ - kl + (kl + linear_approximation_filter) = i₀ + linear_approximation_filter := by omega
  refine ⟨i, heq ▸ hi, ?_⟩
  split_ifs at eva_108
  · by_contra hμ
    exact eva_108 (Set.indicator_of_notMem hμ _)
  · exact absurd rfl eva_108

private theorem exp_one_fifth_le : Real.exp (1 / 5) ≤ 5 / 4 := by
  have h1 : Real.exp (1 / 5) ^ 5 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 < (5 / 4 : ℝ) ^ 5 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  by_contra hlt
  push_neg at hlt
  have : (5 / 4 : ℝ) ^ 5 ≤ Real.exp (1 / 5) ^ 5 := pow_le_pow_left₀ (by norm_num) hlt.le 5
  linarith

theorem exists_approximation_scale {C c c₀ : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (hE : RationalMatrixAlgebraConditions c sc g) {ε Θ : ℝ} {r κ m N : ℕ} {ϖ : ℝ≥0}
    {i₀ kl linear_approximation_filter : ℕ} (hS : CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter) (hC : 10 ≤ C) (hc : c₀ + 2 ≤ c) {q₀ : ℕ}
    (hq₀ : q₀.Prime) (h_arg_13321 : 4 / ε ≤ q₀) (h_arg_13453 : (q₀ : ℝ) ≤ 10 / ε) (α : NormalizedWeightCoordinates κ m) :
    ExtendedRiemannHypothesis_1.LogarithmicWeights_1.SmoothHomogeneousPresentation c₀ sc g q₀ (i₀ - kl) (kl + linear_approximation_filter) m (normalized_ball_weight g i₀ kl linear_approximation_filter α) N := by
  obtain ⟨hR, h_loc_15676, -, -⟩ := hE
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have hε := hS.ε_pos
  have h_le_5723 := hS.epsilon_le_one_div_hundred
  have hΘ := hS.hundred_le_theta
  have hcc : c₀ ≤ c := by omega
  have h_le_1350 : Θ ^ 2 ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Θ := by linarith
    exact (pow_le_pow_right₀ h1 (by omega : 2 ≤ c)).trans hS.theta_pow_le_scale
  have theta_pow_le_scale_1 : 10 * Θ ≤ sc.T := by nlinarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ pol_110).trans hR.2.2.2.1
  have h_loc_12004 : (q₀ : ℝ) ≤ sc.T := by
    have : 10 / ε ≤ 10 * Θ := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hS.inv_epsilon_le_theta (by norm_num)
    linarith
  have exists_compatible_local_transform := hS.span_mul_vec_le
  have h_loc_19966 := hS.index_add_offset_le
  refine ⟨FiniteMeasureScaleBounds.mono hcc hR, (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ pol_110) hcc).trans h_loc_15676, hq₀,
    h_loc_12004, by omega, ?_, hS.index_le_radius.trans hS.r_le_n, normalized_ball_family_bound α, normalized_ball_weight_le_one α, normalized_ball_weight_bound_1 h_loc_19966 α,
    mem_centered_interval_of_support exists_compatible_local_transform α, ?_, ?_⟩
  ·
    have hη := g.inv_sq_pos
    have h_le_7144 := hS.scale_eq_4
    have hle_124 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by rw [one_le_inv₀ hε]; linarith)
    have h_le_1483 : (kl : ℝ) < Real.log ε⁻¹ / g.η + 1 := by
      rw [hS.reindex_apply_2]; exact Nat.ceil_lt_add_one (div_nonneg hle_124 hη.le)
    have h_loc_13998 : (linear_approximation_filter : ℝ) < Real.log 2 / g.η + 1 := by
      rw [hS.steps_eq_ceil_log_two]; exact Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
    have hL : ((kl + linear_approximation_filter : ℕ) : ℝ) * g.η ≤ Real.log ε⁻¹ + Real.log 2 + 1 / 5 := by
      push_cast
      have e1 : (kl : ℝ) * g.η ≤ Real.log ε⁻¹ + g.η := by
        have := mul_le_mul_of_nonneg_right h_le_1483.le hη.le
        rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
      have e2 : (linear_approximation_filter : ℝ) * g.η ≤ Real.log 2 + g.η := by
        have := mul_le_mul_of_nonneg_right h_loc_13998.le hη.le
        rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
      nlinarith
    calc Real.exp (((kl + linear_approximation_filter : ℕ) : ℝ) * g.η) ≤ Real.exp (Real.log ε⁻¹ + Real.log 2 + 1 / 5) :=
          Real.exp_le_exp.2 hL
      _ = ε⁻¹ * 2 * Real.exp (1 / 5) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by norm_num)]
      _ ≤ ε⁻¹ * 2 * (5 / 4) := by gcongr; exact exp_one_fifth_le
      _ ≤ q₀ * (1 - 1 / sc.T) := by
          have h1 : 1 - 1 / sc.T ≥ 99 / 100 := by
            rw [ge_iff_le, le_sub_comm, div_le_iff₀ (by linarith)]; nlinarith
          have h2 : 4 * ε⁻¹ ≤ q₀ := by rw [← div_eq_mul_inv]; exact h_arg_13321
          have h3 : 0 ≤ ε⁻¹ := by positivity
          nlinarith
  ·
    have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀.one_lt.le
    have h_lt_236 : (q₀ : ℝ) ≤ C / ε := by
      refine h_arg_13453.trans (div_le_div_of_nonneg_right ?_ hε.le)
      exact_mod_cast hC
    have h_loc_4257 : (1 : ℝ) ≤ C / ε := tangent_size_one_of_height_axioms.trans h_lt_236
    calc (q₀ : ℝ) ^ m * sc.T ^ c₀ ≤ (C / ε) ^ r * sc.T ^ c := by
          gcongr
          · exact (pow_le_pow_left₀ (by linarith) h_lt_236 m).trans (pow_le_pow_right₀ h_loc_4257 hS.index_le_radius)
      _ ≤ N := hS.eight_le_level
  · have := hS.log_le_theta
    nlinarith


theorem small_family_error_bound {ι : Type} [Fintype ι] {T e' τ H : ℝ} (y : ι → ℝ) (hT : (10 : ℝ) ^ 12 ≤ T)
    (he'0 : 0 ≤ e') (lie_bracket_eq_zero_of_ne : e' ≤ (T ^ 21)⁻¹) (h_le_4907 : 0 ≤ τ) (hτ : τ ≤ (T ^ 84)⁻¹) (hy0 : ∀ i, 0 ≤ y i)
    (hy : ∀ i, y i ≤ (T ^ 100)⁻¹) (hM : (Fintype.card ι : ℝ) ≤ T) (hH : H ≤ T ^ 2) :
    2 * (∑ i, (70 * e' + 20 * exists_uniform_approximation_exponent (2 * y i + 2 * τ) (4 * T)) +
      √(2 * ((Fintype.card ι : ℝ) * (T ^ 100)⁻¹) +
        (2 * ∑ i, (70 * e' + 20 * exists_uniform_approximation_exponent (2 * y i + 2 * τ) (4 * T))) * √H)) ≤
      T ^ (-((1 / 3 : ℝ) ^ 5)) := by
  have pol_110 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have adj_101 : (0 : ℝ) < T := lt_of_lt_of_le one_pos pol_110
  set u := T⁻¹ with h_arg_6372
  have hu0 : 0 < u := inv_pos.2 adj_101
  have h_loc_1774 : u * T = 1 := inv_mul_cancel₀ adj_101.ne'
  have hu1 : u ≤ ((10 : ℝ) ^ 12)⁻¹ := by
    rw [h_arg_6372]
    exact inv_anti₀ (by positivity) hT
  have hu : u ≤ 1 / 1000 := by
    refine hu1.trans ?_
    norm_num
  have ten_101 : ∀ k : ℕ, (T ^ k)⁻¹ = u ^ k := fun k => by rw [h_arg_6372, inv_pow]
  simp only [ten_101] at lie_bracket_eq_zero_of_ne hτ hy
  have hgoal : u ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
    have h1 : T ^ (-1 : ℝ) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) :=
      Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    exact h1
  refine le_trans ?_ hgoal
  have h_loc_11946 : ∀ i, exists_uniform_approximation_exponent (2 * y i + 2 * τ) (4 * T) ≤ 3 * u ^ 21 := by
    intro i
    have hx0 : 0 ≤ 2 * y i + 2 * τ := by linarith [hy0 i]
    have h_le_4676 : u ^ 100 ≤ u ^ 84 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have hx : 2 * y i + 2 * τ ≤ 4 * u ^ 84 := by linarith [hy i]
    have h_le_6592 : 4 * u ^ 84 ≤ 1 / 2 := by
      have : u ^ 84 ≤ u := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
      linarith
    have hb := com_125.bin_entropy_le_three_sqrt hx0 (hx.trans h_le_6592)
    have hsq : √(2 * y i + 2 * τ) ≤ 2 * u ^ 42 := by
      rw [Real.sqrt_le_left (by positivity)]
      · nlinarith [hx]
    have h_loc_6446 : (2 * y i + 2 * τ) * (4 * T) ≤ u ^ 42 := by
      have h1 : (2 * y i + 2 * τ) * (4 * T) ≤ 4 * u ^ 84 * (4 * T) :=
        mul_le_mul_of_nonneg_right hx (by positivity)
      have h2 : 4 * u ^ 84 * (4 * T) = 16 * u ^ 83 := by
        have : u ^ 84 = u ^ 83 * u := pow_succ u 83
        rw [this]
        calc 4 * (u ^ 83 * u) * (4 * T) = 16 * u ^ 83 * (u * T) := by ring
          _ = 16 * u ^ 83 := by rw [h_loc_1774, mul_one]
      have h3 : 16 * u ^ 83 ≤ u ^ 42 := by
        have h5 : u ^ 83 = u ^ 42 * u ^ 41 := by rw [← pow_add]
        have abv_100 : u ^ 41 ≤ u := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
        have h7 : 0 ≤ u ^ 42 := by positivity
        rw [h5]
        nlinarith
      linarith
    unfold exists_uniform_approximation_exponent
    rw [Real.sqrt_le_left (by positivity)]
    · have : (3 * u ^ 21) ^ 2 = 9 * u ^ 42 := by ring
      rw [this]
      have h_loc_9582 : 0 ≤ u ^ 42 := by positivity
      linarith
  have h_lt_1125 : u ≤ 1 := by linarith
  have h_le_114 : ∀ i, 0 ≤ exists_uniform_approximation_exponent (2 * y i + 2 * τ) (4 * T) := fun i => by unfold exists_uniform_approximation_exponent; positivity
  set E := ∑ i, (70 * e' + 20 * exists_uniform_approximation_exponent (2 * y i + 2 * τ) (4 * T)) with h_arg_13479
  have h_loc_1940 : 0 ≤ E := Finset.sum_nonneg (fun i _ => by have := h_le_114 i; positivity)
  have h_loc_8730 : (Fintype.card ι : ℝ) * u ≤ 1 := by
    calc (Fintype.card ι : ℝ) * u ≤ T * u := mul_le_mul_of_nonneg_right hM hu0.le
      _ = 1 := by rw [mul_comm]; exact h_loc_1774
  have first_period_eq : (0 : ℝ) ≤ Fintype.card ι := by positivity
  have hE : E ≤ 130 * u ^ 20 := by
    have h1 : E ≤ ∑ _i : ι, 130 * u ^ 21 := Finset.sum_le_sum (fun i _ => by
      have := h_loc_11946 i
      linarith)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have h2 : (Fintype.card ι : ℝ) * (130 * u ^ 21) = 130 * u ^ 20 * ((Fintype.card ι : ℝ) * u) := by ring
    have h3 : 0 ≤ 130 * u ^ 20 := by positivity
    nlinarith
  have h_le_8393 : √H ≤ T := by
    rw [Real.sqrt_le_left adj_101.le]
    exact hH
  rw [ten_101 100]
  have combine_arithmetic_bounds : 2 * ((Fintype.card ι : ℝ) * u ^ 100) + 2 * E * √H ≤ u ^ 18 := by
    have h1 : E * √H ≤ 130 * u ^ 20 * T := mul_le_mul hE h_le_8393 (Real.sqrt_nonneg _) (by positivity)
    have h2 : 130 * u ^ 20 * T = 130 * u ^ 19 := by
      calc 130 * u ^ 20 * T = 130 * u ^ 19 * (u * T) := by ring
        _ = 130 * u ^ 19 := by rw [h_loc_1774, mul_one]
    have h3 : (Fintype.card ι : ℝ) * u ^ 100 ≤ u ^ 99 := by
      have : (Fintype.card ι : ℝ) * u ^ 100 = u ^ 99 * ((Fintype.card ι : ℝ) * u) := by ring
      rw [this]
      have : 0 ≤ u ^ 99 := by positivity
      nlinarith
    have h4 : u ^ 99 ≤ u ^ 19 := pow_le_pow_of_le_one hu0.le h_lt_1125 (by norm_num)
    have h5 : u ^ 19 = u ^ 18 * u := pow_succ u 18
    have abv_100 : 0 ≤ u ^ 18 := by positivity
    have h7 : u ^ 18 * u ≤ u ^ 18 * (1 / 1000) := mul_le_mul_of_nonneg_left hu abv_100
    nlinarith
  have hs : √(2 * ((Fintype.card ι : ℝ) * u ^ 100) + 2 * E * √H) ≤ u ^ 9 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc _ ≤ u ^ 18 := combine_arithmetic_bounds
      _ = (u ^ 9) ^ 2 := by ring
  have h_loc_102 : u ^ 9 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le h_lt_1125 (by norm_num)
  have h_le_6587 : u ^ 20 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le h_lt_1125 (by norm_num)
  have h2 : u ^ 2 ≤ u * (1 / 1000) := by
    have : u ^ 2 = u * u := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hu hu0.le
  nlinarith

end ExtendedRiemannHypothesis_1.PrimeResidueMeasure
