module
public import P.BilinearOperationBound_M26065
public import P.LocalExponentSumSubCorrection_M52190
public import P.BallScaleLe_M13136
public import P.BallScaleIndependenceEq_M73284

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.PrimeMeasure_10
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Full_1

theorem interval_index_unique_1 {g : FiniteSetWithZeroAndFinset} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.tendsto_centered_value_log i) (hj : μ ∈ g.tendsto_centered_value_log j) : i = j := by
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.tendsto_centered_value_log a → μ ∈ g.tendsto_centered_value_log b → False := by
    intro a b hab ha hb
    unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log at ha hb
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    have h1 : Real.exp (((a : ℝ) + 1) * g.η) ≤ Real.exp ((b : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hab' g.inv_sq_pos.le)
    have h2 := mul_le_mul_of_nonneg_left h1 g.beta_condition.le
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key h hi hj).elim
  · exact h
  · exact (key h hj hi).elim

theorem ball_weight_sequence_is_bounded (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) : g.is_ball_bound (ball_weight_sequence g f) := by
  refine ⟨fun m i₀ _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold ball_weight_sequence
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · by_cases hi : i = i₀
      · subst hi
        rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ']
        rfl
      · rw [Set.indicator_of_notMem (fun h => hi (interval_index_unique_1 h hμ)),
          Set.indicator_of_notMem (fun h => hi (interval_index_unique_1 h hμ'))]
    · rfl
  · unfold ball_weight_sequence
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs
    · exact Set.indicator_of_notMem (hμ i (Finset.mem_range.1 hi)) _
    · rfl

theorem ball_weight_le_one (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : ball_weight_sequence g f j μ ≤ 1 := by
  rw [ExtendedRiemannHypothesis_1.PrimeDistribution_2.ball_scale_independence_eq]
  unfold IsSaturated_1.algebraic_independent_of_adjoin_eq_top
  split_ifs <;> simp

theorem prime_interval_separation (hW : com_125.pri_102) (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) {n : ℕ} (pairing_neg_left : ∀ i, f i ≤ n) {ϖ : ℝ≥0}
    (ht : ∀ i, f i ≠ 0 → i < g.K ∧ g.tendsto_centered_value_log i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) (P : Nat.Primes)
    (h1 : 1 < 3 * (ϖ : ℝ)) (hP : 4 * (ϖ : ℝ) < ((P : ℕ) : ℝ)) : IsSaturated_1.SupportedCountingFunction (P : ℕ) n ϖ (ball_scale_bound_1 g f) := by
  refine ⟨PrimeGrowthEstimates.measurable_ball_scale g f, PrimeGrowthEstimates.ball_scale_le g pairing_neg_left, fun μ hμ => ?_, ?_⟩
  · unfold ball_scale_bound_1
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with h
    · by_contra eva_108
      exact hμ ((ht i eva_108).2 h)
    · rfl
  · rw [hW.1 (P : ℕ)]
    intro μ hμ
    exact ⟨by linarith [hμ.1], by linarith [hμ.2]⟩

theorem sqrt_perturbation_le_inv {Θ a δ r L : ℝ} (hΘ : 100 ≤ Θ) (ha : 1 ≤ a) (hr0 : 0 ≤ r) (hr : r ≤ Θ)
    (hL : L ≤ (r + 1) * Θ) (prime_bound_le : 0 ≤ δ) (hδ : δ ≤ 62 * (a ^ 2 * Θ ^ 10)⁻¹) :
    100 * (r + 1) * (δ + √(δ * (r * √L + r * √L + r + 1))) ≤ a⁻¹ := by
  have h_le_3767 : 0 < Θ := by linarith
  have ha0 : 0 < a := by linarith
  set u : ℝ := (a * Θ ^ 4)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hsL : √L ≤ 2 * Θ := by
    rw [show 2 * Θ = √((2 * Θ) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h_le_8272 : 0 ≤ √L := Real.sqrt_nonneg _
  have hB0 : 0 ≤ r * √L + r * √L + r + 1 := by positivity
  have hB : r * √L + r * √L + r + 1 ≤ 5 * Θ ^ 2 := by nlinarith [mul_le_mul hr hsL h_le_8272 h_le_3767.le]
  have h_le_4227 : (Θ ^ 2) * (a ^ 2 * Θ ^ 10)⁻¹ = u ^ 2 := by
    rw [hu]; field_simp
  have h_loc_22406 : δ * (r * √L + r * √L + r + 1) ≤ (18 * u) ^ 2 := by
    calc δ * (r * √L + r * √L + r + 1) ≤ 62 * (a ^ 2 * Θ ^ 10)⁻¹ * (5 * Θ ^ 2) :=
          mul_le_mul hδ hB hB0 (by positivity)
      _ = 310 * u ^ 2 := by rw [← h_le_4227]; ring
      _ ≤ (18 * u) ^ 2 := by nlinarith
  have hs : √(δ * (r * √L + r * √L + r + 1)) ≤ 18 * u := by
    rw [show 18 * u = √((18 * u) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt h_loc_22406
  have h_le_7845 : 62 ≤ a * Θ ^ 6 := by
    have : (62 : ℝ) ≤ Θ ^ 6 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 6]
    nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ Θ) (n := 6)]
  have h_le_4667 : δ ≤ u := by
    refine hδ.trans ?_
    rw [hu, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    rw [show (a * Θ ^ 4)⁻¹ * (a ^ 2 * Θ ^ 10) = a * Θ ^ 6 by field_simp]
    exact h_le_7845
  have hfin : 100 * (Θ + 1) * (19 * u) ≤ a⁻¹ := by
    rw [hu, show a⁻¹ = (a * Θ ^ 4)⁻¹ * Θ ^ 4 by field_simp]
    have : 100 * (Θ + 1) * 19 ≤ Θ ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 3]
    nlinarith [inv_pos.2 (by positivity : (0 : ℝ) < a * Θ ^ 4)]
  calc 100 * (r + 1) * (δ + √(δ * (r * √L + r * √L + r + 1))) ≤ 100 * (Θ + 1) * (u + 18 * u) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = 100 * (Θ + 1) * (19 * u) := by ring
    _ ≤ a⁻¹ := hfin

theorem pow_le_rpow_of_mul_le {Θ T m : ℝ} {c k : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ c ≤ T) (hm : 0 < m) (hk : (k : ℝ) * m ≤ c) :
    Θ ^ k ≤ T ^ (1 / m) := by
  have h_le_3767 : 0 ≤ Θ := by linarith
  have h1 : Θ ^ ((k : ℝ) * m) ≤ T := by
    calc Θ ^ ((k : ℝ) * m) ≤ Θ ^ (c : ℝ) := Real.rpow_le_rpow_of_exponent_le hΘ hk
      _ = Θ ^ c := Real.rpow_natCast Θ c
      _ ≤ T := hT
  calc Θ ^ k = (Θ ^ ((k : ℝ) * m)) ^ (1 / m) := by
        rw [← Real.rpow_mul h_le_3767, mul_assoc, mul_one_div_cancel hm.ne', mul_one, Real.rpow_natCast]
    _ ≤ T ^ (1 / m) := Real.rpow_le_rpow (Real.rpow_nonneg h_le_3767 _) h1 (one_div_pos.mpr hm).le

theorem iterated_third_rpow_le {T : ℝ} (hT : 1 ≤ T) {j : ℕ} (hj : j ≤ 6) :
    T ^ (-((1 / 3 : ℝ) ^ j)) ≤ T ^ (-(1 / 729 : ℝ)) := by
  apply Real.rpow_le_rpow_of_exponent_le hT
  have : (1 / 3 : ℝ) ^ 6 ≤ (1 / 3) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
  norm_num at this ⊢
  linarith

theorem ten_mul_neg_rpow_le {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    10 * T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ T ^ (-(1 / 400 : ℝ)) := by
  have pol_110 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have adj_101 : 0 < T := lt_of_lt_of_le one_pos pol_110
  have hlo_156 : (10 : ℝ) ≤ T ^ ((5000 : ℕ)⁻¹ : ℝ) := by
    calc (10 : ℝ) = ((10 : ℝ) ^ 5000) ^ ((5000 : ℕ)⁻¹ : ℝ) :=
          (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
      _ ≤ T ^ ((5000 : ℕ)⁻¹ : ℝ) := Real.rpow_le_rpow (by positivity) hT (by positivity)
  have h2 : T ^ ((5000 : ℕ)⁻¹ : ℝ) ≤ T ^ (157 / 97200 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  calc 10 * T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ T ^ (157 / 97200 : ℝ) * T ^ (-((1 / 3 : ℝ) ^ 5)) :=
        mul_le_mul_of_nonneg_right (hlo_156.trans h2) (Real.rpow_nonneg adj_101.le _)
    _ = T ^ (-(1 / 400 : ℝ)) := by
        rw [← Real.rpow_add adj_101]
        norm_num

theorem rational_error_estimate_1 {Θ a r s : ℝ} (hΘ : 100 ≤ Θ) (ha : 1 ≤ a) (hr : r ≤ Θ) (hs0 : 0 ≤ s)
    (hs : s ≤ (a ^ 2 * Θ ^ 10)⁻¹) : (r + 1) * (a ^ 2 * Θ ^ 10)⁻¹ + 21 * s ≤ a⁻¹ := by
  have h_le_3767 : 0 < Θ := by linarith
  have ha0 : 0 < a := by linarith
  have height_cons_one_le_sum : 0 < (a ^ 2 * Θ ^ 10)⁻¹ := by positivity
  have h1 : (r + 1) * (a ^ 2 * Θ ^ 10)⁻¹ + 21 * s ≤ (Θ + 22) * (a ^ 2 * Θ ^ 10)⁻¹ := by nlinarith
  refine h1.trans ?_
  rw [show a⁻¹ = (a * Θ ^ 10) * (a ^ 2 * Θ ^ 10)⁻¹ by field_simp]
  refine mul_le_mul_of_nonneg_right ?_ height_cons_one_le_sum.le
  have h_le_1820 : Θ + 22 ≤ Θ ^ 10 := by
    have : Θ ^ 2 ≤ Θ ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ Θ) (n := 10)]

end ExtendedRiemannHypothesis_1.Full_1.PrimeMeasure_10
