module

public import P.IntervalIndexUnique_M63071
public import P.PowLeRpowInvOfMulLe_M05345
public import P.SquareCornerBoundsOfResidueCell_M94480

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1.FiniteMeasureSum

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem grid_interval_scale_bound {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {i₀ kl linear_approximation_filter m Q : ℕ} [NeZero Q] (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc)
    (h_loc_2028 : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) (hmn : m ≤ sc.n)
    (hK : i₀ + linear_approximation_filter ≤ g.K) (h_le_313 : finite_ball_condition w sc g i₀ kl linear_approximation_filter m Q) (hQ : Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ)) (d row : ℕ)
    {a a' : ℕ → ℝ → ℝ≥0} (ha : a = iterate_ball_bound g i₀ kl linear_approximation_filter m d row) (idempotent_1 : a' = a) (z : ResidueCellEstimate w sc Q a)
    (z' : ResidueCellEstimate w sc Q a') : FiniteIndexData.SquareCornerBounds z.toInv_100 z'.toInv_100 (2 / sc.T) := by
  subst idempotent_1
  subst ha
  have polynomial_relation_iff : (2 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)))
      hT.1
  have adj_101 : 0 < sc.T := by linarith
  have exc_100 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set s : ℝ := sc.T ^ (1 / 2000 : ℝ) with h_arg_4937
  have hs0 : 0 ≤ s := Real.rpow_nonneg adj_101.le _
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = ⌈s / Real.log 2⌉₊ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = ⌈sc.T⌉₊ := ⟨_, rfl⟩
  have h_le_700 : s ≤ (A : ℝ) * Real.log 2 := by
    have h := Nat.le_ceil (s / Real.log 2)
    rw [← hA] at h
    exact (div_le_iff₀ exc_100).1 h
  have h_loc_1866 : (A : ℝ) * Real.log 2 ≤ s + Real.log 2 := by
    have h := Nat.ceil_lt_add_one (div_nonneg hs0 exc_100.le)
    rw [← hA] at h
    have h2 := mul_le_mul_of_nonneg_right h.le exc_100.le
    rwa [add_mul, div_mul_cancel₀ _ exc_100.ne', one_mul] at h2
  have h_le_4730 : sc.T ≤ (B : ℝ) := hB ▸ Nat.le_ceil _
  have h_loc_1317 : (B : ℝ) ≤ 2 * sc.T := by
    have h := Nat.ceil_lt_add_one adj_101.le
    rw [← hB] at h
    linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have h_le_2601 : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have h_le_3209 : Real.log B ≤ Real.log 2 + Real.log sc.T := by
    rw [← Real.log_mul (by norm_num) adj_101.ne']
    exact Real.log_le_log hB0 h_loc_1317
  have h_le_5513 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) polynomial_relation_iff
  obtain ⟨weighted_value_condition, h_le_3344⟩ : ∃ weighted_value_condition : ℕ, weighted_value_condition = 2 ^ A * B ^ 10 := ⟨_, rfl⟩
  have h_le_2066 : 0 < B := by exact_mod_cast hB0
  have h_lt_703 : 0 < weighted_value_condition := by rw [h_le_3344]; positivity
  haveI : NeZero weighted_value_condition := ⟨h_lt_703.ne'⟩
  have h_loc_10194 : (weighted_value_condition : ℝ) = 2 ^ A * (B : ℝ) ^ 10 := by rw [h_le_3344]; push_cast; ring
  have h_loc_22132 : Real.log weighted_value_condition = A * Real.log 2 + 10 * Real.log B := by
    rw [h_loc_10194, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlo : s ≤ Real.log weighted_value_condition := by rw [h_loc_22132]; linarith
  have hhi : Real.log weighted_value_condition ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [h_loc_22132]; linarith
  have h_loc_15676 : (Q : ℝ) * sc.T ^ 10 ≤ weighted_value_condition := by
    have h_lt_421 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have h1 : (Q : ℝ) ≤ 2 ^ A := by
      calc (Q : ℝ) = Real.exp (Real.log Q) := (Real.exp_log h_lt_421).symm
        _ ≤ Real.exp (A * Real.log 2) := Real.exp_le_exp.2 (hQ.trans h_le_700)
        _ = 2 ^ A := by rw [← Real.log_pow, Real.exp_log (by positivity)]
    have h2 : sc.T ^ 10 ≤ (B : ℝ) ^ 10 := pow_le_pow_left₀ adj_101.le h_le_4730 10
    rw [h_loc_10194]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  obtain ⟨hst, core_of_structural_hypotheses, hle⟩ :=
    row_error_le_profile (g := g) (i₀ := i₀) (kl := kl) (linear_approximation_filter := linear_approximation_filter) (m := m) hK (n := m) le_rfl d row
  have h_le_1139 : ∀ j μ, ball_row_profile g i₀ kl linear_approximation_filter m row j μ = 0 ∨ ball_row_profile g i₀ kl linear_approximation_filter m row j μ = 1 :=
    (ball_row_profile_dichotomy (g := g) (i₀ := i₀) (kl := kl) (linear_approximation_filter := linear_approximation_filter) hK (n := m) (k := m) (row := row) le_rfl).2.2
  have h_le_3549 : ∀ j μ, iterate_ball_bound g i₀ kl linear_approximation_filter m d row j μ ≤ 1 := fun j μ =>
    (hle j μ).trans (by rcases h_le_1139 j μ with h | h <;> simp [h])
  have hsupp : ∀ j μ, iterate_ball_bound g i₀ kl linear_approximation_filter m d row j μ ≠ 0 →
      ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter), μ ∈ g.tendsto_centered_value_log i := by
    intro j μ h0
    have hs : ball_row_profile g i₀ kl linear_approximation_filter m row j μ ≠ 0 := fun h =>
      h0 (le_antisymm ((hle j μ).trans h.le) (by positivity))
    simp only [ball_row_profile] at hs
    obtain ⟨i, hi, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    refine ⟨i, hi, ?_⟩
    by_contra hμ
    split_ifs at eva_108 with hc
    · exact eva_108 (Set.indicator_apply_eq_zero.2 fun h => absurd h hμ)
    · exact eva_108 rfl
  obtain ⟨J⟩ := (h_le_313 _ hst core_of_structural_hypotheses h_le_3549 hsupp).1 weighted_value_condition hlo hhi
  exact ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.square_corner_bounds_of_residue_cell h_loc_15676 hhi J z z'

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1.FiniteMeasureSum
