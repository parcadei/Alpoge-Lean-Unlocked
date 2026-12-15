module

public import P.BilinearOperationBound_M26065
public import P.ResidueMeasureOfGalois_M86618
public import P.LocalExponentSumSubCorrection_M52190

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.PrimeMeasureIntegration
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Full_1

theorem disjoint_of_index_ne (g : FiniteSetWithZeroAndFinset) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.tendsto_centered_value_log i) (g.tendsto_centered_value_log j) := by
  have key : ∀ {a b : ℕ}, a < b → Disjoint (g.tendsto_centered_value_log a) (g.tendsto_centered_value_log b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro μ ha hb
    have h1 : μ ≤ g.β * Real.exp ((a + 1) * g.η) := ha.2
    have h2 : g.β * Real.exp (b * g.η) < μ := hb.1
    have h3 : ((a : ℝ) + 1) * g.η ≤ b * g.η := by
      have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      exact mul_le_mul_of_nonneg_right this g.inv_sq_pos.le
    have h4 : g.β * Real.exp ((a + 1) * g.η) ≤ g.β * Real.exp (b * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3) g.beta_condition.le
    linarith
  rcases lt_or_gt_of_ne hij with h | h
  · exact key h
  · exact (key h).symm

theorem ball_scale_le (g : FiniteSetWithZeroAndFinset) {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, f i ≤ n) (μ : ℝ) : ball_scale_bound_1 g f μ ≤ n := by
  classical
  unfold ball_scale_bound_1
  by_cases h : ∃ i ∈ Finset.range g.K, μ ∈ g.tendsto_centered_value_log i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi fun j _ hji => if_neg fun h_loc_6509 =>
      Set.disjoint_left.1 (disjoint_of_index_ne g hji) h_loc_6509 hμ]
    rw [if_pos hμ]
    exact hf i
  · push_neg at h
    rw [Finset.sum_eq_zero fun i hi => if_neg (h i hi)]
    exact Nat.zero_le n

theorem measurable_ball_scale_1 (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) : Measurable (ball_scale_bound_1 g f) := by
  unfold ball_scale_bound_1
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite (by exact measurableSet_Ioc) measurable_const measurable_const

theorem ball_scale_eq_zero_outside (g : FiniteSetWithZeroAndFinset) {f : ℕ → ℕ} {U : Set ℝ} (ht : ∀ i, f i ≠ 0 → g.tendsto_centered_value_log i ⊆ U) {μ : ℝ}
    (hμ : μ ∉ U) : ball_scale_bound_1 g f μ = 0 := by
  classical
  unfold ball_scale_bound_1
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h_loc_12518 : μ ∈ g.tendsto_centered_value_log i
  · rw [if_pos h_loc_12518]
    by_contra hfi
    exact hμ (ht i hfi h_loc_12518)
  · exact if_neg h_loc_12518

theorem log_interval_contains_upper_endpoint (g : FiniteSetWithZeroAndFinset) (i : ℕ) : g.β * Real.exp ((i + 1) * g.η) ∈ g.tendsto_centered_value_log i := by
  refine ⟨?_, le_rfl⟩
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) g.beta_condition
  nlinarith [g.inv_sq_pos]

theorem prime_measure_scale_estimate_3 (h_le_4505 : com_125.pri_102) {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} (hc : 2 ≤ c) (hW : AdmissibleScale c sc g sc.T)
    {Θ : ℝ} {r : ℕ}
    (h_loc_3961 : (r : ℝ) ≤ Θ) (theta_pow_le_scale_1 : Θ ≤ sc.T) (h_loc_24771 : sc.n * Real.log sc.Y ≤ Θ) {ϖ : ℝ≥0} {i₀ : ℕ}
    (hK : i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K) (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)))
    {f : ℕ → ℕ} (hf : ∀ i, f i ≤ sc.n)
    (ht : ∀ i, f i ≠ 0 → i < g.K ∧ g.tendsto_centered_value_log i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) :
    (sc.n : ℝ) ≤ Θ ∧ 0 < ϖ ∧ ∀ P ∈ sc.ω.S, r < (P : ℕ) ∧ IsSaturated_1.SupportedCountingFunction P sc.n ϖ (ball_scale_bound_1 g f) ∧
      ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + ⌈Real.log 2 / g.η⌉₊ := by
  obtain ⟨_, h_le_5467, h_mem_2083, hlo, _, h_arg_13355, h_loc_5707, _⟩ := hW
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_ne_zero_1056 := g.beta_condition
  have hlt_103 := g.inv_sq_pos
  have polynomial_relation_iff : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 hc
  have hβ : sc.T ^ 2 ≤ g.β := polynomial_relation_iff.trans h_mem_2083
  have integral_base_eq : (10000 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have h_le_1699 : (1 : ℝ) ≤ g.β := by linarith
  have h_loc_8098 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have h_le_3419 : (g.β * sc.T) ^ 2 ≤ sc.lo := (pow_le_pow_right₀ h_loc_8098 hc).trans hlo
  have hx : (10000 : ℝ) ≤ g.β * sc.T := by
    have : g.β ≤ g.β * sc.T := le_mul_of_one_le_right h_ne_zero_1056.le pol_110
    linarith
  have hxx : g.β * sc.T ≤ (g.β * sc.T) ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_right (by linarith) h_loc_8098
  have h_loc_8028 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) h_le_1699
  have h_lt_244 : ∀ P ∈ sc.ω.S, sc.lo < ((P : ℕ) : ℝ) := by
    intro P hP
    have h1 : ⌊sc.lo⌋₊ < (P : ℕ) := (h_loc_5707 P hP).1
    have h2 : ((⌊sc.lo⌋₊ : ℕ) : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast h1
    rwa [← h_arg_13355] at h2
  have hS : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.sum_fiber_eq_sum_sigma
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := hS
  have hY : sc.lo < sc.Y := (h_lt_244 P₀ hP₀).trans_le (sc.exists_computable_growth_exponent P₀ hP₀).2
  have h_loc_3706 : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hn : (sc.n : ℝ) ≤ Θ := by
    have h0 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left h_loc_3706 h0
    linarith
  have h_loc_13922 : (1 : ℝ) ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have h_ne_zero_1094 : (0 : ℝ) < ϖ := by rw [hϖ]; positivity
  have h_loc_8597 : i₀ ≤ g.K := le_trans (Nat.le_add_right _ _) hK
  have h_le_7712 : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.2 ?_) h_le_5467
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_loc_8597) hlt_103.le
  have h_loc_13721 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + ⌈Real.log 2 / g.η⌉₊ := by
    intro i hfi
    have hmem := (ht i hfi).2 (log_interval_contains_upper_endpoint g i)
    rw [hϖ] at hmem
    obtain ⟨hei_109, height_linear_forms_le⟩ := hmem
    have hsplit : Real.exp ((i + 1) * g.η) = Real.exp (((i : ℝ) + 1 - i₀) * g.η) * Real.exp (i₀ * g.η) := by
      rw [← Real.exp_add]
      ring_nf
    have h_loc_1940 : 0 < Real.exp (i₀ * g.η) := Real.exp_pos _
    have h_loc_14001 : 0 < g.β * Real.exp (i₀ * g.η) := mul_pos h_ne_zero_1056 h_loc_1940
    constructor
    · by_contra hlt
      push_neg at hlt
      have h1 : ((i : ℝ) + 1 - i₀) * g.η ≤ 0 := by
        have : (i : ℝ) + 1 ≤ i₀ := by exact_mod_cast hlt
        nlinarith
      have h2 : Real.exp (((i : ℝ) + 1 - i₀) * g.η) ≤ 1 := Real.exp_le_one_iff.2 h1
      rw [hsplit] at hei_109
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 h_loc_1940.le) h_ne_zero_1056.le
      linarith
    · rw [hsplit] at height_linear_forms_le
      have h1 : Real.exp (((i : ℝ) + 1 - i₀) * g.η) < 2 := by
        by_contra has_independent_restrictions
        push_neg at has_independent_restrictions
        have := mul_le_mul_of_nonneg_right has_independent_restrictions h_loc_14001.le
        linarith
      have h2 : ((i : ℝ) + 1 - i₀) * g.η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).2 h1
      have h3 : (i : ℝ) + 1 - i₀ < Real.log 2 / g.η := (lt_div_iff₀ hlt_103).2 h2
      have h4 : (i : ℝ) + 1 < i₀ + (⌈Real.log 2 / g.η⌉₊ : ℕ) := by
        have := Nat.le_ceil (Real.log 2 / g.η)
        linarith
      have h5 : i + 1 < i₀ + ⌈Real.log 2 / g.η⌉₊ := by exact_mod_cast h4
      omega
  have hIoo : ∀ P ∈ sc.ω.S, Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) ⊆ Set.Ioo 1 ((P : ℕ) : ℝ) := by
    intro P hP μ hμ
    rw [hϖ] at hμ
    have hP := h_lt_244 P hP
    constructor
    · have : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right h_ne_zero_1056.le h_loc_13922
      linarith [hμ.1]
    · have h1 := mul_le_mul_of_nonneg_left h_le_7712 h_ne_zero_1056.le
      have h2 : 8 / 5 * (g.β * sc.T) < (g.β * sc.T) ^ 2 := by nlinarith
      linarith [hμ.2]
  refine ⟨hn, h_ne_zero_1094, fun P hP => ⟨?_, ?_, h_loc_13721⟩⟩
  · have h1 : ((r : ℕ) : ℝ) < ((P : ℕ) : ℝ) := by linarith [h_lt_244 P hP]
    exact_mod_cast h1
  · exact
      { measurable := measurable_ball_scale_1 g f
        le := ball_scale_le g hf
        index_compatibility := fun μ hμ => ball_scale_eq_zero_outside g (fun i hfi => (ht i hfi).2) hμ
        icc_subset_admissible := by
          rw [h_le_4505.1 P]
          exact hIoo P hP }

end ExtendedRiemannHypothesis_1.Full_1.PrimeMeasureIntegration
