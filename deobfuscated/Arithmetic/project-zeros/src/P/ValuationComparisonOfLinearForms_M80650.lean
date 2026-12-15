module

public import P.UltrascaleModularBounds_M00699
public import P.EventuallyScaleStepBound_M67811
public import P.AdjointInvariantProjector_M93831
public import P.FiniteBallEstimate_M71805

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.FiniteMeasureSum_4

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

theorem exists_dyadic_between {X : ℝ} (hX : 1 ≤ X) : ∃ k : ℕ, X ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ 2 * X := by
  classical
  have hex : ∃ k : ℕ, X ≤ (2 : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt X (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases hk : Nat.find hex with _ | j
  · rw [pow_zero]
    linarith
  · have hlt : ¬ X ≤ (2 : ℝ) ^ j := Nat.find_min hex (by omega)
    push_neg at hlt
    rw [pow_succ]
    linarith

theorem valuation_comparison_of_linear_forms : ∀ c' : ℕ, ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ, ∀ {B x h_arg_11094 Θ : ℝ} {sc : RationalUltrascale} {h η : ℝ}
    {M : ℕ} {z : ℝ} {σ : Type} [Fintype σ] {P : σ → RootEnumerationCertificate} {m N : ℕ} {e : σ → ℕ}
    (hh : 0 < h) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 50), 1 ≤ x → ScaleStepHypotheses ce c c' B x h_arg_11094 Θ sc h η M → m ≤ sc.n →
    (∀ α, (P α).AffineRelationSystem m 0 (matrix_sequence_bound_1.integer_scale η)) → (Fintype.card σ : ℝ) ≤ Θ →
    (∀ α, 3 * sc.n * Real.log sc.Y ≤ e α * Real.log 2 ∧ e α * Real.log 2 ≤ z) →
    Θ ^ 20 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) →
    ∃ Ω : σ → ℕ, ExtendedRiemannHypothesis_1.Frame c' sc (ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 (matrix_sequence_bound_1.integer_scale η)) Θ z N (root_window_weight h η P) (fun α => 2 ^ e α) Ω := by
  intro c'
  refine ⟨0, fun ce _ => ⟨c', ?_⟩⟩
  intro B x h_arg_11094 Θ sc h η M z σ _ P m N e hh hη complex_coordinates hx hs hm hP hcard he hN hN'
  have h_lt_228 : (7 : ℝ) ≤ sc.Y := by
    obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty := by
      by_contra eva_108
      rw [Finset.not_nonempty_iff_eq_empty] at eva_108
      have h1 := sc.ω.sum_fiber_eq_sum_sigma
      rw [eva_108, Finset.sum_empty] at h1
      norm_num at h1
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast sc.ω.seven_le_mem P₀ hP₀
    exact h7.trans (sc.exists_computable_growth_exponent P₀ hP₀).2
  have h_mem_1528 : 0 < sc.Y := by linarith
  have h_loc_3706 : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le h_mem_1528]
    have := Real.exp_one_lt_d9
    linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have h_le_3732 : (1 : ℝ) ≤ h := (one_le_pow₀ pol_110).trans hs.exists_normal_closure_valuations.scale_pow_le_2
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_loc_14488 : 0 ≤ Real.log h := Real.log_nonneg h_le_3732
  have h_loc_16353 : Real.log (h * sc.T) = Real.log h + Real.log sc.T :=
    Real.log_mul (by positivity) (by positivity)
  have hch : (c' : ℝ) * Real.log (h * sc.T) ≤ sc.n := hs.mul_log_height_le_dim
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_parameter
  have hc0 : (0 : ℝ) ≤ c' := Nat.cast_nonneg c'
  have h_loc_5194 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h_loc_24771 : (sc.n : ℝ) ≤ sc.n * Real.log sc.Y := by nlinarith
  obtain ⟨k, val_151, valuation_condition_of_analytic_hypotheses⟩ := exists_dyadic_between (one_le_pow₀ pol_110 : (1 : ℝ) ≤ sc.T ^ c')
  have ten_101 : ∀ α, sc.Y ^ (3 * sc.n) ≤ (2 : ℝ) ^ e α := by
    intro α
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith [(he α).1]
  have htwo : 2 * sc.T ^ c' ≤ sc.Y ^ (3 * sc.n) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    nlinarith
  have h_loc_15038 : ∀ α, k ≤ e α := fun α =>
    (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp ((valuation_condition_of_analytic_hypotheses.trans htwo).trans (ten_101 α))
  have hsplit : ∀ α, ((2 ^ e α : ℕ) : ℝ) = (2 : ℝ) ^ k * ((2 ^ (e α - k) : ℕ) : ℝ) := by
    intro α
    push_cast
    rw [← pow_add, Nat.add_sub_cancel' (h_loc_15038 α)]
  have hβ : (ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 (matrix_sequence_bound_1.integer_scale η)).β = h := by
    simp [ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.interval_ball_data]
  refine ⟨fun α => 2 ^ (e α - k), hcard, hN, hN', fun α => (ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.finite_ball_estimate (P α) (hP α) hh hη complex_coordinates).2.2.1,
    fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · beta_reduce
    rw [hβ]
    have hq : sc.Y ^ sc.n * (h * sc.T) ^ c' ≤ sc.Y ^ (3 * sc.n) := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast
      nlinarith
    push_cast
    exact hq.trans (ten_101 α)
  · beta_reduce
    push_cast
    rw [Real.log_pow]
    exact (he α).2
  · exact pow_dvd_pow 2 (Nat.sub_le _ _)
  · beta_reduce
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right val_151 (by positivity)
  · beta_reduce
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right valuation_condition_of_analytic_hypotheses (by positivity)

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.FiniteMeasureSum_4
