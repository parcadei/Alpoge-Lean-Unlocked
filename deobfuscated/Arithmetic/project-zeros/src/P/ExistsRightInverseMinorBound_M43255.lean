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

theorem exi_138 (hH : galois_field_measure_condition) : ∀ c' : ℕ, ∃ h_arg_3977 C₀ : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ, ∀ {B x h_arg_11094 Θ : ℝ}
    {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {M : ℕ} {z : ℝ} {σ : Type} {P : σ → RootEnumerationCertificate} {m : ℕ} {e : σ → ℕ},
    1 ≤ x → ScaleStepHypotheses ce c C₀ B x h_arg_11094 Θ sc h η M → m ≤ sc.n → (∀ α, (P α).AffineRelationSystem m 0 (matrix_sequence_bound_1.integer_scale η)) → z ≤ h_arg_11094 →
    (∀ α, 3 * sc.n * Real.log sc.Y ≤ e α * Real.log 2 ∧ e α * Real.log 2 ≤ z) →
    (∀ α, ((2 ^ e α : ℕ) : ℝ) * (h * sc.T) ^ c' ≤ ((2 ^ (e α + 2 * sc.n) : ℕ) : ℝ)) ∧
      (∀ α, Real.log ((2 ^ (e α + 2 * sc.n) : ℕ) : ℝ) + z ≤ sc.T / 2) ∧
      ∀ α (Q : ℕ) [NeZero Q], 2 ^ (e α + 2 * sc.n) ≤ Q → Q ≤ 2 ^ (e α + 2 * sc.n) * 2 ^ e α →
        Nonempty (w.InvariantPairApproximation sc Q (root_window_weight h η P α)) := by
  intro c'
  obtain ⟨h_arg_3977, C₀, hs⟩ := eventually_scale_step_bound hH
  refine ⟨h_arg_3977, C₀, fun ce hce => ?_⟩
  obtain ⟨cs, hcs⟩ := hs ce hce
  refine ⟨max cs (max c' 2), ?_⟩
  intro B x h_arg_11094 Θ w sc h η M z σ P m e hx st hm hP hz he
  have hc1 : cs ≤ max cs (max c' 2) := le_max_left _ _
  have nor_101 : c' ≤ max cs (max c' 2) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hc3 : 2 ≤ max cs (max c' 2) := le_trans (le_max_right _ _) (le_max_right _ _)
  have sup := (hcs (w := w) (U := sc.T / 4) hx (ScaleStepHypotheses.mono hx hc1 le_rfl le_rfl st) hm le_rfl).1
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_loc_6446 : x ^ 2 ≤ sc.T := (pow_le_pow_right₀ hx hc3).trans st.exists_normal_closure_valuations.hundred_le_thirtieth_power
  have h_le_8727 : x ≤ sc.T / 10 := by
    by_contra H
    push_neg at H
    have h1 : sc.T / 10 * (sc.T / 10) < x * x := mul_lt_mul'' H H (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hT (show (0 : ℝ) ≤ sc.T by linarith)]
  have hn : (sc.n : ℝ) ≤ sc.T / 10 + 1 := by
    have h1 : (sc.n : ℝ) ≤ (⌈x⌉₊ : ℝ) := by exact_mod_cast st.exists_normal_closure_valuations.scale_error_le_fourth_pow
    have h2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have h_loc_7234 : (100 : ℝ) ≤ Θ := st.step.ge
  have h_le_1350 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ (by linarith) hc3).trans st.step.pow_le
  have hΘ : Θ ≤ sc.T / 100 := by
    nlinarith [mul_le_mul_of_nonneg_right h_loc_7234 (show (0 : ℝ) ≤ Θ by linarith)]
  have h_mem_2028 : h_arg_11094 ≤ sc.T / 100 := st.theta_lower_bound.trans hΘ
  have exc_100 := Real.log_two_gt_d9
  have h_loc_11107 := Real.log_two_lt_d9
  have hlo_200 : (0 : ℝ) ≤ Real.log 2 := by linarith
  have hnl : (sc.n : ℝ) * Real.log 2 ≤ (sc.T / 10 + 1) * 0.6931471808 :=
    mul_le_mul hn h_loc_11107.le hlo_200 (by linarith)
  have h_le_8807 : (0 : ℝ) ≤ (sc.n : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) hlo_200
  have h_le_3732 : (1 : ℝ) ≤ h := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans st.exists_normal_closure_valuations.scale_pow_le_2
  have h_loc_16353 : 0 < h * sc.T := mul_pos (by linarith) (by linarith)
  have h_le_2736 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg (by nlinarith)
  have h_loc_6340 : (c' : ℝ) * Real.log (h * sc.T) ≤ sc.n := by
    have h1 : (c' : ℝ) ≤ ((max cs (max c' 2) : ℕ) : ℝ) := by exact_mod_cast nor_101
    nlinarith [st.mul_log_height_le_dim]
  have exh_100 : ∀ k : ℕ, Real.log (((2 ^ k : ℕ) : ℝ)) = k * Real.log 2 := by
    intro k
    push_cast
    rw [Real.log_pow]
  refine ⟨fun α => ?_, fun α => ?_, ?_⟩
  · have hp : (h * sc.T) ^ c' ≤ (2 : ℝ) ^ (2 * sc.n) := by
      rw [← Real.log_le_log_iff (pow_pos h_loc_16353 _) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ Real.log 2 by linarith)
        (Nat.cast_nonneg sc.n : (0 : ℝ) ≤ sc.n)]
    push_cast
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  · obtain ⟨h1, h2⟩ := he α
    rw [exh_100]
    push_cast
    nlinarith
  · intro α Q _ h_loc_3705 h_le_3344
    obtain ⟨h1, h2⟩ := he α
    have h_lt_421 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have hlo : Real.log ((2 ^ (e α + 2 * sc.n) : ℕ) : ℝ) ≤ Real.log Q :=
      Real.log_le_log (by positivity) (by exact_mod_cast h_loc_3705)
    have hhi : Real.log Q ≤ Real.log ((2 ^ (e α + 2 * sc.n + e α) : ℕ) : ℝ) :=
      Real.log_le_log h_lt_421 (by rw [pow_add]; exact_mod_cast h_le_3344)
    rw [exh_100] at hlo hhi
    push_cast at hlo hhi
    exact (sup (P α) (hP α)).1 Q (by nlinarith) (by nlinarith)

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.FiniteMeasureSum_4
