module

public import P.RationalMatrixAlgebraConditions_M09698

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

private theorem exists_integer_with_log_bounds (c' : ℕ) {T Θ valuation_range : ℝ} (hΘ : 100 ≤ Θ)
    (ten_101 : Θ ^ (4000 * (c' + 1)) ≤ T) (hR : 1 ≤ valuation_range) (exh_100 : Real.log valuation_range ≤ Θ ^ 2) :
    ∃ Q : ℕ, 1 ≤ Q ∧ valuation_range * T ^ c' ≤ Q ∧ T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ T ^ (1 / 1000 : ℝ) / 2 := by
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have pol_110 : 1 ≤ T := le_trans (one_le_pow₀ h_le_5806) ten_101
  have adj_101 : 0 < T := by linarith
  set s := T ^ (1 / 2000 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos adj_101 _
  have h_loc_22141 : Θ ^ (2 * (c' + 1)) ≤ s := by
    have h1 : (Θ ^ (2 * (c' + 1))) ^ (2000 : ℕ) ≤ T := by
      rw [← pow_mul]; convert ten_101 using 2; ring
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ ((2000 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at h2
    rw [hs]; convert h2 using 2; norm_num
  have galois_compatibility_of_surjective_hom : (4000 : ℝ) * (c' + 1) ≤ s := by
    have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 9999) (c' + 1)
    have h_loc_18083 : (10000 : ℝ) ^ (c' + 1) ≤ Θ ^ (2 * (c' + 1)) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by nlinarith) _
    norm_num at hb
    have hc : (0 : ℝ) ≤ c' := Nat.cast_nonneg _
    nlinarith
  have h_le_1350 : Θ ^ 2 ≤ s := le_trans (pow_le_pow_right₀ h_le_5806 (by omega)) h_loc_22141
  have h_loc_23497 : Real.log s ≤ s := by linarith [Real.log_le_sub_one_of_pos hs0]
  have h_loc_3903 : Real.log T = 2000 * Real.log s := by
    rw [hs, Real.log_rpow adj_101]; ring
  have hc : (0 : ℝ) ≤ c' := Nat.cast_nonneg _
  set B := s * (1 + 2000 * c') with hB
  set X := max (valuation_range * T ^ c') (Real.exp s) with hX
  have hX1 : 1 ≤ X := le_max_of_le_right (Real.one_le_exp hs0.le)
  have hXB : X ≤ Real.exp B := by
    refine max_le ?_ (Real.exp_le_exp.mpr (by nlinarith))
    have hlo_118 : 0 < valuation_range := by linarith
    have e1 : valuation_range * T ^ c' = Real.exp (Real.log valuation_range + c' * Real.log T) := by
      rw [Real.exp_add, Real.exp_log hlo_118, Real.exp_nat_mul, Real.exp_log adj_101]
    rw [e1, Real.exp_le_exp, h_loc_3903]
    nlinarith
  have h_le_1874 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
  have h_le_3344 : (⌈X⌉₊ : ℝ) ≤ 2 * X := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ X); linarith
  have h_lt_421 : (0 : ℝ) < ⌈X⌉₊ := by linarith
  refine ⟨⌈X⌉₊, ?_, le_trans (le_max_left _ _) h_le_1874, ?_, ?_⟩
  · exact_mod_cast (le_trans hX1 h_le_1874)
  · rw [← Real.log_exp s]
    exact Real.log_le_log (Real.exp_pos s) (le_trans (le_max_right _ _) h_le_1874)
  · have det_eq_weight_two_minor : T ^ (1 / 1000 : ℝ) = s ^ 2 := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; norm_num
    have hl : Real.log (⌈X⌉₊ : ℝ) ≤ Real.log 2 + B := by
      calc Real.log (⌈X⌉₊ : ℝ) ≤ Real.log (2 * Real.exp B) :=
            Real.log_le_log h_lt_421 (by linarith)
        _ = Real.log 2 + B := by rw [Real.log_mul (by norm_num) (Real.exp_pos B).ne', Real.log_exp]
    have exc_100 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [det_eq_weight_two_minor]
    have hm := mul_le_mul_of_nonneg_left galois_compatibility_of_surjective_hom hs0.le
    nlinarith

theorem common_modulus_uniform_estimate (hH : galois_field_measure_condition) (c' : ℕ) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset),
    RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    (∀ (α : NormalizedWeightCoordinates κ m) (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q →
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.InvariantPairApproximation sc Q (normalized_ball_weight g i₀ kl linear_approximation_filter α))) →
    ∀ valuation_range : ℝ, 1 ≤ valuation_range → Real.log valuation_range ≤ Θ ^ 2 →
    ∃ (Q : ℕ) (_ : NeZero Q), valuation_range * sc.T ^ c' ≤ Q ∧ Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 ∧
      Nonempty (∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc Q (normalized_ball_weight g i₀ kl linear_approximation_filter α)) := by
  refine ⟨0, 4000 * (c' + 1), ?_⟩
  intro w sc g _ ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter hS h_cont_47 valuation_range hR exh_100
  obtain ⟨Q, h_loc_3705, hQR, h_loc_8283, h_le_947⟩ := exists_integer_with_log_bounds c' hS.hundred_le_theta hS.theta_pow_le_scale hR exh_100
  have : NeZero Q := ⟨by omega⟩
  have h_loc_18580 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith [sc.hundred_le_thirtieth_power]) _
  have h_le_3589 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  exact ⟨Q, inferInstance, hQR, h_le_947, ⟨fun α => (h_cont_47 α Q h_loc_8283 h_le_3589).some⟩⟩

end ExtendedRiemannHypothesis_1.Filter
