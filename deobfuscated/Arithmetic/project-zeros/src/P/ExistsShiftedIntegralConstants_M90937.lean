module

public import P.WeightedNormMulLe_M04716
public import P.InducedFunctionCondition_M41277
public import P.RealPairingPerturbationLe_M70045
public import P.LogTwoLeIntegralCutoff_M36439

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem FiniteComplexExpansion.exists_shifted_integral_constants (D : FiniteComplexExpansion sh) (h0 : ∑ σ : G, D.exists_aeval_compatible_specialization 0 σ = 0) {γ : ℝ}
    (hγ : ¬ complex_character_condition (D.exists_aeval_compatible_specialization γ)) :
    ∃ ψ : G → ℂ, (∀ τ, ‖ψ τ‖ ≤ 1) ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ C T1 : ℝ, ∀ T u0 : ℝ, T1 ≤ T → 1 ≤ u0 →
      u0 ≤ T →
      (∀ τ, IntervalIntegrable (target γ ψ u0 T τ) volume 0 T) ∧
      (∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ, 0 < δ → δ ≤ δ0 →
        D.expansion_error T δ (target γ ψ u0 T) ≤ -(κ * integral_cutoff u0 T ^ 2) + C * (integral_cutoff u0 T + u0)) ∧
      ∀ δ, 0 < δ → δ ≤ 1 →
        D.expansion_error_measure T δ (target γ ψ u0 T) ≤ ENNReal.ofReal (C * integral_cutoff u0 T ^ 2) := by
  obtain ⟨ψ, hψ, h_ne_zero_319, h_loc_8506, C0, h_loc_5548⟩ := AnalyticMeasure_2.three_frequency_pairing_sum_bound D h0 hγ
  obtain ⟨C1, h_loc_6123, integral_finset⟩ := AnalyticMeasure_2.target_integral_le_peak_sum D γ hψ
  refine ⟨ψ, hψ, Real.pi * h_ne_zero_319, mul_pos Real.pi_pos h_loc_8506, |Real.pi * C0| + C1, 1,
    fun T u0 _ hu0 h_le_2112 => ?_⟩
  have h_loc_19033 : 0 < u0 := by linarith
  have adj_101 : 0 ≤ T := by linarith
  obtain ⟨int_109, hS⟩ := integral_finset T u0 hu0 h_le_2112
  have hB0 : 0 ≤ integral_cutoff u0 T :=
    (Real.log_nonneg one_le_two).trans (AnalyticMeasure_2.log_two_le_integral_cutoff hu0 h_le_2112)
  refine ⟨fun τ => ?_, ?_, fun δ hδ hδ1 => ?_⟩
  · have hc : ContinuousOn (fun u : ℝ => u0 / (u0 + u) * (1 + (ψ τ * cexp (γ * u * I)).re))
        (Set.uIcc 0 T) := by
      refine ContinuousOn.mul (continuousOn_const.div (continuousOn_const.add continuousOn_id)
        fun u hu => ?_) (Continuous.continuousOn (by fun_prop))
      rw [Set.uIcc_of_le adj_101] at hu
      exact (show 0 < u0 + u by linarith [hu.1]).ne'
    refine (hc.congr fun u hu => ?_).intervalIntegrable
    rw [Set.uIcc_of_le adj_101] at hu
    simp only [target, if_pos (And.intro hu.1 hu.2)]
  · obtain ⟨δ0, prime_bound_le, hδ⟩ := int_109
    refine ⟨δ0, prime_bound_le, fun δ h1 h2 => (hδ δ h1 h2).trans ?_⟩
    have hp := mul_le_mul_of_nonneg_left (h_loc_5548 u0 T h_loc_19033 adj_101) Real.pi_pos.le
    have f1 : Real.pi * C0 * (integral_cutoff u0 T + 1) ≤ |Real.pi * C0| * (integral_cutoff u0 T + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have f2 : (|Real.pi * C0| + C1) * (integral_cutoff u0 T + 1) ≤
        (|Real.pi * C0| + C1) * (integral_cutoff u0 T + u0) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e1 : Real.pi * (-(h_ne_zero_319 * integral_cutoff u0 T ^ 2) + C0 * (integral_cutoff u0 T + 1)) =
        -(Real.pi * h_ne_zero_319 * integral_cutoff u0 T ^ 2) + Real.pi * C0 * (integral_cutoff u0 T + 1) := by ring
    have e2 : (|Real.pi * C0| + C1) * (integral_cutoff u0 T + 1) =
        |Real.pi * C0| * (integral_cutoff u0 T + 1) + C1 * (integral_cutoff u0 T + 1) := by ring
    linarith
  · refine (hS δ hδ hδ1).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (sq_nonneg _)

end ExtendedRiemannHypothesis_1
