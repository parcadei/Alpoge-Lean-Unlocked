module
public import P.SquareCornerBounds_M67794

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticDistribution_2

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem coordinate_weight_estimate {ω : indexed_polynomial_family_parameter_condition} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ}
    (hw : NumberFieldApproximationData ω n k f β₀ h η) {β : Fin N × Fin k × Fin M} {j : ℕ} {μ : ℝ}
    (hb : coordinate_weight_family (n := k) f h η β j μ ≠ 0) : 2 * μ ≤ 3 * h := by
  obtain ⟨hh, hη, -, -, h_mem_156, hβ₀, -, -⟩ := hw
  unfold coordinate_weight_family RootEnumerationCertificate.concatenate_intervals RootEnumerationCertificate.exists_refined_invariant_approximation at hb
  by_cases hμ : 0 < μ
  · rw [if_pos hμ] at hb
    by_cases hj : j < f β.1 (⌈Real.log (μ / h) / η⌉ - 1) - (β.2.1 : ℕ)
    · have hf : f β.1 (⌈Real.log (μ / h) / η⌉ - 1) ≠ 0 := by omega
      obtain ⟨-, hK⟩ := (h_mem_156 β.1).2 _ hf
      have h1 : Real.log (μ / h) / η ≤ ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1 := by
        push_cast
        linarith [Int.le_ceil (Real.log (μ / h) / η)]
      have h2 : Real.log (μ / h) ≤ 1 / 100 := by
        have h3 : Real.log (μ / h) ≤ (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η := by
          rwa [div_le_iff₀ hη] at h1
        linarith
      by_contra hc
      push_neg at hc
      have hq : 0 < μ / h := div_pos hμ hh
      have h4 := Real.one_sub_inv_le_log_of_pos hq
      have h5 : (μ / h)⁻¹ < 2 / 3 := by
        rw [inv_div, div_lt_iff₀ hμ]
        linarith
      linarith
    · rw [if_neg hj] at hb
      exact absurd rfl hb
  · rw [if_neg hμ] at hb
    exact absurd rfl hb

theorem denominator_growth_of_scaled_sign_order {ω : indexed_polynomial_family_parameter_condition} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hw : NumberFieldApproximationData ω n k f β₀ h η)
    (c₀ : ℝ≥0) (r : ℕ) (β : Fin N × Fin k × Fin M) (p : ℕ) :
    PrimeMeasureTheory.denominator_growth_condition p (c₀ • indexed_sign_order (n := k) f h η r h β) := by
  intro i j μ _
  simp only [Pi.smul_apply, indexed_sign_order, sign_order_of_profiles, smul_eq_mul]
  by_cases hb : coordinate_weight_family (n := k) f h η β j μ = 0
  · simp [hb]
  · gcongr
    all_goals first
      | (have hμ := coordinate_weight_estimate hw hb
         have hh : 0 < h := hw.1
         rw [sub_nonneg, div_le_one (by positivity)]
         exact hμ)
      | (have hs : (((i.succ : Fin (r + 1)) : ℕ) : ℝ) = ((i : ℕ) : ℝ) + 1 := by simp
         simp only [PrimeMeasureTheory.lie_representation_of_adjoint_generation, Fin.coe_castSucc]
         linarith)

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticDistribution_2
