module

public import P.PadicCoefficientPrecompEquiv_M65327
public import P.SeparatedScaleBounds_M23067
public import P.ExistsUniformUltrafilterBound_M74842

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.LieSubalgebraReduction

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

theorem exists_family_scaling_bound : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → RootEnumerationCertificate} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ hle_112 : ℝ}
    (κ : ℝ≥0),
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.e ≤ (sc.T ^ c)⁻¹ → finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AffineRelationSystem m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → FiniteIndexData.SeparatedScaleBounds S S₁ hle_112 → κ * R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → κ * D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ κ → κ ≤ 100 → (∀ α j k, κ * P α j k ≤ 1) →
    ∀ s : RationalBoxApproximation w sc h η P q D R o ε,
      ∃ s' : RationalBoxApproximation w sc h η (scale_root_certificates_2 κ P) q (κ * D + S₁ ^ 6 * Real.log S) (κ * R + hle_112) (κ * o + hle_112)
          (κ * ε + o₁ sc),
        s'.y = s.y.smul κ ∧ ∀ δ : ℝ, prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η P) s.y lo U δ →
          prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (scale_root_certificates_2 κ P)) s'.y lo (U - 10 * Real.log sc.T) (κ * δ + o₁ sc) := by
  obtain ⟨c, hc⟩ := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.exists_uniform_ultrafilter_bound
  refine ⟨c, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ hle_112 κ hT he hSup hP bounded_integral_weighted_coeff hz coordinate_height_bound_one hcard hr hR h_loc_11165
    hD hq hlo h_loc_6987 h_cont_80 hU h1 h_loc_18083 h_loc_21640 s
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.power_lower_bound
  have hS : (100 : ℝ) ≤ S := hr.bound_refl
  have h_le_1469 : (1 : ℝ) ≤ κ := by exact_mod_cast h1
  have h_loc_9809 : (κ : ℝ) ≤ 100 := by exact_mod_cast h_loc_18083
  have hR' : R ≤ S₁ / 2 := by
    rcases le_or_gt 0 R with h0 | h0
    · nlinarith
    · linarith
  have hD' : D ≤ S / 10 ^ 10 := by
    rcases le_or_gt 0 D with h0 | h0
    · nlinarith
    · have : (0 : ℝ) ≤ S / 10 ^ 10 := by positivity
      linarith
  have h_loc_852 : ∀ α, (scale_root_certificates_2 κ P α).AffineRelationSystem m k₀ k₁ := by
    intro α
    obtain ⟨h_loc_21736, h2', h_loc_24669, h_loc_2751⟩ := hP α
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k a b hab
      show κ * P α b k ≤ κ * P α a k
      exact mul_le_mul_of_nonneg_left (h_loc_21736 k hab) (by positivity)
    · intro j k
      exact h_loc_21640 α j k
    · intro j k hj
      show κ * P α j k = 0
      rw [h_loc_24669 j k hj, mul_zero]
    · intro j k eva_108
      refine h_loc_2751 j k fun h0 => eva_108 ?_
      show κ * P α j k = 0
      rw [h0, mul_zero]
  have h_loc_18710 : (κ : ℝ) ≤ S₁ := by linarith
  have h_le_4833 : 1 + (κ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h_le_4474 : ((10 : ℝ) ^ (5000 : ℕ)) ^ (1 / 100 : ℝ) = (10 : ℝ) ^ (50 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      norm_num
    have hle := Real.rpow_le_rpow (by positivity) hT.1 (by norm_num : (0 : ℝ) ≤ 1 / 100)
    rw [h_le_4474] at hle
    have h_loc_15372 : (101 : ℝ) ≤ (10 : ℝ) ^ (50 : ℕ) := by norm_num
    linarith
  exact hc κ hT he hSup hP bounded_integral_weighted_coeff hz coordinate_height_bound_one hcard hr hR' h_loc_11165 hD' hq hlo h_loc_6987 hU h_loc_852 h_loc_18710 h_le_4833 h_cont_80 s

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.LieSubalgebraReduction
