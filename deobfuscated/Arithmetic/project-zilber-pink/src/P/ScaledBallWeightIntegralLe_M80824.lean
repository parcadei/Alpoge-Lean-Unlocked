module
public import P.RelativeDifferentialPointData_M26888
public import P.LogarithmicParameterBound_M85450

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace com_125.Field.Quantitative_1.subspace_bound_condition

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GlobalMeasure_2

theorem scaled_ball_weight_of_ne_zero (g : FiniteSetWithZeroAndFinset) (iA : ℕ) (Q : ℝ) {m : ℕ} (hm : m ≠ 0) (μ : ℝ) :
    scaled_ball_weight g iA Q m μ = 0 := by
  simp [scaled_ball_weight, FiniteSetWithZeroAndFinset.ball_pair_weight, hm]

theorem integral_scaled_ball_weight_le (g : FiniteSetWithZeroAndFinset) (iA n : ℕ) {Q : ℝ} (hQ : 1 ≤ Q) :
    weight_family_integral n (scaled_ball_weight g iA Q) ≤ Q := by
  obtain ⟨-, -, hle, hsupp⟩ := log_sub_le_weight_integral g iA hQ
  set lo := ball_scale g (iA + 1) with hlo
  set hi := ball_scale g iA * Q * Real.exp (-g.η) with hhi
  have hb := g.beta_condition
  have hle_130 : 0 < lo := mul_pos hb (Real.exp_pos _)
  have h_ne_zero_368 : (0 : ℝ) ≤ Q := by linarith
  have h_le_7415 : hi ≤ lo * Q := by
    have h1 : Real.exp ((iA : ℝ) * g.η) * Real.exp (-g.η) ≤ Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith [g.inv_sq_pos]
    have h_loc_24222 : 0 ≤ g.β * Q := mul_nonneg hb.le h_ne_zero_368
    simp only [hhi, hlo, ball_scale]
    calc g.β * Real.exp ((iA : ℝ) * g.η) * Q * Real.exp (-g.η)
        = g.β * Q * (Real.exp ((iA : ℝ) * g.η) * Real.exp (-g.η)) := by ring
      _ ≤ g.β * Q * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) := mul_le_mul_of_nonneg_left h1 h_loc_24222
      _ = g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) * Q := by ring
  set G : ℝ → ℝ := (Set.Ioc lo hi).indicator (fun _ => lo⁻¹) with h_loc_7129
  have hne_106 : ∀ μ, 0 ≤ G μ := fun μ => Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr hle_130.le) μ
  have hnn : ∀ μ, 0 ≤ (scaled_ball_weight g iA Q 0 μ : ℝ) / μ := by
    intro μ
    by_cases h0 : scaled_ball_weight g iA Q 0 μ = 0
    · simp [h0]
    · have hμ : 0 < μ := hle_130.trans (hsupp 0 μ h0).1
      exact div_nonneg (NNReal.coe_nonneg _) hμ.le
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ μ, (scaled_ball_weight g iA Q 0 μ : ℝ) / μ ≤ G μ := by
    intro μ
    by_cases h0 : scaled_ball_weight g iA Q 0 μ = 0
    · simpa [h0] using hne_106 μ
    · obtain ⟨h1, h2⟩ := hsupp 0 μ h0
      have hμ : 0 < μ := hle_130.trans h1
      have hmem : μ ∈ Set.Ioc lo hi := ⟨h1, h2⟩
      rw [h_loc_7129, Set.indicator_of_mem hmem]
      have ha : (scaled_ball_weight g iA Q 0 μ : ℝ) ≤ 1 := by exact_mod_cast hle 0 μ
      calc (scaled_ball_weight g iA Q 0 μ : ℝ) / μ ≤ 1 / μ := div_le_div_of_nonneg_right ha hμ.le
        _ ≤ 1 / lo := one_div_le_one_div_of_le hle_130 h1.le
        _ = lo⁻¹ := one_div lo
  have h_mem_879 : Integrable G := by
    rw [h_loc_7129]
    exact (integrableOn_const (by simp [Real.volume_Ioc])).integrable_indicator measurableSet_Ioc
  have h_loc_25061 : ∫ μ, G μ = volume.real (Set.Ioc lo hi) * lo⁻¹ := by
    rw [h_loc_7129, integral_indicator_const _ measurableSet_Ioc, smul_eq_mul]
  have hvol : volume.real (Set.Ioc lo hi) ≤ lo * Q := by
    rw [Real.volume_real_Ioc]
    exact max_le (by linarith) (mul_nonneg hle_130.le h_ne_zero_368)
  have h_loc_19107 : ∫ μ in Set.Ioi (0 : ℝ), (scaled_ball_weight g iA Q 0 μ : ℝ) / μ ≤ Q := by
    calc ∫ μ in Set.Ioi (0 : ℝ), (scaled_ball_weight g iA Q 0 μ : ℝ) / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), G μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall hnn) h_mem_879.integrableOn
            (Filter.Eventually.of_forall exists_ad_nilpotent_eigenvector_of_row_pairings)
      _ ≤ ∫ μ, G μ := setIntegral_le_integral h_mem_879 (Filter.Eventually.of_forall hne_106)
      _ = volume.real (Set.Ioc lo hi) * lo⁻¹ := h_loc_25061
      _ ≤ lo * Q * lo⁻¹ := mul_le_mul_of_nonneg_right hvol (inv_nonneg.mpr hle_130.le)
      _ = Q := by field_simp
  unfold weight_family_integral
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using h_ne_zero_368
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
    · exact h_loc_19107
    · intro m _ hm
      simp [scaled_ball_weight_of_ne_zero g iA Q hm]

end GlobalMeasure_2

namespace GlobalMeasure_4

theorem scaled_ball_weight_integral_le {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ) (α : κ) :
    weight_family_integral sc.n (scaled_ball_weight g (K.iA α) (padic_place_weight p)) ≤ measure_eq_2 := by
  obtain ⟨-, h_loc_3705, h_loc_21966, -⟩ := ArithmeticMeasures_2.logarithmic_parameter_bound_1 K
  exact (GlobalMeasure_2.integral_scaled_ball_weight_le g (K.iA α) sc.n h_loc_3705).trans h_loc_21966

end GlobalMeasure_4

end com_125.Field.Quantitative_1.subspace_bound_condition
