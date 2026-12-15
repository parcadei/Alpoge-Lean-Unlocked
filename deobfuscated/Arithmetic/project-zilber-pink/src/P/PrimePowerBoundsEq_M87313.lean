module

public import P.PeriodUniformization_M53389

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

theorem restrict_eq_self_of_support (hW : pri_102) {p : ℕ} {γ : ℝ → ℝ≥0} (hs : ∀ μ, γ μ ≠ 0 → 1 < μ ∧ μ < p) :
    mat_100 p γ = γ := by
  funext μ
  unfold mat_100
  rw [hW.1 p]
  by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
  · exact Set.indicator_of_mem hμ γ
  · rw [Set.indicator_of_notMem hμ]
    by_contra h
    exact hμ (hs μ (Ne.symm h))

theorem integral_inv_mul {p : ℕ} [Fact p.Prime] (g : ℝ → ℝ) :
    ∫ μ, g μ ∂PrimeLocalAnalysis.rea_101 p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ := by
  have hm : PrimeLocalAnalysis.rea_101 p = (MeasureTheory.volume.restrict (Set.Ico (1 : ℝ) p)).withDensity
      (fun μ => ((Real.toNNReal μ⁻¹ : ℝ≥0) : ENNReal)) := rfl
  rw [hm, integral_withDensity_eq_integral_smul (f := fun μ : ℝ => Real.toNNReal μ⁻¹)
    (measurable_real_toNNReal.comp measurable_inv)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
  have hμ0 : 0 ≤ μ⁻¹ := inv_nonneg.2 (zero_le_one.trans hμ.1)
  simp [NNReal.smul_def, Real.coe_toNNReal _ hμ0]

theorem integral_div_1 {p : ℕ} {f : ℝ → ℝ} (hf : ∀ μ, μ ∉ Set.Ioo (1 : ℝ) p → f μ = 0) :
    ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * f μ = ∫ μ in Set.Ioi (0 : ℝ), f μ / μ := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ico,
    ← MeasureTheory.integral_indicator measurableSet_Ioi]
  congr 1
  funext μ
  by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
  · rw [Set.indicator_of_mem (Set.Ioo_subset_Ico_self hμ),
      Set.indicator_of_mem (show μ ∈ Set.Ioi (0 : ℝ) from lt_trans one_pos hμ.1), div_eq_inv_mul]
  · simp only [Set.indicator, hf μ hμ, mul_zero, zero_div, ite_self]

theorem integral_ioo_eq_integral_ioi_of_support {p : ℕ} {f : ℝ → ℝ} (hf : ∀ μ, μ ∉ Set.Ioo (1 : ℝ) p → f μ = 0) :
    ∫ μ in Set.Ioo (1 : ℝ) p, f μ = ∫ μ in Set.Ioi (0 : ℝ), f μ := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
    ← MeasureTheory.integral_indicator measurableSet_Ioi]
  congr 1
  funext μ
  by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
  · rw [Set.indicator_of_mem hμ, Set.indicator_of_mem (show μ ∈ Set.Ioi (0 : ℝ) from lt_trans one_pos hμ.1)]
  · simp only [Set.indicator, hf μ hμ, ite_self]

theorem prime_power_bounds_eq (hW : pri_102) {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ]
    (b : σ → ℕ → ℝ → ℝ≥0) (hb : ∀ α, nonnegative_function_family_bound n (b α)) (hs : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p) :
    prime_power_weight_bound p n b = family_scale n b ∧ prime_family_estimate_2 p n b = sum_weight_family_integrals n b := by
  have hc : ∀ α m, mat_100 p (b α m) = b α m := fun α m => restrict_eq_self_of_support hW (hs α m)
  have hz : ∀ α m μ, μ ∉ Set.Ioo (1 : ℝ) p → b α m μ = 0 := by
    intro α m μ hμ
    by_contra h
    exact hμ (hs α m μ h)
  refine ⟨?_, ?_⟩
  · unfold prime_power_weight_bound family_scale Cone.sum_100 profile_comparison
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun m _ => ?_
    rw [hc, Ari_102.Pri_101.pri_101, integral_inv_mul]
    refine integral_div_1 fun μ hμ => ?_
    simp [hz α m μ hμ]
  · unfold prime_family_estimate_2 sum_weight_family_integrals Cone.paired_integrals_eq_diagonal weight_family_integral
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun m _ => ?_
    rw [hc, Ari_102.Pri_101.prime_profile_value, integral_inv_mul]
    refine integral_div_1 fun μ hμ => ?_
    simp [hz α m μ hμ]

theorem projective_pairing_eq_of_support (hW : pri_102) {p n : ℕ} [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) (ha : nonnegative_function_family_bound n a)
    (hc : nonnegative_function_family_bound n c) (is_unit_of_invertible_change : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < p) (hcs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < p) :
    projective_profile_pairing p n a c = profile_comparison_1 n a c := by
  unfold projective_profile_pairing profile_comparison_1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hW.1 p]
  refine integral_ioo_eq_integral_ioi_of_support fun μ hμ => ?_
  have h1 : a m μ = 0 := by
    by_contra h
    exact hμ (is_unit_of_invertible_change m μ h)
  have h2 : c m μ = 0 := by
    by_contra h
    exact hμ (hcs m μ h)
  simp [h1, h2]

end com_125
