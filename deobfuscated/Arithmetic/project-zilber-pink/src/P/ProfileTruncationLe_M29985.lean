module
public import P.ErrorBoundTransform_M77087
public import P.ExistsExponentialCountingParameters_M52070
public import P.PowMulMemOfSpanMulLe_M06631

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace com_125.MeasuredLinearIndependence
open Ari_102 Ari_102.PrimeLocalAnalysis

theorem profile_truncation_le (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : error_bound_transform k f μ ≤ f μ :=
  max_le tsub_le_self (half_le_self (f μ).2)

theorem measurable_indexed_transform (k : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) : Measurable (error_bound_transform k f) := by
  have hc : Continuous fun q : ℝ≥0 × ℝ => max (q.1 - Real.toNNReal q.2 / k) (q.1 / 2) := by fun_prop
  exact hc.measurable.comp (hf.prodMk measurable_id)

variable {p : ℕ} [Fact p.Prime]

theorem measurable_bounded_error_transform (k : ℕ) {f : ℝ → ℝ≥0} (hf : measurable_bounded_on_fundamental_interval p f) : measurable_bounded_on_fundamental_interval p (error_bound_transform k f) := by
  refine ⟨measurable_indexed_transform k hf.1, ?_⟩
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨C, by rintro _ ⟨μ, hμ, rfl⟩; exact (profile_truncation_le k f μ).trans (hC ⟨μ, hμ, rfl⟩)⟩

theorem measurable_bounded_sub_error_transform (k : ℕ) {f : ℝ → ℝ≥0} (hf : measurable_bounded_on_fundamental_interval p f) : measurable_bounded_on_fundamental_interval p (f - error_bound_transform k f) :=
  hf.fg_adjoin_and_is_transcendence_basis (measurable_indexed_transform k hf.1)

theorem error_transform_pointwise_identity (k : ℕ) (f : ℝ → ℝ≥0) {μ : ℝ} (hμ : 0 < μ) :
    (k : ℝ) ^ 2 * (((f μ : ℝ) - error_bound_transform k f μ) * (2 * (error_bound_transform k f μ : ℝ) - f μ)) =
      k * (μ * (2 * (error_bound_transform k f μ : ℝ) - f μ)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have key : 2 * (error_bound_transform k f μ : ℝ) - f μ = 0 ∨ (f μ : ℝ) - error_bound_transform k f μ = μ / k := by
    unfold error_bound_transform
    rcases le_total (f μ - Real.toNNReal μ / k) (f μ / 2) with h | h
    · left
      rw [max_eq_right h]
      push_cast
      ring
    · rw [max_eq_left h]
      by_cases hle : Real.toNNReal μ / k ≤ f μ
      · right
        rw [NNReal.coe_sub hle]
        push_cast [Real.coe_toNNReal _ hμ.le]
        ring
      · left
        have h0 : f μ - Real.toNNReal μ / k = 0 := tsub_eq_zero_of_le (le_of_not_ge hle)
        rw [h0] at h ⊢
        have eq_zero_of_rat_mul_integral : f μ = 0 := by
          have : f μ / 2 = 0 := le_antisymm h (by positivity)
          simpa using this
        simp [eq_zero_of_rat_mul_integral]
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  rcases key with h | h
  · rw [h]
    ring
  · rw [h]
    field_simp

theorem integral_real_line_measure (g : ℝ → ℝ) :
    ∫ μ, g μ ∂rea_101 p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ := by
  have hm : rea_101 p = (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity
      (fun μ => ((Real.toNNReal μ⁻¹ : ℝ≥0) : ENNReal)) := rfl
  rw [hm, integral_withDensity_eq_integral_smul (f := fun μ : ℝ => Real.toNNReal μ⁻¹)
    (by exact measurable_real_toNNReal.comp measurable_inv)]
  refine setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
  have hμ0 : 0 ≤ μ⁻¹ := inv_nonneg.2 (zero_le_one.trans hμ.1)
  simp [NNReal.smul_def, Real.coe_toNNReal _ hμ0]

theorem squared_error_integral_eq (k : ℕ) {f : ℝ → ℝ≥0} (hf : measurable_bounded_on_fundamental_interval p f) :
    (k : ℝ) * ((k : ℝ) * ∫ μ, (f μ : ℝ) * error_bound_transform k f μ ∂rea_101 p) -
        (k : ℝ) ^ 2 * (∫ μ, (error_bound_transform k f μ : ℝ) ^ 2 ∂rea_101 p + ∫ μ, ((f - error_bound_transform k f) μ : ℝ) ^ 2 ∂rea_101 p) =
      k * ∫ μ in Set.Ico (1 : ℝ) p, (2 * (error_bound_transform k f μ : ℝ) - f μ) := by
  have he := measurable_bounded_error_transform k hf
  have hr := measurable_bounded_sub_error_transform k hf
  have h0 := Ari_102.Pri_101.OrthogonalIdempotentDecomposition_1.measure_compl_fundamental_interval (p := p)
  have ist_101 : Integrable (fun μ => (f μ : ℝ) * error_bound_transform k f μ) (rea_101 p) := ContinuousMeasureTheory_1.int_101 hf he h0
  have ite_101 : Integrable (fun μ => (error_bound_transform k f μ : ℝ) ^ 2) (rea_101 p) := by
    simpa [sq] using ContinuousMeasureTheory_1.int_101 he he h0
  have ite_102 : Integrable (fun μ => ((f - error_bound_transform k f) μ : ℝ) ^ 2) (rea_101 p) := by
    simpa [sq] using ContinuousMeasureTheory_1.int_101 hr hr h0
  rw [← integral_add ite_101 ite_102, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  have derivation_coordinate_eq_sum : Integrable (fun a => (k : ℝ) * ((k : ℝ) * ((f a : ℝ) * error_bound_transform k f a))) (rea_101 p) :=
    (ist_101.const_mul _).const_mul _
  have deriv_eq_sub_base_value : Integrable (fun a => (k : ℝ) ^ 2 * ((error_bound_transform k f a : ℝ) ^ 2 + ((f - error_bound_transform k f) a : ℝ) ^ 2))
      (rea_101 p) := (ite_101.add ite_102).const_mul _
  rw [← integral_sub derivation_coordinate_eq_sum deriv_eq_sub_base_value, integral_real_line_measure, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
  have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
  have hsub : ((f - error_bound_transform k f) μ : ℝ) = f μ - error_bound_transform k f μ := by
    rw [Pi.sub_apply, NNReal.coe_sub (profile_truncation_le k f μ)]
  simp only [hsub]
  have local_valuation_transfer_of_variable_family := error_transform_pointwise_identity k f hμ0
  field_simp
  linear_combination local_valuation_transfer_of_variable_family

end com_125.MeasuredLinearIndependence
