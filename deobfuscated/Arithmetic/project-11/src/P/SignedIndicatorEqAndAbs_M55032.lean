module

public import Mathlib

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace Ari_102

private def mat_100 (s b : ℝ) : ℝ := (if b ≤ s then 1 else 0) - if b < 0 then 1 else 0

private theorem signed_indicator_eq_and_abs (s : ℝ) : mat_100 s = fun b => (Icc 0 s).indicator 1 b - (Ioo s 0).indicator 1 b := by
  funext b
  simp only [mat_100, indicator, mem_Icc, mem_Ioo, Pi.one_apply]
  by_cases h₁ : b ≤ s <;> by_cases h₂ : b < 0 <;> simp [h₁, h₂, not_le.1, not_lt.1, not_lt.2, not_le.2]

private theorem abs_interval_sign (s b : ℝ) : |mat_100 s b| = (Icc 0 s).indicator 1 b + (Ioo s 0).indicator 1 b := by
  simp only [mat_100, indicator, mem_Icc, mem_Ioo, Pi.one_apply]
  by_cases h₁ : b ≤ s <;> by_cases h₂ : b < 0 <;> simp [h₁, h₂, not_le.1, not_lt.1, not_lt.2, not_le.2]

private theorem integrable_closed_interval_indicator_1 (a b : ℝ) : Integrable ((Icc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc

private theorem integrable_open_interval_indicator (a b : ℝ) : Integrable ((Ioo a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo

private theorem integral_positive_part_sub (s : ℝ) : ∫ b, mat_100 s b = s := by
  rw [signed_indicator_eq_and_abs, integral_sub (integrable_closed_interval_indicator_1 _ _) (integrable_open_interval_indicator _ _), integral_indicator_one measurableSet_Icc,
    integral_indicator_one measurableSet_Ioo, Real.volume_real_Icc, Real.volume_real_Ioo, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]

private theorem integral_abs_kernel (s : ℝ) : ∫ b, |mat_100 s b| = |s| := by
  simp only [abs_interval_sign]
  rw [integral_add (integrable_closed_interval_indicator_1 _ _) (integrable_open_interval_indicator _ _), integral_indicator_one measurableSet_Icc,
    integral_indicator_one measurableSet_Ioo, Real.volume_real_Icc, Real.volume_real_Ioo, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem int_107 (hX : Measurable X) (int : Integrable X μ) :
    Integrable (fun q : Ω × ℝ => mat_100 (X q.1) q.2) (μ.prod volume) := by
  have mea_102 : Measurable fun q : Ω × ℝ => mat_100 (X q.1) q.2 := by
    refine Measurable.sub ?_ ?_
    · exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const measurable_const
  refine (integrable_prod_iff mea_102.aestronglyMeasurable).2 ⟨.of_forall fun ω => ?_, ?_⟩
  · simp only [signed_indicator_eq_and_abs]
    exact (integrable_closed_interval_indicator_1 _ _).sub (integrable_open_interval_indicator _ _)
  · simpa only [Real.norm_eq_abs, integral_abs_kernel] using int.abs

private theorem tail_sub_indicator_eq_integral (hX : Measurable X) (b : ℝ) :
    μ.real {ω | b ≤ X ω} - (if b < 0 then 1 else 0) = ∫ ω, mat_100 (X ω) b ∂μ := by
  have hm : MeasurableSet {ω | b ≤ X ω} := measurableSet_le measurable_const hX
  have e : (fun ω => if b ≤ X ω then (1 : ℝ) else 0) = {ω | b ≤ X ω}.indicator 1 := by
    funext ω
    simp [indicator]
  simp only [mat_100]
  rw [integral_sub (e ▸ (integrable_const 1).indicator hm) (integrable_const _), e, integral_indicator_one hm,
    integral_const, probReal_univ, one_smul]

theorem centered_tail_integrable (hX : Measurable X) (int : Integrable X μ) :
    Integrable fun b => μ.real {ω | b ≤ X ω} - if b < 0 then (1 : ℝ) else 0 := by
  simp only [tail_sub_indicator_eq_integral hX]
  exact (int_107 hX int).integral_prod_right

theorem integral_centered_tail_eq_expectation (hX : Measurable X) (int : Integrable X μ) :
    ∫ b, (μ.real {ω | b ≤ X ω} - if b < 0 then (1 : ℝ) else 0) = ∫ ω, X ω ∂μ := by
  simp only [tail_sub_indicator_eq_integral hX]
  rw [← integral_integral_swap (int_107 hX int)]
  simp only [integral_positive_part_sub]

end Ari_102
