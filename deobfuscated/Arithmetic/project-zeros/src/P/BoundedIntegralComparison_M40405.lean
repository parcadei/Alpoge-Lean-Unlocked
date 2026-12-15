module

public import P.SmallRangeSequence_M22798

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ContinuousLogBounds

private theorem bounded_integral_comparison {u v : ℝ → ℝ≥0} (hu : Measurable u) (wed_100 : Measurable v)
    (hu1 : ∀ μ, u μ ≤ 1) (hv1 : ∀ μ, v μ ≤ 1) {β₁ β₂ : ℝ} (hβ : 0 < β₁) (hβ' : β₁ ≤ β₂)
    (hus : ∀ μ, u μ ≠ 0 → μ ∈ Set.Ioc β₁ β₂) :
    IntegrableOn (fun μ : ℝ => (u μ : ℝ) * v μ / μ) (Set.Ioi 0) := by
  have hw : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc β₁ β₂) :=
    ((continuousOn_inv₀.mono fun x hx =>
      Set.mem_compl_singleton_iff.2 (ne_of_gt (lt_of_lt_of_le hβ hx.1)) :
        ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc β₁ β₂)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hW : IntegrableOn ((Set.Ioc β₁ β₂).indicator fun μ : ℝ => μ⁻¹) (Set.Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 hw).integrableOn
  refine hW.mono' ((hu.coe_nnreal_real.mul wed_100.coe_nnreal_real).div measurable_id).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_))
  have hμ0 : 0 < μ := hμ
  have h_le_4865 : 0 ≤ (u μ : ℝ) * v μ := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h_le_4865 hμ0.le)]
  by_cases hm : μ ∈ Set.Ioc β₁ β₂
  · rw [Set.indicator_of_mem hm, ← one_div]
    exact div_le_div_of_nonneg_right (mul_le_one₀ (by exact_mod_cast hu1 μ) (v μ).2
      (by exact_mod_cast hv1 μ)) hμ0.le
  · have h0 : u μ = 0 := by
      by_contra h; exact hm (hus μ h)
    rw [Set.indicator_of_notMem hm, h0]
    simp

theorem interval_support_pairing {f h : ℝ → ℝ≥0} (hf : Measurable f) (hh : Measurable h) (hf1 : ∀ μ, f μ ≤ 1)
    (h_le_3732 : ∀ μ, h μ ≤ 1) {β₁ β₂ δ : ℝ} (hβ : 0 < β₁) (hβ' : β₁ ≤ β₂)
    (pairing_sub_left : ∀ μ, f μ ≠ 0 → μ ∈ Set.Ioc β₁ β₂) (h_loc_3445 : ∀ μ, h μ ≠ 0 → μ ∈ Set.Ioc β₁ β₂)
    (hd : ∀ μ, |(f μ : ℝ) - h μ| ≤ δ) :
    (∫ μ in Set.Ioi (0 : ℝ), (f μ : ℝ) * f μ / μ) + (∫ μ in Set.Ioi (0 : ℝ), (h μ : ℝ) * h μ / μ) -
      2 * ∫ μ in Set.Ioi (0 : ℝ), (f μ : ℝ) * h μ / μ ≤ δ ^ 2 * Real.log (β₂ / β₁) := by
  have h_loc_2926 : 0 < β₂ := lt_of_lt_of_le hβ hβ'
  have ist_101 := bounded_integral_comparison hf hf hf1 hf1 hβ hβ' pairing_sub_left
  have ite_101 := bounded_integral_comparison hh hh h_le_3732 h_le_3732 hβ hβ' h_loc_3445
  have ite_102 := bounded_integral_comparison hf hh hf1 h_le_3732 hβ hβ' pairing_sub_left
  have hw : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc β₁ β₂) :=
    ((continuousOn_inv₀.mono fun x hx =>
      Set.mem_compl_singleton_iff.2 (ne_of_gt (lt_of_lt_of_le hβ hx.1)) :
        ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc β₁ β₂)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hW : IntegrableOn ((Set.Ioc β₁ β₂).indicator fun μ : ℝ => μ⁻¹) (Set.Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 hw).integrableOn
  have one_le_secondary_scale : IntegrableOn (fun μ : ℝ => (f μ : ℝ) * f μ / μ + (h μ : ℝ) * h μ / μ) (Set.Ioi 0) := ist_101.add ite_101
  have h_integrable_27 : IntegrableOn (fun μ : ℝ => 2 * ((f μ : ℝ) * h μ / μ)) (Set.Ioi 0) := ite_102.const_mul 2
  rw [← integral_const_mul, ← integral_add ist_101 ite_101, ← integral_sub one_le_secondary_scale h_integrable_27]
  calc ∫ μ in Set.Ioi (0 : ℝ), ((f μ : ℝ) * f μ / μ + (h μ : ℝ) * h μ / μ - 2 * ((f μ : ℝ) * h μ / μ))
      ≤ ∫ μ in Set.Ioi (0 : ℝ), δ ^ 2 * (Set.Ioc β₁ β₂).indicator (fun μ : ℝ => μ⁻¹) μ := by
        refine setIntegral_mono_on (one_le_secondary_scale.sub h_integrable_27) (hW.const_mul _) measurableSet_Ioi
          fun μ hμ => ?_
        have hμ0 : (0 : ℝ) < μ := hμ
        have he : (f μ : ℝ) * f μ / μ + (h μ : ℝ) * h μ / μ - 2 * ((f μ : ℝ) * h μ / μ) =
            ((f μ : ℝ) - h μ) ^ 2 / μ := by ring
        rw [he]
        by_cases hm : μ ∈ Set.Ioc β₁ β₂
        · rw [Set.indicator_of_mem hm, ← div_eq_mul_inv]
          refine div_le_div_of_nonneg_right ?_ hμ0.le
          have := hd μ
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
        · have h0 : f μ = 0 := by by_contra h'; exact hm (pairing_sub_left μ h')
          have h_loc_23187 : h μ = 0 := by by_contra h'; exact hm (h_loc_3445 μ h')
          rw [Set.indicator_of_notMem hm, h0, h_loc_23187]
          simp
    _ = δ ^ 2 * Real.log (β₂ / β₁) := by
        rw [integral_const_mul, setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.2 (show Set.Ioc β₁ β₂ ⊆ Set.Ioi 0 from fun x hx => lt_trans hβ hx.1), ← intervalIntegral.integral_of_le hβ',
          integral_inv_of_pos hβ h_loc_2926]

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ContinuousLogBounds
