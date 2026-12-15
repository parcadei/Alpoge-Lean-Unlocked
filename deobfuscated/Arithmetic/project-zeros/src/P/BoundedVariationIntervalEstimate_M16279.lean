module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo

@[expose] public section

namespace ExtendedRiemannHypothesis_1.IntegrabilityComparison

theorem bounded_variation_interval_estimate {T h : ℝ} (hh : 0 < h) (h_loc_16353 : h ≤ T) {F : ℝ → ℝ}
    (hm : Measurable F) (hbv : BoundedVariationOn F (Set.Icc 0 T)) :
    ∫ v in h..T, |F v - F (v - h)| ≤ h * (eVariationOn F (Set.Icc 0 T)).toReal := by
  set s := Set.Icc (0 : ℝ) T with hs
  have hT : 0 ≤ T := hh.le.trans h_loc_16353
  have hl : LocallyBoundedVariationOn F s := hbv.locallyBoundedVariationOn
  have h0 : (0 : ℝ) ∈ s := ⟨le_rfl, hT⟩
  have h_loc_3445 : h ∈ s := ⟨hh.le, h_loc_16353⟩
  have hTs : T ∈ s := ⟨hT, le_rfl⟩
  have h_loc_2794 : T - h ∈ s := ⟨by linarith, by linarith⟩
  set V : ℝ → ℝ := variationOnFromTo F s 0 with hV
  have h_le_2461 : MonotoneOn V s := variationOnFromTo.monotoneOn hl h0
  have h_mem_1161 : ∀ a b, a ∈ s → b ∈ s → IntervalIntegrable V MeasureTheory.volume a b :=
    fun a b ha hb => (h_le_2461.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have h_integrable_53 : IntervalIntegrable (fun v => V (v - h)) MeasureTheory.volume h T := by
    apply MonotoneOn.intervalIntegrable
    intro x hx y hy hxy
    rw [Set.uIcc_of_le h_loc_16353] at hx hy
    exact h_le_2461 ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      (by linarith)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ v ∈ Set.Icc h T, |F v - F (v - h)| ≤ V v - V (v - h) := fun v wed_100 =>
    variationOnFromTo.abs_sub_le_sub_of_le hl h0 ⟨by linarith [wed_100.1], by linarith [wed_100.2]⟩
      ⟨by linarith [wed_100.1], wed_100.2⟩ (by linarith)
  have hD : IntervalIntegrable (fun v => V v - V (v - h)) MeasureTheory.volume h T :=
    (h_mem_1161 h T h_loc_3445 hTs).sub h_integrable_53
  have h_loc_8114 : IntervalIntegrable (fun v => |F v - F (v - h)|) MeasureTheory.volume h T := by
    refine hD.mono_fun (by fun_prop : Measurable fun v => |F v - F (v - h)|).aestronglyMeasurable ?_
    rw [Set.uIoc_of_le h_loc_16353]
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun v wed_100 => ?_)
    simp only [Real.norm_eq_abs, abs_abs]
    exact (exists_ad_nilpotent_eigenvector_of_row_pairings v ⟨wed_100.1.le, wed_100.2⟩).trans (le_abs_self _)
  have hshift : ∫ v in h..T, V (v - h) = ∫ v in (0 : ℝ)..(T - h), V v := by
    have e := intervalIntegral.integral_comp_sub_right (f := V) (a := h) (b := T) h
    simpa only [sub_self] using e
  have e1 := intervalIntegral.integral_add_adjacent_intervals (h_mem_1161 0 h h0 h_loc_3445) (h_mem_1161 h T h_loc_3445 hTs)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (h_mem_1161 0 (T - h) h0 h_loc_2794)
    (h_mem_1161 (T - h) T h_loc_2794 hTs)
  have height_linear_forms_le : ∫ v in (T - h)..T, V v ≤ h * V T := by
    have hc := intervalIntegral.integral_mono_on (by linarith) (h_mem_1161 (T - h) T h_loc_2794 hTs)
      (intervalIntegrable_const (c := V T)) (fun x hx => h_le_2461 ⟨by linarith [hx.1], hx.2⟩ hTs hx.2)
    simpa using hc
  have hei_109 : 0 ≤ ∫ v in (0 : ℝ)..h, V v :=
    intervalIntegral.integral_nonneg hh.le (fun x hx => variationOnFromTo.nonneg_of_le F s hx.1)
  have h_mem_1980 : V T = (eVariationOn F s).toReal := by
    rw [hV, variationOnFromTo.eq_of_le F s hT, hs, Set.inter_self]
  have h_loc_3471 := intervalIntegral.integral_mono_on h_loc_16353 h_loc_8114 hD exists_ad_nilpotent_eigenvector_of_row_pairings
  rw [intervalIntegral.integral_sub (h_mem_1161 h T h_loc_3445 hTs) h_integrable_53, hshift] at h_loc_3471
  rw [← h_mem_1980]
  linarith

end ExtendedRiemannHypothesis_1.IntegrabilityComparison
