module

public import P.PeriodUniformization_M53389
public import P.AggregateProfileBound_M90746
import P.MeasureComplFundamentalInterval_M70446
import P.ExistsExponentialCountingParameters_M52070

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.MeasureIntegrability_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

section prime_family_estimate

variable {p : ℕ} [Fact p.Prime] {n k : ℕ} {lo hi : ℝ} {a c : ℕ → ℝ → ℝ≥0}

theorem combined_scale_add_bound (hk : 0 < k) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (weight_difference_bound : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)
    (m : ℕ) (μ : ℝ) :
    (Cone.combined_scale_bound k a c m μ : ℝ) + c m μ ≤ a m μ ∧ (Cone.combined_scale_bound k a c m μ : ℝ) ≤ hi / k ∧
      (Cone.combined_scale_bound k a c m μ : ℝ) * ((a m μ : ℝ) - c m μ) = μ / k * ((a m μ : ℝ) - c m μ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hhi : 0 ≤ hi / k := div_nonneg (hlo.le.trans hlh) hk'.le
  by_cases h : a m μ = c m μ
  · exact ⟨by simp [Cone.combined_scale_bound, h], by simpa [Cone.combined_scale_bound, h] using hhi, by simp [Cone.combined_scale_bound, h]⟩
  · have hd : (a m μ : ℝ) - c m μ ≠ 0 := by
      intro h0
      exact h (NNReal.coe_injective (by linarith))
    obtain ⟨⟨h_loc_14564, h_loc_12434⟩, h2, -⟩ := weight_difference_bound m μ hd
    have hμ : 0 < μ := hlo.trans_le h_loc_14564
    have ht : (Cone.combined_scale_bound k a c m μ : ℝ) = μ / k := by
      simp only [Cone.combined_scale_bound, h, ite_false, NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
    rw [ht]
    refine ⟨?_, div_le_div_of_nonneg_right h_loc_12434 hk'.le, rfl⟩
    have : μ / k ≤ 2 * μ / k := div_le_div_of_nonneg_right (by linarith) hk'.le
    linarith

theorem difference_support_and_lower_bound (hk : 0 < k) (hlo : 0 < lo) (hlh : lo ≤ hi) (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c)
    (hac : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)
    (weight_difference_bound : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ) :
    nonnegative_function_family_bound n (a - Cone.combined_scale_bound k a c) ∧ nonnegative_function_family_bound n (c + Cone.combined_scale_bound k a c) := by
  have htc : ∀ m μ, Cone.combined_scale_bound k a c m μ + c m μ ≤ a m μ := fun m μ => by
    have := (combined_scale_add_bound hk hlo hlh weight_difference_bound m μ).1
    exact_mod_cast this
  have polynomial_criterion_of_level_bounds : ∀ m, Measurable (Cone.combined_scale_bound k a c m) := fun m => by
    unfold Cone.combined_scale_bound
    exact Measurable.ite (measurableSet_eq_fun (ha.1 m) (hc.1 m)) measurable_const
      (measurable_real_toNNReal.div_const _)
  have house_zero_2 : ∀ m, n ≤ m → Cone.combined_scale_bound k a c m = 0 := fun m hm => by
    funext μ
    simp [Cone.combined_scale_bound, ha.2.2.2 m hm, hc.2.2.2 m hm]
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨⟨fun m => (ha.1 m).sub (polynomial_criterion_of_level_bounds m), ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    ⟨fun m => (hc.1 m).add (polynomial_criterion_of_level_bounds m), ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩⟩
  · exact (tsub_le_self).trans (hB m μ)
  · simp only [Pi.sub_apply]
    calc a (m + 1) μ - Cone.combined_scale_bound k a c (m + 1) μ ≤ a (m + 1) μ := tsub_le_self
      _ ≤ c m μ := (hac m μ).2
      _ ≤ a m μ - Cone.combined_scale_bound k a c m μ := le_tsub_of_add_le_left (htc m μ)
  · funext μ
    simp [ha.2.2.2 m hm, house_zero_2 m hm]
  · simp only [Pi.add_apply]
    rw [add_comm]
    exact (htc m μ).trans (hB m μ)
  · simp only [Pi.add_apply]
    calc c (m + 1) μ + Cone.combined_scale_bound k a c (m + 1) μ ≤ a (m + 1) μ := by rw [add_comm]; exact htc (m + 1) μ
      _ ≤ c m μ := (hac m μ).2
      _ ≤ c m μ + Cone.combined_scale_bound k a c m μ := le_self_add
  · funext μ
    simp [hc.2.2.2 m hm, house_zero_2 m hm]

end prime_family_estimate


section Integrals

open MeasureTheory

private theorem integral_prime_measure {p : ℕ} (g : ℝ → ℝ) :
    ∫ μ, g μ ∂PrimeLocalAnalysis.rea_101 p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ := by
  have hm : PrimeLocalAnalysis.rea_101 p = (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity
      (fun μ => ((Real.toNNReal μ⁻¹ : ℝ≥0) : ENNReal)) := rfl
  rw [hm, integral_withDensity_eq_integral_smul (f := fun μ : ℝ => Real.toNNReal μ⁻¹)
    (measurable_real_toNNReal.comp measurable_inv)]
  refine setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
  have hμ0 : 0 ≤ μ⁻¹ := inv_nonneg.2 (zero_le_one.trans hμ.1)
  simp [NNReal.smul_def, Real.coe_toNNReal _ hμ0]

private theorem integrable_of_bounded {p : ℕ} {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ)
    (h : ∀ μ, |f μ| ≤ C) : Integrable f (PrimeLocalAnalysis.rea_101 p) := by
  have := Ari_102.Pri_101.OrthogonalIdempotentDecomposition_1.is_finite_measure_real_line (p := p)
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun μ => by simpa [Real.norm_eq_abs] using h μ)

private theorem integrable_indicator_square {p : ℕ} {I : Set ℝ} (hI : MeasurableSet I) {h : ℝ → ℝ≥0}
    (hh : Measurable h) {B : ℝ≥0} (hB : ∀ μ, h μ ≤ B) :
    Integrable (fun μ => ((I.indicator h μ : ℝ≥0) : ℝ) * (I.indicator h μ)) (PrimeLocalAnalysis.rea_101 p) := by
  have hm : Measurable (I.indicator h) := hh.indicator hI
  refine integrable_of_bounded (hm.coe_nnreal_real.mul hm.coe_nnreal_real) (B * B) fun μ => ?_
  have h1 : I.indicator h μ ≤ B := by
    by_cases hμ : μ ∈ I
    · rw [Set.indicator_of_mem hμ]; exact hB μ
    · rw [Set.indicator_of_notMem hμ]; exact bot_le
  have h2 : ((I.indicator h μ : ℝ≥0) : ℝ) ≤ B := by exact_mod_cast h1
  have h0 := (I.indicator h μ).2
  have hB0 := B.2
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

end Integrals

section prime_family_estimate

variable {p : ℕ} [Fact p.Prime] {n k : ℕ} {lo hi : ℝ} {a c : ℕ → ℝ → ℝ≥0}

open MeasureTheory

private theorem measurable_difference_estimate (h_loc_18809 : Ari_102.Pri_101.ima_100 p = Set.Ioo 1 (p : ℝ)) (hk : 0 < k)
    {f g t : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) (ht : Measurable t) {B : ℝ≥0}
    (hfB : ∀ μ, f μ ≤ B) (htf : ∀ μ, (t μ : ℝ) + g μ ≤ f μ)
    (htd : ∀ μ, (t μ : ℝ) * ((f μ : ℝ) - g μ) = μ / k * ((f μ : ℝ) - g μ)) :
    Ari_102.Pri_101.pri_101 p (com_125.mat_100 p f) (com_125.mat_100 p f) + Ari_102.Pri_101.pri_101 p (com_125.mat_100 p g) (com_125.mat_100 p g) -
        2 / k * ∫ μ in Ari_102.Pri_101.ima_100 p, ((f μ : ℝ) - g μ) ≤
      Ari_102.Pri_101.pri_101 p (com_125.mat_100 p (f - t)) (com_125.mat_100 p (f - t)) +
        Ari_102.Pri_101.pri_101 p (com_125.mat_100 p (g + t)) (com_125.mat_100 p (g + t)) := by
  set I : Set ℝ := Set.Ioo 1 (p : ℝ) with hI
  have hIm : MeasurableSet I := measurableSet_Ioo
  have h_loc_11894 : ∀ h : ℝ → ℝ≥0, com_125.mat_100 p h = I.indicator h := fun h => by simp only [com_125.mat_100, h_loc_18809, hI]
  have h_le_5982 : ∀ μ, t μ ≤ f μ := fun μ => by
    have := htf μ; have := (g μ).2; exact_mod_cast (by linarith : (t μ : ℝ) ≤ f μ)
  have h_le_472 : ∀ μ, g μ ≤ f μ := fun μ => by
    have := htf μ; have := (t μ).2; exact_mod_cast (by linarith : (g μ : ℝ) ≤ f μ)
  set q : ℝ → ℝ := I.indicator fun μ => (t μ : ℝ) * ((f μ : ℝ) - g μ) with hq
  have h_loc_10785 : ∫ μ, q μ ∂PrimeLocalAnalysis.rea_101 p = 1 / k * ∫ μ in Ari_102.Pri_101.ima_100 p, ((f μ : ℝ) - g μ) := by
    rw [integral_prime_measure, h_loc_18809, ← integral_const_mul]
    have h1 : ∀ μ ∈ Set.Ico (1 : ℝ) p, μ⁻¹ * q μ = I.indicator (fun μ => 1 / k * ((f μ : ℝ) - g μ)) μ := by
      intro μ hμ
      have hμ0 : μ ≠ 0 := (lt_of_lt_of_le zero_lt_one hμ.1).ne'
      by_cases h_le_5281 : μ ∈ I
      · rw [hq, Set.indicator_of_mem h_le_5281, Set.indicator_of_mem h_le_5281, htd μ]
        field_simp
      · rw [hq, Set.indicator_of_notMem h_le_5281, Set.indicator_of_notMem h_le_5281, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ico h1, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.2 Set.Ioo_subset_Ico_self]
  have iq : Integrable q (PrimeLocalAnalysis.rea_101 p) := by
    refine integrable_of_bounded ((ht.coe_nnreal_real.mul
      (hf.coe_nnreal_real.sub hg.coe_nnreal_real)).indicator hIm) (B * B) fun μ => ?_
    by_cases hμ : μ ∈ I
    · simp only [hq, Set.indicator_of_mem hμ]
      have h1 : (t μ : ℝ) ≤ B := by exact_mod_cast (h_le_5982 μ).trans (hfB μ)
      have h2 : (f μ : ℝ) ≤ B := by exact_mod_cast hfB μ
      have h3 : (g μ : ℝ) ≤ f μ := by exact_mod_cast h_le_472 μ
      have h4 := (t μ).2
      have h5 := (g μ).2
      have hB0 := B.2
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    · simp only [hq, Set.indicator_of_notMem hμ, abs_zero]; positivity
  have h_loc_19442 := integrable_indicator_square (p := p) hIm hf hfB
  have h_mem_2255 := integrable_indicator_square (p := p) hIm hg fun μ => (h_le_472 μ).trans (hfB μ)
  have h_loc_7997 := integrable_indicator_square (p := p) hIm (hf.sub ht) fun μ => tsub_le_self.trans (hfB μ)
  have h_loc_5292 := integrable_indicator_square (p := p) hIm (hg.add ht) (B := B) fun μ => by
    have := htf μ
    have h2 : ((g μ + t μ : ℝ≥0) : ℝ) ≤ f μ := by push_cast; linarith
    exact (by exact_mod_cast h2 : g μ + t μ ≤ f μ).trans (hfB μ)
  have e1 : 2 / (k : ℝ) * ∫ μ in Ari_102.Pri_101.ima_100 p, ((f μ : ℝ) - g μ) = 2 * ∫ μ, q μ ∂PrimeLocalAnalysis.rea_101 p := by
    rw [h_loc_10785]; ring
  have hsub := integral_sub (μ := PrimeLocalAnalysis.rea_101 p)
    (f := fun μ => ((I.indicator f μ : ℝ≥0) : ℝ) * (I.indicator f μ) + ((I.indicator g μ : ℝ≥0) : ℝ) * (I.indicator g μ))
    (g := fun μ => 2 * q μ) (h_loc_19442.add h_mem_2255) (iq.const_mul 2)
  have log_height_add_le_of_finrank_le := integral_add (μ := PrimeLocalAnalysis.rea_101 p)
    (f := fun μ => ((I.indicator f μ : ℝ≥0) : ℝ) * (I.indicator f μ))
    (g := fun μ => ((I.indicator g μ : ℝ≥0) : ℝ) * (I.indicator g μ)) h_loc_19442 h_mem_2255
  have h_loc_4675 := integral_add (μ := PrimeLocalAnalysis.rea_101 p)
    (f := fun μ => ((I.indicator (f - t) μ : ℝ≥0) : ℝ) * (I.indicator (f - t) μ))
    (g := fun μ => ((I.indicator (g + t) μ : ℝ≥0) : ℝ) * (I.indicator (g + t) μ)) h_loc_7997 h_loc_5292
  have nor_101 := integral_const_mul (μ := PrimeLocalAnalysis.rea_101 p) (2 : ℝ) q
  have hmono := integral_mono (μ := PrimeLocalAnalysis.rea_101 p)
    (f := fun μ => ((I.indicator f μ : ℝ≥0) : ℝ) * (I.indicator f μ) +
      ((I.indicator g μ : ℝ≥0) : ℝ) * (I.indicator g μ) - 2 * q μ)
    (g := fun μ => ((I.indicator (f - t) μ : ℝ≥0) : ℝ) * (I.indicator (f - t) μ) +
      ((I.indicator (g + t) μ : ℝ≥0) : ℝ) * (I.indicator (g + t) μ))
    ((h_loc_19442.add h_mem_2255).sub (iq.const_mul 2)) (h_loc_7997.add h_loc_5292) (fun μ => ?_)
  · unfold Ari_102.Pri_101.pri_101
    simp only [h_loc_11894]
    rw [e1]
    linarith
  dsimp only
  by_cases hμ : μ ∈ I
  · rw [hq]
    simp only [Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
    rw [NNReal.coe_sub (h_le_5982 μ), NNReal.coe_add]
    nlinarith [sq_nonneg (t μ : ℝ)]
  · rw [hq]
    simp [Set.indicator_of_notMem hμ]

theorem weight_difference_bound_1 (hW : pri_102) (hk : 0 < k) (hlo : 0 < lo) (ha : nonnegative_function_family_bound n a)
    (hc : nonnegative_function_family_bound n c) (hac : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)
    (weight_difference_bound : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ) :
    Cone.sum_100 p n a a + Cone.sum_100 p n c c - 2 / k * projective_profile_pairing p n a c ≤
      Cone.sum_100 p n (a - Cone.combined_scale_bound k a c) (a - Cone.combined_scale_bound k a c) +
        Cone.sum_100 p n (c + Cone.combined_scale_bound k a c) (c + Cone.combined_scale_bound k a c) := by
  obtain ⟨B, hB⟩ := ha.2.1
  have h_lt_380 : (0 : ℝ) < k := by exact_mod_cast hk
  have h_mem_1585 : ∀ m μ, (Cone.combined_scale_bound k a c m μ : ℝ) + c m μ ≤ a m μ ∧
      (Cone.combined_scale_bound k a c m μ : ℝ) * ((a m μ : ℝ) - c m μ) = μ / k * ((a m μ : ℝ) - c m μ) := by
    intro m μ
    by_cases he : a m μ = c m μ
    · have lie_bracket_eq_zero_of_ne : (a m μ : ℝ) - c m μ = 0 := by rw [he]; ring
      have exc_101 : Cone.combined_scale_bound k a c m μ = 0 :=  by simp [Cone.combined_scale_bound, he]
      rw [exc_101, lie_bracket_eq_zero_of_ne, NNReal.coe_zero, zero_add, mul_zero, mul_zero]
      exact ⟨by exact_mod_cast (hac m μ).1, rfl⟩
    · have eva_108 : (a m μ : ℝ) - c m μ ≠ 0 := fun h0 => he (NNReal.coe_injective (by linarith))
      obtain ⟨⟨h_loc_14564, -⟩, h2, -⟩ := weight_difference_bound m μ eva_108
      have hμ : 0 < μ := lt_of_lt_of_le hlo h_loc_14564
      have ht : (Cone.combined_scale_bound k a c m μ : ℝ) = μ / k := by
        have mem_base_of_mem_dvr_localizations : Cone.combined_scale_bound k a c m μ = μ.toNNReal / k := by simp [Cone.combined_scale_bound, he]
        rw [mem_base_of_mem_dvr_localizations, NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
      rw [ht]
      refine ⟨?_, rfl⟩
      have : μ / k ≤ 2 * μ / k := div_le_div_of_nonneg_right (by linarith) h_lt_380.le
      linarith
  have hmeas : ∀ m, Measurable (Cone.combined_scale_bound k a c m) := fun m =>
    Measurable.ite (measurableSet_eq_fun (ha.1 m) (hc.1 m)) measurable_const
      (measurable_real_toNNReal.div_const _)
  unfold Cone.sum_100 projective_profile_pairing
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => measurable_difference_estimate (hW.1 p) hk (ha.1 m) (hc.1 m) (hmeas m) (hB m)
    (fun μ => (h_mem_1585 m μ).1) (fun μ => (h_mem_1585 m μ).2)

end prime_family_estimate


private theorem real_measure_univ_prime {p : ℕ} [Fact p.Prime] : (rea_101 p).real Set.univ = Real.log p := by
  have h1 : (rea_101 p).real Set.univ = ((rea_101 p).map Real.log).real Set.univ := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      MeasureTheory.Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
  have exh_100 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  rw [h1, PrimeMeasureBounds_6.map_log_real_line_measure, MeasureTheory.measureReal_def,
    MeasureTheory.Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico, zero_add, sub_zero,
    ENNReal.toReal_ofReal exh_100]

theorem integral_weight_support_bound {p n : ℕ} [Fact p.Prime] {f g : ℕ → ℝ → ℝ≥0} {C : ℝ}
    (h : ∀ m μ, |(f m μ : ℝ) - g m μ| ≤ C) :
    Cone.subspace_comparison p n f g ≤ n * (C ^ 2 * Real.log p) := by
  have := Ari_102.Pri_101.OrthogonalIdempotentDecomposition_1.is_finite_measure_real_line (p := p)
  have hi : ∀ i, Pri_101.summable_on_cone_of_polynomial_bound p (com_125.mat_100 p (f i)) (com_125.mat_100 p (g i)) ≤ C ^ 2 * Real.log p := by
    intro i
    have hc : ∫ _μ, (C ^ 2) ∂rea_101 p = C ^ 2 * Real.log p := by
      simp only [MeasureTheory.integral_const, smul_eq_mul, real_measure_univ_prime]
      ring
    rw [← hc]
    refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
      (MeasureTheory.integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
    have hb : |(com_125.mat_100 p (f i) μ : ℝ) - com_125.mat_100 p (g i) μ| ≤ C := by
      by_cases hμ : μ ∈ Ari_102.Pri_101.ima_100 p
      · simp only [com_125.mat_100, Set.indicator_of_mem hμ]
        exact h i μ
      · simp only [com_125.mat_100, Set.indicator_of_notMem hμ, sub_self, abs_zero, NNReal.coe_zero]
        exact (abs_nonneg _).trans (h i μ)
    dsimp only
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  calc Cone.subspace_comparison p n f g ≤ ∑ _i ∈ Finset.range n, C ^ 2 * Real.log p := Finset.sum_le_sum fun i _ => hi i
    _ = n * (C ^ 2 * Real.log p) := by simp

end com_125.MeasureIntegrability_1
