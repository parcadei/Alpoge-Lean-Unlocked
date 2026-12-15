module

public import P.Core_M53727
import P.AbsTruncateLe_M10944
import P.GaussianExpRemainder_M81645
import P.ExistsBoundedIndexSpanningFamily_M81288

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

def PositiveUnitWeights.InvariantPairApproximation (W : ℕ → PositiveUnitWeights) : Prop := ∀ ε > 0, ∀ᶠ i in atTop, ∀ c ∈ (W i).s, (W i).w c ≤ ε
def PositiveUnitWeights.exists_computable_theta_level (W : PositiveUnitWeights) (μ : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  (Measure.pi fun _ : W.s => μ).map fun ω => ∑ c : W.s, W.w c • ω c

section AdicLiftingConditions
open ProbabilityTheory ContinuousMeasureMaps_1
variable (W : PositiveUnitWeights) {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]

private theorem measurable_weighted_sum : Measurable fun ω : W.s → ℝ × ℝ => ∑ c : W.s, W.w c • ω c := by
  fun_prop

private theorem product_measure_is_probability : IsProbabilityMeasure (W.exists_computable_theta_level μ) := by
  unfold PositiveUnitWeights.exists_computable_theta_level
  infer_instance

private theorem mem_lp_two_id (h2 : MemLp id 2 μ) : MemLp id 2 (W.exists_computable_theta_level μ) := by
  rw [PositiveUnitWeights.exists_computable_theta_level, memLp_map_measure_iff aestronglyMeasurable_id (measurable_weighted_sum W).aemeasurable]
  exact memLp_finsetSum _ fun c _ =>
    (h2.comp_measurePreserving (measurePreserving_eval (fun _ : W.s => μ) c)).const_smul (W.w c)

private theorem char_fun_dual_weighted_sum (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual (W.exists_computable_theta_level μ) L = ∏ c ∈ W.s, charFun (μ.map L) (W.w c) := by
  rw [← Finset.prod_coe_sort, charFunDual_apply, PositiveUnitWeights.exists_computable_theta_level,
    integral_map (measurable_weighted_sum W).aemeasurable (by fun_prop)]
  simp_rw [charFun_map_eq_charFunDual_smul, charFunDual_apply, ← integral_fintype_prod_eq_prod, map_sum,
    Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp

private theorem integral_linear_eq_zero (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ∂μ = 0 := by
  have hint : Integrable (fun z : ℝ × ℝ => z) μ := h2.integrable one_le_two
  rw [L.integral_comp_comm hint, h0, map_zero]

private theorem integral_linear_sq_preserved (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ^ 2 ∂W.exists_computable_theta_level μ = ∫ z, L z ^ 2 ∂μ := by
  have hL (c : W.s) : MemLp (fun z => W.w c * L z) 2 μ := (mem_lp_dual_of_id h2 L).const_mul _
  have h_loc_21451 : ∫ ω, ∑ c : W.s, W.w c * L (ω c) ∂Measure.pi (fun _ : W.s => μ) = 0 := by
    have hint (c : W.s) : Integrable (fun ω : W.s → ℝ × ℝ => W.w c * L (ω c)) (Measure.pi fun _ : W.s => μ) :=
      ((hL c).comp_measurePreserving (measurePreserving_eval (fun _ : W.s => μ) c)).integrable one_le_two
    rw [integral_finsetSum _ fun c _ => hint c]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [integral_const_mul, integral_comp_eval (μ := fun _ : W.s => μ) (f := L) (by fun_prop),
      integral_linear_eq_zero h2 h0, mul_zero]
  have h_loc_8305 : Var[fun ω => ∑ c : W.s, W.w c * L (ω c); Measure.pi fun _ : W.s => μ] =
      ∑ c : W.s, W.w c ^ 2 * Var[L; μ] := by
    simpa only [Finset.sum_fn, variance_const_mul] using variance_sum_pi hL
  rw [variance_of_integral_eq_zero (Measurable.aemeasurable (by fun_prop)) h_loc_21451, ← Finset.sum_mul,
    Finset.sum_coe_sort W.s (fun c => W.w c ^ 2), W.sq, one_mul,
    variance_of_integral_eq_zero (by fun_prop) (integral_linear_eq_zero h2 h0 L)] at h_loc_8305
  rw [PositiveUnitWeights.exists_computable_theta_level, integral_map (measurable_weighted_sum W).aemeasurable (by fun_prop), ← h_loc_8305]
  simp

private theorem tendsto_weighted_char_fun_gaussian {W : ℕ → PositiveUnitWeights} (hW : PositiveUnitWeights.InvariantPairApproximation W) (h2 : MemLp id 2 μ)
    (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    Tendsto (fun i => charFunDual ((W i).exists_computable_theta_level μ) L) atTop (𝓝 (Complex.exp (-((∫ z, L z ^ 2 ∂μ : ℝ) / 2)))) := by
  have hL : AEMeasurable L μ := L.continuous.aemeasurable
  have hL2 : MemLp id 2 (μ.map L) := (memLp_map_measure_iff aestronglyMeasurable_id hL).2 (mem_lp_dual_of_id h2 L)
  have h_lt_325 : ∫ x, x ∂μ.map L = 0 := by
    rw [integral_map hL (by fun_prop), integral_linear_eq_zero h2 h0]
  have ho := char_fun_gaussian_remainder (μ.map L) hL2 h_lt_325
  rw [integral_map hL (by fun_prop)] at ho
  have hw : ∀ ε > 0, ∀ᶠ i in atTop, ∀ c ∈ (W i).s, |(W i).w c| ≤ ε := fun ε hε =>
    (hW ε hε).mono fun i hi c hc => (abs_of_pos ((W i).pos c hc)).trans_le (hi c hc)
  simpa only [char_fun_dual_weighted_sum] using weighted_product_gaussian_limit (fun i => (W i).sq) hw norm_charFun_le_one
    (integral_nonneg fun z => sq_nonneg (L z)) ho

end AdicLiftingConditions

theorem PositiveUnitWeights.InvariantPairApproximation.exists_second_moment_factorization {W : ℕ → PositiveUnitWeights} (hW : PositiveUnitWeights.InvariantPairApproximation W) (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) :
    ∃ p q r : ℝ, p ^ 2 = ∫ z, z.1 ^ 2 ∂μ ∧ p * q = ∫ z, z.1 * z.2 ∂μ ∧ q ^ 2 + r ^ 2 = ∫ z, z.2 ^ 2 ∂μ ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂(W i).exists_computable_theta_level μ) atTop (𝓝 (∫ z, f (p * z.1, q * z.1 + r * z.2)
          ∂(ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))) := by
  obtain ⟨p, q, r, hp, hq, hr⟩ := ContinuousMeasureMaps_1.exists_triangular_gram_factor fun s t =>
    (integral_nonneg fun z => sq_nonneg _).trans_eq (ContinuousMeasureMaps_1.integral_linear_combination_sq h2 s t)
  refine ⟨p, q, r, hp, hq, hr, fun f C hf hC => ?_⟩
  have (i : ℕ) : IsProbabilityMeasure ((W i).exists_computable_theta_level μ) := product_measure_is_probability (W i)
  have hchar (L : StrongDual ℝ (ℝ × ℝ)) : Tendsto (fun i => charFunDual ((W i).exists_computable_theta_level μ) L) atTop
      (𝓝 (charFunDual (ContinuousMeasureMaps_1.plane_measure p q r) L)) := by
    have hQ : (L (1, 0) * p + L (0, 1) * q) ^ 2 + (L (0, 1) * r) ^ 2 = ∫ z, L z ^ 2 ∂μ := by
      rw [integral_congr_ae (ae_of_all _ fun z => congrArg (· ^ 2) (ContinuousMeasureMaps_1.derivation_aeval_eq_aeval_pderiv L z)),
        ContinuousMeasureMaps_1.integral_linear_combination_sq h2, ← hp, ← hq, ← hr]
      ring
    rw [ContinuousMeasureMaps_1.char_fun_dual_plane_measure, hQ]
    exact tendsto_weighted_char_fun_gaussian hW h2 h0 L
  have hbound (i : ℕ) : ∫ z, f z ^ 2 ∂(W i).exists_computable_theta_level μ ≤ 2 * C ^ 2 * (1 + (∫ z, z.1 ^ 2 ∂μ + ∫ z, z.2 ^ 2 ∂μ)) := by
    have h₁ : ∫ z, z.1 ^ 2 ∂(W i).exists_computable_theta_level μ = ∫ z, z.1 ^ 2 ∂μ :=
      integral_linear_sq_preserved (W i) h2 h0 (ContinuousLinearMap.fst ℝ ℝ ℝ)
    have h₂ : ∫ z, z.2 ^ 2 ∂(W i).exists_computable_theta_level μ = ∫ z, z.2 ^ 2 ∂μ :=
      integral_linear_sq_preserved (W i) h2 h0 (ContinuousLinearMap.snd ℝ ℝ ℝ)
    rw [← h₁, ← h₂]
    exact ContinuousMeasureMaps_1.second_moment_le_of_linear_growth (mem_lp_two_id (W i) h2) hf hC
  rw [← ContinuousMeasureMaps_1.integral_plane_measure p q r hf]
  exact ContinuousMeasureMaps_1.tendsto_integral_of_second_moment_bound (ContinuousMeasureMaps_1.tendsto_integral_bounded_continuous hchar) hf
    (fun i => ContinuousMeasureMaps_1.square_integrable_of_linear_growth (mem_lp_two_id (W i) h2) hf hC)
    (ContinuousMeasureMaps_1.square_integrable_of_linear_growth (ContinuousMeasureMaps_1.plane_measure_finite_second_moment p q r) hf hC) hbound

end Ari_102
