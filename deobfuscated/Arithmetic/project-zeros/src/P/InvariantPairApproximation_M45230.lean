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

private theorem product_measure_is_probability : IsProbabilityMeasure (W.exists_computable_theta_level μ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_weighted_sum W).aemeasurable).2 inferInstance

private theorem mem_lp_two_id (h2 : MemLp id 2 μ) : MemLp id 2 (W.exists_computable_theta_level μ) := by
  rw [PositiveUnitWeights.exists_computable_theta_level, memLp_map_measure_iff aestronglyMeasurable_id (measurable_weighted_sum W).aemeasurable]
  exact memLp_finsetSum _ fun c _ =>
    (h2.comp_measurePreserving (measurePreserving_eval _ c)).const_smul (W.w c)

private theorem char_fun_dual_weighted_sum (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual (W.exists_computable_theta_level μ) L = ∏ c ∈ W.s, charFun (μ.map L) (W.w c) := by
  rw [charFunDual_apply, PositiveUnitWeights.exists_computable_theta_level, integral_map (measurable_weighted_sum W).aemeasurable
    (by fun_prop : Continuous fun v => Complex.exp (L v * Complex.I)).aestronglyMeasurable]
  simp_rw [map_sum, map_smul, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod
      (fun (c : W.s) z => Complex.exp (((W.w c • L z : ℝ) : ℂ) * Complex.I)),
    ← Finset.prod_coe_sort W.s]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [charFun_map_eq_charFunDual_smul, charFunDual_apply]
  rfl

private theorem integral_linear_eq_zero (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ∂μ = 0 := by
  rw [ContinuousLinearMap.integral_comp_id_comm (h2.integrable one_le_two) L, h0, map_zero]

private theorem integral_linear_sq_preserved (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ^ 2 ∂W.exists_computable_theta_level μ = ∫ z, L z ^ 2 ∂μ := by
  have hS := measurable_weighted_sum W
  have hL : Measurable L := L.continuous.measurable
  have := product_measure_is_probability W (μ := μ)
  have h_loc_23187 : ∫ z, z ∂W.exists_computable_theta_level μ = 0 := by
    rw [PositiveUnitWeights.exists_computable_theta_level, integral_map (f := fun z => z) hS.aemeasurable aestronglyMeasurable_id,
      integral_finsetSum (f := fun (c : W.s) (ω : W.s → ℝ × ℝ) => W.w c • ω c) _ fun c _ =>
      ((h2.comp_measurePreserving (measurePreserving_eval _ c)).integrable one_le_two).smul (W.w c)]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← (measurePreserving_eval (fun _ : W.s => μ) c).map_eq,
      integral_map (measurePreserving_eval (fun _ : W.s => μ) c).measurable.aemeasurable
        measurable_id'.aestronglyMeasurable] at h0
    rw [integral_smul, h0, _root_.smul_zero]
  have h_loc_3728 : (L ∘ fun ω : W.s → ℝ × ℝ => ∑ c : W.s, W.w c • ω c) =
      ∑ c : W.s, fun ω => W.w c * L (ω c) := by
    funext ω
    simp [Finset.sum_apply]
  have h_loc_8305 : Var[L; W.exists_computable_theta_level μ] = Var[L; μ] := by
    rw [PositiveUnitWeights.exists_computable_theta_level, variance_map hL.aemeasurable hS.aemeasurable, h_loc_3728,
      variance_sum_pi fun c : W.s => (mem_lp_dual_of_id h2 L).const_mul (W.w c)]
    simp_rw [variance_const_mul, ← Finset.sum_mul]
    rw [Finset.sum_coe_sort W.s (fun c => W.w c ^ 2), W.sq, one_mul]
  rw [variance_of_integral_eq_zero hL.aemeasurable (integral_linear_eq_zero (mem_lp_two_id W h2) h_loc_23187 L),
    variance_of_integral_eq_zero hL.aemeasurable (integral_linear_eq_zero h2 h0 L)] at h_loc_8305
  simpa using h_loc_8305

private theorem tendsto_weighted_char_fun_gaussian {W : ℕ → PositiveUnitWeights} (hW : PositiveUnitWeights.InvariantPairApproximation W) (h2 : MemLp id 2 μ)
    (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    Tendsto (fun i => charFunDual ((W i).exists_computable_theta_level μ) L) atTop (𝓝 (Complex.exp (-((∫ z, L z ^ 2 ∂μ : ℝ) / 2)))) := by
  have hL : Measurable L := L.continuous.measurable
  have : IsProbabilityMeasure (μ.map L) := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).2 ‹_›
  have hlo_146 : MemLp id 2 (μ.map L) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hL.aemeasurable).2 (mem_lp_dual_of_id h2 L)
  have h_mem_1950 : ∫ x, x ∂(μ.map L) = 0 :=
    (integral_map (f := fun x : ℝ => x) hL.aemeasurable aestronglyMeasurable_id).trans
      (integral_linear_eq_zero h2 h0 L)
  have wed_100 : ∫ x, x ^ 2 ∂(μ.map L) = ∫ z, L z ^ 2 ∂μ :=
    integral_map hL.aemeasurable (continuous_pow 2).aestronglyMeasurable
  simp_rw [char_fun_dual_weighted_sum]
  rw [← wed_100]
  exact weighted_product_gaussian_limit (s := fun i => (W i).s) (w := fun i => (W i).w) (fun i => (W i).sq)
    (fun ε hε => (hW ε hε).mono fun i hi c hc => by rw [abs_of_pos ((W i).pos c hc)]; exact hi c hc)
    (fun t => norm_charFun_le_one t) (integral_nonneg fun x => sq_nonneg x)
    (char_fun_gaussian_remainder _ hlo_146 h_mem_1950)

end AdicLiftingConditions

theorem PositiveUnitWeights.InvariantPairApproximation.exists_second_moment_factorization {W : ℕ → PositiveUnitWeights} (hW : PositiveUnitWeights.InvariantPairApproximation W) (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) :
    ∃ p q r : ℝ, p ^ 2 = ∫ z, z.1 ^ 2 ∂μ ∧ p * q = ∫ z, z.1 * z.2 ∂μ ∧ q ^ 2 + r ^ 2 = ∫ z, z.2 ^ 2 ∂μ ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂(W i).exists_computable_theta_level μ) atTop (𝓝 (∫ z, f (p * z.1, q * z.1 + r * z.2)
          ∂(ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))) := by
  obtain ⟨p, q, r, hp, hpq, hqr⟩ := ContinuousMeasureMaps_1.exists_triangular_gram_factor fun s t => by
    rw [← ContinuousMeasureMaps_1.integral_linear_combination_sq h2 s t]
    exact integral_nonneg fun z => sq_nonneg _
  refine ⟨p, q, r, hp, hpq, hqr, fun f C hf hC => ?_⟩
  have := fun i => product_measure_is_probability (W i) (μ := μ)
  have h_loc_24109 : ∀ L : StrongDual ℝ (ℝ × ℝ), ∫ z, L z ^ 2 ∂μ =
      (L (1, 0) * p + L (0, 1) * q) ^ 2 + (L (0, 1) * r) ^ 2 := fun L => by
    rw [show (fun z => L z ^ 2) = _ from funext fun z => by rw [ContinuousMeasureMaps_1.derivation_aeval_eq_aeval_pderiv L z],
      ContinuousMeasureMaps_1.integral_linear_combination_sq h2, ← hp, ← hpq, ← hqr]
    ring
  have h_loc_12464 := ContinuousMeasureMaps_1.tendsto_integral_bounded_continuous (ν := fun i => (W i).exists_computable_theta_level μ)
    (finset_spec := ContinuousMeasureMaps_1.plane_measure p q r) fun L => by
      rw [ContinuousMeasureMaps_1.char_fun_dual_plane_measure, ← h_loc_24109 L]
      exact tendsto_weighted_char_fun_gaussian hW h2 h0 L
  rw [← ContinuousMeasureMaps_1.integral_plane_measure p q r hf]
  refine ContinuousMeasureMaps_1.tendsto_integral_of_second_moment_bound h_loc_12464 hf
    (fun i => ContinuousMeasureMaps_1.square_integrable_of_linear_growth (mem_lp_two_id (W i) h2) hf hC)
    (ContinuousMeasureMaps_1.square_integrable_of_linear_growth (ContinuousMeasureMaps_1.plane_measure_finite_second_moment p q r) hf hC)
    (B := 2 * C ^ 2 * (1 + (∫ z, z.1 ^ 2 ∂μ + ∫ z, z.2 ^ 2 ∂μ))) fun i => ?_
  have h1 := integral_linear_sq_preserved (W i) h2 h0 (.fst ℝ ℝ ℝ)
  have h2' := integral_linear_sq_preserved (W i) h2 h0 (.snd ℝ ℝ ℝ)
  simp at h1 h2'
  simpa [h1, h2'] using ContinuousMeasureMaps_1.second_moment_le_of_linear_growth (mem_lp_two_id (W i) h2) hf hC

end Ari_102
