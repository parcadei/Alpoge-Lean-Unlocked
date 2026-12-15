module
public import Mathlib

@[expose] public section

open MeasureTheory Filter Topology BoundedContinuousFunction
noncomputable section
namespace Ari_102.ContinuousMeasureMaps_1

section h_arg_5405
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : ℕ → Measure E} {finset_spec : Measure E}
  [∀ i, IsProbabilityMeasure (ν i)] [IsProbabilityMeasure finset_spec]

theorem tendsto_integral_bounded_continuous
    (h : ∀ L : StrongDual ℝ E, Tendsto (fun i => charFunDual (ν i) L) atTop (𝓝 (charFunDual finset_spec L)))
    (g : E →ᵇ ℝ) : Tendsto (fun i => ∫ z, g z ∂ν i) atTop (𝓝 (∫ z, g z ∂finset_spec)) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E →L[ℝ] F := (toEuclidean : E ≃L[ℝ] F)
  have he : Measurable e := e.continuous.measurable
  have hp : ∀ ρ : Measure E, IsProbabilityMeasure ρ → IsProbabilityMeasure (ρ.map e) :=
    fun ρ _ => (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 ‹_›
  let μ : ℕ → ProbabilityMeasure F := fun i => ⟨(ν i).map e, hp _ inferInstance⟩
  have hμ : Tendsto μ atTop (𝓝 ⟨finset_spec.map e, hp _ inferInstance⟩) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
    simpa only [μ, ProbabilityMeasure.coe_mk, charFun_eq_charFunDual_toDualMap, charFunDual_map]
      using h _
  have key := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ
    (g.compContinuous ⟨_, (toEuclidean : E ≃L[ℝ] F).symm.continuous⟩)
  simp only [μ, ProbabilityMeasure.coe_mk] at key
  rw [integral_map he.aemeasurable (by fun_prop), funext fun i => integral_map he.aemeasurable
    (by fun_prop)] at key
  simpa [e, BoundedContinuousFunction.compContinuous_apply] using key

end h_arg_5405

section h_arg_10860

def mat_100 (R a : ℝ) : ℝ := max (-R) (min R a)

theorem abs_truncate_le {R : ℝ} (hR : 0 ≤ R) (a : ℝ) : |mat_100 R a| ≤ R :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem abs_sub_truncation_le_sq_div {R : ℝ} (hR : 0 < R) (a : ℝ) : |a - mat_100 R a| ≤ a ^ 2 / R := by
  rw [le_div_iff₀ hR]; unfold mat_100
  rcases le_or_gt a R with h | h
  · rw [min_eq_right h]; rcases le_or_gt (-R) a with h' | h'
    · simp [max_eq_right h']; positivity
    · rw [max_eq_left h'.le, abs_of_neg (by linarith)]; nlinarith
  · rw [min_eq_left h.le, max_eq_right (by linarith), abs_of_pos (by linarith)]; nlinarith

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {f : E → ℝ}

def bounded_continuous_truncation (hf : Continuous f) {R : ℝ} (hR : 0 ≤ R) : E →ᵇ ℝ :=
  ofNormedAddCommGroup (fun z => mat_100 R (f z)) (continuous_const.max (continuous_const.min hf)) R
    fun z => abs_truncate_le hR (f z)

theorem abs_integral_sub_truncation_le (hf : Continuous f) {R : ℝ} (hR : 0 < R) (ρ : Measure E)
    [IsProbabilityMeasure ρ] (h2 : MemLp f 2 ρ) :
    |∫ z, f z ∂ρ - ∫ z, bounded_continuous_truncation hf hR.le z ∂ρ| ≤ (∫ z, f z ^ 2 ∂ρ) / R := by
  have hi := h2.integrable one_le_two; have hc := (bounded_continuous_truncation hf hR.le).integrable ρ
  rw [← integral_sub hi hc, ← integral_div]
  refine (abs_integral_le_integral_abs).trans (integral_mono (hi.sub hc).abs
    (h2.integrable_sq.div_const R) fun z => abs_sub_truncation_le_sq_div hR (f z))

theorem tendsto_integral_of_second_moment_bound {ν : ℕ → Measure E} {finset_spec : Measure E}
    [∀ i, IsProbabilityMeasure (ν i)] [IsProbabilityMeasure finset_spec]
    (hw : ∀ g : E →ᵇ ℝ, Tendsto (fun i => ∫ z, g z ∂ν i) atTop (𝓝 (∫ z, g z ∂finset_spec)))
    (hf : Continuous f) (h2 : ∀ i, MemLp f 2 (ν i)) (h_arg_7398 : MemLp f 2 finset_spec) {B : ℝ}
    (hB : ∀ i, ∫ z, f z ^ 2 ∂ν i ≤ B) : Tendsto (fun i => ∫ z, f z ∂ν i) atTop (𝓝 (∫ z, f z
        ∂finset_spec)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  set C := |B| + ∫ z, f z ^ 2 ∂finset_spec + 1
  have h0 : 0 ≤ ∫ z, f z ^ 2 ∂finset_spec := integral_nonneg fun z => sq_nonneg (f z)
  have hC : 0 < C := by linarith [abs_nonneg B]
  have hR : 0 < 3 * C / ε := by positivity
  have projective_scalar_extension : C / (3 * C / ε) = ε / 3 := by field_simp
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hw (bounded_continuous_truncation hf hR.le)) (ε / 3) (by positivity)
  refine ⟨N, fun i hi => ?_⟩
  have h1 := abs_integral_sub_truncation_le hf hR (ν i) (h2 i)
  have h3 := abs_integral_sub_truncation_le hf hR finset_spec h_arg_7398
  have evr_100 : (∫ z, f z ^ 2 ∂ν i) / (3 * C / ε) ≤ ε / 3 :=
    projective_scalar_extension ▸ div_le_div_of_nonneg_right (by linarith [hB i, le_abs_self B]) hR.le
  have def_100 : (∫ z, f z ^ 2 ∂finset_spec) / (3 * C / ε) ≤ ε / 3 :=
    projective_scalar_extension ▸ div_le_div_of_nonneg_right (by linarith [abs_nonneg B]) hR.le
  rw [abs_le] at h1 h3; have h4 := hN i hi; rw [Real.dist_eq, abs_lt] at h4 ⊢
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2, h4.1, h4.2]

end h_arg_10860

end Ari_102.ContinuousMeasureMaps_1
