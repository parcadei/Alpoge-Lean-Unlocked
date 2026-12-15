import P.ExistsMultipleOfEigenvalueMem_M99354
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace ContinuousMatrixMaps_2
variable {n : ℕ}

theorem pull_add_smul (A : E n →L[ℝ] E n) (g g' : transform_compatible n) (a : ℂ) : pull A (g + a • g') = pull A g + a • pull A g' := by
  simp only [pull, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem submodule_limit_model_add {Z : CompactChartedSpace n} (g g' : Z.M → transform_compatible n) (a : ℂ) (c : AnalyticLocalSection n Z.M) (y : E n) :
    local_section_transform_3 (fun x => g x + a • g' x) c y = local_section_transform_3 g c y + a • local_section_transform_3 g' c y := pull_add_smul _ _ _ _

theorem tangent_minor_cross_identity (C : DifferentialHypotheses) {Z : CompactChartedSpace n} (g g' : Z.M → transform_compatible n) {c : AnalyticLocalSection n Z.M} (hc : differentiable_chart_transitions c) {x : Z.M} (hx : x ∈ c.source) :
    (local_section_transform_3 g c (c x)).det.re / (local_section_transform_3 g' c (c x)).det.re = (g x).det.re / (g' x).det.re := by
  obtain ⟨-, -, -, -, -, height_succ_le_pow_two⟩ := (C.period_function_space n).1 _ (((C.D1 n Z).1 c hc).2 _ (c.map_source hx)).1
  have pos : 0 < (toP c (c x)).det := ((C.D1 n Z).2.2.1 c ((C.D1 n Z).1 c hc).1 _ (c.map_source hx)).2.2
  rw [local_section_transform_3, local_section_transform_3, c.left_inv hx, (height_succ_le_pow_two _).2.2.1, (height_succ_le_pow_two _).2.2.1, re_ofReal_mul, re_ofReal_mul, mul_div_mul_left _ _ pos.ne']

end ContinuousMatrixMaps_2

theorem continuity_of_differential_hypotheses : DifferentialHypotheses → continuous_real_det_ratio := fun C n Z γ h => by
  refine continuous_iff_continuousAt.2 fun q => ?_
  obtain ⟨c, hc, hx, hγ⟩ := h q.2
  obtain ⟨m, ⟨G⟩⟩ := C.extend_with_witnesses n
  obtain ⟨p, s, -⟩ := (C.number_field_extension_property n _ G Z).2.2.1 c hc _ (c.map_source hx)
  have h1 : ContinuousAt (local_section_transform_3 Z.g c) (c q.2) :=
    continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (s j k).continuousAt
  have h2 : ContinuousAt (fun q : ℝ × Z.M => c q.2) q :=
    ContinuousAt.comp (g := c) (c.continuousAt hx) continuous_snd.continuousAt
  have h0 : Continuous fun g : transform_compatible n => g.det.re := Complex.continuous_re.comp continuous_id.matrix_det
  have h3 : ContinuousAt (fun q : ℝ × Z.M => local_section_transform_3 Z.g c (c q.2)) q :=
    ContinuousAt.comp (g := local_section_transform_3 Z.g c) (f := fun q : ℝ × Z.M => c q.2) h1 h2
  have h4 : ContinuousAt (fun q : ℝ × Z.M => local_section_transform_3 γ c (c q.2)) q :=
    ContinuousAt.comp (g := local_section_transform_3 γ c) (f := fun q : ℝ × Z.M => c q.2) hγ h2
  have h5 : ContinuousAt (fun q : ℝ × Z.M => ((q.1 : ℝ) : ℂ)) q := (continuous_ofReal.comp continuous_fst).continuousAt
  have abv_100 : ContinuousAt (fun q : ℝ × Z.M => (local_section_transform_3 γ c (c q.2) + (q.1 : ℂ) • local_section_transform_3 Z.g c (c q.2)).det.re /
      (local_section_transform_3 Z.g c (c q.2)).det.re) q :=
    (h0.continuousAt.comp (h4.add (h5.smul h3))).div (h0.continuousAt.comp h3) ((C.period_function_space n).2.1 _ p).1.ne'
  refine abv_100.congr ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hx)] with u hu
  rw [← ContinuousMatrixMaps_2.submodule_limit_model_add]
  exact ContinuousMatrixMaps_2.tangent_minor_cross_identity C _ _ hc hu

end ProjectiveVarieties_1.centralizes_rational_vector
