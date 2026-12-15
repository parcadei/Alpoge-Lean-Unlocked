module
public import P.NotProjectiveMeasureOfTranscendental_M57519
public import P.ExistsIndependentSectionRatios_M72171
public import P.WeightedFrameFinsetProduct_M68935

@[expose] public section

namespace w_arith.MonotoneChainCompleteness
open ProperIntegralVariety

theorem finite_set_bound_reduction_holds : finite_set_bound_reduction := by
  intro hP hE hD hC k _ _ V A hA
  by_cases h : Algebra.IsAlgebraic (finite_set_bound_reduction.field_generated_by_family A) V.K
  · obtain ⟨m, s, s', hs, hind⟩ := finite_set_bound_reduction.exists_independent_section_ratios hE hD A h
    obtain ⟨m₀, hm₀, f₀, hf₀, hs₀⟩ := finite_set_bound_reduction.exists_nonzero_section_of_projective_measure A hA
    exact finite_set_bound_reduction.independent_section_ratios_common_degree A m s s' (fun i => (hs i).2) hind hm₀ hf₀ hs₀
  · rw [Algebra.isAlgebraic_def] at h
    simp only [not_forall] at h
    obtain ⟨y, hy⟩ := h
    exact absurd hA (finite_set_bound_reduction.not_projective_measure_of_transcendental hP hE hD hC A hy)

end w_arith.MonotoneChainCompleteness
