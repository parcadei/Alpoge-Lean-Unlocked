import P.UniformHypersurfaceHypotheses_M11232
import P.LocalSqErrorCutoffEstimate_M76665

namespace ProjectiveVarieties_1.K

theorem nnreal_log_of_data : UniformHypersurfaceHypotheses → absolute_value_valuation_compatibility := by
  intro o k Ω E _ _ _ _ _ _ _ _ n r m z D y D' μ w π hz hy h_loc_21154 h
  obtain ⟨m', π', p, q⟩ := level_extension_with_witnesses.prime_specialization_of_uniformizer o.exists_homogeneous_of_bounded_polynomial hz hy.tb h_loc_21154
  refine ⟨m', π', p, fun O u i D₁ d un f I => ?_⟩
  obtain ⟨u', i', D₂, d', e, f', a⟩ := q O u i D₁ d f
  obtain ⟨J, b, c⟩ := a I
  have := h O u' i' D₂ d' (e ▸ un) f' J
  rw [e, show wt J i' = wt I i from b] at this
  exact (congrArg (fun x => O.valuation (x * _)) c).trans_le this

end ProjectiveVarieties_1.K
