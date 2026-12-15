import P.ReductionAndAtlasHypotheses_M18148
import P.FieldRangeLeOfRatiosGenerate_M37675

open MvPolynomial

namespace ProjectiveVarieties_1

theorem intermediate_valuation_of_reduction : ReductionAndAtlasHypotheses → evaluation_chart_frequent_nonvanishing := by
  intro _ k E _ _ _ _ p m A τ δ₀ δ y b r _ g symmetric_shear_conjugation
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, r.gen.symm⟩)
  refine ⟨AnalyticNeighborhood_3.field_range_le_of_ratios_generate symmetric_shear_conjugation, fun U Φ s w m => ?_⟩
  obtain ⟨Δ, d0, t, e⟩ := AnalyticNeighborhood_3.galois_prime_set_estimate b.basis symmetric_shear_conjugation
  refine ((AnalyticNeighborhood_3.eventual_galois_of_transcendence_basis d0 w).and_eventually (Filter.eventually_mem_set.2 (s.1.mem_nhds m))).mono fun w' q z => q.1 ?_
  have e' := (comp_aeval_apply τ (Φ w') Δ).symm.trans (congrArg (Φ w') e)
  rwa [map_mul, z, zero_mul, _root_.funext (s.2.2 w' q.2)] at e'

end ProjectiveVarieties_1
