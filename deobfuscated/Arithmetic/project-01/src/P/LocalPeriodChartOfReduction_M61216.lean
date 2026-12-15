import P.ReductionAndAtlasHypotheses_M18148
import P.ExistsQuarticDuplicationMatrix_M52595

set_option autoImplicit false
noncomputable section

namespace ProjectiveVarieties_1

theorem local_period_chart_of_reduction : ReductionAndAtlasHypotheses → UniformDehomogenizationBounds → LocalPeriodChart := by
  intro o u k L _ _ _ _ hfg σ _ _ z D hD M s hM
  obtain ⟨L', _, _, _, _, ω, hf, hω⟩ := PolynomialNormalization.coordinate_derivative_of_simple_root k L M s hM
  choose D' hD' using fun i => ((o.smooth_hypersurface_condition_1 k L').2.2 L).1 (D i)
  refine ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, D', ω, hf, hω, hD', fun h hh O hO => ?_⟩
  obtain ⟨v, wed_100, hle⟩ := u.algebraic_descent_of_valuation_tests k L hfg σ z D hD M hM _ hh (O.comap (algebraMap L L')) fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hO c
  refine ⟨fun i => algebraMap L L' (v i), wed_100, ?_⟩
  have h1 : (Matrix.of fun a b => D' a (algebraMap L L' (v b))).det = algebraMap L L' (ValuedFieldExtensions_3.DifferentialGeneratingSystem.J.eval_complexity_bound D v) := by
    rw [ValuedFieldExtensions_3.DifferentialGeneratingSystem.J.eval_complexity_bound, RingHom.map_det]
    congr 1
    ext a b
    exact hD' a (v b)
  rw [h1]
  exact PolynomialNormalization.up (algebraMap L L') O hM (by rw [mul_pow, hω, map_mul, map_pow]) hle

end ProjectiveVarieties_1
