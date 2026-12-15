import P.IsIntegralOfPrimeLocalTests_M62199
import P.ExistsFixedTripotentOfIdempotent_M19090

noncomputable section

open Filter Topology MeasureTheory
open scoped ContDiff

namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem effective_forms_of_dedekind_hypothesis : AnalyticHypotheses → polynomial_bound_condition_3 → continuous_derivative_condition_3 → continuous_derivative_condition_1 := by
  intro L ch tendsto_coeff_sum_smul n Z
  obtain ⟨m, ⟨G⟩⟩ := L.extend_with_witnesses n
  obtain ⟨c1, -, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, -⟩ := ch n Z
  have := PolynomialDifferentials_2.exists_left_invariant_measure_map n
  have g := fun x => (L.period_function_space n).2.1 _ (Z.pos x)
  obtain ⟨μ, a, b, h⟩ := PolynomialDifferentials_2.compact_chart_density_gluing volume (is_regular_section (n := n) (M := Z.M)) (fun c y => (toP c y).det * (Z.g (c.symm y)).det.re)
    (fun c s y p => mul_pos (curve_point_vanishing_of_fiber_hypotheses c s y p).2.2 (g _).1) (fun x => ⟨_, (c1 _ (Z.integral_of_derivation_valuation_bounds x)).1, mem_chart_source _ x, by
      refine (PolynomialDifferentials_2.continuous_at_det_real fun j k => (((tendsto_coeff_sum_smul n _ G Z).2.2.1 _ (Z.integral_of_derivation_valuation_bounds x) _ (mem_chart_target _ x)).2.1 j k).continuousAt).congr ?_
      filter_upwards [chart_target_mem_nhds (E n) x] with y p
      rw [local_section_transform_3, (((L.period_function_space n).1 _ ((c1 _ (Z.integral_of_derivation_valuation_bounds x)).2 y p).1).2.2.2.2.2 _).2.2.1, Complex.re_ofReal_mul]⟩)
    fun c c' s s' x p => by
      obtain ⟨d, e, f, -⟩ := integer_ring_criterion_of_saturation c c' s s' x p
      refine ⟨d.of_le (by exact_mod_cast le_top), ?_⟩
      change (toP c (c x)).det * (Z.g (c.symm (c x))).det.re = |(trdeg_of_independent_coordinate_polynomials c c' (c x)).det| * ((toP c' (c' x)).det * (Z.g (c'.symm (c' x))).det.re)
      rw [f, PolynomialDifferentials_2.det_comp_1, c.left_inv p.1, c'.left_inv p.2, abs_of_pos e]
      ring
  refine ⟨μ, a, b, fun c s F hF A p q => (h c s F hF A p q).trans (congrArg _ (funext fun y => ?_))⟩
  rw [Complex.ofReal_mul, ← (g _).2.1]

end ProjectiveVarieties_1.centralizes_rational_vector
