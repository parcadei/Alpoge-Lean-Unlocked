import P.WedgeDerivativePullbackSmul_M39739
import P.AevalPderivPolynomialAeval_M83094

open MvPolynomial MeasureTheory Filter Topology Matrix

namespace ProjectiveVarieties_1.centralizes_rational_vector
open FieldDifferential

theorem subspace_analytic_directional_estimate : ScaledAnalyticConditions → presentation_stability_condition fun _ J _ _ _ D => SubspaceDivisorData.ana_100 J D.ϑ D.ν := fun o σ J J' _ _ D ok p U G G' P commuting_span_involution_bound y hy s hs => by
  obtain ⟨pj, -, sum_vanishes_iff_on_uniqueness_sets⟩ := ok (G' y) (o.spanning_family_vanishing_criterion _ _ _ _ _ _ J' U G' commuting_span_involution_bound.top y hy)
  have pa := commuting_span_involution_bound.patch y hy
  obtain ⟨sum_vanishes_iff_on_uniqueness_sets, mp, pf⟩ := sum_vanishes_iff_on_uniqueness_sets (G y) (P y) pa
  obtain ⟨e, γ, -, cn⟩ := commuting_span_involution_bound.base.canonical
  rw [(o.analytic_ball_bound_1 σ J J' D ok p U G G' P commuting_span_involution_bound y hy).2]
  refine int o.period_function_space (D.K (G' y)).compact_chart_density_gluing (g := fun x => (∑ i, D.γ (G' y) (P y) i x).det.re) (Real.sqrt_nonneg _) (by positivity) (fun _ => sq_nonneg _) ?_ fun x => ?_
  · have := (o.ContinuousMatrixMaps_2 _ _ (fun x => ∑ i, D.γ (G' y) (P y) i x) fun x => ⟨_, (D.Z (G' y)).integral_of_derivation_valuation_bounds x, mem_chart_source _ x,
      continuous_at_gram_of_coordinates o.toAnalyticContinuityHypotheses.toAnalyticLatticeHypotheses.toLatticeSpanningWitness.toExtendedDifferentialHypotheses.toDifferentialHypotheses.toAnalyticHypotheses fun i =>
        let ⟨q, hq⟩ := ((pf i).1 x).2 _ ((D.Z (G' y)).integral_of_derivation_valuation_bounds x) (mem_chart_source _ x); ⟨_, ((pf i).2 _ q x hq).2⟩⟩).comp (Continuous.prodMk_right 0)
    simpa [Function.comp_def] using this
  have hc := (D.Z (G' y)).integral_of_derivation_valuation_bounds x
  obtain ⟨r1, r2⟩ := chart_at_center_eq_self o.D1 _ x
  obtain ⟨q, exists_coordinate_slice_degree_lt_three⟩ := (pj.integral_of_derivation_valuation_bounds _).1 hc x (mem_chart_source _ x)
  generalize chartAt (E (σ.r * σ.n)) x = c at hc r1 r2 exists_coordinate_slice_degree_lt_three
  have on : ∀ᶠ z in 𝓝 (c x), power_series_evaluation_condition (gen (G' y)) (RingHom.id ℂ) (q z) := exists_coordinate_slice_degree_lt_three.2.mono fun z hz => (o.PolynomialReduction_3 _ _ (G' y) _).1.2 hz.2.1
  have ana_103 := exists_coordinate_slice_degree_lt_three.2.self_of_nhds.1.1
  obtain ⟨β, hβ⟩ := (pa.homogeneous_system_of_integral_extension ℂ _ _ on.self_of_nhds).1
  obtain ⟨a1, a2⟩ := (o.rational_matrix_subspace_power_bounds σ J J' (G y) (G' y) (P y) _ _ pa pj).2.2 q (c x) β ana_103 hβ
  have ev : ∀ i, ∀ᶠ z in 𝓝 (c x), power_series_evaluation_condition (gen (G y)) (RingHom.id ℂ) ((P y).field_range_le_of_ratios_generate (RingHom.id ℂ) β (q z) i) ∧ (P y).field_range_le_of_ratios_generate (RingHom.id ℂ) β (q z) i (σ.l β i) = 1 := fun i => by
    obtain ⟨A, b, -⟩ := aev_100 ana_103.differentiableAt ((P y).h β)
    filter_upwards [on, b.continuousAt.eventually_ne hβ] with z a b
    refine ⟨((pa.homogeneous_system_of_integral_extension ℂ _ _ a).2 β b).1 i, ?_⟩
    rw [CompatibleCoordinateModel.field_range_le_of_ratios_generate, ((pa.hom β).2.2 i).1]
    exact div_self b
  choose T T1 adjoint_translation_formula using fun i => exists_tangent_submodule (cn y hy) (ev i).self_of_nhds.1
  have eg : ∀ i, D.γ (G' y) (P y) i x = exists_local_analytic_test (fun z => (P y).field_range_le_of_ratios_generate (RingHom.id ℂ) β (q z) i) (c x) := fun i => by
    have := ((pf i).2 _ _ _ (((o.polynomial_identity_property_1 σ J J' (G y) (G' y) (P y) _ _ pa pj 1 (by simp)).2 _ mp).2 c q x β i hc exists_coordinate_slice_degree_lt_three hβ)).1.self_of_nhds
    simpa only [r2, one_mulVec] using this
  rw [← r1 (D.Ω (G' y) (P y)), sum_vanishes_iff_on_uniqueness_sets.2 c q x β hc exists_coordinate_slice_degree_lt_three hβ, a2, Finset.sum_congr rfl fun i _ => eg i]
  refine o.ComplexMatrixSubspaces _ _ _ (fun i => (P y).field_range_le_of_ratios_generate (RingHom.id ℂ) β (q (c x)) i) T (fun i => exists_polynomial_eval_sum_det (fun z => (P y).field_range_le_of_ratios_generate (RingHom.id ℂ) β (q z) i) (c x)) (σ.l β) (σ.S β) _ s
    (fun i => ⟨T1 i, (adjoint_translation_formula i _).2 ?_, (ev i).self_of_nhds.2, fun a => (sum_eval_partial_derivatives (a1 i).differentiableAt (ev i) a).imp_left (adjoint_translation_formula i _).2⟩)
    fun w hw => hs _ exists_coordinate_slice_degree_lt_three.2.self_of_nhds.2.1 β hβ w fun i => ⟨fun a => (adjoint_translation_formula i _).1 ((hw i).1 a), (hw i).2⟩
  have l := o.PolynomialReduction_3 _ _ (G y) ((P y).field_range_le_of_ratios_generate (RingHom.id ℂ) β (q (c x)) i)
  have m := l.1.1 (ev i).self_of_nhds.1
  exact (l.2.1 m _).2 (l.2.2.2.2 _ (commuting_span_involution_bound.base.form y hy) m).1

end ProjectiveVarieties_1.centralizes_rational_vector
