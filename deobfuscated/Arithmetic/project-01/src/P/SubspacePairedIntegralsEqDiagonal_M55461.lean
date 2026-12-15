import P.WedgeDerivativePullbackSmul_M39739
import P.ExistsChartForParameterFiber_M12078

open MvPolynomial MeasureTheory Filter Topology

namespace ProjectiveVarieties_1.centralizes_rational_vector
open DifferentiableFieldMaps

theorem subspace_paired_integrals_eq_diagonal : ScaledAnalyticConditions → presentation_stability_condition fun _ J _ _ _ D => SubspaceDivisorData.paired_integrals_eq_diagonal J D.ϑ := fun o σ J J' _ _ D ok p U G G' P commuting_span_involution_bound ne => by
  obtain ⟨Q, β, A, h1, h2⟩ := o.polynomial_map_differential_condition σ J J' p U G G' P commuting_span_involution_bound ne
  refine ⟨fun i => ope_100 p finProdFinEquiv ⁻¹' A i, fun i => Q i ∘ ope_100 p finProdFinEquiv, β,
    fun i => ⟨(ope_100 p finProdFinEquiv).continuous.measurable (h1 i).1, fun z hz => ?_⟩, fun y hy => ?_⟩
  · obtain ⟨-, ⟨Ω, D, O, l, L, g, s, s'⟩, h⟩ := h1 i
    refine ⟨s (s' hz).2, (g.ana_103 _ (s' hz)).comp ((ope_100 p finProdFinEquiv).analyticAt z), (h _ hz).1, ?_, fun i' z' hz' t e e' => ?_⟩
    · filter_upwards [(ope_100 p finProdFinEquiv).continuous.continuousAt.preimage_mem_nhds ((g.domains_open.2.1.prod g.domains_open.2.2).mem_nhds (s' hz))] with q hq
      exact (g.mem _ hq.1 _ hq.2).1.1
    · exact ((h _ hz).2 i' _ hz' t e e').imp_right fun a => reindex_operator_injective _ a
  obtain ⟨pj, -, sum_vanishes_iff_on_uniqueness_sets⟩ := ok (G' y) (o.spanning_family_vanishing_criterion _ _ _ _ _ _ J' U G' commuting_span_involution_bound.top y hy)
  obtain ⟨sum_vanishes_iff_on_uniqueness_sets, -⟩ := sum_vanishes_iff_on_uniqueness_sets (G y) (P y) (commuting_span_involution_bound.patch y hy)
  have mul_pair_indexed_matrix_apply : ∀ i, MeasurableSet {w | (w, y) ∈ A i} := fun i => measurable_prodMk_right (h1 i).1
  rw [(o.analytic_ball_bound_1 σ J J' D ok p U G G' P commuting_span_involution_bound y hy).2]
  refine ((o.DifferentialNormBounds _ _ D.𝒢 _ (D.K (G' y)) _ sum_vanishes_iff_on_uniqueness_sets.1).2 (fun i => {x | ∃ w ∈ {w | (w, y) ∈ A i}, D.ε (G' y) x = proj_comp_smul_add (Q i (w, y))}) (fun i => {w | (w, y) ∈ A i})
    (fun i w => (P y).gram_form_eq_quadratic_of_sum (RingHom.id ℂ) (β i) (Q i (w, y)) (exists_homogeneous_of_bounded_polynomial (fun w => Q i (w, y)) w)) (fun x => ?_) fun i => ⟨mul_pair_indexed_matrix_apply i, fun ⟨x, w, hw, _⟩ => ?_⟩).trans
    (le_of_eq (tsum_congr fun i => ?_))
  · obtain ⟨z, hz, e⟩ : D.ε (G' y) x ∈ proj_comp_smul_add '' con_100 (G' y) := pj.lines.2 ▸ Set.mem_range_self x
    obtain ⟨i, w, a, m, rfl⟩ := h2 y hy z hz
    exact ⟨i, w, m, e.symm.trans ((o.PolynomialReduction_3 _ _ (G' y) _).2.2.1 a (left_ne_zero_of_smul hz.1))⟩
  · obtain ⟨-, ⟨Ω, D', O, l, L, g, s, s'⟩, h⟩ := h1 i
    obtain ⟨c, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := exists_chart_for_parameter_fiber o.sum_finite_place_le_height g pj (B := {w | (w, y) ∈ A i}) (fun w hw => s' hw) ⟨w, hw⟩
    refine ⟨c, c1, c2, fun x hx => ?_⟩
    have hx := c2.le hx
    have t := sum_vanishes_iff_on_uniqueness_sets.2 c (fun w => Q i (w, y)) x (β i) c1 (curve_point_vanishing_of_fiber_hypotheses x hx.1) (h (c x, y) hx.2).1
    exact t
  · obtain ⟨m, ⟨Ω, D', O, l, L, g, s, s'⟩, h⟩ := h1 i
    rw [lintegral_reindex_complex finProdFinEquiv]
    refine setLIntegral_congr_fun (measurable_prodMk_left ((ope_100 p finProdFinEquiv).continuous.measurable m)) fun z hz => ?_
    have e := funext (coordinate_derivative_reindex finProdFinEquiv (Q i) y z (g.ana_103 _ (s' hz)).differentiableAt)
    exact congrArg (fun w => ‖(P y).gram_form_eq_quadratic_of_sum (RingHom.id ℂ) (β i) (Q i (z ∘ finProdFinEquiv.symm, y)) w‖ₑ ^ 2) e.symm

end ProjectiveVarieties_1.centralizes_rational_vector
