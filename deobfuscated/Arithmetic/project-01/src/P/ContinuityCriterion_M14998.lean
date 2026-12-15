import P.HomogeneousEliminationData_M21129
import P.IsIntegralOfPrimeLocalTests_M92011

noncomputable section
open Filter Topology

namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem continuity_criterion : elimination_differentiation_condition := by
  intro n N k d J G Ω D O l L P g ne
  refine ⟨_, sum_finite_place_le_height.exists_finite_valuation_neighborhood l g.domains_open.1, fun q => L (sum_finite_place_le_height.isi_100 l q), L.continuous.comp_continuousOn ((sum_finite_place_le_height.continuous_on_quadratic_domain l).mono Set.inter_subset_left),
    fun t m h M _ ε e => ?_⟩
  have ana_103 : ∀ y ∈ D, AnalyticAt ℂ (fun y => P (y, t)) y := fun y q =>
    AnalyticAt.comp (g := P) (f := fun y => (y, t)) (g.ana_103 (y, t) ⟨q, m⟩) (analyticAt_id.prod analyticAt_const)
  obtain ⟨c, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := sum_finite_place_le_height.exists_chart_for_parameter_fiber (pj := proj_comp_smul_add) (fun _ _ _ => rfl) l (C := con_100 (G t)) (p := fun y => P (y, t)) g.domains_open.1 g.domains_open.2.1 ne L
    (fun y q => (ana_103 y q).continuousAt.continuousWithinAt) (fun z q => ⟨q.1, fun a a0 => ⟨smul_ne_zero a0 q.1, fun j => sum_finite_place_le_height.hom (h j) a (q.2 j)⟩⟩)
    (fun y q => ⟨(g.mem y q t m).1, (g.mem y q t m).2.1, (g.mem y q t m).2.2.1⟩) (g.exists_theta_mem_mul_with_smul_identity t m) e.1 e.2
  refine ⟨c, c1, c2, fun x q => ?_⟩
  have r : c x ∈ D := c1 ▸ c.map_source q
  refine ⟨curve_point_vanishing_of_fiber_hypotheses x, ((integer_ring_criterion_of_saturation _ r).trans (congrArg ε (c.left_inv q))).symm, q, ?_⟩
  filter_upwards [g.domains_open.2.1.mem_nhds r] with y s
  refine ⟨⟨ana_103 y s, sum_finite_place_le_height.scalar_eq_zero_of_tangent_relation l L (ana_103 y s) ?_⟩, (g.mem y s t m).1.1, integer_ring_criterion_of_saturation y s, (g.mem y s t m).2.2.2⟩
  filter_upwards [g.domains_open.2.1.mem_nhds s] with z u
  exact ⟨(g.mem z u t m).2.1, (g.mem z u t m).2.2.1⟩

end ProjectiveVarieties_1.centralizes_rational_vector
