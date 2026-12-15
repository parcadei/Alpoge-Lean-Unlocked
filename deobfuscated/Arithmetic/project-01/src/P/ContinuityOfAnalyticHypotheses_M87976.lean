import P.WedgeDerivativePullbackSmul_M39739
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector
theorem continuity_of_analytic_hypotheses : AnalyticContinuityHypotheses → analytic_differential_condition_2 := by
  intro o σ J J' _ _ D hD p U G G' P hc y hy
  obtain ⟨-, h1, h2⟩ := hD (G' y) (o.spanning_family_vanishing_criterion _ _ _ _ 0 0 J' U G' hc.top y hy)
  have t := (h2 (G y) (P y) (hc.patch y hy)).1.1
  obtain ⟨b, -, ι, fr, -, h⟩ := h1 _ rfl
  obtain ⟨-, ist_100, -, parameter_product_le_1, cubic_threshold_le⟩ := o.DifferentiableMaps_2 _ _ D.𝒢 _ (D.K (G' y)) _ t
  obtain ⟨-, -, -, -, -, -, -, number_field_eq, -, -, card_budget_le⟩ := o.number_field_dedekind_domain_condition_1 _ _ ((o.finite_witnesses_for_derivation_defect_drop _ _ D.𝒢 _).2 (D.K (G' y))).1 _ b fr
  refine ⟨(o.DifferentialNormBounds _ _ D.𝒢 _ (D.K (G' y)) _ t).1, ?_⟩
  rw [valuation_le_aeval_pow, h (P y) 0 _ (fun i => i.elim0) fun i => i.elim0, LinearIsometry.norm_map, ← cubic_threshold_le, ← Completion.norm_coe ((D.K (G' y)).top _),
    ← (number_field_eq _).2.1 (card_budget_le _ ist_100 parameter_product_le_1), ProjectiveImageCriterion.exists_multiple_of_eigenvalue_mem, List.ofFn_zero, List.map_nil, List.prod_nil, one_mulVec]
  exact EuclideanSpace.norm_sq_eq _

end ProjectiveVarieties_1.centralizes_rational_vector
