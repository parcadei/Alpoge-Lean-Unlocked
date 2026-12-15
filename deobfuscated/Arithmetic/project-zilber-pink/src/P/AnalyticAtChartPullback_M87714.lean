import P.PolynomialSumRangeBound_M54956
import P.DifferentialHeightData_M91580

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.E
open Matrix Complex MvPolynomial finite_scale_index.IsHypersurfacePresentation Filter Topology
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial finite_place_sum ClosedProjectiveEmbedding ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1)
open SiegelGeometry.weighted_degree_sequence_condition (Pol_100 complexify_polynomial_1 difference_eq_sum_self_pairings bounded_weighted_family_estimate rename_option_variables complex_neighborhood_condition rational_growth_condition valuation_neighborhood_condition IsFractionFieldImage exists_residue_specialization exi_101 reindex_fin_succ_apply)
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData exists_rational_matrix_polynomials act_on_analytic_coordinates GermExpressionBound invariant_forms_submodule)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {m₀ l Y : ℕ} {ζ : ℂ} {c₀ : Fin (C.r 3)} {g : TranslatedThresholdFamily} (hx : RationalBoxApproximation.analytic_differential_condition_7) (R : IntegralFieldRealization D g) {j : Bool}
  {v : invariant_forms_submodule g} (wed_100 : v ∈ g.X)
include hx wed_100

theorem analytic_at_chart_pullback {f : complex_coordinate_condition D.n ℝ → ℂ} (hf : f ∈ D.affine_pullback_mem) : AnalyticAt ℂ (fun v => f (R.pt j v)) v :=
  let ⟨_, a, e⟩ := ((hx D).2.1 f hf.1).2.1
  ((a _ ⟨_, (R.mem j v wed_100).1, rfl⟩).comp_of_eq (R.ana_103 j v wed_100) rfl).congr
    ((g.op.eventually_mem wed_100).mono fun w b => (e _ (R.mem j w b).1).symm)
theorem analytic_at_theta_ratio (Λ : iterated_ratio_closure C ζ m₀ l Y) (h0 : C.θ 3 (R.pt j v) c₀ ≠ 0) (a : Λ.A) : AnalyticAt ℂ (fun v => Λ.U c₀ (R.pt j v) a) v :=
  (analytic_at_chart_pullback hx R wed_100 (Λ.integral_of_derivation_valuation_bounds a)).fun_div ((analytic_at_chart_pullback hx R wed_100 ((polynomial_sum_range_bound C).integral_of_derivation_valuation_bounds c₀)).fun_pow _) (pow_ne_zero _ h0)

end finite_scale_index.H.E
