import P.ScaleDominates_M61470
import P.ExistsUniformValuationBoundOfIsAlgebra_M80183
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.FiniteCoordinates_1.C

theorem complexity_select_option (exists_monic_division_degree_bound : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) (intermediate_valuation_condition_holds_4 : UniformBounds_1.intermediate_valuation_condition_7) (norm_kronecker_eq_mul : UniformBounds_1.multivariate_polynomial_condition_14) (uniform_points_of_polynomial_bounds : UniformPoints_1.C.intermediate_field_valuation_condition_43) (uniform_points_of_valuation_extension_2 : UniformPoints_1.C.local_cover_filtration_membership_criterion) (coefficient_specialization_nonvanishing : UniformPoints_1.C.scale_domination_and_valuation_finiteness) : UniformPoints_1.C.scale_valuation_restriction_condition := by
  intro k K _ _ _ _ fg σ _ _ z D f ι _ b μ w l e T group_action_of_lie_data hb ⟨analytic_at_of_local_condition, y, g, tb, symmetric_shear_conjugation, hg⟩ ⟨j, tr⟩ hT
  have rr := (uniform_points_of_polynomial_bounds k K fg σ z D f).1 μ
  obtain ⟨N, x, 𝒢, pd, fin, pu⟩ := uniform_points_of_valuation_extension_2 k K fg σ z D f ι b μ w group_action_of_lie_data hb
  obtain ⟨O, u, i, A, m, t, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7⟩ := exists_quartic_duplication_matrix f exists_monic_division_degree_bound finite_bound_of_analytic_condition (b j) tr (fun O n => by_contra fun c => n (by
      have := hb O
      rwa [if_neg fun h => c (h j)] at this)) e T hT _ group_action_of_lie_data.choose_spec (fun Φ => exi_138 f intermediate_valuation_condition_holds_4 norm_kronecker_eq_mul analytic_at_of_local_condition tb symmetric_shear_conjugation fun a s => ((rr l).1 _).1 (hg a s))
    𝒢 (fun O s => let ⟨_, _, _, u, i, v, _⟩ := pd O s; ⟨u, i, v⟩) fin (UniformPoints_1.C.valuation_filtration_piece D μ) (fun m => (rr m).2.1 group_action_of_lie_data) (fun m g => ((rr m).1 g).1) pu (UniformPoints_1.C.ScaleDominates k)
    fun O u i T v p s => ((coefficient_specialization_nonvanishing k K fg σ).1 O u i T v p s).imp fun _ q => ⟨q.1, q.2, q.2.2.2.2.1⟩
  exact ⟨O, u, i, A, m, t, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack _, a7⟩
end UniformPoints_1.FiniteCoordinates_1.C
