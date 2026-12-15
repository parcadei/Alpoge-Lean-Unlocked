import P.ScaleDominates_M61470
import P.ExistsUniformValuationBoundOfIsAlgebra_M50417
import P.SymmetricShearConjugation_M00395
set_option autoImplicit false

namespace UniformPoints_1.ValuedCoordinateSpace.C
open UniformPoints_1.C

theorem uniform_derivation_valuation_bound (uniform_points_of_polynomial_bounds : UniformPoints_1.C.intermediate_field_valuation_condition_43) (intermediate_valuation_condition_holds_4 : UniformBounds_1.intermediate_valuation_condition_7) {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ]
    [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (f : UniformBounds_1.OrthogonalTripotentDecomposition z D) (μ : ValuationSubring K → ℕ) (a b : ℕ) :
    valuation_filtration_piece D μ a * valuation_filtration_piece D μ b ≤ valuation_filtration_piece D μ (a + b) :=
  have r := fun m => ((uniform_points_of_polynomial_bounds k K f.fg σ z D f).1 μ m).1
  Submodule.mul_le.2 fun _ p _ q => (r _ _).2 (by simpa only [mul_one] using convex_equivariant_parametrization_mul intermediate_valuation_condition_holds_4 f ((r _ _).1 p) ((r _ _).1 q))

theorem hilbert_growth_and_card_bound (uniform_points_of_polynomial_bounds : UniformPoints_1.C.intermediate_field_valuation_condition_43) (norm_kronecker_eq_mul : UniformBounds_1.multivariate_polynomial_condition_14) (intermediate_valuation_condition_holds_4 : UniformBounds_1.intermediate_valuation_condition_7) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) : UniformPoints_1.C.padic_complex_absolute_value_condition := by
  rintro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E f top f' μ l group_action_of_lie_data ⟨analytic_at_of_local_condition, u, g, tb, n, hg⟩
  have r := (uniform_points_of_polynomial_bounds k K f.fg σ z D f).1 μ
  have h := low fun a m => ((r l).1 _).1 (hg a m)
  obtain ⟨c, c0, hc⟩ := exists_nonzero_unit_weight_parametrization intermediate_valuation_condition_holds_4 f exists_homogeneous_of_bounded_polynomial finite_bound_of_analytic_condition tb n h
  obtain ⟨S, hS⟩ := f.fg
  obtain ⟨d, d0, L, hd⟩ := den intermediate_valuation_condition_holds_4 f norm_kronecker_eq_mul tb n h (Subtype.val : S → K)
  exact ⟨fun c c' => ⟨fg_of_adjoin_ratios_eq_top (fun a => (r a).2.1 group_action_of_lie_data) c, lattice_span_locus_mono (uniform_derivation_valuation_bound uniform_points_of_polynomial_bounds intermediate_valuation_condition_holds_4 f μ) c c'⟩, compact_chart_density_gluing (uniform_derivation_valuation_bound uniform_points_of_polynomial_bounds intermediate_valuation_condition_holds_4 f μ) (((r 0).1 _).2 symmetric_shear_conjugation)
    (fun a => (r a).2.1 group_action_of_lie_data) (trdeg_of_independent_coordinate_polynomials f.tb f'.tb.1) top analytic_at_of_local_condition tb.1 n c0 d0 hg (((r _).1 _).2 hc) hS fun a m =>
      ((r _).1 _).2 (hd a (m.imp_right fun q => ⟨⟨a, q⟩, rfl⟩))⟩

end UniformPoints_1.ValuedCoordinateSpace.C
