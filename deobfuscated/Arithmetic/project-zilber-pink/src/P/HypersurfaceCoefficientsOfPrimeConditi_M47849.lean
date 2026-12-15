import P.FiltrationBoundOfMatrixReduction_M24680
import P.PeriodFunctionSpace_M80517
import P.ScaledFromColsWeightLe_M34315
import P.PadicComplexValuationPartialDeriv_M97688
import P.PadicComplexValuationPartialDeriv_M03807
import P.NaturalBoundOfOrbitComparison_M43573
import P.ExistsUniformPolynomialExponent_M47665
import P.FiltrationGrowthMajorant_M06815

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.FiniteVariableFamily
open finite_scale_index
variable {R : ℕ} {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} {t : Fin 2 → transform_compatible D.n ℚ}
theorem hypersurface_coefficients_of_prime_condition (h : prime_finset_condition_6.matrix_pair_coordinate_condition R D y t) : (hypersurface_coefficient_family D y t).p R :=
  let ⟨s, J, j, E, r, A, P, a, b, c, d, e⟩ := h.2.1
  ⟨⟨height_growth_bounds_iff.2 s, R, le_rfl, J, j, E, r, A, P, a, b, c, d, e.1, e.2⟩, h.2.2.1, fun i => iterated_ideal_bounds_iff.2 (h.2.2.2 i)⟩
theorem candidate_of_compatible_transform {s H φ c} (h : prime_finset_condition_6.presentation_transform_compatible R D s H φ c) : (integral_matrix_candidates H φ c).p R := ⟨height_growth_bounds_iff.2 h.2.1, iterated_ideal_bounds_iff.2 h.2.2.1, h.2.2.2⟩
theorem exists_symplectic_lattice_comparison (h : prime_finset_condition_6.ValuationPullbackBounds R D y t) : polynomial_differentiation_condition_1.ValuationPullbackBounds D y t ∧ (IsSymplecticLatticeComparison D y t).p R :=
  let ⟨m, ρ, ψ, a, z, e, d⟩ := h
  ⟨⟨m, ρ, ψ, a, z, e, d.exists_limit_polynomial_system.1⟩, hypersurface_coefficients_of_prime_condition d.exists_limit_polynomial_system.2, R, le_rfl, m, ρ, ψ, a, z, e, d.exists_limit_polynomial_system.1, ⟨hypersurface_coefficients_of_prime_condition d.exists_limit_polynomial_system.2, d.sz.1, fun i => iterated_ideal_bounds_iff.2 (d.sz.2.1 i),
    iterated_ideal_bounds_iff.2 d.sz.2.2.1, iterated_ideal_bounds_iff.2 d.sz.2.2.2.1, fun p => d.sz.2.2.2.2.1 p.1 p.2, fun i => iterated_ideal_bounds_iff.2 (d.sz.2.2.2.2.2 i)⟩, fun i =>
    let ⟨H, φ, c, y', t', h1, h2, v⟩ := d.sub i
    ⟨H, φ, c, y', t', h1.1, h2.1, ⟨hypersurface_coefficients_of_prime_condition h2, candidate_of_compatible_transform h1⟩, fun j => let ⟨H', φ', c', e', g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := v j
      ⟨H', φ', c', e', g1.1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial.1, candidate_of_compatible_transform g1, iterated_ideal_bounds_iff.2 level_subgroup_of_matrix_and_polynomial.2.1, R, le_rfl, level_subgroup_of_matrix_and_polynomial.2.2⟩⟩⟩
theorem differential_bound_of_fraction_generators (exists_integral_commutator_expansion : polynomial_differential_condition_15.unit_valuation_locus_realization) {F : ℕ → ℕ} (g : GradedFractionGenerators F) : X.analytic_map_differential_bound (mem_succ_of_bounded_iteration F) := fun n R b l => (polynomial_differential_condition_15.RationalSymplecticTransport.analytic_differential_norm_estimate b exists_integral_commutator_expansion l).imp fun _ h =>
  ⟨h.1.trans (((ack_mono_right 6).iterate 18 (J.id_le_prime_power_window g R)).trans (NumberFieldPolynomials_5.auxiliary_value_le_iteration_bound g (by decide))), h.2⟩
theorem theta_bound_of_differential_continuity [Sc] {S : DerivationEmbeddingInvariance} (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (exists_integral_commutator_expansion : polynomial_differential_condition_15.unit_valuation_locus_realization) (bounded_complexity_polynomial_locus : polynomial_differentiation_condition_1.theta_relation_condition_2 S) (bounded_relation_complexity_of_section_coordinate : W.theta_valuation_condition S) (bounded_aeval_int : finite_scale_index.absolute_value_hypothesis) (pr : polynomial_differentiation_condition_1.minor_vanishing_differential_condition) (exi_145 : polynomial_differential_condition_15.field_range_continuous_differential_condition)
    (has_deriv_at_linear_exp_action : polynomial_differential_condition_15.derivation_with_prescribed_basis_values) (sc : polynomial_differential_condition_15.unit_ball_jacobian_sq_bound) (eval_complexity_bound : polynomial_differential_condition_15.polynomial_boundedness) (tb : W.valued_field_descent) (commuting_span_involution_bound : polynomial_differential_condition_15.matrix_growth_condition_1) (uniform_bound_self_adjoint_integral_matrix : polynomial_differential_condition_15.differential_operator_continuity_condition) (em : polynomial_differentiation_condition_1.polynomial_bound_on_tagged_preservation) (matrix_transform_bound_mono_1 : polynomial_differentiation_condition_1.polynomial_dimension_condition_4) (zp : smooth_action_condition_1.polynomial_specialization_condition_3)
    (measure_estimate_of_continuous_graph : is_adjoint_weight_basis.matrix_linear_independence_hypothesis) (fa : polynomial_differentiation_condition_1.finite_matrix_factorization_with_den_bounds) (iterated_directional_deriv : is_adjoint_weight_basis.matrix_linear_independence_condition) : X.period_function_space_2 (complex_scalar_tuple_condition (arithmetic_function_family_of_intertwining 105)) S := by
  rintro D n R ⟨y, t, c⟩ d l
  obtain ⟨cr, z⟩ := exists_symplectic_lattice_comparison c
  have b : ContainsSpecialLinear_1 R := (height_growth_bounds_iff.1 z.1.1.1).1
  have cut : polynomial_differentiation_condition_1.CutOutInWeight_1 D y t := let ⟨_, _, _, _, _, _, h⟩ := cr; h.cut
  have m : ∀ k x, Nat.ble k (arithmetic_function_family_of_intertwining 104) = true → complex_scalar_tuple_condition k x ≤ complex_scalar_tuple_condition (arithmetic_function_family_of_intertwining 104) x := fun k x h => valuation_bound_mono_3 (Nat.le_of_ble_eq_true h) le_rfl
  have m' : ∀ k, Nat.ble k (arithmetic_function_family_of_intertwining 104) = true → complex_scalar_tuple_condition k R ≤ complex_scalar_tuple_condition (arithmetic_function_family_of_intertwining 104) (complex_scalar_tuple_condition (arithmetic_function_family_of_intertwining 104) R) := fun k h => (m k R h).trans (le_expanded_bound_of_level_le _ _)
  have u : ∀ {P : ℕ → Prop} k, Nat.ble k (arithmetic_function_family_of_intertwining 104) = true → (∃ c ≤ complex_scalar_tuple_condition k R, P c) → ∃ c ≤ complex_scalar_tuple_condition (arithmetic_function_family_of_intertwining 104) (complex_scalar_tuple_condition (arithmetic_function_family_of_intertwining 104) R), P c :=
    fun k h => .imp fun _ a => ⟨a.1.trans (m' k h), a.2⟩
  have v : ∀ {P : ℕ → Prop} k, Nat.ble k (arithmetic_function_family_of_intertwining 104) = true → (∃ c ≤ A k R, P c) → ∃ c ≤ complex_scalar_tuple_condition (arithmetic_function_family_of_intertwining 104) (complex_scalar_tuple_condition (arithmetic_function_family_of_intertwining 104) R), P c :=
    fun k h => .imp fun _ a => ⟨a.1.trans ((generated_subring_le k R).trans (m' k h)), a.2⟩
  obtain ⟨c₁, l₁, h⟩ := (zp D y t cr n).differential_elimination_bound (R := R) ⟨z, l, trivial⟩
  obtain ⟨w₀, l₂, wei_121, h⟩ := h.differential_elimination_bound (R := R) ⟨z, l, trivial⟩
  obtain ⟨c₂, l₃, e⟩ := (em w₀ wei_121 D y t cut n).differential_elimination_bound (R := complex_scalar_tuple_condition (arithmetic_function_family_of_intertwining 104) R) ⟨(hypersurface_coefficient_family D y t).mono z.1 (le_expanded_bound_of_level_le _ _), l.trans (le_expanded_bound_of_level_le _ _), l₂⟩
  obtain ⟨c, lc, h⟩ := polynomial_differential_condition_15.T.uniform_weight_cutout_bound (w₀ := w₀) (b.trans (m' 0 rfl)) matrix_reduction_of_auxiliary_bounds exists_integral_commutator_expansion bounded_complexity_polynomial_locus bounded_relation_complexity_of_section_coordinate cut (l.trans (m' 0 rfl)) d
    ⟨c₁, le_trans l₁ (le_expanded_bound_of_level_le _ _), wei_121, fun D ι X t a b c d M w B e f g => let ⟨r, z, w', v, h1, h2, h3, h4, h5⟩ := h D ι X t a b c d M w B e f g
      ⟨r, z, w', v, h1, h2, h3, h4, fun l y a b c d e => (h5 l y a b c d e).imp_right (.imp fun _ x => ⟨x.1, fun i => ⟨(x.2 i).1, (x.2 i).2⟩⟩)⟩⟩
    ⟨c₂, le_trans l₃ (m _ _ rfl), e.padic_complex_valuation_partial_deriv.elim fun _ x => x⟩
    (u _ rfl (((matrix_transform_bound_mono_1 D y t cut n).differential_elimination_bound (R := R) ⟨z.1, l, trivial⟩).imp fun _ x => ⟨x.1, x.2.padic_complex_valuation_partial_deriv.elim fun _ x => x⟩))
    (u _ rfl (((measure_estimate_of_continuous_graph D y t cut n).differential_elimination_bound (R := R) ⟨z.1, l, trivial⟩).imp fun _ x => ⟨x.1, x.2.padic_complex_valuation_partial_deriv.elim fun _ x => x⟩))
    (v _ rfl (polynomial_differential_condition_15.continuation_norm_bound b exists_integral_commutator_expansion pr l)) (v _ rfl (polynomial_differential_condition_15.K.exists_bounded_filtration_constant b bounded_aeval_int exists_integral_commutator_expansion pr exi_145 commuting_span_involution_bound uniform_bound_self_adjoint_integral_matrix l)) (v _ rfl (polynomial_differential_condition_15.H.X.natural_bound_of_orbit_comparison b bounded_aeval_int exists_integral_commutator_expansion pr exi_145 has_deriv_at_linear_exp_action sc eval_complexity_bound tb commuting_span_involution_bound uniform_bound_self_adjoint_integral_matrix l))
    (v _ rfl (polynomial_differential_condition_15.RationalSymplecticTransport.analytic_differential_norm_estimate b exists_integral_commutator_expansion l)) (u _ rfl ((fa n).differential_elimination_bound (R := R) l)) (u _ rfl ((iterated_directional_deriv n).differential_elimination_bound (R := R) l))
  refine ⟨c, lc.trans ((generated_subring_le 99 _).trans ?_), h⟩
  rw [← iterate_add_2, ← iterate_add_2]
  exact valuation_bound_mono_3 (Nat.le_of_ble_eq_true rfl) le_rfl
end PolynomialMethods.FiniteVariableFamily
