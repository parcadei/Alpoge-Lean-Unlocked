import P.ExistsAnalyticInverseAdd_M72294
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.DependentOverSetMono_M41125
import P.DefinableVectorCombination_M48657
import P.UniformPowerMemTransformSet_M28889
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix IsHypersurfacePresentation
open multivariate_polynomial_analytic_hypothesis (Pad_200 Ari_100 Eqv pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition exists_monic_division_degree_bound)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [hp : Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p}
variable {Y c₀ Λ} {P : WittCoordinateLift e} {b γ ϱ N f h₁ Q Z Δ} {𝔱 : RootCorootAxioms D.n} {r₀ c c' : ℕ}
omit hp in
theorem algebraic_conjugate_bounds {ζ ζ' : ℂ} (h : IsAlgebraic ℚ ζ) (h' : IsAlgebraic ℚ ζ') :
    PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds ζ).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds ζ')) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (z : ℂ) => IsAlgebraic ℚ z ∧ ∀ σ : ℂ ≃+* ℂ, σ z = z → σ ζ = ζ ∧ σ ζ' = ζ' :=
  PolynomialMethods.ArithmeticPolynomial_4.exi_101 9 (exists_algebraic_fixed_generator h h') fun R b s => (PolynomialMethods.ArithmeticPolynomial_4.Pol_101.polynomial_prime_criterion_7 R _ _ b s.1 s.2).imp fun _ k => ⟨k.1, PolynomialMethods.ArithmeticPolynomial_4.IntegralPolynomialExtensions_1.dependent_range_iff_algebraic k.1, k.2⟩
omit hp in
theorem number_field_extension_bound_10 : intermediate_field_descent_2 := by
  rintro S ⟨env, rec, root, adic_matrix_lifting_of_estimates, grp, -, split_frame_polynomial_bound, base, rat, field_condition_of_theta_valuation, matrix_criterion_of_valuation_reduction, tor, pass, exists_nonzero_specialization_factor, theta, germ_bound_of_invertible_intertwiner, den, ord, -, -⟩ hb exists_common_valuation_denominator D complexity_select_option r₀ hr h2
  obtain ⟨g, c1, ζ, map_zeta_ratio_inv_action, env⟩ := env D complexity_select_option
  obtain ⟨nat_matrix_to_real, ζ', hR, determinant_product_equations_of_fintype, rec⟩ := rec D complexity_select_option
  obtain ⟨eq_zero_of_forall_lie_eq_zero, hT, root⟩ := root D (3 * r₀) (by omega)
  obtain ⟨z, unit_equation_ratio_height_le, four_tuple_coordinates⟩ := algebraic_conjugate_bounds map_zeta_ratio_inv_action determinant_product_equations_of_fintype
  obtain ⟨weierstrass_coordinate_data, hY, adic_matrix_lifting_of_estimates⟩ := adic_matrix_lifting_of_estimates D _ g complexity_select_option
  obtain ⟨c2, -, grp⟩ := grp D _ g complexity_select_option
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, split_frame_polynomial_bound⟩ := split_frame_polynomial_bound D _ g complexity_select_option
  obtain ⟨integer_ring_criterion_of_saturation, -, base⟩ := base D _ g complexity_select_option
  obtain ⟨curve_point_bound_of_auxiliary_bounds, -, rat⟩ := rat D _ g complexity_select_option
  obtain ⟨valuation_extension_of_approximation, -, field_condition_of_theta_valuation⟩ := field_condition_of_theta_valuation D _ g complexity_select_option
  obtain ⟨polynomial_reduction_of_finite_count, -, matrix_criterion_of_valuation_reduction⟩ := matrix_criterion_of_valuation_reduction D _ g complexity_select_option
  obtain ⟨polynomial_criterion_of_valuation_bounds, -, tor⟩ := tor g.toHomogeneousMonomialCircuit
  obtain ⟨coordinate_field_const, hP, pass⟩ := pass D _ g complexity_select_option
  obtain ⟨polynomial_elimination_of_local_criteria, -, exists_nonzero_specialization_factor⟩ := exists_nonzero_specialization_factor D _ g complexity_select_option
  obtain ⟨h_mem_1919, -, ord⟩ := ord D _ g complexity_select_option
  obtain ⟨polynomial_degree_hypothesis_holds, -, hb⟩ := hb D _ g complexity_select_option
  obtain ⟨_, theta⟩ := theta D
  obtain ⟨continuous_dbar_norm_sq_sum, den⟩ := den D
  have h0 : 0 < eq_zero_of_forall_lie_eq_zero * (coordinate_field_const * nat_matrix_to_real) := by positivity
  obtain ⟨tot_100, -, exists_common_valuation_denominator⟩ := exists_common_valuation_denominator r₀ _ hr.out.pos h0 D _ g complexity_select_option
  refine ⟨_, c1 + nat_matrix_to_real + weierstrass_coordinate_data + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + curve_point_bound_of_auxiliary_bounds + valuation_extension_of_approximation + polynomial_reduction_of_finite_count + polynomial_criterion_of_valuation_bounds + coordinate_field_const + polynomial_elimination_of_local_criteria + h_mem_1919 + polynomial_degree_hypothesis_holds + tot_100 + r₀, z, h0, unit_equation_ratio_height_le,
    fun p v y u cp cont_diff_at_smul_fderiv_apply cg hc hz good mk => ?_⟩
  haveI := Fact.mk v.hp.1
  obtain ⟨e, rfl, eg⟩ := env p v (by omega) cp (four_tuple_coordinates _ hz).1
  have G : rational_matrix_algebra_extension_condition e := fun a h => ⟨((split_frame_polynomial_bound p e eg (by omega)).2 a ((grp p e eg (by omega)).2.1 h)).1,
    (((grp p e eg (by omega)).1 _ (.inl (.inr rfl))).2 a h).2⟩
  have R : admissible_parameter_pair e (3 * r₀) nat_matrix_to_real eq_zero_of_forall_lie_eq_zero := ⟨fun x 𝔱 f u => rec p e.v x 𝔱 f u (by omega) (four_tuple_coordinates _ hz).2, root p⟩
  obtain ⟨Y, adic_matrix_lifting_of_estimates⟩ := adic_matrix_lifting_of_estimates p e eg (by omega)
  obtain ⟨E, b, γ, root_system_element, bs⟩ := base p e eg (by omega) y u good mk
  obtain ⟨η, h_le_2666, h_le_4011, h_le_4886, eta_lt_quarter⟩ := (matrix_criterion_of_valuation_reduction p e eg (by omega) ⟨⟨r₀, hr.out⟩, (by omega : r₀ ≠ p)⟩ _ b γ u h2 bs mk root_system_element cont_diff_at_smul_fderiv_apply cg).1
  obtain ⟨j, sj⟩ := (rat p e eg (by omega) _ b γ bs).2.2 η h_le_2666 h_le_4011
  obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, m, hm, -, pp⟩ := ((rat p e eg (by omega) _ b γ bs).2.1 η j sj).2 h_le_4886
  have wn := bs.2.2.2.2.2
  have is_semisimple_ad_of_commuting := field_condition_of_theta_valuation p e eg (by omega) _ b γ bs
  obtain ⟨ϱ, t1, t2, matrix_submodule_bound_combined⟩ := tor p e.toLoc (congrArg LocalSubgroupData.toHomogeneousMonomialCircuit eg) (by omega) b {j ^ m} (mem_growth_group_and_core wn).1 is_semisimple_ad_of_commuting.1 bs.2.2.1 (by
    simp only [Finset.mem_singleton, forall_eq]
    exact ⟨pow_mem derivation_coordinate_eq_sum m, is_semisimple_ad_of_commuting.2 _ _ pp, (map_pow e.σ.mapMatrix j m).trans (congrArg (· ^ m) deriv_eq_sub_base_value), Commute.pow_left tensor_valuation_bound m, trivial,
      pp.2.2⟩)
  obtain ⟨B, hB⟩ := exists_pow_bound_entries (p := p) e.v.ν ϱ
  obtain ⟨f, h₁, Q, Z, Δ, zero_free_polydisc_iff_ring_bifiltration⟩ := pass p e eg (by omega) _ Y adic_matrix_lifting_of_estimates ⊤ _ b γ ϱ B bs (mem_growth_group_and_core wn).2 t1 t2 hB
  obtain ⟨c, x, h, a1, a2⟩ := zero_free_polydisc_iff_ring_bifiltration.unit
  obtain ⟨𝔱, -, -, mt, -, -, -, -, -, -, -, ta, -⟩ := exists_nonzero_specialization_factor p e eg (by omega) Z c x h _ _ _ a1 a2 pp.1.1 pp.1.2.1
    (zero_free_polydisc_iff_ring_bifiltration.fix _ _ pp (matrix_submodule_bound_combined _ (Finset.mem_singleton_self _))) (eta_lt_quarter.pow hm)
  have ta := ta γ (mem_integral_set_of_level_three bs.2.2.2.1) pp.2.1.symm
  obtain ⟨a, ha⟩ := hb p e eg (by omega) (2 * (coordinate_field_const * (B + 1)))
  obtain ⟨x, hx, w, w', E', -, lw, mv, st⟩ := ord p e eg (by omega) _ _ Y ⊤ 0 ⊤ _ b γ ϱ _ f h₁ Q Z Δ a hY hP adic_matrix_lifting_of_estimates (simple_pole_generator_criterion bs).1
    (simple_pole_generator_criterion bs).2 bs wn zero_free_polydisc_iff_ring_bifiltration ha
  obtain ⟨α, β, -, -, -, -, -, -, integral_polynomial_hypothesis_of_aux_conditions, iterate_five_apply, mt', h_loc_5229, δ, d1, d2, d3, analytic_complexity_bound⟩ := zero_free_polydisc_iff_ring_bifiltration.prime_power_move_estimate R G (by omega) hR bs.2.2.2.1 mt ta mv (coordinate_field_const * nat_matrix_to_real)
  obtain ⟨t, ht, sp⟩ := (germ_bound_of_invertible_intertwiner D _ x mt').2
  obtain ⟨θ, N, -, h_le_4518, -, h_loc_18791⟩ := theta x hx.1 t (∑ i, (t i).natAbs) (fun i => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast Finset.single_le_sum (f := fun i => (t i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)) (ad_mul_vec_eq_zero_of_mem mt'.1.2.2 ((mt'.2 _).1 ht))
  have h_loc_8123 := h_loc_18791 1 one_pos
  rw [pow_one] at h_loc_8123
  have i0 : root_datum_compatible D _ θ := ⟨h_le_4518.2.1, (ideal_point_of_weighted_pullback h_le_4518).2.1, fun z hz => (h_loc_8123.2 z).2 ((mt'.2 z).1 hz _ ht)⟩
  have h_exists_141 := sp.trans (Nat.add_le_add_right (Nat.sub_le_sub_right (finite_conjugates_of_integral_tuple h_loc_8123.1) 1) _)
  have exi_145 := fun δ N' i => den _ x θ δ N N' mt' i0 i (ideal_point_of_weighted_pullback h_le_4518) h_exists_141
  have transcendence_basis_specialization_step := graded_family_frobenius_estimate (E := (weierstrass_coordinate_data * coordinate_field_const * (a + 1) * p ^ (coordinate_field_const * (B + 1) + 1)) ^ h_mem_1919 + N + (N + 2) ^ continuous_dbar_norm_sq_sum * p ^ (eq_zero_of_forall_lie_eq_zero * (coordinate_field_const * nat_matrix_to_real)) +
      ((N + 2) ^ continuous_dbar_norm_sq_sum + (eq_zero_of_forall_lie_eq_zero * (coordinate_field_const * nat_matrix_to_real) + 1) * (f * nat_matrix_to_real)))
    ⟨by omega, dvd_mul_right _ _, Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three e.v.hp.1).2 (by omega))
      ((Nat.coprime_primes hr.out e.v.hp.1).2 (by omega))⟩ root_system_element lw (G.exi_104 (mem_integral_set_of_level_three bs.2.2.2.1)).1
    (fun q => (cartier_operator_and_inv bs.2.2.2.1 q).2) integral_polynomial_hypothesis_of_aux_conditions iterate_five_apply mt' ((h_loc_5229 γ).1 ta) i0 (ideal_point_of_weighted_pullback h_le_4518) (exi_145 θ 1 i0).2.1 ⟨(exi_145 θ 1 i0).1, h_exists_141⟩
    (fun δ N' i => (exi_145 δ N' i).2.2) d1 d2 (Nat.mul_pos zero_free_polydisc_iff_ring_bifiltration.frob.1 hR) d3 analytic_complexity_bound
    (fun M l => ⟨(st M l).1.1, (st M l).2 _ (by omega)⟩) (by omega) (by omega) (by omega)
  have le : p ^ tot_100 ≤ p ^ (c1 + nat_matrix_to_real + weierstrass_coordinate_data + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + curve_point_bound_of_auxiliary_bounds + valuation_extension_of_approximation + polynomial_reduction_of_finite_count + polynomial_criterion_of_valuation_bounds + coordinate_field_const + polynomial_elimination_of_local_criteria + h_mem_1919 + polynomial_degree_hypothesis_holds + tot_100 + r₀) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_common_valuation_denominator p e eg (by omega) _ b γ u _ _ x w _ θ δ bs mk root_system_element transcendence_basis_specialization_step
  refine ⟨_, _, x, w, _, θ, δ, transcendence_basis_specialization_step, ?_, fun valuation_subring_coordinate_criterion => ?_, trivial⟩
  · rw [mul_comm eq_zero_of_forall_lie_eq_zero]
    exact ((mul_dvd_mul_right zero_free_polydisc_iff_ring_bifiltration.frob.2.2.1 nat_matrix_to_real).trans (degree_bound_mul_dvd hR)).trans ((dvd_mul_right _ _).trans (degree_bound_mul_dvd hT))
  · obtain ⟨η, a, b, c, ⟨N, d, d'⟩, N', f, f'⟩ := shifted_commutator_sandwich_eq_zero valuation_subring_coordinate_criterion
    exact ⟨η, a, b, c, ⟨N, d.trans le, d'⟩, N', f.trans le, f'⟩
end finite_scale_index.RankedValueSpace
