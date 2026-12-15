import P.ProdRatioLeOfPointwiseLe_M90681
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.EventualPrimeDeterminantBound_M09601
import P.RingConditionOfBaseChange_M43434
import P.PrimeIdealOfValuationTransfer_M24898
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.polynomial_base
open Matrix RankedValueSpace RankedValueSpace.K RankedValueSpace.A RankedValueSpace.BoundedLieFiltration IsHypersurfacePresentation MvPowerSeries
open Lie (ProductFieldAutomorphism)
open Ideal (mem_span_singleton)
def polynomial_coordinate_condition_7 : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 23)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {_ _ p _} e _ => ∀ N, uniform_parity_lift_condition e (4 * N + 1) fun {L a U _} I =>
  (∀ ψ, integral_matrix_polynomial_bound.Lift a ψ → IsUnit (exists_open_root_multiplicity_bound e.H e.μ ((e.Φ a ψ).map I.x))) ∧ ∀ n ∈ PeriodPairCorrespondence p e.H e.μ e.valuation_ring_endomorphism N, ∀ a' ∈ e.𝒜 L, ∀ κ (z : U.S →+* e.W) x' g θ,
    ProductFieldAutomorphism e.H.L g → parity_transform N a' κ (z.comp I.x) x' (g * n * I.e.map z) → U.determinant_product_equations z θ → ∃ y, ∃ k : transform_compatible e.s.N (RankedValueSpace.BasePointFreeForms e.s.m e.W), constantCoeff.comp y = x' ∧ k.map constantCoeff = g ∧
      ProductFieldAutomorphism e.H.L k ∧ RingBifiltration e.H e.μ (k * n.map C * I.e.map θ) ∧ BoundedLieFiltration a a' (θ.comp I.x) y (k * n.map C * I.e.map θ)
theorem automorphic_polynomial_ideal_reduction (w : automorphic_norm_condition_1) (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) (eval_sum_smul_basis : mv_polynomial_integrality) (prime_ideal_matrix_lift : local_period_pair_and_inverse_conditions) (h : prime_ideal_decomposition_condition) (arithmetic_analytic_parametrization_base_change : prime_integrality_condition_2) (fb : ideal_condition) (cm : compatible_matrix_locus_of_controlled_fiber_maps_1) (lw : compatible_matrix_locus_of_period_pair) (abs_sum_le_of_forall_le : ideal_matrix_condition_2) (nb : matrix_ideal_condition_3) (ty : matrix_ideal_condition_2)
    (nat : matrix_ideal_condition_1) (exists_congruent_lift_of_small_coordinates : ideal_matrix_condition_1) (definable_coordinate_bounds : valued_polynomial_hypothesis_1) : polynomial_coordinate_condition_7 := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up ( bounded_coeff_family_transfer (local_ideal_estimate prime_ideal_matrix_lift) <| bounded_coeff_family_transfer h <| bounded_coeff_family_transfer arithmetic_analytic_parametrization_base_change <| bounded_coeff_family_transfer (local_ideal_estimate (weighted_basis_reduction fb)) <| bounded_coeff_family_transfer (local_ideal_estimate (weighted_basis_reduction cm)) <|
    bounded_coeff_family_transfer (local_ideal_estimate (weighted_basis_reduction lw)) <| bounded_coeff_family_transfer (local_ideal_estimate (weighted_basis_reduction abs_sum_le_of_forall_le)) <| bounded_coeff_family_transfer (local_ideal_estimate (weighted_basis_reduction nb)) <| bounded_coeff_family_transfer (local_ideal_estimate (weighted_basis_reduction (MonotoneOrbitBounds.eventual_prime_determinant_bound ty nat exists_congruent_lift_of_small_coordinates))) <| bounded_coeff_family_transfer definable_coordinate_bounds <|
    prime_reduction_of_matrix_case fun D C p _ e _ h3 _ ⟨E₀, definable_coordinate_bounds⟩ _ K _ nb _ abs_sum_le_of_forall_le _ lw _ cm _ fb _ arithmetic_analytic_parametrization_base_change _ h _ prime_ideal_matrix_lift N M c a m U φ I l _ => by
  obtain ⟨-, exists_uniform_valuation_bound_of_is_algebraic, -, h_le_7245, -⟩ := w.2 p e.toLoc
  have ok := ((arithmetic_analytic_parametrization_base_change _ a m).2 _ l).1
  obtain ⟨⟨⟨u, weighted_projectors_mul_inverse⟩, -⟩, gradient_eq_fderiv_sum, ite_102, G, prime_ideal_of_valuation_transfer, g2⟩ := I.fr
  refine ⟨fun ψ k => ?_, fun n hn a' m' κ z x' g θ integral_projection_criterion ⟨α, y, o, t⟩ ⟨x1, deformed_anticommutator, _⟩ => ?_⟩
  · obtain ⟨v, v1, -, v2⟩ := I.ok.2.2
    exact h _ a m _ _ _ G ψ U.pad I.ok.1.pad.2 k ⟨φ, l, prime_ideal_of_valuation_transfer⟩ (is_unit_of_bifiltration_1 (functional_vanishes_on_subspace e.toHomogeneousMonomialCircuit) U.pad.1
      ((fb _ _ _ ok _ _ _ U.pad I.ok.1.pad.2).2 G prime_ideal_of_valuation_transfer).1 (bifiltration_of_compatible u gradient_eq_fderiv_sum (v2 ▸ exists_leibniz_correction (ring_bifiltration_diagonal_1 _) fun i j q => by_contra fun r =>
        q.ne (sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (v1.2 i j r).2))) g2))
  subst deformed_anticommutator
  obtain ⟨⟨φ', l'⟩, k'⟩ := arithmetic_analytic_parametrization_base_change _ a' m'
  have h_loc_15063 := (k' _ l').1
  obtain ⟨⟨ψ, pl, -⟩, affine_lie_morphism_of_torsion_fixed, pd, -⟩ := zero_free_polydisc_iff_ring_bifiltration p e.s.m e.W e.valuation_ring_endomorphism prod_vars_is_homogeneous exists_uniform_valuation_bound_of_is_algebraic h_le_7245
  replace affine_lie_morphism_of_torsion_fixed := affine_lie_morphism_of_torsion_fixed ψ pl
  have cc := constant_coeff_comp_frobenius zero_free_polydisc_iff_ring_bifiltration prod_vars_is_homogeneous pl
  obtain ⟨⟨Gc, gc, -⟩, -⟩ := fb _ _ _ I.ok.1 _ ψ θ pd affine_lie_morphism_of_torsion_fixed
  obtain ⟨⟨EquivariantPeriodMap, ga, -⟩, -⟩ := fb _ _ _ ok _ ψ (θ.comp I.x) pd affine_lie_morphism_of_torsion_fixed
  obtain ⟨⟨G₀, symmetric_shear_conjugation, -⟩, -⟩ := fb _ _ _ h_loc_15063 _ e.valuation_ring_endomorphism x' exists_uniform_valuation_bound_of_is_algebraic h_le_7245
  have c1 := cm _ _ _ I.ok.1 _ _ _ _ ⊤ I.x I.e⁻¹ G ok (fun i => differential_transform_inverse u (ite_102 _)) prime_ideal_of_valuation_transfer (relation_inv u g2) ψ θ Gc EquivariantPeriodMap pd affine_lie_morphism_of_torsion_fixed gc ga
  have ae := map_aeval_matrix (exists_bounded_projective_scaling ⟨u, weighted_projectors_mul_inverse⟩) θ
  rw [map_weighted_eval_sum_iff (dyadic_weighted_fiber_estimate u)] at c1
  replace c1 := relation_inv (eval_fixed_of_mem ae).1.1 c1
  rw [nonsing_inv_nonsing_inv _ (analytic_at_det_of_entries ae)] at c1
  obtain ⟨G', wn, c2⟩ := (lw _ _ _ ok _ rfl _ U (exists_nonarchimedean_approximation w _) h_le_7245 _ I _ ψ θ Gc pd affine_lie_morphism_of_torsion_fixed gc).2 N (Nat.lt_succ_self _) n hn
  rw [x1] at c2
  replace c2 := comparison_trans c1 c2
  obtain ⟨un, fn⟩ := prime_ideal_matrix_lift.2.2 N n hn
  have exists_period_isogeny_data := valuation_eq_one_of_mul_eq_one un (padic_subfield_at_zero (map_aeval_matrix ae constantCoeff))
  obtain ⟨-, x₀, x₁, ε, ε', ν, r, hr, e1, e2, -, spe_100, ⟨a1, a2, a3⟩, evr_100, blm_100, def_100⟩ := exists_indicator_witnesses definable_coordinate_bounds c m m' o t
  obtain rfl : constantCoeff.comp (θ.comp I.x) = x₀ := RingHom.ext fun f => loc_embedding_injective _ (DFunLike.congr_fun e1 f)
  obtain rfl : x' = x₁ := RingHom.ext fun f => loc_embedding_injective _ (DFunLike.congr_fun e2 f)
  replace spe_100 : g * (n * (I.e.map θ).map constantCoeff) = _ := (mul_assoc _ _ _).symm.trans (Matrix.map_injective (loc_embedding_injective e.toLoc) spe_100)
  have curve_point_vanishing_of_fiber_hypotheses := comparison_trans (comparison_trans (a3 _ ⟨_, l, map_eval_specialization ga cc⟩) (integral_exponent_product_bound (N := N) (ν := ν) hr)) (relation_inv evr_100.1 (def_100 _ ⟨_, l', symmetric_shear_conjugation⟩))
  have fg : RingBifiltration e.H e.μ g := ring_bifiltration_of_mul_right (exists_leibniz_correction fn (induced_homology_map (induced_homology_map gradient_eq_fderiv_sum θ) _)) (is_regular_det_of_prime_regular exists_uniform_valuation_bound_of_is_algebraic.1 exists_period_isogeny_data) (by
    obtain ⟨r, rfl⟩ := exists_diagonal_with_prescribed_norms hr.1
    rw [spe_100]; exact exists_leibniz_correction (exists_nonzero_product_inv_mem blm_100 (dyadic_weighted_fiber_estimate evr_100.1)) (exists_leibniz_correction (exists_leibniz_correction (ring_bifiltration_diagonal_1 _) (ring_bifiltration_diagonal_1 _)) a2))
  have integer_ring_criterion_of_saturation : com_120 e.valuation_ring_endomorphism (G'.map constantCoeff) G₀ g := mul_right_cancel_of_regular exists_uniform_valuation_bound_of_is_algebraic.1 exists_period_isogeny_data (by
    have := compatible_matrix_map c2 cc
    rw [Matrix.map_mul, show (n.map MvPowerSeries.C).map constantCoeff = n from Matrix.ext fun _ _ => constantCoeff_C _] at this
    rw [← spe_100] at curve_point_vanishing_of_fiber_hypotheses
    rw [mul_assoc, curve_point_vanishing_of_fiber_hypotheses, mul_assoc, this, Matrix.map_mul, mul_assoc])
  haveI := (exists_nonarchimedean_approximation w e.toLoc).2.2.1
  obtain ⟨⟨y, k⟩, ⟨shifted_commutator_sandwich_eq_zero, mul_106, ⟨G₁, g₁, curve_point_bound_of_auxiliary_bounds⟩, Y, t1, t2⟩, -⟩ := abs_sum_le_of_forall_le _ _ _ h_loc_15063 _ _ _ ψ x' G₀ G' g⁻¹ pl inferInstance symmetric_shear_conjugation wn (eval_fixed_of_mem (exists_bounded_projective_scaling integral_projection_criterion))
    (relation_inv integral_projection_criterion.1 integer_ring_criterion_of_saturation)
  have pp := MonotoneOrbitBounds.exists_adic_divided_powers prod_vars_is_homogeneous h3 exists_uniform_valuation_bound_of_is_algebraic
  have com_109 := map_aeval_matrix shifted_commutator_sandwich_eq_zero constantCoeff
  obtain rfl : x' = constantCoeff.comp y := K.eq_of_coefficient_map_eq h_loc_15063 pp t1.1 t1 (by
    rw [← nonsing_inv_mul_cancel_left _ Y (analytic_at_det_of_entries com_109), t2]; exact exists_leibniz_correction (exists_nonzero_product_inv_mem (induced_homology_map mul_106 _) (analytic_at_det_of_entries com_109)) (exists_nonzero_product_inv_mem fg (dyadic_weighted_fiber_estimate integral_projection_criterion.1)))
  rw [(K.ty _ _ _ h_loc_15063 _ _ _ _ _ pp t1.1).1.unique t1 (K.tendsto_of_flat_valuation_transfer h_loc_15063 pp _), mul_one] at t2
  refine ⟨y, k⁻¹, rfl, by rw [map_weighted_eval_sum_iff (analytic_at_det_of_entries shifted_commutator_sandwich_eq_zero), t2, nonsing_inv_nonsing_inv _ (dyadic_weighted_fiber_estimate integral_projection_criterion.1)], (eval_fixed_of_mem shifted_commutator_sandwich_eq_zero).1,
    exists_leibniz_correction (exists_leibniz_correction (exists_nonzero_product_inv_mem mul_106 (analytic_at_det_of_entries shifted_commutator_sandwich_eq_zero)) (induced_homology_map fn _)) (induced_homology_map gradient_eq_fderiv_sum _), fun _ _ d => ?_⟩
  rw [mul_assoc]
  exact nb _ _ _ ok _ _ _ _ ⊤ _ _ ψ _ y EquivariantPeriodMap G₁ _ h_loc_15063 pl ga g₁ (comparison_trans c2 (relation_inv shifted_commutator_sandwich_eq_zero.1.1 curve_point_bound_of_auxiliary_bounds)) d fun r =>
    DFunLike.congr_fun x1 r ▸ scaled_product_le (exists_nonarchimedean_approximation w _) eval_sum_smul_basis θ pd.2.toIsHausdorff d r)
theorem automorphic_commutator_reduction (w : automorphic_norm_condition_1) (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (e1 : analytic_polynomial_family_condition_2) (e2 : ratio_multiplier_analytic_polynomial_condition) (eval_sum_smul_basis : mv_polynomial_integrality) (sum_range_double_even_odd : translation_integral_polynomial_condition) (ga : projective_box_power_comparison) (prime_ideal_matrix_lift : local_period_pair_and_inverse_conditions) (ty : matrix_ideal_condition_2) (nat : matrix_ideal_condition_1) (exists_congruent_lift_of_small_coordinates : ideal_matrix_condition_1)
    (exists_integral_commutator_expansion : exists_nonzero_polynomial_for_sections) (bracket_quadratic_form_le : prime_ideal_compatibility) (definable_formula_exists_arrays : polynomial_coordinate_condition_7) : polynomial_valuation_bound_6 := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up ( bounded_coeff_family_transfer (local_ideal_estimate prime_ideal_matrix_lift) <| bounded_coeff_family_transfer (local_ideal_estimate (weighted_basis_reduction (MonotoneOrbitBounds.eventual_prime_determinant_bound ty nat exists_congruent_lift_of_small_coordinates))) <| bounded_coeff_family_transfer exists_integral_commutator_expansion <| bounded_coeff_family_transfer bracket_quadratic_form_le <| bounded_coeff_family_transfer definable_formula_exists_arrays <|
    prime_reduction_of_matrix_case fun D C p _ e _ h3 _ definable_formula_exists_arrays _ bracket_quadratic_form_le _ exists_integral_commutator_expansion _ K _ prime_ideal_matrix_lift N M c a m U φ I l nb mollify_support_and_fderiv n hn => by
  obtain ⟨-, exists_uniform_valuation_bound_of_is_algebraic, -, h_le_7245, -⟩ := w.2 p e.toLoc
  have exists_nonarchimedean_approximation := exists_nonarchimedean_approximation w e.toLoc
  have pd := (zero_free_polydisc_iff_ring_bifiltration p e.s.m e.W e.valuation_ring_endomorphism prod_vars_is_homogeneous exists_uniform_valuation_bound_of_is_algebraic h_le_7245).2.2.1
  obtain ⟨a', m', κ, h_loc_19066, exi_145⟩ := bracket_quadratic_form_le N M c a m U φ I l nb mollify_support_and_fderiv n hn
  obtain ⟨hs, definable_formula_exists_arrays⟩ := definable_formula_exists_arrays N M c a m U φ I l nb
  obtain ⟨P, p0, exists_integral_commutator_expansion⟩ := exists_integral_commutator_expansion M c a m a' m' N κ
  haveI := (e.integral_matrix_bound_data.phi _ a m).1
  obtain ⟨h, V, π, y, h0, hπ, ga⟩ := ga p _ _ U exists_nonarchimedean_approximation mollify_support_and_fderiv (P.map I.x) ((Polynomial.map_ne_zero_iff
    (injective_of_saturated (saturated_of_etale_coordinates exists_nonarchimedean_approximation mollify_support_and_fderiv nb.1 a.exists_unique_adic_variable_lift) ⟨a.aeval_mem_span_of_quotient_span, a.tendsto_of_completion_fixed⟩ U.pad.1)).2 p0)
  obtain ⟨T, τ, ρ, hτ, -, add_mul_mul_le_pow⟩ := linear_independent_powers_of_le_minpoly_degree exists_nonarchimedean_approximation eval_eq_zero_of_aeval_eq_zero_of_indep eval_sum_smul_basis (ι := Fin e.s.m ⊕ Fin e.s.N × Fin e.s.N) (fun _ => V) (fun _ => π) (fun _ => hπ) .univ
  obtain ⟨B, _, i, x', evr_100, blm_100, -, par_102⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep p _ a'.R T.S _ prod_vars_is_homogeneous ⟨a'.aeval_mem_span_of_quotient_span, a'.tendsto_of_completion_fixed⟩ (etale_reduction_of_etale_coordinates a'.exists_unique_adic_variable_lift)
    (MvPolynomial.eval₂Hom (Int.castRingHom _) fun j => ρ (.inl j) (Finset.mem_univ _) y) T.pad.1
  obtain ⟨s, ε, V', π', c1, c2⟩ := exists_unit_of_maximal_ideal exists_nonarchimedean_approximation e1 (T.up i evr_100 blm_100)
  let 𝒮 := fun (V : weighted_degree e) (π : U.S →+* V.S) (x' : a'.R →+* V.S) (Γ : transform_compatible e.s.N V.S) => {z : V.S →+* e.W | ∃ θ k, V.determinant_product_equations z θ ∧ ProductFieldAutomorphism e.H.L k ∧
    Γ.map θ = k * n.map MvPowerSeries.C * (I.e.map π).map θ ∧ BoundedLieFiltration a a' (θ.comp (π.comp I.x)) (θ.comp x') (Γ.map θ) ∧
    parity_transform N a' κ (z.comp (π.comp I.x)) (z.comp x') (Γ.map z)}
  have fin : ∀ V π x' Γ, SurjectiveParabolicLieEndomorphism U V π → V.auxiliary_matrix_minor → V.polynomial_ideal_point_set_condition (𝒮 V π x' Γ) → ∃ g, HomogeneousMonomialCircuit N a' κ I n V π x' g := fun V π x' Γ hm d u => by
    obtain ⟨z, z0, θ, k, x1, ack_lower_bounds, deformed_anticommutator, cubic_parameter_bound, -⟩ := exists_filtered_section_mem d u
    have st := saturated_of_determinant_equations exists_nonarchimedean_approximation e2 d z0 x1
    have inj := injective_of_saturated st V.pad pd.1
    obtain ⟨Y, hY⟩ := (valuation_eq_one_of_mul_eq_one (padic_subfield_map (prime_ideal_matrix_lift.2.2 N n hn).1 V.j) (padic_subfield_at_zero (map_aeval_matrix (exists_bounded_projective_scaling I.fr.1.1) π))).2.1
    rw [← x1.1, RingHom.coe_comp, ← Matrix.map_map, mul_assoc, ← Matrix.map_mul] at deformed_anticommutator
    have e : (Γ * Y).map θ = (p : RankedValueSpace.BasePointFreeForms e.s.m e.W) ^ (2 * (2 * N + 0)) • k := by
      rw [Matrix.map_mul, deformed_anticommutator, mul_assoc, ← Matrix.map_mul, hY, Matrix.map_smul' _ _ _ (map_mul θ),
        Matrix.map_one _ (map_zero θ) (map_one θ), mul_smul_comm, mul_one, map_pow, map_natCast]
    choose g hg using fun i j => mem_ideal_power_of_constant_mul_mem st pd.1 _ ((Γ * Y) i j) ⟨_, congrFun₂ e i j⟩
    obtain rfl : (of g).map θ = k := Matrix.ext fun i j => (pd.1.pow _).1 (by
      have := congrFun₂ e i j
      rwa [map_apply, hg, map_mul, map_pow, map_natCast] at this)
    rw [← Matrix.map_mul, ← mul_assoc] at deformed_anticommutator
    obtain rfl := Matrix.map_injective inj deformed_anticommutator
    refine ⟨of g, m', h_loc_19066, hm, transformation_condition_of_mem (K.g_of_lefschetz_and_symmetric_operators _ _ V.pad.2 (Ideal.mem_span_singleton_self _)) inj ack_lower_bounds, ⟨nb.pull hm, fun ψ r => ?_⟩,
      u.mono fun z _ ⟨_, _, _, _, _, _, o⟩ => o, fun φ φ' d => ?_⟩
    · rw [RingHom.coe_comp, ← Matrix.map_map, polynomial_expression_map]; exact (hs ψ r).map π
    · obtain ⟨d', k⟩ := exists_compatible_dual_derivation exists_nonarchimedean_approximation eval_sum_smul_basis θ pd.2.toIsHausdorff analytic_slice_decomposition.deriv_eval_eq_sum_linear_coeff_mul_deriv (fun i l => by
        rw [x1.2.2, map_add, analytic_slice_decomposition.deriv_const_eq_zero, zero_add]
        show pderiv i (X l) = _
        simp [pderiv_X, Pi.single_apply, eq_comm]) d
      exact exists_pairing_cone_filtration inj k (cubic_parameter_bound φ φ' d')
  have hm : ∀ j, SurjectiveParabolicLieEndomorphism U (V' j) ((π' j).comp (i.comp τ)) := fun j => (hτ.comp (T := T.up i evr_100 blm_100) ⟨rfl, fun _ => rfl⟩).comp (c2 j).1
  obtain ⟨j, u⟩ := exists_fiber_sum_ge_div mollify_support_and_fderiv (ideal_point_condition_restrict_unit exists_nonarchimedean_approximation mollify_support_and_fderiv exi_145 h0) (fun j => (·.comp ((π' j).comp (i.comp τ))) '' 𝒮 (V' j) ((π' j).comp (i.comp τ))
    ((π' j).comp x') (of fun r s => π' j (i (ρ (.inr (r, s)) (Finset.mem_univ _) y)))) fun z z0 ⟨⟨x₀, g, integral_projection_criterion, o⟩, int_matrix_to_rat⟩ => by
    obtain ⟨θ, x1, -⟩ := (e2 p _ _ U exists_nonarchimedean_approximation z z0).1
    obtain ⟨Y, k, rfl, rfl, ack_lower_bounds, coordinate_bound_of_growth, fl⟩ := definable_formula_exists_arrays n hn a' m' κ z x₀ g θ integral_projection_criterion o x1
    obtain rfl := x1.2.1
    have e0 : k.map constantCoeff * n * I.e.map (constantCoeff.comp θ) = (k * n.map MvPowerSeries.C * I.e.map θ).map constantCoeff := by
      rw [Matrix.map_mul, Matrix.map_mul, show (n.map MvPowerSeries.C).map constantCoeff = n from Matrix.ext fun _ _ => constantCoeff_C _]
      rfl
    rw [e0] at o
    generalize hΓ : k * n.map MvPowerSeries.C * I.e.map θ = Γ at o coordinate_bound_of_growth fl
    obtain ⟨r1, r2⟩ := o.elim fun α o => o.elim fun y o => exists_integral_commutator_expansion α y (θ.comp I.x) Y Γ
      (fun j => ⟨_, (congrArg θ (nb.1 j)).trans (x1.2.2 j)⟩) coordinate_bound_of_growth fl o.2
    choose v v1 v2 using fun j => ga _ z0 int_matrix_to_rat θ (Sum.elim (fun j => Y (a'.t j)) (fun j : _ × _ => Γ j.1 j.2) j) x1 (by
      rw [Polynomial.eval₂_map]; rcases j with j | j; exacts [r1 j, r2 _ _])
    obtain ⟨θ₁, rfl, t1⟩ := add_mul_mul_le_pow _ θ v pd.2 v1
    obtain ⟨θ₂, ⟨rfl, rfl⟩, -⟩ := par_102 _ θ₁ Y pd.2 (MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun j => by
      rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
      exact ((DFunLike.congr_fun (t1 _ _) y).trans (v2 (.inl j))).symm)
    obtain ⟨j, u⟩ := c1 _ (constantCoeff.comp θ₂) exists_uniform_valuation_bound_of_is_algebraic exists_nonarchimedean_approximation.2.2.1
    obtain ⟨h_arg_2910, rfl⟩ := (c2 j).2.2 _ θ₂ pd.2 (isUnit_iff_constantCoeff.2 u)
    obtain rfl : (of fun r s => π' j (i (ρ (.inr (r, s)) (Finset.mem_univ _) y))).map h_arg_2910 = Γ :=
      Matrix.ext fun r s => (DFunLike.congr_fun (t1 _ _) y).trans (v2 (.inr (r, s)))
    exact ⟨j, constantCoeff.comp h_arg_2910, ⟨h_arg_2910, k, ⟨((hm j).sec_103 h_arg_2910).symm.trans x1.1, rfl, fun r => (hm j).2 r ▸ x1.2.2 r⟩, ack_lower_bounds, hΓ.symm, fl, o⟩, rfl⟩
  obtain ⟨g, r⟩ := fin _ _ _ _ (hm j) (c2 j).2.1 (((sum_range_double_even_odd p _ _ U exists_nonarchimedean_approximation).2 _ _ (hm j)).2.1 _ (c2 j).2.1 u)
  exact ⟨_, _, _, _, _, g, r, (c2 j).2.1⟩)
theorem integral_polynomial_lift_of_growth (w : automorphic_norm_condition_1) (rel : growth_subalgebra.root_element_product_factorization) (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (e1 : analytic_polynomial_family_condition_2) (e2 : ratio_multiplier_analytic_polynomial_condition) (eval_sum_smul_basis : mv_polynomial_integrality) (sum_range_double_even_odd : translation_integral_polynomial_condition) (ga : projective_box_power_comparison) (ty : matrix_ideal_condition_2) (nat : matrix_ideal_condition_1)
    (exists_congruent_lift_of_small_coordinates : ideal_matrix_condition_1) (fb : ideal_condition) (abs_sum_le_of_forall_le : ideal_matrix_condition_2) (nb : matrix_ideal_condition_3) (arithmetic_analytic_parametrization_base_change : prime_integrality_condition_2) (transfer_invariant_valuation_predicate : integral_prime_condition) (cm : compatible_matrix_locus_of_controlled_fiber_maps_1) (lw : compatible_matrix_locus_of_period_pair) (exists_integral_commutator_expansion : exists_nonzero_polynomial_for_sections) (definable_coordinate_bounds : valued_polynomial_hypothesis_1) (compatible_lift_of_unit_eval : ideal_point_of_compatible_ring_homs) : polynomial_valuation_bound_6 :=
  automorphic_commutator_reduction w zero_free_polydisc_iff_ring_bifiltration eval_eq_zero_of_aeval_eq_zero_of_indep e1 e2 eval_sum_smul_basis sum_range_double_even_odd ga (prime_ideal_of_growth_relation w rel) ty nat exists_congruent_lift_of_small_coordinates exists_integral_commutator_expansion (prime_ideal_of_valuation_transfer w (prime_ideal_of_growth_relation w rel) definable_coordinate_bounds compatible_lift_of_unit_eval transfer_invariant_valuation_predicate)
    (automorphic_polynomial_ideal_reduction w zero_free_polydisc_iff_ring_bifiltration eval_sum_smul_basis (prime_ideal_of_growth_relation w rel) (ring_condition_of_base_change ty arithmetic_analytic_parametrization_base_change) arithmetic_analytic_parametrization_base_change fb cm lw abs_sum_le_of_forall_le nb ty nat exists_congruent_lift_of_small_coordinates definable_coordinate_bounds)
end finite_scale_index.period_coordinate_list.polynomial_base
