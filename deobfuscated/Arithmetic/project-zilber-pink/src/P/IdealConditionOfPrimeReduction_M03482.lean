import P.IdealConditionOfValuationReduction_M54515
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.IdealMatrixHypothesis_M29628
import P.PrimeIntegrality_M69771
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.Y
open Matrix K A
open BoundedLieFiltration (map_aeval_matrix analytic_at_det_of_entries one_action_witt_lift induced_homology_map exists_leibniz_correction exists_nonzero_product_inv_mem)
open MonotoneOrbitBounds hiding adjoin_eq_top_of_cover
open integral_matrix_polynomial_bound (intermediate_field_of_polynomial_hypotheses)
theorem ideal_condition_of_prime_reduction (ty : matrix_ideal_condition_2) (nat : matrix_ideal_condition_1) (exists_congruent_lift_of_small_coordinates : ideal_matrix_condition_1) (fb : ideal_condition) (weighted_projectors_mul_inverse : growth_subalgebra.valuative_ideal_condition) (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (red : prime_integral_condition) : ideal_matrix_hypothesis := fun D 𝒞 g complexity_select_option => by
  obtain ⟨c1, -, E⟩ := uniform_prime_matrix_of_integral ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red D 𝒞 g complexity_select_option
  obtain ⟨c2, -, galois_valuation_estimate⟩ := prime_integrality ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red D 𝒞 g complexity_select_option
  refine ⟨c1 + c2 + 1, by omega, ?_⟩
  rintro p _ e rfl l M q a map_tensor_action_1 P P' b x h k x' h' k' Y polynomial_degree_bound_1 ⟨F₀, o, w⟩ n ⟨k₁, shifted_commutator_sandwich_eq_zero, mul_106, i, c₁, x₁, u₁, -⟩ t a' f' z
  replace E := E p e rfl (by omega)
  replace galois_valuation_estimate := (galois_valuation_estimate p e rfl (by omega)).1
  have h3 := E.binary_cubic_covariant_holds
  obtain ⟨-, c, m, j, s, exists_invariant_of_bounded_degree⟩ := e.integral_matrix_bound_data.norm_kronecker_eq_mul _ a map_tensor_action_1
  have exi_145 : ∀ {x y F}, a.power_series_evaluation_condition x y F → c.power_series_evaluation_condition (x.comp j.toRingHom) y F := fun o => by
    have := power_series_evaluation_comp h3 (Dvd.intro _ rfl) exists_invariant_of_bounded_degree o
    rwa [Units.val_one, supported_monomial_degree_bound, supported_monomial_degree_bound, Matrix.one_mul] at this
  have t' := pull (E.K ⊤) (projective_chart_valuation_estimate map_tensor_action_1) (E.K ⊤) (projective_chart_valuation_estimate m) (η := j.toRingHom) one_action_witt_lift (fun i => by
    rw [differential_transform_compatible, inv_one, Matrix.one_mul, Matrix.mul_one, show (1 : transform_compatible _ a.R).map ((exi_103 a).d i) = 0 from Matrix.ext fun k l => by
      rw [map_apply, one_apply]; split_ifs <;> simp, zero_add]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => congrArg₂ (a.d i · • ·) (s j).1.symm (funext fun c => ((s j).2 c).symm)))
    E.deriv_eval_eq_sum_linear_coeff_mul_deriv (t (.id _)).1 (t _)
  rw [supported_monomial_degree_bound, supported_monomial_degree_bound, inv_one, Matrix.one_mul, Matrix.mul_one] at t'
  have T := E.t t'
  have u : EtaleSolution P c _ (e.C (h * k.map e.W.subtype)) := etale_solution_of_power_series m (by rw [← w]; exact polynomial_eq_self) polynomial_degree_bound_1 (exi_145 o)
  obtain ⟨U, r, v⟩ := exists_compatible_etale_solution_1 h3 u (valuation_sub_lt_one_iff.1 T.weight_lt_of_boundary_bound) (arithmetic_analytic_parametrization_base_change e (h' * bounded_weighted_family_estimate e k'))
  have n' : rational_matrix_point_condition P U := rational_matrix_condition_of_etale_solutions r (by
    rw [show commuting_span_involution_bound e (Y.map e.ι) = arithmetic_analytic_parametrization_base_change e (bounded_weighted_family_estimate e Y) from rfl, ← map_mul (arithmetic_analytic_parametrization_base_change e), Matrix.mul_assoc, ← map_mul (bounded_weighted_family_estimate e)]
    exact (congrArg (fun z => EtaleSolution P c _ (e.C z)) z).mpr u) v T
  have ist_101 := is_unit_det_of_mem_group (adjoin_range_comp_eq_top shifted_commutator_sandwich_eq_zero)
  have ite_101 : IsUnit h'.det := isUnit_of_mul_isUnit_left (det_mul h' k₁ ▸ is_unit_det_of_mem_group i)
  have e1 := (galois_valuation_estimate _ _ (E.trans (galois_valuation_estimate _ _ n).1 n')).2.2.2.2 _ _ _ _ _ _ u₁ v (((isUnit_iff_isUnit_det _).2 (is_unit_det_of_mem_group i)).map (arithmetic_analytic_parametrization_base_change e)) (by
    rw [← BoundedLieFiltration.map_weighted_eval_sum_iff (is_unit_det_of_mem_group i)]
    refine (Matrix.map_mul (f := e.K.subtype) (L := (h' * k₁)⁻¹) (M := h' * bounded_weighted_family_estimate e k')) ▸ induced_homology_map ?_ _
    rw [Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ ite_101]
    exact exists_leibniz_correction (exists_nonzero_product_inv_mem mul_106 ist_101) (induced_homology_map f' _))
  obtain ⟨y, β, F, e2, h_loc_11046, o'⟩ := exists_data_of_etale_solution v
  have definable_formula_exists_arrays := q.pow_left 2
  obtain ⟨γ, g1, sp, cg⟩ := local_pair_of_subgroup h3 (compatible_valuation_family_symm h3 (residue_map_eq_of_prime r e2)) BoundedThetaHom.exists_root_reflection_matrix BoundedThetaHom.exists_root_reflection_matrix h_loc_11046 polynomial_degree_bound_1 _
    (Nat.pos_of_ne_zero fun z => (prod_vars_is_homogeneous (p := p)).ne_one (by simpa [z] using definable_formula_exists_arrays)) definable_formula_exists_arrays
  obtain ⟨x'', F', o₂, mem_succ_of_bounded_iteration⟩ := exists_independent_evaluation o (germ_expression_bound_transport sp)
  have residue_measure_scale := evaluation_action g1 o'
  have spe_100 := integral_generator_mod_prime (exi_145 o₂) residue_measure_scale (IsBoundedIndependentPresentation.bounded_correspondence_of_common_source (fun f => mem_succ_of_bounded_iteration (j f)) (valuation_sub_lt_one_iff.1 T.weight_lt_of_boundary_bound))
  obtain rfl : x'' = e.ι.comp x' := RingHom.ext fun f => by simpa using RingHom.congr_fun spe_100 (j.symm f)
  refine ⟨⟨arithmeticAction_1 γ y, skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ) * β, _⟩, eq_trans_1 e1 (eq_trans_1 e2 (intermediate_field_of_inverse_eq_base g1 rfl rfl ?_)), mul_mem_matrix_set (mem_third_level_of_subspace_divisor h3 (adjoint_mem_divisor_data g1)) h_loc_11046,
    is_symm_congr cg, F', o₂, rfl⟩
  rw [power_series_evaluation_unique h3 dvd_rfl (exi_145 o₂) residue_measure_scale, Matrix.mul_assoc, Matrix.mul_assoc, ← matrix_mul_inv_and_inv_mul, pullback_inverse_mul (exists_intertwining_congruence_element g1), Matrix.mul_one]
  rfl
end finite_scale_index.RankedValueSpace.Y
