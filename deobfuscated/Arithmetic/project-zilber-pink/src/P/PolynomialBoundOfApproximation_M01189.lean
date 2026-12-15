import P.IntegralMatrixHypotheses_M72457
import P.ExistsPolynomialOfUnitDerivative_M11057

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.Q
open Matrix finite_scale_index.L finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization finite_scale_index.IntegralValuations
open finite_scale_index.ValuationLinearAlgebra.P hiding arithmetic_function_family_of_intertwining
open finite_scale_index.fib_100.int_102 (coordinate_map_mul_vec representation_ext)
open finite_scale_index.fib_100 (InvolutionPreservingRepresentation pairing_condition_of_abs_det_le map_ad_integral_lie_bracket conjugate_period_lattice_refl is_symm_congr conjugate_period_lattice_trans conjugate_period_lattice_mul conjugate_period_lattice_of_dvd_1 graded_matrix_ring local_matrix_mul_vec_mem generated_le_of_subset)
open finite_scale_index.integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv uniform_polynomial_criterion Gal_100 ContainsSpecialLinear_1 intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials arithmetic_function_family_of_intertwining filtered_action_condition admissible_real_coordinates GermExpressionBound)
variable {D : IsHypersurfacePresentation} {p d M N j e : ℕ} {v : PadicComplexValuation p} {V : ValuationSubring ℂ} {C : D.LevelIndexedCoordinateFamily} {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {g g' : T.G}
  {γ γ' : matrix_transformation_group D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → transform_compatible D.n ℤ} {E : transform_compatible D.n ℂ} {c y y' : complex_coordinate_condition D.n ℝ} {𝔱 : RootCorootAxioms D.n}

theorem valuation_relation_smul_unit {I τ} (c : valuation_relation_condition m V x I τ) {t : ℂˣ} (u : V.valuation t.1 = 1) :
    ∃ τ', valuation_relation_condition m V (t • x) I τ' := by
  obtain ⟨θ, h⟩ := exists_polynomial_of_unit_derivative (exists_subst_hom_preserving_constant (a := fun b => (t.1⁻¹ • MvPowerSeries.X b : ZeroFreePolydisc T ℂ)) (fun b => by simp) τ) (MvPowerSeries.C t.1)
  obtain ⟨d, k, n⟩ := c.2.1
  have e : ∀ f, MvPowerSeries.constantCoeff (θ f) = T.ev (t • x) f := fun f => by
    rw [recursive_weight_coeff_sum f, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [h j _ (recursive_coeff_mem_1 f j), map_mul, map_pow, constant_coeff_subst_hom, c.2.2.1, MvPowerSeries.constantCoeff_C, mul_comm]; exact (recursive_coeff_mem_1 f j t x).symm
  refine ⟨θ, witt_coordinate_lift_unit_smul c.1 u, ⟨d, k, ?_⟩, e, fun b => by
    rw [h 1 _ (m.map_zeta_ratio_inv_action _), subst_const_add_var _ _ (c.2.2.2 b), show T.ev (t • x) _ = _ from m.map_zeta_ratio_inv_action _ t x, pow_one, pow_one, add_mul, ← map_mul, mul_comm,
      mul_comm _ (MvPowerSeries.C _), ← MvPowerSeries.smul_eq_C_mul, smul_inv_smul₀ t.ne_zero]⟩
  rw [show T.ev (t • x) _ = _ from IntegralValuations.P.ideal_tuple_derivation_degree_bound d I t x, map_mul, map_pow, u, one_pow, one_mul, n]
theorem polynomial_bound_of_approximation_1 (f670928 : analytic_matrix_data.idempotent_component_hom) (e2 : analytic_matrix_data.analytic_continuity_condition_6) (tendsto_padic_of_pow_dvd_sub : fib_100.polynomial_approximation_condition) : analytic_polynomial_of_lie_reduction := by
  intro _ differential_system_pairing eventually_mem_span_over_subring _ _ inj structure_map_mem_centralizer tor valuation_polynomial_of_extension definable_vector_combination coordinate_bound_of_growth trace_mul_nilpotent_eq_zero partial_derivative_relations t1 rec h_arg_10409 matrix_condition_of_eq_one h_arg_11451 h_arg_2088 S al D c 𝔱 exi_138 m₀ m0'
  obtain ⟨T, o, m, is⟩ := tower_1 differential_system_pairing (S.C D)
  obtain ⟨evr_100, blm_100⟩ := definable_vector_combination D _ 3 T o m three_pos dvd_rfl is
  obtain ⟨x, rfl, r⟩ := evr_100 c (partial_derivative_relations D c 𝔱 exi_138).1
  obtain ⟨E, P, complex_coordinate_components⟩ := proj_comp_smul_add f670928 e2 tendsto_padic_of_pow_dvd_sub D
  obtain ⟨f1, f2⟩ := eventual_integrality_after_extension coordinate_bound_of_growth trace_mul_nilpotent_eq_zero is r (partial_derivative_relations D _ 𝔱 exi_138).1
  have R := rec D (S.C D) _ 𝔱 ⟨S⟩ exi_138
  refine ⟨(h_arg_11451 S al D _ 𝔱 exi_138).1, holds_after_finite_extension_mono (analytic_parametrization_and (analytic_parametrization_and (matrix_condition_of_eq_one S al D _ 𝔱 exi_138 m₀ m0') (h_arg_10409 S al D _ 𝔱 3 T o m exi_138 three_pos dvd_rfl is))
    (analytic_parametrization_of_finite_data (coprime_subgroup_coefficient_ring three_pos))) fun l _ lp ⟨⟨d1, d2⟩, exi_119⟩ => holds_after_finite_extension_mono (analytic_parametrization_and (analytic_parametrization_and (analytic_parametrization_and (analytic_parametrization_and d1 (tor D _ 𝔱 (3 * m₀) exi_138
      (by positivity))) (analytic_parametrization_and (h_arg_11451 S al D _ 𝔱 exi_138).2 (h_arg_2088 S al D _ 𝔱 3 T o m exi_138 three_pos dvd_rfl is rfl)))
      (analytic_parametrization_and (analytic_parametrization_and R.1.2 R.2) (analytic_parametrization_and f2 (valuation_polynomial_of_extension D _ 3 T o m three_pos dvd_rfl is _ 𝔱 l exi_138 R lp (lp.coprime_iff_not_dvd.1 exi_119.symm) d2))))
      (analytic_parametrization_of_finite_data (valuation_condition_and (valuation_condition_and (valuation_condition_and blm_100 complex_coordinate_components) (coprime_subgroup_coefficient_ring three_pos)) (valuation_condition_and f1 (eventually_ring_hom_of_prime_condition ((eventually_mem_span_over_subring T m m).2 x r)))))) ?_⟩
  rintro p v hp ⟨⟨⟨⟨exi_145, tr⟩, exists_ring_maps_with_nilpotent_images, fr⟩, ⟨rc, local_congruence_of_intertwining⟩, f2, eval_eq_zero_of_aeval_eq_zero_of_indep⟩, ⟨⟨⟨G, compatible_lift_of_unit_eval, -, def_100, -⟩, i⟩, projection_eq_of_bracket_eq_zero⟩, f1, pt⟩
  obtain ⟨δ', ty⟩ := tr _ (t1 D _ 𝔱 exi_138).1
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 ⟨_, ty.1.choose_spec⟩
  have ty' : SelfAdjointLieProjection v (o.pr x) 𝔱 (o.mat δ) := galois_orbit_change_level (Dvd.intro _ rfl) ty
  obtain ⟨I, τ₀, c₀⟩ := (inj T m v.V p G _).1 pt
  have map_zeta_ratio_inv_action := (evaluation_valuation_eq_one G c₀).2
  have z0 : T.ev x (m.z (I 0)) ≠ 0 := fun z => by simp [z] at map_zeta_ratio_inv_action
  have q : ∀ l, T.ev ((Units.mk0 _ z0)⁻¹ • x) (m.z l) = (T.ev x (m.z (I 0)))⁻¹ * T.ev x (m.z l) := fun l => (m.map_zeta_ratio_inv_action l _ x).trans (by simp)
  obtain ⟨τ, c⟩ := valuation_relation_smul_unit c₀ (t := (Units.mk0 _ z0)⁻¹) (by simp [map_zeta_ratio_inv_action])
  obtain ⟨s, Φ, B, h⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep δ _ I τ ty' (projection_smul_2 _ x) (fun l => q l ▸ mul_mem (inv_mem (r _)) (r l)) c
  obtain ⟨w, W⟩ := structure_map_mem_centralizer T m v.V p G _ I τ c
  obtain ⟨j, f, transformed_component, fd, pair_eq_code_of_equality, h⟩ := h w W
  obtain ⟨k, H, H1, H2⟩ := (def_100 rfl).2 j f transformed_component fd
  have group_action_of_lie_data : ∀ {σ}, v.preserves_tagged_data σ → section_coordinate_condition v.V 1 σ := fun F a h _ => by rw [pow_one]; exact F a h
  refine ⟨_, ⟨ty, fun h a b => tr h ⟨a, b⟩, fun σ F => (F.elim (fun F => f2 σ fun a h _ => F a h) fun F => f1 σ (group_action_of_lie_data F)).imp_right And.left,
    exi_145.1, exists_ring_maps_with_nilpotent_images, ⟨fun σ y' u F n M j a => ?_, k, H, H1, projection_smul_2 _ x ▸ (H2 _ c.1).2 pair_eq_code_of_equality, fun y un => ?_⟩, fun σ u π F => local_congruence_of_intertwining σ u π (group_action_of_lie_data F)⟩,
    exi_145.2, (def_100 rfl).1⟩
  · obtain ⟨u₀, n₀⟩ := (f2 σ fun a h _ => F a h).2.1
    obtain ⟨β, b, rfl, e⟩ := exists_action_and_conjugate_lattices n₀ n
    have M0 := Nat.mul_pos three_pos (pos_of_coprime_prime hp a)
    obtain ⟨g, g1, g2⟩ := exists_group_matrix_lift is b
    refine ⟨β, b, ?_, (uniform_polynomial_criteria P i hp M0 (cyclotomic_exponents_compatible n)).1 (characters_agree_trans P i (characters_agree_mul_left P i β.1 ((rc _ j (projection_eq_of_bracket_eq_zero.mul_left a)).2 _ ty' σ u₀ (fun a h _ => F a h) n₀))
      (coordinate_map_mul_vec β.1 _ ▸ characters_agree_of_congruence P i (is_symm_congr (e _ (Nat.mul_pos M0 (pow_pos hp.pos j))))))⟩
    rw [← projection_smul_2 (Units.mk0 _ z0)⁻¹ x, ← o.eqv, ← projection_smul_2 s, B.pb.2, ← projection_smul_eq_arithmetic_action g2]
    exact germ_expression_bound_refl ((compatible_lift_of_unit_eval _).2 ⟨1, by rw [one_smul]; exact c.1.smul g1⟩)
  · obtain ⟨z, rfl⟩ := o.im.1.ge un.choose_spec.1.1
    obtain ⟨t, a⟩ := (compatible_lift_of_unit_eval z).1 ⟨_, un.choose_spec.1⟩
    rw [← projection_smul_2 t z] at un ⊢
    obtain ⟨g, g1, -, g2⟩ := fr s δ Φ _ I τ w _ ty' (projection_smul_2 _ x) (by rw [q, inv_mul_cancel₀ z0]) B W a fun g b =>
      h _ (by rw [← m.mem_of_mem_function_space transformed_component g b, T.eval_smul_transform]; exact (H2 _ a).1 un)
    obtain ⟨γ, b, b'⟩ := (mem_level_group_iff is).1 g1
    exact ⟨γ, b, by rwa [map_mul, b'] at g2⟩

end finite_scale_index.ValuationLinearAlgebra.Q
