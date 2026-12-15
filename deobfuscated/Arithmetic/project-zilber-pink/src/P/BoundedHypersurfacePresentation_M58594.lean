import P.ExistsScaledProjection_M01524
import P.ExistsRationalShiftDiagonal_M15348
import P.ExistsBaseCoordinatesOfGaloisStableLin_M54618

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.analytic_index_list_1
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations finite_scale_index.IntegralValuations.P finite_scale_index.ValuationLinearAlgebra finite_scale_index.ValuationLinearAlgebra.Q
open finite_scale_index.fib_100.int_102 (coordinate_map_mul_vec)
open finite_scale_index.fib_100 (pairing_condition_of_abs_det_le conjugate_period_lattice_refl is_symm_congr conjugate_period_lattice_trans conjugate_period_lattice_mul conjugate_period_lattice_of_dvd_1 graded_matrix_ring)
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv ContainsSpecialLinear_1 trdeg_of_independent_coordinate_polynomials)
open matrix_coordinate_polynomial (period_comparison_family NondegenerateThetaFrame)
variable {D : IsHypersurfacePresentation} {p M : ℕ} {γ : matrix_transformation_group D.n} {δ β : transform_compatible D.n ℚ}
theorem valued_polynomial_of_finite_set {ℱ : ℕ → ℕ} (S : DerivationEmbeddingInvariance) (cn : PolynomialMethods.M.valuation_presentation_condition ℱ) : PolynomialMethods.M.valuation_polynomial_lifting ℱ S := by
  classical
  intro D C M T o m R z₀ c 𝔱 exists_common_pullback_ring
  have is := z₀.is
  refine PolynomialMethods.M.holds_after_finite_extension_mono (cn D c 𝔱 M R exists_common_pullback_ring z₀.arithmetic_function_family_of_intertwining) fun p v _ h δ ty => ?_
  obtain ⟨a, S, n, k⟩ := h _ ty
  refine ⟨a, fun β b g l => ?_, S.preimage o.mat o.inj.1.injOn, (Finset.card_le_card_of_injOn o.mat
    (fun _ h => Finset.mem_preimage.1 h) o.inj.1.injOn).trans_lt (o.can.2 ▸ n), fun β b => ?_⟩
  · obtain ⟨γ, q, e⟩ := (mem_level_group_iff is).1 l
    simp only [Set.mem_preimage, map_mul, e]; exact period_comparison_mul_mem b q
  obtain ⟨t, t1, t2, γ, q, e⟩ := k _ b
  obtain ⟨t, rfl⟩ := (o.inj.2 t).2 ⟨p, t2.1⟩
  exact ⟨t, Finset.mem_preimage.2 t1, (mem_level_group_iff is).2 ⟨γ, q, by rw [map_mul, e, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩⟩
theorem theta_relations_of_graded_generators {ℱ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (f670928 : analytic_matrix_data.idempotent_component_hom) (e2 : analytic_matrix_data.analytic_continuity_condition_6) (tendsto_padic_of_pow_dvd_sub : fib_100.polynomial_approximation_condition) (partial_derivative_relations : repeated_block_matrix) (en : PolynomialMethods.M.idempotent_component_hom ℱ) (definable_vector_combination : PolynomialMethods.M.unit_valuation_locus_realization ℱ S) (coordinate_bound_of_growth : PolynomialMethods.M.parametrization_local_height_condition ℱ) (trace_mul_nilpotent_eq_zero : PolynomialMethods.M.parametrization_local_field_condition ℱ S)
    (eta_100 : PolynomialMethods.M.kernel_vector_polynomial_valuation_condition ℱ S) (mk : PolynomialMethods.M.valuative_polynomial_bound_1 ℱ S) (rec : PolynomialMethods.M.even_theta_relations_condition_1 ℱ S) (exists_polynomial_split_frame : PolynomialMethods.M.polynomial_valuation_condition_13 ℱ S) : PolynomialMethods.M.valuation_polynomial_hypothesis (PolynomialMethods.mem_succ_of_bounded_iteration ℱ) S := by
  rintro D c 𝔱 _ T o m R exists_common_pullback_ring z₀ rfl
  obtain ⟨M0, lie_word_functional_list, is, -⟩ := z₀.padic_complex_valuation_partial_deriv
  have := pol_113.exi_103 exists_common_pullback_ring.1.1
  have exi_138 := exists_common_pullback_ring.2.1
  obtain ⟨x₀, rfl, xs⟩ := (definable_vector_combination D _ 3 T o m R z₀).1 c (partial_derivative_relations D c 𝔱 exi_138).1 exists_common_pullback_ring.2.2.1
  have r := xs.exists_intermediate_field_with_indep_generators
  obtain ⟨E, ev⟩ := theta_relation_of_growth_condition pol_113 f670928 e2 tendsto_padic_of_pow_dvd_sub en definable_vector_combination eta_100 mk z₀
  refine PolynomialMethods.M.holds_after_finite_extension_mono (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.analytic_parametrization_and (rec D (S.C D) _ 𝔱 R rfl exists_common_pullback_ring).1.2 (exists_polynomial_split_frame D _ 𝔱 3 T o m R exists_common_pullback_ring z₀))
    (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.analytic_parametrization_of_finite_data ev) (theta_sequence_compatibility pol_113 coordinate_bound_of_growth trace_mul_nilpotent_eq_zero z₀.up xs (partial_derivative_relations D _ 𝔱 exi_138).1 (PolynomialMethods.M.weight_condition_mono exists_common_pullback_ring.2.2.1)).2)) ?_
  rintro p v hp ⟨⟨rc, exists_unique_adic_variable_lift⟩, ev, fx⟩ δ x y i ty base_bound_of_witness map_zeta_ratio_inv_action pt h σ y' u F n N j k
  obtain ⟨A, l, L, -⟩ := ev.eta_100 N j k
  have F' : section_coordinate_condition v.V p σ := fun a h _ => F a h
  have f := (fx σ F').2.2.2 x _ base_bound_of_witness map_zeta_ratio_inv_action
  obtain ⟨u₀, n₀⟩ := (fx σ F').2.1
  replace rc := (rc _ j ((coprime_of_mem_filtered_action hp ev.projection_eq_of_bracket_eq_zero).mul_left k)).2 _ ty σ u₀ F' n₀
  rw [← base_bound_of_witness] at n₀
  obtain ⟨Ψ, a⟩ := f.2 _ _ u₀ n₀
  obtain ⟨g, b, h⟩ := h σ Ψ A F' (induced_specialization_of_admissible_action ev.P ev.i hp ev.mk' f n₀ k l L.2.1 a) L (exists_unique_adic_variable_lift N j A k l)
  obtain ⟨γ, d, d'⟩ := (mem_level_group_iff is).1 b.1
  obtain ⟨γ', f, f'⟩ := (mem_level_group_iff is (g := δ * g * δ⁻¹)).1 b.2
  have z0 := Nat.mul_pos (Nat.mul_pos three_pos (pos_of_coprime_prime hp k)) (pow_pos hp.pos j)
  have map_zeta_ratio_inv_action := Nat.mul_pos three_pos z0
  obtain ⟨y₂, finite_index_system_data, n₂, c⟩ := (graded_matrix_ring (S.C D)).tot _ σ _ _ u₀ map_zeta_ratio_inv_action (Dvd.intro _ rfl) n₀ _ (projection_mem_domain (g • y))
  obtain ⟨β, q, rfl, c'⟩ := exists_action_and_conjugate_lattices n₂ (projection_smul_eq_arithmetic_action d' y ▸ galois_compatibility_action n d)
  obtain ⟨x₂, rfl⟩ := o.im.1.ge ((S.C D).wf _ _ _ _ n₂).2.1
  obtain ⟨s', mv⟩ := a.2.2 _ A z0 (mem_of_level_matrix_equality ev.P ev.i l) _ x₂ finite_index_system_data n₂ c
  obtain ⟨t, cg⟩ := h _ mv fun f h => F _ (PadicComplexRealization.eval_mem_of_generators_mem (pt.smul b.1).1 h)
  obtain ⟨b', r, r'⟩ := exists_group_matrix_lift is q
  have e : pairing_condition_of_abs_det_le β.1 * o.mat δ * pairing_condition_of_abs_det_le γ.1 = pairing_condition_of_abs_det_le (β * γ').1 * o.mat δ := by
    rw [Units.val_mul, coordinate_map_mul_vec, ← d', ← f', mul_assoc, mul_assoc, ← map_mul, ← map_mul]; congr 2; group
  have sp := ((ev.definable_vector_combination N j A k l (exists_unique_adic_variable_lift N j A k l)).2 (b' • δ • g • y) (b' • x₂)).2 ⟨t, s', by simpa only [T.adjoint_commutator_estimate] using conjugate_lattice_smul L r cg⟩
  rw [projection_smul_eq_arithmetic_action r' x₂, o.eqv, o.eqv, o.eqv, r', d', ← action_iff_mul_action, ← action_iff_mul_action, e] at sp
  have integral_projection_criterion := character_agreement_mul_right ev.P ev.i γ d (characters_agree_trans ev.P ev.i (characters_agree_mul_left ev.P ev.i β.1 rc) (coordinate_map_mul_vec β.1 _ ▸ characters_agree_of_congruence ev.P ev.i (is_symm_congr
    (conjugate_period_lattice_trans (c' _ z0) (conjugate_period_lattice_mul conjugate_period_lattice_refl (conjugate_period_lattice_trans (cyclotomic_exponents_compatible n₂ _ _ map_zeta_ratio_inv_action (Dvd.intro_left _ rfl)) (conjugate_period_lattice_trans (conjugate_period_lattice_of_dvd_1 (Dvd.intro_left _ rfl) c)
      (is_symm_congr (cyclotomic_exponents_compatible n₀ _ _ map_zeta_ratio_inv_action (Dvd.intro_left _ rfl))))))))))
  rw [← coordinate_map_mul_vec, Units.inv_mul_cancel_right, e] at integral_projection_criterion
  exact ⟨_, mul_mem q f, by rwa [← matrix_action_eq_arithmetic_action, ← action_iff_mul_action], (uniform_polynomial_criteria ev.P ev.i hp (Nat.mul_pos three_pos (pos_of_coprime_prime hp k)) (cyclotomic_exponents_compatible n)).1 integral_projection_criterion⟩
theorem theta_relations_of_valued_polynomial {ℱ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (transfer_invariant_valuation_predicate : exists_adjoint_weight_projector) (n1 : exists_symplectic_action_with_shift) (al : PolynomialMethods.M.even_theta_integrality ℱ S) (hb : PolynomialMethods.M.valuation_polynomial_lifting ℱ S) (permuted_coordinate_valuation_gap : PolynomialMethods.M.theta_locus_cardinality_criterion ℱ S) (definable_vector_combination : PolynomialMethods.M.unit_valuation_locus_realization ℱ S) (eta_100 : PolynomialMethods.M.kernel_vector_polynomial_valuation_condition ℱ S)
    (valuation_specialization_of_integral_generator : PolynomialMethods.M.mv_polynomial_valuation_criterion ℱ S) : PolynomialMethods.M.valuation_polynomial_of_uniformization (PolynomialMethods.mem_succ_of_bounded_iteration ℱ) S := by
  intro D C M T o m R z₀ c 𝔱 r exists_common_pullback_ring rec exists_finite_level_representatives _ den
  have := pol_113.exi_103 exists_common_pullback_ring.1.1
  have := exists_common_pullback_ring.1.2.1.1
  have exi_138 := exists_common_pullback_ring.2.1
  obtain ⟨Δ, -, nat_degree_discriminant, -⟩ := (eta_100 D C M T o m R z₀).1 r M ⊤
  refine PolynomialMethods.M.holds_after_finite_extension_mono (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.analytic_parametrization_and den (PolynomialMethods.M.analytic_parametrization_and (hb D C M T o m R z₀ c 𝔱 exists_common_pullback_ring) (permuted_coordinate_valuation_gap D C M T o m R z₀ c 𝔱 exists_common_pullback_ring rec))) (PolynomialMethods.M.analytic_parametrization_of_finite_data (PolynomialMethods.M.valuation_condition_and
    (PolynomialMethods.M.valuation_condition_and (PolynomialMethods.M.admissible_action al z₀.eq exists_common_pullback_ring.1) (valuation_specialization_of_integral_generator D C M T o m R z₀)) (PolynomialMethods.M.valuation_condition_and (definable_vector_combination D C M T o m R z₀).2 (PolynomialMethods.M.eventually_ring_hom_of_prime_condition (PolynomialMethods.M.eventually_mem_of_pos pol_113 R D.n exists_finite_level_representatives.pos)))))) ?_
  rintro p v hp ⟨⟨den, hb, permuted_coordinate_valuation_gap⟩, ⟨norm_sq_mul_pow_le_sum_of_squares, valuation_specialization_of_integral_generator⟩, definable_vector_combination, al⟩ δ x I τ ty base_bound_of_witness definable_coordinate_bounds matrix_reduction_of_auxiliary_bounds
  obtain ⟨s, e⟩ := (o.im.2 (δ • x) x).1 (by rw [o.eqv, base_bound_of_witness, valuation_bound_of_fixed_residues exi_138.1.2.2 ty.2.1])
  obtain ⟨i, n⟩ := m.ne_zero_of_order_eq_one (δ • x)
  obtain ⟨Φ, b⟩ := (transfer_invariant_valuation_predicate T).2.2 s δ (by
    rw [eq_div_of_mul_eq n (PadicComplexRealization.eval_chart_coordinate s _ i).symm, ← e]
    exact div_mem (definable_coordinate_bounds i) (mem_algebraicClosure_iff.2 (by simpa only [eval_action, inv_inv] using PadicComplexRealization.is_algebraic_eval_of_cartier_image definable_coordinate_bounds (T.ρ δ⁻¹ (m.z i)))))
  refine ⟨s, Φ, n1 T m v.V p definable_vector_combination.1 _ δ s Φ x I τ Δ (hb δ ty).2 (hb δ ty).1 b e.symm matrix_reduction_of_auxiliary_bounds definable_coordinate_bounds (den Δ x nat_degree_discriminant base_bound_of_witness matrix_reduction_of_auxiliary_bounds.1) fun η l => ?_⟩
  obtain ⟨j, h⟩ := ((nat_degree_discriminant η).1 l).1
  have q := coprime_of_mem_filtered_action hp (is_dependent_over_set_pow al j)
  have k := valuation_specialization_of_integral_generator norm_sq_mul_pow_le_sum_of_squares _ q (.inl (is_dependent_over_set_pow al j))
  obtain ⟨η', h', a⟩ := permuted_coordinate_valuation_gap δ η x _ ty base_bound_of_witness definable_coordinate_bounds q h (((k η h η (Subgroup.mem_zpowers η)).1.2 x).2 matrix_reduction_of_auxiliary_bounds.1)
  exact ⟨η', k η h, k η' h', a⟩
theorem theta_relations_of_integrality {ℱ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (weighted_polynomial_degree : ratio_data_of_finite_fiber_images) (ub : UniformBounds_1) (fg : bounded_sum_filtration_of_lift_comparison) (exists_map_of_commuting_action : theta_frame_iff_coordinate_relation) (partial_derivative_relations : repeated_block_matrix) (al : PolynomialMethods.M.even_theta_integrality ℱ S) (hb : PolynomialMethods.M.valuation_polynomial_lifting ℱ S) (st : PolynomialMethods.M.stabilizer_index_and_conjugate_bounds ℱ S)
    (coordinate_bound_of_growth : PolynomialMethods.M.valuation_polynomial_hypothesis ℱ S) (norm_sq_mul_pow_le_sum_of_squares : PolynomialMethods.M.valuation_polynomial_of_uniformization ℱ S) (definable_vector_combination : PolynomialMethods.M.unit_valuation_locus_realization ℱ S) (fx : PolynomialMethods.M.parametrization_local_height_condition ℱ) (eta_100 : PolynomialMethods.M.kernel_vector_polynomial_valuation_condition ℱ S) (valuation_specialization_of_integral_generator : PolynomialMethods.M.mv_polynomial_valuation_criterion ℱ S) (rec : PolynomialMethods.M.even_theta_relations_condition_1 ℱ S) (exi_145 : PolynomialMethods.M.local_polynomial_valuation_condition ℱ S) :
    PolynomialMethods.M.theta_transform_condition (PolynomialMethods.mem_succ_of_bounded_iteration ℱ) S := by
  rintro D c 𝔱 _ T o m R exists_common_pullback_ring z₀ rfl
  obtain ⟨M0, lie_word_functional_list, is, -, _⟩ := z₀.padic_complex_valuation_partial_deriv
  have := pol_113.exi_103 exists_common_pullback_ring.1.1
  have exi_138 := exists_common_pullback_ring.2.1
  obtain ⟨x, i, rfl, xs, z⟩ : ∃ x i, o.pr x = c ∧ PolynomialMethods.M.sequence_index_bound m (ℱ (ℱ R)) x ∧ T.ev x (m.z i) = 1 := by
    obtain ⟨x, a, b⟩ := (definable_vector_combination D _ 3 T o m R z₀).1 c (partial_derivative_relations D c 𝔱 exi_138).1 exists_common_pullback_ring.2.2.1
    obtain ⟨i, n⟩ := m.ne_zero_of_order_eq_one x
    exact ⟨Units.mk0 _ (inv_ne_zero n) • x, i, (projection_smul_2 _ x).trans a, .reindex_bounded_family fun l => (PadicComplexRealization.eval_chart_coordinate _ x l).symm ▸
      pol_113.siegel_arithmetic_action_mul (PolynomialMethods.AckermannBounds_1.dependent_inv (b.exists_bounded_projective_scaling i)) (b.exists_bounded_projective_scaling l), (PadicComplexRealization.eval_chart_coordinate _ x i).trans (inv_mul_cancel₀ n)⟩
  have definable_coordinate_bounds := xs.exists_intermediate_field_with_indep_generators
  obtain ⟨r, -, exists_finite_level_representatives, -, partial_derivative_relations, den⟩ := fx.ex (exi_145 D _ 𝔱 3 T o m R exists_common_pullback_ring z₀) (ℱ R)
  have := pol_113.mono partial_derivative_relations
  obtain ⟨Δ, -, nat_degree_discriminant, -⟩ := (eta_100 D _ 3 T o m R z₀).1 r 3 ⊤
  refine PolynomialMethods.M.holds_after_finite_extension_mono (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.analytic_parametrization_and den (norm_sq_mul_pow_le_sum_of_squares D _ 3 T o m (ℱ (ℱ (ℱ R))) z₀.up _ 𝔱 r exists_common_pullback_ring.up (rec D _ _ 𝔱 R rfl exists_common_pullback_ring).up exists_finite_level_representatives (by omega) den.up))
    (PolynomialMethods.M.analytic_parametrization_and (hb D _ 3 T o m R z₀ _ 𝔱 exists_common_pullback_ring) (PolynomialMethods.M.analytic_parametrization_and (st D (S.C D) _ 𝔱 R rfl exists_common_pullback_ring) (coordinate_bound_of_growth D _ 𝔱 3 T o m R exists_common_pullback_ring z₀ rfl)))) (PolynomialMethods.M.analytic_parametrization_of_finite_data (PolynomialMethods.M.valuation_condition_and
    (PolynomialMethods.M.valuation_condition_and (PolynomialMethods.M.admissible_action al rfl exists_common_pullback_ring.1) (valuation_specialization_of_integral_generator D _ 3 T o m R z₀)) (PolynomialMethods.M.valuation_condition_and (definable_vector_combination D _ 3 T o m R z₀).2 (PolynomialMethods.M.valuation_condition_and (PolynomialMethods.M.eventually_ring_hom_of_prime_condition (PolynomialMethods.M.eventually_mem_of_pos pol_113 (ℱ (ℱ R)) D.n exists_finite_level_representatives.pos))
      (PolynomialMethods.M.eventually_ring_hom_of_prime_condition xs.field_range_le_of_ratios_generate)))))) ?_
  rintro p v hp ⟨⟨⟨den, exists_integral_commutator_expansion⟩, hb, st, coordinate_bound_of_growth⟩, ⟨norm_sq_mul_pow_le_sum_of_squares, valuation_specialization_of_integral_generator⟩, definable_vector_combination, al, pt⟩ δ ty
  obtain ⟨I, τ, matrix_reduction_of_auxiliary_bounds⟩ := (weighted_polynomial_degree T m v.V p definable_vector_combination.1 x).1 pt
  obtain ⟨s, Φ, B, -⟩ := exists_integral_commutator_expansion δ x I τ ty rfl definable_coordinate_bounds matrix_reduction_of_auxiliary_bounds
  refine ⟨?_, st _ ty, fun s' Φ' y I' τ' b c h => coordinate_bound_of_growth δ x y i ty rfl z c.1
    (fg T m v.V p definable_vector_combination.1 _ δ s Φ x I τ s' Φ' y I' τ' (hb δ ty).2 (hb δ ty).1 B b c h)⟩
  obtain ⟨j, h, h1, h2, h3⟩ := ub T m v.V p definable_vector_combination.1 _ δ s Φ x I τ (hb δ ty).2 (hb δ ty).1 B
  obtain ⟨k, f, f1, f2⟩ := (definable_vector_combination.2.2.2.1 rfl).2 j h.1 h.2 h1
  refine ⟨k, f, f1, by_contra fun n => h2 (den Δ x nat_degree_discriminant rfl pt h fun η l t u => ?_), fun y un => ?_⟩
  · obtain ⟨j, q⟩ := ((nat_degree_discriminant η).1 l).1
    have := (((valuation_specialization_of_integral_generator norm_sq_mul_pow_le_sum_of_squares _ (coprime_of_mem_filtered_action hp (is_dependent_over_set_pow al j)) (.inl (is_dependent_over_set_pow al j)) η q η (Subgroup.mem_zpowers η)).1.2 x).2 pt).exists_adjoin_coeffs_of_valuation_cover u
    exact valuation_eval_var_lt_one (m.eval_mem_of_generators_mem_1 this.1 _ h.2) fun e => n ⟨_, (f2 _ this).2 e⟩
  obtain ⟨y, rfl⟩ := o.im.1.ge un.choose_spec.1.1
  obtain ⟨t, filtered_coefficient_height_estimate⟩ := (definable_vector_combination.2.1 y).1 ⟨_, un.choose_spec.1⟩
  rw [← projection_smul_2 t y] at un ⊢
  obtain ⟨g, a, b, d⟩ := h3 _ filtered_coefficient_height_estimate ((f2 _ filtered_coefficient_height_estimate).1 un)
  obtain ⟨γ, q, e⟩ := (mem_level_group_iff is).1 a
  replace exists_map_of_commuting_action := fun y' => exists_map_of_commuting_action D _ 3 T o m M0 lie_word_functional_list is rfl p v _ y' hp filtered_coefficient_height_estimate
  refine ⟨γ, q, by simpa only [o.eqv (δ * g), map_mul, e] using (exists_map_of_commuting_action _).1 b, fun β l u => ?_⟩
  obtain ⟨β, rfl⟩ := (o.inj.2 β).2 ⟨p, l.1⟩
  obtain ⟨γ', q', e'⟩ := (mem_level_group_iff is).1 (d β l ((exists_map_of_commuting_action _).2 (by rwa [o.eqv β])))
  exact ⟨γ', q', ((congrArg₂ (fun a b => a * (o.mat δ * b)) e'.symm e.symm).trans (by rw [← map_mul, ← map_mul, inv_mul_cancel_right])).symm⟩
end finite_scale_index.analytic_index_list_1
namespace finite_scale_index.analytic_index_list_1
open Matrix finite_scale_index.L finite_scale_index.valuation_polynomial_data_1 finite_scale_index.IntegralValuations.P finite_scale_index.ValuationLinearAlgebra finite_scale_index.ValuationLinearAlgebra.Q finite_scale_index.integral_matrix_polynomial_bound.AbsoluteValueExtension
open finite_scale_index.fib_100 hiding k
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv ContainsSpecialLinear_1 trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open LT.A (block_map_injective coordinates_ad_mul_vec bracket_eq_ad_mul_vec_1)
variable {D : IsHypersurfacePresentation} {c : complex_coordinate_condition D.n ℝ} {𝔱 : RootCorootAxioms D.n} {δ : transform_compatible D.n ℚ}
theorem coefficient_ring_valuation_condition {ℱ : ℕ → ℕ} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) {R} (B : PolynomialMethods.ContainsSpecialLinear_1 R) {a : ℂ} (h₀ : PolynomialMethods.is_dependent_over_set R a) : PolynomialMethods.M.subgroup_coefficient_ring (ℱ R) fun p v => a ∈ v.V ∧ ∀ σ : ℂ ≃+* ℂ,
    (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) → v.V.valuation (a ^ p - a) < 1 → σ a = a := by
  have := pol_113.exi_103 B
  have h := PolynomialMethods.M.dependent_range_iff_algebraic h₀
  refine PolynomialMethods.M.eventually_ring_hom_mono_1 (PolynomialMethods.M.valuation_condition_and (PolynomialMethods.M.eventually_mem_of_is_algebraic h₀) (PolynomialMethods.M.eventually_ring_hom_forall fun b : {b : ℂ // PolynomialMethods.is_dependent_over_set R b} => PolynomialMethods.M.eventually_mem_of_is_algebraic (PolynomialMethods.AckermannBounds_1.dependent_inv (pol_113.dependent_sub b.2 h₀))))
    fun p v hp ⟨r, k⟩ => ⟨r, fun σ s l => ?_⟩
  have := Fact.mk hp
  have := submodule_bound_of_compatible_valuations hp v.lt
  obtain ⟨n, q⟩ := (mem_bot_iff_intCast p (IsLocalRing.ResidueField v.V)).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2
    (show IsLocalRing.residue v.V ⟨a, r⟩ ^ p = _ from sub_eq_zero.1 (by rw [← map_pow, ← map_sub]; exact (period_map_eq_of_normalized _).2 l)))
  have q : v.V.valuation (a - n) < 1 := (period_map_eq_of_normalized ((⟨a, r⟩ : v.V) - (n : v.V))).1 (by rw [map_sub, map_intCast, q, sub_self])
  have q' : v.V.valuation (σ (a - n)) < 1 := norm_lt_one_iff_mem_of_fraction.2 ((norm_lt_one_iff_mem_of_fraction.1 q).imp (fun z => by rw [z, map_zero]) fun z t =>
    z ((s _ (h.sub (isAlgebraic_int n)).inv).1 (map_inv₀ σ _ ▸ t)))
  have := v.V.valuation.map_sub_lt q' q
  rw [map_sub σ, map_intCast, sub_sub_sub_cancel_right] at this
  exact sub_eq_zero.1 ((norm_lt_one_iff_mem_of_fraction.1 this).resolve_right fun z => z (k ⟨σ a, (PolynomialMethods.K.box_parametrization_principle.arithmetic_valuation_condition_holds R a h₀).2.2.2.1 σ⟩))
theorem fixes_orbit_of_preserves_valuation {ℱ : ℕ → ℕ} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) {R} (B : PolynomialMethods.ContainsSpecialLinear_1 R) : PolynomialMethods.M.AnalyticParametrization (ℱ R) fun _ v => ∀ σ : ℂ ≃+* ℂ,
    (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) → ∀ a ∈ PolynomialMethods.M.exists_germ_in_orbit R, σ a = a :=
  PolynomialMethods.M.holds_after_finite_extension_mono (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.weight_splitting_after_extension R) (PolynomialMethods.M.analytic_parametrization_of_finite_data (PolynomialMethods.M.eventually_ring_hom_forall fun a : {a : ℂ // PolynomialMethods.is_dependent_over_set R a} => coefficient_ring_valuation_condition pol_113 B a.2))) (fun _ _ _ ⟨s, h⟩ σ k =>
    PolynomialMethods.M.fixes_orbit_of_fixes_dependent fun a t => (h ⟨a, t⟩).2 σ k (s _ (PolynomialMethods.M.dependence_mono t) (h ⟨a, t⟩).1)) (max_le (pol_113.m768693 R) le_rfl)
theorem polynomial_extension_succ {ℱ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (fn : galois_level_hom_compatibility) (first_factor_relation_of_product : polynomial_family_property_1) (partial_derivative_relations : repeated_block_matrix) (cn : PolynomialMethods.M.valuation_presentation_condition ℱ) (trace_mul_nilpotent_eq_zero : PolynomialMethods.M.parametrization_local_field_condition ℱ S) : PolynomialMethods.M.stabilizer_index_and_conjugate_bounds (PolynomialMethods.mem_succ_of_bounded_iteration ℱ) S := by
  intro D C c 𝔱 R e₀ exists_common_pullback_ring
  have := pol_113.exi_103 exists_common_pullback_ring.1.1
  have exi_138 := exists_common_pullback_ring.2.1
  have fx := trace_mul_nilpotent_eq_zero.at e₀ exists_common_pullback_ring.1 PolynomialMethods.M.arithmetic_family_of_base (partial_derivative_relations D c 𝔱 exi_138).1 exists_common_pullback_ring.2.2.1
  refine PolynomialMethods.M.holds_after_finite_extension_mono (PolynomialMethods.M.analytic_parametrization_and (cn D c 𝔱 3 R exists_common_pullback_ring PolynomialMethods.M.arithmetic_family_of_base) (fixes_orbit_of_preserves_valuation pol_113 (show 65536 ≤ ℱ R by omega))) ?_
  rintro p v hp ⟨cn, coordinate_bound_of_growth⟩ δ ty _ ⟨γ, a, γ', a', rfl⟩
  have h := (cn δ ty).1
  have b := (period_comparison_mul_mem (period_comparison_mul_mem h a).2 a').1
  refine ⟨(pow_one p).symm ▸ b.1, b.2.1, fun σ β y y' y'' u u'' s n n'' li => ?_⟩
  obtain ⟨u₀, n₀⟩ := (fx σ (coordinate_bound_of_growth σ s)).2.1
  obtain ⟨u₁, w, n₁, -⟩ := (local_matrix_mul_vec_mem D (graded_matrix_ring C) σ _ _ u₀ n₀).1
  obtain ⟨u', w', -⟩ := (local_matrix_mul_vec_mem D (graded_matrix_ring C) σ _ _ u n).1
  have m₁ := galois_compatibility_action n a
  have m₂ := galois_compatibility_action n'' (inv_mem a')
  rw [← matrix_action_eq_arithmetic_action, ← action_iff_mul_action, ← mul_assoc, (inverse_factor_mul_eq_one γ').1, one_mul, action_iff_mul_action, matrix_action_eq_arithmetic_action, inv_inv] at m₂
  obtain ⟨y₂, t, n₂, e⟩ := (graded_matrix_ring C).tot _ σ _ _ u₀ (Nat.mul_pos three_pos (pow_pos hp.pos 2)) (Dvd.intro _ rfl) n₀ _ (C.wf _ _ _ _ m₁).1
  obtain ⟨r, n₃, l, -⟩ := finite_scale_index.admissible_weight.aeval_preserves_congruence fn h.1 h.1 three_pos dvd_rfl w.c w.symm.c w.i (rational_matrix_commute first_factor_relation_of_product exi_138 n₀ h.1.2.1 ty.2.1) n₂ m₂ e
    (by simpa using conjugate_period_lattice_mul (C.wf _ _ _ _ m₂).2.2.1 (C.wf _ _ _ _ n₁).2.2.1)
  obtain ⟨γ₁, g₁, -, e₁⟩ := exists_action_and_conjugate_lattices m₁ n₂
  obtain ⟨γ₂, g₂, -, e₂⟩ := exists_action_and_conjugate_lattices n₃ m₂
  replace e₁ := map_ad_mul_transform e₁
  replace e₂ := map_ad_mul_transform e₂
  rw [scaled_compatibility_iff_intertwines (cyclotomic_exponents_compatible n₂) (cyclotomic_exponents_compatible n₃)] at l
  rw [scaled_compatibility_iff_intertwines (cyclotomic_exponents_compatible n) (cyclotomic_exponents_compatible n'')] at li
  simp only [surjective_intertwiner_comp_automorphism, parabolic_lie_automorphism_transform] at e₁ e₂
  refine ⟨γ₁, g₁, γ₂, g₂, rational_matrix_cast_injective ?_⟩
  rw [← mul_one (map_mod_principal β), ← w'.i, ← mul_assoc, ← li, map_mod_principal_mul, map_mod_principal_mul, map_mod_principal_mul, map_mod_principal_mul, ← mul_assoc (rational_matrix_bound_base u''), e₂, mul_assoc, mul_assoc,
    mul_assoc, ← mul_assoc (rational_matrix_bound_base r), l, e₁, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (map_mod_principal (pairing_condition_of_abs_det_le γ⁻¹.1)), ← map_mod_principal_mul, (inverse_factor_mul_eq_one γ).1, map_rat_matrix_one,
    one_mul, w'.i, mul_one]
end finite_scale_index.analytic_index_list_1
namespace finite_scale_index.analytic_index_list_1.PeriodGrowthBounds
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.ValuationLinearAlgebra finite_scale_index.L
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv ContainsSpecialLinear_1 pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials Gal_100)
open fib_100 (representation_sequence_condition rational_matrix_bound_base map_mod_principal surjective_intertwiner_comp_automorphism parabolic_lie_automorphism_transform map_ad_mul_transform assemble_one_eq_one exists_integral_matrix_lift conjugate_period_lattice_iff_local scaled_compatibility_iff_intertwines map_mod_principal_mul map_rat_matrix_one rational_matrix_cast_injective)
theorem bounded_hypersurface_presentation {ℱ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (fn : galois_level_hom_compatibility) (ex : matrix_coordinate_polynomial.valuation_polynomial_estimate_7) (partial_derivative_relations : repeated_block_matrix) (cn : PolynomialMethods.M.valuation_presentation_condition ℱ) (coordinate_bound_of_growth : PolynomialMethods.M.parametrization_local_height_condition ℱ) (trace_mul_nilpotent_eq_zero : PolynomialMethods.M.parametrization_local_field_condition ℱ S) (nm : PolynomialMethods.M.finite_pair_index_1 ℱ S) :
    PolynomialMethods.M.theta_locus_cardinality_criterion (PolynomialMethods.mem_succ_of_bounded_iteration ℱ) S := fun D C M T o m R z₀ c 𝔱 exists_common_pullback_ring r => by
  obtain ⟨M0, lie_word_functional_list, is, _, -⟩ := z₀.padic_complex_valuation_partial_deriv
  have := pol_113.exi_103 exists_common_pullback_ring.1.1
  have b := exists_common_pullback_ring.2.1
  have k := trace_mul_nilpotent_eq_zero.at z₀.eq exists_common_pullback_ring.1 z₀.arithmetic_function_family_of_intertwining (partial_derivative_relations D c 𝔱 b).1 exists_common_pullback_ring.2.2.1
  have fx : PolynomialMethods.M.AnalyticParametrization (ℱ (ℱ R)) fun p v => ∀ σ, section_coordinate_condition v.V p σ → σ (C.ζ M) = C.ζ M ∧ ∀ a ∈ PolynomialMethods.M.exists_germ_in_orbit (ℱ R), σ a = a :=
    PolynomialMethods.M.holds_after_finite_extension_mono (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.weight_splitting_after_extension (ℱ R)) (PolynomialMethods.M.analytic_parametrization_of_fin_condition (coordinate_bound_of_growth.projection_sum_smul_eq_self (ℱ R)))) fun _ _ _ h σ s =>
      ⟨h.2 σ (.inr ⟨h.1, s⟩) _ (PolynomialMethods.M.dependence_mono (nm D C R z₀.eq exists_common_pullback_ring.1 M z₀.arithmetic_function_family_of_intertwining).ζ), h.2 σ (.inr ⟨h.1, s⟩)⟩
  refine PolynomialMethods.M.holds_after_finite_extension_mono (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.analytic_parametrization_and fx (PolynomialMethods.M.analytic_parametrization_large_primes M)) (PolynomialMethods.M.analytic_parametrization_and r.1.2 (cn D c 𝔱 M R exists_common_pullback_ring z₀.arithmetic_function_family_of_intertwining)))
    fun p v hp ⟨⟨fx, exi_138⟩, rc, hh⟩ δ η x d ty e bounded_relation_complexity_of_section_coordinate co h pt => ?_
  obtain ⟨σ, s⟩ := ex p v.V hp v.lt
  obtain ⟨u, mu⟩ := (k σ (fx σ s).2).2.1
  obtain ⟨a, a'⟩ := C.ex M σ M0 lie_word_functional_list (fx σ s).1
  obtain ⟨z, w, monodromy_sup, g⟩ := a _ (h.2.1.2 c b.1.1)
  obtain ⟨β, h', l, rfl⟩ := level_correspondence_compatibility_1 fn h mu monodromy_sup
  obtain ⟨η', rfl⟩ := (o.inj.2 β).2 ⟨d, h'⟩
  have q := ((rc (M * d * d) 0 (((Nat.coprime_of_lt_prime M0.ne' exi_138 hp).symm.mul_left co).mul_left co)).2 _ ty σ u s mu).1
  rw [pow_zero, mul_one] at q
  have q := eqv_trans (eqv_trans (equiv_mul_left_right q (weighted_pullback_self_iff.1 h').2.2.2.2.1.choose_spec (weighted_pullback_self_iff.1 h).2.2.2.2.2.choose_spec)
    (conjugate_congruence_change_level h h' (cyclotomic_exponents_compatible mu) (cyclotomic_exponents_compatible monodromy_sup) l M0)) (equivalent_of_conjugate_lattices g)
  obtain ⟨t, ht⟩ := exists_veronese_factorization (σ := σ) is (x := η • x) (x' := η' • x) (by rw [o.eqv, o.eqv, e]; exact a' _ _ _ monodromy_sup g)
  refine ⟨η', h', ?_, pt, t, fun i => ht i ▸ s _ (pt.1 i) ?_⟩
  · rw [map_mul, map_mul, mat_inv]
    exact ⟨weighted_pullback_of_equiv hp v co h' (exists_left_inverse_pullback h) (hh _ ty).1.1 q, det_bound_one ▸ q, d, _, _, co, h, h', by rw [mul_assoc, inv_mul_of_weighted_pullback h, mul_one]⟩
  · have := m.is_algebraic_eval_of_cartier_image bounded_relation_complexity_of_section_coordinate (T.ρ η⁻¹ (m.z i))
    rwa [← T.eval_smul_transform η, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply] at this
end finite_scale_index.analytic_index_list_1.PeriodGrowthBounds
