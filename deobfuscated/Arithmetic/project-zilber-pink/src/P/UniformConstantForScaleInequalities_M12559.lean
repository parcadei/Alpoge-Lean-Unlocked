import P.LocalComponentLifting_M73109
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ExistsProjectionAndSmallNondvdSplittin_M77851
import P.UniformPowerMemTransformSet_M28889
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.A
open Matrix Finset finite_scale_index.L
open Real (log log_pow log_le_self log_natCast_nonneg log_nonneg)
section
variable {n c c₀ q : ℕ} [Fact q.Prime] {L : IntegralLieBracket n} {h : complex_coordinate_condition n ℚ_[q]} {E : ℤ → transform_compatible n ℚ_[q]} {τ τ' κ κ' : transform_compatible n ℚ_[q]}
variable (H : ExtendedAuxiliaryPolynomialBounds L c h E)
include H
end
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p N N' : ℕ} {a b g : transform_compatible D.n (EventuallyRingHom p)} {𝔱 : RootCorootAxioms D.n} {π : transform_compatible D.n ℚ}
theorem uniform_constant_for_scale_inequalities (s c₁ c₂ : ℕ) : PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds s).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds c₁).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds c₂))) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (K : ℕ) => ∀ (Z a l : ℝ) (N p : ℕ), Le Z a 1 → Le Z l 2 → Le Z p 1 → Le Z N 1 →
    (a + (p + ((p ^ s + 1) * ((3 * N * p) ^ c₁ + 1) : ℕ) * l) + 2) ^ c₂ ≤ Z ^ K :=
  ⟨_, fun _ _ _ _ _ a l p N => (((a.add (p.add ((((p.valuation_eq_uniformizer_pow_2 s).nonarchimedean_sum_le_one_mul (Le.c a.1 1)).sum_sq_norm_inner_matrix_mul_vec_eq ((((((Le.c a.1 3).sum_sq_norm_inner_matrix_mul_vec_eq N).sum_sq_norm_inner_matrix_mul_vec_eq p).valuation_eq_uniformizer_pow_2 c₁).nonarchimedean_sum_le_one_mul
    (Le.c a.1 1)))).mul l))).add (Le.c a.1 2)).pow c₂).2.2⟩
variable [Fact p.Prime]
omit [Fact p.Prime] in
theorem field_extension_bound_of_fiber_estimates (grp : integral_prime_condition) (split_frame_polynomial_bound : uniform_power_mem_transform_set) (exists_fiber_sum_ge_div : prime_integrality_condition_3) (rat : siegel_generator_step_condition) (wr : intermediate_field_property_1) (weighted_projectors_mul_inverse : has_prescribed_valuation_exponents.field_extension_polynomial_condition) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (exists_integral_tuple_nonvanishing : SiegelGeometry.weighted_degree_sequence_condition.number_field_valuation_property)
    (van_200 : PolynomialMethods.ArithmeticPolynomial_4.has_matrix_derivative_at) (ch : number_field_extension_condition_17 → E.galois_descent_condition) : auxiliary_prime_matrix_rank_bound := fun valuation_subring_coordinate_criterion D C g complexity_select_option => by
  obtain ⟨c₀, c0, grp⟩ := grp D C g complexity_select_option
  obtain ⟨c1, -, split_frame_polynomial_bound⟩ := split_frame_polynomial_bound D C g complexity_select_option
  obtain ⟨c2, -, exists_fiber_sum_ge_div⟩ := exists_fiber_sum_ge_div D C g complexity_select_option
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, rat⟩ := rat D C g complexity_select_option
  obtain ⟨c, c', exists_projection_and_small_nondvd_splitting⟩ := exists_projection_and_small_nondvd_splitting wr weighted_projectors_mul_inverse f1 exists_integral_tuple_nonvanishing van_200 (ch valuation_subring_coordinate_criterion) D
  obtain ⟨K₀, hK⟩ := uniform_constant_for_scale_inequalities (g.s.N * g.s.N) c2 c'
  refine ⟨c₀ + c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + K₀ + 3 + K₀ * (c₀ * c) * 4, by omega, fun p _ e he hc P b γ θ N a 𝔱 δ N₀ j bs cN hθ θy h_arg_3472
    ⟨mem_level_three_of_related, ⟨x, mt⟩, tg⟩ i f is_compatible_lie_extension compatible_lift_of_unit_eval exi_145 => ?_⟩
  obtain ⟨extend_with_witnesses, G2, assemble_complex_blocks, -, bounded_integral_relation_of_rational⟩ := grp p e he (by omega)
  obtain ⟨finite_of_separating_valuations, r1, r2⟩ := rat p e he (by omega) P b γ bs
  replace split_frame_polynomial_bound := (split_frame_polynomial_bound p e he (by omega)).2
  replace exists_fiber_sum_ge_div := exists_fiber_sum_ge_div p e he (by omega) 3 N γ (skew_adjoint_of_hermitian_contraction p θ)
  subst he
  have h3 : 3 < p := by omega
  have exists_extension_matrix_data := translated_norm_of_decomposition assemble_complex_blocks
  have I := (extend_with_witnesses e.eventual_transform_set (.inl (.inr rfl))).2
  obtain ⟨π, pj, exists_projection_and_small_nondvd_splitting⟩ := exists_projection_and_small_nondvd_splitting 𝔱 x δ N₀ j mt i f is_compatible_lie_extension compatible_lift_of_unit_eval exi_145
  have a0 := log_natCast_nonneg N₀
  have map_zeta_ratio_inv_action : (p : ℝ) ≤ N * p := by exact_mod_cast Nat.le_mul_of_pos_left p hθ.1
  have determinant_product_equations_of_fintype : (N : ℝ) ≤ N * p := by exact_mod_cast Nat.le_mul_of_pos_right N (by omega)
  have unit_equation_ratio_height_le : (K₀ : ℝ) + 3 ≤ p := by exact_mod_cast (by omega : K₀ + 3 ≤ p)
  have four_tuple_coordinates := K₀.cast_nonneg (α := ℝ)
  generalize int_109 : N * p + log N₀ = Z
  have polynomial_identity_property_1 : 2 ≤ Z := by linarith
  have AnalyticPolynomials_1 := one_le_pow₀ (n := K₀) (show 1 ≤ Z by linarith)
  obtain ⟨s, sc, hs⟩ := homogeneous_mem_span_of_degree_gt (fun q ⟨u, _⟩ => u.out.pos) (by omega) a0 AnalyticPolynomials_1 exists_projection_and_small_nondvd_splitting (hK Z _ _ N p ⟨polynomial_identity_property_1, a0, by linarith⟩
    ⟨polynomial_identity_property_1, log_nonneg AnalyticPolynomials_1, by
      rw [log_pow, pow_two]; exact mul_le_mul (by linarith) (log_le_self (by linarith)) (log_nonneg (by linarith)) (by linarith)⟩
    ⟨polynomial_identity_property_1, by linarith, by linarith⟩ ⟨polynomial_identity_property_1, N.cast_nonneg, by linarith⟩) _ le_rfl
  let ε := finProdFinEquiv.trans (equivFinOfCardEq sc).symm
  obtain ⟨Q, degree_filtration_ideal, hQ⟩ : ∃ Q : _ × _ → prime_matrix_type p, Function.Injective Q ∧ ∀ t, WeightFiltrationSplitting D c π (Q t).1.1 ∧ ((Q t).1.1 : ℝ) ≤ Z ^ K₀ :=
    ⟨fun t => ⟨⟨ε t, (hs _ (ε t).2).1.elim fun u _ => u.out⟩, (hs _ (ε t).2).2.1⟩,
      fun t t' u => ε.injective (Subtype.ext (congrArg (·.1.1) u)), fun t => ⟨(hs _ (ε t).2).1, (hs _ (ε t).2).2.2⟩⟩
  choose τ m t1 ta exi_145 lc using fun t => local_component_lifting h3 G2 (fun g u => (split_frame_polynomial_bound g u).1) c0 (Q t) (bounded_integral_relation_of_rational _) mem_level_three_of_related pj (hQ t).1
  obtain ⟨a1, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -, h_loc_20169, -⟩ := id bs
  have h_loc_15021 : CompatibleValuationFamily P (P.exists_congruent_factor (skew_adjoint_of_hermitian_contraction p θ)) := matrix_reduction_of_height_bounds BoundedThetaHom.exists_root_reflection_matrix (BoundedThetaHom.symm ⟨N, θ, cN, hθ, θy.symm, by
    change P.a * _ = _; rw [a1, one_mul, mul_one]⟩) (a1 ▸ K.one_mem_matrix_set) (local_pair_relation.exists_root_reflection_matrix ok.1)
  have exists_alg_equiv_of_fixed_values : ∀ t z, τ t * z = z * τ t → (τ t)⁻¹ * z * τ t = z := fun t z u => by
    rw [mul_assoc, ← u, ← mul_assoc, K.inv_mul_of_mem_fiber h3 (G2 (m t)), one_mul]
  choose i₁ _ i₂ _ ne κ h_arg_9792 h_le_2666 h_le_4011 h_le_4886 eta_lt_quarter using fun k => exists_fiber_sum_ge_div _ univ (fun _ => P) (fun i => τ (k, i)) ⟨three_pos, dvd_rfl, K.curve_point_vanishing_of_fiber_hypotheses h3⟩
    (by simp) (K.skew_adjoint_mem_fiber hθ) fun i _ => have u := (tg _ (m (k, i))).1.2 (ta _)
      ⟨finite_of_separating_valuations, h_loc_15021, G2 (m _), by rw [exists_alg_equiv_of_fixed_values _ _ u.1]; exact level_one_of_subgroup_mem h3 h_loc_20169, by rw [exists_alg_equiv_of_fixed_values _ _ u.2]; exact matrix_level_of_weighted_pullback hθ⟩
  choose sec_103 st using fun k => r2 _ (h_le_2666 k) (compatible_valuation_family_symm h3 (eta_lt_quarter k))
  have w := fun k => (r1 _ _ (st k)).2 (h_le_4011 k)
  have h_mem_1850 : ∀ g ∈ growth_subalgebra.G e.H ⊤ e.W.toSubring, e.I g := fun g h => growth_subalgebra.matrix_entry_mem_1 (e.exists_rescaled_parameter_bounds (by omega)) h
  obtain ⟨F, hF⟩ := e.exists_multiple_of_eigenvalue_mem e.s.N
  obtain ⟨k₁, k₂, local_test_mul_left, prime_bound_of_valuation_reduction⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k => F (sec_103 k)) (by simp)
  have integral_instance := fun k => matrix_level_mul (matrix_level_mul (exi_145 (k, i₁ k)) (level_one_of_subgroup_mem h3 (h_arg_9792 k))) (matrix_level_inv (exi_145 (k, i₂ k)))
  have exists_homogeneous_polynomial_over_algebra : ev (Q (k₂, i₂ k₂)) ((τ (k₂, i₁ k₂) * κ k₂ * (τ (k₂, i₂ k₂))⁻¹)⁻¹ * (τ (k₁, i₁ k₁) * κ k₁ * (τ (k₁, i₂ k₁))⁻¹)) =
      ev _ (τ (k₂, i₂ k₂)) * ev _ ((κ k₂)⁻¹ * κ k₁) := by
    have o := fun i => t1 (k₁, i) _ (degree_filtration_ideal.ne (a₁ := (k₂, i₂ k₂)) fun u => local_test_mul_left (congrArg Prod.fst u).symm)
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (K.mul_inv_of_mem_fiber h3 (G2 (m (k₂, i₂ k₂))))]
    simp only [map_mul, (o _).1, (o _).2, (t1 (k₂, i₁ k₂) _ (degree_filtration_ideal.ne (a₁ := (k₂, i₂ k₂)) fun u => ne k₂ (congrArg Prod.snd u).symm)).2,
      mul_one, one_mul, mul_assoc]
  have L : ∀ t, Le Z ((Q t).1.1 ^ (c₀ * c) : ℕ) (K₀ * (c₀ * c)) := fun t => Le.valuation_eq_uniformizer_pow_2 ⟨polynomial_identity_property_1, Nat.cast_nonneg _, (hQ t).2⟩ _
  have exists_continuous_polynomial_divided_difference := matrix_level_mul (matrix_level_inv (integral_instance k₂)) (integral_instance k₁)
  obtain ⟨η, hη⟩ : ∃ η : _ → transform_compatible D.n (EventuallyRingHom p), ∀ k, τ (k, i₁ k) * κ k * (τ (k, i₂ k))⁻¹ = η k := ⟨_, fun _ => rfl⟩
  simp only [hη] at h_le_2666 h_le_4011 h_le_4886 eta_lt_quarter st exists_homogeneous_polynomial_over_algebra exists_continuous_polynomial_divided_difference
  have rel_index_eq_map_mul_ker := K.inv_mul_of_mem_fiber h3 (G2 (h_le_2666 k₂))
  have ir := K.mul_inv_of_mem_fiber h3 (G2 (h_le_2666 k₂))
  have g1 := (I _ (h_le_2666 k₂)).2.1
  have g2 := (I _ g1).2.2 _ (h_le_2666 k₁)
  have cm : ∀ z, (∀ k, η k * z = z * η k) → (η k₂)⁻¹ * η k₁ * z = z * ((η k₂)⁻¹ * η k₁) := fun z u => by
    rw [mul_assoc, u, ← one_mul (z * (_ * _)), ← rel_index_eq_map_mul_ker, mul_assoc, ← mul_assoc (η k₂), u, mul_assoc z, ← mul_assoc (η k₂), ir, one_mul]
  have maximal_valuation_difference := compatible_valuation_factors h3 exists_extension_matrix_data (eta_lt_quarter k₂) (G2 g2)
  rw [witt_lift_action_mul, ← mul_assoc, ir, one_mul] at maximal_valuation_difference
  obtain ⟨j', s'⟩ := r2 _ g2 (combine_submodule_power_bounds h3 (compatible_valuation_family_symm h3 (eta_lt_quarter k₁)) maximal_valuation_difference)
  have e1 : sec_103 k₂ * j' = sec_103 k₁ := ((r1 _ _ ((r1 _ _ (st k₂)).1 _ _ s').1).1 _ _ (st k₁)).2.1 (by rw [← mul_assoc, ir, one_mul])
  have gi := inv_mem_and_mul_inv e.hH.1 (w k₂).1
  have cont_diff_at_smul_fderiv_apply := Loc.S.mul (h_mem_1850 _ gi.1) (hF _ _ (h_mem_1850 _ (w k₁).1) (h_mem_1850 _ (w k₂).1) (w k₁).2.1 (w k₂).2.1 prime_bound_of_valuation_reduction)
  rw [← e1, mul_sub, ← mul_assoc, gi.2.2, one_mul] at cont_diff_at_smul_fderiv_apply
  have t' := (tg _ g2).1.1 ⟨cm _ h_le_4011, cm _ h_le_4886⟩
  refine ⟨_, j', _, _, ⟨s', cm _ h_le_4011, fun i => ?_⟩, t', exists_continuous_polynomial_divided_difference, ?_, lc _ _ _ (K.mul_mem_matrix_set (K.inv_mem_matrix_set h3 (h_arg_9792 k₂)) (h_arg_9792 k₁)) exists_homogeneous_polynomial_over_algebra t'⟩
  · rw [← pow_sub_one_mul i.pos.ne']
    exact Loc.S.mul (cont_diff_at_smul_fderiv_apply.i.pow _) cont_diff_at_smul_fderiv_apply i
  · rw [mul_one, mul_one]
    exact (((L _).sum_sq_norm_inner_matrix_mul_vec_eq (L _)).sum_sq_norm_inner_matrix_mul_vec_eq ((L _).sum_sq_norm_inner_matrix_mul_vec_eq (L _))).up (by omega)
end finite_scale_index.RankedValueSpace.A
