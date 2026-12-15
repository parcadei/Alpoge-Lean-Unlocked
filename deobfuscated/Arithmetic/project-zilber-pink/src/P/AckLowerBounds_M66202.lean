import P.MatrixBoundsOfEntrywiseApprox_M35414

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E7
open Matrix finite_scale_index.L finite_scale_index.indexed_polynomial_row finite_scale_index.E.ArithmeticCoordinates_2 finite_scale_index.Top.U Module Filter Topology finite_scale_index.fib_100
open finite_scale_index.E.comm_ring_condition hiding map_matrix_ad map_matrix_mul_vec_1
open scoped finite_scale_index.E.comm_ring_condition
open E (Equ_100 compatible_group_actions rational_matrix_point_condition complex_linear_map_of_rational PeriodIsogenyData)
open W (aeval_eq_zero_iff_of_prime_relation bounded_presentation_embedding valuative_differential_condition)
variable {l : ℕ} [Fact l.Prime] {n m r : ℕ} {L : IntegralLieBracket n} {S : DerivationEmbeddingInvariance}
abbrev ack_lower_bounds (l : ℕ) [Fact l.Prime] : ℚ_[l] →+* weighted_integrality_condition l := algebraMap ℚ_[l] (weighted_integrality_condition l)
omit [Fact l.Prime] in
theorem rational_action_mul (α : InvolutionPreservingRepresentation m n ℚ) (β : InvolutionPreservingRepresentation n r ℚ) (y : complex_coordinate_condition r ℝ) : aeval_eq_zero_iff_of_prime_relation (α * β) y = aeval_eq_zero_iff_of_prime_relation α (aeval_eq_zero_iff_of_prime_relation β y) :=
  (congrArg (· *ᵥ y) (matrix_transform_mul_1 α β)).trans (mulVec_mulVec _ _ _).symm
omit [Fact l.Prime] in
theorem determinant_lift_action (γ : matrix_transformation_group n) (y : complex_coordinate_condition n ℝ) : aeval_eq_zero_iff_of_prime_relation (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le γ.1) y = arithmeticAction_1 γ y := congrArg (· *ᵥ y) (E.ContinuousPrimeFamilies.map_integral_transform γ)
omit [Fact l.Prime] in
theorem product_automorphism_map {K K' : Type} [Field K] [Field K'] (f : K →+* K') {g : transform_compatible n K} (h : Lie.ProductFieldAutomorphism L g) : Lie.ProductFieldAutomorphism L (g.map f) :=
  ⟨h.1.map f.mapMatrix, parabolic_automorphism_map f h.2⟩
omit [Fact l.Prime] in
theorem product_automorphism_inv {K : Type} [Field K] {g : transform_compatible n K} (h : Lie.ProductFieldAutomorphism L g) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 ∧ Lie.ProductFieldAutomorphism L g⁻¹ :=
  have d := (isUnit_iff_isUnit_det g).1 h.1
  ⟨mul_nonsing_inv g d, nonsing_inv_mul g d, .of_mul_eq_one _ (nonsing_inv_mul g d), SurjectiveParabolicLieEndomorphism.exi_104 h.2 (mul_nonsing_inv g d)⟩
omit [Fact l.Prime] in
theorem bounded_presentation_mono {D₀ D : IsHypersurfacePresentation} {ι N N' X X'} (h : bounded_presentation_embedding D₀ D ι N X) (a : N ≤ N') (b : X ≤ X') : bounded_presentation_embedding D₀ D ι N' X' :=
  ⟨h.1.imp fun _ q => ⟨q.1, q.2.1.trans a, q.2.2⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans (Int.ofNat_le.2 b), h.2.2.2.2.2⟩
variable {D : IsHypersurfacePresentation} {U₀ 𝔱 : RootCorootAxioms D.n} {x y : complex_coordinate_condition D.n ℝ} {k : Equ_100} {p E : ℕ} {v : multivariate_polynomial_analytic_hypothesis.Pad_200 p} {w : ℕ → matrix_transformation_group D.n} {W : transform_compatible D.n ℚ_[l]}
  {ε : transform_compatible D.n (weighted_integrality_condition l)}
omit [Fact l.Prime] in
theorem conjugate_period_lattice_of_commutation (tendsto_padic_of_pow_dvd_sub : polynomial_approximation_condition) (C : D.LevelIndexedCoordinateFamily) {γ : matrix_transformation_group D.n} (h : γ ∈ D.norm_kronecker_eq_mul 3) (z : transform_compatible D.n ℤ) (q : ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z)
    (N : ℕ) (p : 0 < N) : ConjugatePeriodLattice N (γ.1 * z) (z * γ.1) :=
  tendsto_padic_of_pow_dvd_sub D C _ _ _ (fun _ => γ.1) ((C.one _ (mem_connectedComponentIn D.mem) _ _).2 ⟨γ, h, rfl, fun _ _ => conjugate_period_lattice_refl⟩) z q N p
theorem bracket_compatibility_of_period_lattices (h : ∀ j, w j ∈ D.norm_kronecker_eq_mul 3 ∧ ConjugatePeriodLattice (l ^ j) (w j).1 (w (j + 1)).1) (t : coordinate_transform_condition (fun j => (w j).1) W) : local_bracket_compatibility D.L W := by
  obtain ⟨W', t'⟩ := exists_coordinate_representation (l := l) (x := fun j => (w j)⁻¹.1) fun j => by
    have := conjugate_period_lattice_mul (conjugate_period_lattice_mul (conjugate_period_lattice_refl (A := (w j)⁻¹.1)) (h j).2) (conjugate_period_lattice_refl (A := (w (j + 1))⁻¹.1))
    rw [Units.inv_mul, one_mul, mul_assoc, Units.mul_inv, mul_one] at this
    exact is_symm_congr this
  exact mem_matrix_subgroup_of_mutual_congruence (t.rational_matrix_bound_base fun j a => (((canonical_heights D 3).1 _).1 (h j).1).1.1 a ▸ conjugate_period_lattice_refl)
    (((t'.mul t).eq (.const 1) fun j => (w j).inv_mul ▸ conjugate_period_lattice_refl).trans frobenius_lift_one) t.norm_sq_mul_pow_le_sum_of_squares t'.norm_sq_mul_pow_le_sum_of_squares
theorem coordinate_transform_of_approximation (h : LocalMatrixApproximation S U₀ y k v E x w 𝔱 W) : coordinate_transform_condition (fun j => (w j).1) W := h.lim.congr fun _ => rational_matrix_cast_eq_frobenius_lift _
theorem bracket_compatible_of_approximation (h : LocalMatrixApproximation S U₀ y k v E x w 𝔱 W) : local_bracket_compatibility D.L W := bracket_compatibility_of_period_lattices (fun j => ⟨(h.transcendence_basis_specialization_step j).1, (h.transcendence_basis_specialization_step j).2.1⟩) (coordinate_transform_of_approximation h)
theorem parameter_identities_of_local_approximation (tendsto_padic_of_pow_dvd_sub : polynomial_approximation_condition) (h : LocalMatrixApproximation S U₀ y k v E x w 𝔱 W) : ParameterIdentities D W :=
  exists_linear_map_of_smul_add (coordinate_transform_of_approximation h) fun z q j => conjugate_period_lattice_of_commutation tendsto_padic_of_pow_dvd_sub (S.C D) (h.transcendence_basis_specialization_step j).1 z q _ (derivation_finset_prod j)
omit [Fact l.Prime] in
theorem valuative_differential_of_valuation (h : polynomial_differentiation_condition_1.has_valuation_pullback_bounds D) : valuative_differential_condition D := let ⟨_, _, _, _, _, _, _, _, d⟩ := h; d.cut.exists_limit_polynomial_system.1
theorem span_mul_vec_le {V : Set (complex_coordinate_condition D.n ℚ_[l])} {N : polynomial_base D.n (weighted_integrality_condition l)} (h : ∀ a ∈ V, ε *ᵥ (ack_lower_bounds l ∘ a) ∈ N) : derivation_bound_of_galois ε V ≤ N :=
  Submodule.span_le.2 fun _ ⟨a, u, e⟩ => e ▸ h a u
theorem mul_vec_mem_derivation_bound {V : Set (complex_coordinate_condition D.n ℚ_[l])} {a} (h : a ∈ V) : ε *ᵥ (ack_lower_bounds l ∘ a) ∈ derivation_bound_of_galois ε V := Submodule.subset_span ⟨a, h, rfl⟩
theorem inverse_mul_vec_mem_integral_span (c : ε ∈ eval_two_relation_of_algebraic_coefficients D.L (weighted_integrality_condition l)) (e : D.exists_common_valuation_denominator 𝔱 = 𝔱) (h : Lie.ProductFieldAutomorphism D.L W) {a} (m : a ∈ derivation_bound_of_galois ε (W.mulVec '' (coordinate_lift_mul_vec '' (𝔱 : Set _)))) :
    (W.map (ack_lower_bounds l))⁻¹ *ᵥ a ∈ Submodule.span (weighted_integrality_condition l) (exists_homogeneous_polynomial_over_algebra (weighted_integrality_condition l) '' (𝔱 : Set _)) := by
  rw [← mulVecLin_apply, ← Submodule.mem_comap]
  refine span_mul_vec_le ?_ m
  rintro _ ⟨_, ⟨t, u, rfl⟩, rfl⟩
  rw [Submodule.mem_comap]
  obtain ⟨-, i, a'⟩ := product_automorphism_inv (product_automorphism_map (ack_lower_bounds l) h)
  rw [← e]
  refine mem_span_base_change fun t' u' => ?_
  rw [← one_mulVec (exists_homogeneous_polynomial_over_algebra _ t'), ← i, ← mulVec_mulVec, mulVecLin_apply, ← SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion a'.2, ← ad_mul_vec_coordinates c, map_matrix_mul_vec_1, ← SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (product_automorphism_map (ack_lower_bounds l) h).2,
    show ack_lower_bounds l ∘ coordinate_lift_mul_vec t = _ from homogeneous_substitution_comp _ t, ad_base_change_1, rat_matrix_mul_vec_scalar_extension, mem_matrix_centralizer_iff.1 (e.ge u) t' u', show exists_homogeneous_polynomial_over_algebra (weighted_integrality_condition l) 0 = 0 from funext fun _ => Rat.cast_zero,
    mulVec_zero, mulVec_zero, mulVec_zero]

theorem theta_minpoly_prime_condition (S : DerivationEmbeddingInvariance) : prime_minpoly_reduction_condition S := by
  intro twm_100 siegel_height_consequence minimal_polynomial_prime_condition_holds loc minpoly_condition_of_field_condition local_orbit_comparison minimal_engel_le_of_mem symplectic_comparison_of_auxiliary_bounds D₀ U₀ y k l _ ε complexity_select_option cr mt exi_136 integrable_fderiv_smul pr h_loc_5204 I
  obtain ⟨k', p, v, E, x, w, 𝔱, W, h_arg_3013, a, ⟨a0, a1⟩, st, le, nz, analytic_at_of_local_condition, l1, exists_subst_hom_preserving_constant, ht, homogeneous_relation_matrix⟩ := siegel_height_consequence D₀ U₀ y k l ε complexity_select_option cr mt exi_136 integrable_fderiv_smul pr
  refine or_iff_not_imp_left.2 fun ne => ?_
  have c := chain_matrix_conditions_iff_descends.2 pr.2.1
  have kw := (bracket_compatible_of_approximation st).1
  obtain ⟨h, h_arg_9587, hl⟩ := minimal_polynomial_prime_condition_holds _ D₀.L _ I ⟨_, D₀.mem⟩ pr.2.2 h_arg_3013 (lt_of_le_of_ne (l1.trans inf_le_left) fun e => ne (coordinate_polynomial_base_change c pr.1 pr.2.2 nz
    (analytic_at_of_local_condition.trans_eq e) fun x => (l1 (e.ge ⟨x, rfl⟩)).2)) a (analytic_at_of_local_condition a0) exists_subst_hom_preserving_constant (fun e => nz (le_bot_iff.1 (analytic_at_of_local_condition.trans_eq e)))
    (semisimple_ad_of_mem_span st.pt.2.2.1 st.pt.2.2.2 (product_automorphism_map (ack_lower_bounds l) kw) (inverse_mul_vec_mem_integral_span c st.pt.2.2.2 kw a1)) homogeneous_relation_matrix
  refine ⟨h_arg_3013, a, h, h_arg_9587, analytic_at_of_local_condition, l1.trans inf_le_right, a0, ht, hl, fun pa => ?_⟩
  obtain ⟨D, ι, ε', t, W', 𝔥, 𝔰, h', Z, base_le_threshold, weighted_monomial_mem, gen⟩ := loc D₀ U₀ y k' l p v E x w 𝔱 W st ε h_arg_3013 a h h_arg_9587 pr (le ▸ ⟨a0, a1⟩) (le ▸ nz)
    (le ▸ ne) (le ▸ analytic_at_of_local_condition) (le ▸ analytic_at_of_local_condition.trans (l1.trans inf_le_right)) hl pa
  obtain ⟨M, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩ : ∃ M, M ∣ 15 ∧ 3 ≤ M ∧ M.Coprime l ∧ 3 ∣ M * l := by
    by_cases e : l = 3
    · exact ⟨5, by decide, by decide, by rw [e]; decide, by rw [e]; decide⟩
    · exact ⟨3, by decide, le_rfl, (Nat.coprime_primes Nat.prime_three Fact.out).2 (Ne.symm e), dvd_mul_right _ _⟩
  obtain ⟨cont_diff_at_smul_fderiv_apply, ⟨X₀, eval_eq_zero_of_aeval_eq_zero_of_indep⟩, pl, -⟩ := base_le_threshold.eval_eq_zero_of_aeval_eq_zero_of_indep
  have sl : Top.is_admissible_form D₀ := let ⟨_, E, p, a, _⟩ := complexity_select_option; ⟨E, p, a⟩
  obtain ⟨c₀, r, z, hw⟩ := twm_100 D₀ cr D.n
  obtain ⟨⟨w₀, em, -⟩, -⟩ := hw D ι (X₀ + 3) 3 cont_diff_at_smul_fderiv_apply le_rfl (bounded_presentation_mono eval_eq_zero_of_aeval_eq_zero_of_indep (by omega) (by omega)) three_pos dvd_rfl (by omega)
  obtain ⟨-, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, -⟩ := base_le_threshold.transfer_of_closed_preimages
  obtain ⟨c₁, hz⟩ := symplectic_comparison_of_auxiliary_bounds D l M ε' cont_diff_at_smul_fderiv_apply dot_product_singleton_words ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 pl Z w₀ _ _ _ em (minpoly_condition_of_field_condition D l M ε' cont_diff_at_smul_fderiv_apply dot_product_singleton_words ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 pl (.inr ⟨D₀, ι, X₀, sl, eval_eq_zero_of_aeval_eq_zero_of_indep⟩) weighted_monomial_mem)
    (t1 Z (.inr t2)).1 matrix_submodule_bound_combined integral_base_of_positive_level
  obtain ⟨c₂, he⟩ := minimal_engel_le_of_mem D₀ D ι sl cr
  obtain ⟨k₂, shifted_commutator_sandwich_eq_zero, mul_106, hc⟩ := local_orbit_comparison D₀ U₀ y k' l p v E x w 𝔱 W st D ι ε' t W' 𝔥 𝔰 h' Z M base_le_threshold m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply number_field_polynomial_data_2
  have h_loc_19286 := valuation_le_one_of_aut st.pt.1 shifted_commutator_sandwich_eq_zero mul_106.2.1
  have reindex_sigma_of_admissible := valuation_le_one_of_aut st.pt.2.1 shifted_commutator_sandwich_eq_zero mul_106.2.1
  obtain ⟨η, hy⟩ := exists_arithmetic_point h_loc_19286
  obtain ⟨η', hx⟩ := exists_arithmetic_point reindex_sigma_of_admissible
  obtain ⟨X, xl, Γ, N, j, A, B, d, α₀, u₀, s0, lv, exists_monic_division_degree_bound, galois_valuation_estimate, norm_bound_operator_action, finite_witnesses_inl, map_polynomial_family_comp, commuting_span_involution_bound⟩ := hc ((c₂ + 1) * c₁ + c₂)
    (max (max η η') (finrank ℚ k₂ + E + p))
  rw [ge_iff_le, max_le_iff, max_le_iff] at xl
  have deformed_anticommutator : 2 ≤ X := s0.2.2.2.1
  obtain ⟨w', f, wl, exists_valuation_comparison_family, finite_of_separating_valuations, fa⟩ := he X Γ N _ A k₂ _ y p v E d s0 lv exists_monic_division_degree_bound (by
      rintro b (rfl | rfl)
      exacts [arithmetic_point_action (st.transcendence_basis_specialization_step _).1 reindex_sigma_of_admissible (norm_embedding_le_mul_height_of_ne_zero hx xl.1.2), ⟨h_loc_19286, norm_embedding_le_mul_height_of_ne_zero hy xl.1.1⟩]) mul_106 xl.2
    (Nat.Coprime.mul_left (st.exists_limit_polynomial_system.2.2.2.2.coprime_mul_right_right).symm (st.exists_limit_polynomial_system.2.2.2.2.coprime_mul_left_right.symm.pow_left j))
    (st.transcendence_basis_specialization_step j).2.2 galois_valuation_estimate norm_bound_operator_action (lt_of_le_of_lt (by gcongr <;> [linarith; omega]) finite_witnesses_inl)
  have := hz _ w' f B (gen M dot_product_singleton_words ad_cube_apply_eq_ad_apply α₀ u₀) exists_valuation_comparison_family finite_of_separating_valuations fun s α u b galois_valuation_estimate => by
    obtain ⟨γ, g, β, m, e⟩ := commuting_span_involution_bound s α u b galois_valuation_estimate
    obtain ⟨_, _, -, -, q⟩ := s0.2.2.2.2.2.2
    rw [← rational_action_mul, ← Matrix.mul_assoc, e, rational_action_mul, determinant_lift_action, exists_valuation_comparison_family.2 γ g _ ((q β (Finset.mem_insert_of_mem m)).1.2.2.2.1 y h_loc_19286.1), fa β m,
      mul_zero]
  have n0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have mixed_anticommutator_eq_scaled_delta : (1 : ℝ) ≤ (N + X + 2) ^ c₂ := one_le_pow₀ (by linarith)
  have y2 : (w' : ℝ) ≤ (N + X + 2) ^ c₂ := wl.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  refine map_polynomial_family_comp.not_ge ((show (l : ℝ) ^ B ≤ (w' + 2) ^ c₁ by exact_mod_cast this).trans ?_)
  rw [pow_add, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) ?_ _).trans (le_mul_of_one_le_right (by positivity) mixed_anticommutator_eq_scaled_delta)
  rw [pow_succ]
  nlinarith
end finite_scale_index.E7
