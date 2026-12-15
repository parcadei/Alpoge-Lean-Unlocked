import P.IsTermBinaryApply_M34373

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E7
open Matrix finite_scale_index.L finite_scale_index.indexed_polynomial_row finite_scale_index.E finite_scale_index.E.ArithmeticCoordinates_2 finite_scale_index.Top.U Module NumberField
open finite_scale_index.fib_100 (InvolutionPreservingRepresentation polynomial_approximation_condition)
open finite_scale_index.LT.A.K (BoundedCentralizerWitness mem_weight_space_of_eigenvector constant_of_local_ad_invariance centralizer_witness_mono sub_mem_of_ad_mem mem_adjoin_singleton_trans)
open W (bounded_presentation_embedding aeval_eq_zero_iff_of_prime_relation valuative_differential_condition)
open Algebra (adjoin)
section
variable {F : Type} [Field F] [NumberField F] {D₀ D : IsHypersurfacePresentation} {l : ℕ} [Fact l.Prime] {ι : ThetaOrbitSeparation D₀ D} {ω : F →+* transform_compatible D.n ℚ} {e : transform_compatible D₀.n F}
  {P : InvolutionPreservingRepresentation D₀.n D.n F} {i : F →+* weighted_integrality_condition l} {ε T : transform_compatible D.n ℚ_[l]} {T₀ : transform_compatible D₀.n (weighted_integrality_condition l)} {𝔩 : polynomial_base D₀.n ℚ_[l]} (h : IntegralFieldRealization ι ω e P) (t : EtaleSolution P i ε)
include h t
theorem IntegralFieldRealization.local_orbit_comparison (u : IsUnit T) (u' : T ∈ homogeneous_gluing_base_change D.L ℚ_[l]) (q : ∀ b, exists_integral_regular_representation P i (T *ᵥ b) = T₀ *ᵥ exists_integral_regular_representation P i b)
    (k : ∀ v ∈ derivation_bound_of_galois (e.map i) 𝔩, T₀ *ᵥ v ∈ derivation_bound_of_galois (e.map i) 𝔩) (n : ¬ ∀ v, (T₀ - 1) *ᵥ e.map i *ᵥ v ∈ exists_spanning_field_generators D₀.L (derivation_bound_of_galois (e.map i) 𝔩)) {𝔥}
    (d : 𝔥 = Submodule.span ℚ_[l] {b | ∃ ω ∈ W.matrix_sequence_congruence D, ∃ a ∈ 𝔩, b = ε *ᵥ complex_linear_map_of_rational ω *ᵥ map_mod_principal ι *ᵥ a}) :
    𝔥.map T.mulVecLin = 𝔥 ∧ ∃ a, T *ᵥ a - a ∉ exists_spanning_field_generators D.L 𝔥 := by
  have ind : ∀ V : polynomial_base D.n ℚ_[l], (∀ f, ∀ a ∈ 𝔩, ε *ᵥ minpoly_eq_of_monic_irreducible _ (ω f) *ᵥ minpoly_eq_of_monic_irreducible _ ι *ᵥ a ∈ V) → 𝔥 ≤ V := fun V p => d.trans_le
    (Submodule.span_le.2 fun _ ⟨X, c, a, m, r⟩ => (h.exists_common_valuation_denominator.ge c).elim fun f s => by rw [r, ← s]; exact p f a m)
  have mem : ∀ f, ∀ a ∈ 𝔩, ε *ᵥ minpoly_eq_of_monic_irreducible _ (ω f) *ᵥ minpoly_eq_of_monic_irreducible _ ι *ᵥ a ∈ 𝔥 := fun f a m =>
    d.ge (Submodule.subset_span ⟨_, chain_matrix_conditions_iff_descends.1 (h.option_equiv_left_rename_some f), a, m, rfl⟩)
  have sp : Submodule.span (weighted_integrality_condition l) (exists_integral_regular_representation P i '' (𝔥 : Set _)) = derivation_bound_of_galois (e.map i) 𝔩 := le_antisymm (Submodule.span_le.2 (Set.image_subset_iff.2
    (ind (((derivation_bound_of_galois (e.map i) 𝔩).restrictScalars ℚ_[l]).comap (exists_integral_regular_representation P i)) fun f a m => by
      rw [Submodule.mem_comap, t.exists_base_coordinates_of_galois_stable_line, h.chart_linear_comp_eq_transition, h.wei_100]
      exact (derivation_bound_of_galois (e.map i) 𝔩).smul_mem _ (mul_vec_mem_derivation_bound m)))) (span_mul_vec_le fun a m => Submodule.subset_span ⟨_, mem 1 a m, by
        rw [t.exists_base_coordinates_of_galois_stable_line, h.chart_linear_comp_eq_transition, h.wei_100, map_one, one_smul]⟩)
  refine ⟨Submodule.eq_of_le_of_finrank_eq ?_ (Submodule.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2 u) 𝔥).finrank_eq.symm,
    not_forall.1 fun z => n (h.top (N := (exists_spanning_field_generators D₀.L (derivation_bound_of_galois (e.map i) 𝔩)).comap (T₀ - 1).mulVecLin) fun b => ?_)⟩
  · rintro _ ⟨b, m, rfl⟩
    have := h.addition_formula_derivatives (V := 𝔥) (b := T *ᵥ b) t (fun f => ind (𝔥.comap (minpoly_eq_of_monic_irreducible _ (ω f)).mulVecLin) fun f' a m => by
      rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, mul_comm_of_special_dimension D.mem (special_dimension_map_mem (h.option_equiv_left_rename_some f)) t.c, ← mulVec_mulVec,
        mulVec_mulVec _ (minpoly_eq_of_monic_irreducible _ (ω f)), ← map_rational_matrix_mul_1, ← map_mul]
      exact mem _ a m) (by rw [q, sp]; exact k _ (sp.le (Submodule.subset_span ⟨b, m, rfl⟩)))
    rwa [mulVec_mulVec, ← exists_coeff_norm_iff_branched_fiber.1 u' ε t.c, ← mulVec_mulVec, (mem_idempotent_range_iff_fixed t.id).1 (ind _ (fun _ _ _ => LinearMap.mem_range_self ε.mulVecLin _) m)] at this
  · have := h.galois_valuation_estimate (i := i) (z b)
    rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, one_mulVec]
    rwa [sp, map_sub, q] at this
theorem IntegralFieldRealization.exists_approx_of_decomposition_invariant {a b : complex_coordinate_condition D.n ℚ_[l]} {h_arg_9587 h_arg_10526} (u : ε *ᵥ b = b) (m : exists_integral_regular_representation P i b ∈ h_arg_9587 ⊔ ⨆ j > 0, wt D₀.L (exists_integral_regular_representation P i a) j)
    (p : h_arg_9587 ≤ wt D₀.L (exists_integral_regular_representation P i a) 0) (q : h_arg_9587 ≤ exists_spanning_field_generators D₀.L h_arg_10526) : b ∈ wt D.L a 0 ⊓ exists_spanning_field_generators D.L (LinearMap.range ε.mulVecLin ⊓
      (h_arg_10526.restrictScalars ℚ_[l]).comap (exists_integral_regular_representation P i)) ⊔ ⨆ j > 0, wt D.L a j := by
  obtain ⟨c, c1, n, n1, r⟩ := Submodule.mem_sup.1 m
  obtain ⟨c', c2, n', power_growth_estimate_of_le_pow, r'⟩ := Submodule.mem_sup.1 (constant_of_local_ad_invariance (wt D.L a 0 ⊔ BoundedCentralizerWitness D.L a (· > 0)) (fun j eventually_eq_of_equal_invariants v z => eventually_eq_of_equal_invariants.eq_or_lt.elim
    (fun s => Submodule.mem_sup_left (End.mem_eigenspace_iff.2 (s ▸ z))) fun s => Submodule.mem_sup_right (mem_weight_space_of_eigenvector s z))
    (h.mem_bounded_centralizer_of_representation (p := (0 ≤ ·)) t u (r ▸ add_mem (LT.A.K.mem_centralizer_of_ad_zero le_rfl (exists_definable_point.1 (p c1))) (centralizer_witness_mono (p := (· > 0)) (fun _ => le_of_lt) n1))))
  have z : exists_integral_regular_representation P i c' - c = 0 := eq_zero_of_zero_and_positive_weight (sub_mem (exists_definable_point.2 (by rw [← h.exists_integral_commutator_expansion, exists_definable_point.1 c2, map_zero])) (p c1)) (by
    rw [show exists_integral_regular_representation P i c' - c = n - exists_integral_regular_representation P i n' by rw [sub_eq_sub_iff_add_eq_add, ← map_add, r', ← r, add_comm]]
    exact sub_mem n1 (h.mem_weight_centralizer power_growth_estimate_of_le_pow))
  refine Submodule.mem_sup.2 ⟨c', ⟨c2, lie_compatible_iff_le_normalizer.2 fun v w => ⟨(mem_idempotent_range_iff_fixed t.id).2 (by rw [ad_mul_vec_coordinates t.c, (mem_idempotent_range_iff_fixed t.id).1 w.1]), ?_⟩⟩, n', power_growth_estimate_of_le_pow, r'⟩
  show exists_integral_regular_representation P i _ ∈ h_arg_10526
  rw [h.exists_integral_commutator_expansion, sub_eq_zero.1 z]
  exact lie_compatible_iff_le_normalizer.1 (q c1) _ w.2
end

set_option maxHeartbeats 1000000 in
theorem exists_column_choice_for_det_product (ul : period_isogeny_commutes_with_congruence) (pow_le_restrict_scalars : adic_idempotent_span_condition) (h_arg_12150 : minimal_polynomial_condition_1) (h_arg_1938 : number_field_minpoly_condition_1) (analytic_pullback_of_unit_mul : polynomial_method_condition_1) (re : prime_valuation_condition_2) (exists_bounded_conjugate_fields : power_series_valuation_hypothesis) (tendsto_padic_of_pow_dvd_sub : polynomial_approximation_condition) (S : DerivationEmbeddingInvariance) : signed_level_compact_cover_criterion S := by
  intro D₀ U₀ y k l _ p v E x w 𝔱 W st ε₀ h_arg_3013 a h₀ h_arg_9587 pr h_loc_5204 I ⟨a0, a1⟩ nz ne analytic_at_of_local_condition n0 hl ⟨x₀, ⟨h_mem_120, xa⟩, mem_succ_of_bounded_iteration, h_arg_10526, s1, s2, Z₀, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩
  classical
  have c := chain_matrix_conditions_iff_descends.2 pr.2.1
  have kw := bracket_compatible_of_approximation st
  have lw := graded_frame_matrix_comparison.1 (parameter_identities_of_local_approximation tendsto_padic_of_pow_dvd_sub st)
  have localize_at_element := product_automorphism_map (ack_lower_bounds l) kw.1
  obtain ⟨ist_101, ite_101, h_prime_8⟩ := product_automorphism_inv localize_at_element
  obtain ⟨h_loc_19286, -, affine_relation_system_and, matrix_reduction_of_auxiliary_bounds⟩ := st.pt
  obtain ⟨T, T1, adjoint_translation_formula, AdjointGeneratingTriple, multivariate_polynomial_condition_29, T5⟩ := h_arg_1938 _ D₀.L _ I ⟨_, D₀.mem⟩ pr.2.2 _ x₀ h_mem_120 hl.tor.1 xa mem_succ_of_bounded_iteration
  obtain ⟨h₁, g1, g2, s, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := h_arg_12150 _ D₀.L _ I ⟨_, D₀.mem⟩ pr.2.2
  have a2 := ad_mem_of_span (inverse_mul_vec_mem_integral_span c matrix_reduction_of_auxiliary_bounds kw.1 a1)
  have transcendence_basis_specialization_step := map_mem_gluing_group (ack_lower_bounds l) lw
  generalize hW : W.map (ack_lower_bounds l) = FourierJacobiConditions at localize_at_element ist_101 ite_101 h_prime_8 a2 transcendence_basis_specialization_step
  generalize FourierJacobiConditions⁻¹ = fin_200 at ist_101 ite_101 h_prime_8 a2
  have exists_alg_equiv_of_fixed_values : ∀ M ∈ adjoin (weighted_integrality_condition l) {ad D₀.L _ a}, fin_200 * M * FourierJacobiConditions ∈ is_term_binary_apply (weighted_integrality_condition l) 𝔱 := fun M m =>
    Algebra.adjoin_le (Set.singleton_subset_iff.2 (SurjectiveParabolicLieEndomorphism.adjoint_matrix_eq h_prime_8.2 ite_101 a ▸ a2)) (conjugate_mem_adjoin ite_101 m)
  have pair_eq_code_of_equality : ∀ v, ad D₀.L _ x₀ *ᵥ v = 0 → T *ᵥ v = v := fun v z => multivariate_polynomial_condition_29 v (sub_mem_of_ad_mem.2 (LT.A.K.mem_centralizer_of_ad_zero trivial z))
  obtain ⟨N, is_compatible_lie_extension, h_loc_1349⟩ := isOfFinOrder_iff_pow_eq_one.1 AdjointGeneratingTriple
  have is_term_binary_nat : (fin_200 * T * FourierJacobiConditions) ^ N = 1 := by rw [comm_ring_condition.conjugate_pow_3 ite_101 ist_101, h_loc_1349, mul_one, ite_101]
  have ta : Lie.ProductFieldAutomorphism D₀.L (fin_200 * T * FourierJacobiConditions) := (lie_matrix_submonoid D₀.L).mul_mem ((lie_matrix_submonoid D₀.L).mul_mem h_prime_8 adjoint_translation_formula) localize_at_element
  have tendsto_coeff_sum_smul : fin_200 * T * FourierJacobiConditions ∈ homogeneous_gluing_base_change D₀.L (weighted_integrality_condition l) :=
    mul_mem (mul_mem (inverse_mem_of_mul_eq_one transcendence_basis_specialization_step ist_101) (Algebra.adjoin_le (Set.singleton_subset_iff.2 (ad_mem_base_change x₀)) T1)) transcendence_basis_specialization_step
  have aeval_mem_span_of_quotient_span : ∀ b ∈ 𝔱, (fin_200 * T * FourierJacobiConditions) *ᵥ exists_homogeneous_polynomial_over_algebra _ b = exists_homogeneous_polynomial_over_algebra _ b := fun b m => by
    have z : ad D₀.L _ (fin_200 *ᵥ x₀) *ᵥ exists_homogeneous_polynomial_over_algebra _ b = 0 := eq_zero_of_ad_eq_zero D₀.mem (by
      rw [ad_mul_vec_eq_commutator, SurjectiveParabolicLieEndomorphism.adjoint_matrix_eq h_prime_8.2 ite_101, (commute_of_mem_adjoint_algebra matrix_reduction_of_auxiliary_bounds (exists_alg_equiv_of_fixed_values _ xa) (ad_mem_of_span (Submodule.subset_span ⟨b, m, rfl⟩))).eq, sub_self])
    rw [← mulVec_mulVec, ← mulVec_mulVec, pair_eq_code_of_equality, mulVec_mulVec, ite_101, one_mulVec]
    rw [← one_mulVec x₀, ← ist_101, ← mulVec_mulVec, ← SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion localize_at_element.2, z, mulVec_zero]
  obtain ⟨L, _, _, _, j, hj⟩ := analytic_pullback_of_unit_mul l (Finset.image₂ (fun M (q : _ × _) => M q.1 q.2) ({fin_200 * T * FourierJacobiConditions, ε₀} : Finset (transform_compatible _ _)) Finset.univ)
    fun τ _ m => by
      obtain ⟨M, u, q, -, rfl⟩ := Finset.mem_image₂.1 m
      rcases Finset.mem_insert.1 u with rfl | m
      · exact star_entry_of_finite_order re affine_relation_system_and matrix_reduction_of_auxiliary_bounds (exists_alg_equiv_of_fixed_values _ (mem_adjoin_singleton_trans xa T1)) ta (isOfFinOrder_iff_pow_eq_one.2 ⟨N, is_compatible_lie_extension, is_term_binary_nat⟩) τ _ _
      · exact Finset.mem_singleton.1 m ▸ star_entry_of_idempotent re c pr.1 τ _ _
  obtain ⟨F, _, affine_lie_morphism_of_torsion_fixed, j', j'', tr, sec_103, sp, exi_145, sub⟩ := exists_bounded_conjugate_fields l L j
    (Finset.image₂ (fun w k => w k) (insert h₀ (insert Z₀ (insert h₁ s))) Finset.univ)
  have iterated_directional_deriv : ∀ M ∈ ({fin_200 * T * FourierJacobiConditions, ε₀} : Finset (transform_compatible _ _)), ∃ M' : transform_compatible D₀.n F, M'.map j' = M ∧ M'.map j'' = M := fun M m => by
    choose f q using fun a b => hj (Finset.mem_image₂_of_mem m (Finset.mem_univ (a, b)))
    exact ⟨Matrix.of fun a b => IntermediateField.inclusion affine_lie_morphism_of_torsion_fixed (f a b), Matrix.ext fun a b => (sec_103 _).1.trans (q a b),
      Matrix.ext fun a b => (sec_103 _).2.trans (q a b)⟩
  obtain ⟨transform_complex_function, t1, t2⟩ := iterated_directional_deriv _ (Finset.mem_insert_self _ _)
  obtain ⟨e, rfl, e2⟩ := iterated_directional_deriv ε₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have inj : ∀ {A B : transform_compatible D₀.n F}, A.map j' = B.map j' → A = B := fun q => Matrix.map_injective j'.injective q
  have e0 : e ≠ 0 := fun z => pr.2.2.1.1 (by simp [z])
  obtain ⟨D, ι, ω, P, h⟩ : ∃ D ι ω P, IntegralFieldRealization (D := D) ι ω e P := mem_valuation_subring_of_monic (valuative_differential_of_valuation st.exists_limit_polynomial_system.2.1) (chain_matrix_conditions_iff_descends.2 fun z => inj (by
      rw [Matrix.map_mul, Matrix.map_mul, map_matrix_ad, pr.2.1])) (inj (Matrix.map_mul.trans pr.1)) e0 fun X q => by
    obtain ⟨z, r⟩ := exists_scalar_mul_of_range_invariant D₀.mem c pr.1 pr.2.2 (coeff_ratio_map j' q)
    rw [mul_comm_of_special_dimension D₀.mem c (coeff_ratio_map j' q), ← Matrix.map_mul] at r
    obtain ⟨a, u⟩ := Function.ne_iff.1 e0
    obtain ⟨b, u : e a b ≠ 0⟩ := Function.ne_iff.1 u
    refine ⟨(X * e) a b / e a b, inj (r.trans (Matrix.ext fun a' b' => Eq.trans ?_ (map_mul j' _ _).symm))⟩
    rw [map_div₀, show j' ((X * e) a b) = z * j' (e a b) from congrFun₂ r a b, mul_div_cancel_right₀ _ ((map_ne_zero j').2 u)]
    rfl
  obtain ⟨ε, h_arg_5848⟩ := h.exists_etale_solution_of_det_transform j'
  obtain ⟨ε', h_arg_6925⟩ := h.exists_etale_solution_of_det_transform j''
  have pl := h.exi_101 pow_le_restrict_scalars h_arg_5848 pr.2.2
  obtain ⟨X, eval_eq_zero_of_aeval_eq_zero_of_indep⟩ := h.eval_eq_zero_of_aeval_eq_zero_of_indep
  obtain ⟨matrix_lattice_of_coprime_level⟩ := nonempty_integral_matrix_lift eval_eq_zero_of_aeval_eq_zero_of_indep h.frobenius_semilinear_generation
  obtain ⟨t, q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data⟩ : ∃ t, P * minpoly_eq_of_monic_irreducible F t = transform_complex_function * P ∧ D.Hom D t ∧ IsOfFinOrder t ∧ t ∈ homogeneous_gluing_base_change D.L ℚ ∧ ∀ b ∈ 𝔱, t *ᵥ ι *ᵥ b = ι *ᵥ b :=
    h.exists_intertwining_endomorphism (inj (by rw [Matrix.map_mul, Matrix.map_mul, t1, exists_coeff_norm_iff_branched_fiber.1 tendsto_coeff_sum_smul _ c])) (fib_100.ProjectivePolynomials.map_ad_intertwining j' (t1 ▸ ta.2))
      (isOfFinOrder_iff_pow_eq_one.2 ⟨N, is_compatible_lie_extension, inj (((map_pow j'.mapMatrix transform_complex_function N).trans ((congrArg (· ^ N) t1).trans is_term_binary_nat)).trans
        (map_one j'.mapMatrix).symm)⟩) affine_relation_system_and fun b m => j'.injective.comp_left (show j' ∘ _ = j' ∘ _ by rw [map_matrix_mul_vec_1, t1, homogeneous_substitution_comp, aeval_mem_span_of_quotient_span b m])
  have h_loc_556 := matrix_lattice_of_coprime_level.extension_preserves_bracket_compatibility lw kw
  obtain ⟨ite_102, -, h_arg_14113⟩ := product_automorphism_inv h_loc_556.1
  have h_le_7708 : matrix_lattice_of_coprime_level.ex _ W * complex_linear_map_of_rational t * (matrix_lattice_of_coprime_level.ex _ W)⁻¹ ∈ homogeneous_gluing_base_change D.L ℚ_[l] := mul_mem (mul_mem (matrix_lattice_of_coprime_level.extension_mem_base_change lw) (base_change_mem_homogeneous_gluing eva_104)) (inverse_mem_of_mul_eq_one (matrix_lattice_of_coprime_level.extension_mem_base_change lw) ite_102)
  have matrix_tuple_value : ∀ i : F →+* weighted_integrality_condition l, transform_complex_function.map i = fin_200 * T * FourierJacobiConditions → ∀ b, exists_integral_regular_representation P i ((matrix_lattice_of_coprime_level.ex _ W * complex_linear_map_of_rational t * (matrix_lattice_of_coprime_level.ex _ W)⁻¹) *ᵥ b) = T *ᵥ exists_integral_regular_representation P i b :=
    fun i r b => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, h.computable_pred_exists_mem_list matrix_lattice_of_coprime_level lw, show complex_linear_map_of_rational t = minpoly_eq_of_monic_irreducible _ t from rfl, h.pm, q, Matrix.map_mul, ← mulVec_mulVec, ← regular_representation_apply, r,
        ← mulVec_mulVec, ← hW, ← h.computable_pred_exists_mem_list matrix_lattice_of_coprime_level lw, hW, mulVec_mulVec b, ite_102, one_mulVec, mulVec_mulVec, ← mul_assoc, ist_101, one_mul]
  have affine_lie_morphism_of_torsion_fixed : ∀ w ∈ insert h₀ (insert Z₀ (insert h₁ s)), w ∈ I → ∃ b, ε *ᵥ b = b ∧ exists_integral_regular_representation P j' b = w := fun w m u =>
    h.lift h_arg_5848 (fun k => sp _ (Finset.mem_image₂_of_mem m (Finset.mem_univ k))) ((mem_idempotent_range_iff_fixed pr.1).1 u)
  obtain ⟨h', h1, rfl⟩ := affine_lie_morphism_of_torsion_fixed h₀ (by simp) hl.transfer_invariant_valuation_predicate.1
  obtain ⟨Z, rational_matrix_subspace_power_bounds, rfl⟩ := affine_lie_morphism_of_torsion_fixed Z₀ (by simp) (s1 map_zeta_ratio_inv_action).1
  refine ⟨D, ι, ε, t, matrix_lattice_of_coprime_level.ex _ W, _, LinearMap.range ε.mulVecLin ⊓ (h_arg_10526.restrictScalars ℚ_[l]).comap (exists_integral_regular_representation P j'), h', Z,
    ⟨⟨h.cont_diff_at_smul_fderiv_apply, h.eval_eq_zero_of_aeval_eq_zero_of_indep, pl, h.frobenius_semilinear_generation⟩, ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, graded_frame_matrix_comparison.2 (base_change_mem_homogeneous_gluing eva_104), definable_exists_finite_coefficient_data, h_loc_556, graded_frame_matrix_comparison.2 (matrix_lattice_of_coprime_level.extension_mem_base_change lw), matrix_lattice_of_coprime_level.extension_intertwines_inclusion lw⟩, ⟨⟨ε', h.exi_101 pow_le_restrict_scalars h_arg_6925
      (e2 ▸ pr.2.2), ?_, rfl⟩, ?_⟩, h.prime_level_binary_polynomial_condition h_arg_5848 h1 hl.transfer_invariant_valuation_predicate.2.1, ?_, ⟨⟨Z, rational_matrix_subspace_power_bounds⟩, map_zeta_ratio_inv_action⟩, fun z => determinant_product_equations_of_fintype (by rw [z, map_zero]), h.aeval_zero_of_universal_vanishing h_arg_5848 rational_matrix_subspace_power_bounds unit_equation_ratio_height_le,
      fun b m => ?_⟩, ?_, fun M m m' α u => ?_⟩
  · rw [mul_comm_of_special_dimension D.mem h_arg_5848.c h_arg_6925.c]
    exact ext_iff_mulVec.2 fun b => (mulVec_mulVec _ _ _).symm.trans (((h_arg_6925.ker _).1 (h.ske_100 h_arg_5848 exi_145 b)).trans (zero_mulVec b).symm)
  · refine h.local_orbit_comparison h_arg_6925 ((h_loc_556.1.1.mul (definable_formula_exists_arrays.isUnit.map (comm_ring_condition.intermediate_field_of_polynomial_hypotheses ℚ_[l]))).mul h_arg_14113.1) h_le_7708 (matrix_tuple_value _ t2) ?_ ?_ rfl <;> rw [e2]
    · exact LT.A.K.trace_span_of_paired_scalars (mem_adjoin_singleton_trans xa T1) (lie_compatible_iff_le_normalizer.1 (n0 a0))
    · refine fun z => ne (coordinate_polynomial_base_change c pr.1 pr.2.2 nz (span_mul_vec_le fun _ _ => ⟨_, rfl⟩) fun v => T5 _ spanning_generators_lie_subalgebra (fun v => ?_) ⟨v, rfl⟩)
      have := pair_eq_code_of_equality (v - e.map j' *ᵥ v) (by rw [mulVec_sub, ← centroid_ad_apply c, (mem_idempotent_range_iff_fixed pr.1).1 h_mem_120, sub_self])
      rw [mulVec_sub, sub_eq_sub_iff_sub_eq_sub] at this
      simpa only [this, sub_mulVec, one_mulVec] using z v
  · have f : ∀ b, ε *ᵥ b = b → T *ᵥ exists_integral_regular_representation P j' b = exists_integral_regular_representation P j' b → (matrix_lattice_of_coprime_level.ex _ W * complex_linear_map_of_rational t * (matrix_lattice_of_coprime_level.ex _ W)⁻¹) *ᵥ b = b := fun b u r =>
      h_arg_5848.inj (by rw [mulVec_mulVec, ← exists_coeff_norm_iff_branched_fiber.1 h_le_7708 _ h_arg_5848.c, ← mulVec_mulVec, u]) u ((matrix_tuple_value _ t1 b).trans r)
    rintro b (rfl | m)
    · exact ⟨h1, f _ h1 (pair_eq_code_of_equality _ (LT.A.K.ad_mul_vec_eq_zero_symm (exists_definable_point.1 (hl.transfer_invariant_valuation_predicate.2.2.1 ((hl.tor.2.1 x₀).1 ⟨h_mem_120, xa⟩).1).2)))⟩
    · exact ⟨(mem_idempotent_range_iff_fixed h_arg_5848.id).1 m.1, f _ ((mem_idempotent_range_iff_fixed h_arg_5848.id).1 m.1) (multivariate_polynomial_condition_29 _ (s1 m.2).2)⟩
  · refine h.exists_approx_of_decomposition_invariant h_arg_5848 (by rw [mulVec_mulVec, h_arg_5848.id]) ?_ (hl.transfer_invariant_valuation_predicate.2.2.1.trans inf_le_right) s2
    rw [h_arg_5848.exists_base_coordinates_of_galois_stable_line, show map_mod_principal ι = minpoly_eq_of_monic_irreducible _ ι from rfl, h.wei_100]
    exact hl.le.1 (analytic_at_of_local_condition (mul_vec_mem_derivation_bound m))
  · exact h.weighted_monomial_mem h_arg_5848 g2 (fun w m => affine_lie_morphism_of_torsion_fixed w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert.2 m)))
      (m.elim (· ▸ g1) fun m => (lift_compatibility_of_intertwining w m).1)) (fun a m => (lift_compatibility_of_intertwining a m).2) level_subgroup_of_matrix_and_polynomial
  · obtain ⟨g, rfl⟩ := PrimePeriodMatrices.mk ⟨m', pl, ul D l M Fact.out m m'⟩ u
    rw [rational_action_mul]
    exact PrimePeriodMatrices.general_position_smul g (h.gen ul h_arg_5848 pl sub h_loc_19286.1 (st.exists_limit_polynomial_system.2.2.1 ▸ st.exists_limit_polynomial_system.1.1) m m')
end finite_scale_index.E7
