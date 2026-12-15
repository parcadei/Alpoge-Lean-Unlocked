import P.FieldRangeLeOfRatiosGenerate_M97992
import P.TransferInvariantValuationPredicate_M89956
import P.ExistsComputablePhaseBound_M54387
import P.OrbitApproximationEvenScale_M25006
import P.EventuallyRingHomAnd_M32962
import P.EventuallyRingHomAnd_M91470
import P.IsIntegralOfPrimeLocalTests_M00264

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.matrix_height_and_paired_bounds
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv uniform_polynomial_criterion pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials arithmetic_function_family_of_intertwining filtered_action_condition ContainsSpecialLinear_1 admissible_real_coordinates)
open fib_100 (conjugate_period_lattice_refl conjugate_period_lattice_of_dvd_1)
open RankedValueSpace.K (weighted_pullback_self_iff mul_inv_eq_one_of_weighted_pullback inv_mul_of_weighted_pullback exists_left_inverse_pullback weighted_pullback_comp weighted_pullback_self mem_congruence_image_iff generated_le_of_subset)
variable {D : IsHypersurfacePresentation} {d M N p j r : ℕ} {α β : transform_compatible D.n ℚ} {γ : matrix_transformation_group D.n} {v : PadicComplexValuation p}
  {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {C : D.LevelIndexedCoordinateFamily} {g η : T.G} {A : Subgroup T.G}
theorem valuation_of_self_adjoint_projection {ℱ : ℕ → ℕ} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (partial_derivative_relations : PolynomialMethods.M.repeated_block_matrix ℱ) {c : complex_coordinate_condition D.n ℝ} {𝔱 : RootCorootAxioms D.n} {R} (z₀ : PolynomialMethods.M.TorsionUniformization_1 D c 𝔱 R) :
    PolynomialMethods.M.subgroup_coefficient_ring (ℱ (ℱ R)) fun _ v => ∀ δ, SelfAdjointLieProjection v c 𝔱 δ → valuation_subring_transform_condition v.V δ ∧ valuation_subring_transform_condition v.V δ⁻¹ := by
  obtain ⟨e, cont_diff_at_smul_fderiv_apply, he⟩ := partial_derivative_relations D c 𝔱 R z₀
  have al := fun i j => PolynomialMethods.M.dependent_range_iff_algebraic (cont_diff_at_smul_fderiv_apply i j)
  have b := z₀.2.1
  have := pol_113.exi_103 z₀.1.1
  let E : transform_compatible D.n Alg_100 := of fun i j => ⟨e i j, mem_algebraicClosure_iff.2 (al i j)⟩
  have d0 : E.det ≠ 0 := fun z => ((isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := of e)).1
    e.linearIndependent)).ne_zero (((algebraMap Alg_100 ℂ).map_det E).symm.trans (by rw [z, map_zero]))
  have F : E⁻¹.map (algebraMap Alg_100 ℂ) * of e = 1 := (Matrix.map_mul (f := algebraMap Alg_100 ℂ) (L := E⁻¹) (M := E)).symm.trans (by
    rw [nonsing_inv_mul _ d0.isUnit]; exact Matrix.map_one _ (map_zero _) (map_one _))
  have hc : Complex.I • block_mem_lie_algebra_iff c ∈ exists_uniform_bound_of_small_sq_integral 𝔱 := Submodule.smul_mem _ _
    (L.mem_cell_iff_scaled_bounds.2 fun φ => L.mem_real_span_of_rational_duals.1 b.1.2.2 (φ ∘ₗ Complex.ofRealHom.toAddMonoidHom.toRatLinearMap))
  choose μ hμ using fun k => (he k).1 _ hc
  refine PolynomialMethods.M.valuation_prime_mono (PolynomialMethods.M.valuation_property_and (PolynomialMethods.M.eventual_valuation_forall_1 fun q : _ × _ => PolynomialMethods.M.algebraic_eventually_mem_valuation_ring (cont_diff_at_smul_fderiv_apply q.1 q.2))
    (PolynomialMethods.M.eventual_valuation_forall_1 fun q : _ × _ => PolynomialMethods.M.algebraic_eventually_mem_valuation_ring (c := (E⁻¹ q.1 q.2).1) (pol_113.inst_matrix_inverse_regularity (E := of e) cont_diff_at_smul_fderiv_apply F
      ((Fintype.card_fin _).trans_le (z₀.1.2.1.1.trans (pol_113.m768693 R))) (by omega) q.1 q.2))) fun p V _ lt ⟨v1, v2⟩ _ δ ⟨⟨i, hk⟩, fx, _, ty⟩ => ?_
  choose l hl using fun k => (he k).2 (exists_ring_realization_of_stabilizer δ) (parabolic_lie_automorphism_transform hk.2.1.1) ((Submodule.span_le (p := LinearMap.eqLocus (exists_ring_realization_of_stabilizer δ).mulVecLin .id)).2 (by
    rintro _ ⟨x, u, rfl⟩; exact (coordinate_lift_mul_vec δ x).symm.trans (by rw [fx x u]; rfl)))
  have u : ∀ k, μ k = 0 → V.valuation (l k) = 1 := fun k z => by
    simpa using ty (e k) 0 (l k) (e.ne_zero k) (by rw [hμ, z, Int.cast_zero]) (hl k)
  have key : ∀ β : transform_compatible D.n ℚ, (∀ k, μ k = 0 → ∃ l ∈ V, exists_ring_realization_of_stabilizer β *ᵥ e k = l • e k) → valuation_subring_transform_condition V β := fun β h x summand_witt_lift dot_product_ad_eq i => by
    obtain ⟨a, measure_estimate_of_continuous_graph, rfl⟩ : ∃ a : complex_coordinate_condition D.n ℂ, (∀ k, a k ∈ V) ∧ x = ∑ k, a k • e k := ⟨x ᵥ* E⁻¹.map (algebraMap Alg_100 ℂ),
      fun k => V.toSubring.sum_mem (t := .univ) fun t _ => V.mul_mem _ _ (summand_witt_lift t) (v2 (t, k)), (vecMul_one x).symm.trans (by
        rw [← F, ← vecMul_vecMul, vecMul_eq_sum]; rfl)⟩
    have z : ad D.L ℂ (Complex.I • block_mem_lie_algebra_iff c) *ᵥ ∑ k, a k • e k = 0 := by
      rw [L.ad_smul_of_comm_ring, smul_mulVec]; exact (congrArg _ (dot_product_ad_eq c b.1.1)).trans (smul_zero _)
    simp only [mulVec_sum, mulVec_smul, hμ, smul_smul] at z
    rw [mulVec_sum, Finset.sum_apply]
    refine sum_mem fun k _ => ?_
    obtain z | z := mul_eq_zero.1 (Fintype.linearIndependent_iff.1 e.linearIndependent _ z k)
    · simp [z]
    · obtain ⟨l, lv, w⟩ := h k z
      rw [mulVec_smul, w]; exact mul_mem (measure_estimate_of_continuous_graph k) (mul_mem lv (v1 (k, i)))
  refine ⟨key _ fun k z => ⟨_, (V.valuation_le_one_iff _).1 (u k z).le, hl k⟩, key _ fun k z =>
    ⟨(l k)⁻¹, (V.valuation_le_one_iff _).1 (by rw [map_inv₀, u k z, inv_one]), ?_⟩⟩
  rw [eq_inv_smul_iff₀ (fun w => by simpa [w] using u k z), ← mulVec_smul, ← hl, stabilizer_matrix_inverse_action (inv_mul_of_weighted_pullback hk)]
theorem valuation_condition_succ {ℱ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (exists_common_period_mod_ideal : polynomial_support_condition_6) (partial_derivative_relations : PolynomialMethods.M.repeated_block_matrix ℱ) : PolynomialMethods.M.kernel_vector_polynomial_valuation_condition (PolynomialMethods.mem_succ_of_bounded_iteration ℱ) S := fun D C M T o m R z₀ => by
  obtain ⟨M0, lie_word_functional_list, is, _, _⟩ := z₀.padic_complex_valuation_partial_deriv
  have := pol_113.exi_103 z₀.sd.1
  refine ⟨fun r N U => ?_, PolynomialMethods.M.valuation_prime_mono (PolynomialMethods.M.eventually_mem_of_pos pol_113 R D.n M0) fun p V hp _ al lt N j c => ⟨exists_simple_lie_algebra_realization o (valuation_level_subgroup ⟨V, lt⟩ D (M * N) j), fun _ => Iff.rfl,
    product_realization_bound is M0 hp c, ?_, fun d η A' cd h l g a => local_parameter_lie_realization hp.ne_zero h cd ((l g).1 a)⟩, fun c 𝔱 b =>
      PolynomialMethods.M.valuation_prime_mono (PolynomialMethods.M.valuation_property_and (valuation_of_self_adjoint_projection pol_113 partial_derivative_relations b) (PolynomialMethods.M.eventually_coprime_primes M0)) fun p V hp _ ⟨coordinate_evaluation_condition, scaled_observable_family⟩ lt N j A δ cN l ty g hg fx => ?_⟩
  · obtain ⟨Δ, a⟩ := transfer_invariant_valuation_predicate o (bounded_hypersurface_transform D r N) bounded_hypersurface_transform_one (fun _ _ => bounded_transform_mul) fun _ => bounded_transform_inv
    refine (transfer_invariant_valuation_predicate o (bounded_root_transform r N U) ⟨bounded_hypersurface_transform_one, by simp, by simp⟩ (fun α β h k => ⟨bounded_transform_mul h.1 k.1, fun x u => ?_, fun x u => ?_⟩)
      fun α h => ⟨bounded_transform_inv h.1, fun x u => ?_, fun x u => ?_⟩).elim fun Δ' b => ⟨Δ, Δ', a, b⟩
    · rw [← mulVec_mulVec]; exact h.2.1 _ (k.2.1 x u)
    · rw [← mulVec_mulVec, k.2.2 x u, h.2.2 x u]
    · obtain ⟨_, k⟩ := h.1.1
      obtain ⟨z, e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (α.mulVecLin.restrict h.2.1) from fun a b e =>
        Subtype.ext ((inverse_mul_vec_cancel_1 k _).symm.trans ((congrArg (α⁻¹ *ᵥ ·.1) e).trans (inverse_mul_vec_cancel_1 k _)))) ⟨x, u⟩
      rw [← show α *ᵥ z.1 = x from congrArg Subtype.val e, inverse_mul_vec_cancel_1 k]; exact z.2
    · exact (congrArg _ (h.2.2 x u).symm).trans (inverse_mul_vec_cancel_1 h.1.1.choose_spec x)
  · rintro rfl theta_conjugation_inverse_matrix exists_monic_division_degree_bound
    have l := product_realization_bound (v := ⟨V, lt⟩) (j := 0) is M0 hp c
    have := l.2.2
    have := Fact.mk hp
    have : Finite (m.Γ ⧸ (exists_simple_lie_algebra_realization o (valuation_level_subgroup ⟨V, lt⟩ D (M * N) 0)).subgroupOf m.Γ) := Nat.finite_of_card_ne_zero (m.op.2 _ l.1)
    obtain ⟨s, h_loc_1047⟩ := exists_prime_orderOf_dvd_card' (G := m.Γ ⧸ (exists_simple_lie_algebra_realization o (valuation_level_subgroup ⟨V, lt⟩ D (M * N) 0)).subgroupOf m.Γ) p exists_monic_division_degree_bound
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective s
    obtain ⟨γ, u, f⟩ := (recursive_weight_bound is).1 g.2
    obtain ⟨e, e1, e2⟩ := valuation_pow_degree_le_of_total_degree_le hp (dependent_mul al theta_conjugation_inverse_matrix) (A := γ.1) (B := γ⁻¹.1) (γ.mul_inv ▸ conjugate_period_lattice_refl)
    exact e1 (h_loc_1047 ▸ orderOf_dvd_of_pow_eq_one ((QuotientGroup.eq_one_iff (g ^ e)).2 ⟨γ ^ e,
      valuation_polynomial_estimate_of_field_hypotheses (determinant_fiber_bound_1 (pow_mem u e) (by rwa [pow_zero, mul_one])), (map_pow o.mat g.1 e).trans (by rw [f, map_pow])⟩))
  obtain rfl : A = exists_simple_lie_algebra_realization o (valuation_level_subgroup ⟨V, lt⟩ D (M * N) j) := Subgroup.ext l
  have legendre_parameter := product_realization_bound (v := ⟨V, lt⟩) (j := j) is M0 hp cN
  obtain ⟨γ, hγ, e⟩ := (recursive_weight_bound is).1 hg
  obtain ⟨i, hk⟩ := ty.1
  obtain ⟨d, hd⟩ := (o.inj.2 (o.mat (δ * g * δ⁻¹))).1 ⟨_, rfl⟩
  obtain ⟨κ, hκ, w⟩ := exists_common_period_mod_ideal D d _ (arithmetic_function_family_of_intertwining ⟨V, lt⟩ D (M * N) j) hd (fun _ a => generated_le_of_subset (lie_word_functional_list.mul_right N) a.1) (fun a k => by
    rw [map_mul, map_mul, inv_mem_atlas_of_nonzero_value, e, ← mulVec_mulVec, ← mulVec_mulVec, fix_of_centralizes_domain C (generated_le_of_subset lie_word_functional_list hγ)
      (admissible_iff_centralizes_all.1 (coordinate_lift_mul_vec _ a ▸ stabilizer_preserves_admissible (exists_left_inverse_pullback hk) (admissible_iff_centralizes_all.2 k))), mulVec_mulVec, mul_inv_eq_one_of_weighted_pullback hk, one_mulVec]) fun y hy => by
    obtain ⟨x, rfl⟩ := o.im.1.ge hy
    obtain ⟨a, ⟨κ, u, w⟩, z⟩ := coefficient_property_of_finite_expansion legendre_parameter.1 legendre_parameter.2.1 fx x
    exact ⟨κ, u, by rw [← o.eqv, z, projection_smul_eq_action w]⟩
  replace w : int_matrix_to_rat γ.1 = (o.mat δ)⁻¹ * int_matrix_to_rat κ.1 * o.mat δ := e.symm.trans (by
    rw [← show o.mat _ = int_matrix_to_rat κ.1 from w, ← inv_mem_atlas_of_nonzero_value, ← map_mul, ← map_mul]; congr 1; group)
  refine ⟨γ, ⟨determinant_fiber_bound_1 hγ fun a b => ?_, (show pairing_condition_of_abs_det_le γ.1 = _ from w) ▸
    conjugation_by_power hp.ne_zero hk (coordinate_evaluation_condition lt _ ty).1 (coordinate_evaluation_condition lt _ ty).2 (weighted_pullback_of_level_mem hκ.1) hκ.2⟩, e⟩
  obtain ⟨Z, z⟩ := cartier_of_prime_power_pullback hk
  obtain ⟨Z', z'⟩ := cartier_of_prime_power_pullback (exists_left_inverse_pullback hk)
  have k : (p ^ i * p ^ i) • (γ.1 - 1) = Z' * (κ.1 - 1) * Z := RankedValueSpace.K.representation_ext (show int_matrix_to_rat _ = int_matrix_to_rat _ by
    rw [map_nsmul, map_mul, map_mul, map_sub, map_sub, map_one, w, z, z', smul_mul_assoc, smul_mul_smul_comm, mul_sub, sub_mul, mul_one,
      inv_mul_of_weighted_pullback hk, ← Nat.cast_mul, Nat.cast_smul_eq_nsmul])
  refine (Nat.isCoprime_iff_coprime.2 ((scaled_observable_family.mul_left cN).pow_right (i + i))).dvd_of_dvd_mul_left ?_
  rw [pow_add, ← nsmul_eq_mul, ← Matrix.smul_apply, k]
  simp only [mul_apply]
  exact Finset.dvd_sum fun s _ => (Finset.dvd_sum fun t _ => (exists_entry_sub_one_eq_mul hκ.1 t s).mul_left _).mul_right _
theorem polynomial_valuation_of_graded_generators {ℱ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (ta : admissible_weight.valuative_polynomial_condition) (h2 : admissible_weight.valuation_condition_1) (ideal_condition_of_analytic_extension : differential_height_valuation_condition) (valuation_criterion_of_auxiliary_hypotheses : PolynomialMethods.M.unit_valuation_locus_realization ℱ S) (eta_100 : PolynomialMethods.M.kernel_vector_polynomial_valuation_condition ℱ S) : PolynomialMethods.M.mv_polynomial_valuation_criterion (PolynomialMethods.mem_succ_of_bounded_iteration ℱ) S := fun D C M T o m R z₀ => by
  obtain ⟨M0, lie_word_functional_list, is, _, _⟩ := z₀.padic_complex_valuation_partial_deriv
  have := pol_113.exi_103 z₀.sd.1
  refine PolynomialMethods.M.valuation_prime_mono (PolynomialMethods.M.valuation_property_and (valuation_criterion_of_auxiliary_hypotheses D C M T o m R z₀).2 (eta_100 D C M T o m R z₀).2.1) fun p V _ _ ⟨exists_integral_commutator_expansion, eta_100⟩ lt compatible_lift_of_unit_eval d cd al η h η' hη => ?_
  obtain ⟨G, pt, -⟩ := exists_integral_commutator_expansion lt
  obtain ⟨k, hk⟩ : ∃ k, WeightedPullbackData D D (d ^ k) (o.mat η') := by
    obtain ⟨Δ, hΔ⟩ := transfer_invariant_valuation_predicate o (fun α => ∃ k, WeightedPullbackData D D (d ^ k) α) ⟨0, weighted_pullback_self (pow_pos h.1 0)⟩
      (fun _ _ ⟨a, u⟩ ⟨b, w⟩ => ⟨a + b, pow_add d a b ▸ weighted_pullback_comp u w⟩) fun _ => .imp fun _ => exists_left_inverse_pullback
    exact (hΔ _).1 (Subgroup.zpowers_le.2 ((hΔ η).2 ⟨1, (pow_one d).symm ▸ h⟩) hη)
  have arithmetic_analytic_parametrization_base_change := cd.pow_left k
  obtain ⟨A₀, -, l₀, -, h_arg_10742⟩ := eta_100 lt 1 0 (Nat.coprime_one_left p)
  obtain ⟨A, iA, l, reindex_sigma_of_admissible, -⟩ := eta_100 lt _ 0 (arithmetic_analytic_parametrization_base_change.pow_left 2)
  have exists_unique_adic_variable_lift := al.elim (fun a => ta T m V p G A l (reindex_sigma_of_admissible rfl (is_dependent_over_set_pow (is_dependent_over_set_pow a k) 2))) fun a => a _ A (arithmetic_analytic_parametrization_base_change.pow_left 2) iA
  have c₁ : ∀ a ∈ A, η' * a * η'⁻¹ ∈ m.Γ := fun a u => l₀.2.1 (h_arg_10742 _ η' A arithmetic_analytic_parametrization_base_change hk (by rwa [mul_one]) u)
  have c₂ : ∀ a ∈ A, η'⁻¹ * a * η' ∈ m.Γ := fun a u => by
    simpa using l₀.2.1 (h_arg_10742 _ η'⁻¹ A arithmetic_analytic_parametrization_base_change (inv_mem_atlas_of_nonzero_value o.mat η' ▸ exists_left_inverse_pullback hk) (by rwa [mul_one]) u)
  have iso := h2 T m m V p η' A A o.can.1 G G l.2.1 l.2.1 exists_unique_adic_variable_lift exists_unique_adic_variable_lift c₁ c₂ fun x => by
    rw [← pt, ← pt]
    refine ⟨fun a => o.eqv η' x ▸ compatible_lift_of_unit_eval _ _ _ hk a, fun a => ?_⟩
    have := compatible_lift_of_unit_eval _ _ _ (exists_left_inverse_pullback hk) a
    rwa [← inv_mem_atlas_of_nonzero_value, ← o.eqv, inv_smul_smul] at this
  refine ⟨iso, fun y I τ c i => (ideal_condition_of_analytic_extension T m V p G A l.1 l.2.1 exists_unique_adic_variable_lift).1 y I τ c _ (Subring.subset_closure ⟨fun a u => ?_, sum_smul_div_pow_mem
    ((iso.1 _).2 (Subring.subset_closure ⟨fun g a => mem_subgroup_space_of_mem_top m i g (bot_le (a := m.Γ) a),
      isIntegral_algebraMap (x := (⟨_, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩ : m.A V ⊤))⟩))⟩)⟩
  rw [← rho_mul_apply, show a * η' = η' * (η'⁻¹ * a * η') by group, rho_mul_apply, mem_subgroup_space_of_mem_top m i _ (c₂ a u)]
end finite_scale_index.ValuationLinearAlgebra.matrix_height_and_paired_bounds
namespace finite_scale_index.ValuationLinearAlgebra.MatrixPolynomial_1
open Matrix MvPowerSeries finite_scale_index.valuation_polynomial_data_1 finite_scale_index.IntegralValuations
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv root_coroot_compatibility ContainsSpecialLinear_1 pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials filtered_action_condition admissible_real_coordinates ScaledLaurentMonomialData has_normalized_inverse_data PeriodIsogenyData point_set_condition bounded_root_coordinate_condition)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {p j j' : ℕ} {A Δ : Subgroup T.G} {x : T.X} {v : PadicComplexValuation p} {y : complex_coordinate_condition D.n ℝ}
  {f f' : T.R}
theorem analytic_parametrization_of_radius_le {ℱ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (valuation_bound_of_integrality : PolynomialMethods.M.mv_polynomial_valuation_criterion ℱ S) (al : PolynomialMethods.M.even_theta_integrality ℱ S) {M R r} (z₀ : PolynomialMethods.M.Z S R o C M m) (hr : r.Prime) (l : r ≤ R) :
    PolynomialMethods.M.AnalyticParametrization (ℱ R) fun _ v => ∀ Δ, (∀ η ∈ Δ, ∃ j, WeightedPullbackData D D (r ^ j) (o.mat η)) → preserves_product_and_polynomial m v.V Δ := by
  refine PolynomialMethods.M.holds_after_finite_extension_mono (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.analytic_parametrization_of_fin_condition (valuation_bound_of_integrality _ _ _ _ o m R z₀)) (PolynomialMethods.M.eventually_powers_mem_filtration pol_113 R D.n hr.pos z₀.sd.2.1.1 l z₀.sd.1)) (PolynomialMethods.M.analytic_parametrization_of_fin_condition (PolynomialMethods.M.admissible_action al z₀.eq z₀.sd)))
    fun p v hp ⟨⟨a, b⟩, c⟩ Δ k η u => ?_
  obtain ⟨j, k⟩ := k η u
  exact a c _ ((Nat.Prime.coprime_iff_not_dvd hp).2 fun t => (b j).2 p hp t (Dvd.intro _ rfl)).symm (.inl (b j)) η k η
    (Subgroup.mem_zpowers η)
theorem theta_valuation_of_differential_pairing {ℱ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (lv : F.CanonicalHeights_1) (ideal_condition_of_analytic_extension : differential_height_valuation_condition) (integral_finset_condition : intermediate_field_valuation_condition_2) (parabolic_continuation : differential_height_valuation_extension) (partial_derivative_relations : repeated_block_matrix) (al : PolynomialMethods.M.even_theta_integrality ℱ S) (differential_system_pairing : PolynomialMethods.M.analytic_integrality_condition ℱ S) (valuation_criterion_of_auxiliary_hypotheses : PolynomialMethods.M.unit_valuation_locus_realization ℱ S)
    (polynomial_valuation_of_period : PolynomialMethods.M.kernel_vector_polynomial_valuation_condition ℱ S) (valuation_bound_of_integrality : PolynomialMethods.M.mv_polynomial_valuation_criterion ℱ S) (valuation_extension_of_ideal_condition : PolynomialMethods.M.polynomial_valuation_condition_20 ℱ S) (h_arg_10409 : PolynomialMethods.M.local_polynomial_valuation_condition ℱ S) (exists_polynomial_split_frame : PolynomialMethods.M.polynomial_valuation_condition_13 ℱ S) : PolynomialMethods.M.analytic_continuity_criterion (PolynomialMethods.mem_succ_of_bounded_iteration ℱ) S := by
  intro D c 𝔱 R exists_common_pullback_ring n n0 _
  have := pol_113.exi_103 exists_common_pullback_ring.1.1
  have definable_vector_combination := exists_common_pullback_ring.2.1
  have M0 : 0 < 3 * n := by omega
  have lie_word_functional_list := dvd_mul_right 3 n
  obtain ⟨T, o, m, z₀⟩ := differential_system_pairing.exists_ring_maps_with_nilpotent_images (R := (ℱ R)) rfl (PolynomialMethods.M.height_growth_bounds_mono_1 exists_common_pullback_ring.1) ⟨M0, lie_word_functional_list, pol_113.mul R⟩
  have is := z₀.is
  obtain ⟨x, rfl, xs⟩ := (valuation_criterion_of_auxiliary_hypotheses _ _ _ _ o m _ z₀).1 _ (partial_derivative_relations D c 𝔱 definable_vector_combination).1 (PolynomialMethods.M.weight_condition_mono exists_common_pullback_ring.2.2.1)
  have reindex_sum_matrix := xs.exists_intermediate_field_with_indep_generators
  obtain ⟨I, -⟩ := m.scalar_eq_zero_of_tangent_relation x
  refine PolynomialMethods.M.analytic_parametrization_mono (PolynomialMethods.M.analytic_parametrization_and (valuation_extension_of_ideal_condition D _ 𝔱 _ T o m _ exists_common_pullback_ring.up z₀) (h_arg_10409 D _ 𝔱 _ T o m _ exists_common_pullback_ring.up z₀)) fun r _ hr _ ⟨affine_lie_morphism_of_torsion_fixed, den⟩ => ?_
  have := pol_113.exi_103 (show 65536 ≤ r by omega)
  choose W _ _ _ affine_lie_morphism_of_torsion_fixed using fun U : {U | root_coroot_compatibility (o.pr x) 𝔱 U} => affine_lie_morphism_of_torsion_fixed U U.2 x rfl xs.up I
  refine PolynomialMethods.M.holds_after_finite_extension_mono (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.finite_extension_of_finite_family affine_lie_morphism_of_torsion_fixed) (PolynomialMethods.M.analytic_parametrization_and den (analytic_parametrization_of_radius_le pol_113 valuation_bound_of_integrality al z₀.up hr le_rfl))) (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.analytic_parametrization_of_fin_condition (valuation_criterion_of_auxiliary_hypotheses _ _ _ _ o m _ z₀).2)
    (PolynomialMethods.M.analytic_parametrization_of_fin_condition (polynomial_valuation_of_period _ _ _ _ o m _ z₀).2.1)) (PolynomialMethods.M.analytic_parametrization_and (exists_polynomial_split_frame D _ 𝔱 _ T o m _ exists_common_pullback_ring.up z₀) (PolynomialMethods.M.eventually_after_finite_extension xs.field_range_le_of_ratios_generate))))
    fun p v hp ⟨⟨affine_lie_morphism_of_torsion_fixed, den, K⟩, ⟨⟨G, exists_integral_commutator_expansion, op, _, op'⟩, eta_100⟩, exists_unique_adic_variable_lift, base_bound_of_witness⟩ => ?_
  obtain ⟨Δ, -, g, -⟩ := (polynomial_valuation_of_period _ _ _ _ o m _ z₀).1 r (3 * n) ⊤
  have K₀ := K Δ fun η k => ((g η).1 k).1
  replace den := den Δ x g rfl base_bound_of_witness
  have top : ∀ η ∈ Δ, bounded_root_transform r (3 * n) ⊤ (o.mat η) := fun η k => ⟨(g η).1 k, fun _ _ => trivial, fun a h => by
    rw [show a = 0 from L.eq_zero_of_ad_eq_zero D.mem (ext_iff_mulVec.2 fun z => by rw [L.ad_mul_vec_eq_neg_swap, L.mem_matrix_centralizer_iff.1 h z trivial, neg_zero, zero_mulVec]), mulVec_zero]⟩
  have out : ∀ {U} {Q : transform_compatible D.n ℚ → Prop}, (∃ α, bounded_root_transform r (3 * n) U α ∧ Q α) → ∃ j α, WeightedPullbackData D D (r ^ j) α ∧ Eqv r (3 * n) α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧
      (∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a) ∧ Q α := fun ⟨α, ⟨⟨⟨j, a⟩, b⟩, c, d⟩, e⟩ =>
    ⟨j, α, a, b, c, fun z h => d z (L.mem_matrix_centralizer_iff.2 fun x k => by rw [L.ad_mul_vec_eq_neg_swap, h x k, neg_zero]), e⟩
  have two : ∀ U, root_coroot_compatibility (o.pr x) 𝔱 U → ∀ A, Ari_100 m A → m.SplitInvariantFrame v.V A → ∀ O O', subgroup_domain_condition_1 v o m A O → subgroup_domain_condition_1 v o m A O' → (∃ y ∈ D.analytic_sequence_of_auxiliary_hypotheses U (o.pr x), y ∈ O) →
      (∃ y ∈ D.analytic_sequence_of_auxiliary_hypotheses U (o.pr x), y ∈ O') → ∃ α, bounded_root_transform r (3 * n) U α ∧ trdeg_of_independent_coordinate_polynomials α (o.pr x) ∈ O ∧ trdeg_of_independent_coordinate_polynomials α (o.pr x) ∈ O' := by
    rintro U rk A l e O O' h h' ⟨y, w, a⟩ ⟨y', w', a'⟩
    obtain ⟨-, Δ, -, g⟩ := (polynomial_valuation_of_period _ _ _ _ o m _ z₀).1 r (3 * n) U
    have K := K Δ fun η k => ((g η).1 k).1.1
    obtain ⟨z, j, f, b, P, rfl, d, u, k⟩ := exists_finite_valuation_neighborhood exists_integral_commutator_expansion K base_bound_of_witness reindex_sum_matrix h a ((affine_lie_morphism_of_torsion_fixed ⟨U, rk⟩).1 _ w)
    obtain ⟨z', j', f', b', P', rfl, d', u', k'⟩ := exists_finite_valuation_neighborhood exists_integral_commutator_expansion K base_bound_of_witness reindex_sum_matrix h' a' ((affine_lie_morphism_of_torsion_fixed ⟨U, rk⟩).1 _ w')
    obtain ⟨η, s, t, t'⟩ := exists_computable_phase_bound K base_bound_of_witness b b' d d' fun t => by
      have i := (ideal_condition_of_analytic_extension T m _ p G A l.1 l.2.1 e).1
      obtain ⟨_, rfl | rfl, q, -⟩ := (affine_lie_morphism_of_torsion_fixed ⟨U, rk⟩).2 Δ j j' g f (weighted_log_prime_bound bot_le b) f' (weighted_log_prime_bound bot_le b') d d' (fun y I τ c => ⟨i y I τ c f b, i y I τ c f' b'⟩) t
      exacts [u.not_lt (q z P w), u'.not_lt (q z' P' w')]
    exact ⟨_, (g η).1 s, k η s t, k' η s t'⟩
  refine ⟨⟨fun k h h' d d' ⟨y, _, a⟩ ⟨y', _, a'⟩ => out ?_, fun U rk => ⟨fun k h h' d d' a a' => out ?_, (affine_lie_morphism_of_torsion_fixed ⟨U, rk⟩).1⟩⟩,
    fun M cp U u i f f' b b' e a a' => out ?_⟩
  · obtain ⟨z, j, f, b, P, rfl, c, u, k⟩ := exists_finite_valuation_neighborhood exists_integral_commutator_expansion K₀ base_bound_of_witness reindex_sum_matrix (op k h d) a (a.imp fun _ => And.left)
    obtain ⟨z', j', f', b', P', rfl, c', u', k'⟩ := exists_finite_valuation_neighborhood exists_integral_commutator_expansion K₀ base_bound_of_witness reindex_sum_matrix (op _ h' d') a' (a'.imp fun _ => And.left)
    obtain ⟨η, s, t, t'⟩ := exists_computable_phase_bound K₀ base_bound_of_witness b b' c c' fun t => by
      have n : ∀ f (b : f ∈ m.B v.V m.Γ) z, m.WittCoordinateLift v.V z → ⟨f, (integral_finset_condition T m _ p G).1.le b⟩ ∈ m.map_aeval_eq_zero_of_ker_le v.V ⊤ → v.V.valuation (T.ev z f) < 1 := fun f b z P s =>
        (parabolic_continuation T m _ p G).1 f (weighted_log_prime_bound bot_le b) (fun w W => (W _).2.2 s) z P
      obtain ⟨_, _, _, _, g_of_lefschetz_and_symmetric_operators⟩ := G.2
      exact (g_of_lefschetz_and_symmetric_operators.linear_dependence_of_minpoly_degree_bound.mem_or_mem (den (⟨f, _⟩ * ⟨f', _⟩) t)).elim (fun s => u.not_lt (n f b z P s)) fun s => u'.not_lt (n f' b' z' P' s)
    exact ⟨_, top η s, period_isogeny_mul d' (k η s t) (k' η s t')⟩
  · obtain ⟨A, i, l, -⟩ := eta_100 1 0 (Nat.coprime_one_left p)
    have w : ∀ O, subgroup_domain_condition_1 v o m m.Γ O → subgroup_domain_condition_1 v o m A O := fun O h x P a => (h x P a).imp fun _ => .imp fun _ => .imp_left (weighted_log_prime_bound l.2.1)
    exact (two U rk A l (exists_unique_adic_variable_lift 1 0 A (Nat.coprime_one_left p) i) _ _ (w _ (op k h d)) (w _ (op k h' d')) a a').imp fun _ t => ⟨t.1, period_isogeny_mul d' t.2.1 t.2.2⟩
  obtain ⟨A, s, l, -⟩ := eta_100 M 0 cp
  have E := exists_unique_adic_variable_lift M 0 A cp s
  have op := (op' M 0 A cp s E).2.2 i
  obtain rfl | rk := u
  · obtain rfl := e rfl
    obtain ⟨y, -, a⟩ := a
    obtain ⟨z, j, f, b, P, rfl, c, u, k⟩ := exists_finite_valuation_neighborhood exists_integral_commutator_expansion K₀ base_bound_of_witness reindex_sum_matrix (op _ b) a ⟨i, a.1⟩
    obtain ⟨η, s, t, -⟩ := exists_computable_phase_bound K₀ base_bound_of_witness b b c c fun t => by
      have b := weighted_log_prime_bound bot_le (mul_mem b b)
      have := (parabolic_continuation T m _ p G).1 _ b (((parabolic_continuation T m _ p G).2 Δ x K₀ (weight_le_of_valuation_le lv is g) base_bound_of_witness den).1 _ b t) z P
      simp [u] at this
    exact ⟨_, top η s, (k η s t).1, by rw [map_mul, (k η s t).2, one_mul]⟩
  · exact (two U rk A l E _ _ (op f b) (op f' b') a a').imp fun _ t => ⟨t.1, t.2.1.1, by rw [map_mul, t.2.1.2, t.2.2.2, one_mul]⟩
end finite_scale_index.ValuationLinearAlgebra.MatrixPolynomial_1
namespace finite_scale_index.valued_number_field_extension_property.LocalArithmetic
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations finite_scale_index.ValuationLinearAlgebra finite_scale_index.ValuationLinearAlgebra.MatrixPolynomial_1
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Gal_100 filtered_action_condition admissible_real_coordinates)
variable {D : IsHypersurfacePresentation} {p M N : ℕ} {v : PadicComplexValuation p} {V : ValuationSubring ℂ} {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {𝔱 : RootCorootAxioms D.n}
theorem theta_valuation_of_pair_matrix {ℱ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (ta : number_field_absolute_value_condition_6) (div : tripotent_valuation_extension_condition) (den : intermediate_field_polynomial_condition_5) (inertia_action_of_finite_order : ValuationLinearAlgebra.admissible_weight.valuative_polynomial_condition) (integer_ring_criterion_of_saturation : PolynomialMethods.M.exists_small_kernel_vector_3 ℱ S) (nb : PolynomialMethods.M.mul_pair_matrix_eq_mul_single ℱ) (tor : PolynomialMethods.M.rational_box_arithmetic_condition ℱ)
    (gp : PolynomialMethods.M.prime_power_residue_ring ℱ S) (valuation_bound_of_integrality : PolynomialMethods.M.mv_polynomial_valuation_criterion ℱ S) (valuation_criterion_of_auxiliary_hypotheses : PolynomialMethods.M.unit_valuation_locus_realization ℱ S) : PolynomialMethods.M.DynamicalSetting_1 (PolynomialMethods.mem_succ_of_bounded_iteration ℱ) S := by
  intro D 𝔱 ρ C M T o m R derivation_residue_set z₀
  obtain ⟨M0, lie_word_functional_list, is, _, _⟩ := z₀.padic_complex_valuation_partial_deriv
  have := pol_113.exi_103 z₀.sd.1
  have on := derivation_residue_set.1
  obtain ⟨d, x, _, d0, base_bound_of_witness, xs, h⟩ := integer_ring_criterion_of_saturation D 𝔱 ρ C M T o m R derivation_residue_set z₀
  have r' := xs.exists_intermediate_field_with_indep_generators
  obtain ⟨_, -, ta⟩ := ta D 𝔱 ρ C M T o m on M0 lie_word_functional_list is x base_bound_of_witness
  refine PolynomialMethods.M.analytic_parametrization_mono (gp D 𝔱 ρ C M T o m R derivation_residue_set z₀) fun r _ hr _ gp => ?_
  have := pol_113.exi_103 (show 65536 ≤ r by omega)
  refine PolynomialMethods.M.holds_after_finite_extension_mono (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.weight_splitting_after_extension (ℱ R))
    (tor D _ 𝔱 (M * d) (ℱ (ℱ R)) (derivation_residue_set.definable_vector_combination z₀.sd).up (Nat.mul_pos M0 d0) (pol_113.mul _))) (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.eventually_powers_mem_filtration pol_113 r D.n hr.pos) (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.eventually_after_finite_extension h)
      (PolynomialMethods.M.eventually_after_finite_extension (nb D 𝔱 ρ M R z₀.sd derivation_residue_set z₀.arithmetic_function_family_of_intertwining))) (PolynomialMethods.M.analytic_parametrization_of_fin_condition gp)) (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.analytic_parametrization_of_fin_condition (valuation_bound_of_integrality D C M T o m R z₀)) (PolynomialMethods.M.analytic_parametrization_of_fin_condition (valuation_criterion_of_auxiliary_hypotheses D C M T o m R z₀).2))))) ?_
  rintro p v hp ⟨⟨sp, tr⟩, al, ⟨⟨⟨G, cp, pt, n1, h⟩, nb⟩, gp⟩, valuation_specialization_of_integral_generator, -, exists_integral_commutator_expansion, -⟩ Δ y transfer_invariant_valuation_predicate filtered_coefficient_height_estimate exists_specialization_aeval_ne_zero
  have w : ∀ s i, ∃ l : ℤ, ad D.L ℂ (ρ.e (s, 1)) *ᵥ ρ.e i = (l : ℂ) • ρ.e i := fun s i =>
    ⟨if s = i.1 then 1 - i.2.1 else 0, by rw [ρ.wt]; split_ifs <;> simp⟩
  choose δ' h' using fun j : Fin T.n => tr _ (scaled_denominators_of_eigenbasis ρ.e (ρ.tor (ρ.J (j.cast o.can.2))) (w _))
  choose δ e using fun j => (o.inj.2 (δ' j)).2 ⟨_, (h' j).1.choose_spec⟩
  obtain rfl := funext e
  obtain ⟨κ, _, r₀, R⟩ := exists_reduction_compatible_field G
  obtain ⟨s, Φ, φ, f, -⟩ := h sp v.lt κ r₀ δ R h'
  have reindex_sigma_of_admissible : ∀ j, reindex_sigma_of_admissible m m (δ j)⁻¹ ≤ p + 1 := fun j => (characters_agree_on_domain.rel_index_bound_and_finite_cover hp (n1 (ρ.J (j.cast o.can.2)))).1 _ (by
    simpa only [Set.mem_preimage, one_mul, mul_one] using (nb _).2 v.lt 1 1 1 _ p.coprime_one_left (orbit_approximation_even_scale D) (mul_one _)
      (Commute.one_left _) (galois_orbit_change_level (by simp) (h' j)))
  have cr : ∀ j, ValuationPullbackBounds m m v.V p (s j) (δ j) (Φ j) := fun j => by
    obtain ⟨t, l, l1, exists_square_decomposition_of_quartic, exi_119, -⟩ := ta (δ j) (h' j).2.1
    obtain ⟨i, z⟩ := ne_zero_of_order_eq_one m (δ j • x)
    have q := eval_chart_coordinate (m := m) t (δ j • x) i
    have q' := eval_chart_coordinate (m := m) (s j) (δ j • x) i
    rw [exi_119] at q
    rw [(f.fix.2 j).1, q] at q'
    have lv : ∀ i, v.V.valuation (l (ρ.J i)) = if i = j.cast o.can.2 then v.V.valuation p else 1 := fun i => by
      have := (h' j).2.2.2 _ (if i = j.cast o.can.2 then 1 else 0) _ (ρ.e.ne_zero (ρ.J i, 0)) (by
        rw [ρ.wt]; simp [eq_comm]) (l1 _)
      split_ifs at this ⊢ <;> simpa using this
    refine ⟨⟨o.can.1, G, G, cp⟩, ⟨(f.pf j).pb, ?_⟩, reindex_sigma_of_admissible j⟩
    rw [← mul_right_cancel₀ z q']
    refine ⟨?_, by simpa [lv] using congrArg v.V.valuation exists_square_decomposition_of_quartic⟩
    rw [eq_div_of_mul_eq z q.symm, ← inv_inv (δ j), ← eval_action]
    exact div_mem (r' _) (exists_intermediate_field_with_indep_generators r' _)
  obtain ⟨Δ', le, 𝒦, 𝒥, g, l⟩ := gp δ Δ transfer_invariant_valuation_predicate fun j => ⟨galois_orbit_change_level (dvd_mul_right M d) (h' j),
    div T m m v.V p _ _ _ x (cr j) ⟨pt, (f.fix.2 j).1.symm ▸ pt⟩⟩
  have exi_145 := den T m m v.V p κ κ r₀ r₀ G G R R cp x s δ Φ φ Δ' 𝒦 𝒥 f r' (fun η a => by
    obtain ⟨j, k⟩ := ((transfer_invariant_valuation_predicate η).1 (le a)).1
    refine valuation_specialization_of_integral_generator (fun _ α c k ⟨_, i⟩ => ?_) _ (coprime_of_mem_filtered_action hp (al j)) (.inl (al j)) η k η (Subgroup.mem_zpowers η)
    obtain ⟨x', e⟩ : integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α c ∈ Set.range o.pr := o.im.1.ge (k.2.1.2 c i.1)
    exact e ▸ (exists_integral_commutator_expansion x').2 (exists_finite_valuation_cover_2 cp x')) g reindex_sigma_of_admissible fun j => ⟨(l j).1, inertia_action_of_finite_order T m v.V p G _ (l j).1 (l j).2⟩
  obtain ⟨t, rfl⟩ := (o.im.2 x y).1 (base_bound_of_witness.trans filtered_coefficient_height_estimate.symm)
  refine fun a va => exi_145 a fun η k u u1 => ?_
  have := va η (le k) (u * t⁻¹) (by simp [u1, exists_normalized_scalar pt exists_specialization_aeval_ne_zero])
  rwa [T.adjoint_commutator_estimate, mul_smul, inv_smul_smul] at this
end finite_scale_index.valued_number_field_extension_property.LocalArithmetic
namespace finite_scale_index.ValuationLinearAlgebra
open Matrix MvPowerSeries finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv uniform_polynomial_criterion Gal_100 root_coroot_compatibility ContainsSpecialLinear_1 pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials arithmetic_function_family_of_intertwining filtered_action_condition admissible_real_coordinates ScaledLaurentMonomialData GermExpressionBound has_normalized_inverse_data PeriodIsogenyData mem_and_fixed_by_compatible_automorphisms SublatticeShiftAndTailConditions graded_family_bound_2 point_set_condition bounded_root_coordinate_condition AdjointReductionConditions)
theorem theta_valuation_of_prime_condition {ℱ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (h_arg_7830 : ratio_data_of_finite_fiber_images) (hRA : differential_height_family_condition) (h_loc_8440 : repeated_block_matrix) (h_arg_2665 : orbit_data_product_and_uniqueness) (h_arg_11563 : PolynomialMethods.M.rational_box_arithmetic_condition ℱ) (h_arg_13307 : PolynomialMethods.M.valuation_polynomial_of_uniformization ℱ S) (h_arg_272 : PolynomialMethods.M.unit_valuation_locus_realization ℱ S)
    (h_arg_6684 : PolynomialMethods.M.parametrization_local_height_condition ℱ) (h_arg_12793 : PolynomialMethods.M.kernel_vector_polynomial_valuation_condition ℱ S) (h_arg_1130 : PolynomialMethods.M.even_theta_relations_condition_1 ℱ S) (h_arg_9634 : PolynomialMethods.M.local_polynomial_valuation_condition ℱ S) : PolynomialMethods.M.polynomial_valuation_condition_13 (PolynomialMethods.mem_succ_of_bounded_iteration ℱ) S := by
  intro D c 𝔱 M T o m R exists_common_pullback_ring z₀
  have := pol_113.exi_103 exists_common_pullback_ring.1.1
  have contains_special_linear_2 := exists_common_pullback_ring.2.1
  obtain ⟨r, -, hr, -, l, h_loc_2886⟩ := h_arg_6684.ex (h_arg_9634 D c 𝔱 M T o m R exists_common_pullback_ring z₀) (ℱ R)
  have := pol_113.mono l
  have h_loc_14284 := h_arg_13307 D _ M T o m (ℱ (ℱ (ℱ R))) z₀.up c 𝔱 r exists_common_pullback_ring.up (h_arg_1130 D _ c 𝔱 R rfl exists_common_pullback_ring).up hr (by omega) h_loc_2886.up
  obtain ⟨x, hxc, xs⟩ := (h_arg_272 D _ M T o m R z₀).1 c (h_loc_8440 D c 𝔱 contains_special_linear_2).1 exists_common_pullback_ring.2.2.1
  have hxQ := xs.exists_intermediate_field_with_indep_generators
  have h_loc_4856 := (h_arg_2665 D c 𝔱 contains_special_linear_2).1
  have hL := h_arg_12793 D _ M T o m R z₀
  refine PolynomialMethods.M.holds_after_finite_extension_mono (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.analytic_parametrization_and h_loc_14284 (h_arg_11563 D c 𝔱 3 R exists_common_pullback_ring three_pos (by omega))) (PolynomialMethods.M.analytic_parametrization_of_finite_data
    (PolynomialMethods.M.valuation_condition_and (h_arg_272 D _ M T o m R z₀).2 (PolynomialMethods.M.valuation_condition_and hL.2.1 (PolynomialMethods.M.valuation_condition_and (hL.2.2 c 𝔱 exists_common_pullback_ring) (PolynomialMethods.M.eventually_ring_hom_of_prime_condition xs.field_range_le_of_ratios_generate)))))) ?_
  rintro p v - ⟨⟨hb, ht⟩, hgd, exc_100, h_loc_12444, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ N j A hN hA
  obtain ⟨δ', prime_measure_eq_3⟩ := ht _ h_loc_4856
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 (by obtain ⟨j', hj'⟩ := prime_measure_eq_3.1; exact ⟨_, hj'⟩)
  obtain ⟨I, τ, hτ⟩ := (h_arg_7830 T m v.V p hgd.1 x).1 exists_ad_nilpotent_eigenvector_of_row_pairings
  obtain ⟨s, Φ, h_subset_119, -⟩ := hb δ x I τ prime_measure_eq_3 hxc hxQ hτ
  obtain ⟨A', hA', h_loc_24748, -⟩ := exc_100 N j hN
  have h_loc_18478 : A = A' := Subgroup.ext fun g => (hA g).trans (hA' g).symm
  subst h_loc_18478
  exact hRA T m v.V p hgd.1 s δ Φ x I τ A h_subset_119 h_loc_24748 (h_loc_12444 N j A δ hN hA prime_measure_eq_3)
end finite_scale_index.ValuationLinearAlgebra
namespace finite_scale_index.ValuationLinearAlgebra
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv Gal_100 ContainsSpecialLinear_1 pairing_condition_of_abs_det_le trdeg_of_independent_coordinate_polynomials admissible_real_coordinates)
theorem theta_integrality_of_polynomial_bounds {ℱ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (h_arg_7830 : ratio_data_of_finite_fiber_images) (h_arg_5529 : split_invariant_frame_mono) (al : PolynomialMethods.M.even_theta_integrality ℱ S) (h_arg_13307 : PolynomialMethods.M.valuation_polynomial_of_uniformization ℱ S) (h_arg_272 : PolynomialMethods.M.unit_valuation_locus_realization ℱ S) (h_arg_6684 : PolynomialMethods.M.parametrization_local_height_condition ℱ)
    (h_arg_12793 : PolynomialMethods.M.kernel_vector_polynomial_valuation_condition ℱ S) (h_arg_1130 : PolynomialMethods.M.even_theta_relations_condition_1 ℱ S) (h_arg_7916 : PolynomialMethods.M.mv_polynomial_valuation_criterion ℱ S) (h_arg_9634 : PolynomialMethods.M.local_polynomial_valuation_condition ℱ S) (h_arg_9862 : PolynomialMethods.M.polynomial_valuation_condition_13 ℱ S) (admissible_polynomial_analyticity : PolynomialMethods.M.filtered_action_and_adjoint_reduction ℱ S) : PolynomialMethods.M.even_theta_condition (PolynomialMethods.mem_succ_of_bounded_iteration ℱ) S := by
  intro D 𝔱 T o m x R exists_common_pullback_ring z₀ xs m₀ hm₀ scaled_det_eq_of_mem_span
  have := pol_113.exi_103 exists_common_pullback_ring.1.1
  have hxQ := xs.exists_intermediate_field_with_indep_generators
  have h_loc_16711 := admissible_polynomial_analyticity D _ 𝔱 R exists_common_pullback_ring m₀ hm₀ scaled_det_eq_of_mem_span
  obtain ⟨r, -, hr, _, l, h_loc_15499, h_loc_9630⟩ := h_arg_6684.ex (PolynomialMethods.M.analytic_parametrization_and h_loc_16711.2 (h_arg_9634 D _ 𝔱 3 T o m R exists_common_pullback_ring z₀)) (ℱ R)
  have := pol_113.mono l
  have := pol_113.mul R (a := 3) (c := m₀)
  have h_loc_14284 := h_arg_13307 D _ 3 T o m (ℱ (ℱ (ℱ R))) z₀.up _ 𝔱 r exists_common_pullback_ring.up (h_arg_1130 D _ _ 𝔱 R rfl exists_common_pullback_ring).up hr (by omega) h_loc_9630.up
  have hL := h_arg_12793 D _ 3 T o m R z₀
  obtain ⟨Δ, -, hΔ, -⟩ := hL.1 r 3 𝔱
  have hR := PolynomialMethods.M.analytic_parametrization_mono_1 (b := PolynomialMethods.mem_succ_of_bounded_iteration ℱ R) (PolynomialMethods.M.analytic_parametrization_and h_loc_15499 (PolynomialMethods.M.analytic_parametrization_and h_loc_14284 (PolynomialMethods.M.analytic_parametrization_and (h_arg_9862 D _ 𝔱 3 T o m R exists_common_pullback_ring z₀) h_loc_9630)))
  refine ⟨r, by omega, hr, Nat.not_dvd_of_pos_of_lt (by omega) (by omega), PolynomialMethods.M.eventually_ring_hom_mono_1 (PolynomialMethods.M.valuation_condition_and hR (PolynomialMethods.M.valuation_condition_and h_loc_16711.1 (PolynomialMethods.M.valuation_condition_and (h_arg_272 D _ 3 T o m R z₀).2
    (PolynomialMethods.M.valuation_condition_and hL.2.1 (PolynomialMethods.M.valuation_condition_and (h_arg_7916 D _ 3 T o m R z₀) (PolynomialMethods.M.valuation_condition_and (PolynomialMethods.M.admissible_action al rfl exists_common_pullback_ring.1) (PolynomialMethods.M.valuation_condition_and (PolynomialMethods.M.eventually_ring_hom_of_prime_condition xs.field_range_le_of_ratios_generate) (PolynomialMethods.M.subgroup_coefficients_large_primes r)))))))) ?_⟩
  rintro p v hp ⟨h_loc_16840, hunr, ⟨hgd, h_loc_1804, -⟩, exc_100, hkp, dependent_of_height_axioms, exists_ad_nilpotent_eigenvector_of_row_pairings, hpr⟩
  refine ⟨hunr, fun h1 => ?_⟩
  obtain ⟨⟨δ', hS2⟩, hb, he, hd⟩ := h_loc_16840 h1
  have h_loc_2078 : SelfAdjointLieProjection v (o.pr x) 𝔱 δ' := orbit_data_reduce_level hS2.prime_power_move_estimate
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 (by obtain ⟨j', hj'⟩ := h_loc_2078.1; exact ⟨_, hj'⟩)
  obtain ⟨I, τ, hτ⟩ := (h_arg_7830 T m v.V p hgd x).1 exists_ad_nilpotent_eigenvector_of_row_pairings
  obtain ⟨s, Φ, h_subset_119, -⟩ := hb δ x I τ h_loc_2078 rfl hxQ hτ
  refine ⟨δ, hS2, ⟨hgd, ?_, ?_, ?_, ⟨s, Φ, I, τ, h_subset_119⟩, ?_⟩⟩
  · intro M' A hM' h_arg_10310 h_loc_9611
    obtain ⟨A', hA', h_loc_24748, -⟩ := exc_100 M' 0 hM'
    refine h_arg_5529 T m v.V p hgd A A' h_loc_24748 (he M' 0 A' hM' hA') (fun g hg => ?_) h_arg_10310
    obtain ⟨γ, hγ, h_le_1456⟩ := (hA' g).1 hg
    exact h_loc_9611 g γ (level_subgroup_mul_le_right 3 M' hγ.1) h_le_1456
  · intro d g hd h_loc_2998
    exact (hkp dependent_of_height_axioms d hd (Or.inr fun N A hN hA => he N 0 A hN hA) g h_loc_2998 g (Subgroup.mem_zpowers g)).1
  · intro g y hy
    obtain ⟨d, hdk⟩ := (o.inj.2 (o.mat g)).1 ⟨g, rfl⟩
    have h2 := dependent_of_height_axioms d _ _ hdk ((h_loc_1804 y).2 ⟨1, by simpa using hy⟩)
    rw [← o.eqv g y] at h2
    exact (h_loc_1804 (g • y)).1 h2
  · refine ⟨Δ, fun g hg => ?_, hd Δ x hΔ rfl exists_ad_nilpotent_eigenvector_of_row_pairings⟩
    obtain ⟨⟨j, hj⟩, hq⟩ := (hΔ g).1 hg
    refine ⟨r ^ (j + 1), Nat.Coprime.pow_left _ ((Nat.coprime_primes hr hp).2 hpr.ne), ?_, equivalence_prime_power_lift hq⟩
    rw [pow_succ]
    exact weighted_pullback_multiply_degree hj hr.pos
end finite_scale_index.ValuationLinearAlgebra
namespace finite_scale_index.ValuationLinearAlgebra.IntermediateFieldArithmetic_1
open finite_scale_index.dist_le_of_observable_family_close.T
theorem prime_analytic_family_bound {ℱ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (matrix_transform_bound_mono_1 : PolynomialMethods.M.scale_valuation_restriction_condition ℱ) (nm : PolynomialMethods.M.finite_pair_index_1 ℱ S) (h_arg_11451 : PolynomialMethods.M.valuation_comparison_condition_12 ℱ S) : PolynomialMethods.M.number_field_valuation_property (PolynomialMethods.mem_succ_of_bounded_iteration ℱ) S := by
  classical
  intro D R s₀ complexity_select_option
  have := pol_113.exi_103 s₀.1
  obtain ⟨𝔱, b⟩ := (matrix_transform_bound_mono_1 D R s₀).2 complexity_select_option
  have h := fun p (hp : Nat.Prime p) n => (h_arg_11451 D _ 𝔱 _ b).1 p hp (not_le.1 (mt hp.dvd_factorial.2 n))
  have is_compatible_lie_extension := Nat.factorial_pos (ℱ (ℱ R))
  have l1 := pol_113.factorial_mem_prime_of_log_norm_bound (ℱ (ℱ R)) le_rfl
  have := pol_113.mul (ℱ (ℱ (ℱ R))) (a := 3) (c := (ℱ (ℱ (ℱ R))))
  have exists_square_decomposition_of_quartic := (nm D _ R rfl s₀ 3 PolynomialMethods.M.arithmetic_family_of_base).r
  generalize Nat.factorial (ℱ (ℱ R)) = N₀ at h is_compatible_lie_extension l1
  generalize S.C D = C at h exists_square_decomposition_of_quartic ⊢
  refine ⟨N₀ + C.r 3 + 3, by omega, fun y k η hi ⟨eta_pos, s, s0, hs⟩ => ?_⟩
  have := hi.2.1
  let a : Fin (C.r 3) → k := fun i => ⟨s * C.θ 3 y i, (hs i).1⟩
  let F := Finset.univ.filter fun i => C.θ 3 y i ≠ 0
  have valuation_det_le_of_span : ((∏ i ∈ F, a i : k) : ℂ) = ∏ i ∈ F, s * C.θ 3 y i := map_prod k.val a F
  obtain ⟨r, tendsto_inv_pow_at_top_zero, norm_leading_coeff_mul_le, exists_uniform_power_eq⟩ := isi_100 k (∏ i ∈ F, a i) (Finset.prod_ne_zero_iff.2 fun i m z =>
    mul_ne_zero s0 (Finset.mem_filter.1 m).2 (congrArg Subtype.val z)) (by rw [valuation_det_le_of_span]; exact IsIntegral.prod _ fun i _ => (hs i).2.1)
    (B := Real.exp η ^ C.r 3) fun σ => by
      rw [valuation_det_le_of_span, map_prod, norm_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (hs i).2.2 σ).trans ?_
      rw [Finset.prod_const]
      exact pow_le_pow_right₀ (Real.one_le_exp eta_pos) (F.card_le_univ.trans (Fintype.card_fin _).le)
  refine ⟨N₀ * r, mul_pos is_compatible_lie_extension tendsto_inv_pow_at_top_zero, ?_, fun N q O σ u N' q' nd al lt successor_submodule_condition _ mk => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 is_compatible_lie_extension.ne') (Nat.cast_ne_zero.2 tendsto_inv_pow_at_top_zero.ne')]
    refine (add_le_add (Real.log_le_self N₀.cast_nonneg) ((Real.log_le_log (Nat.cast_pos.2 tendsto_inv_pow_at_top_zero) norm_leading_coeff_mul_le).trans_eq ?_)).trans (exists_uniform_lattice_bound_1 _ _ _ eta_pos)
    rw [Real.log_pow, Real.log_pow, Real.log_exp]
  have dyadic_quadratic_valuation_bound := (C.base 3 three_pos dvd_rfl).1.model
  have u1 : ∀ i, C.θ 3 y i ≠ 0 → O.valuation (s * C.θ 3 y i) = 1 := fun i z => has_value_at_prod O F _ (fun i => (hs i).2.1)
    (by rw [← valuation_det_le_of_span]; exact exists_uniform_power_eq O (valuation_nat_eq_one_of_not_dvd_1 O q' lt fun d => nd (d.mul_left _))) i (Finset.mem_filter.2 ⟨Finset.mem_univ _, z⟩)
  obtain ⟨i, z⟩ := Function.ne_iff.1 (dyadic_quadratic_valuation_bound.ne y hi.1)
  obtain ⟨T, t, tendsto_padic_of_pow_dvd_sub⟩ := dyadic_quadratic_valuation_bound.exists_bounded_eliminant_of_invariant_family y hi.1
  have w : ∀ j, O.valuation (C.θ 3 y j / C.θ 3 y i) = O.valuation (s * C.θ 3 y j) := fun j => by
    rw [← mul_div_mul_left _ _ s0, map_div₀, u1 i z, div_one]
  exact (h q q' (fun d => nd (d.mul_right _)) O lt lt N ⟨N', al⟩ k σ y u hi.2.2.2 (fun x m c => successor_submodule_condition x m (c.restrictScalars ℚ))
    ⟨i, hi.1, z, fun j => (O.valuation_le_one_iff _).1 ((w j).trans_le ((O.valuation_le_one_iff _).2 (is_integral_div_pow_of_chart O (hs j).2.1))), T, t,
      fun j m => (w j).trans (u1 j (Finset.prod_ne_zero_iff.1 tendsto_padic_of_pow_dvd_sub j m))⟩ mk).1
end finite_scale_index.ValuationLinearAlgebra.IntermediateFieldArithmetic_1
