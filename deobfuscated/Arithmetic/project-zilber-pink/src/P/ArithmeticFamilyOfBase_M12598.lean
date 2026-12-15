import P.IntermediateFieldSpecializationPrincip_M36625
import P.StageBoundMono_M44305
import P.ArithmeticCompatibility_M13139
import P.WittFiltrationFinsetProd_M05083
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArithmeticMatrix.coordinate_algebra_analytic_independence
open finite_scale_index finite_scale_index.fib_100 PeriodDomainRepresentation
open SiegelGeometry (HomogeneousEliminationData WittCoordinateLift)
open SiegelGeometry.F (FilteredMatrixExpansion)
open PolynomialMethods (is_dependent_over_set GradedFractionGenerators)
variable {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} {g M R n : ℕ}

theorem period_domain_galois_compatibility (a : EmbeddingWeightHypotheses) (y : FiberAnalyticHypotheses) {c 𝒯 r} {𝔲 : is_admissible_matrix.Sub r} (hg : is_admissible_matrix.Num_100 g M c 𝒯) (ad_cube_apply_eq_ad_apply : 3 ∣ M) (𝒟 : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲) (B : PeriodDomainRepresentation g)
    {σ : ℂ ≃+* ℂ} (s1 : σ (SiegelGeometry.dou_100 M) = SiegelGeometry.dou_100 M) (s2 : σ ((S.C B.D).ζ M) = (S.C B.D).ζ M) (mul_vec_eq_zero_of_det_ne_zero : σ ((S.C B.E).ζ 3) = (S.C B.E).ζ 3)
    (x : B.P r) (hx : x ∈ B.X r) : (∃ x', FilteredMatrixExpansion (B.X r) (PeriodDomainRepresentation.exists_generators_with_coordinate_ratios 𝒟.θ ((S.C B.D).θ M)) σ x x') ∧
      ∀ x', FilteredMatrixExpansion (B.X r) (PeriodDomainRepresentation.exists_generators_with_coordinate_ratios 𝒟.θ ((S.C B.D).θ M)) σ x x' → ∃ u, (S.C B.E).GaloisLevelCompatibility σ (B.image_kernel_factorizations x) (B.image_kernel_factorizations x') u := by
  have M0 := hg.field_tower_polynomial_criterion.1
  obtain ⟨bounded_aeval_int, -⟩ := (S.C B.D).base M M0 ad_cube_apply_eq_ad_apply
  obtain ⟨T, -, -, c1⟩ := a.b.analytic_polynomial_condition_13 g r M M0 hg.exists_independent_descent σ s1 x.1 hx.1
  obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ M0 ad_cube_apply_eq_ad_apply s2
  obtain ⟨p, u, m, c2⟩ := e1 x.2 hx.2
  replace c2 := e2 _ _ _ m c2
  have c0 := filtered_expansion_of_coordinate_ratios 𝒟 (p := x) (p' := (T, p)) c1 c2
  refine ⟨⟨_, c0⟩, fun x' h => ?_⟩
  obtain ⟨h1, h2⟩ := exists_nonzero_factor_scalars (x := 𝒟.θ T) (x' := (S.C B.D).θ M p) (𝒟.eval_ne_zero_iff_eventually h.2.1.1) (bounded_aeval_int.model.ne _ h.2.1.2)
    (div_eq_of_homogeneous_elimination_1 (polarization_symm c0.2.2) h.2.2)
  obtain ⟨γ, g1, w, g2, e⟩ := (𝒟.sep T c1.2.1 _ h.2.1.1).1 h1
  obtain ⟨δ, lift_compatibility_of_intertwining, e'⟩ := (bounded_aeval_int.sep p c2.2.1 _ h.2.1.2).1 h2
  have padic_value_prime_zpow : ∀ T ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r, SiegelGeometry.number_field_evaluation_estimate M (is_admissible_matrix.local_component_lifting T) = fun k => is_admissible_matrix.co M T (none, k) := fun T h => funext fun k =>
    (((a.b.hB1 g r).1 T h).2.2.2 M (none, k)).2.symm
  have exists_ring_maps_with_nilpotent_images : is_admissible_matrix.local_component_lifting w = is_admissible_matrix.local_component_lifting T := by
    rw [(((a.l.module_condition_1 g r).2.2 T c1.2.1).2.2.2.2.2 𝔲 𝒟.symm).2.2.2] at g2
    obtain ⟨S, -, rfl⟩ := g2
    ext i j
    simp [is_admissible_matrix.local_component_lifting, is_admissible_matrix.idempotent_glue_mul]
  obtain ⟨v, m1, curve_point_vanishing_of_fiber_hypotheses⟩ := exists_cone_evaluation_witness a.G hg ad_cube_apply_eq_ad_apply s1 (τ := is_admissible_matrix.local_component_lifting x.1) (τ' := is_admissible_matrix.local_component_lifting x'.1) ⟨hx.1.2, h.2.1.1.2, by
    refine div_eq_of_homogeneous_elimination_1 (y := SiegelGeometry.number_field_evaluation_estimate M (is_admissible_matrix.local_component_lifting T)) ?_ ?_
    · rw [padic_value_prime_zpow _ hx.1, padic_value_prime_zpow _ c1.2.1]; exact homogeneous_elimination_reindex _ c1.2.2
    · rw [← exists_ring_maps_with_nilpotent_images, padic_value_prime_zpow _ g2.1, padic_value_prime_zpow _ h.2.1.1, e]; exact homogeneous_elimination_reindex _ ((((a.b.adm_100 g r M c 𝒯 hg).mem γ).1 g1).2 w g2.1)⟩
  obtain ⟨DifferentialValuationCut, t1, t2⟩ := y.uniform_points_of_local_bounds_2 g _ _ _ B.real_bound_of_theta_relations
  obtain ⟨u1, dot_product_singleton_words, -⟩ := t2 σ _ _ v m1 curve_point_vanishing_of_fiber_hypotheses
  obtain ⟨z', mem_subfield_of_algebraic_sequence, number_field_polynomial_data_2, -⟩ := ((S.C B.E).ex 3 σ three_pos dvd_rfl mul_vec_eq_zero_of_det_ne_zero).1 (B.image_kernel_factorizations x) (image_mem_iff_of_transform hx)
  have core_condition_22 := ((y.m0 _ (graded_matrix_ring (S.C B.D)) σ _ _ u m).2.2.1 δ (generated_le_of_subset ad_cube_apply_eq_ad_apply lift_compatibility_of_intertwining)).1
  rw [← e'] at core_condition_22
  exact witt_filtration_finset_prod y B.prod_map_permuted_ratio (P := graded_matrix_ring (S.C B.E)) (y.zero_free_polydisc_iff_ring_bifiltration g _ _ _ B.real_bound_of_theta_relations DifferentialValuationCut t1 _ _) (y.pc _ _ _ (S.C B.D)) dot_product_singleton_words core_condition_22 number_field_polynomial_data_2
theorem arithmetic_family_of_base (h : differentiable_function_integral_estimate.Ari_100 n g M) : 3 ∣ M :=
  (Nat.dvd_factorial three_pos (le_trans (by omega) (PolynomialMatrix_4.le_expansion n (g + 65536)))).trans h.2
theorem double_pair_locus_dependence_bound (h : 0 < M) : is_dependent_over_set (2 * M ^ 2) (SiegelGeometry.dou_100 M) := by
  have p : 0 < 2 * M ^ 2 := by positivity
  refine ⟨_, Polynomial.X_pow_sub_C_ne_zero p 1, Polynomial.natDegree_X_pow_sub_C.le, fun i => ?_, ?_⟩
  · refine le_trans ?_ (Int.ofNat_le.2 p)
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs <;> simp
  · have h0 : (M : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, sub_eq_zero, SiegelGeometry.dou_100, SiegelGeometry.ex, ← Complex.exp_nat_mul]
    convert Complex.exp_two_pi_mul_I using 2
    push_cast; field_simp
variable (transfer_invariant_valuation_predicate : GradedFractionGenerators F) (nm : PolynomialMethods.ExplicitInequalities_1 F S)
include transfer_invariant_valuation_predicate nm
theorem dependent_special_values (lv : differentiable_function_integral_estimate.Ari_100 n g M) {i : FiniteRelationWitnesses g M} (h : ArithmeticAlgebra.rep_top_eq_smul i R) :
    ∀ z ∈ ({SiegelGeometry.dou_100 M, (S.C i.B.D).ζ M, (S.C i.B.E).ζ 3} : Set ℂ), is_dependent_over_set (F R) z := by
  have b := h.2.1.1
  have l := (PolynomialMatrix_4.le_expansion 95 M).trans h.1.1.1
  rintro _ (rfl | rfl | rfl)
  · exact ArithmeticAlgebra.dependent_mono_1 (double_pair_locus_dependence_bound lv.1) ((PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter b (PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations b (by decide)) (PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic (j := 7) b (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound l)
      (PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations b (by decide)))).trans (transfer_invariant_valuation_predicate.le R))
  · exact (nm.nm _ M R h.2.1 ⟨lv.1, arithmetic_family_of_base lv, l⟩).ζ
  · exact (nm.nm _ 3 R h.2.2.2.1 ⟨three_pos, dvd_rfl, le_trans (by decide) b⟩).ζ
theorem matrix_ring_of_embedding_weights (a : EmbeddingWeightHypotheses) (y : FiberAnalyticHypotheses) (g_of_lefschetz_and_symmetric_operators : is_admissible_matrix.arithmetic_level_condition 8) : ArithmeticAlgebra.field_automorphism_action_lift F S := fun g M lv i _ R h σ s x x' c => by
  obtain ⟨_, _, hg⟩ := g_of_lefschetz_and_symmetric_operators g M lv
  have k := fun z u => s z (dependent_special_values transfer_invariant_valuation_predicate nm lv h z u)
  exact (period_domain_galois_compatibility a y hg (arithmetic_family_of_base lv) i.𝒟 i.B (k _ (.inl rfl)) (k _ (.inr (.inl rfl))) (k _ (.inr (.inr rfl))) x c.1).2 x' c
theorem polynomial_estimate_of_height_growth (a : EmbeddingWeightHypotheses) (y : FiberAnalyticHypotheses) (g_of_lefschetz_and_symmetric_operators : is_admissible_matrix.arithmetic_level_condition 8) : ArithmeticAlgebra.field_automorphism_action_lift (PolynomialMethods.mem_succ_of_bounded_iteration F) S := fun g M lv i f R h σ s =>
  matrix_ring_of_embedding_weights transfer_invariant_valuation_predicate nm a y g_of_lefschetz_and_symmetric_operators g M lv i f R h σ fun z u => s z (ArithmeticAlgebra.dependent_mono_1 u (ArithmeticAlgebra.iterate_le_iterate_of_le_1 (m := 1) (n := 99) transfer_invariant_valuation_predicate (by norm_num) R))
theorem exists_quasiperiodic_lift (a : EmbeddingWeightHypotheses) (y : FiberAnalyticHypotheses) (exists_alg_equiv_of_fixed_values : unlikely_intersection_height_bound_3) (l1 : analytic_regularity_hypothesis_3) (fl : PolynomialMethods.K.power_series_valuation_hypothesis) (g_of_lefschetz_and_symmetric_operators : is_admissible_matrix.arithmetic_level_condition n) (al : AlgebraicPolynomials.arithmetic_polynomial_degree_condition_2 n)
    (lv : differentiable_function_integral_estimate.Ari_100 n g M) {i : FiniteRelationWitnesses g M} (f : IsQuasiperiodicLift S i) : ∃ f' : IsQuasiperiodicLift S i, ∀ R, ArithmeticAlgebra.rep_top_eq_smul i R → is_dependent_over_set (F (F R)) f'.ζ := by
  classical
  by_cases ex : ∃ R, ArithmeticAlgebra.rep_top_eq_smul i R
  swap
  · exact ⟨f, fun R h => (ex ⟨R, h⟩).elim⟩
  have h := Nat.find_spec ex
  obtain ⟨-, -, ζ, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, -, unit_equation_ratio_height_le, -⟩ := fl _ _ (h.2.1.1.trans (ArithmeticAlgebra.lt_growth_function transfer_invariant_valuation_predicate _).le) (dependent_special_values transfer_invariant_valuation_predicate nm lv h)
  refine ⟨⟨f.𝒯, ζ, f.model, ⟨f.spec.1, f.spec.2, f.spec.3, fun σ s p hp => ?_, f.spec.5⟩, (determinant_product_equations_of_fintype.tower_top (A := ℚ)).isAlgebraic,
    f.orbit, f.arith⟩, fun R u => ArithmeticAlgebra.dependent_mono_1 map_zeta_ratio_inv_action (((ArithmeticAlgebra.stage_bound_mono_1 (by norm_num) _).trans (transfer_invariant_valuation_predicate.le _)).trans
      (transfer_invariant_valuation_predicate.mono (transfer_invariant_valuation_predicate.mono (Nat.find_min' ex u))))⟩
  have k : ∀ z ∈ ({SiegelGeometry.dou_100 M, (S.C i.B.D).ζ M, (S.C i.B.E).ζ 3} : Set ℂ), σ z = z := fun z u => by
    obtain ⟨q, -, -, rfl⟩ := unit_equation_ratio_height_le z u
    exact (Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom ζ q).symm.trans (congrArg (Polynomial.aeval · q) s)
  obtain ⟨r, 𝔲, 𝒟, B⟩ := i
  obtain ⟨_, _, hg⟩ := g_of_lefschetz_and_symmetric_operators g M lv
  have ad_cube_apply_eq_ad_apply := arithmetic_family_of_base lv
  replace al := al g M lv r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B _ _ _ ((S.C B.D).base M lv.1 ad_cube_apply_eq_ad_apply).1
  obtain ⟨L1, L2⟩ := l1 g r B
  replace L1 := L1 𝔲 𝒟.symm
  have no : ∀ {l : B.L r} {p}, PeriodDomainRepresentation.SmallRangeSequence l p → PeriodDomainRepresentation.lie_subspace_compatible l p := fun h => ((L2 _ _).1 h).1
  obtain ⟨T, u, m, c1⟩ := a.b.analytic_polynomial_condition_13 g r M lv.1 hg.exists_independent_descent σ (k _ (.inl rfl)) p.1 hp.1
  obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ lv.1 ad_cube_apply_eq_ad_apply (k _ (.inr (.inl rfl)))
  obtain ⟨q, v, m', c2⟩ := e1 p.2 hp.2
  have c0 := filtered_expansion_of_coordinate_ratios 𝒟 (p := p) (p' := (T, q)) c1 (e2 _ _ _ m' c2)
  obtain ⟨w, n⟩ := (period_domain_galois_compatibility a y hg ad_cube_apply_eq_ad_apply 𝒟 B (k _ (.inl rfl)) (k _ (.inr (.inl rfl))) (k _ (.inr (.inr rfl))) p hp).2 _ c0
  have shifted_commutator_sandwich_eq_zero := (L1 p hp).2.2.2
  have mul_106 := (L1 _ c0.2.1).2.2.2
  rw [(a.b.admissible_submodule_condition_2 g r σ _ _ u 𝔲 m 𝒟.symm).1, (a.G.conj g σ _ _ _ m.pure).1, (exists_alg_equiv_of_fixed_values S B.E σ _ _ w n).1, ← shifted_commutator_sandwich_eq_zero] at mul_106
  exact ⟨_, c0, Nat.add_right_cancel ((al _ _ (no (L1 _ c0.2.1).1) le_sup_right).2.trans ((Nat.add_right_cancel mul_106).trans
    (al _ p (no (L1 p hp).1) le_sup_right).2.symm))⟩
end ArithmeticMatrix.coordinate_algebra_analytic_independence
