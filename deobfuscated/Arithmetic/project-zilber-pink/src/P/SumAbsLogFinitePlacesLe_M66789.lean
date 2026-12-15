import P.DefinableFormulaBlockMatrixData_M99086
import P.TranscendenceBasisSpecializationStep_M12206
import P.CoordinateEqZeroOfSingleMemSpan_M10160
import P.AevalPreservesCongruence_M95820

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.PolynomialSpan_3
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.BoundedLieFiltration finite_scale_index.RankedValueSpace.K finite_scale_index.L finite_scale_index.PadicLieComparison.Q Filter Topology
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open Lie (ProductFieldAutomorphism)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : HomogeneousMonomialCircuit} {E : DifferentialGeneratingSystem s D} {q c : transform_compatible s.s.N ℂ} {x y : complex_coordinate_condition D.n ℝ} {Z a z : complex_coordinate_condition s.s.N ℂ} {Λ : growth_subalgebra.IntegralLieBracketBasis s.l}
  {U : RootCorootAxioms D.n} {t : complex_coordinate_condition D.n ℤ} {N M : ℕ} {θ : transform_compatible D.n ℚ} {K : IntermediateField ℚ ℂ} {g : integral_matrix_polynomial_bound.IntegerRingDomain C s.s K N} {ξ : g.R →+* ℂ}
  {σ : ℂ ≃+* ℂ} {u : ℕ → transform_compatible D.n ℤ}

theorem eventually_fixes_filtration (f : FiniteDimensional ℚ K) (on : g.power_series_evaluation_condition ξ y E) (h : ∀ r, σ (ξ r) = ξ r) : ∀ b ∈ K, σ b = b := fun b m => by
  have : NumberField K := ⟨⟩
  obtain ⟨p, r, -, e⟩ := IsFractionRing.div_surjective (NumberField.RingOfIntegers K) (⟨b, m⟩ : K)
  have k := (g.all ξ).1 ⟨y, E, on⟩
  rw [show b = ξ (g.o p) / ξ (g.o r) by rw [k, k]; exact congrArg Subtype.val e.symm, map_div₀, h, h]
theorem sum_abs_log_finite_places_le (on : g.power_series_evaluation_condition ξ y E) (h : ∀ r, σ (ξ r) = ξ r) (e : σ (C.ζ 3) = C.ζ 3) : ∃ u, C.GaloisLevelCompatibility σ y y u := by
  obtain ⟨⟨x, u, m, c⟩, k⟩ := (C.ex 3 σ three_pos dvd_rfl e).imp_left (· y (zero_free_of_series_evaluation on).1)
  obtain ⟨mixed_anticommutator_eq_scaled_delta, x1, r, tendsto_inv_pow_at_top_zero, k⟩ := k y x u m c
  have n := (theta_coordinates_eq_ratios on).1
  have n' := mul_ne_zero tendsto_inv_pow_at_top_zero (σ.map_ne_zero_iff.2 n)
  obtain ⟨γ, l, rfl⟩ := ((def_100 C).sep x x1 y mixed_anticommutator_eq_scaled_delta).1 ⟨_, div_ne_zero n n', funext fun b => by
    rw [k, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← (g.fr _ _ _ on).2.2.1 b, map_mul, h, mul_left_comm r,
      mul_left_comm, div_mul_cancel₀ _ n']⟩
  exact ⟨_, ((fib_100.local_matrix_mul_vec_mem D (fib_100.graded_matrix_ring C) σ _ x u m).2.2.1 γ l).1⟩
theorem branched_fiber_of_left_mul {w} (a : ProductFieldAutomorphism s.H.L q) (f : RingBifiltration s.H s.μ q) (h : BranchedFiberData s (q * E) (q *ᵥ Z) w) : BranchedFiberData s E Z w := by
  refine ⟨a.1.mul_left_cancel (((show SemiconjBy _ _ _ from a.2 Z).pow_right 3).eq.trans (by rw [h.1, zero_mul, mul_zero])),
    h.2.mono fun z p => zero_free_translate_iff.1 ?_⟩
  have := zero_free_polydisc_of_bifiltration (zero_free_translate_iff.2 p) (eval_fixed_of_mem (exists_bounded_projective_scaling a)).1 (exists_nonzero_product_inv_mem f (analytic_at_det_of_entries (exists_bounded_projective_scaling a)))
  rwa [← mulVec_smul, ← mulVec_neg, ← Matrix.mul_assoc _ q, show ex s.H _ * q = q * ex s.H (-(z • Z)) by
    rw [ex, ex, mul_add, mul_add, add_mul, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, pow_two, pow_two, ← mul_assoc, a.2,
      mul_assoc _ q, a.2, mul_assoc], ← Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (analytic_at_det_of_entries (exists_bounded_projective_scaling a))] at this
theorem polynomial_subspace_galois (σ : ℂ ≃+* ℂ) (h : wit_100 s.H s.μ Λ Z) : wit_100 s.H s.μ Λ (σ ∘ Z) := fun i e => h i (σ.map_ne_zero_iff.1 e)
theorem automorphy_factor_comp_embedding (σ : ℂ ≃+* ℂ) (h : automorphy_factor_submodule s Λ a) : automorphy_factor_submodule s Λ (σ ∘ a) := fun Z l i w e => h _ (polynomial_subspace_galois σ.symm l) i w fun k => e (by
  have := congrFun (map_mul_vec_comp_eq_comp_mul_vec σ.toRingHom (ex s.H (-(σ.symm ∘ Z))) a) i
  rw [(g_of_lefschetz_and_symmetric_operators s).map_exp_sub_of_intertwines, show σ.toRingHom ∘ (-(σ.symm ∘ Z)) = -Z from funext fun j => by simp] at this
  exact this.trans ((congrArg σ k).trans (map_zero σ)))
theorem iterate_scalar_relation {S : DerivationEmbeddingInvariance} (exists_alg_equiv_of_fixed_values : unlikely_intersection_height_bound_3) (local_condition_of_not_dvd : fib_100.polynomial_analyticity_condition_1) (m : (S.C D).GaloisLevelCompatibility σ y y u) (T : D.ultrafilter_bounded U y) (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) :
    SiegelGeometry.F.prime_degree_bounds_map_cast_int_matrix ((S.C D).conjugate_orbit_condition σ u M) (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U y)) ⊆ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U y) := by
  obtain ⟨U', -, coeff_add_2, rk, -, h⟩ := (exists_alg_equiv_of_fixed_values S D σ y y u m).2.2 U T
  obtain ⟨⟨u', w, -⟩, -, -, k⟩ := fib_100.local_matrix_mul_vec_mem D (fib_100.graded_matrix_ring _) σ y y u m
  obtain rfl : U = U' := Submodule.eq_of_le_of_finrank_le (inf_eq_left.1 (Submodule.eq_of_le_of_finrank_le inf_le_left
    (fib_100.k D u u' w _ _ (inf_idem U ▸ ((fib_100.k D u u' w _ _ (local_condition_of_not_dvd D _ σ y u U m T)).2.1 _ _ coeff_add_2).1 :)).1)) rk.le
  rintro z ⟨_, ⟨β, b, x, n, rfl⟩, r⟩
  obtain ⟨x', n', v, mv, h⟩ := h x n
  obtain ⟨γ, l, e, c⟩ := h M M0
  obtain ⟨x₁, n₁, rfl⟩ := e.ge n'
  have := ((fib_100.local_matrix_mul_vec_mem D (fib_100.graded_matrix_ring _) σ _ _ v mv).2.2.1 _ (inv_mem l)).1
  rw [← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, inv_mul_cancel, analytic_on_complex_ball.P.one_matrix_action] at this
  obtain ⟨δ, d, _, rfl, rfl⟩ := ((k M x x₁ M0 lie_word_functional_list ⟨_, this, by
    simpa only [Units.inv_mul_cancel_left] using congruent_mul_left γ⁻¹.1 c⟩).2 _ z r).1 ⟨β, b, x, rfl, rfl⟩
  exact ⟨δ, d, _, n₁, rfl⟩
theorem subset_auxiliary_sequence_of_mem (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (coordinate_bound_of_growth : F.mv_polynomial_elimination_property) (T : D.ultrafilter_bounded U y) {B : Set (complex_coordinate_condition D.n ℝ)} (m : y ∈ B)
    (h : ∀ M, 0 < M → ∃ γ ∈ D.norm_kronecker_eq_mul M, B ⊆ arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U y) : B ⊆ D.analytic_sequence_of_auxiliary_hypotheses U y := by
  have f := (coordinate_bound_of_growth D U y T.1).1 {y} (Set.singleton_subset_iff.2 T.1.1) isCompact_singleton
  obtain ⟨Y, r⟩ : ∃ Y, ∀ M, 0 < M → ∃ γ ∈ D.norm_kronecker_eq_mul M, B ⊆ Y ∧ arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U y = Y := by
    by_contra! c
    choose M p k using c
    obtain ⟨γ, l, b⟩ := h _ (Finset.prod_pos fun a (_ : a ∈ f.toFinset) => p a)
    exact k _ γ (generated_le_of_subset (Finset.dvd_prod_of_mem _ (f.mem_toFinset.2 ⟨⟨γ, (mem_congruence_image_iff.1 l).1, rfl⟩, y, b m, rfl⟩)) l) b rfl
  have k := fun {M γ} (l : γ ∈ D.norm_kronecker_eq_mul M) => lie_compatible_arithmetic_action D D _ U y (ordered_family_iso_of_weighted_pullback (exists_intertwining_congruence_element l)) T.1
  simp only [show ∀ γ : matrix_transformation_group D.n, (exists_positive_trace_ratio (inv_height_bound_iff_mul_mem γ)).mulVec = arithmeticAction_1 γ from fun γ => funext (matrix_action_eq_arithmetic_action γ)] at k
  obtain ⟨δ, d, b, rfl⟩ := r 1 one_pos
  have c : FinitePrefixPermutation (fun _ => 1) U (U.map (inv_height_bound_iff_mul_mem δ).mulVecLin) := fun M p v n => by
    obtain ⟨γ, l, -, e⟩ := r M p
    exact ⟨γ.1 *ᵥ v, ((lie_normalizer_reduction_1 D _ _).2 ((k l).2.2.2.2 T)).2.2 _ _ (k d).1 ((k l).2.1.symm.trans (e.trans (k d).2.1)).le
      ⟨_, n, (fib_100.int_mul_vec_cast_rat _ _).symm⟩, fib_100.dvd_mul_vec_sub_1 (fib_100.is_symm_congr (mem_congruence_image_iff.1 l).2) v⟩
  rw [(k d).2.1, ← Submodule.eq_of_le_of_finrank_le (fun v n => fib_100.mem_scalar_extension_iff.1 (by
    simpa [fib_100.assemble_one_eq_one] using (fib_100.prefix_permutation_iff (.const 1)).1 c _ (fib_100.mem_scalar_extension_iff.2 n))) (Submodule.finrank_map_le _ U)] at b
  exact fun v n => ⟨(b n).1, sub_sub_sub_cancel_right v y _ ▸ sub_mem (b n).2 (b m).2⟩

theorem integer_ring_analytic_bound (exists_alg_equiv_of_fixed_values : unlikely_intersection_height_bound_3) (local_condition_of_not_dvd : fib_100.polynomial_analyticity_condition_1) (cartan_sum_bracket_generators : polynomial_family_property_1) (integral_projection_criterion : alg_of_size_of_invariant_siegel_quot) (symplectic_comparison_of_auxiliary_bounds : bounded_relation_of_valuation_cover) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (coordinate_bound_of_growth : F.mv_polynomial_elimination_property) (ta : bounded_witness_of_ad_mul_vec_eq_zero)
    (ln : zero_free_polydisc_criterion) (exists_integral_commutator_expansion : polynomial_valuation_test_1) (transform_polynomial_pair : local_bounded_lie_filtration_condition) (integral_and_residue_independent : exists_bifiltered_root_lattice_data) (gt : mem_growth_locus_iff_ad_zero_and_automorphy) (kt : matrix_vector_condition_of_zariski_density) (valuation_det_le_of_span : branched_fiber_eventual_transport) (S : DerivationEmbeddingInvariance) : even_theta_arithmetic_condition S := by
  intro D G complexity_select_option g hg ξ y E U t σ on ge hσ z hz
  have admissible_polynomial_family_estimate := G.matrix_specialization_of_nonzero_coord.2.2.2
  have p := zero_free_of_series_evaluation (s := G.toHomogeneousMonomialCircuit) on
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, Λ, A⟩ := integral_and_residue_independent D _ E y p U t ge
  have bracket_quadratic_form_le := valuation_transform_of_mem_group_1 bracket_quadratic_form_le
  refine (exists_matrix_kernel_witness gt A bracket_quadratic_form_le.1).2 ⟨?_, ?_⟩
  · obtain ⟨θ, N, -, T⟩ := (ta D).choose_spec y p.1 t (∑ i, (t i).natAbs) (fun i => by
      rw [Int.abs_eq_natAbs]; exact_mod_cast Finset.single_le_sum (f := fun i => (t i).natAbs) (by simp) (Finset.mem_univ i)) (exists_bounded_annihilating_polynomials ge)
    obtain ⟨f, c, -, -, e, k⟩ := exists_rational_intertwiner_of_weight_vanishing T p (exists_bounded_annihilating_polynomials ge)
    have hK := eventually_fixes_filtration admissible_polynomial_family_estimate.fin.2.1 on hσ
    obtain ⟨u, m⟩ := sum_abs_log_finite_places_le on hσ (hK _ admissible_polynomial_family_estimate.fin.2.2)
    obtain ⟨u', w, -⟩ := (fib_100.local_matrix_mul_vec_mem D (fib_100.graded_matrix_ring _) σ y y u m).1
    obtain ⟨Q, rfl⟩ := Algebra.adjoin_singleton_eq_range_aeval ℚ (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) ▸ T.2.1
    have indexed_univariate_polynomial : σ.toRingHom.comp ξ = ξ := RingHom.ext hσ
    have := analytic_growth_of_local_bounds p (e.symm.trans (admissible_polynomial_family_estimate.exists_independent_descent g hg g hg σ N _ _ ξ ξ y y E E E E u u c hK T.1 m (f.symm ▸ m) ((fib_100.transcendence_basis_specialization_step D u u' w).2.2.2 _ _ Q
      ((fib_100.transcendence_basis_specialization_step D u u' w).1 _ _ ⟨1, t, t, one_pos, by simp, by simp, fun N p i => cartan_sum_bracket_generators D _ σ y u m t (exists_bounded_annihilating_polynomials ge) N i p⟩).2.2.2.2.1)
      on (f.symm ▸ on) (indexed_univariate_polynomial.symm ▸ on) (f.symm ▸ indexed_univariate_polynomial.symm ▸ on) e))
    have h := (k z).1 ((exists_matrix_kernel_witness gt A bracket_quadratic_form_le.1).1 hz).1
    rw [sub_mulVec, sub_eq_zero, one_mulVec] at h
    rw [k, sub_mulVec, sub_eq_zero, one_mulVec, this]
    exact (map_mul_vec_comp_eq_comp_mul_vec σ.toRingHom c z).trans (congrArg _ h)
  have hτ : ∀ r, σ.symm (ξ r) = ξ r := fun r => σ.symm_apply_eq.2 (hσ r).symm
  have ζ := eventually_fixes_filtration admissible_polynomial_family_estimate.fin.2.1 on hτ _ admissible_polynomial_family_estimate.fin.2.2
  obtain ⟨u, m⟩ := sum_abs_log_finite_places_le on hτ ζ
  obtain ⟨V, -, T, e⟩ := (lie_normalizer_reduction_1 D U y).1 (lie_compatible_of_small_range ge.1)
  obtain ⟨f1, -, f2⟩ := transform_polynomial_pair D _ U t y Λ _ A
  have r1 := map_aeval_matrix bracket_quadratic_form_le σ.symm.toRingHom
  have r2 := induced_homology_map definable_formula_exists_arrays σ.symm.toRingHom
  have add_le_mul_add_div := map_mul_vec_comp_eq_comp_mul_vec σ.symm.toRingHom q
  generalize q.map σ.symm.toRingHom = r at r1 r2 add_le_mul_add_div
  have p' := zero_free_polydisc_of_bifiltration p r1.1 r2
  have i : ∀ v : complex_coordinate_condition G.s.N ℂ, σ.symm.toRingHom ∘ σ ∘ v = v := fun v => funext fun j => σ.symm_apply_apply _
  have affine_lie_morphism_of_torsion_fixed : BoundedLieFiltration G.toHomogeneousMonomialCircuit Λ (r * E) ⊆ D.analytic_sequence_of_auxiliary_hypotheses U y := e ▸ subset_auxiliary_sequence_of_mem lie_normalizer_reduction_1 lie_compatible_arithmetic_action coordinate_bound_of_growth T ⟨0, fun _ b => (b rfl).elim, p'⟩ fun M M0 => by
    have M0 : 0 < 3 * M := by omega
    have lie_word_functional_list := dvd_mul_right 3 M
    have b := ((S.C D).base _ M0 lie_word_functional_list).1
    refine (exists_integral_commutator_expansion D _ _ y p' Λ (3 * M) V y T.1 fun Z w' l L' => ?_).imp fun γ => .imp_left fun h => generated_le_of_subset (dvd_mul_left M 3) h
    obtain ⟨w, L⟩ := ((ln D _ _ y A.2.1).2.2.2.2 _ (ad_cube_eq_zero (polynomial_subspace_galois σ l))).1
    have v : q *ᵥ q⁻¹ *ᵥ (σ ∘ Z) = σ ∘ Z := by rw [mulVec_mulVec, mul_nonsing_inv _ (analytic_at_det_of_entries bracket_quadratic_form_le), one_mulVec]
    exact (valuation_det_le_of_span D _ _ _ _ g ξ y E _ u _ _ _ w w' complexity_select_option M0 lie_word_functional_list on hτ ζ m ((symplectic_comparison_of_auxiliary_bounds D _ _ _ _ M0 lie_word_functional_list b _).1 (integral_projection_criterion D _ _ _ _ M0 lie_word_functional_list b V y T.1).1.1)
      (branched_fiber_of_left_mul bracket_quadratic_form_le.1 definable_formula_exists_arrays (v.symm ▸ L)) (branched_fiber_of_left_mul r1.1 r2 (((add_le_mul_add_div _).trans ((congrArg _ v).trans (i Z))).symm ▸ L')) (L.2.mono fun z h =>
        ⟨1, one_mem _, _, e.ge (f1 ⟨_, polynomial_subspace_smul_1 (polynomial_subspace_galois σ l) z, h⟩), (analytic_on_complex_ball.P.one_matrix_action _).symm⟩)).mono fun z h => iterate_scalar_relation exists_alg_equiv_of_fixed_values local_condition_of_not_dvd m T M0 lie_word_functional_list h
  have := automorphy_factor_comp_embedding σ (kt G.toHomogeneousMonomialCircuit Λ (q * r⁻¹) {Z | wit_100 G.H G.μ Λ Z ∧ ∃ Z', wit_100 G.H G.μ Λ Z' ∧ RingBifiltration G.H G.μ (ex G.H (-Z') * (q * r⁻¹) * ex G.H Z)}
    (siegel_arithmetic_action_mul bracket_quadratic_form_le (eval_fixed_of_mem r1)).1 (fun _ h => h) (fun P h Z l => ?_) (r *ᵥ z) (by
      rw [mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ (analytic_at_det_of_entries r1)]; exact (mem_image_iff_mul_vec_mem A bracket_quadratic_form_le.1).1 hz))
  · rw [← i z, add_le_mul_add_div] at this
    exact (funext fun j => σ.apply_symm_apply _ : σ ∘ σ.symm.toRingHom ∘ (q *ᵥ σ ∘ z) = _) ▸ this
  obtain ⟨⟨w, L⟩, o⟩ := (ln D _ _ y p').2.2.2.2 _ (ad_cube_eq_zero l)
  have := congrFun ((AnalyticOnNhd.eval_linearMap (LinearMap.toSpanSingleton ℂ _ Z) P).eq_of_eventuallyEq analyticOnNhd_const
    ((L.2.and ((tendsto_nhdsWithin_iff.2 ⟨tendsto_sub_nhds_zero_iff.1 ((o w L).2.trans_tendsto tendsto_id), L.2.mono fun z h =>
      affine_lie_morphism_of_torsion_fixed ⟨_, polynomial_subspace_smul_1 l z, h⟩⟩).eventually f2)).mono fun z ⟨b, Z', l', b'⟩ => h (z • Z) ⟨polynomial_subspace_smul_1 l z, Z', l', ?_⟩)) 1
  · simpa using this
  obtain ⟨f, -, k, v⟩ := exists_filtered_automorphism (zero_free_translate_iff.2 b) (zero_free_translate_iff.2 b')
  rwa [← mul_assoc, analytic_growth_of_local_bounds p (q := ex G.H (-Z') * q) (c := f * ex G.H (-(z • Z)) * r) (by simp only [Matrix.mul_assoc]; exact v),
    mul_nonsing_inv_cancel_right _ _ (analytic_at_det_of_entries r1), mul_assoc, (g_of_lefschetz_and_symmetric_operators _).ex_mul_ex_eq_one_of_add_eq_zero (polynomial_subspace_smul_1 l z), mul_one]

end finite_scale_index.PadicLieComparison.PolynomialSpan_3
