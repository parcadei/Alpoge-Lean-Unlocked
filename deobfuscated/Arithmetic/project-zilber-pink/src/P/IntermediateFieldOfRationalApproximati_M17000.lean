import P.JacobianMatrixIdentity_M99015
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.IntermediateFieldDescent_M98796
import P.UniformPrimeMatrixOfIntegral_M31920
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.auxiliary_matrix_minor
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.MonotoneOrbitBounds finite_scale_index.RankedValueSpace.BoundedLieFiltration finite_scale_index.RankedValueSpace.K Filter Topology
open finite_scale_index.RankedValueSpace.A hiding finsupp_weight_bound
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open MvPolynomial (eval aeval)
theorem intermediate_field_of_rational_approximation (ty : matrix_ideal_condition_2) (nat : matrix_ideal_condition_1) (fb : ideal_condition) (weighted_projectors_mul_inverse : growth_subalgebra.valuative_ideal_condition) (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (red : RankedValueSpace.prime_integral_condition) (pow_100 : valuation_reduction_principle) (fd : F.multivariate_polynomial_hypothesis_2) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy)
    (rk : RationalBoxApproximation.analytic_derivation_condition_2) : field_extension_property_4 := by
  intro grp rat integral_prime_property_1 exists_congruent_lift_of_small_coordinates analytic_condition_of_extension analytic_bound_of_commutator_expansion _ witt_period_evaluation pos line bal number_field_subextension_condition_holds_1 polynomial_comparison_bound D C g s
  obtain ⟨c1, c0, h1⟩ := uniform_prime_matrix_of_integral ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red D C g s
  obtain ⟨c2, -, h2⟩ := grp D C g s
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, h3⟩ := rat D C g s
  obtain ⟨integer_ring_criterion_of_saturation, -, h4⟩ := integral_prime_property_1 D C g s
  obtain ⟨curve_point_bound_of_auxiliary_bounds, -, h5⟩ := pos D C g s
  obtain ⟨valuation_extension_of_approximation, -, abv_100⟩ := line D C g s
  obtain ⟨polynomial_reduction_of_finite_count, -, h7⟩ := bal D C g s
  refine ⟨c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + curve_point_bound_of_auxiliary_bounds + valuation_extension_of_approximation + polynomial_reduction_of_finite_count, by omega, fun p _ e q l U t Λ P b γ η j ge ad bs pp _ us => ?_⟩
  classical
  have E := h1 p e q (by omega)
  obtain ⟨-, r1, -⟩ := h3 p e q (by omega) P b γ bs
  have galois_valuation_estimate := (h4 p e q (by omega)).1
  obtain ⟨-, eq_zero_of_power_sums_eq_of_norm_gt, power_sum_comparison⟩ := h5 p e q (by omega)
  obtain ⟨affine_lie_morphism_of_torsion_fixed, exists_finite_level_representatives⟩ := lie_representation_of_analytic_parametrization E bs
  have pair_eq_code_of_equality := (power_sum_comparison P 1 affine_lie_morphism_of_torsion_fixed).1 _ _ _ _ exists_finite_level_representatives
  rw [inv_one, Matrix.one_mul] at pair_eq_code_of_equality
  obtain ⟨fl, mollify_support_and_fderiv, -⟩ := analytic_bound_of_commutator_expansion D e.toHomogeneousMonomialCircuit U t P.y Λ P.E ⟨ge, pair_eq_code_of_equality, ad⟩
  obtain ⟨i, G, gi, bounded_aeval_int⟩ := h7 p e q (by omega) P 1 affine_lie_morphism_of_torsion_fixed
  obtain ⟨J, complex_sequence_estimate, rfl⟩ := E.exists_simultaneous_valuation_decomposition.1 ((r1 η j pp.1).2 pp.2.1).1
  have combine_residue_coordinates_with_add_hom : ∀ n, J ^ n * J⁻¹ ^ n = 1 ∧ valuation_transform_condition e.H ⊤ (J ^ n) ∧ valuation_transform_condition e.H ⊤ (J⁻¹ ^ n) := fun n =>
    have u := (E.algebraic_adjoin_of_dimension_gap (.id _) (pow_mem complex_sequence_estimate n)).1
    inv_pow' J n ▸ ⟨mul_nonsing_inv _ (analytic_at_det_of_entries u), u, eval_fixed_of_mem u⟩
  have st : ∀ n, 0 < n → RationalBoxApproximation P (η ^ n) (bounded_weighted_family_estimate e J ^ n) := fun n h => by
    induction n, h using Nat.le_induction with
    | base => simpa using pp.1
    | succ n _ ih => rw [pow_succ, pow_succ]; exact ((r1 _ _ ih).1 _ _ pp.1).1
  have : ∀ a b, (p : e.W) ∣ ((J - 1) ^ e.s.N) a b := fun a b => Ideal.mem_span_singleton.1 (E.homogeneous_relation_matrix ▸ fun u => by
    have := pp.2.2 a b
    rw [← map_one (bounded_weighted_family_estimate e), ← map_sub, ← map_pow] at this
    exact this.not_ge ((map_one e.v.ν).ge.trans (eval_eq_zero_iff_dvd.1 ((u.map e.ι).dvd (a := 1)))))
  choose M₀ m0 using this
  choose M₁ m1 using exists_universal_support_polynomial (M := of M₀) (Matrix.ext m0)
  obtain ⟨ε, ε0, h_loc_22067, M, hM⟩ : ∃ ε : ℕ → ℕ, (∀ n, 0 < ε n) ∧ StrictMono ε ∧ ∃ M : ℕ → transform_compatible e.s.N e.w.V, ∀ n,
      1 + (p : e.w.V) ^ (n + 2) • M n = (J⁻¹ ^ ε n).map e.ι := ⟨fun n => p ^ (n + 1 + e.s.N * (n + 1 + 1)), fun _ => pow_pos prod_vars_is_homogeneous.pos _,
    fun a b h => Nat.pow_lt_pow_right prod_vars_is_homogeneous.one_lt (by nlinarith), fun n => (-(M₁ (n + 1) * J⁻¹ ^ p ^ (n + 1 + e.s.N * (n + 1 + 1)))).map e.ι,
    fun n => by
      have := (combine_residue_coordinates_with_add_hom (p ^ (n + 1 + e.s.N * (n + 1 + 1)))).1
      rw [m1, add_mul, one_mul, smul_mul_assoc] at this
      conv_rhs => rw [eq_sub_of_add_eq this]
      exact Matrix.ext fun a b => by simp [one_apply, apply_ite e.ι, sub_eq_add_neg]⟩
  have h_loc_15346 := (E.K ⊤).g_of_lefschetz_and_symmetric_operators _ _ E.v.2 (Ideal.mem_span_singleton_self _)
  have exists_spanning_field_generators := L.lie_compatible_of_small_range ge.1
  obtain ⟨N, exi_145⟩ := (count_le_succ_height_mul_pi D U P.y exists_spanning_field_generators).1
  obtain ⟨v, complex_coordinate_components⟩ := ((count_le_succ_height_mul_pi D U P.y exists_spanning_field_generators).2.1 N).1 exi_145
  obtain ⟨c, PP, cp, pow_100⟩ := pow_100 D
  have fin := PP.finite_toSet.biUnion fun P' _ => fd D P' c N cp
  have lv : multivariate_polynomial_analytic_hypothesis.Ari_100 p 3 := ⟨three_pos, dvd_rfl, K.curve_point_vanishing_of_fiber_hypotheses E.binary_cubic_covariant_holds⟩
  have lc : ∀ {Λ} {Z : complex_coordinate_condition e.s.N e.w.V}, wit_100 e.H e.μ Λ Z → wit_100 e.H e.μ Λ (e.w.V.subtype ∘ Z) := fun h i n => h i fun z =>
    n (congrArg Subtype.val z)
  have ln : ∀ {Λ} {Z : complex_coordinate_condition e.s.N e.w.V}, wit_100 e.H e.μ Λ Z → valuation_transform_condition e.H ⊤ (ex e.H Z) ∧ valuation_transform_condition e.H ⊤ (ex e.H (-Z)) ∧ ex e.H Z * ex e.H (-Z) = 1 ∧
      commuting_span_involution_bound e (ex e.H Z) = ex e.H (e.w.V.subtype ∘ Z) ∧ commuting_span_involution_bound e (ex e.H (-Z)) = ex e.H (-(e.w.V.subtype ∘ Z)) := fun h =>
    ⟨adjoin_eq_top_of_cover (h_loc_15346.extension_condition_of_polynomial_subspace h), adjoin_eq_top_of_cover (h_loc_15346.extension_condition_of_polynomial_subspace fun i n => h i (neg_ne_zero.1 n)), mul_eq_one_comm.1 (h_loc_15346.ex_mul_ex_eq_one_of_add_eq_zero h), h_loc_15346.map_exp_sub_of_intertwines _ _, h_loc_15346.map_exp_sub_of_intertwines _ _⟩
  obtain ⟨n, n', lt, Z₀, t₀, z0, t0, H⟩ := exists_rescaled_parameter_bounds number_field_subextension_condition_holds_1 E.v h_loc_15346 Λ G gi M (fun n => (hM n).symm ▸ map_aeval_matrix (combine_residue_coordinates_with_add_hom _).2.2 _) fun I => by
    choose R tendsto_inv_pow_at_top_zero r using rel (C := C) rk i I
    refine ⟨∏ V ∈ fin.toFinset, R V, Finset.prod_ne_zero_iff.2 fun V _ => tendsto_inv_pow_at_top_zero V, fun n Z ev z d f => ?_⟩
    rw [hM] at f
    have s := st _ (ε0 n)
    have ga := eventual_transform_mem_fiber s.1
    obtain ⟨d', β, cd, hk, k, exists_finite_level_representatives⟩ : ∃ d β, Nat.Coprime d p ∧ WeightedPullbackData D D d β ∧ skew_adjoint_of_hermitian_contraction p β * η ^ ε n ∈ exists_subgroup_matrix_decomposition D p 3 ∧ ∃ P' ∈ PP, D.CompatibleValuationFamily P' c (trdeg_of_independent_coordinate_polynomials β P.y) := by
      obtain ⟨-, d, α, cd, u, k⟩ := (h2 p e q (by omega)).2.2.1 _ ga
      obtain ⟨γ', g, P', m, r⟩ := pow_100 _ ((exists_left_inverse_pullback u).2.1.2 _ pair_eq_code_of_equality.1)
      exact ⟨1 * d, _, (one_mul d).symm ▸ cd, weighted_pullback_comp (exists_intertwining_congruence_element g) (exists_left_inverse_pullback u), by
        rw [local_matrix_map_mul, mul_assoc, ← inv_skew_adjoint_eq u]; exact mul_mem_matrix_set (mem_third_level_of_subspace_divisor E.binary_cubic_covariant_holds (adjoint_mem_divisor_data g)) k, P', m, by rw [action_iff_mul_action, matrix_action_eq_arithmetic_action]; exact r⟩
    obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, -⟩ := L.group_module_condition_2 D D β U P.y (Q.ordered_family_iso_of_weighted_pullback hk) exists_spanning_field_generators
    have am : D.SmallRangeSequence (U.map β.mulVecLin) (trdeg_of_independent_coordinate_polynomials β P.y) := ⟨n1.1, n1.2.1, map_mem_of_generators_mem β ge.1.2.2⟩
    have h_loc_24047 : AffineLieMorphism (P.exists_congruent_factor (η ^ ε n)) 1 := by
      obtain ⟨-, ⟨h, m, -, f, mk⟩, -⟩ := bs
      obtain ⟨c, G, x, monodromy_sup⟩ := E.monodromy_sup mk
      obtain ⟨⟨c', x', h', a⟩, b⟩ := E.hk P c _ _ monodromy_sup.2.1 _ s.1
      obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := b _ _ _ a
      obtain ⟨w, j, G', rfl, derivation_coordinate_eq_sum, h_arg_6387⟩ := E.multilinear_product_transform monodromy_sup s.1 a
      obtain rfl := (E.etale_solution_reindex_iff a h_arg_6387.2.1 IsBoundedIndependentPresentation.exists_root_reflection_matrix).2
      obtain ⟨h, m', rfl⟩ := E.exists_simultaneous_valuation_decomposition.1 m
      rw [← map_mul] at a ad_mul_vec_eq_inclusion_mul_ad_mul_projection
      exact ⟨isUnit_one, c', _, (h * j).map e.ι, (map_aeval_matrix (E.algebraic_adjoin_of_dimension_gap (.id _) (mul_mem m' derivation_coordinate_eq_sum)).1 _).1, fun u v o => Subtype.ext (ring_bifiltration_of_mul_right (k := arithmetic_analytic_parametrization_base_change e (bounded_weighted_family_estimate e (h * j))) mul_106
        (analytic_at_det_of_entries (E.algebraic_adjoin_of_dimension_gap (e.K.subtype.comp e.W.subtype) (adjoin_range_comp_eq_top shifted_commutator_sandwich_eq_zero)).1).isRegular (by rw [← ad_mul_vec_eq_inclusion_mul_ad_mul_projection]; exact induced_homology_map f e.K.subtype) u v o), by rwa [one_mul]⟩
    have rp' : LieRepresentationData 3 1 (P.exists_congruent_factor (η ^ ε n)) (trdeg_of_independent_coordinate_polynomials β P.y) (P.E * intermediate_field_of_polynomial_hypotheses β⁻¹) := ⟨one_mem_matrix_set, skew_adjoint_of_hermitian_contraction p β * (P.a * η ^ ε n), by rwa [bs.1, one_mul], by
      rw [mul_one]; exact eq_limit_of_normalized_gap _ cd hk⟩
    choose Y hY using d
    have y : wit_100 e.H e.μ Λ ((p : e.w.V) • Y) := fun i n => z i (hY i ▸ mul_ne_zero (pow_ne_zero 2 ad_sq_sub_two_i_smul_ad_eq_zero) (right_ne_zero_of_mul n))
    have cont_diff_at_smul_fderiv_apply : ∀ {Z : complex_coordinate_condition e.s.N e.w.V}, wit_100 e.H e.μ Λ Z → (∀ i, (p : e.w.V) ∣ Z i) → WeightedIrreducibilityBounds e 1 (e.w.V.subtype ∘ Z) := fun h d =>
      ⟨(pow_three _).trans ((h_loc_15346.map e.w.V.subtype).exi_200 (lc h) (lc h) (lc h)), fun i => (eval_eq_zero_iff_dvd.1 (d i)).trans_eq (valuation_aeval_le_height_pow.trans (pow_one _).symm)⟩
    have auxiliary_polynomial_substitution_1 := cont_diff_at_smul_fderiv_apply y fun i => dvd_mul_right _ _
    obtain ⟨T, exists_coordinate_slice_degree_lt_three⟩ := ((power_sum_comparison _ 1 h_loc_24047).2 _ (cont_diff_at_smul_fderiv_apply z fun i => hY i ▸ (dvd_pow_self _ two_ne_zero).mul_right _)).1
    obtain ⟨y', F', aeval_eq_zero_iff_of_prime_relation⟩ := (eq_zero_of_power_sums_eq_of_norm_gt 3 1 _ _ _ lv rp').2.1 T exists_coordinate_slice_degree_lt_three.1.1 (let ⟨_, _, _, _, _, _, a, _⟩ := exists_compatible_etale_solution exists_coordinate_slice_degree_lt_three.1; a.2.1)
    obtain ⟨w, lw⟩ := ((analytic_condition_of_extension D _ _ _ ((power_sum_comparison _ 1 h_loc_24047).1 _ _ _ _ rp')).2.2.2.2 _ auxiliary_polynomial_substitution_1.1).1
    obtain ⟨i₀, -, li⟩ := abv_100 p e q (by omega) 3 1 _ 1 _ _ _ w lv h_loc_24047 rp' auxiliary_polynomial_substitution_1 lw
    choose S s1 s2 using fun a => li 1 (C.θ 3 · a) ⟨(C.base 3 three_pos dvd_rfl).1.integral_of_derivation_valuation_bounds a, fun y _ => (Q.theta_value_le_factorial_bound e.v y a).trans_eq (pow_one _).symm,
      fun _ _ _ _ s h => (congrFun h a).trans (by simp)⟩
    obtain ⟨h_le_7084, v1⟩ := Q.exists_power_series_eval_prime_pow witt_period_evaluation e.toLoc 0
    replace s2 := fun a => s2 a h_le_7084 T y' F' (by
      rwa [show (h_le_7084 .X).1 • e.w.V.subtype ∘ ((p : e.w.V) • Y) = e.w.V.subtype ∘ Z from funext fun i =>
        show (h_le_7084 .X).1 * ((p : e.w.V) * Y i).1 = (Z i).1 by rw [v1, hY, zero_add, pow_one, sq, mul_assoc]; rfl]) aeval_eq_zero_iff_of_prime_relation
    have ws : ∀ᶠ z in 𝓝 (0 : ℂ), w z ∈ D.analytic_sequence_of_auxiliary_hypotheses (U.map β.mulVecLin) 0 := lw.2.mono fun a u => (power_growth_estimate_of_le_pow.trans (eq_of_bottom_sequence am)).subset
      ⟨trdeg_of_independent_coordinate_polynomials β⁻¹ (w a), fl ⟨_, fun i n => lc y i (right_ne_zero_of_mul n), zero_free_polydisc_zero_iff.1 ((analytic_condition_of_extension D _ _ _ (zero_free_polydisc_zero_iff.2 u)).2.2.2.1 _ _
        (ex e.H (-(a • e.w.V.subtype ∘ ((p : e.w.V) • Y))) * P.E) (exists_left_inverse_pullback hk) (by
        rw [inv_one, Matrix.one_mul]; exact Matrix.mul_assoc _ _ _))⟩, (action_iff_mul_action _ _ _).symm.trans (by rw [mul_inv_eq_one_of_weighted_pullback hk, trace_one_ne_zero_of_finite_extension])⟩
    have t0 := (s2 i₀).1.2.1
    have has_lift := initial_term_mem_subspace (e := e.toLoc) (Λ := ⊤) (w := fun k => p * ev (.X k)) fun _ _ => trivial
    obtain ⟨t1, t2⟩ := bounded_aeval_int ev (T.exists_fraction_of_adjoin_eq (bounded_weighted_family_estimate e (J⁻¹ ^ ε n))) y' (arithmetic_analytic_parametrization_base_change e (bounded_weighted_family_estimate e (J⁻¹ ^ ε n)) * F') ⟨by
      have := (galois_valuation_estimate _ _ s.2.2).2.2.2.1 (bounded_weighted_family_estimate e (J⁻¹ ^ ε n))
      rw [fraction_action_mul, ← map_pow, ← map_mul, mul_eq_one_comm.1 (combine_residue_coordinates_with_add_hom _).1, map_one, fraction_at_one_eq_self] at this
      exact E.trans (galois_valuation_estimate _ _ this).1 ((galois_valuation_estimate _ _ exists_coordinate_slice_degree_lt_three.1).2.2.2.1 _), by
      have := zero_free_polydisc_zero_iff.1 ((analytic_condition_of_extension D _ _ _ (zero_free_polydisc_zero_iff.2 exists_coordinate_slice_degree_lt_three.2)).2.1 (commuting_span_involution_bound e _) (map_aeval_matrix (siegel_arithmetic_action_mul (siegel_arithmetic_action_mul (ln has_lift).2.1 (map_aeval_matrix (combine_residue_coordinates_with_add_hom _).2.2 _)) (ln z).1) _).1 (induced_homology_map f _))
      have id : commuting_span_involution_bound e (ex e.H (-exists_map_of_aeval_eq_zero_iff e.toLoc fun k => p * ev (.X k)) * (J⁻¹ ^ ε n).map e.ι * ex e.H Z) * ex e.H (-(e.w.V.subtype ∘ Z)) =
          ex e.H (-(e.w.V.subtype ∘ exists_map_of_aeval_eq_zero_iff e.toLoc fun k => p * ev (.X k))) * arithmetic_analytic_parametrization_base_change e (bounded_weighted_family_estimate e (J⁻¹ ^ ε n)) := by
        rw [← (ln z).2.2.2.2, ← map_mul, mul_assoc, (ln z).2.2.1, mul_one, map_mul, (ln has_lift).2.2.2.2]
        rfl
      rw [inv_one, Matrix.one_mul] at this
      rw [inv_one, Matrix.one_mul, show (∑ k, ((p : ℂ) * (ev (.X k)).1) • Pi.single (e.s.low k).1 1 : complex_coordinate_condition e.s.N ℂ) = _ from
        embeddings_eq_of_discriminant (e := e.toLoc) (lc has_lift) fun k => congrArg Subtype.val (initial_term_low_apply (w := fun k => p * ev (.X k)) k).symm]
      exact ⟨this.1, (congrArg (integral_matrix_polynomial_bound.Frame e.s T.y) ((Matrix.mul_assoc _ _ _).symm.trans ((congrArg (· * T.E) id).trans
        (Matrix.mul_assoc _ _ _)))).mp this.2⟩⟩ ⟨one_mem_matrix_set, aeval_eq_zero_iff_of_prime_relation.2.imp fun a u => ⟨u.1, monic_plane_model_of_generators u.2 _⟩⟩
    rw [map_prod]
    refine Finset.prod_eq_zero (fin.mem_toFinset.2 (exists_finite_level_representatives.elim fun P' u => Set.mem_biUnion u.1 ⟨den E.binary_cubic_covariant_holds complex_coordinate_components hk cd ga k fun a m => ?_, _, u.2, n1⟩))
      ((congrArg (eval · _) (funext fun j => (t2 _).symm)).trans (r _ _ am (polynomial_bound_by_sixth_power.trans (mollify_support_and_fderiv.symm.trans (Nat.card_congr ?_))) _ t1 fun F m s s0 => ?_))
    · induction ε n with
      | zero => rw [pow_zero, one_mulVec]; exact Submodule.subset_span ⟨a, m, rfl⟩
      | succ k ih =>
        rw [pow_succ', ← mulVec_mulVec]
        exact Submodule.span_le (p := (Submodule.span (EventuallyRingHom p) (isa_101 p '' (U : Set (complex_coordinate_condition D.n ℚ)))).comap η.mulVecLin).2
          (Set.forall_mem_image.2 fun a m => us a m) ih
    · exact ((e.s.low.subtypeEquiv (q := fun a => e.H.wt a.1 ∈ Λ) fun _ => Iff.rfl).trans ((Equiv.subtypeSubtypeEquivSubtypeInter _
        (e.H.wt · ∈ Λ)).trans (Equiv.subtypeEquivRight fun _ => and_congr_left' (neg_bifiltration_iff_entries_vanish (e := e.toLoc)).symm))).symm
    have := Q.rel h_le_7084 s1 (.X i₀ * aeval (fun a => .C (s * C.θ 3 y' i₀) * .X a) F) (ws.mono fun a u => by
      rw [map_mul, MvPolynomial.eval_X, prime_power_condition_of_eigenvalue_bound]
      by_cases z : C.θ 3 (w a) i₀ = 0
      · simp [z]
      · exact mul_eq_zero_of_right _ (m _ ⟨_, div_ne_zero (mul_ne_zero s0 t0) z, w a, u, fun b => by simp; ring⟩))
    simp only [← fun a => (s2 a).2] at this
    rw [map_mul, MvPolynomial.eval_X, prime_power_condition_of_eigenvalue_bound, pow_one, div_self t0, one_mul] at this
    refine (congrArg (eval · F) (funext fun a => ?_)).trans this
    simp [mul_assoc, mul_div_cancel₀ _ t0]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (h_loc_22067 lt)
  have matrix_intertwines_complexification : e.C (bounded_weighted_family_estimate e J) ^ (m + 1) = commuting_span_involution_bound e ((J ^ (m + 1)).map e.ι) := (map_pow ((arithmetic_analytic_parametrization_base_change e).comp (bounded_weighted_family_estimate e)) J _).symm
  refine ⟨m + 1, m.succ_pos, polynomial_comparison_bound e.toHomogeneousMonomialCircuit Λ _ _ (matrix_intertwines_complexification ▸ (map_aeval_matrix (map_aeval_matrix (combine_residue_coordinates_with_add_hom _).2.1 _) _).1) (fun _ => id) fun P h => exists_linear_map_of_period_uniformization z0 t0 P fun Z z d => ?_⟩
  obtain ⟨Z', W, z', w, f, f'⟩ := H Z z d
  rw [hM] at f f'
  have u := analytic_at_det_of_entries (siegel_arithmetic_action_mul (siegel_arithmetic_action_mul (ln w).2.1 (map_aeval_matrix (combine_residue_coordinates_with_add_hom (ε n')).2.2 e.ι)) (ln z').1)
  refine h _ ⟨lc z, _, lc z', ?_⟩
  rw [matrix_intertwines_complexification, ← (ln z).2.2.2.1, ← (ln z').2.2.2.2, ← map_mul, ← map_mul, ← nonsing_inv_mul_cancel_left _ (_ * _) u]
  refine induced_homology_map (exists_leibniz_correction (exists_nonzero_product_inv_mem f' u) ?_) _
  rwa [← mul_assoc, ← mul_assoc, mul_assoc _ (ex _ Z'), (ln z').2.2.1, mul_one, mul_assoc (ex _ _), ← Matrix.map_mul, hm, add_assoc, pow_add,
    mul_assoc (J⁻¹ ^ _), mul_eq_one_comm.1 (combine_residue_coordinates_with_add_hom _).1, mul_one]
end finite_scale_index.PadicLieComparison.auxiliary_matrix_minor
