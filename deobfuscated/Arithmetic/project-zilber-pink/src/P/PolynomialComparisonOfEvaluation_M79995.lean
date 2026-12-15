import P.AnalyticReductionOfAlgebraicBounds_M62738
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M23218
import P.PadicComplexValuationPartialDeriv_M51934
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.U
open Matrix Filter Topology W.IntegralPolynomials_2 polynomial_differential_condition_15.A
open MvPolynomial (eval X aeval)
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation exi_130 stacked_period_matrix disjoint_average_norm_dist_bounds nondegenerate_matrix_conditions_hold number_field_evaluation_estimate HomogeneousEliminationData FiniteRelationWitnesses)
open W (bifiltration_and_deriv_compatibility_of_over ThetaLevelHypotheses valuative_differential_condition Int differential_anticommutes_with_action bounded_presentation_embedding)
open analytic_on_complex_ball (sum_100 local_parameter)
open polynomial_differential_condition_15 (field_range_le_of_ratios_generate characteristic_locus)
open polynomial_differential_condition_15.K (ConvexCoordinateChart)
open H (inner_product_bound_pos_2)
open is_adjoint_weight_basis.PolynomialRelations_8 (filtered_section_one_iff algebraic_adjoin_of_dimension_gap)
theorem polynomial_comparison_of_evaluation (bounded_aeval_int : PolynomialMethods.FiniteVariableFamily.absolute_value_hypothesis) (pow_100 : PolynomialMethods.FiniteVariableFamily.valuation_reduction_principle) (lw : PolynomialMethods.FiniteVariableFamily.smoothness_condition) (fl : SiegelGeometry.zilber_pink_height_bound_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (exists_integral_commutator_expansion : polynomial_differential_condition_15.unit_valuation_locus_realization) (mu : polynomial_substitution_condition_7) (paired_splitting_comparison : multivariate_polynomial_substitution_condition) (recursive_bound_iff_norm_le : polynomial_specialization_hypothesis_2) (fg : is_adjoint_weight_basis.differential_integrality_1)
    (differential_system_pairing : polynomial_restriction_condition_1) (bp : uniform_section_norm_bound_condition) (pr : minor_vanishing_differential_condition) : multivariate_specialization_condition_2 := fun g => by
  obtain ⟨M₀, m0, lv⟩ := lw g
  obtain ⟨M₁, m1, mu⟩ := mu g
  obtain ⟨M₂, dot_product_singleton_words, recursive_bound_iff_norm_le⟩ := recursive_bound_iff_norm_le g
  refine ⟨M₀ * M₁ * M₂, by positivity, fun M M0 exists_monic_division_degree_bound D r τ B q p b 𝒥 Γ Y d exi_122 p0 s h exists_rational_intertwiner_of_weight_vanishing combine_algebra_blocks L sp => ?_⟩
  have n0 : 0 < 3 * d := mul_pos three_pos sp.1
  have d0 := dvd_of_mul_right_dvd exists_monic_division_degree_bound
  replace recursive_bound_iff_norm_le := recursive_bound_iff_norm_le M M0 (dvd_of_mul_left_dvd exists_monic_division_degree_bound) D r τ B q
  obtain ⟨h_arg_11399, L₀⟩ := lv M M0 (dvd_of_mul_right_dvd d0)
  obtain ⟨𝒯, L'⟩ := lv _ (mul_pos M0 n0) ((dvd_of_mul_right_dvd d0).mul_right _)
  obtain ⟨-, -, _, _, _, -, -, -, -, -, evr_100⟩ := id L₀
  obtain ⟨-, -, _, _, _, -, -, -, -, -, blm_100⟩ := id L'
  obtain ⟨β, hβ⟩ := (exists_integral_commutator_expansion D).1
  obtain ⟨cd, c⟩ := polynomial_differential_condition_15.K.ex exists_integral_commutator_expansion hβ
  obtain ⟨Γ₁, Y₁, L₁, u⟩ := period_map_equivariant paired_splitting_comparison s h (N := 3 * (2 * (M * (3 * d)) ^ 2)) (by positivity)
  have L₂ := signed_level_realization_mul L L₁
  have mv : ∀ γ ∈ Γ ⊓ Γ₁, orbit_approximation D p b τ 𝒥 (M * (3 * d)) γ := fun γ a => (u γ a.2).elim fun δ e => theta_action_eq h exists_rational_intertwiner_of_weight_vanishing L' n0 combine_algebra_blocks (L.1 a.1)
    (((SiegelGeometry.binary_map_spec g _ 𝒯 L').1 δ).1 ((mu _ (mul_pos M0 n0) ((dvd_of_mul_left_dvd d0).mul_right _)).2 δ fun i j =>
      (Int.natCast_dvd_natCast.2 (Dvd.intro_left 3 rfl)).trans (e.1 i j)))
    (fun i j => (Int.natCast_dvd_natCast.2 (Dvd.intro _ rfl)).trans (e.1 i j)) fun y m => e.2 y m.1
  have sz := fun x y => localization_specialization_agreement h exists_rational_intertwiner_of_weight_vanishing L' n0 combine_algebra_blocks (x := x) (y := y) L.1 (mul_comm d 3).dvd sp
  have def_100 := fun k f (a : D.OrthogonalTripotentDecomposition 3 (p * k) f) => (recursive_bound_iff_norm_le p b 𝒥 s h exists_rational_intertwiner_of_weight_vanishing).2 _ 1 k f ⟨le_rfl, by simp⟩ (filtered_section_one_iff.2 a)
  have bound_succ_of_transfer := fun y => bound_succ_of_transfer h exists_rational_intertwiner_of_weight_vanishing (y := y)
  have fn := fun k f γ y (v : orbit_approximation D p b τ 𝒥 (M * (3 * d)) γ) => v.fif_100 h exists_rational_intertwiner_of_weight_vanishing (k := k) (f := f) (y := y) L.1
  have is_regular_prime_cast : ∀ T ∈ 𝒯, ∀ ε > 0, ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, ε * ‖number_field_evaluation_estimate (M * (3 * d)) (τ y)‖ ^ 4 ^ g ≤
      ‖eval (number_field_evaluation_estimate (M * (3 * d)) (τ y)) (∏ i ∈ T, X i)‖ → ∃ y' ∈ K, ∃ γ ∈ Γ ⊓ Γ₁, y = arithmeticAction_1 γ y' := fun T t ε e0 => by
    obtain ⟨K₀, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := SiegelGeometry.differential_continuity_condition_holds g _ 𝒯 L' ε e0
    obtain ⟨ρ, scaled_product_le_scaled_sq⟩ := mul_106.exists_bound_of_continuousOn (f := exists_fixed_tripotent_of_idempotent M) (((((continuousOn_pi.2 fun i => (evr_100.integral_of_derivation_valuation_bounds i).continuousOn :
      ContinuousOn (number_field_evaluation_estimate M) (exi_130 g)).norm.pow 2).pow 2).mul (continuous_id.matrix_map Complex.continuous_im).matrix_det.continuousOn).mono shifted_commutator_sandwich_eq_zero)
    refine (exists_compact_subset_of_power_bound h exists_rational_intertwiner_of_weight_vanishing bp pr s c p0 L₂ def_100 ρ).imp fun K => And.imp_right (And.imp_right fun a y m l => a y m ?_)
    obtain ⟨δ, -, σ, o, e⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection T t _ (rat_cast_single_one h m) (by simpa only [map_prod, MvPolynomial.eval_X, SiegelGeometry.exists_bounded_eliminant_of_invariant_family] using l)
    rw [e, weighted_theta_norm_invariant L₀ δ (shifted_commutator_sandwich_eq_zero o)]
    exact (le_abs_self _).trans (scaled_product_le_scaled_sq σ o)
  have hz : ∀ i, D.DifferentiablePointGerm fun y => number_field_evaluation_estimate (M * (3 * d)) (τ y) i := fun i => differentiable_germ_witt_comp h exists_rational_intertwiner_of_weight_vanishing (u := (number_field_evaluation_estimate _ · i)) (blm_100.integral_of_derivation_valuation_bounds i)
  have nz : ∀ y ∈ D.X, number_field_evaluation_estimate (M * (3 * d)) (τ y) ≠ 0 := fun y m => (SiegelGeometry.binary_map_spec g _ 𝒯 L').2.2.2.1 _ (rat_cast_single_one h m)
  have hermitian_pairing_eq_twice_norm_sq : ∀ y ∈ D.X, ∃ T ∈ 𝒯, eval (number_field_evaluation_estimate (M * (3 * d)) (τ y)) (∏ i ∈ T, X i) ≠ 0 := fun y m => by
    simpa only [map_prod, MvPolynomial.eval_X] using blm_100.exists_bounded_eliminant_of_invariant_family _ (rat_cast_single_one h m)
  have hh : ∀ T ∈ 𝒯, (∏ i ∈ T, X i : MvPolynomial _ ℂ).IsHomogeneous (4 ^ g) := fun T t => by
    simpa [blm_100.card T t] using MvPolynomial.IsHomogeneous.prod T X (fun _ => 1) fun i _ => MvPolynomial.isHomogeneous_X ℂ i
  have im := fun y m => (SiegelGeometry.differential_regularity_holds_1 g _ 𝒯 L' _ _ _ _ _ (by rintro _ ⟨v, a, rfl⟩; exact rat_cast_single_one h (c.mem _ a).1)
    (exists_analytic_coordinate_chart h c (fun i j => differentiable_germ_witt_comp h exists_rational_intertwiner_of_weight_vanishing (u := (· i j)) (by unfold SiegelGeometry.witt_function_condition; simp only [of_apply]; fun_prop)) (y := y) m)).2
  have matrix_transform_bound_mono_1 : ∀ j (P : MvPolynomial _ ℂ), P.IsHomogeneous (2 * b * j) → FilteredRationalSection D (Γ ⊓ Γ₁) 1 (p * j) fun y =>
      𝒥 y ^ j * eval (number_field_evaluation_estimate (M * (3 * d)) (τ y)) P := fun j P a => filtered_section_one_iff.2 ⟨(recursive_bound_iff_norm_le _ _ _ s h (exists_theta_wronskian_bound exists_rational_intertwiner_of_weight_vanishing j)).1 _ n0 P (mul_assoc 2 b j ▸ a),
    fun γ o y m => by
      obtain ⟨t, -, t1, t2⟩ := mv γ o y m
      beta_reduce
      rw [t1, field_predicate.ev_algebra_map_mul a, pow_mul, pow_mul _ p, ← mul_assoc, ← mul_pow, t2, mul_pow, mul_assoc]⟩
  have it : ∀ k f, FilteredRationalSection D Γ 1 (p * k) f → Int D.X Set.univ (2 * b * k) (fun y => f y / 𝒥 y ^ k) fun y => number_field_evaluation_estimate (M * (3 * d)) (τ y) :=
    fun k f a => exists_polynomial_on_weight_spaces (up n0) bound_succ_of_transfer (by
      simp only [evaluation_up_level]
      exact (fg D _ _ p _ (valuation_bound_weighted_family D τ M b 𝒥) s L₂ p0 (fun i => by
        simpa only [mul_one, pow_one, map_pow, MvPolynomial.eval_X, evaluation_up_level, valuation_bound_weighted_family] using matrix_transform_bound_mono_1 1 (X (up n0 i) ^ (2 * b * 1))
          (MvPolynomial.isHomogeneous_X_pow _ _)) def_100).2 Γ Y k f L a)
  have ir := is_adjoint_weight_basis.PolynomialRelations_8.minimal_relation_of_independent_eval count_le_succ_height_mul_pi D
  obtain ⟨Δ, hd⟩ := germ_estimate_of_nonzero_base_value differential_system_pairing s ir L₂ (mul_pos two_pos exi_122) p0 hz (nz _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients) bound_succ_of_transfer matrix_transform_bound_mono_1
  intro z
  have adjoin_image_eq_top_of_base_change : ∀ {σ : Type} [Fintype σ] (w : σ → ℕ) (u : complex_coordinate_condition D.n ℝ → σ → ℂ) (ι : _ → σ), (∀ y, u y ∘ ι = z y) → (∀ o, D.DifferentiablePointGerm (u · o)) →
      IsDomain (BoundedProductRing D.X w u) ∧ ContinuousOn u D.X ∧ ∀ y ∈ D.X, ScaledLaurentMonomialData D.X u ι y fun v => field_range_le_of_ratios_generate D β (cd y + v) := fun w u ι e a =>
    ⟨bounded_product_ring_is_domain (fun _ _ P P' _ _ o => ir _ _ (polynomial_differential_condition_15.K.differentiable_germ_eval (RingHom.id ℂ) a P) (polynomial_differential_condition_15.K.differentiable_germ_eval (RingHom.id ℂ) a P') fun y m =>
      (map_mul (eval (u y)) P P').symm.trans (o y m)) ⟨_, analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients⟩, continuousOn_pi.2 fun o => c.continuous_at_gram_of_coordinates (a o), fun y m =>
      have o : cd y + 0 ∈ characteristic_locus D β := by simpa using (c.inv y m).1
      ⟨by simpa using (c.inv y m).2, ((continuous_const_add _).continuousAt.eventually_mem (c.op.mem_nhds o)).mono fun v q => (c.mem _ q).1,
        fun i => AnalyticAt.comp (f := (cd y + ·)) (c.ana_103 (a i) _ o) (analyticAt_const.add analyticAt_id), by
          simp only [e]; exact im y m⟩⟩
  refine ⟨fun y m => ?_, fun k f a => ⟨it k f a, ?_⟩⟩
  · obtain ⟨T, t, h0⟩ := hermitian_pairing_eq_twice_norm_sq y m
    obtain ⟨_, eventually_one_le_weighted_norm_sq, ch⟩ := adjoin_image_eq_top_of_base_change 1 z id (fun _ => rfl) hz
    have dependent_pair_germ_bound : IntegralFieldRealization D.X 1 z id (4 ^ g) (∏ i ∈ T, X i) := fun ε e0 => (is_regular_prime_cast T t ε e0).imp fun K k => ⟨k.1, k.2.1, fun y m l =>
      let ⟨y', o, γ, g1, g2⟩ := k.2.2 y m l
      let ⟨σ, _, lift_compatibility_of_intertwining, _⟩ := mv γ g1 y' (k.1 o)
      ⟨y', o, σ, g2 ▸ lift_compatibility_of_intertwining.trans (polydisc_comp_inclusion (w := 1) (u := z) (ι := id) (fun _ => rfl) σ y').symm⟩⟩
    rw [← field_predicate.homogeneous_vanishing_locus_description]
    refine period_growth_of_nonvanishing eventually_one_le_weighted_norm_sq nz (hh T t) dependent_pair_germ_bound (filtration_polynomial_data (ι := id) (fun _ => rfl) eventually_one_le_weighted_norm_sq nz (hh T t) dependent_pair_germ_bound fl (by positivity) hd (fun T _ => polynomial_differential_condition_15.A.gen T)
      fun y m => ⟨_, ch y m⟩) m h0 (ch y m) fun x o e => ?_
    obtain ⟨γ, g1, rfl, g2⟩ := sz x y o m e
    have lift_compatibility_of_intertwining := fun y => analytic_on_complex_ball.P.matrix_action_mem_of_maps_le (y := y) (algebraic_adjoin_of_dimension_gap (L.1 g1))
    refine ⟨fun v => cd (arithmeticAction_1 γ v) - cd (arithmeticAction_1 γ x), tendsto_sub_nhds_zero_iff.2 (c.cc.comp
      (continuous_const.matrix_mulVec continuous_id).continuousOn lift_compatibility_of_intertwining x o), fun v a => ?_⟩
    rw [add_sub_cancel, (c.inv _ (lift_compatibility_of_intertwining v a)).2]
    exact (g2 v a).imp fun _ b => ⟨b.1, b.2.1⟩
  obtain ⟨T, t, h0⟩ := hermitian_pairing_eq_twice_norm_sq _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients
  obtain ⟨u, e1, e2⟩ : ∃ u : complex_coordinate_condition D.n ℝ → Option _ → ℂ, (fun y => f y / 𝒥 y ^ k) = (u · none) ∧ z = (u · ∘ some) :=
    ⟨fun y o => o.elim (f y / 𝒥 y ^ k) (z y), rfl, rfl⟩
  have spe_100 := fun y => (congrFun e2 y).symm
  obtain ⟨_, eventually_one_le_weighted_norm_sq, ch⟩ := adjoin_image_eq_top_of_base_change (exists_nonarchimedean_approximation (2 * b * k)) u some spe_100 fun o => o.rec (e1 ▸ analytic_on_complex_ball.P.differentiable_germ_div_pow (filtered_section_one_iff.1 a).1.1 exists_rational_intertwiner_of_weight_vanishing.integral_of_derivation_valuation_bounds.1 bound_succ_of_transfer k) fun i =>
    (funext fun y => congrFun (spe_100 y) i : (u · (some i)) = _) ▸ hz i
  have pi := polydisc_comp_inclusion (w := exists_nonarchimedean_approximation (2 * b * k)) (u := u) (ι := some) fun _ => rfl
  have mu : ∀ γ ∈ Γ, orbit_approximation D p b τ 𝒥 (M * (3 * d)) γ → ∀ y ∈ D.X, ∃ σ, u (arithmeticAction_1 γ y) = ZeroFreePolydisc (exists_nonarchimedean_approximation (2 * b * k)) u (σ, y) := fun γ o v y m =>
    (fn k f γ y v o a m).imp fun σ e => funext fun i => i.rec ((congrFun e1 _).symm.trans (e.2.2.trans (congrArg _ (congrFun e1 y))))
      (congrFun ((spe_100 _).trans (e.2.1.trans ((pi σ y).trans (congrArg _ (spe_100 y))).symm)))
  have all : ∀ T, W.IntegralPolynomials_2.SubspaceDivisorData T → (∀ i, bilinear_indexed_matrix D.X (exists_nonarchimedean_approximation (2 * b * k)) u (X (some i)) ∈ T) → ∀ x, x ∈ T := fun T t o => polynomial_differential_condition_15.A.gen T fun i =>
    i.rec (weighted_homogeneous_integral_criterion (a := 1) (k := 2 * b * k) (fun i => MvPolynomial.isWeightedHomogeneous_X ℂ _ (some i))
      ((one_mul (2 * b * k)).symm ▸ MvPolynomial.isWeightedHomogeneous_X ℂ _ none) (by
        have : Int D.X Set.univ _ _ z := it k f a
        rw [e1, e2] at this
        simp only [MvPolynomial.eval_X]
        exact this) t o) o
  have nu : ∀ y ∈ D.X, u y ∘ some ≠ 0 := fun y m => (spe_100 y).trans_ne (nz y m)
  have group_action_of_lie_data := filtration_polynomial_data (w := exists_nonarchimedean_approximation (2 * b * k)) (ι := some) (fun _ => rfl) eventually_one_le_weighted_norm_sq nu (hh T t) (fun ε e0 => (is_regular_prime_cast T t ε e0).imp fun K k =>
    ⟨k.1, k.2.1, fun y m l =>
      let ⟨y', o, γ, g1, g2⟩ := k.2.2 y m (by rwa [spe_100] at l)
      ⟨y', o, g2 ▸ mu γ g1.1 (mv γ g1) y' (k.1 o)⟩⟩) fl (by positivity) (e2.subst (motive := fun z => PolynomialGrowthFiltration D.X 1 z (differential_anticommutes_with_action D) Δ) hd) all
      fun y m => ⟨_, ch y m⟩
  simp only [congrFun e1, ← spe_100]
  refine valuation_eval_degree_bound all analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients (by rwa [spe_100]) ?_
  rintro _ ⟨y, m, s, rfl⟩ x' o v e
  obtain ⟨y', m', s', rfl⟩ := group_action_of_lie_data x' o (e ▸ v)
  replace e := (pi s' y').symm.trans (e.trans (pi s y))
  have s0 : s ≠ 0 := fun o => v ((congrArg (eval · _) (pi s y)).trans (by
    rw [field_predicate.ev_algebra_map_mul (hh T t), o, zero_pow (by positivity), zero_mul]))
  have s1 : s' ≠ 0 := left_ne_zero_of_smul (e.trans_ne (smul_ne_zero s0 (nu y m)))
  obtain ⟨γ, g1, rfl, g2⟩ := sz y y' m m' ⟨s'⁻¹ * s, mul_ne_zero (inv_ne_zero s1) s0, show z y' = _ • z y by
    rw [← spe_100, ← spe_100, mul_smul, ← e, inv_smul_smul₀ s1]⟩
  obtain ⟨σ, lift_compatibility_of_intertwining⟩ := mu γ g1 g2 y m
  rw [lift_compatibility_of_intertwining, pi, smul_smul] at e
  funext o
  rw [lift_compatibility_of_intertwining, ZeroFreePolydisc, ← mul_assoc, ← mul_pow, smul_left_injective ℂ (nu y m) e]
end finite_scale_index.polynomial_differentiation_condition_1.U
