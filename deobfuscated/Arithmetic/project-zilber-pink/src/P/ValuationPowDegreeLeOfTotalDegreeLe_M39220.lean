import P.TraceSpanOfPairedScalars_M58463
import P.PeriodGrowthBounds_M84981

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.Q
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.K finite_scale_index.L Filter Topology
open multivariate_polynomial_analytic_hypothesis (CommonFormallyEtaleHypersurfaceChart sum_sq_norm_inner_matrix_mul_vec_eq Ari_100 pairing_condition_of_abs_det_le)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open analytic_on_complex_ball.P (intertwining_condition)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ}

open MvPolynomial hiding funext in
theorem eventually_exists_separating_form (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (sl : fib_100.SL) (auxiliary_polynomial_substitution_1 : weight_submonoid.substitution_intermediate_valuation_condition) (c2 : F.card_common_zeros_le_of_not_dvd) : analytic_growth_condition := by
  intro D C k M κ f i _ w m h3 a y q n
  classical
  have b := (C.base M m h3).1
  obtain ⟨k', com_109, w'⟩ := b.full
  obtain ⟨T, t⟩ := (analytic_polynomial_bound_holds D 1 M m).1
  have : ∀ z ∈ D.X, ¬ SiegelGeometry.HomogeneousEliminationData (C.θ M z) (C.θ M y) → ∃ P : MvPolynomial _ ℂ, P.IsHomogeneous 1 ∧ eval (C.θ M z) P = 0 ∧
      eval (C.θ M y) P ≠ 0 := fun z c d => by
    obtain ⟨l, e⟩ := Function.ne_iff.1 (b.model.ne z c)
    obtain ⟨j, e'⟩ := Function.ne_iff.1 (show C.θ M y ≠ (C.θ M y l / C.θ M z l) • C.θ M z from fun u =>
      d ⟨_, left_ne_zero_of_smul (u ▸ b.model.ne y q), u⟩)
    exact ⟨.C (C.θ M z l) * X j - .C (C.θ M z j) * X l, ((isHomogeneous_X _ j).C_mul _).sub ((isHomogeneous_X _ l).C_mul _),
      by simp [mul_comm], fun u => e' (by
        simp only [map_sub, map_mul, eval_C, eval_X] at u
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff e]
        linear_combination u)⟩
  choose! P p1 p2 projection_eq_of_bracket_eq_zero using this
  obtain ⟨j, g, g1, g2, lift_compatibility_of_intertwining⟩ : ∃ j g, D.OrthogonalTripotentDecomposition M (k * j) g ∧ g y ≠ 0 ∧ ∀ γ ∈ D.norm_kronecker_eq_mul 3, γ ∉ D.norm_kronecker_eq_mul M → g (arithmeticAction_1 γ y) = 0 := by
    have u := orthogonal_decomposition_pow ((w' _ _).2 ⟨_, IsHomogeneous.prod (T.filter fun β => trdeg_of_independent_coordinate_polynomials β y ∈ D.X ∧
      ¬ SiegelGeometry.HomogeneousEliminationData (C.θ M (trdeg_of_independent_coordinate_polynomials β y)) (C.θ M y)) (fun β => P (trdeg_of_independent_coordinate_polynomials β y)) (fun _ => 1) fun β c => (Finset.mem_filter.1 c).2.elim
        (p1 _), fun _ _ => rfl⟩) k
    refine ⟨_, _, mul_comm _ k ▸ u, pow_ne_zero _ ((map_prod _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun β c =>
      (Finset.mem_filter.1 c).2.elim (projection_eq_of_bracket_eq_zero _))), fun γ c d => ?_⟩
    obtain ⟨β, e, δ, e', r⟩ := t _ (exists_intertwining_congruence_element c)
    have v : arithmeticAction_1 γ y = arithmeticAction_1 δ (trdeg_of_independent_coordinate_polynomials β y) := by rw [← matrix_action_eq_arithmetic_action, r, action_iff_mul_action, matrix_action_eq_arithmetic_action]
    have v' : trdeg_of_independent_coordinate_polynomials β y = arithmeticAction_1 (δ⁻¹ * γ) y := by rw [analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, v, ← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, inv_mul_cancel, analytic_on_complex_ball.P.one_matrix_action]
    have x := analytic_on_complex_ball.P.matrix_action_mem_of_maps_le (mem_congruence_image_iff.1 (mul_mem (inv_mem (generated_le_of_subset h3 e')) c)).1 q
    have z : trdeg_of_independent_coordinate_polynomials β y ∈ D.X ∧ ¬ SiegelGeometry.HomogeneousEliminationData (C.θ M (trdeg_of_independent_coordinate_polynomials β y)) (C.θ M y) := v' ▸ ⟨x, fun o => by
      obtain ⟨ε, o, o'⟩ := (b.sep _ x y q).1 o
      exact d ((mul_mem_cancel_left (inv_mem e')).1 ((mul_mem_cancel_left o).1 (finite_scale_index.analytic_matrix_data.PolynomialMatrixReduction.exists_embedding_transcendental_image c2 (mul_mem (generated_le_of_subset h3 o)
        (mul_mem (inv_mem (generated_le_of_subset h3 e')) c)) q ((analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply _ _ _).trans o'.symm) ▸ one_mem _)))⟩
    rw [v]
    exact ((u.2 δ e' _ z.1).trans (mul_eq_zero_of_right _ ((congrArg (· ^ k) ((map_prod _ _ _).trans
      (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨e, z⟩) (z.elim (p2 _))))).trans (zero_pow w.1.ne'))))
  have exists_rational_intertwiner_of_weight_vanishing := orthogonal_decomposition_of_dvd (differential_height_coordinate w i) h3
  have a1 := mul_add k κ j ▸ tripotent_decomposition_mul a (orthogonal_decomposition_pow exists_rational_intertwiner_of_weight_vanishing j)
  have a2 := mul_add k κ j ▸ tripotent_decomposition_mul (orthogonal_decomposition_pow exists_rational_intertwiner_of_weight_vanishing κ) g1
  obtain ⟨S, s1, -⟩ := exists_invariant_restriction_space cn sl m a1
  have n0 := mul_ne_zero (pow_ne_zero κ n) g2
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert 0 (S.image fun F => (F ⟨y, q⟩ - f y * C.θ 3 y i ^ j) /
    (C.θ 3 y i ^ κ * g y)))
  have eventually_residue_span_bound : ∀ G, D.OrthogonalTripotentDecomposition M (k * (κ + j)) G → (∀ γ ∈ D.norm_kronecker_eq_mul 3, γ ∉ D.norm_kronecker_eq_mul M → sq_le_sum_norm_pow_sq (k * (κ + j)) (inv_height_bound_iff_mul_mem γ) G y ≠ G y) →
      ∃ P : Polynomial (MvPolynomial (Fin (C.r 3)) ℂ), (∀ x ∈ D.X, C.θ 3 x i ≠ 0 →
        P.eval₂ (eval (SiegelGeometry.F.exists_intermediate_field_with_indep_generators (C.θ 3) i x)) (G x / C.θ 3 x i ^ (κ + j)) = 0) ∧
      P.derivative.eval₂ (eval (SiegelGeometry.F.exists_intermediate_field_with_indep_generators (C.θ 3) i y)) (G y / C.θ 3 y i ^ (κ + j)) ≠ 0 := fun G a h => by
    obtain ⟨S, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := exists_invariant_restriction_space cn sl m a
    obtain ⟨P, -, p1, p2, projection_eq_of_bracket_eq_zero⟩ := auxiliary_polynomial_substitution_1 D 3 k _ _ _ S w mul_vec_eq_zero_of_det_ne_zero
    have e : ∀ x : D.X, C.θ 3 x i ≠ 0 → P.map (eval (SiegelGeometry.F.exists_intermediate_field_with_indep_generators (C.θ 3) i x)) =
        ∏ F ∈ S, (.X - .C (F x / C.θ 3 x i ^ (κ + j))) := fun x u => Polynomial.funext fun Y => by
      refine mul_left_cancel₀ (pow_ne_zero S.card (pow_ne_zero (κ + j) u)) (Eq.trans ?_ ((projection_eq_of_bracket_eq_zero x (C.θ 3 x i ^ (κ + j) * Y)).trans ?_))
      · rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum, ← p1]
        refine Finset.sum_congr rfl fun l o => ?_
        rw [show eval (C.θ 3 x) (P.coeff l) = _ from (congrArg (eval · _) (funext fun c =>
          (mul_div_cancel₀ _ u).symm)).trans (homogeneous_eval_embedding_comparison (p2 l) (C.θ 3 x i) (SiegelGeometry.F.exists_intermediate_field_with_indep_generators (C.θ 3) i x)),
          ← pow_sub_mul_pow _ (Finset.mem_range_succ_iff.1 o), pow_mul]
        ring
      · rw [Polynomial.eval_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun F _ => by simp [mul_sub, mul_div_cancel₀ _ (pow_ne_zero (κ + j) u)]
    refine ⟨P, fun x o u => by
      rw [← Polynomial.eval_map, e ⟨x, o⟩ u, Polynomial.eval_prod]; exact Finset.prod_eq_zero s2 (by
        rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; exact sub_self _), ?_⟩
    rw [← Polynomial.eval_map, ← Polynomial.derivative_map, e ⟨y, q⟩ n, ← Finset.mul_prod_erase S _ s2]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod]
    refine ((congrArg _ (mul_eq_zero_of_left (sub_self _) _)).trans (add_zero _)).trans_ne
      (Finset.prod_ne_zero_iff.2 fun F o u => ?_)
    obtain ⟨γ, c, rfl⟩ := (s1 F).1 (Finset.mem_of_mem_erase o)
    refine h γ c (fun d => Finset.ne_of_mem_erase o (funext fun x => ?_))
      ((div_left_inj' (pow_ne_zero _ n)).1 (sub_eq_zero.1 u).symm)
    show sq_le_sum_norm_pow_sq _ _ G x = G x
    rw [sq_le_sum_norm_pow_sq, matrix_action_eq_arithmetic_action, a.2 γ d _ x.2, complex_matrix_eq_int_cast, mul_div_cancel_left₀ _ (pow_ne_zero _ (complex_matrix_eq_int_cast γ ▸ (automorphy_factor_of_weighted_pullback cn (exists_intertwining_congruence_element d) x.2).1))]
  have a3 : ∀ d : ℂ, D.OrthogonalTripotentDecomposition M (k * (κ + j)) fun x => d * (f x * C.θ 3 x i ^ j) + c * (C.θ 3 x i ^ κ * g x) := fun d =>
    ⟨(intertwining_condition D).add_mem ((intertwining_condition D).smul_mem a1.1 d) ((intertwining_condition D).smul_mem a2.1 c), fun γ o x u => by
      linear_combination d * a1.2 γ o x u + c * a2.2 γ o x u⟩
  refine ⟨j, fun b x => cond b 1 0 * (f x * C.θ 3 x i ^ j) + c * (C.θ 3 x i ^ κ * g x), fun x _ => by simp, fun b =>
    ⟨a3 _, eventually_residue_span_bound _ (a3 _) fun γ o u z => hc ?_⟩⟩
  simp only [sq_le_sum_norm_pow_sq, matrix_action_eq_arithmetic_action, lift_compatibility_of_intertwining γ o u, mul_zero, add_zero] at z
  cases b
  · exact Finset.mem_insert.2 (.inl ((mul_eq_zero.1 (by simpa only [cond, zero_mul, zero_div, zero_add] using z.symm)).resolve_right n0))
  · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, (s1 _).2 ⟨γ, o, rfl⟩, (div_eq_iff n0).2 ?_⟩)
    simp only [cond, one_mul, ← matrix_action_eq_arithmetic_action] at z
    exact sub_eq_of_eq_add' z

variable [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p} {P : WittCoordinateLift e}
theorem lie_representation_data_of_decomposition (h : P.a ∈ exists_subgroup_matrix_decomposition D p 3) (M : ℕ) : LieRepresentationData M P.a P P.y P.E := ⟨h, 1, one_mem_matrix_set, 1, Nat.coprime_one_left p, 1, orbit_approximation_even_scale,
  (trace_one_ne_zero_of_finite_extension _).symm, by rw [endpoint_order_one], by rw [K.transform_single_one, Matrix.mul_one]⟩
theorem lie_representation_of_analytic_parametrization {b γ} (h2 : 2 < p) (B : AnalyticParametrization P b γ) : AffineLieMorphism P 1 := by
  obtain ⟨h, m, -, f, -, c, x, a, -⟩ := B.2.1
  obtain ⟨m', i, -⟩ := inv_mem_and_mul_inv e.hH.1 m
  have u : ∀ {g g' : transform_compatible e.s.N e.w.V}, g.map e.w.V.subtype = g'.map e.w.V.subtype → g = g' :=
    fun h => map_injective e.w.V.subtype_injective h
  refine ⟨isUnit_one, c, _, of fun i j => ⟨_, growth_subalgebra.matrix_entry_mem_1 (e.exists_rescaled_parameter_bounds h2) m i j⟩, ⟨IsUnit.of_mul_eq_one (of fun i j =>
    ⟨_, growth_subalgebra.matrix_entry_mem_1 (e.exists_rescaled_parameter_bounds h2) m' i j⟩) (u (Matrix.map_mul.trans (((map_mul e.K.subtype.mapMatrix h h⁻¹).symm.trans (by
      rw [i, map_one])).trans (map_one e.w.V.subtype.mapMatrix).symm))), fun z => u ?_⟩, fun i j c => Subtype.ext
        ((congrArg e.K.subtype (f i j c)).trans (map_zero _)), (one_mul (h.map e.K.subtype)).symm ▸ a⟩
  rw [Matrix.map_mul, Matrix.map_mul, ← BoundedLieFiltration.map_matrix_ad, ← BoundedLieFiltration.map_matrix_ad, ← BoundedLieFiltration.map_mul_vec_comp_eq_comp_mul_vec]
  exact (BoundedLieFiltration.map_aeval_matrix (Λ := ⊤) ⟨(exists_of_even_theta_bounds e.hH.1 _).product_automorphism_of_fixed_vectors m, fun _ _ _ => trivial⟩ e.K.subtype).1.2 _
theorem specializes_of_normalized_monomials {j M E κ m : ℕ} {k k' : transform_compatible D.n (EventuallyRingHom p)} {α β f y} (l : Ari_100 p M) (a : α ∈ finite_place_sum D j M k) (b : β ∈ finite_place_sum D j M k')
    (u : k * k' = 1) (h : p ^ (j + j) ≤ E) (q : y ∈ D.X) (s : hom_100 C e.v κ f (trdeg_of_independent_coordinate_polynomials α (trdeg_of_independent_coordinate_polynomials β y)) ≤ p ^ ((E * κ : ℝ) - m / E)) :
    ∃ (α : transform_compatible D.n ℚ) (j : ℕ), D.Hom D α ∧ p ^ j ≤ E ∧ multivariate_polynomial_analytic_hypothesis.polynomial_ideal_point_set_condition (p ^ j) α ∧ multivariate_polynomial_analytic_hypothesis.Eqv p M α 1 ∧
      e.v.ν (f (multivariate_polynomial_analytic_hypothesis.exists_positive_trace_ratio α *ᵥ y)) ≤ sum_sq_norm_inner_matrix_mul_vec_eq C e.v (multivariate_polynomial_analytic_hypothesis.exists_positive_trace_ratio α *ᵥ y) ^ κ * (p : ℝ) ^ ((E * κ : ℝ) - m / E) :=
  have c := weighted_pullback_comp a.1 b.1
  ⟨α * β, j + j, c.2.1, h, pow_add p j j ▸ ideal_point_of_weighted_pullback c, eqv_of_affine_relation l.1 (valuation_condition_iff_cartier_1.2 fun r => by
    rw [local_matrix_map_mul, endpoint_order_one, ← u]
    exact (valuation_condition_iff_cartier_1.1 a.2 r).coeff_mul_sub_extremes_mem (valuation_condition_iff_cartier_1.1 b.2 r) (norm_nonneg _) (cartier_of_prime_power_pullback prod_vars_is_homogeneous a.1) ((valuation_condition_iff_cartier_1.1 b.2 r).symm.cartier_of_sub (padic_inv_norm_le_of_dvd r M)
      (cartier_of_prime_power_pullback prod_vars_is_homogeneous b.1))), (div_le_iff₀' (pow_pos (coordinate_bound_pos_and_attained e.v (c.2.1.2 y q)).1 κ)).1 (action_iff_mul_action α β y ▸ s :)⟩

theorem valuation_pow_degree_le_of_total_degree_le (alg : alg_of_size_of_invariant_siegel_quot) (symplectic_comparison_of_auxiliary_bounds : bounded_relation_of_valuation_cover) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) : even_theta_condition_of_analytic_hypotheses := fun red bounded_polynomial_projection _ _ exists_integral_commutator_expansion projective_realization_bound transform_polynomial_pair pr pos nb sum_109 ho pairing_eq_zero_of_weight_sum_ne_zero_1 D C g complexity_select_option => by
  obtain ⟨n₁, h, red⟩ := red D C g complexity_select_option
  obtain ⟨n₂, -, bounded_polynomial_projection⟩ := bounded_polynomial_projection D C g complexity_select_option
  obtain ⟨n₃, -, pos⟩ := pos D C g complexity_select_option
  obtain ⟨n₄, -, nb⟩ := nb D C g complexity_select_option
  obtain ⟨h_le_2987, -, sum_109⟩ := sum_109 D C g complexity_select_option
  obtain ⟨n, -, ho⟩ := ho D C g complexity_select_option
  refine ⟨4 * D.n ^ 2 + (2 + 2 * n) + (4 + n₁ + n₂ + n₃ + n₄ + h_le_2987), by omega,
    fun p _ e o c c₀ c₁ Y U t Λ P b γ ϱ N f h₁ Q Z Δ a c0 c1 adic_matrix_lifting_of_estimates G A B w zero_free_polydisc_iff_ring_bifiltration hb => ?_⟩
  obtain ⟨-, red, -⟩ := red p e o (by omega)
  obtain ⟨-, p1, p2⟩ := pos p e o (by omega)
  replace nb := nb p e o (by omega) Λ
  have h3 : 3 < p := by omega
  obtain ⟨h, m, -, -, mk⟩ := B.2.1
  obtain ⟨h_loc_24364, d⟩ := bounded_polynomial_projection p e o (by omega) Λ P h b 1 mk ⟨_, (inv_mem_and_mul_inv e.hH.1 m).1, (inv_mem_and_mul_inv e.hH.1 m).2.1.symm⟩ (one_mem _) (by
    rwa [inv_one, one_mul, Matrix.map_one _ (map_zero _) (map_one _), mul_one])
  have zero_dependent_over_transport := (nb P h_loc_24364).1
  rw [d, show e.C 1 = 1 from map_one e.K.subtype.mapMatrix] at zero_dependent_over_transport
  obtain ⟨v₁, u₁⟩ := zero_dependent_over_transport (lie_representation_of_analytic_parametrization (by omega) B)
  obtain ⟨V, V', v₂, v₃, g₃, finite_index_system_data, u₃, mv, norm_sq_mul_pow_le_sum_of_squares⟩ := adic_matrix_lifting_of_estimates.valuation_eq_one_and_power_bound N P h b h₁ Q Λ h_loc_24364 Δ mk zero_free_polydisc_iff_ring_bifiltration.y.1 (d.symm ▸ (mem_growth_group_and_core w).2) zero_free_polydisc_iff_ring_bifiltration.y.2
  obtain ⟨k, h_loc_2331, g₄, u₄⟩ := zero_free_polydisc_iff_ring_bifiltration.on
  have p1' : (1 : ℝ) < p := Nat.one_lt_cast.2 prod_vars_is_homogeneous.one_lt
  have p0 := one_pos.trans p1'
  have residue_comparison_coordinate_transform := pow_pos prod_vars_is_homogeneous.pos (N + 1) (M₀ := ℕ) (a := p)
  obtain ⟨r, tendsto_inv_pow_at_top_zero, r1, r2, add_le_mul_add_div⟩ : ∃ r, 0 < r ∧ c₀ * p ^ (N + 1) ≤ r ∧ c₁ ≤ r ∧ r * (a + 1) = c₀ * c₁ * (a + 1) * p ^ (N + 1) :=
    ⟨c₀ * p ^ (N + 1) * c₁, by positivity, Nat.le_mul_of_pos_right _ c1, Nat.le_mul_of_pos_left _ (by positivity), by ring⟩
  have le : ∀ s : ℝ, 0 < s → s ≤ r → (p : ℝ) ^ (-1 / s) ≤ p ^ (-1 / r : ℝ) := fun s a b => Real.rpow_le_rpow_of_exponent_le
    p1'.le (by rw [neg_div, neg_div, neg_le_neg_iff]; exact one_div_le_one_div_of_le a b)
  have on : ∀ {P : WittCoordinateLift e} {Δ : PowerSeriesFrobeniusLift Λ P} {ρ U v g}, Δ.power_series_evaluation_condition ρ U v g → ρ ≤ p ^ (-1 / r : ℝ) → Δ.power_series_evaluation_condition (p ^ (-1 / r : ℝ)) U v g :=
    fun u l => ⟨u.1, u.2.1, fun i => (u.2.2.1 i).trans l, Real.rpow_lt_one_of_one_lt_of_neg p1' (div_neg_of_neg_of_pos
      neg_one_lt_zero (Nat.cast_pos.2 tendsto_inv_pow_at_top_zero)), u.2.2.2.2⟩
  replace u₁ := on u₁ (by positivity)
  replace finite_index_system_data := on finite_index_system_data (le _ (by positivity) (by exact_mod_cast r1))
  replace u₃ := on u₃ (le _ (by positivity) (by exact_mod_cast r1))
  replace u₄ := on u₄ (le _ (by positivity) (by exact_mod_cast r2))
  have ρ := le 1 one_pos (Nat.one_le_cast.2 tendsto_inv_pow_at_top_zero)
  rw [div_one, Real.rpow_neg_one] at ρ
  have a₁ := lie_representation_data_of_decomposition (P := P) (B.1.symm ▸ one_mem_matrix_set)
  rw [B.1] at a₁
  have a₄ := lie_representation_data_of_decomposition k
  have number_field_pair_height := lie_compatible_of_small_range G.1
  obtain ⟨x, x1, ω, β₀, evr_100, blm_100, def_100, par_102⟩ := pairing_eq_zero_of_weight_sum_ne_zero_1 D p U t P.y (2 * N) Z.y _ k h3 G fun M l => by
    have cl := fun U y o => (symplectic_comparison_of_auxiliary_bounds D M _ _ _ l.1 l.2.1 (C.base M l.1 l.2.1).1 _).1
      (alg D M _ _ _ l.1 l.2.1 (C.base M l.1 l.2.1).1 U y o).1.1
    have exists_subst_hom_preserving_constant : ∀ S : Set (complex_coordinate_condition D.n ℝ), S ⊆ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) S := fun S z a => ⟨1, one_mem _, z, a, (analytic_on_complex_ball.P.one_matrix_action z).symm⟩
    obtain ⟨x, F, a₂⟩ := (p1 M _ P _ _ l (a₁ M)).2.1 V finite_index_system_data.1 finite_index_system_data.2.2.2.2.2.2.1
    obtain ⟨x', F', a₃⟩ := (p1 M _ Z _ _ l (a₄ M)).2.1 V' (((red _ _).2 ((red _ _).2 u₄.1).1).2.1 _ (.inl u₃.1))
      u₃.2.2.2.2.2.2.1
    obtain ⟨α, h_loc_8021, rfl, h_arg_8779⟩ := (p1 M _ V x F l a₂).2.2 _ V' _ x' F' mv a₃
    have s₂ := (p2 _ _ ((nb P h_loc_24364).2 _ V v₂ 1 finite_index_system_data).1).1 M _ _ _ a₂
    have q := (sum_109 p e o (by omega) M _ Λ P h_loc_24364 _ P v₁ 1 _ _ V v₂ 1 x F l ρ u₁ (a₁ M) finite_index_system_data a₂).1 _ (cl U _ number_field_pair_height)
    simp only [inv_one, Matrix.one_mul, mul_one] at q s₂ h_loc_8021
    obtain ⟨δ, h_le_8259, directional_and_weierstrass_derivations⟩ := exists_integral_commutator_expansion D _ F x s₂ Λ M U _ number_field_pair_height (q fun Z w l d => d.2.mono fun z a =>
      exists_subst_hom_preserving_constant _ ((transform_polynomial_pair D _ U t _ Λ _ (analytic_condition_of_polynomial_data B G A)).1 ⟨_, polynomial_subspace_smul_1 l z, a⟩))
    have s₃ := zero_free_polydisc_of_transform s₂ h_loc_8021.1 h_arg_8779
    obtain ⟨ist_101, ite_101, -⟩ := lie_compatible_arithmetic_action D D _ U _ (ordered_family_iso_of_weighted_pullback (weighted_pullback_comp h_loc_8021.1 (exists_intertwining_congruence_element h_le_8259))) number_field_pair_height
    obtain ⟨ε, h_loc_22067, z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := ((sum_109 p e o (by omega) M _ Λ Q Δ _ V' v₃ g₃ _ F' Z h_loc_2331 g₄ _ _ l ρ u₃ a₃ u₄ (a₄ M)).1 _ (cl _ _ ist_101)
      (fun W w l' t => (projective_realization_bound D _ F' _ s₃ Λ _ (inv_mem_and_mul_inv e.hH.1 u₃.2.2.2.2.1).1 (automorphism_and_bifiltration_1 s₃ ((p2 _ _ ((nb Q Δ).2 _ V' v₃ g₃ u₃).1).1
        M _ _ _ a₃)).2 W w l' t).mono fun z ⟨W, c, d⟩ => exists_subst_hom_preserving_constant _ (ite_101.le ((directional_and_weierstrass_derivations ⟨W, c, polydisc_transport d (exists_left_inverse_pullback h_loc_8021.1) (by
          rw [← h_arg_8779, Matrix.mul_assoc, ← K.matrix_lift_mul_2, mul_inv_eq_one_of_weighted_pullback h_loc_8021.1, K.transform_single_one, Matrix.mul_one])⟩).imp fun z a => ⟨a.1,
            (action_iff_mul_action _ _ z).trans (by rw [matrix_action_eq_arithmetic_action, a.2, ← action_iff_mul_action, mul_inv_eq_one_of_weighted_pullback h_loc_8021.1, trace_one_ne_zero_of_finite_extension])⟩))) 0 (fun _ => Z.y)
      (fun _ a => (a rfl).elim) ⟨by simp [ad_zero_2], .of_forall fun z => by
        rw [smul_zero]; exact (p2 _ _ ((nb Q Δ).2 _ Z h_loc_2331 g₄ u₄).1).1 M _ _ _ (a₄ M)⟩).self_of_nhds
    obtain ⟨z, unit_equation_ratio_height_le, rfl⟩ := ite_101.ge map_zeta_ratio_inv_action
    exact ⟨z, unit_equation_ratio_height_le, _, mul_mem_finite_place_sum prod_vars_is_homogeneous h_loc_8021 h_loc_22067 h_le_8259, by rw [determinant_product_equations_of_fintype, mul_assoc, action_iff_mul_action, matrix_action_eq_arithmetic_action]; rfl⟩
  have shifted_commutator_sandwich_eq_zero := inv_mul_of_mem_fiber h3 k.1
  refine ⟨x, x1, ω, _, Z.E * intermediate_field_of_polynomial_hypotheses β₀, mul_mem_matrix_set (inv_mem_matrix_set h3 k) (projection_mem_subgroup evr_100.1 (eqv_of_affine_relation three_pos (valuation_condition_iff_cartier_1.2 fun q => by
    rw [endpoint_order_one]; exact (valuation_condition_iff_cartier_1.1 evr_100.2 q).trans (valuation_condition_iff_cartier_1.1 k.2.1 q)))), def_100, ⟨β₀, evr_100.1, blm_100, by
      rw [inv_eq_right_inv (B := skew_adjoint_of_hermitian_contraction p β₀⁻¹ * Z.a) (by rw [mul_assoc, ← mul_assoc (skew_adjoint_of_hermitian_contraction p β₀), matrix_transform_mul_inverse evr_100.1, one_mul, shifted_commutator_sandwich_eq_zero]),
        ← mul_assoc, matrix_transform_mul_inverse evr_100.1, one_mul], rfl⟩, fun M l => ⟨(par_102 M l).1, fun E hE => ?_⟩⟩
  obtain ⟨⟨tez_100, -⟩, β, h_le_6287, h_le_977⟩ := par_102 M l
  have deformed_anticommutator := analytic_on_complex_ball.P.matrix_action_mem_of_maps_le (mem_congruence_image_iff.1 tez_100).1 x1.1
  generalize arithmeticAction_1 (ω M) x = z at h_le_977 deformed_anticommutator
  rw [← add_le_mul_add_div] at hE
  have t1 := Nat.le_mul_of_pos_right r a.succ_pos
  have t2 := (Nat.le_mul_of_pos_left _ c0).trans r1
  have matrix_submodule_bound_combined : ∀ i j, i ≤ (N + 1) * j → p ^ i ≤ (r * (a + 1)) ^ j := fun i j h =>
    (Nat.pow_le_pow_right prod_vars_is_homogeneous.pos h).trans ((pow_mul _ _ _).trans_le (Nat.pow_le_pow_left (t2.trans t1) j))
  have integral_base_of_positive_level := fun i h => (Nat.pow_le_pow_right (i := i) (tendsto_inv_pow_at_top_zero.trans_le t1) h).trans hE
  have e1 := (matrix_submodule_bound_combined (2 * N + 2 * N) 4 (by omega)).trans (integral_base_of_positive_level 4 (by omega))
  have e2 : (2 * (a + 1) : ℝ) ≤ E := by
    exact_mod_cast (Nat.mul_le_mul_right _ ((prod_vars_is_homogeneous.two_le.trans (Nat.le_self_pow N.succ_ne_zero p)).trans t2)).trans
      ((pow_one _).symm.trans_le (integral_base_of_positive_level 1 (by omega)))
  have spe_100 : ∀ i m : ℕ, i ≤ p ^ (2 * (2 * N) * D.n ^ 2) → (m / E * i : ℝ) ≤ m / (r ^ 2 * p ^ (n * (2 * N + 1))) := fun i m h => by
    rw [le_div_iff₀ (by positivity), mul_assoc, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_of_le_one_right m.cast_nonneg (div_le_one_of_le₀ ?_ E.cast_nonneg)
    exact_mod_cast (Nat.mul_le_mul (h.trans (matrix_submodule_bound_combined _ (4 * D.n ^ 2) (by nlinarith))) (Nat.mul_le_mul (Nat.pow_le_pow_left t1 2)
      (matrix_submodule_bound_combined _ (2 * n) (by nlinarith)))).trans (by rw [← pow_add, ← pow_add]; exact integral_base_of_positive_level _ (by omega))
  have a0 := a.cast_nonneg (α := ℝ)
  refine ⟨fun κ m f F or => ?_, fun κ m f F or => ?_⟩
  · obtain ⟨α, a1, a2, a3, le_one_sub_inv_mul⟩ := mv
    obtain ⟨β', c1, c2⟩ := ho p e o (by omega) M _ _ Λ P Q h_loc_24364 Δ r _ a P V V' Z v₁ v₂ v₃ h_loc_2331 1 1 g₃ g₄ _ _ _ _ l tendsto_inv_pow_at_top_zero hb u₁ finite_index_system_data u₃ u₄
      ⟨α⁻¹, exists_left_inverse_pullback a1, by rw [a2, ← action_iff_mul_action, inv_mul_of_weighted_pullback a1, trace_one_ne_zero_of_finite_extension], by rw [a3, ← mul_assoc, pullback_factor_inv_mul a1, one_mul], by
        rw [← le_one_sub_inv_mul, Matrix.mul_assoc, ← K.matrix_lift_mul_2, mul_inv_eq_one_of_weighted_pullback a1, K.transform_single_one, Matrix.mul_one]⟩
      (fun i j => by rw [inv_one, one_mul]; exact (norm_sq_mul_pow_le_sum_of_squares i j).1) (a₁ M) (a₄ M) κ f m F or
    refine specializes_of_normalized_monomials l c1 h_le_6287 (by rw [one_mul, shifted_commutator_sandwich_eq_zero]) e1 deformed_anticommutator ((h_le_977 ▸ c2 :).trans (Real.rpow_le_rpow_of_exponent_le p1'.le ?_))
    have := spe_100 1 m (pow_pos prod_vars_is_homogeneous.pos _)
    rw [Nat.cast_one, mul_one] at this
    nlinarith [κ.cast_nonneg (α := ℝ)]
  have h_le_4920 : β⁻¹ ∈ finite_place_sum D (2 * N) M Z.a⁻¹ := ⟨exists_left_inverse_pullback h_le_6287.1, valuation_condition_iff_cartier_1.2 fun q => cartier_operator_sub_inverses (valuation_condition_iff_cartier_1.1 h_le_6287.2 q) (norm_nonneg _)
    (pullback_factor_inv_mul h_le_6287.1) (mul_inv_of_mem_fiber h3 k.1) (cartier_of_prime_power_pullback prod_vars_is_homogeneous (exists_left_inverse_pullback h_le_6287.1)) (K.cartier_operator_and_inv (inv_mem_matrix_set h3 k))⟩
  obtain ⟨i, Ψ, i0, ist_101, psi_middle_block, psi_right_coordinate⟩ := pr D C p e.v _ a M κ f _ l hb F ⟨_, h_le_4920⟩
  obtain ⟨β', c1, c2⟩ := ho p e o (by omega) M _ _ Λ Q P Δ h_loc_24364 r _ a Z V' V P h_loc_2331 v₃ v₂ v₁ g₄ g₃ 1 1 _ _ _ _ l tendsto_inv_pow_at_top_zero hb u₄ u₃ finite_index_system_data u₁ mv
    (fun i j => by rw [mul_one]; exact (norm_sq_mul_pow_le_sum_of_squares i j).2) (a₄ M) (a₁ M) _ Ψ m psi_middle_block (((psi_right_coordinate _ (h_le_977 ▸ h_le_6287.1.2.1.2 z deformed_anticommutator)).1 _ h_le_4920).2 m (by
      rwa [h_le_977, ← action_iff_mul_action, inv_mul_of_weighted_pullback h_le_6287.1, trace_one_ne_zero_of_finite_extension]))
  obtain ⟨β'', d1, d2⟩ := (psi_right_coordinate (trdeg_of_independent_coordinate_polynomials β' P.y) (c1.1.2.1.2 _ number_field_pair_height.1)).2
  refine specializes_of_normalized_monomials l d1 c1 (by rw [inv_one, mul_one, shifted_commutator_sandwich_eq_zero]) e1 number_field_pair_height.1 (le_of_pow_le_pow_left₀ i0.ne' (by positivity)
    ((d2.trans (mul_le_mul_of_nonneg_left c2 (by positivity))).trans ?_))
  rw [← Real.rpow_natCast, ← Real.rpow_add p0, ← Real.rpow_mul_natCast p0.le]
  refine Real.rpow_le_rpow_of_exponent_le p1'.le ?_
  push_cast
  nlinarith [spe_100 i m ist_101, mul_le_mul_of_nonneg_right e2 (mul_nonneg κ.cast_nonneg i.cast_nonneg)]

end finite_scale_index.PadicLieComparison.Q
