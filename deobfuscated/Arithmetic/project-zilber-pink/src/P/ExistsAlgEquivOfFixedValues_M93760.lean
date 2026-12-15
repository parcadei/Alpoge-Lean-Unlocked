import P.ExistsUniformValuationBoundOfIsAlgebra_M37443

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace finite_scale_index.fib_100.PolynomialDifferential_1
open Matrix Complex Set MvPolynomial finite_scale_index.RationalBoxApproximation
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (prime_degree_bounds_map_cast_int_matrix)
open differential_continuity_condition.ControlledDifferentialFactorization (saturation_of_divisor_data)
variable {D E : IsHypersurfacePresentation} {κ : Type} [Fintype κ] {M j : ℕ} {θ : complex_coordinate_condition D.n ℝ → κ → ℂ}

theorem exists_theta_level (lo : RationalBoxApproximation.signed_level_compact_cover_criterion) {𝒯} (B : D.Base M θ 𝒯) (m0 : 0 < M) (ad_cube_apply_eq_ad_apply : 3 ∣ M) : ∃ k, ThetaLevelConditions D M (D.norm_kronecker_eq_mul M) k θ := by
  obtain ⟨k, com_109, transform_polynomial_pair⟩ := B.full
  refine ⟨k * 1, ⟨by omega, m0, ad_cube_apply_eq_ad_apply, ⟨le_rfl, by rw [Subgroup.subgroupOf_self]; infer_instance⟩, fun i =>
    (transform_polynomial_pair 1 _).2 ⟨X i, isHomogeneous_X ℂ i, fun _ _ => (eval_X i).symm⟩⟩,
    fun y u y' v h => ((B.sep y u y' v).1 h).imp fun γ a => ⟨a.1, y, rfl, a.2⟩, B.scalar_eq_zero_of_tangent_relation, fun x u => ?_⟩
  obtain ⟨T, t, t0⟩ := B.model.exists_bounded_eliminant_of_invariant_family x u
  obtain ⟨c, c0, -⟩ := homogeneous_relation_matrix (B.model.ne x u)
  have ev : ∀ z : κ → ℂ, eval z (X c * ∏ i ∈ T, X i) = z c * ∏ i ∈ T, z i := fun z => by simp
  refine ⟨1 + T.card, X c * ∏ i ∈ T, X i, by omega, (isHomogeneous_X ℂ c).mul (by
    simpa using IsHomogeneous.prod T X (fun _ => 1) fun i _ => isHomogeneous_X ℂ i), (ev _).trans_ne (mul_ne_zero c0 t0),
    fun ε ε0 => (lo D M κ θ 𝒯 m0 ad_cube_apply_eq_ad_apply B ε ε0).imp fun K a => ⟨a.1, a.2.1, fun y v w n =>
      a.2.2 T t y v (le_of_mul_le_mul_left ?_ (norm_pos_iff.2 n))⟩⟩
  rw [ev, norm_mul, pow_add, pow_one, mul_left_comm] at w
  rw [mul_left_comm, mul_left_comm ε]
  exact w.trans (mul_le_mul_of_nonneg_right (norm_le_pi_norm _ c) (norm_nonneg _))
theorem homogeneous_triple_comparison (lv : F.CanonicalHeights_1) (m0 : integer_exponent_data) {P : CompatibleLevelSystem E} (h : ∀ M σ z z' w, 0 < M → 3 ∣ M → P.GaloisLevelCompatibility σ z z' w →
    ∃ R : complex_coordinate_condition E.n ℝ → complex_coordinate_condition E.n ℝ → Prop, (∀ x' ∈ E.X, ∃ x, R x x' ∧ P.conjugate_orbit_condition σ w M x x') ∧
    ∀ W, SubspaceDivisorData E M W → ∀ x ∈ E.X, x ∉ W → ∃ f : complex_coordinate_condition E.n ℝ → ℂ, ∃ f' ∈ E.affine_pullback_mem, f x ≠ 0 ∧ (∀ a ∈ W, f a = 0) ∧
      ∀ a a', R a a' → (f a = 0 ↔ f' a' = 0)) : InvariantPolynomialCorrespondence P := fun M σ z z' w m1 ad_cube_apply_eq_ad_apply mk W cl => by
  obtain ⟨R, lie_bracket_intertwining, h⟩ := h M σ z z' w m1 ad_cube_apply_eq_ad_apply mk
  obtain ⟨-, -, -, a⟩ := m0 E P σ z z' w mk
  have key : ∀ x x', P.conjugate_orbit_condition σ w M x x' → x' ∈ mem_of_iterate_smul_relation (E.norm_kronecker_eq_mul M) (prime_degree_bounds_map_cast_int_matrix (P.conjugate_orbit_condition σ w M) W) → x ∈ W :=
    fun x x' b ⟨γ, g, y', ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩, e⟩ => by
      obtain ⟨δ, d, _, rfl, rfl⟩ := ((a M y y' m1 ad_cube_apply_eq_ad_apply y2).2 x x' b).2 ⟨γ, g, y', rfl, e⟩
      exact saturation_eq_self_iff.1 cl.2 δ d _ mixed_anticommutator_eq_scaled_delta
  have sub : prime_degree_bounds_map_cast_int_matrix (P.conjugate_orbit_condition σ w M) W ⊆ E.X := fun x' ⟨_, _, _, b, _⟩ => (P.wf _ _ _ _ b).2.1
  refine ⟨saturation_of_divisor_data.2 ⟨sub, fun x' u n => ?_⟩, saturation_eq_self_iff.2 fun γ g x' u => ?_⟩
  · obtain ⟨x, b, b'⟩ := lie_bracket_intertwining x' u
    obtain ⟨f, f', f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := h W cl x (b'.elim fun _ c => (P.wf _ _ _ _ c.1).1) fun v => n ⟨x, v, b'⟩
    exact ⟨f', f1, fun v => f2 ((lie_bracket_matrix_intertwine x x' b).2 v), fun y' v => (lie_bracket_intertwining y' (sub v)).elim fun y c =>
      (lie_bracket_matrix_intertwine y y' c.1).1 (map_ring_bifiltration_exp_mul_exp y (key y y' c.2 (subset_group_saturation _ _ v)))⟩
  · obtain ⟨x, -, b⟩ := lie_bracket_intertwining _ (matrix_action_mem_of_maps_le lv g (sub u))
    exact ⟨x, key _ _ b ⟨γ, g, x', u, rfl⟩, b⟩
theorem exists_alg_equiv_of_fixed_values {Q : MvPolynomial κ ℂ} (q : Q.IsHomogeneous j) (σ : ℂ ≃+* ℂ) {x y : κ → ℂ} (h : HomogeneousEliminationData (fun i => σ (x i)) y) :
    eval x Q = 0 ↔ eval y (MvPolynomial.map (σ : ℂ →+* ℂ) Q) = 0 := by
  obtain ⟨s, s0, rfl⟩ := h
  have := map_eval (σ : ℂ →+* ℂ) x Q
  rw [ev_algebra_map_mul (q.map _), mul_eq_zero_iff_left (pow_ne_zero j s0)]
  exact ⟨fun z => this.symm.trans (by rw [z, map_zero]), fun z => σ.injective ((this.trans z).trans (map_zero σ).symm)⟩
theorem prod_matrix_coordinates_mem_pullback (h : ∀ i, (fun y => θ y i) ∈ D.affine_pullback_mem) (A : Matrix κ κ ℂ) (I : Fin j → κ) :
    (fun y => ∏ l, (A *ᵥ θ y) (I l)) ∈ D.affine_pullback_mem :=
  mul_prod_mem_lie_word_functional (R := dyadic_quadratic_valuation_bound D) fun _ _ => pointwise_sum_mem fun i _ => mul_mem (constant_mem_dyadic_bound _) (h i)

theorem zero_free_polydisc_iff_ring_bifiltration (lv : F.CanonicalHeights_1) (lo : RationalBoxApproximation.signed_level_compact_cover_criterion) (pd : matrix_function_bound) (lp : analytic_polynomial_condition_17) (pm : theta_conjugation_relation) (m0 : integer_exponent_data) (wz : symplectic_action_integral_basis_condition) (wp : theta_level_product_condition) (ope_100 : exists_theta_family_with_projective_transform) : ClosedProjectiveEmbedding :=
    fun g D' ρ π s T t D C => by
  obtain ⟨E, e, p⟩ := pd D D'
  obtain ⟨P, hP⟩ := pm D D' E e p (graded_matrix_ring C) T
  refine ⟨E, e, P, p, hP, homogeneous_triple_comparison lv m0 fun M σ z z' w m1 ad_cube_apply_eq_ad_apply mk => ?_⟩
  obtain ⟨Λ, k', κ', _, θ', B', a'⟩ := ope_100 g D' ρ π s T t M m1 ad_cube_apply_eq_ad_apply
  have b := (C.base M m1 ad_cube_apply_eq_ad_apply).1
  obtain ⟨k, B⟩ := exists_theta_level lo b m1 ad_cube_apply_eq_ad_apply
  obtain ⟨G, B''⟩ := wp D D' E e p M _ Λ k k' _ _ _ _ B B'
  obtain ⟨x₀, y₀, u, x₁, y₁, u', c, c', -, -, cg⟩ := (hP σ z z' w).1 mk
  obtain ⟨A, -, a⟩ := C.lin M σ x₀ y₀ u m1 ad_cube_apply_eq_ad_apply c
  obtain ⟨A', a'⟩ := a' σ x₁ y₁ u' c'
  obtain ⟨p1, p2⟩ := weighted_derivative_sequence lp p
  refine ⟨fun x x' => HomogeneousEliminationData (fun i => σ (exists_generators_with_coordinate_ratios e (fun x (I : Fin k' → _) => ∏ l, C.θ M x (I l))
    (fun x (I : Fin k → _) => ∏ l, θ' x (I l)) x i)) (exists_generators_with_coordinate_ratios e (fun x (I : Fin k' → _) => ∏ l, (A *ᵥ C.θ M x) (I l))
    (fun x (I : Fin k → _) => ∏ l, (A' *ᵥ θ' x) (I l)) x'), fun z hz => ?_, fun W cl x hx n => ?_⟩
  · obtain ⟨y, y', rfl⟩ := frame_coordinates_surjective e z
    obtain ⟨h1, h2⟩ := (p.2.1 y y').1 hz
    obtain ⟨u₀, -, mk', exists_uniform_adjoint_residual_bound⟩ := (m0 D (graded_matrix_ring C) σ x₀ y₀ u c).1
    obtain ⟨x, m⟩ := (graded_matrix_ring C).tot M _ _ _ _ m1 ad_cube_apply_eq_ad_apply mk' y h1
    obtain ⟨v, d, commuting_span_involution_bound⟩ := (exists_uniform_adjoint_residual_bound M m1 x y).2 m
    obtain ⟨x', ⟨v', d', h_loc_15329⟩, s', h_loc_22890, h'⟩ := a' y' h2
    obtain ⟨s, s0, h⟩ := (a x (C.wf _ _ _ _ d).1).2 y v d commuting_span_involution_bound
    refine ⟨thi_100 e x x', ⟨s ^ k' * s' ^ k, mul_ne_zero (pow_ne_zero _ s0) (pow_ne_zero _ h_loc_22890), _root_.funext fun I => ?_⟩,
      fun N => block_diagonal_adjoint e (v N) (v' N), (hP _ _ _ _).2 ⟨x, y, v, x', y', v', d, d', rfl, rfl, fun _ _ _ _ => by simp⟩, fun i j => ?_⟩
    · simp only [frame_product_coordinates, h, h', Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, map_mul, map_prod]
      ring
    have valuation_det_le_of_span : (M : ℤ) ∣ (block_diagonal_adjoint e (v M) (v' M) - block_diagonal_adjoint e (u M) (u' M)) i j := by
      obtain ⟨i | i, rfl⟩ := e.surjective i <;> obtain ⟨j | j, rfl⟩ := e.surjective j
      exacts [by simpa [block_diagonal_adjoint] using commuting_span_involution_bound i j, by simp [block_diagonal_adjoint], by simp [block_diagonal_adjoint], by simpa [block_diagonal_adjoint] using h_loc_15329 i j]
    have := valuation_det_le_of_span.sub (cg M m1 i j)
    simp only [Matrix.sub_apply] at this ⊢
    rwa [sub_sub_sub_cancel_right] at this
  obtain ⟨_, ⟨j, Q, q, -, rfl⟩, f2, map_ring_bifiltration_exp_mul_exp⟩ := (saturation_of_divisor_data.1 (wz E M G _ _ _ B'' W cl)).2 x hx n
  exact ⟨_, _, mv_polynomial_eval_mem (θ := exists_generators_with_coordinate_ratios e (fun x (I : Fin k' → _) => ∏ l, (A *ᵥ C.θ M x) (I l))
    fun x (I : Fin k → _) => ∏ l, (A' *ᵥ θ' x) (I l)) (fun I => mul_mem (p1.dyadic_quadratic_valuation_bound (prod_matrix_coordinates_mem_pullback b.integral_of_derivation_valuation_bounds A I.1))
      (p2.dyadic_quadratic_valuation_bound (prod_matrix_coordinates_mem_pullback (fun i => (B'.exists_valuation_comparison_family.2.2.2.2 i).1) A' I.2))) (MvPolynomial.map (σ : ℂ →+* ℂ) Q), f2, map_ring_bifiltration_exp_mul_exp,
    fun _ _ => exists_alg_equiv_of_fixed_values q σ⟩

end finite_scale_index.fib_100.PolynomialDifferential_1
