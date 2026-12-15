import P.NormKroneckerEqMul_M86032

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.A
open Matrix IsHypersurfacePresentation K
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses GermExpressionBound admissible_real_coordinates AnalyticLocalSection)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p d : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p} {P Q T : WittCoordinateLift e} {y y' : complex_coordinate_condition D.n ℝ} {α : transform_compatible D.n ℚ}
  {a a' η : transform_compatible D.n (EventuallyRingHom p)} {c c' : AnalyticLocalSection e.w C e.s 3} {h h' : transform_compatible e.s.N ℂ}
theorem matrix_relation_of_eq (u : Eq P Q) : BoundedThetaHom P.y P.a Q.y Q.a := let ⟨d, c, α, a, b, b', _⟩ := u; ⟨d, α, c, a, b, b'⟩
theorem eq_limit_of_normalized_gap (P : WittCoordinateLift e) (c : d.Coprime p) (u : WeightedPullbackData D D d α) : Eq P ⟨trdeg_of_independent_coordinate_polynomials α P.y, skew_adjoint_of_hermitian_contraction p α * P.a, P.E * intermediate_field_of_polynomial_hypotheses α⁻¹⟩ :=
  ⟨d, c, α, u, rfl, rfl, by rw [Matrix.mul_assoc, pullback_inverse_mul u, Matrix.mul_one]⟩
theorem aeval_map_eq_integer_specialization (u : BoundedThetaHom P.y P.a y a) : ∃ E, Eq P ⟨y, a, E⟩ := by
  obtain ⟨d, α, c, u, rfl, rfl⟩ := u
  exact ⟨_, eq_limit_of_normalized_gap P c u⟩
theorem exists_equal_theta_data (u : BoundedThetaHom y a P.y P.a) : ∃ E, Eq ⟨y, a, E⟩ P := let ⟨d, α, c, u, a, b⟩ := u; ⟨_, d, c, α, u, a, b, rfl⟩
theorem polynomial_eq_self : Eq P P := ⟨1, Nat.coprime_one_left p, 1, orbit_approximation_even_scale, (trace_one_ne_zero_of_finite_extension _).symm, by rw [endpoint_order_one, one_mul],
  by rw [transform_single_one, Matrix.mul_one]⟩
theorem equivalence_symm (u : Eq P Q) : Eq Q P := by
  obtain ⟨d, c, α, u, a, b, b'⟩ := u
  exact ⟨d, c, α⁻¹, exists_left_inverse_pullback u, by rw [a, ← action_iff_mul_action, inv_mul_of_weighted_pullback u, trace_one_ne_zero_of_finite_extension], by rw [b, ← mul_assoc, pullback_factor_inv_mul u, one_mul],
    by rw [← b', Matrix.mul_assoc, pullback_factor_mul_inv u, Matrix.mul_one]⟩
theorem eq_trans_1 (u : Eq P Q) (u' : Eq Q T) : Eq P T := by
  obtain ⟨d, c, α, u, a, b, f⟩ := u
  obtain ⟨d', c', β, u', a', b', f'⟩ := u'
  exact ⟨_, c'.mul_left c, _, weighted_pullback_comp u' u, by rw [a', a, action_iff_mul_action], by rw [b', b, local_matrix_map_mul, mul_assoc],
    by rw [matrix_lift_mul_2, ← Matrix.mul_assoc, f', f]⟩
theorem congruent_factor_compatibility (u : Eq P Q) (η) : Eq (P.exists_congruent_factor η) (Q.exists_congruent_factor η) :=
  let ⟨d, c, α, u, a, b, f⟩ := u; ⟨d, c, α, u, a, (congrArg (· * η) b).trans (mul_assoc _ _ _), f⟩
theorem monic_plane_model_of_generators (u : Eq P Q) (g) : Eq (P.exists_fraction_of_adjoin_eq g) (Q.exists_fraction_of_adjoin_eq g) :=
  let ⟨d, c, α, u, a, b, f⟩ := u; ⟨d, c, α, u, a, b, (Matrix.mul_assoc _ _ _).trans (congrArg (_ * ·) f)⟩
theorem intermediate_field_of_inverse_eq_base {γ : matrix_transformation_group D.n} (g : γ ∈ D.norm_kronecker_eq_mul 3) (u : Q.y = arithmeticAction_1 γ P.y) (v : Q.a = skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ) * P.a) (w : Q.E * intermediate_field_of_polynomial_hypotheses (inv_height_bound_iff_mul_mem γ) = P.E) :
    Eq P Q := ⟨1, Nat.coprime_one_left p, _, exists_intertwining_congruence_element g, u.trans (matrix_action_eq_arithmetic_action _ _).symm, v, w⟩
theorem affine_relations_transfer (u : Eq P Q) (o : P.AffineRelationSystem) : Q.AffineRelationSystem := ⟨(matrix_relation_of_eq u).compatible_lift_of_unit_eval o.1, (matrix_relation_of_eq u).gaussian_twist_jet o.2⟩
theorem etale_solution_of_power_series {x E} (m : c ∈ e.𝒜 3) (u : Eq P ⟨y, a, h * E⟩) (k : a ∈ exists_subgroup_matrix_decomposition D p 3) (o : c.power_series_evaluation_condition x y E) : EtaleSolution P c x h :=
  ⟨m, affine_relations_transfer (equivalence_symm u) ⟨integral_condition_of_series_eval o, k.1⟩, _, u, k, E, o, rfl⟩
theorem exists_data_of_etale_solution {x} (u : EtaleSolution P c x h) : ∃ y a E, Eq P ⟨y, a, h * E⟩ ∧ a ∈ exists_subgroup_matrix_decomposition D p 3 ∧ c.power_series_evaluation_condition x y E := by
  obtain ⟨-, -, ⟨y, a, F⟩, u, k, E, o, rfl⟩ := u
  exact ⟨y, a, E, u, k, o⟩
theorem etale_solution_reindex_iff {x} (u : EtaleSolution P c x h) (v : Eq P Q) : EtaleSolution Q c x h :=
  let ⟨_, _, _, w, k, o⟩ := exists_data_of_etale_solution u; etale_solution_of_power_series u.1 (eq_trans_1 (equivalence_symm v) w) k o
theorem matrix_reduction_of_height_bounds (u : BoundedThetaHom P.y P.a y a) (v : BoundedThetaHom Q.y Q.a y' a') (k : a ∈ exists_subgroup_matrix_decomposition D p 3) (r : local_pair_relation e y a y' a') : CompatibleValuationFamily P Q :=
  let ⟨_, u⟩ := aeval_map_eq_integer_specialization u; let ⟨_, v⟩ := aeval_map_eq_integer_specialization v; ⟨_, _, u, v, k, r⟩
theorem valuation_sub_lt_one_iff {R : Type} [CommRing R] {x x' : R →+* e.w.V} : (∀ f, e.v.ν (x' f - x f).1 < 1) ↔ IsBoundedIndependentPresentation x x' :=
  forall_congr' fun f => e.toLoc.weight_lt_of_boundary_bound.symm.trans (by rw [Valuation.map_sub_swap]; rfl)
variable (D p) in
def translated_modular_norm : Prop := ∀ a ∈ fib_100 D p, ∀ y, ∃ y' a', BoundedThetaHom y a y' a' ∧ a' ∈ exists_subgroup_matrix_decomposition D p 3
theorem translated_norm_of_decomposition (g : ∀ a ∈ fib_100 D p, (∃ N, matrix_level_condition N a) ∧ ∃ d α, Nat.Coprime d p ∧ WeightedPullbackData D D d α ∧ (skew_adjoint_of_hermitian_contraction p α)⁻¹ * a ∈ exists_subgroup_matrix_decomposition D p 3) : translated_modular_norm D p :=
  fun a u _ => let ⟨d, _, c, v, w⟩ := (g a u).2; ⟨_, _, ⟨d, _, c, exists_left_inverse_pullback v, rfl, rfl⟩, inv_skew_adjoint_eq (p := p) v ▸ w⟩
theorem local_orbit_comparison (i : admissible_real_coordinates e.w C y) : ∃ c ∈ e.𝒜 3, ∃ x E, c.power_series_evaluation_condition x y E := e.integral_matrix_bound_data.cover 1 y (Nat.coprime_one_left p) i
variable (h3 : 3 < p)
include h3
theorem local_pair_of_subgroup (r : CompatibleValuationFamily P Q) (u : BoundedThetaHom P.y P.a y a) (v : BoundedThetaHom Q.y Q.a y' a') (k : a ∈ exists_subgroup_matrix_decomposition D p 3) (k' : a' ∈ exists_subgroup_matrix_decomposition D p 3) :
    local_pair_relation e y a y' a' := by
  obtain ⟨P', Q', s, t, j, r⟩ := r
  exact local_pair_relation.exists_congruent_factor h3 (η := 1) r j (by rw [mul_one]; exact (matrix_relation_of_eq s).symm.trans u) (by rw [mul_one]; exact (matrix_relation_of_eq t).symm.trans v) k k'
theorem compatible_valuation_family_symm (r : CompatibleValuationFamily P Q) : CompatibleValuationFamily Q P := let ⟨_, _, s, t, j, r⟩ := r; ⟨_, _, t, s, local_pair_relation.mem_level_three_of_related h3 r j, local_pair_relation.symm r⟩
theorem combine_submodule_power_bounds (r : CompatibleValuationFamily P Q) (r' : CompatibleValuationFamily Q T) : CompatibleValuationFamily P T := by
  obtain ⟨_, _, s, t, j, w⟩ := r'
  obtain ⟨_, _, s', -, j', -⟩ := id r
  exact ⟨_, _, s', t, j', (local_pair_of_subgroup h3 r (matrix_relation_of_eq s') (matrix_relation_of_eq s) j' j).trans w⟩
theorem compatible_valuation_factors (n : translated_modular_norm D p) (r : CompatibleValuationFamily P Q) (g : η ∈ fib_100 D p) : CompatibleValuationFamily (P.exists_congruent_factor η) (Q.exists_congruent_factor η) := by
  obtain ⟨P', Q', s, t, j, r⟩ := r
  obtain ⟨_, _, u, k⟩ := n _ (mul_mem_fiber_index j.1 g) P'.y
  obtain ⟨_, _, v, k'⟩ := n _ (mul_mem_fiber_index (local_pair_relation.mem_level_three_of_related h3 r j).1 g) Q'.y
  exact matrix_reduction_of_height_bounds (((matrix_relation_of_eq s).exists_congruent_factor η).trans u) (((matrix_relation_of_eq t).exists_congruent_factor η).trans v) k (local_pair_relation.exists_congruent_factor h3 r j u v k k')
theorem exists_etale_solution_of_det_transform (n : translated_modular_norm D p) {x E} (m : c ∈ e.𝒜 3) (u : Eq P ⟨y, a, h * E⟩) (g : a ∈ fib_100 D p) (o : c.power_series_evaluation_condition x y E) :
    ∃ c' x' h', EtaleSolution P c' x' h' := by
  obtain ⟨_, _, ⟨d, α, cd, v, rfl, rfl⟩, k⟩ := n a g y
  obtain ⟨c', m', x', E', o'⟩ := local_orbit_comparison (e.norm_sq_mul_pow_le_sum_of_squares d α y v (integral_condition_of_series_eval o))
  obtain ⟨j, -, -, w⟩ := (bounded_correspondence_mul h3 m m' cd v o o').symm
  exact ⟨c', x', h * j.map _, etale_solution_of_power_series m' (eq_trans_1 u ⟨d, cd, α, v, rfl, rfl, by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← w]⟩) k o'⟩
theorem exists_compatible_etale_solution_1 {x x'} (u : EtaleSolution P c x h) (n : IsBoundedIndependentPresentation x x') (h') : ∃ Q, CompatibleValuationFamily P Q ∧ EtaleSolution Q c x' h' := by
  obtain ⟨y, a, E, w, k, o⟩ := exists_data_of_etale_solution u
  obtain ⟨y', E', o'⟩ := e.integral_matrix_bound_data.all c u.1 x'
  obtain ⟨a', r⟩ := exists_local_pair h3 (theta_level_comparison o o' n) k
  exact ⟨⟨y', a', h' * E'⟩, matrix_reduction_of_height_bounds (matrix_relation_of_eq w) BoundedThetaHom.exists_root_reflection_matrix k r, etale_solution_of_power_series u.1 polynomial_eq_self (r.mem_level_three_of_related h3 k) o'⟩
theorem exists_independent_etale_solution {x x'} (u : EtaleSolution P c x h) (r : CompatibleValuationFamily P Q) (v : EtaleSolution Q c' x' h') : ∃ x'' h'', EtaleSolution Q c x'' h'' ∧ IsBoundedIndependentPresentation x x'' := by
  obtain ⟨y, a, E, w, k, o⟩ := exists_data_of_etale_solution u
  obtain ⟨y', a', E', w', k', o'⟩ := exists_data_of_etale_solution v
  obtain ⟨γ, g, s, -⟩ := local_pair_of_subgroup h3 r (matrix_relation_of_eq w) (matrix_relation_of_eq w') k k' 1 one_pos (Nat.coprime_one_left p)
  obtain ⟨x'', E'', h_arg_10390, n⟩ := exists_independent_evaluation (evaluation_action g o) s
  obtain ⟨j, -, rfl⟩ := e.integral_matrix_bound_data.split_frame_polynomial_bound 3 3 c u.1 c' v.1 _ _ _ _ _ _ h_arg_10390 o'
  exact ⟨x'', h' * j, etale_solution_of_power_series u.1 (by rwa [Matrix.mul_assoc]) k' h_arg_10390, n⟩
theorem eq_of_common_etale_solution {x} (u : EtaleSolution P c x h) (r : CompatibleValuationFamily P Q) (v : EtaleSolution Q c x h) : Eq P Q := by
  obtain ⟨y, a, E, w, k, o⟩ := exists_data_of_etale_solution u
  obtain ⟨y', a', E', w', k', o'⟩ := exists_data_of_etale_solution v
  obtain ⟨γ, g, rfl, rfl⟩ := ((c.fr _ _ _ o).2.2 _ _).1 o'
  refine eq_trans_1 w (eq_trans_1 (intermediate_field_of_inverse_eq_base g rfl (eq_of_congruent_coprime_levels h3 fun M m c => ?_) ?_) (equivalence_symm w'))
  · obtain ⟨γ', g', s, t⟩ := local_pair_of_subgroup h3 r (matrix_relation_of_eq w) (matrix_relation_of_eq w') k k' M m c
    exact conjugate_period_lattice_trans (is_symm_congr t) (conjugate_period_lattice_of_intertwining (fun _ => cartier_operator_and_inv k) (inertia_action_of_finite_order e c g' g s))
  · rw [complex_matrix_eq_int_cast]; exact Matrix.mul_assoc _ _ _
theorem eq_one_of_compatible_valuations (n : translated_modular_norm D p) (o : P.AffineRelationSystem) (g : η ∈ exists_subgroup_matrix_decomposition D p 3) (r : CompatibleValuationFamily P (P.exists_congruent_factor η)) : η = 1 := by
  obtain ⟨y, a, u, k⟩ := n _ o.2 P.y
  refine eq_of_congruent_coprime_levels h3 fun M m c => ?_
  obtain ⟨γ, g', s, t⟩ := local_pair_of_subgroup h3 r u (u.exists_congruent_factor η) k (mul_mem_matrix_set k g) M m c
  have := valuation_relation_mul_left (unit_condition_iff_cartier.1 k.2.2) (conjugate_period_lattice_trans (is_symm_congr t) (conjugate_period_lattice_of_intertwining (fun _ => cartier_operator_and_inv k)
    (inertia_action_of_finite_order e c g' (one_mem _) (by rw [one_matrix_action]; exact s))))
  rwa [factor_mul_inv, endpoint_order_one, one_mul, ← mul_assoc, inv_mul_of_mem_fiber h3 k.1, one_mul] at this
omit h3
theorem exists_etale_polynomial_map (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (exists_polynomial_split_frame : polynomial_valuation_condition_13) (e : Loc p) {m : ℕ} {R : Type} [CommRing R] (t : Fin m → R) (pad : comm_ring_condition p R)
    (exists_unique_adic_variable_lift : ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧
      ∀ i, f (MvPolynomial.X i) = Ideal.Quotient.mk _ (t i)) (x : R →+* e.w.V) : ∃ x' : R →+* e.W, IsBoundedIndependentPresentation x (e.ι.comp x') := by
  obtain ⟨⟨-, hϖ, homogeneous_relation_matrix⟩, exists_uniform_valuation_bound_of_is_algebraic, -, -, -, -, lie_bracket_intertwining, -⟩ := exists_bounded_degree_coefficients.2 p e
  let ρ := (IsLocalRing.residue e.w.V).comp e.ι
  have z : ∀ a b : e.w.V, IsLocalRing.residue _ a = IsLocalRing.residue _ b ↔ e.w.V.valuation (a - b : ℂ) < 1 := fun a b => by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]; rfl
  have s : Function.Surjective ρ := fun r => by
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r
    obtain ⟨a, u⟩ := lie_bracket_intertwining r
    exact ⟨a, ((z _ _).2 (e.weight_lt_of_boundary_bound.2 u)).symm⟩
  have k : RingHom.ker ρ = Ideal.span {(p : e.W)} := by
    rw [IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ s), homogeneous_relation_matrix]
    exact congrArg (Ideal.span {·}) (Subtype.ext (e.hϖ.trans (map_natCast e.W.subtype p).symm))
  let ι := RingHom.quotientKerEquivOfSurjective s
  let ξ := ι.symm.toRingHom.comp ((IsLocalRing.residue _).comp x)
  choose τ hτ using fun i => Ideal.Quotient.mk_surjective (ξ (t i))
  obtain ⟨x', ⟨u, -⟩, -⟩ := exists_polynomial_split_frame p m R t pad exists_unique_adic_variable_lift e.W _ (k ▸ exists_uniform_valuation_bound_of_is_algebraic.2) (k ▸ Ideal.mem_span_singleton_self _) ξ τ hτ
  exact ⟨x', fun f => (z _ _).1 (ι.symm_apply_eq.1 (RingHom.congr_fun u f).symm)⟩
omit [Fact p.Prime] in
theorem finsupp_weight_bound (s : HomogeneousMonomialCircuit) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i
  have := (s.s.w i).2
  rw [abs_le]; omega
omit [Fact p.Prime] in
theorem affine_relations_of_lt_prime (e : Loc p) {c : ℕ} (l : c < p) : growth_subalgebra.AffineRelationSystem c e.w.V.toSubring := by
  have n : (c.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 c.factorial_ne_zero
  obtain ⟨a, b, u⟩ := Nat.isCoprime_iff_coprime.2 (e.v.hp.1.coprime_iff_not_dvd.2 fun t => l.not_ge (e.v.hp.1.dvd_factorial.1 t))
  refine ⟨_, (e.w.V.valuation_le_one_iff _).1 ?_, inv_mul_cancel₀ n⟩
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 n), ← not_lt]
  intro t
  have i : ∀ (a : ℤ) (z : ℂ), e.w.V.valuation z < 1 → e.w.V.valuation (a * z) < 1 := fun a z w => by
    rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right ((e.w.V.valuation_le_one_iff _).2 (intCast_mem _ a)) zero_le' w
  have := Valuation.map_add_lt _ (i a _ e.w.lt) (i b _ t)
  rw [show (a * p + b * c.factorial : ℂ) = 1 by exact_mod_cast u, map_one] at this
  exact lt_irrefl _ this
theorem dist_le_of_rare_residue_error (grp : even_theta_relations_condition_5) (exists_integral_intertwiner_1 : exists_group_element_intertwining) (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (exists_polynomial_split_frame : polynomial_valuation_condition_13) (ring_criterion_of_congruent_lifts : prime_integrality_condition_1) (fb : ComplexMatrixHypotheses) (exists_adjoint_orbit_coordinates : growth_subalgebra.valuation_ring_membership_and_factorization) : valuation_reduction_principle := fun D C g complexity_select_option => by
  obtain ⟨c1, -, grp⟩ := grp D C g complexity_select_option
  obtain ⟨c2, -, exists_integral_intertwiner_1⟩ := exists_integral_intertwiner_1 D C g complexity_select_option
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, ring_criterion_of_congruent_lifts⟩ := ring_criterion_of_congruent_lifts D C g complexity_select_option
  obtain ⟨integer_ring_criterion_of_saturation, -, fb⟩ := fb _ _ g.H g.hH.1
  obtain ⟨curve_point_bound_of_auxiliary_bounds, -, exists_adjoint_orbit_coordinates⟩ := exists_adjoint_orbit_coordinates _ _ g.H g.hH.1
  refine ⟨c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + curve_point_bound_of_auxiliary_bounds + 3, by omega, fun p _ e he hc => ?_⟩
  obtain ⟨extend_with_witnesses, G2, assemble_complex_blocks, -⟩ := grp p e he (by omega)
  replace exists_integral_intertwiner_1 := exists_integral_intertwiner_1 p e he (by omega)
  replace ring_criterion_of_congruent_lifts := ring_criterion_of_congruent_lifts p e he (by omega)
  subst he
  have h3 : 3 < p := by omega
  have n := translated_norm_of_decomposition assemble_complex_blocks
  refine ⟨fun P o => ?_, fun P Q => ⟨equivalence_symm, fun r => ⟨compatible_valuation_family_symm h3 r, fun T t => t.elim (combine_submodule_power_bounds h3 r) fun t => ?_,
    fun η => compatible_valuation_factors h3 n r⟩⟩, fun P c x h u => ⟨fun η g => ?_, fun Q c' x' h' r v => ?_, fun x' t => exists_compatible_etale_solution_1 h3 u (valuation_sub_lt_one_iff.1 t),
      fun Q => eq_of_common_etale_solution h3 u, fun η g c' x' h' v => ?_⟩⟩
  · obtain ⟨y, a, u, k⟩ := n _ o.2 P.y
    obtain ⟨c, m, x, E, w⟩ := local_orbit_comparison (u.compatible_lift_of_unit_eval o.1)
    obtain ⟨F, v⟩ := exists_equal_theta_data (P := (⟨y, a, (1 : transform_compatible e.s.N ℂ) * E⟩ : WittCoordinateLift e)) u
    have t := etale_solution_of_power_series m v k w
    refine ⟨matrix_reduction_of_height_bounds u u k (local_pair_relation.exists_root_reflection_matrix (u.compatible_lift_of_unit_eval o.1)), ⟨F, c, x, t⟩, ?_, fun η => eq_one_of_compatible_valuations h3 n o⟩
    obtain ⟨x', mem_succ_of_bounded_iteration⟩ := exists_etale_polynomial_map exists_bounded_degree_coefficients exists_polynomial_split_frame e.toLoc c.t ⟨c.aeval_mem_span_of_quotient_span, c.tendsto_of_completion_fixed⟩ c.exists_unique_adic_variable_lift x
    obtain ⟨Q, ⟨_, _, s, s', j, r⟩, t'⟩ := exists_compatible_etale_solution_1 h3 t mem_succ_of_bounded_iteration ((1 : transform_compatible e.s.N e.K).map e.K.subtype)
    obtain ⟨⟨φ, l⟩, ok⟩ := ring_criterion_of_congruent_lifts 3 c m
    obtain ⟨-, exists_uniform_valuation_bound_of_is_algebraic, -, affine_lie_morphism_of_torsion_fixed, -⟩ := exists_bounded_degree_coefficients.2 p e.toLoc
    obtain ⟨⟨G, f, -⟩, wn⟩ := fb ⊤ p e.μ prod_vars_is_homogeneous (by omega) (finsupp_weight_bound _) _ _ _ (ok φ l).1 _ e.valuation_ring_endomorphism x' exists_uniform_valuation_bound_of_is_algebraic affine_lie_morphism_of_torsion_fixed
    obtain ⟨g, ⟨⟨i, -⟩, -⟩, rfl⟩ := (wn G f).1
    refine ⟨Q, (p : e.K) • ((bounded_bilinear_relation_complexity p e.H e.μ e.W * g).map e.W.subtype)⁻¹, matrix_reduction_of_height_bounds (matrix_relation_of_eq s :) (matrix_relation_of_eq s') j r, one_mem _, c, x', t', φ, _, l,
      f, ?_⟩
    rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one, smul_mul_assoc, nonsing_inv_mul]
    rw [← isUnit_iff_isUnit_det, Matrix.map_mul, bounded_bilinear_relation_complexity, diagonal_map (map_zero _)]
    refine .mul (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => ?_)) (i.map e.W.subtype.mapMatrix)
    rw [map_pow, map_natCast, ← e.hϖ]
    exact e.ϖ.isUnit.pow _
  · obtain ⟨_, _, s, s', j, r⟩ := r
    exact ⟨_, _, s, eq_trans_1 (equivalence_symm t) s', j, r⟩
  · obtain ⟨y, a, E, w, k, o⟩ := exists_data_of_etale_solution u
    exact exists_etale_solution_of_det_transform h3 n u.1 (congruent_factor_compatibility w η) (mul_mem_fiber_index k.1 (G2 g)) o
  · obtain ⟨x'', h'', s, t⟩ := exists_independent_etale_solution h3 u r v
    exact ⟨x'', h'', s, valuation_sub_lt_one_iff.2 t⟩
  obtain ⟨y, a, E, w, k, o⟩ := exists_data_of_etale_solution u
  obtain ⟨y', a', E', w', k', o'⟩ := exists_data_of_etale_solution v
  obtain ⟨d, cd, α, hk, (rfl : y' = trdeg_of_independent_coordinate_polynomials α y), (rfl : a' = skew_adjoint_of_hermitian_contraction p α * (a * η)), f⟩ := eq_trans_1 (equivalence_symm (congruent_factor_compatibility w η)) w'
  obtain ⟨j, -, fl, t⟩ := bounded_correspondence_mul h3 u.1 v.1 cd hk o o'
  have coordinate_evaluation_condition : ∀ k ∈ exists_subgroup_matrix_decomposition D p 3, k ∈ e.eventual_transform_set := fun k u => ⟨1, 1, k, u, orbit_approximation_even_scale, by rw [endpoint_order_one, one_mul],
    fun _ _ _ _ E _ => ⟨1, one_mem _, by rw [transform_single_one, Matrix.mul_one, Matrix.one_mul]⟩⟩
  have I := (extend_with_witnesses e.eventual_transform_set (.inl (.inr rfl))).2
  have s := (I _ (coordinate_evaluation_condition a k)).2.2 η g
  obtain ⟨d₀, α₀, κ, k₀, hk₀, f₀, split_frame_polynomial_bound⟩ := (I _ (coordinate_evaluation_condition _ k')).2.2 _ (I _ s).2.1
  rw [mul_assoc, mul_inv_of_mem_fiber h3 (G2 s), mul_one] at f₀
  obtain ⟨g₁, m₁, e₁⟩ := split_frame_polynomial_bound c u.1 x y E o
  obtain ⟨g₂, m₂, e₂⟩ := exists_integral_intertwiner_1 _ _ (weighted_pullback_comp (exists_left_inverse_pullback hk₀) hk) (by rwa [local_matrix_map_mul, f₀, ← mul_assoc, pullback_factor_inv_mul hk₀, one_mul]) c u.1 x y E o
  obtain ⟨g₃, m₃, rfl⟩ := e.integral_matrix_bound_data.split_frame_polynomial_bound 3 3 c u.1 c' v.1 _ _ _ _ _ _ o o'
  refine ⟨j.map e.w.V.subtype, (exists_adjoint_orbit_coordinates ⊤ ℂ e.w.V (affine_relations_of_lt_prime e.toLoc (by omega)) _ ?_).1 fun i i' => (j i i').2, fun i i' l => ?_,
    mul_right_cancel_of_evaluation o (f.symm.trans ((Matrix.mul_assoc _ _ _).trans (by rw [t, Matrix.mul_assoc])))⟩
  · rw [mul_right_cancel_of_evaluation o (t.symm.trans (show _ = g₃ * (g₁ * g₂) * E by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← e₂, ← Matrix.mul_assoc g₁, ← e₁, Matrix.mul_assoc, ← matrix_lift_mul_2,
        ← mul_assoc, mul_inv_eq_one_of_weighted_pullback hk₀, one_mul]))]
    exact mul_mem m₃ (mul_mem m₁ m₂)
  · have := e.hH.2.2 i
    have := e.hH.2.2 i'
    exact (congrArg e.w.V.subtype (fl i i' (Fin.lt_def.2 (by omega)))).trans (map_zero _)

end finite_scale_index.RankedValueSpace.A
