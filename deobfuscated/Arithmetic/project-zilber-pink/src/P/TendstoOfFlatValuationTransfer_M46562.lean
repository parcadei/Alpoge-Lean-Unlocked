import P.ExistsFixedTripotentOfIdempotent_M13937
import P.FiniteScaleCoreCondition_M49448

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.power_series_evaluation_condition
open Matrix RankedValueSpace RankedValueSpace.K RankedValueSpace.A RankedValueSpace.BoundedLieFiltration IsHypersurfacePresentation
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses Over permutation_support_condition pairing_condition_of_abs_det_le)
variable {p d N M M' : ℕ} [Fact p.Prime] {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {α α' β β' : transform_compatible D.n ℚ} {e : RationalMatrixAlgebraConditions D 𝒞 p} {E E' Z Z' : OrthogonalTripotentDecomposition e}
  {y : complex_coordinate_condition D.n ℝ} {b : OrthogonalParitySystem e (3 * M)} {b' : OrthogonalParitySystem e (3 * M')} {n n' : valuation_polynomial_data_1 e} {x : ℂ}
theorem anticommutation_of_bounded : Bou_100 e.w E E' → CanonicalAnticommutationRelations e.w.V E E' := fun ⟨_, u, _, r⟩ => r ▸ anticommutation_of_unit_mul (f := e.w.V.subtype) (fun w => w.2) u
theorem contraction_mem_subgroup : PairedRepresentationBounds e N α y → WeightedPullbackData D D (p ^ (2 * N)) α ∧ integral_matrix_polynomial_bound.admissible_real_coordinates e.w 𝒞 y ∧ skew_adjoint_of_hermitian_contraction p α ∈ exists_subgroup_matrix_decomposition D p 3 :=
  fun ⟨v, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, o, _⟩ => ⟨h, integral_condition_of_series_eval o, projection_mem_subgroup h v⟩
theorem exists_right_inverse_up_to_prime_power (γ : growth_subalgebra.PairedRepresentationBounds e.H e.W) : n ∈ PeriodPairCorrespondence p e.H e.μ e.valuation_ring_endomorphism N → ∃ m, n * m = (p : e.W) ^ (4 * N) • 1 ∧ m * n = (p : e.W) ^ (4 * N) • 1 := by
  rintro ⟨ν, g, ⟨h, -⟩, l, rfl⟩
  obtain ⟨g', -, a, b⟩ := γ.exists_right_inverse_mem h
  obtain ⟨r, k⟩ : ∃ r, integral_exponent_matrix p e.H e.μ N ν e.W * diagonal r = (p : e.W) ^ (4 * N) • 1 := ⟨_, by
    rw [integral_exponent_matrix, diagonal_mul_diagonal, smul_one_eq_diagonal]
    refine congrArg diagonal (funext fun i => pow_mul_pow_sub _ (Int.toNat_le.2 ?_))
    have := abs_le.1 (l i)
    have := mul_le_mul_of_nonneg_left (abs_le.1 (functional_vanishes_on_subspace e.toHomogeneousMonomialCircuit i)).1 (Int.natCast_nonneg N)
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    omega⟩
  exact ⟨g' * diagonal r, by rw [mul_assoc, ← mul_assoc g, a, one_mul, k], by
    rw [mul_assoc, ← mul_assoc _ _ g, integral_exponent_matrix, commute_diagonal, ← integral_exponent_matrix, k, smul_mul_assoc, one_mul, mul_smul_comm, b]⟩
theorem exists_unit_mul_of_valuation (w : comm_ring_condition p e.W) {m g ε : valuation_polynomial_data_1 e} (h : m * n = (p : e.W) ^ (4 * N) • 1) (u : IsUnit g) (c : val_166 p (4 * N + 1) g ε) :
    ∃ k, IsUnit k ∧ n * ε = k * (n * g) := by
  choose r k using fun i j => Ideal.mem_span_singleton.1 (c i j)
  obtain ⟨g', a⟩ := u.exists_left_inv
  refine ⟨1 - (p : e.W) • (n * of r * g' * m), (isUnit_iff_isUnit_det _).2 (is_unit_of_congruent w.2 isUnit_one (Ideal.mem_span_singleton.1
    (Ideal.Quotient.eq.1 ?_))), ?_⟩
  · rw [RingHom.map_det, map_sub, map_one, map_one, show (Ideal.Quotient.mk _).mapMatrix ((p : e.W) • _) = 0 from Matrix.ext fun _ _ =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (dvd_mul_right _ _)), sub_zero, det_one]
  · rw [sub_mul, one_mul, smul_mul_assoc, mul_assoc _ m, ← mul_assoc m, h, smul_mul_assoc, one_mul, mul_smul_comm, mul_assoc _ g', a, mul_one,
      smul_smul, ← pow_succ', ← mul_smul_comm, ← mul_sub, ← show g - ε = _ • of r from Matrix.ext k, sub_sub_cancel]
theorem associated_of_weighted_estimates {m m' : valuation_polynomial_data_1 e} (h : n * m = (p : e.W) ^ N • 1) (h' : n' * m' = (p : e.W) ^ N • 1) (r : CanonicalAnticommutationRelations e.w.V (bounded_weighted_family_estimate e n) (bounded_weighted_family_estimate e n')) :
    ∃ g, IsUnit g ∧ n' = g * n := by
  have t : ∀ {n n' m : valuation_polynomial_data_1 e} {k}, n * m = (p : e.W) ^ N • 1 → GeneratedFunctionAlgebra e.w.V k → bounded_weighted_family_estimate e n' = k * bounded_weighted_family_estimate e n → ∃ G, bounded_weighted_family_estimate e G = k := fun {n n' m k} h u r => by
    have : k = ((p : ℂ) ^ N)⁻¹ • bounded_weighted_family_estimate e (n' * m) := by
      rw [action_mul_apply, r, mul_assoc, ← action_mul_apply, h, weighted_family_prime_smul, weighted_estimate_one, mul_smul_comm, mul_one, inv_smul_smul₀ (ad_sq_sub_two_i_smul_ad_eq_zero N)]
    exact ⟨of fun i j => ⟨⟨k i j, this ▸ mul_mem (inv_mem (pow_mem (natCast_mem e.K p) N)) ((n' * m) i j).1.2⟩, u i j⟩, rfl⟩
  obtain ⟨k, k', u, u', i, r⟩ := r
  obtain ⟨G', rfl⟩ := t h' u' (n' := n) (by rw [r, ← mul_assoc, i, one_mul])
  obtain ⟨G, rfl⟩ := t h u r
  rw [← action_mul_apply] at i r
  exact ⟨G, .of_mul_eq_one G' (mul_eq_one_comm.1 (eq_of_weighted_matrix_eq (i.trans weighted_estimate_one.symm))), eq_of_weighted_matrix_eq r⟩
variable (x α Z) in
def ValuationPullbackBounds : Prop := ∃ β, int_102 D p β ∧ ∃ M, M.Coprime p ∧ ∃ b ∈ e.𝒜 (3 * M), ∃ ξ E, b.power_series_evaluation_condition ξ (trdeg_of_independent_coordinate_polynomials (β * α) D.y₀) E ∧
  CanonicalAnticommutationRelations e.w.V Z (x • (E * intermediate_field_of_polynomial_hypotheses (β * α)))
theorem ValuationPullbackBounds.reindex_bounded_family (k : int_102 D p β) : ValuationPullbackBounds (β * α) Z x → ValuationPullbackBounds α Z x := fun ⟨_, k', r⟩ => ⟨_, projection_mul_vec_2 k' k, by rwa [mul_assoc]⟩
section
variable (h3 : 3 < p) (up : integral_matrix_polynomial_bound.SubobjectUltraproduct e.𝒜)
include h3 up
theorem exists_compatible_power_series_evaluation (c : M.Coprime p) (m : b ∈ e.𝒜 _) {ξ} (o : b.power_series_evaluation_condition ξ y E) : ∃ a ∈ e.𝒜 3, ∃ x E', a.power_series_evaluation_condition x y E' ∧ CanonicalAnticommutationRelations e.w.V E E' := by
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  have t := trace_one_ne_zero_of_finite_extension y
  obtain ⟨a, map_tensor_action_1, x, E', u⟩ := e.integral_matrix_bound_data.cover 1 y (Nat.coprime_one_left p) (integral_condition_of_series_eval o)
  obtain ⟨a', ma', x', η, g, ⟨F, u'⟩, rfl, w⟩ := up _ M l c a map_tensor_action_1 x y E' u
  obtain ⟨f, -, ψ, ψ', j, j', ζ, v, v', rfl, rfl, F'', u''⟩ := e.integral_matrix_bound_data.meet _ a' ma' b m x' ξ y F E u' o
  have A := local_section_correspondence h3 l l v u'' (t.symm ▸ u')
  have B := local_section_correspondence h3 l l v' u'' (t.symm ▸ o)
  have B' := local_section_correspondence h3 l dvd_rfl w u' (t.symm ▸ u)
  rw [transform_single_one, Matrix.mul_one] at A B B'
  exact ⟨a, map_tensor_action_1, _, E', u, (anticommutation_of_bounded B).symm.trans ((anticommutation_of_bounded A).trans (anticommutation_of_bounded B'))⟩
theorem ValuationPullbackBounds.paired_splitting_comparison : ValuationPullbackBounds α Z x → ValuationPullbackBounds α Z' x → CanonicalAnticommutationRelations e.w.V Z Z' := by
  rintro ⟨β, k, M, c, b, m, ξ, E, o, r⟩ ⟨β', k', M', c', b', m', coordinate_values, E', o', r'⟩
  obtain ⟨a, map_tensor_action_1, _, F, u, s⟩ := exists_compatible_power_series_evaluation h3 up c m o
  obtain ⟨a', ma', _, F', u', s'⟩ := exists_compatible_power_series_evaluation h3 up c' m' o'
  obtain ⟨d, cd, h⟩ := projection_mul_vec_2 k' (intertwining_inv k)
  have q : β' * β⁻¹ * (β * α) = β' * α := by rw [mul_assoc, ← mul_assoc _ β, inv_mul_of_weighted_pullback k.choose_spec.2, one_mul]
  have := (s.trans ((anticommutation_of_bounded (bounded_correspondence_mul h3 map_tensor_action_1 ma' cd h u (by rwa [← action_iff_mul_action, q]))).trans (s'.symm.mul _))).mul (intermediate_field_of_polynomial_hypotheses (β * α))
  rw [Matrix.mul_assoc, ← matrix_lift_mul_2, q] at this
  exact (r.trans (this.smul x)).trans r'.symm
end
def monomial_parameter_count_condition : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => (∀ N α y β β' α', PairedRepresentationBounds e N α y → int_102 D p β → int_102 D p β' → α' * β = β' * α →
    WeightedPullbackData D D (p ^ (2 * N)) α' → integral_matrix_polynomial_bound.Eqv p 3 α' 1 → PairedRepresentationBounds e N α' (trdeg_of_independent_coordinate_polynomials β y)) ∧
  ∀ N α β y, PairedRepresentationBounds e N α (trdeg_of_independent_coordinate_polynomials β y) → int_102 D p β → ∃ β' α₀, int_102 D p β' ∧ β' * α₀ = α * β ∧ PairedRepresentationBounds e N α₀ y
theorem symmetric_transform_components (residue_approximation_of_discrete_norm : complexity_derivative_condition) (gp : even_theta_relations_condition_5) : monomial_parameter_count_condition := predicate_modus_ponens residue_approximation_of_discrete_norm <| predicate_modus_ponens gp <| determinant_equations_of_extension fun D C p _ e _ h3 _ gp _ residue_approximation_of_discrete_norm => by
  refine (fun h k => ⟨h, k h⟩ : _ → (_ → _) → _) (fun N α y β β' α' g k k' q h v => ?_) fun t N α β y g k => ?_
  · have c := Nat.coprime_one_left p
    have i := e.norm_sq_mul_pow_le_sum_of_squares _ _ _ k.choose_spec.2 (contraction_mem_subgroup g).2.1
    obtain ⟨a, m, ξ, E, o⟩ := e.integral_matrix_bound_data.cover 1 _ c i
    obtain ⟨a', m', coordinate_values, E', o'⟩ := e.integral_matrix_bound_data.cover 1 _ c (e.norm_sq_mul_pow_le_sum_of_squares _ _ _ h i)
    obtain ⟨U, x, x', Γ, f, z, s, rfl, rfl, t⟩ := residue_approximation_of_discrete_norm N α y β β' α' g k k' q h 1 c a m a' m' ξ coordinate_values E E' o o'
    exact ⟨v, 1, c, a, m, a', m', U, x, x', Γ, f, z, s, t⟩
  have h := (contraction_mem_subgroup g).1
  have b := k.choose_spec.2
  obtain ⟨-, d, β', c, b', u⟩ := gp.2.2.1 _ (skew_adjoint_mem_fiber (weighted_pullback_comp h b))
  have k' : int_102 D p β' := ⟨d, c, b'⟩
  rw [inv_skew_adjoint_eq b', ← local_matrix_map_mul] at u
  have := t N α _ _ _ (β'⁻¹ * (α * β)) g (intertwining_inv k) (intertwining_inv k') (by rw [mul_assoc, mul_assoc, mul_inv_eq_one_of_weighted_pullback b, mul_one])
    (exists_coprime_multiplier e.w (weighted_pullback_comp (exists_left_inverse_pullback b') (weighted_pullback_comp h b)) u (by
      rw [matrix_lift_mul_2, matrix_lift_mul_2, ← mul_smul_comm, ← smul_mul_assoc]
      exact (generated_function_algebra_of_intertwining _ (intertwining_inv k')).mul ((scaled_matrix_mem_generated_algebra _ h).mul (generated_function_algebra_of_intertwining _ k))) (by
      rw [inv_eq_right_inv (growth_subalgebra.binary_lie_comparison_property.mul_reverse_mul_eq_one (inv_mul_of_weighted_pullback b') (growth_subalgebra.binary_lie_comparison_property.mul_reverse_mul_eq_one (mul_inv_eq_one_of_weighted_pullback h) (mul_inv_eq_one_of_weighted_pullback b))), matrix_lift_mul_2, matrix_lift_mul_2, ← smul_mul_assoc, ← mul_smul_comm]
      exact ((generated_function_algebra_of_intertwining _ (intertwining_inv k)).mul (scaled_matrix_mem_generated_algebra _ (exists_left_inverse_pullback h))).mul (generated_function_algebra_of_intertwining _ k'))) (eqv_of_affine_relation three_pos (by rw [endpoint_order_one]; exact u.2.1))
  rw [← action_iff_mul_action, inv_mul_of_weighted_pullback b, trace_one_ne_zero_of_finite_extension] at this
  exact ⟨β', _, k', by rw [← mul_assoc, mul_inv_eq_one_of_weighted_pullback b', one_mul], this⟩
def polynomial_height_condition_44 : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => ∀ N E₀, ArithmeticProjectorData e E₀ → ∀ n ∈ PeriodPairCorrespondence p e.H e.μ e.valuation_ring_endomorphism N,
  ∃ α, PairedRepresentationBounds e N α D.y₀ ∧ ValuationPullbackBounds α (bounded_weighted_family_estimate e n * E₀) (p ^ (2 * N))
theorem lie_bracket_intertwining (w : automorphic_norm_condition_1) (eval_sum_smul_basis : analytic_polynomial_family_condition_2) (arithmetic_analytic_parametrization_base_change : prime_integrality_condition_1) (cn : integral_polynomial_condition_7) (nb : mul_pair_matrix_eq_mul_single) (compatible_lift_of_unit_eval : valuation_polynomial_compatibility_1) (ge : product_locus_dimension_bound_1) (exists_valuation_comparison_family : valuation_polynomial_condition_4) (tr : monomial_parameter_count_condition) : polynomial_height_condition_44 :=
  predicate_modus_ponens arithmetic_analytic_parametrization_base_change <| predicate_modus_ponens (toE (toP cn)) <| predicate_modus_ponens nb <| predicate_modus_ponens compatible_lift_of_unit_eval <| predicate_modus_ponens ge <| predicate_modus_ponens exists_valuation_comparison_family <| predicate_modus_ponens tr <| predicate_modus_ponens (toE (toP bounded_analytic_chart_of_prime)) <|
    determinant_equations_of_extension fun D C p _ e _ h3 _ K _ tr _ exists_valuation_comparison_family _ ge _ compatible_lift_of_unit_eval _ nb _ cn _ arithmetic_analytic_parametrization_base_change N E₀ definable_coordinate_bounds n hn => by
  have c := Nat.coprime_one_left p
  have W := exists_nonarchimedean_approximation w e.toLoc
  obtain ⟨-, exists_uniform_valuation_bound_of_is_algebraic, -, h_le_7245, -⟩ := w.2 p e.toLoc
  obtain ⟨-, -, -, ⟨i, ch, -⟩, -⟩ := e.weighted_monomial_mem.symplectic_phase_eq.2
  obtain ⟨a₀, m₀, h_loc_13854, F, h_loc_18639⟩ := e.integral_matrix_bound_data.cover 1 _ c ⟨i, ch⟩
  obtain ⟨φ₀, l₀⟩ := (arithmetic_analytic_parametrization_base_change _ a₀ m₀).1
  have t := (trace_one_ne_zero_of_finite_extension D.y₀).symm
  obtain ⟨a, m, -, -, ξ, φ, -, ⟨F', o⟩, -, l, fl⟩ := e.integral_matrix_bound_data.can _ a₀ m₀ φ₀ h_loc_13854 _ F l₀ h_loc_18639 (e.integral_matrix_bound_data.hs _ a₀ m₀ φ₀ 1 1 h_loc_13854 F l₀ c orbit_approximation_even_scale (t ▸ h_loc_18639))
  have ok := ((arithmetic_analytic_parametrization_base_change _ a m).2 φ l).1
  obtain ⟨x₀, -, rfl, -⟩ := definable_coordinate_bounds.2 1 c a m 1 ξ F' identity_intertwining (t ▸ o)
  obtain ⟨-, ⟨U, x, n1, power_growth_estimate_of_le_pow⟩, polynomial_bound_by_sixth_power⟩ := nb 1 c a m
  obtain ⟨y, -⟩ := power_growth_estimate_of_le_pow e.W (.id _) x₀ exists_uniform_valuation_bound_of_is_algebraic.2 ⟨_, _, _, o, fun c _ => ⟨_, rfl, rfl⟩⟩
  obtain ⟨J, I, π, ⟨h1, h2, -, h4⟩, -, -⟩ := (polynomial_bound_by_sixth_power U x n1).2.2 φ (4 * N + 1) l (polynomial_expression_map x ▸ (is_unit_of_bifiltration_1 (functional_vanishes_on_subspace e.toHomogeneousMonomialCircuit) a.aeval_mem_span_of_quotient_span ok.wn fun i j h =>
    fl i j (by
      have := e.hH.2.2 i
      have := e.hH.2.2 j
      rw [Fin.lt_def]
      omega)).map x)
  have pt : ∀ {V : weighted_degree e} {𝒪}, V.polynomial_ideal_point_set_condition 𝒪 → ¬ (p : V.S) ∣ 1 → ∃ z, z ∈ 𝒪 := fun h k => by_contra fun q => k (h 1 fun z _ o => (q ⟨z, o⟩).elim)
  have valuation_eq_uniformizer_pow_2 : ∀ {A : Type} [CommRing A], (differential_lie_comparison_reindex p A).IsPrime → ¬ (p : A) ∣ 1 := fun h k =>
    h.ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.mem_span_singleton.2 k))
  obtain ⟨z₀, -⟩ := pt (eval_sum_smul_basis p _ _ J W).2.2.2.1 fun k => valuation_eq_uniformizer_pow_2 W.2.2.1.isPrime (map_one y ▸ prime_dvd_map y (h4 1 (by rwa [map_one])))
  obtain ⟨V₀, π₀, -, g1, g2, -⟩ := power_series_map_of_derivations W eval_sum_smul_basis exists_uniform_valuation_bound_of_is_algebraic.2 W.2.2.1.isPrime z₀
  have pl := fun U I => ((cn _ _ _ ok e.W rfl e.valuation_ring_endomorphism U W h_le_7245).2 (4 * N + 1) I).1
  obtain ⟨I₀, -, ist_101, -⟩ := pl J I V₀ π₀ g1
  obtain ⟨a', κ, V, π', x', g, ⟨m', h_arg_9792, s1, s2, fa⟩, mollify_support_and_fderiv⟩ := ge N 1 c a m V₀ φ I₀ l (by rw [ist_101, h2]; exact (n1.pull h1).pull g1) g2 n hn
  obtain ⟨I₁, -, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, -⟩ := pl V₀ I₀ V π' s1
  rw [← derivation_coordinate_eq_sum, ← deriv_eq_sub_base_value] at fa
  obtain ⟨z, s, β, E, ε, h_loc_9736, v, rfl, cp⟩ := pt (compatible_lift_of_unit_eval _ E₀ definable_coordinate_bounds 1 c a m V φ I₁ l fa.nb.1 1 ⟨one_mem _, map_one e.valuation_ring_endomorphism.mapMatrix⟩) (valuation_eq_uniformizer_pow_2 mollify_support_and_fderiv)
  obtain ⟨α, y, -, t⟩ := (exists_valuation_comparison_family 1 c a m a' m' N κ V _ x' _ fa).2.2.2.2.1 _ (section_comp_inclusion s)
  obtain ⟨γ, -, t⟩ := exists_translated_indicator_decomposition (fun _ => cartier_operator_and_inv h_arg_9792) t v
  obtain ⟨-, t2, E₁, E', v₁, v₂, q⟩ := id t
  obtain ⟨β', α₀, k', r, g_of_lefschetz_and_symmetric_operators⟩ := tr.2 N _ β _
    ⟨level_equiv_of_indicator_decomposition dvd_rfl h_arg_9792 t, 1, c, a, m, a', m', V, _, x', _, fa.symplectic_similitude_restriction (is_symm_congr t2), z, s, indicator_decomposition_change_index (is_symm_congr t2) t⟩ h_loc_9736
  refine ⟨α₀, g_of_lefschetz_and_symmetric_operators, β', k', 1, c, a', m', _, E', by rwa [r, action_iff_mul_action], ?_⟩
  obtain ⟨n', -, a1⟩ := exists_right_inverse_up_to_prime_power (K _ e.W (eventually_one_le_weighted_norm_sq e.w e.K.subtype)).1 hn
  obtain ⟨k, u, a2⟩ := exists_unit_mul_of_valuation exists_uniform_valuation_bound_of_is_algebraic a1 (I₁.fr.1.1.1.map z.mapMatrix) cp
  rw [one_mul] at a2
  change _ = bounded_weighted_family_estimate e (Matrix.map _ z) * E₁ at q
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp, s, power_series_evaluation_unique h3 dvd_rfl v₁ v, mul_assoc, action_mul_apply, Matrix.mul_assoc] at q
  rw [r, matrix_lift_mul_2 _ β, ← Matrix.mul_assoc E', ← Matrix.smul_mul, q, ← Matrix.mul_assoc, ← Matrix.mul_assoc (bounded_weighted_family_estimate e n), ← action_mul_apply, a2, action_mul_apply k,
    Matrix.mul_assoc (bounded_weighted_family_estimate e k)]
  exact ((anticommutation_relations_of_unit u).symm.trans (anticommutation_relations_of_unit (s2.1.map z.mapMatrix))).mul _

theorem period_jacobian_relation (w : automorphic_norm_condition_1) (admissible_polynomial_family_estimate : continuous_measure_bound_1) (definable_coordinate_bounds : finite_family_index_3) (transfer_invariant_valuation_predicate : exists_adjoint_weight_projector) (up : finite_scale_core_condition) (tr : monomial_parameter_count_condition) (exists_injective_matrix_extension : polynomial_height_condition_44) : number_field_mv_polynomial_condition :=
  predicate_modus_ponens (toE admissible_polynomial_family_estimate) <| predicate_modus_ponens definable_coordinate_bounds <| predicate_modus_ponens transfer_invariant_valuation_predicate <| predicate_modus_ponens up <| predicate_modus_ponens tr <| predicate_modus_ponens exists_injective_matrix_extension <| predicate_modus_ponens (toE (toP bounded_analytic_chart_of_prime)) <|
    determinant_equations_of_extension fun D C p _ e _ h3 _ K _ exists_injective_matrix_extension _ tr _ up _ transfer_invariant_valuation_predicate _ ⟨E₀, definable_coordinate_bounds⟩ _ admissible_polynomial_family_estimate N β h_loc_9736 => by
  obtain ⟨-, exists_uniform_valuation_bound_of_is_algebraic, -⟩ := w.2 p e.toLoc
  obtain ⟨g1, s, sl, g2⟩ := admissible_polynomial_family_estimate N
  choose! A A1 A2 using exists_injective_matrix_extension N E₀ definable_coordinate_bounds
  obtain ⟨F, t, ht, f, rfl⟩ := definable_coordinate_bounds.1
  obtain ⟨S, hS⟩ := f.sec
  obtain ⟨t', -, tt⟩ := growth_subalgebra.binary_lie_comparison_property.exists_right_inverse_mem_1 ht
  have is_term_sum : ∀ n ∈ s, ∀ n' ∈ s, CanonicalAnticommutationRelations e.w.V (bounded_weighted_family_estimate e n * (t * bounded_weighted_family_estimate e F)) (bounded_weighted_family_estimate e n' * (t * bounded_weighted_family_estimate e F)) → n = n' := fun n a n' a' r => by
    have := (r.mul (bounded_weighted_family_estimate e S)).mul t'
    simp only [Matrix.mul_assoc _ _ (bounded_weighted_family_estimate e S), exists_local_analytic_test hS, mul_one, mul_assoc, tt] at this
    obtain ⟨_, b, -⟩ := exists_right_inverse_up_to_prime_power (K _ e.W (eventually_one_le_weighted_norm_sq e.w e.K.subtype)).1 (sl a)
    obtain ⟨_, b', -⟩ := exists_right_inverse_up_to_prime_power (K _ e.W (eventually_one_le_weighted_norm_sq e.w e.K.subtype)).1 (sl a')
    exact (g2 n' (sl a')).unique ⟨a, associated_of_weighted_estimates b b' this⟩ ⟨a', 1, isUnit_one, (one_mul _).symm⟩
  have separating_coordinates_smul : ∀ {x Z}, x ∈ PeriodPairCorrespondence p e.H e.μ e.valuation_ring_endomorphism N → CanonicalAnticommutationRelations e.w.V (bounded_weighted_family_estimate e x * bounded_weighted_family_estimate e F) Z → ∃ n : s, CanonicalAnticommutationRelations e.w.V (bounded_weighted_family_estimate e n.1 * bounded_weighted_family_estimate e F) Z := fun a r => by
    obtain ⟨n, ⟨b, g, u, rfl⟩, -⟩ := g2 _ a
    rw [action_mul_apply, Matrix.mul_assoc] at r
    exact ⟨⟨n, b⟩, (anticommutation_relations_of_unit u).trans r⟩
  have B : ∀ α, PairedRepresentationBounds e N α D.y₀ → ∃ n : s, CanonicalAnticommutationRelations e.w.V (bounded_weighted_family_estimate e n.1 * bounded_weighted_family_estimate e F) ((p : ℂ) ^ (2 * N) • (bounded_weighted_family_estimate e F * intermediate_field_of_polynomial_hypotheses α)) := fun α g => by
    obtain ⟨-, h1, j, eventually_eq_of_equal_invariants, h2⟩ := transfer_invariant_valuation_predicate N α g
    obtain ⟨Γ, a, b, r⟩ := exists_column_choice_for_det_product hS f exists_uniform_valuation_bound_of_is_algebraic (K _ _ (eventually_one_le_weighted_norm_sq e.w _)).2 (contraction_mem_subgroup g).1 h1 eventually_eq_of_equal_invariants h2
    obtain ⟨x, c, k, u, q⟩ := g1 Γ a fun i j => by rw [b, sub_self]; exact zero_mem _
    rw [q, action_mul_apply, Matrix.mul_assoc] at r
    exact separating_coordinates_smul c ((anticommutation_relations_of_unit u.1).trans r)
  choose φ hφ using fun n : s => B _ (A1 n (sl n.2))
  have weighted_polynomial_degree : ∀ {d α} (n : s), WeightedPullbackData D D d α → permutation_support_condition e.w D α → skew_adjoint_of_hermitian_contraction p α ∈ exists_subgroup_matrix_decomposition D p 3 →
      CanonicalAnticommutationRelations e.w.V (bounded_weighted_family_estimate e (φ n).1 * bounded_weighted_family_estimate e F) ((p : ℂ) ^ (2 * N) • (bounded_weighted_family_estimate e F * intermediate_field_of_polynomial_hypotheses α)) → ∃ γ ∈ D.norm_kronecker_eq_mul 3, α = inv_height_bound_iff_mul_mem γ * A n := fun n h o k r =>
    have g := A1 n (sl n.2)
    inj hS f h3 (contraction_mem_subgroup g).1 h (transfer_invariant_valuation_predicate N _ g).1 o (contraction_mem_subgroup g).2.2 k (.analytic_growth_of_local_bounds (ad_sq_sub_two_i_smul_ad_eq_zero _) ((hφ n).symm.trans r))
  have sj : Function.Surjective φ := Finite.surjective_of_injective fun n n' q => by
    have g := A1 n' (sl n'.2)
    obtain ⟨γ, m, z⟩ := weighted_polynomial_degree n (contraction_mem_subgroup g).1 (transfer_invariant_valuation_predicate N _ g).1 (contraction_mem_subgroup g).2.2 (q ▸ hφ n')
    exact Subtype.ext (is_term_sum _ n.2 _ n'.2 ((A2 n (sl n.2)).paired_splitting_comparison h3 up (.reindex_bounded_family (intertwining_of_level_element m) (z ▸ A2 n' (sl n'.2)))))
  refine ⟨fun α ⟨d, β₁, β', τ, h, cd, hb, hb', y, def_101, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1, cubic_threshold_le⟩ k v => ?_, fun α α' g g' M c b m M' c' b' m' ξ coordinate_values E E' k o o' u q => ?_⟩
  · obtain ⟨q, ν, r, hr, l, z⟩ := f.ty1 N τ ⟨h, def_101, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1⟩
    have h_loc_18960 := exists_weighted_pullback_of_prime_power f.del.1 f.del.2 N
    obtain ⟨n, a⟩ := separating_coordinates_smul (x := r * integral_exponent_matrix p e.H e.μ N ν e.W) ⟨ν, r, ⟨growth_subalgebra.mem_group_of_mem_torus hr.1, hr.2⟩, l, by
      obtain ⟨r, rfl⟩ := exists_diagonal_with_prescribed_norms hr.1
      exact commute_diagonal _ _⟩ .exists_root_reflection_matrix
    obtain ⟨n, rfl⟩ := sj n
    obtain ⟨γ, m, i⟩ := weighted_polynomial_degree n (weighted_pullback_comp ist_100 h_loc_18960.1) (permutation_support_mul h_loc_18960.1 q h_loc_18960.2) (local_matrix_map_mul τ _ ▸ mul_mem_matrix_set (projection_mem_subgroup ist_100 def_101.2.2.1) (N.rec
      (by rw [pow_zero, endpoint_order_one]; exact one_mem_matrix_set) fun N ih => by
        rw [pow_succ, local_matrix_map_mul]; exact mul_mem_matrix_set ih (projection_mem_subgroup e.weighted_monomial_mem.prime_power_move_estimate.1.choose_spec e.weighted_monomial_mem.prime_power_move_estimate.2.2.1))) (by rwa [z, action_mul_apply _ F])
    exact y ▸ tr.1 N _ _ β₁ _ α (A1 n (sl n.2)) ⟨d, cd, hb⟩ (projection_mul_vec_2 ⟨d, cd, hb'⟩ (intertwining_of_level_element m)) (by rw [cubic_threshold_le, i, mul_assoc]) k v
  have T : ∀ {α M} {b : OrthogonalParitySystem e (3 * M)} {ξ E}, PairedRepresentationBounds e N α (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials β D.y₀) → M.Coprime p → b ∈ e.𝒜 _ → b.power_series_evaluation_condition ξ (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials β D.y₀)) E →
      ∃ n ∈ s, ∃ β', int_102 D p β' ∧ β' * A n = α * β ∧ CanonicalAnticommutationRelations e.w.V (bounded_weighted_family_estimate e n * (t * bounded_weighted_family_estimate e F)) ((p : ℂ) ^ (2 * N) • (E * intermediate_field_of_polynomial_hypotheses α * intermediate_field_of_polynomial_hypotheses β)) :=
    fun {α M b ξ E} g c m o => by
      obtain ⟨β', α₀, k', r, g⟩ := tr.2 N α β _ g h_loc_9736
      obtain ⟨n, a⟩ := B _ g
      obtain ⟨n, rfl⟩ := sj n
      obtain ⟨γ, l, rfl⟩ := weighted_polynomial_degree n (contraction_mem_subgroup g).1 (transfer_invariant_valuation_predicate N _ g).1 (contraction_mem_subgroup g).2.2 a
      rw [← mul_assoc] at r
      have k := projection_mul_vec_2 k' (intertwining_of_level_element l)
      exact ⟨n, n.2, _, k, r, (A2 n (sl n.2)).paired_splitting_comparison h3 up ⟨_, k, M, c, b, m, ξ, E, by rwa [r, action_iff_mul_action], by
        rw [r, matrix_lift_mul_2, Matrix.mul_assoc]; exact .exists_root_reflection_matrix⟩⟩
  obtain ⟨n, a, β₁, k₁, r₁, s₁⟩ := T g c m o
  obtain ⟨n', a', β₂, k₂, r₂, s₂⟩ := T g' c' m' o'
  rw [q, Matrix.mul_assoc _ E] at s₂
  obtain rfl := is_term_sum n a n' a' ((s₁.trans (((anticommutation_of_unit_mul (f := e.w.V.subtype) (fun w => w.2) u).mul _).smul _)).trans s₂.symm)
  have h := (contraction_mem_subgroup g).1
  have z : β₂ * β₁⁻¹ = α' * α⁻¹ := by
    rw [← mul_one (β₂ * β₁⁻¹), ← growth_subalgebra.binary_lie_comparison_property.mul_reverse_mul_eq_one (mul_inv_eq_one_of_weighted_pullback h) (mul_inv_eq_one_of_weighted_pullback h_loc_9736.choose_spec.2), ← r₁, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc β₂,
      inv_mul_of_weighted_pullback k₁.choose_spec.2, mul_one, r₂, mul_assoc α', mul_inv_eq_one_of_weighted_pullback h_loc_9736.choose_spec.2, mul_one]
  obtain ⟨d, cd, i⟩ := projection_mul_vec_2 k₂ (intertwining_inv k₁)
  obtain ⟨γ, l, y⟩ := exists_witness_of_equiv_pullbacks i cd three_pos (curve_point_vanishing_of_fiber_hypotheses h3) (by rw [z, local_matrix_map_mul, ← inv_skew_adjoint_eq h]; exact mul_mem_matrix_set (contraction_mem_subgroup g').2.2 (inv_mem_matrix_set h3 (contraction_mem_subgroup g).2.2))
  exact ⟨γ, l, (by rw [← y, z, mul_assoc, inv_mul_of_weighted_pullback h, mul_one] : α' = inv_height_bound_iff_mul_mem γ * α)⟩
theorem tendsto_of_flat_valuation_transfer (w : automorphic_norm_condition_1) (eval_sum_smul_basis : analytic_polynomial_family_condition_2) (arithmetic_analytic_parametrization_base_change : prime_integrality_condition_1) (gp : even_theta_relations_condition_5) (cn : integral_polynomial_condition_7) (admissible_polynomial_family_estimate : continuous_measure_bound_1) (up : finite_scale_core_condition) (nb : mul_pair_matrix_eq_mul_single) (definable_coordinate_bounds : finite_family_index_3) (compatible_lift_of_unit_eval : valuation_polynomial_compatibility_1) (exists_valuation_comparison_family : valuation_polynomial_condition_4)
    (ge : product_locus_dimension_bound_1) (residue_approximation_of_discrete_norm : complexity_derivative_condition) (transfer_invariant_valuation_predicate : exists_adjoint_weight_projector) : number_field_mv_polynomial_condition := period_jacobian_relation w admissible_polynomial_family_estimate definable_coordinate_bounds transfer_invariant_valuation_predicate up (symmetric_transform_components residue_approximation_of_discrete_norm gp) (lie_bracket_intertwining w eval_sum_smul_basis arithmetic_analytic_parametrization_base_change cn nb compatible_lift_of_unit_eval ge exists_valuation_comparison_family (symmetric_transform_components residue_approximation_of_discrete_norm gp))

end finite_scale_index.period_coordinate_list.power_series_evaluation_condition
