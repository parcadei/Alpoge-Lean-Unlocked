import P.ExistsMonicDivisionDegreeBound_M76765

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.X
open Matrix IsHypersurfacePresentation K BoundedLieFiltration IsLocalRing
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses AnalyticLocalSection Over)
open growth_subalgebra.ValuedPolynomialModules (map_mem_of_maps_to_subring)
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {L L' M d : ℕ} {a : AnalyticLocalSection e.w 𝒞 e.s L}
  {a' : AnalyticLocalSection e.w 𝒞 e.s L'} {η : a'.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α : transform_compatible D.n ℚ} {P P' Q : WittCoordinateLift e} {b h h' : transform_compatible e.s.N e.K}
  {G G₀ k : transform_compatible e.s.N e.W} {x : a.R →+* e.W}
theorem weierstrass_coordinates_change (h3 : 3 < p) (l : 3 ∣ L) (u : WeightedPullbackData D D d α) (o : Over a a' η g α) (w : DifferentialWeierstrassCoordinates a P x h k) (y : P'.y = trdeg_of_independent_coordinate_polynomials α P.y)
    (z : P'.E * intermediate_field_of_polynomial_hypotheses α = P.E) : DifferentialWeierstrassCoordinates a' P' (x.comp η) h (k * g⁻¹.1.map x) := by
  obtain ⟨E, w, t⟩ := w
  obtain ⟨E', w', s⟩ := polynomial_transform_eq_1 h3 l o w
  refine ⟨E', y ▸ w', eq_of_mul_intertwiner_eq u ?_⟩
  rw [z, t, Matrix.mul_assoc _ E', s, ← Matrix.mul_assoc]
  exact congrArg (· * E) ((congrArg e.C (by rw [mul_assoc, ← Matrix.map_mul, mul_assoc, map_inv_mul_eq_one, mul_one])).trans
    (bound_const_mul e.toLoc _ ((g.1.map x).map e.W.subtype)))
theorem weierstrass_coordinates_mul_map (h3 : 3 < p) (l : 3 ∣ L) (l' : 3 ∣ L') (o : Over a a' η g 1) {E} (v : a.power_series_evaluation_condition (e.ι.comp x) P.y E)
    (w : DifferentialWeierstrassCoordinates a' P (x.comp η) h k) : DifferentialWeierstrassCoordinates a P x h (k * g.1.map x) := by
  obtain ⟨E', w, t⟩ := w
  exact ⟨E, v, by rw [t, power_series_evaluation_unique_1 h3 l' (power_series_evaluation_comp_1 h3 l o v) w, Matrix.map_mul, ← mul_assoc, bound_const_mul _ (_ * _), Matrix.mul_assoc]; rfl⟩
theorem frobenius_matrix_product_eq (z : b * h.map e.σ * G₀.map e.W.subtype = (p : e.K) • h) (c : com_120 e.valuation_ring_endomorphism G G₀ k) :
    b * (h * k.map e.W.subtype).map e.σ * G.map e.W.subtype = (p : e.K) • (h * k.map e.W.subtype) := by
  rw [← smul_mul_assoc, ← z, mul_assoc _ _ (k.map _), ← Matrix.map_mul, c, Matrix.map_mul, Matrix.map_mul, map_valuation_endomorphism_subtype]
  simp only [mul_assoc]
theorem exists_rescaled_parameter_bounds {F : Type} [Field F] [CharZero F] : IsUnit (2 : F) := two_ne_zero.isUnit
theorem map_mem_growth_subalgebra_1 (u : h ∈ growth_subalgebra.G e.H ⊤ ⊤) : h.map e.σ ∈ growth_subalgebra.G e.H ⊤ ⊤ := map_mem_of_maps_to_subring e.σ.toRingHom exists_rescaled_parameter_bounds (fun _ _ => trivial) u
theorem coordinate_valuation_data (u : h ∈ growth_subalgebra.G e.H ⊤ e.W.toSubring) : h ∈ growth_subalgebra.G e.H ⊤ ⊤ := map_mem_of_maps_to_subring (.id _) exists_rescaled_parameter_bounds (fun _ _ => trivial) u
theorem twisted_iterate_lie_congruences (u : b ∈ growth_subalgebra.G e.H ⊤ ⊤) (w : e.CompatibleLieCongruences ⊤ b h G) (N : ℕ) : e.CompatibleLieCongruences ⊤ b (e.twisted_mul_iterate b N h) (G.map (e.valuation_ring_endomorphism ^ N : _ →+* _)) := by
  induction N with
  | zero => exact w
  | succ N i =>
    refine ⟨mul_mem u (map_mem_growth_subalgebra_1 i.1), eventually_comap_eq w.2.1 _, ?_⟩
    rw [← map_coordinate_pow, map_valuation_endomorphism_subtype, mul_assoc, ← Matrix.map_mul, Loc.twisted_mul_iterate, i.2.2, ← mul_smul_comm]
    congr 1; ext; simp
theorem normalized_coordinates_mem_adjoin (t : Eq P Q) (f : DifferentialGeneratingSystem P h b) : DifferentialGeneratingSystem Q h b := let ⟨k, u, v, w⟩ := f; ⟨k, u, v, conjugate_period_lattice_of_compatible_1 t w⟩
theorem exists_equivalent_level_representative (f : DifferentialGeneratingSystem P h b) : ∃ Q, Eq P Q ∧ Q.a ∈ exists_subgroup_matrix_decomposition D p 3 := let ⟨_, _, _, _, _, _, ⟨_, _, Q, u, v, _⟩, _⟩ := f; ⟨Q, u, v⟩
theorem affine_relations_of_generators (f : DifferentialGeneratingSystem P h b) : P.AffineRelationSystem := let ⟨_, _, _, _, _, _, t, _⟩ := f; t.2.1
def rational_matrix_algebra_condition (e : RationalMatrixAlgebraConditions D 𝒞 p) : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] (_ : e.W →+* A) (g : transform_compatible e.s.N A),
  valuation_transform_condition e.H ⊤ g → growth_subalgebra.coordinate_integrality_condition_1 (maximalIdeal A) g 1 → g ∈ growth_subalgebra.G e.H ⊤ ⊤
theorem integral_matrix_hypotheses_of_ideal (w : automorphic_norm_condition_1) (n : prime_ideal_compatibility_2) : IntegralMatrixHypotheses rational_matrix_algebra_condition := (integral_matrix_of_induction n).mono fun _ ⟨_, l, u⟩ A _ _ j => u A (affine_relation_system_of_lt_prime w l j fun _ => trivial)
def integral_matrix_algebra_condition {X : Prop} {S : scale_growth_condition} (_ : X = IntegralMatrixHypotheses S) (e : RationalMatrixAlgebraConditions D 𝒞 p) : Prop := S e
namespace PrimeAdicLiftingHypotheses
variable (κ : PrimeAdicLiftingHypotheses e)
include κ
theorem matrix_compatibility_of_twist (u : h ∈ growth_subalgebra.G e.H ⊤ ⊤) (z : b * h.map e.σ * G₀.map e.W.subtype = (p : e.K) • h)
    (z' : b * (h * k.map e.W.subtype).map e.σ * G.map e.W.subtype = (p : e.K) • (h * k.map e.W.subtype)) : com_120 e.valuation_ring_endomorphism G G₀ k := by
  have i : IsUnit (b * h.map e.σ) := .of_mul_eq_one (G₀.map e.W.subtype * ((p : e.K)⁻¹ • h⁻¹)) (by
    rw [← mul_assoc, z, smul_mul_smul_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.2 prod_vars_is_homogeneous.ne_zero), (κ.preserves_sum_symplectic_forms u).1, one_smul])
  refine Matrix.map_injective (f := e.W.subtype) Subtype.val_injective (i.mul_left_cancel ?_)
  simp only [Matrix.map_mul, ← mul_assoc, map_valuation_endomorphism_subtype] at z' ⊢
  rw [z, z', smul_mul_assoc]
theorem exists_weierstrass_coordinate_lift (f : DifferentialGeneratingSystem P h b) (w : e.CompatibleLieCongruences ⊤ b h G₀) (u : P.a ∈ exists_subgroup_matrix_decomposition D p 3) (c : M.Coprime p) {a : AnalyticLocalSection e.w 𝒞 e.s (3 * M ^ 2)}
    (ha : a ∈ e.𝒜 _) {x E} (o : a.power_series_evaluation_condition x P.y E) : ∃ x₀ k, x = e.ι.comp x₀ ∧ DifferentialWeierstrassCoordinates a P x₀ h k ∧ matrix_endomorphism_condition a e.valuation_ring_endomorphism G₀ x₀ k := by
  obtain ⟨k, mk, coordinate_bound_of_growth, -, c₃, x₃, t, φ, G, l, fb, z⟩ := f
  obtain ⟨-, k, rfl, ack_lower_bounds⟩ := κ.inv_mem_and_exists_lift mk
  have W₀ : DifferentialWeierstrassCoordinates c₃ P x₃ h k := exists_evaluation_factorization κ.binary_cubic_covariant_holds t u
  have F₀ : matrix_endomorphism_condition c₃ e.valuation_ring_endomorphism G₀ x₃ k := ⟨φ, l, ack_lower_bounds, fun i j s => Subtype.ext (coordinate_bound_of_growth i j s), G, fb, κ.matrix_compatibility_of_twist w.1 w.2.2 z⟩
  have c1 := Nat.coprime_one_left p
  have exi_119 := dvd_mul_right 3 (M ^ 2)
  obtain ⟨E₀, h_loc_18639, -⟩ := id W₀
  obtain ⟨a₁, h₁, x₁, η₁, g₁, E₁, o₁, s₁, v₁⟩ := exists_pullback_evaluation (M := 1) (L := 3 * M ^ 2) (b := c₃) t.1 rfl c1 c (weighted_pullback_self (differential_square_estimate c)) (target_mem_of_evaluation o)
    ((trace_one_ne_zero_of_finite_extension P.y).symm ▸ h_loc_18639)
  obtain ⟨a₂, h₂, η, η₂, g, g₂, x₂, v, v₂, rfl, rfl, E₂, o₂⟩ := e.integral_matrix_bound_data.meet _ a ha a₁ h₁ _ _ _ _ _ o o₁
  obtain ⟨x₁, s⟩ := κ.exists_basis_of_independent_span h₁ t.1 v₁ s₁
  obtain ⟨x₂, rfl⟩ := κ.exists_basis_of_independent_span h₂ h₁ v₂ s
  obtain rfl : (x₂.comp η₂).comp η₁ = x₃ := RingHom.ext fun r => local_inclusion_injective _ (DFunLike.congr_fun s₁ r)
  exact ⟨x₂.comp η, _, rfl, weierstrass_coordinates_change κ.binary_cubic_covariant_holds exi_119 orbit_approximation_even_scale v (weierstrass_coordinates_mul_map κ.binary_cubic_covariant_holds exi_119 exi_119 v₂ o₂ (weierstrass_coordinates_mul_map κ.binary_cubic_covariant_holds exi_119 dvd_rfl v₁ o₁ W₀)) (trace_one_ne_zero_of_finite_extension _).symm
    (by rw [transform_single_one, Matrix.mul_one]), κ.matrix_condition_comp h₂ κ.ad_mul_vec_decomposition κ.has_lift ha c1 orbit_approximation_even_scale v ((κ.matrix_condition_mul_iff h₂ κ.ad_mul_vec_decomposition κ.has_lift h₁ c1 orbit_approximation_even_scale v₂).2
      ((κ.matrix_condition_mul_iff h₁ κ.ad_mul_vec_decomposition κ.has_lift t.1 c1 orbit_approximation_even_scale v₁).2 F₀))⟩
theorem exists_compatible_lie_congruences (f : DifferentialGeneratingSystem P h b) : ∃ G, e.CompatibleLieCongruences ⊤ b h G := by
  obtain ⟨k, mk, coordinate_bound_of_growth, mul_height_le_exp_of_log_height, c, x, t, φ, G, l, fb, z⟩ := f
  obtain ⟨mk', k, rfl, ack_lower_bounds⟩ := κ.inv_mem_and_exists_lift mk
  obtain ⟨g, integral_projection_criterion, s⟩ := κ.differential_bound_of_compatible t.1 κ.ad_mul_vec_decomposition κ.has_lift ⟨φ, l, fb⟩
  have i : h * k.map e.W.subtype * k⁻¹.map e.W.subtype = h := by rw [map_weighted_eval_sum_iff (analytic_at_det_of_entries ack_lower_bounds), mul_assoc, (κ.preserves_sum_symplectic_forms (coordinate_valuation_data mk)).1, mul_one]
  have q := (κ.g_of_lefschetz_and_symmetric_operators κ.ad_mul_vec_decomposition).directional_difference_product_bound (p := p) (induced_homology_map (g := k) (fun i j s => Subtype.ext (coordinate_bound_of_growth i j s)) e.valuation_ring_endomorphism)
  refine ⟨k.map e.valuation_ring_endomorphism * G * k⁻¹, i ▸ mul_mem mul_height_le_exp_of_log_height (map_weighted_eval_sum_iff (analytic_at_det_of_entries ack_lower_bounds) e.W.subtype ▸ coordinate_valuation_data mk'),
    ⟨_, siegel_arithmetic_action_mul (siegel_arithmetic_action_mul ((κ.g_of_lefschetz_and_symmetric_operators κ.ad_mul_vec_decomposition).valuation_transform_of_commute κ.ad_mul_vec_decomposition.1 (map_aeval_matrix ack_lower_bounds _) q) integral_projection_criterion) (eval_fixed_of_mem ack_lower_bounds), by rw [s, ← mul_assoc, q]; simp only [mul_assoc]⟩,
    i ▸ frobenius_matrix_product_eq z (continuous_at_period_matrix (nonsing_inv_mul_cancel_right _ _ (analytic_at_det_of_entries ack_lower_bounds)) (analytic_at_det_of_entries ack_lower_bounds))⟩
variable (red : integral_matrix_algebra_condition (rfl : valuation_reduction_principle = IntegralMatrixHypotheses _) e) (integral_prime_property_1 : integral_matrix_algebra_condition (rfl : box_prime_integrality_condition = IntegralMatrixHypotheses _) e)
include integral_prime_property_1
theorem mem_group_of_differential_generators (f : DifferentialGeneratingSystem P h b) : b ∈ growth_subalgebra.G e.H ⊤ ⊤ := by
  obtain ⟨k, -, -, m⟩ := f
  obtain ⟨k', u, t⟩ := (integral_prime_property_1.2 P _ b m).2.1
  have := mul_mem (mul_mem m.1 (t ▸ mul_mem (coordinate_valuation_data u) (growth_subalgebra.mem_group_of_mem_torus (growth_subalgebra.unit_image_mem _ trivial trivial)))) (κ.preserves_sum_symplectic_forms (map_mem_growth_subalgebra_1 m.1)).2.2
  rwa [mul_assoc, mul_assoc _ _ _⁻¹, (κ.preserves_sum_symplectic_forms (map_mem_growth_subalgebra_1 m.1)).1, mul_one, ← mul_assoc, (κ.preserves_sum_symplectic_forms m.1).1, one_mul] at this
include red
theorem differential_generators_of_congruence (f : DifferentialGeneratingSystem P h b) {θ} (m : θ ∈ e.eventual_transform_set) : DifferentialGeneratingSystem (P.exists_congruent_factor θ) h b := by
  obtain ⟨k, mk, coordinate_bound_of_growth, w⟩ := f
  obtain ⟨_, w', k', mk', rfl⟩ := (integral_prime_property_1.2 P _ b w).2.2.1 θ m
  obtain ⟨mul_height_le_exp_of_log_height, c, x, t, -⟩ := w
  obtain ⟨-, c', x', t', -⟩ := id w'
  obtain ⟨k₁, -, f₁, s⟩ := (red.2.2 P c _ _ t).2.2.2.2 θ m c' _ _ t'
  have s : e.C k' * k₁ = 1 := ((IsUnit.of_mul_eq_one _ (κ.preserves_sum_symplectic_forms mul_height_le_exp_of_log_height).1).map e.K.subtype.mapMatrix).mul_left_cancel
    (((mul_assoc _ _ _).symm.trans (congrArg (· * k₁) (bound_const_mul _ _ _).symm)).trans (s.symm.trans (mul_one _).symm))
  exact ⟨k * k', mul_mem mk mk', exists_leibniz_correction coordinate_bound_of_growth fun i j l => Subtype.ext
    (ring_bifiltration_of_mul_right f₁ (isUnit_det_of_left_inverse s).isRegular (s ▸ MonotoneOrbitBounds.ring_bifiltration_one) i j l), mul_assoc h k k' ▸ w'⟩
omit integral_prime_property_1
theorem exists_level_three_elimination (prime_ideal_compatibility_holds : rational_matrix_algebra_condition e) (m : CompatibleLevelCorrespondences P h b) (s : e.transform_relation h h') (w : e.CompatibleLieCongruences ⊤ b h' G) : ∃ Q, rational_matrix_point_condition P Q ∧ DifferentialGeneratingSystem Q h' b := by
  obtain ⟨mul_height_le_exp_of_log_height, c, x, t, φ, G₁, l, fb, z⟩ := m
  obtain ⟨k, mk, rfl⟩ := s
  obtain ⟨mk', k, rfl, ack_lower_bounds⟩ := κ.inv_mem_and_exists_lift mk
  have cm := continuous_at_period_matrix (κ.matrix_compatibility_of_twist mul_height_le_exp_of_log_height z w.2.2) (analytic_at_det_of_entries ack_lower_bounds)
  obtain ⟨g, integral_projection_criterion, rfl⟩ := w.2.1
  obtain ⟨g₁, h_arg_14252, s⟩ := κ.differential_bound_of_compatible t.1 κ.ad_mul_vec_decomposition κ.has_lift ⟨φ, l, fb⟩
  have exists_congruent_lift_of_small_coordinates := κ.k.exists_congruent_lift_of_small_coordinates _ _ _ (MonotoneOrbitBounds.affine_relations_of_lift e t.1 l) _ _ _ x (κ.deriv_eval_eq_sum_linear_coeff_mul_deriv κ.ad_mul_vec_decomposition)
  obtain ⟨Z, ⟨lo, f⟩, -⟩ := exists_congruent_lift_of_small_coordinates.2 _ (eval_fixed_of_mem ack_lower_bounds) fun i j q => BoundedLieFiltration.dist_le_of_rare_residue_error κ.has_lift (fun a h => Ideal.mem_span_singleton.1
    ((κ.maximal_ideal_eq_span_prime ▸ maximalIdeal.isMaximal e.W).isPrime.mem_of_pow_mem p (Ideal.mem_span_singleton.2 h))) (by
      have : k⁻¹.map e.valuation_ring_endomorphism * bounded_bilinear_relation_complexity p e.H e.μ e.W = bounded_bilinear_relation_complexity p e.H e.μ e.W * (g * k⁻¹ * g₁⁻¹) := by
        rw [← mul_assoc, ← mul_assoc, cm, s, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (analytic_at_det_of_entries h_arg_14252)]
      have := congrFun₂ this i j
      obtain ⟨n, hn⟩ : ∃ n, (1 - e.H.wt i ⬝ᵥ e.μ).toNat = (1 - e.H.wt j ⬝ᵥ e.μ).toNat + (1 + n) :=
        ⟨(e.H.wt j ⬝ᵥ e.μ - e.H.wt i ⬝ᵥ e.μ - 1).toNat, by have := abs_le.1 (weight_add_degree_le e.toHomogeneousMonomialCircuit j); omega⟩
      rw [bounded_bilinear_relation_complexity, mul_diagonal, diagonal_mul, hn, mul_comm, pow_add, mul_assoc, pow_add, pow_one, mul_assoc] at this
      exact ⟨_, (κ.ad_mul_vec_decomposition.1.pow _).left this⟩)
  obtain ⟨x', ⟨m, Y, ty, f'⟩, -⟩ := exists_congruent_lift_of_small_coordinates.1 Z lo
  obtain ⟨coordinate_local_weight, weierstrass_coordinate_data⟩ := κ.projection_congruent_one t.1 (κ.deriv_eval_eq_sum_linear_coeff_mul_deriv κ.ad_mul_vec_decomposition) m (matrix_lift_of_local_data ty)
  have ae := (κ.g_of_lefschetz_and_symmetric_operators κ.ad_mul_vec_decomposition).extension_condition_of_polynomial_subspace (Z := (p : e.W) • Z) fun i q => lo i (right_ne_zero_of_mul q)
  have f := exists_leibniz_correction f (exists_nonzero_product_inv_mem f' (analytic_at_det_of_entries (siegel_arithmetic_action_mul coordinate_local_weight ae)))
  rw [Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries ae)] at f
  have measure_normalization_constant : Y⁻¹.map e.W.subtype ∈ _ := map_weighted_eval_sum_iff (analytic_at_det_of_entries coordinate_local_weight) e.W.subtype ▸ (κ.inv_mem_and_exists_lift (map_mem_of_maps_to_subring e.W.subtype (isUnit_of_mul_isUnit_left (y := 3)
    (by norm_num; exact (κ.g_of_lefschetz_and_symmetric_operators κ.ad_mul_vec_decomposition).log_height_ratio_le)) (fun w _ => w.2) (prime_ideal_compatibility_holds _ (.id _) Y coordinate_local_weight (κ.maximal_ideal_eq_span_prime ▸ weierstrass_coordinate_data)))).1
  obtain ⟨Q, pow_100, t'⟩ := (red.2.2 P c _ _ t).2.2.1 (e.ι.comp x') (fun r => (homogeneous_relation_matrix _ _).1 (map_derivation_det m _ κ.power_series_map_of_derivations.ge r))
    (e.C (h * Y⁻¹.map e.W.subtype))
  obtain ⟨G', φ', l', h_loc_14024⟩ := κ.exists_compatible_transform t.1 κ.ad_mul_vec_decomposition κ.has_lift x'
  refine ⟨Q, ⟨pow_100, c, _, _, _, φ, p, _, ?_, t', ?_, self_adjoint_lie_projection_map ty e.ι (span_nat_cast_le_comap _)⟩, _, mul_mem mk' measure_normalization_constant, ?_, ?_⟩
  · rwa [← tot_100, ← bound_const_mul, mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ (analytic_at_det_of_entries coordinate_local_weight), Matrix.map_one _ (map_zero _) (map_one _), mul_one]
  · have := κ.binary_cubic_covariant_holds
    rw [show e.v.ν (p : e.w.V).1 = _ from e.v.hp.2]
    exact pow_lt_self_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast prod_vars_is_homogeneous.one_lt)) (by omega)
  · rw [← map_weighted_eval_sum_iff (analytic_at_det_of_entries ack_lower_bounds), ← Matrix.map_mul]; exact induced_homology_map f _
  · rw [mul_assoc, ← mul_assoc (k.map _), (κ.preserves_sum_symplectic_forms (coordinate_valuation_data mk)).1, one_mul]
    exact ⟨mul_mem mul_height_le_exp_of_log_height (coordinate_valuation_data measure_normalization_constant), c, x', t', φ', G', l', h_loc_14024, frobenius_matrix_product_eq z
      (continuous_at_period_matrix (κ.compatible_locus_of_congruence t.1 κ.ad_mul_vec_decomposition κ.has_lift ⟨φ, l, fb⟩ ⟨φ', l', h_loc_14024⟩ (matrix_lift_of_local_data ty)) (analytic_at_det_of_entries coordinate_local_weight))⟩
end PrimeAdicLiftingHypotheses
theorem is_transcendence_basis_sum_elim (k : IntegralMatrixHypotheses PrimeAdicLiftingHypotheses) : field_valuation_condition_2 := k.mono fun _ κ => ⟨fun _ _ _ ha _ hb _ _ _ _ _ o => κ.exists_basis_of_independent_span ha hb o,
  fun _ _ _ _ f w u _ c _ ha _ _ => κ.exists_weierstrass_coordinate_lift f w u c ha⟩
theorem finrank_adjoin_le_of_correspondence (k : IntegralMatrixHypotheses PrimeAdicLiftingHypotheses) (prime_ideal_compatibility_holds : IntegralMatrixHypotheses rational_matrix_algebra_condition) (red : valuation_reduction_principle) (integral_prime_property_1 : box_prime_integrality_condition) : valuation_polynomial_hypothesis := (k.eve_100 (prime_ideal_compatibility_holds.eve_100 (IntegralMatrixHypotheses.eve_100 red integral_prime_property_1))).mono
  fun _ ⟨κ, n, r, s⟩ _ _ _ => ⟨fun f => ⟨κ.exists_compatible_lie_congruences f, fun _ t => normalized_coordinates_mem_adjoin t f, fun _ => κ.differential_generators_of_congruence r s f,
    fun N _ _ w => twisted_iterate_lie_congruences (κ.mem_group_of_differential_generators s f) w N⟩, fun _ _ => κ.exists_level_three_elimination r n⟩

end finite_scale_index.RankedValueSpace.X
