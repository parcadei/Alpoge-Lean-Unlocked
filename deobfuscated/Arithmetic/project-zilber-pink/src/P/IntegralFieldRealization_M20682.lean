import P.GaloisEquivariantOrbitData_M77131
import P.OneMatrixAction_M12715

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.R
open Matrix Complex finite_scale_index.L
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system derivation_to_triples stacked_period_matrix toR exists_derivation_over_algebraic_extension real_matrix_of_int PlaceSpecialization disjoint_average_norm_dist_bounds coefficient_norm_estimate nondegenerate_matrix_conditions_hold)
open SiegelGeometry.number_field_prime_condition_16 (exists_nonzero_twisted_power_sum)
open W (BoundedAlgebraicInteger bounded_complex_family ThetaLevelHypotheses bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation WronskianValuationBounds valuative_differential_condition rational_matrix_bound_2)
open analytic_on_complex_ball (sum_100 exists_bounded_integer_kernel_generators local_parameter)
open SiegelGeometry.finite_place_chordal_distance_properties.T (real_matrix_of_int_mul_3 real_matrix_inv_mul to_real_of_int up congruent_iff_eq_add_smul)
variable {D : IsHypersurfacePresentation} {g B : ℕ} {q : ℚ} {l : transform_compatible D.n ℚ} {r : Fin D.n → upper_half_plane_relation g ℚ} {τ : complex_coordinate_condition D.n ℝ → WittCoordinateLift g} {x y v : complex_coordinate_condition D.n ℝ} {γ : matrix_transformation_group D.n}

theorem siegel_arithmetic_action_mul (δ δ' : SiegelGeometry.GermExpressionBound g) {σ : WittCoordinateLift g} (h : σ ∈ exi_130 g) : SiegelGeometry.arithmeticAction_1 (δ * δ').1 σ = SiegelGeometry.arithmeticAction_1 δ.1 (SiegelGeometry.arithmeticAction_1 δ'.1 σ) := by
  obtain ⟨l1, exists_square_decomposition_of_quartic, -, exists_affine_fourth_power_repr⟩ := nondegenerate_matrix_conditions_hold g
  rw [l1, l1, l1, ← ((exists_affine_fourth_power_repr _ (exists_square_decomposition_of_quartic δ').1).2 σ h).2.2 _ (exists_square_decomposition_of_quartic δ).1, ← SiegelGeometry.finite_place_chordal_distance_properties.T.germ_value_mul, Submonoid.coe_mul]
theorem one_action_witt_lift (σ : WittCoordinateLift g) : SiegelGeometry.arithmeticAction_1 (1 : SiegelGeometry.GermExpressionBound g).1 σ = σ := by
  rw [(nondegenerate_matrix_conditions_hold g).1, Submonoid.coe_one, SiegelGeometry.finite_place_chordal_distance_properties.T.extension_map_one, ((nondegenerate_matrix_conditions_hold g).2.2.1 σ).1]
theorem mul_mem_add_grading (γ γ' : matrix_transformation_group D.n) (y : complex_coordinate_condition D.n ℝ) : arithmeticAction_1 (γ * γ') y = arithmeticAction_1 γ (arithmeticAction_1 γ' y) :=
  (congrArg (· *ᵥ y) (lift_mul_eq_lift_add γ γ')).trans (mulVec_mulVec _ _ _).symm
theorem arithmetic_action_one (y : complex_coordinate_condition D.n ℝ) : arithmeticAction_1 1 y = y := (congrArg (· *ᵥ y) matrix_lift_one).trans (one_mulVec y)
theorem algebraic_adjoin_of_dimension_gap (a : γ ∈ D.norm_kronecker_eq_mul 3) : real_matrix_condition D.L D.y₀ γ := (((canonical_heights D 3).1 γ).1 a).1
theorem quadratic_form_action_invariant_2 (a : γ ∈ D.norm_kronecker_eq_mul 3) (y v : complex_coordinate_condition D.n ℝ) : quadratic_forms_eq_sum_embeddings D (arithmeticAction_1 γ y) (arithmeticAction_1 γ v) = quadratic_forms_eq_sum_embeddings D y v :=
  A.Is.quadratic_forms_eq_sum_embeddings (m := D.mem) (m' := D.mem) ⟨(lift_mul_inv_and_inv_mul γ).1, mul_ad_eq_ad_mul (algebraic_adjoin_of_dimension_gap a)⟩ y v
theorem arithmetic_action_mem_theta_level (a : γ ∈ D.norm_kronecker_eq_mul 3) (c : pairing_condition_of_abs_det_le γ * l = l * pairing_condition_of_abs_det_le γ) (hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) : arithmeticAction_1 γ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) := by
  refine ⟨(algebraic_adjoin_of_dimension_gap a).2.le ⟨y, hy.1, rfl⟩, ?_⟩
  have := congrArg exists_positive_trace_ratio c
  rw [matrix_transform_mul_1, matrix_transform_mul_1, show exists_positive_trace_ratio (pairing_condition_of_abs_det_le γ) = exists_congruent_lift_of_small_coordinates ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _] at this
  rw [arithmeticAction_1, mulVec_mulVec, show bifiltration_and_deriv_compatibility_of_over l * _ = _ from this.symm, ← mulVec_mulVec, show exists_positive_trace_ratio l *ᵥ y = y from hy.2]
theorem wronskian_bounds_action (a : γ ∈ D.norm_kronecker_eq_mul 3) {Z : ℕ} (h : WronskianValuationBounds D Z y) : WronskianValuationBounds D Z (arithmeticAction_1 γ y) := ⟨(algebraic_adjoin_of_dimension_gap a).2.le ⟨y, h.1, rfl⟩, fun u u0 => by
  have e : γ.1 *ᵥ γ⁻¹.1 *ᵥ u = u := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have := h.2 (γ⁻¹.1 *ᵥ u) fun z => u0 (by rw [← e, z, mulVec_zero])
  change 1 ≤ Z * quadratic_forms_eq_sum_embeddings D _ (projective_line_zero_count _) at this ⊢
  rwa [← quadratic_form_action_invariant_2 a, arithmeticAction_1, arithmeticAction_1, ← cast_mul_vec, e] at this⟩
def IntegralFieldRealization (h : IterateGrowthBounds D l r τ B q) (N : ℕ) : Subgroup (matrix_transformation_group D.n × SiegelGeometry.GermExpressionBound g) where
  carrier := {a | a.1 ∈ D.norm_kronecker_eq_mul 3 ∧ SiegelGeometry.congruent_at_prime N a.2.1 1 ∧ pairing_condition_of_abs_det_le a.1 * l = l * pairing_condition_of_abs_det_le a.1 ∧ ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), τ (arithmeticAction_1 a.1 y) = SiegelGeometry.arithmeticAction_1 a.2.1 (τ y)}
  one_mem' := ⟨one_mem _, congruent_iff_eq_add_smul.2 rfl, show exists_congruent_lift_of_small_coordinates ℚ 1 * l = l * exists_congruent_lift_of_small_coordinates ℚ 1 by rw [matrix_lift_one, one_mul, mul_one],
    fun y _ => (congrArg τ (arithmetic_action_one y)).trans (one_action_witt_lift _).symm⟩
  mul_mem' := fun {a b} ⟨a1, a2, a3, le_one_sub_inv_mul⟩ ⟨evr_100, blm_100, def_100, par_102⟩ => ⟨mul_mem a1 evr_100, congruent_iff_eq_add_smul.2 ((map_mul _ a.2.1 b.2.1).trans (by
    rw [congruent_iff_eq_add_smul.1 a2, congruent_iff_eq_add_smul.1 blm_100, ← map_mul, one_mul])), show exists_congruent_lift_of_small_coordinates ℚ (a.1 * b.1) * l = l * exists_congruent_lift_of_small_coordinates ℚ (a.1 * b.1) from
      (lift_mul_eq_lift_add (R := ℚ) a.1 b.1).symm ▸ Commute.mul_left a3 def_100, fun y hy => by
        rw [Prod.fst_mul, Prod.snd_mul, mul_mem_add_grading, le_one_sub_inv_mul _ (arithmetic_action_mem_theta_level evr_100 def_100 hy), par_102 y hy, siegel_arithmetic_action_mul _ _ (exists_combined_theta_data h hy)]⟩
  inv_mem' := fun {a} ⟨a1, a2, a3, le_one_sub_inv_mul⟩ => by
    have c : pairing_condition_of_abs_det_le a.1⁻¹ * l = l * pairing_condition_of_abs_det_le a.1⁻¹ := by
      obtain ⟨e1, e2⟩ : pairing_condition_of_abs_det_le a.1 * pairing_condition_of_abs_det_le a.1⁻¹ = 1 ∧ pairing_condition_of_abs_det_le a.1⁻¹ * pairing_condition_of_abs_det_le a.1 = 1 := lift_mul_inv_and_inv_mul a.1
      linear_combination (norm := noncomm_ring) e2 * l * pairing_condition_of_abs_det_le a.1⁻¹ - pairing_condition_of_abs_det_le a.1⁻¹ * a3 * pairing_condition_of_abs_det_le a.1⁻¹ - pairing_condition_of_abs_det_le a.1⁻¹ * l * e1
    refine ⟨inv_mem a1, congruent_iff_eq_add_smul.2 ?_, c, fun y hy => ?_⟩
    · rw [← SiegelGeometry.finite_place_chordal_distance_properties.T.inverse_product_iterate_bound a.2, map_mul, congruent_iff_eq_add_smul.1 a2, map_one, mul_one, Prod.snd_inv]
    · have f := arithmetic_action_mem_theta_level (inv_mem a1) c hy
      have := le_one_sub_inv_mul _ f
      rw [← mul_mem_add_grading, mul_inv_cancel, arithmetic_action_one] at this
      rw [Prod.fst_inv, Prod.snd_inv, this, ← siegel_arithmetic_action_mul _ _ (exists_combined_theta_data h f), inv_mul_cancel, one_action_witt_lift]

theorem exists_common_coordinate_indexing {G ι : Type} [Group G] [Fintype ι] (H K : Subgroup G) (P : ℕ) (d : K → ι → ℤ) (b : ∀ a i, |(d a i : ℝ)| ≤ P)
    (k : ∀ a b, d a = d b → a.1 * b.1⁻¹ ∈ H) : 0 < H.relIndex K ∧ H.relIndex K ≤ (2 * P + 1) ^ Fintype.card ι := by
  obtain ⟨S, s1, s2⟩ := SiegelGeometry.finite_place_chordal_distance_properties.T.count_1 P (fun e (p : K ⧸ H.subgroupOf K) => ∃ a : K, a = p ∧ e = d a⁻¹) (by
    rintro _ _ _ ⟨a, rfl, rfl⟩ ⟨b, rfl, e⟩
    have := k a⁻¹ b⁻¹ e
    rw [Subgroup.coe_inv _ b, inv_inv] at this
    exact QuotientGroup.eq.2 this)
  let _ : Fintype (K ⧸ H.subgroupOf K) := ⟨S, fun p => s2 _ p (b _) ⟨_, p.out_eq, rfl⟩⟩
  exact ⟨Nat.card_pos, Nat.card_eq_fintype_card.trans_le s1⟩
theorem exists_exponential_counting_parameters (B N c c₁ : ℕ) {k m : ℕ} (l : k ≤ m) : (2 * (((B + (B + B + 2) ^ c₁ + 2) ^ c) ^ 3 + N) + 1) ^ k ≤
    (B + N + 2) ^ (((2 * c₁ + 1 + 1) * c * 3 + 1 + 1 + 1 + 1) * m) := by
  rw [pow_mul (B + N + 2)]
  refine (Nat.pow_le_pow_left (Nat.cast_le (α := ℝ).1 ?_) _).trans (Nat.pow_le_pow_right (by positivity) l)
  have constantZero_1 : (0 : ℝ) ≤ B := B.cast_nonneg
  have exists_symplectic_action_with_shift : (0 : ℝ) ≤ N := N.cast_nonneg
  push_cast
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = B + N + 2 := ⟨_, rfl⟩
  have deformed_anticommutator : 2 ≤ x := by linarith
  have x1 : ∀ k, x ≤ x ^ (k + 1) := fun k => le_self_pow₀ (by linarith) k.add_one_ne_zero
  have mixed_anticommutator_eq_scaled_delta : ((B : ℝ) + B + 2) ^ c₁ ≤ x ^ (2 * c₁ + 1) := (pow_le_pow_left₀ (by positivity) (by nlinarith) c₁).trans
    ((pow_mul x 2 c₁).ge.trans (pow_le_restrict_scalars deformed_anticommutator (Nat.le_succ _)))
  have y2 : (((B : ℝ) + (B + B + 2) ^ c₁ + 2) ^ c) ^ 3 ≤ x ^ ((2 * c₁ + 1 + 1) * c * 3 + 1) := by
    refine le_trans ?_ (pow_le_restrict_scalars deformed_anticommutator (Nat.le_succ _))
    rw [pow_mul, pow_mul]
    gcongr
    linarith [ana_101 deformed_anticommutator (2 * c₁ + 1), x1 (2 * c₁)]
  rw [← hx]
  generalize (2 * c₁ + 1 + 1) * c * 3 = k at y2
  linarith [ana_101 deformed_anticommutator (k + 1), ana_101 deformed_anticommutator (k + 1 + 1), ana_101 deformed_anticommutator (k + 1 + 1 + 1), x1 k]
theorem analytic_polynomial_criterion_of_reduction (pow_100 : SiegelGeometry.valuation_reduction_principle) (derivative_transformed_section : adjoint_differential_measure_condition) (exists_rational_intertwiner_of_weight_vanishing : wronskian_bounded_approximation) : signed_level_equivariance := fun n g q => by
  obtain ⟨c, integer_matrix_certificate_spec⟩ := integer_matrix_certificate_spec pow_100 derivative_transformed_section n g q
  obtain ⟨c₁, exists_rational_intertwiner_of_weight_vanishing⟩ := exists_rational_intertwiner_of_weight_vanishing n
  refine ⟨((2 * c₁ + 1 + 1) * c * 3 + 1 + 1 + 1 + 1) * ((n + (g + g) * (g + g) + 1) * ((g + g) * (g + g))),
    fun D l r τ B n1 s1 shifted_commutator_sandwich_eq_zero h l1 N is_compatible_lie_extension => ?_⟩
  have fx : ∀ v, bifiltration_and_deriv_compatibility_of_over l *ᵥ v = v := fun v => by rw [l1, show bifiltration_and_deriv_compatibility_of_over 1 = 1 from trace_ratio_one, one_mulVec]
  have cm : ∀ γ, pairing_condition_of_abs_det_le γ * l = l * pairing_condition_of_abs_det_le γ := fun γ => by rw [l1, one_mul, mul_one]
  obtain ⟨y, hy, int_109, -⟩ := exists_rational_intertwiner_of_weight_vanishing D B n1 s1 shifted_commutator_sandwich_eq_zero B l D.y₀ h.inv.1 h.inv.2.2.1 ⟨analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients, fx _⟩
  obtain ⟨m, V, R, z, integer_matrix_certificate_spec⟩ := integer_matrix_certificate_spec D l r τ B n1 s1 shifted_commutator_sandwich_eq_zero h
  obtain ⟨⟨t, -, t2, -, integral_base_of_positive_level⟩, integer_matrix_certificate_spec⟩ := integer_matrix_certificate_spec ((B + B + 2) ^ c₁)
  obtain ⟨P, -, hP, -⟩ := integer_matrix_certificate_spec y hy int_109
  choose _ δ hδ using fun a : D.norm_kronecker_eq_mul 3 => integer_matrix_certificate_spec _ (arithmetic_action_mem_theta_level a.2 (cm _) hy) (wronskian_bounds_action a.2 int_109)
  obtain ⟨ζ, Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := h.exists_common_valuation_denominator
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (real_matrix_of_int '' Z)
  choose W tez_100 twm_100 using f1
  have hs := (Submodule.span ℝ (real_matrix_of_int '' Z)).finrank_le
  have zc : ∀ k, ζ * real_matrix_of_int (W k) = real_matrix_of_int (W k) * ζ := fun k => (Commute.span_left (by
    rintro _ ⟨A', a', rfl⟩
    exact (real_matrix_of_int_mul_3 _ _).symm.trans ((congrArg real_matrix_of_int ((determinant_product_equations_of_fintype A' a').2.2.1 _ (tez_100 k))).trans (real_matrix_of_int_mul_3 _ _))) ζ map_zeta_ratio_inv_action).eq
  rw [← f2, ← funext twm_100] at map_zeta_ratio_inv_action
  clear twm_100 f2 f
  generalize Module.finrank ℝ (Submodule.span ℝ (real_matrix_of_int '' Z)) = s at hs W tez_100 map_zeta_ratio_inv_action zc
  let d : D.norm_kronecker_eq_mul 3 → Option (Fin D.n ⊕ Fin s) → upper_half_plane_relation g ℤ := fun a o => o.elim (of fun i j => (δ a).1 i j % N)
    fun u => (δ a).1 * u.elim (fun i => sum_mul_vec_smul R (a.1.1 *ᵥ P.1ᵀ i)) W * (δ a)⁻¹.1
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Subgroup (matrix_transformation_group D.n), ∀ γ, γ ∈ Γ ↔ ∃ δ, (γ, δ) ∈ IntegralFieldRealization h N := ⟨(IntegralFieldRealization h N).map (MonoidHom.fst _ _), fun γ =>
    ⟨by rintro ⟨a, m, rfl⟩; exact ⟨a.2, m⟩, fun ⟨δ, m⟩ => ⟨_, m, rfl⟩⟩⟩
  have key : ∀ a b, d a = d b → a.1 * b.1⁻¹ ∈ Γ := fun a b e => by
    let φ : D.norm_kronecker_eq_mul 3 → upper_half_plane_relation g ℝ →ₗ[ℝ] upper_half_plane_relation g ℝ := fun a => LinearMap.mulRight ℝ (real_matrix_of_int (δ a)⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (real_matrix_of_int (δ a).1)
    have e1 : ∀ u : Fin D.n ⊕ Fin s, φ a (real_matrix_of_int (u.elim (fun i => sum_mul_vec_smul R (a.1.1 *ᵥ P.1ᵀ i)) W)) =
        φ b (real_matrix_of_int (u.elim (fun i => sum_mul_vec_smul R (b.1.1 *ᵥ P.1ᵀ i)) W)) := fun u => by
      have := congrArg real_matrix_of_int (congrFun e (some u))
      simp only [d, Option.elim, real_matrix_of_int_mul_3] at this
      exact this
    have e2 : φ a ζ = φ b ζ := LinearMap.eqOn_span (by rintro _ ⟨k, rfl⟩; exact e1 (.inr k)) map_zeta_ratio_inv_action
    have spe_100 : ∀ x, φ a (real_linear_combination r (arithmeticAction_1 a x)) = φ b (real_linear_combination r (arithmeticAction_1 b x)) := fun x => by
      obtain ⟨c, rfl⟩ := exists_transpose_row_expansion P x
      simp only [arithmeticAction_1, mulVec_sum, mulVec_smul, map_sum, map_smul, ← cast_mul_vec]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (smul_right_injective _ (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne') ?_)
      simpa only [Sum.elim_inl, z.hR, map_smul] using e1 (.inl i)
    refine (hΓ _).2 ⟨(δ a)⁻¹ * δ b, mul_mem a.2 (inv_mem b.2), congruent_iff_eq_add_smul.2 ?_, cm _, fun x hx => ?_⟩
    · rw [← SiegelGeometry.finite_place_chordal_distance_properties.T.inverse_product_iterate_bound (δ a), Submonoid.coe_mul, map_mul, map_mul, congruent_iff_eq_add_smul.1 (show SiegelGeometry.congruent_at_prime N (δ b).1 (δ a).1 from fun i j =>
        Int.ModEq.dvd (congrFun (congrFun (congrFun e none) i) j))]
    have f := arithmetic_action_mem_theta_level a.2 (cm _) (arithmetic_action_mem_theta_level (inv_mem b.2) (cm _) hx)
    have := spe_100 (arithmeticAction_1 b.1⁻¹ x)
    rw [← mul_mem_add_grading b.1, mul_inv_cancel, arithmetic_action_one] at this
    rw [siegel_arithmetic_action_mul _ _ (exists_combined_theta_data h hx), ← (coefficient_norm_estimate g).2.1 (SiegelGeometry.number_field_prime_condition_16.valuation_estimate_action nondegenerate_matrix_conditions_hold (δ a) (exists_combined_theta_data h f)).1 (SiegelGeometry.number_field_prime_condition_16.valuation_estimate_action nondegenerate_matrix_conditions_hold (δ b) (exists_combined_theta_data h hx)).1 (by
      rw [SiegelGeometry.finite_place_chordal_distance_properties.T.symplectic_action_mem_and_intertwine nondegenerate_matrix_conditions_hold _ (exists_combined_theta_data h f), SiegelGeometry.finite_place_chordal_distance_properties.T.symplectic_action_mem_and_intertwine nondegenerate_matrix_conditions_hold _ (exists_combined_theta_data h hx), (unit_equation_ratio_height_le _ f).2, (unit_equation_ratio_height_le _ hx).2]
      change φ a _ = φ b _
      rw [map_add, map_add, map_smul, map_smul, e2, coordinate_map_eq_sum, coordinate_map_eq_sum, this]), ← siegel_arithmetic_action_mul _ _ (exists_combined_theta_data h f), inv_mul_cancel, one_action_witt_lift, mul_mem_add_grading]
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  obtain ⟨ist_101, ite_101⟩ := exists_common_coordinate_indexing (ι := Option (Fin D.n ⊕ Fin s) × power_series_order_ideal g × power_series_order_ideal g) _ _ (((B + (B + B + 2) ^ c₁ + 2) ^ c) ^ 3 + N)
    (fun a i => d a i.1 i.2.1 i.2.2) (fun a => by
    have f := arithmetic_action_mem_theta_level a.2 (cm _) hy
    push_cast at t t2 integral_base_of_positive_level hP hδ ⊢
    generalize ((B : ℝ) + (B + B + 2) ^ c₁ + 2) ^ c = T at t t2 integral_base_of_positive_level hP hδ
    rintro ⟨_ | u, i, j⟩
    · exact le_add_of_nonneg_of_le (by positivity) (by
        exact_mod_cast (abs_of_nonneg (Int.emod_nonneg _ (by omega))).trans_le (Int.emod_lt_of_pos _ (by omega)).le)
    have k : ∀ A, PlaceSpecialization (real_matrix_of_int A) → sum_sq_norm_inner_matrix_mul_vec_eq (complex_of_rooted_direction_system (τ (arithmeticAction_1 a y))) (real_matrix_of_int A) ≤ T ^ 5 → |(((δ a).1 * A * (δ a)⁻¹.1) i j : ℝ)| ≤ T ^ 3 + N :=
      fun A s k => le_add_of_le_of_nonneg (abs_le_pow_of_sq_le t (by
        have := (hδ a).hA _ s i j
        rw [← real_matrix_of_int_mul_3, ← real_matrix_of_int_mul_3] at this
        exact this.trans ((mul_le_mul_of_nonneg_left k (by positivity)).trans_eq (by ring)))) N.cast_nonneg
    obtain i | i := u
    · obtain ⟨evr_100, blm_100⟩ := z.sum_sq_norm_inner_matrix_mul_vec_eq h f (fx (projective_line_zero_count (a.1.1 *ᵥ P.1ᵀ i)))
      rw [show quadratic_forms_eq_sum_embeddings D (arithmeticAction_1 a y) (projective_line_zero_count (a.1.1 *ᵥ P.1ᵀ i)) = quadratic_forms_eq_sum_embeddings D y (projective_line_zero_count (P.1ᵀ i)) by rw [cast_mul_vec]; exact quadratic_form_action_invariant_2 a.2 y _] at blm_100
      exact k _ evr_100 (blm_100.trans ((mul_le_pow_add_of_le_pow t (integral_base_of_positive_level.trans_eq (pow_one T).symm) (mul_le_pow_add_of_le_pow t (pow_le_pow_left₀ (Nat.cast_nonneg _) t2 2)
        ((hP i).trans_eq (pow_one T).symm) (quadratic_forms_bound hy.1 _)) (mul_nonneg (sq_nonneg _) (quadratic_forms_bound hy.1 _))).trans (pow_le_restrict_scalars t (by omega))))
    · have evr_100 := specialization_cast_real_iff.2 (determinant_product_equations_of_fintype _ (tez_100 i)).2.1
      refine k _ evr_100 ((real_matrix_descent_eq_int_cast (exists_combined_theta_data h f) evr_100 ?_).trans_le (le_trans (by exact_mod_cast (determinant_product_equations_of_fintype _ (tez_100 i)).1)
        (le_trans (a := (B : ℝ)) (by linarith) (le_self_pow₀ (one_le_two.trans t) (by omega)))))
      rw [(unit_equation_ratio_height_le _ f).2, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (determinant_product_equations_of_fintype _ (tez_100 i)).2.2.2 _ f.2, zc])
    fun a b e => key a b (funext fun o => Matrix.ext fun i j => congrFun e (o, i, j))
  replace ite_101 := ite_101.trans (exists_exponential_counting_parameters B N c c₁ (m := (n + (g + g) * (g + g) + 1) * ((g + g) * (g + g))) (by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_sum, Fintype.card_fin] at hs
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_option]
    exact Nat.mul_le_mul_right _ (by omega)))
  generalize (B + N + 2) ^ _ = Y at ite_101 ⊢
  exact ⟨Γ, ⟨fun γ m => ((hΓ γ).1 m).elim fun _ k => k.1, ist_101, ite_101⟩, fun γ m => ((hΓ γ).1 m).imp fun _ k =>
    ⟨k.2.1, fun y hy => k.2.2.2 y ⟨hy, fx y⟩⟩⟩

end finite_scale_index.polynomial_differentiation_condition_1.R
