import P.WeightedIrreducibilityBounds_M40222

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.R
open Matrix Complex finite_scale_index.L
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system derivation_to_triples stacked_period_matrix toR exists_derivation_over_algebraic_extension real_matrix_of_int PlaceSpecialization disjoint_average_norm_dist_bounds coefficient_norm_estimate nondegenerate_matrix_conditions_hold)
open SiegelGeometry.number_field_prime_condition_16 (exists_nonzero_twisted_power_sum)
open W (BoundedAlgebraicInteger bounded_complex_family ThetaLevelHypotheses bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation WronskianValuationBounds valuative_differential_condition rational_matrix_bound_2)
open analytic_on_complex_ball (sum_100 exists_bounded_integer_kernel_generators local_parameter)
open RationalBoxApproximation (projection_inverse_identities)
variable {D : IsHypersurfacePresentation} {g B : ℕ} {q : ℚ} {l : transform_compatible D.n ℚ} {r : Fin D.n → upper_half_plane_relation g ℚ} {τ : complex_coordinate_condition D.n ℝ → WittCoordinateLift g} {x y : complex_coordinate_condition D.n ℝ} {B₀ : DifferentialGeneratingSystem D.L D.y₀}

theorem iterate_growth_mono (h : IterateGrowthBounds D l r τ B q) {B' : ℕ} (k : B ≤ B') : IterateGrowthBounds D l r τ B' q := by
  obtain ⟨⟨a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩, b, ⟨ζ, Z, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩, d⟩ := h
  exact ⟨⟨a1, a2, a3.imp fun _ e => ⟨e.1, e.2.1.trans k, e.2.2⟩, fun i => (le_one_sub_inv_mul i).imp fun _ e => ⟨e.1, e.2.1.trans k, e.2.2⟩, iterate_two_pow_le_ack⟩, b,
    ⟨ζ, Z, c1, fun A a => ⟨(c2 A a).1.trans (Nat.cast_le.2 k), (c2 A a).2⟩, curve_point_vanishing_of_fiber_hypotheses⟩, fun y hy v f => ⟨(d y hy v f).1, fun e =>
      ((d y hy v f).2 e).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 k) (quadratic_forms_bound hy.1 v))⟩⟩
theorem complex_cast_symplectic_form : not_mem_of_residue_relations (J (Fin g) ℤ) = J (Fin g) ℂ := Matrix.map_J _ (Int.castRingHom ℂ)
section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
theorem conj_transpose_cast_int (A : Matrix ι ι ℤ) : (not_mem_of_residue_relations A)ᴴ = (not_mem_of_residue_relations A)ᵀ := Matrix.ext fun i j => map_intCast (starRingEnd ℂ) (A j i)
theorem det_pairing_change_frame {K M : Matrix ι ι ℂ} (e : Mᴴ * K * M = K) {F F' G G' : Matrix ι d ℂ} {u u' : Matrix d d ℂ} (a : M * F = F' * u)
    (b : M * G = G' * u') : (G'ᴴ * K * F').det * u.det * star u'.det = (Gᴴ * K * F).det := by
  rw [← det_conjTranspose, ← det_mul, mul_comm, ← det_mul, Matrix.mul_assoc, ← a, ← Matrix.mul_assoc, ← Matrix.mul_assoc u'ᴴ,
    ← conjTranspose_mul, ← b, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Gᴴ, Matrix.mul_assoc Gᴴ, e]
theorem subring_transform_condition {H : Matrix ι ι ℂ} (h : complex_function_condition_2 smooth_mollifier_commutator_deriv_bound.toSubring H) : complex_function_condition_2 smooth_mollifier_commutator_deriv_bound.toSubring (algebra_transform_2 H) :=
  fun i j => mul_mem (smooth_mollifier_commutator_deriv_bound.inv_mem (ofNat_mem smooth_mollifier_commutator_deriv_bound 2)) (sub_mem (h.mul h i j) (h i j))
theorem projected_det_mem {H : Matrix ι ι ℂ} (h : complex_function_condition_2 smooth_mollifier_commutator_deriv_bound.toSubring H) (M : Matrix ι ι ℤ) : (algebra_transform_2 H * not_mem_of_residue_relations M * algebra_transform_2 H + (1 - algebra_transform_2 H)).det ∈ smooth_mollifier_commutator_deriv_bound :=
  complex_function_condition_2.det (S := smooth_mollifier_commutator_deriv_bound.toSubring) fun i j => add_mem (((subring_transform_condition h).mul (int_matrix_mem_subring _ M)).mul (subring_transform_condition h) i j)
    (sub_mem (map_one (not_mem_of_residue_relations (ι := ι)) ▸ int_matrix_mem_subring _ 1 i j) (subring_transform_condition h i j))
end

section
variable (h : IterateGrowthBounds D l r τ B q) (hB : IntegralDifferentialBasis D.L D.y₀ D.y₀ B₀) {𝒥 : complex_coordinate_condition D.n ℝ → ℂ} {p b : ℕ} {C : ℂ} (P : GeneratedDegreeBound l τ B₀ p b 𝒥 C)
  (hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l))
include hB
theorem exists_frame_change_det_automorphy {γ : matrix_transformation_group D.n} (a : γ ∈ D.norm_kronecker_eq_mul 3) (hx : x ∈ D.X) : ∃ u : Matrix (Fin (W.differential_anticommutes_with_action D)) (Fin (W.differential_anticommutes_with_action D)) ℂ,
    not_mem_of_residue_relations γ.1 * projection_inverse_identities D B₀ x = projection_inverse_identities D B₀ (arithmeticAction_1 γ x) * u ∧ u.det = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) x :=
  exists_automorphy_matrix hB hx (analytic_on_complex_ball.P.local_parameter_action_1 (algebraic_adjoin_of_dimension_gap a)).1 ((analytic_on_complex_ball.P.local_parameter_action_1 (algebraic_adjoin_of_dimension_gap a)).2.2 x hx)
theorem automorphy_factor_mul_conj {γ : matrix_transformation_group D.n} (a : γ ∈ D.norm_kronecker_eq_mul 3) (hx : x ∈ D.X) (hy : y ∈ D.X) : ((projection_inverse_identities D B₀ (arithmeticAction_1 γ y))ᴴ * scaled_mul_mem_filtration D.L ℂ * projection_inverse_identities D B₀ (arithmeticAction_1 γ x)).det *
    D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) x * star (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y) = ((projection_inverse_identities D B₀ y)ᴴ * scaled_mul_mem_filtration D.L ℂ * projection_inverse_identities D B₀ x).det := by
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := exists_frame_change_det_automorphy hB a hx
  obtain ⟨u', h_mem_471, h_le_3050⟩ := exists_frame_change_det_automorphy hB a hy
  rw [← mem_subfield_of_algebraic_sequence, ← h_le_3050]
  exact det_pairing_change_frame (by rw [conj_transpose_cast_int]; exact transpose_mul_form_mul_eq_1 (algebraic_adjoin_of_dimension_gap a)) u1 h_mem_471
theorem local_automorphy_factor_ne_zero {γ : matrix_transformation_group D.n} (a : γ ∈ D.norm_kronecker_eq_mul 3) (hx : x ∈ D.X) : D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) x ≠ 0 :=
  right_ne_zero_of_mul (left_ne_zero_of_mul ((automorphy_factor_mul_conj hB a hx hx).trans_ne (projection_gram_det_ne_zero_and hB hx).1))
omit hB in
theorem stacked_period_matrix_action (a : IntegralFieldRealization h 3) (hx : x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) : not_mem_of_residue_relations a.1.2.1 * stacked_period_matrix (τ x) = stacked_period_matrix (τ (arithmeticAction_1 a.1.1 x)) * SiegelGeometry.den a.1.2.1 (τ x) := by
  rw [a.2.2.2.2 x hx, mul_stacked_period _ (exists_combined_theta_data h hx)]
include P hy
theorem exists_bounded_eliminant_of_invariant_family : ∃ φ : IntegralFieldRealization h 3 →* ℂ, ∀ a, φ a * star (φ a) = 1 ∧ ∀ x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l),
    𝒥 (arithmeticAction_1 a.1.1 x) * (SiegelGeometry.den a.1.2.1 (τ x)).det ^ b = φ a * (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D a.1.1) x ^ p * 𝒥 x) := by
  have fx : ∀ a : IntegralFieldRealization h 3, ∀ x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), arithmeticAction_1 a.1.1 x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) := fun a x => arithmetic_action_mem_theta_level a.2.1 a.2.2.2.1
  have eventually_eq_of_equal_invariants : ∀ a : IntegralFieldRealization h 3, ∀ x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D a.1.1) x ^ p * 𝒥 x ≠ 0 := fun a x hx =>
    mul_ne_zero (pow_ne_zero _ (local_automorphy_factor_ne_zero hB a.2.1 hx.1)) (P.2 x hx).1
  obtain ⟨χ, c0⟩ : ∃ χ : IntegralFieldRealization h 3 → complex_coordinate_condition D.n ℝ → ℂ, ∀ a, ∀ x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l),
      𝒥 (arithmeticAction_1 a.1.1 x) * (SiegelGeometry.den a.1.2.1 (τ x)).det ^ b = χ a x * (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D a.1.1) x ^ p * 𝒥 x) :=
    ⟨fun a x => 𝒥 (arithmeticAction_1 a.1.1 x) * (SiegelGeometry.den a.1.2.1 (τ x)).det ^ b / (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D a.1.1) x ^ p * 𝒥 x),
      fun a x hx => (div_mul_cancel₀ _ (eventually_eq_of_equal_invariants a x hx)).symm⟩
  have c1 : ∀ a, ∀ x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), χ a x * star (χ a y) = 1 := fun a x hx => by
    have mul_106 := det_pairing_change_frame (K := J (Fin g) ℂ) (by
      rw [conj_transpose_cast_int, ← SiegelGeometry.number_field_prime_condition_16.complexify_transpose_1, ← complex_cast_symplectic_form, ← map_mul, ← map_mul, SymplecticGroup.mem_iff'.1 a.1.2.2]) (stacked_period_matrix_action h a hx) (stacked_period_matrix_action h a hy)
    have e1 := (P.2 _ (fx a x hx)).2 _ (fx a y hy)
    have e2 := (P.2 x hx).2 y hy
    have spe_100 := congrArg star (c0 a y hy)
    have finite_prime_condition_of_max_valuation_diff := det_period_sub_conj_ne_zero h hx hy
    rw [(augmented_weights (exists_combined_theta_data h hy).1).1, (augmented_weights (exists_combined_theta_data h (fx a y hy)).1).1] at mul_106
    rw [← derivation_mul_period_eq_zero] at finite_prime_condition_of_max_valuation_diff
    simp only [star_mul', star_pow] at spe_100
    refine mul_right_cancel₀ (mul_ne_zero P.1 (pow_ne_zero b finite_prime_condition_of_max_valuation_diff)) ?_
    nth_rw 1 [← e2]
    rw [← mul_106, ← automorphy_factor_mul_conj hB a.2.1 hx.1 hy.1]
    linear_combination (SiegelGeometry.den a.1.2.1 (τ x)).det ^ b * star (SiegelGeometry.den a.1.2.1 (τ y)).det ^ b * e1 -
      ((projection_inverse_identities D B₀ (arithmeticAction_1 a.1.1 y))ᴴ * scaled_mul_mem_filtration D.L ℂ * projection_inverse_identities D B₀ (arithmeticAction_1 a.1.1 x)).det ^ p * (star (𝒥 (arithmeticAction_1 a.1.1 y)) *
        star (SiegelGeometry.den a.1.2.1 (τ y)).det ^ b * c0 a x hx + χ a x * (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D a.1.1) x ^ p * 𝒥 x) * spe_100)
  have c2 : ∀ a, ∀ x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), χ a x = χ a y := fun a x hx =>
    mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (c1 a y hy)) ((c1 a x hx).trans (c1 a y hy).symm)
  have curve_point_vanishing_of_fiber_hypotheses : ∀ a a', χ (a * a') y = χ a y * χ a' y := fun a a' => mul_right_cancel₀ (eventually_eq_of_equal_invariants (a * a') y hy) (by
    rw [← c0 _ y hy, Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, mul_mem_add_grading, (((nondegenerate_matrix_conditions_hold g).2.1 a'.1.2).2 _ (exists_combined_theta_data h hy)).2,
      ← a'.2.2.2.2 y hy, show local_parameter D (a.1.1 * a'.1.1) = local_parameter D a.1.1 * local_parameter D a'.1.1 from lift_mul_eq_lift_add _ _, analytic_on_complex_ball.P.automorphy_factor_cocycle hypersurface_analytic_matrix_condition zilber_pink_height_bound_holds_2 hy.1
        (analytic_on_complex_ball.P.local_parameter_action_1 (algebraic_adjoin_of_dimension_gap a'.2.1)).1 ((analytic_on_complex_ball.P.local_parameter_action_1 (algebraic_adjoin_of_dimension_gap a'.2.1)).2.2 y hy.1), det_mul, ← c2 a _ (fx a' y hy)]
    linear_combination (SiegelGeometry.den a'.1.2.1 (τ y)).det ^ b * c0 a _ (fx a' y hy) +
      χ a (arithmeticAction_1 a'.1.1 y) * D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D a.1.1) (arithmeticAction_1 a'.1.1 y) ^ p * c0 a' y hy)
  exact ⟨⟨⟨fun a => χ a y, mul_right_cancel₀ (left_ne_zero_of_mul_eq_one (c1 1 y hy)) (by rw [← curve_point_vanishing_of_fiber_hypotheses, one_mul, one_mul])⟩, curve_point_vanishing_of_fiber_hypotheses⟩,
    fun a => ⟨c1 a y hy, fun x hx => (c0 a x hx).trans (congrArg (· * _) (c2 a x hx))⟩⟩
theorem map_sub_sum_zsmul (s1 : complex_function_condition_2 smooth_mollifier_commutator_deriv_bound.toSubring (corrected_block_apply D.L (block_mem_lie_algebra_iff y))) (s2 : complex_function_condition_2 smooth_mollifier_commutator_deriv_bound.toSubring (I • exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (τ y)))) (a : IntegralFieldRealization h 3)
    (hx : x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) : 𝒥 (arithmeticAction_1 a.1.1 x) * (SiegelGeometry.den a.1.2.1 (τ x)).det ^ b = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D a.1.1) x ^ p * 𝒥 x := by
  obtain ⟨φ, c⟩ := exists_bounded_eliminant_of_invariant_family h hB P hy
  have g2 := det_sub_conj_ne_zero (exists_combined_theta_data h hy)
  rw [← derivation_mul_period_eq_zero] at g2
  have p1 := (hypersurface_evaluation_eq D y).symm.trans (projection_gram_det_ne_zero_and hB hy.1).2
  have p2 := stacked_period_inverse_formula (exists_combined_theta_data h hy)
  generalize corrected_block_apply D.L (block_mem_lie_algebra_iff y) = H, I • exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (τ y)) = H' at s1 s2 p1 p2
  have integer_ring_criterion_of_saturation : ∀ a : IntegralFieldRealization h 3, φ a * (algebra_transform_2 H * not_mem_of_residue_relations a.1.1.1 * algebra_transform_2 H + (1 - algebra_transform_2 H)).det ^ p = (algebra_transform_2 H' * not_mem_of_residue_relations a.1.2.1 * algebra_transform_2 H' + (1 - algebra_transform_2 H')).det ^ b ∧
      (algebra_transform_2 H' * not_mem_of_residue_relations a.1.2.1 * algebra_transform_2 H' + (1 - algebra_transform_2 H')).det ^ b ≠ 0 := fun a => by
    obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := exists_frame_change_det_automorphy hB a.2.1 hy.1
    have f := arithmetic_action_mem_theta_level a.2.1 a.2.2.2.1 hy
    have e1 := det_compression_mul_det (projection_gram_det_ne_zero_and hB hy.1).1 p1 (not_mem_of_residue_relations a.1.1.1)
    have e2 := det_compression_mul_det g2 p2 (not_mem_of_residue_relations a.1.2.1)
    have spe_100 := det_period_sub_conj_ne_zero h f hy
    rw [← derivation_mul_period_eq_zero] at spe_100
    rw [u1, ← Matrix.mul_assoc _ _ u, det_mul _ u, mem_subfield_of_algebraic_sequence] at e1
    rw [stacked_period_matrix_action h a hy, ← Matrix.mul_assoc (derivation_to_triples _), det_mul] at e2
    refine ⟨mul_right_cancel₀ (mul_ne_zero P.1 (pow_ne_zero b g2)) ?_, pow_ne_zero _ (left_ne_zero_of_mul (e2.trans_ne
      (mul_ne_zero spe_100 (((nondegenerate_matrix_conditions_hold g).2.1 _).2 _ (exists_combined_theta_data h hy)).1)))⟩
    nth_rw 1 [← (P.2 y hy).2 y hy]
    rw [mul_left_comm _ C, ← mul_pow, e2, mul_mul_mul_comm, ← mul_pow, e1]
    linear_combination (SiegelGeometry.den a.1.2.1 (τ y)).det ^ b * (P.2 _ f).2 y hy -
      star (𝒥 y) * ((projection_inverse_identities D B₀ y)ᴴ * scaled_mul_mem_filtration D.L ℂ * projection_inverse_identities D B₀ (arithmeticAction_1 a.1.1 y)).det ^ p * (c a).2 y hy
  have u0 := fun a => right_ne_zero_of_mul ((integer_ring_criterion_of_saturation a).1.trans_ne (integer_ring_criterion_of_saturation a).2)
  have g1 := pow_mem (det_affine_mem (A := fun m : ℤ => not_mem_of_residue_relations (a ^ m).1.1.1) (congruence_pow_entry_mem ((Units.coeHom _).comp ((MonoidHom.fst _ _).comp
    (IntegralFieldRealization h 3).subtype)) (γ := a) (((canonical_heights D 3).1 _).1 a.2.1).2) (algebra_transform_2 H) (algebra_transform_2 H) (1 - algebra_transform_2 H)) p
  have lift_compatibility_of_intertwining := pow_mem (det_affine_mem (A := fun m : ℤ => not_mem_of_residue_relations (a ^ m).1.2.1) (congruence_pow_entry_mem ((Submonoid.subtype _).comp ((MonoidHom.snd _ _).comp
    (IntegralFieldRealization h 3).subtype)) (γ := a) a.2.2.1) (algebra_transform_2 H') (algebra_transform_2 H') (1 - algebra_transform_2 H')) b
  have i := idempotent_fixed_of_congruence (left_ne_zero_of_mul_eq_one (c a).1) (Function.ne_iff.2 ⟨0, u0 (a ^ (0 : ℤ))⟩) g1 (Set.mem_of_eq_of_mem
    (funext fun m => (congrArg (· * _) (map_zpow φ a m).symm).trans (integer_ring_criterion_of_saturation (a ^ m)).1) lift_compatibility_of_intertwining)
  have z : φ a ∈ smooth_mollifier_commutator_deriv_bound := Set.mem_of_eq_of_mem (eq_div_of_mul_eq (u0 a) (integer_ring_criterion_of_saturation a).1)
    (smooth_mollifier_commutator_deriv_bound.div_mem (pow_mem (projected_det_mem s2 _) b) (pow_mem (projected_det_mem s1 _) p))
  have := small i fun σ => by
    have := norm_automorphism_sq_eq_norm_product z σ
    rw [(c a).1, map_one, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at this
    rw [map_div₀, map_sub, map_one, map_ofNat, norm_div, Complex.norm_ofNat, div_lt_one three_pos]
    linarith [norm_sub_le (σ (φ a)) 1, norm_one (α := ℂ)]
  rw [(c a).2 x hx, sub_eq_zero.1 ((div_eq_zero_iff.1 this).resolve_right three_ne_zero), one_mul]
end

theorem adjoint_weight_integral_criterion (k : zilber_pink_height_conjecture) (pow_100 : SiegelGeometry.valuation_reduction_principle) (nu : finite_fiber_closure) (derivative_transformed_section : adjoint_differential_measure_condition) (mem_span_bounded_kernel_vectors : power_series_evaluation_valuation_condition) (sp : analytic_polynomial_condition_4) (exists_rational_intertwiner_of_weight_vanishing : wronskian_bounded_approximation) (norm_lt_one_of_trace_bounds : differential_valuation_condition_5) : is_adjoint_weight_basis.integral_differentiability_condition_1 := fun n g =>
  ⟨1, one_pos, fun D l r τ B q p b 𝒥 C n1 s1 h a _ C0 e => by
    rw [one_mul, one_mul, pow_one]
    refine ⟨⟨a, integral_of_derivation_valuation_bounds h k⟩, ⟨C, C0, e⟩, fun γ m δ c1 c2 curve_point_vanishing_of_fiber_hypotheses x hx => ?_⟩
    replace h := iterate_growth_mono h (Nat.le_add_right B (scaled_mul_mem_filtration D.L ℤ).det.natAbs)
    have shifted_commutator_sandwich_eq_zero : |(scaled_mul_mem_filtration D.L ℤ).det| ≤ (B + (scaled_mul_mem_filtration D.L ℤ).det.natAbs : ℕ) := by push_cast; omega
    obtain ⟨B₀, hB⟩ := analytic_on_complex_ball.P.valuation_comparison_of_linear_forms (D := D)
    obtain ⟨C', P⟩ := exists_generated_degree_bound_1 h hB k a C0 e
    obtain ⟨y, hy, Z, -, s⟩ := (uniform_bounds_of_certificates exists_rational_intertwiner_of_weight_vanishing norm_lt_one_of_trace_bounds n g q).choose_spec D l r τ _ n1 s1 shifted_commutator_sandwich_eq_zero h x hx
    obtain ⟨_, _, _, -, t⟩ := (exists_nonzero_specialization_factor pow_100 nu derivative_transformed_section mem_span_bounded_kernel_vectors sp n g q).choose_spec D l r τ _ n1 s1 shifted_commutator_sandwich_eq_zero h
    obtain ⟨_, _, -, t1, t2⟩ := (t Z _ le_rfl).2 y hy s
    exact map_sub_sum_zsmul h hB P hy t1.1 t2.1 ⟨(γ, δ), m, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ hx⟩

end finite_scale_index.polynomial_differentiation_condition_1.R
