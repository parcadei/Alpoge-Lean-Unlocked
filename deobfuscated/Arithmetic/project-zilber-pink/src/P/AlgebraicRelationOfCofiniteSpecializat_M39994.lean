import P.ExistsIntermediateFieldWithIndepGenera_M47350
import P.ExistsBoundedAnnihilatorOfAeval_M30289
import P.CompatibleLevelOperators_M07053
import P.PolynomialExpressionBoundMapOfMonomial_M36673
import P.LieNormBound_M15518
import P.LieMatrixDescent_M25368

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.R
open Matrix Complex finite_scale_index.L
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system derivation_to_triples stacked_period_matrix toR exists_derivation_over_algebraic_extension real_matrix_of_int PlaceSpecialization disjoint_average_norm_dist_bounds coefficient_norm_estimate nondegenerate_matrix_conditions_hold)
open SiegelGeometry.number_field_prime_condition_16 (exists_nonzero_twisted_power_sum)
open W (BoundedAlgebraicInteger bounded_complex_family ThetaLevelHypotheses bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation WronskianValuationBounds valuative_differential_condition rational_matrix_bound_2)
open analytic_on_complex_ball (sum_100 exists_bounded_integer_kernel_generators local_parameter)
open Filter Topology
section
variable {g : ℕ} {τ σ : WittCoordinateLift g}
theorem wt {A : Type} [Ring A] [Algebra ℂ A] {J N : A} {s : ℂ} (j : J * J = -1) (s0 : s ≠ 0)
    (h : J * N - N * J = (2 : ℂ) • s • N) : J * N = s • N ∧ N * N = 0 := by
  have a : N * J = -(J * N) := eq_neg_of_add_eq_zero_right ((smul_eq_zero.1 (show (2 * s) • (J * N + N * J) = 0 by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) j * N - N * j - J * h - h * J)).resolve_left (mul_ne_zero two_ne_zero s0))
  have c : J * N = s • N := smul_right_injective A (two_ne_zero (α := ℂ)) (show (2 : ℂ) • (J * N) = (2 : ℂ) • s • N by
    rw [← h, a, two_smul, sub_neg_eq_add])
  have d := mul_assoc N J N
  rw [a, c, neg_mul, smul_mul_assoc, mul_smul_comm, neg_eq_iff_add_eq_zero, ← add_smul] at d
  exact ⟨c, (smul_eq_zero.1 d).resolve_left (by rwa [add_self_eq_zero])⟩
theorem complexify_real_symplectic_form : exists_nonzero_twisted_power_sum (J (Fin g) ℝ) = J (Fin g) ℂ := Matrix.map_J _ ofRealHom
theorem augmented_weights (h : τ.IsSymm) : (stacked_period_matrix τ)ᴴ * J (Fin g) ℂ = derivation_to_triples (disjoint_average_norm_dist_bounds τ) ∧ (stacked_period_matrix τ)ᵀ * J (Fin g) ℂ = derivation_to_triples τ := by
  have : τᴴ = disjoint_average_norm_dist_bounds τ := by rw [conjTranspose, h.eq]; rfl
  rw [stacked_period_matrix, conjTranspose_fromRows_eq_fromCols_conjTranspose, transpose_fromRows, J, fromCols_mul_fromBlocks,
    fromCols_mul_fromBlocks, this, h.eq]
  simp [derivation_to_triples]
theorem derivation_mul_period_eq_zero (σ τ : WittCoordinateLift g) : derivation_to_triples σ * stacked_period_matrix τ = τ - σ := by rw [derivation_to_triples, stacked_period_matrix, fromCols_mul_fromRows]; simp [sub_eq_add_neg]
theorem isolate_weight_component (h : τ ∈ exi_130 g) : exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ) * exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ) = -1 ∧ exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ) * stacked_period_matrix τ = I • stacked_period_matrix τ ∧ derivation_to_triples τ * exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ) = -I • derivation_to_triples τ ∧
    derivation_to_triples (disjoint_average_norm_dist_bounds τ) * exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ) = I • derivation_to_triples (disjoint_average_norm_dist_bounds τ) := by
  obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value, -, -, tensor_valuation_bound⟩ := (coefficient_norm_estimate g).1 τ h
  have e : exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ) * stacked_period_matrix τ = I • stacked_period_matrix τ := (tensor_valuation_bound _).2 rfl
  have k : J (Fin g) ℂ * exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ) = -((exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ))ᵀ * J (Fin g) ℂ) := by
    rw [← complexify_real_symplectic_form, ← SiegelGeometry.number_field_prime_condition_16.twisted_matrix_transpose, ← map_mul, ← map_mul, ← map_neg, eq_neg_of_add_eq_zero_right deriv_eq_sub_base_value]
  refine ⟨by rw [← map_mul, derivation_coordinate_eq_sum, map_neg, map_one], e, ?_, ?_⟩
  · rw [← (augmented_weights h.1).2, Matrix.mul_assoc, k, Matrix.mul_neg, ← Matrix.mul_assoc, ← transpose_mul, e, transpose_smul,
      Matrix.smul_mul, neg_smul]
  · rw [← (augmented_weights h.1).1, Matrix.mul_assoc, k, Matrix.mul_neg, ← Matrix.mul_assoc,
      show (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ))ᵀ = (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ))ᴴ from Matrix.ext fun i j => (conj_ofReal _).symm, ← conjTranspose_mul, e,
      conjTranspose_smul, Matrix.smul_mul, ← neg_smul]
    simp
theorem map_coefficients_of_algebra_compatibility {κ : Type} {Y : Matrix κ (power_series_order_ideal g) ℂ} {J N : upper_half_plane_relation g ℂ} {s : ℂ} (s0 : s ≠ 0) (a : Y * J = -s • Y) (b : J * N = s • N) :
    Y * N = 0 := by
  have := Matrix.mul_assoc Y J N
  rw [a, b, Matrix.smul_mul, Matrix.mul_smul, neg_smul, neg_eq_iff_add_eq_zero, ← add_smul] at this
  exact (smul_eq_zero.1 this).resolve_left (by rwa [add_self_eq_zero])
theorem kernel_eq_period_graph {κ : Type} {Y : Matrix (power_series_order_ideal g) κ ℂ} (h : derivation_to_triples τ * Y = 0) : Y = stacked_period_matrix τ * Y.toRows₂ := by
  rw [← fromRows_toRows Y, derivation_to_triples, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at h
  rw [stacked_period_matrix, fromRows_mul, Matrix.one_mul, ← h, fromRows_toRows]
theorem factor_of_mul_period_eq_zero {κ : Type} {Y : Matrix κ (power_series_order_ideal g) ℂ} (h : Y * stacked_period_matrix τ = 0) : Y = Y.toCols₁ * derivation_to_triples τ := by
  rw [← fromCols_toCols Y, stacked_period_matrix, fromCols_mul_fromRows, Matrix.mul_one, add_eq_zero_iff_neg_eq] at h
  rw [derivation_to_triples, mul_fromCols, Matrix.mul_one, Matrix.mul_neg, h, fromCols_toCols]
theorem det_sub_conj_eq_im_det (τ : WittCoordinateLift g) : (τ - disjoint_average_norm_dist_bounds τ).det = (2 * I) ^ g * ((τ.map im).det : ℝ) := by
  rw [show τ - disjoint_average_norm_dist_bounds τ = (2 * I) • exists_nonzero_twisted_power_sum (τ.map im) from Matrix.ext fun i j => (sub_conj _).trans (by
    simp [SiegelGeometry.number_field_prime_condition_16.matrix_entry_apply]; ring), det_smul, Fintype.card_fin]
  exact congrArg _ (ofRealHom.map_det _).symm
theorem det_sub_conj_ne_zero (h : τ ∈ exi_130 g) : (τ - disjoint_average_norm_dist_bounds τ).det ≠ 0 := by
  rw [det_sub_conj_eq_im_det]; simp [h.2.det_pos.ne']
theorem compact_chart_density_gluing {M : upper_half_plane_relation g ℝ} {W : WittCoordinateLift g} (h : exists_nonzero_twisted_power_sum M * stacked_period_matrix τ = stacked_period_matrix σ * W) :
    M.det * (τ.map im).det = (σ.map im).det * ‖W.det‖ ^ 2 := by
  have k : ∀ τ : WittCoordinateLift g, (stacked_period_matrix τ).map (starRingEnd ℂ) = stacked_period_matrix (disjoint_average_norm_dist_bounds τ) := fun τ => by
    ext (i | i) j <;> simp [stacked_period_matrix, disjoint_average_norm_dist_bounds, one_apply, apply_ite]
  have h' := congrArg (·.map (starRingEnd ℂ)) h
  simp only [Matrix.map_mul, k, show (exists_nonzero_twisted_power_sum M).map (starRingEnd ℂ) = exists_nonzero_twisted_power_sum M from Matrix.ext fun i j => conj_ofReal _] at h'
  have e : exists_nonzero_twisted_power_sum M * fromCols (stacked_period_matrix τ) (stacked_period_matrix (disjoint_average_norm_dist_bounds τ)) = fromCols (stacked_period_matrix σ) (stacked_period_matrix (disjoint_average_norm_dist_bounds σ)) * fromBlocks W 0 0 (W.map (starRingEnd ℂ)) := by
    rw [mul_fromCols, fromCols_mul_fromBlocks, h, h']; simp
  replace e := congrArg det e
  simp only [stacked_period_matrix, fromCols_fromRows_eq_fromBlocks, det_mul, det_fromBlocks_one₂₂, Matrix.mul_one, det_fromBlocks_zero₂₁,
    det_sub_conj_eq_im_det, show (exists_nonzero_twisted_power_sum M).det = (M.det : ℝ) from (ofRealHom.map_det _).symm,
    show (W.map (starRingEnd ℂ)).det = starRingEnd ℂ W.det from ((starRingEnd ℂ).map_det _).symm, mul_conj'] at e
  rw [mul_left_comm, mul_assoc, mul_right_inj' (by simp)] at e
  exact_mod_cast e
theorem differentiable_det {E κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype κ] [DecidableEq κ] {A : E → Matrix κ κ ℂ}
    (h : ∀ i j, Differentiable ℂ fun x => A x i j) : Differentiable ℂ fun x => (A x).det := by
  simp only [det_apply']
  fun_prop
end

variable {D : IsHypersurfacePresentation} {g B : ℕ} {q : ℚ} {l : transform_compatible D.n ℚ} {r : Fin D.n → upper_half_plane_relation g ℚ} {τ : complex_coordinate_condition D.n ℝ → WittCoordinateLift g} {x x' y v : complex_coordinate_condition D.n ℝ} {ξ : complex_coordinate_condition D.n ℂ}
theorem exists_scaled_comparison_maps (hy : y ∈ D.X) (hx : x ∈ D.X) : ∃ b ∈ Lie.exists_ball_differentiable_scaled_chart D.L y, Lie.projective_residue_value D.L y b = x ∧ D.co y x = Lie.hermitian_pairing_eq_twice_norm_sq D.L y b := by
  obtain ⟨b, m, rfl⟩ := (lie_norm_bound _ D.L y (mem_homogeneous_system_1 hy)).1.surjOn ((orbit_eq_of_mem hy).ge hx)
  exact ⟨b, m, rfl, ((lie_matrix_norm_bound D y hy).2.2 b m).1⟩
theorem coordinates_injective (hy : y ∈ D.X) (hx : x ∈ D.X) (hx' : x' ∈ D.X) (e : D.co y x = D.co y x') : x = x' := by
  obtain ⟨b, -, rfl, h⟩ := exists_scaled_comparison_maps hy hx
  obtain ⟨b', -, rfl, h'⟩ := exists_scaled_comparison_maps hy hx'
  rw [← real_part_pairing_eq_1 y b, ← h, e, h', real_part_pairing_eq_1]
theorem eq_zero_of_recursive_divisibility (e : ad D.L ℝ x *ᵥ y = 0) : D.co y x = 0 := by
  rw [IsHypersurfacePresentation.co, (matrix_eigenvector_identity (s := 0) (by rw [complex_structure_intertwines_adjoint, e, zero_smul, block_coordinates_eq_real, map_zero])).1]
  simp
theorem maps_ball_of_dense_sphere (hy : y ∈ D.X) : Convex ℝ (D.co y '' D.X) := by
  convert (lie_norm_bound _ D.L y (mem_homogeneous_system_1 hy)).2.1.is_linear_image (f := Lie.hermitian_pairing_eq_twice_norm_sq D.L y) ⟨fun a b => ?_, fun c a => ?_⟩ using 1
  · refine Set.ext fun ξ => ⟨fun ⟨x, hx, e⟩ => (exists_scaled_comparison_maps hy hx).imp fun b h => ⟨h.1, h.2.2.symm.trans e⟩, ?_⟩
    rintro ⟨b, m, rfl⟩
    exact ⟨_, ((lie_matrix_norm_bound D y hy).2.2 b m).2.1, ((lie_matrix_norm_bound D y hy).2.2 b m).1⟩
  · simp only [Lie.hermitian_pairing_eq_twice_norm_sq, Lie.exists_integral_commutator_expansion, mulVec_add, block_coordinates_eq_real, map_add, smul_add]
    abel
  · simp only [Lie.hermitian_pairing_eq_twice_norm_sq, Lie.exists_integral_commutator_expansion, mulVec_smul, block_coordinates_eq_real, map_smul, smul_add, smul_comm c I]
theorem exists_finite_valuation_neighborhood (hy : y ∈ D.X) (p : D.pm y *ᵥ ξ = ξ) : IsOpen {t : ℂ | t • ξ ∈ D.co y '' D.X} := isOpen_iff_mem_nhds.2 fun t ⟨x, hx, e⟩ => by
  have := (((hypersurface_analytic_matrix_condition D).1 y hy).2 x hx).2.2.2 _ self_mem_nhdsWithin
  rw [e] at this
  have c : Tendsto (fun s : ℂ => s • ξ) (𝓝 t) (𝓝[{ξ | D.pm y *ᵥ ξ = ξ}] (t • ξ)) := tendsto_nhdsWithin_iff.2
    ⟨(continuous_id.smul continuous_const).tendsto t, .of_forall fun s => show D.pm y *ᵥ s • ξ = s • ξ by rw [mulVec_smul, p]⟩
  exact c this
theorem weighted_monomial_mem {M : transform_compatible D.n ℝ} (e : M.map ofReal *ᵥ ξ = ξ) : ∃ a b, M *ᵥ a = a ∧ M *ᵥ b = b ∧ ξ = block_mem_lie_algebra_iff a + I • block_mem_lie_algebra_iff b :=
  ⟨fun i => (ξ i).re, fun i => (ξ i).im, funext fun i => by simpa [mulVec, dotProduct] using congrArg re (congrFun e i),
    funext fun i => by simpa [mulVec, dotProduct] using congrArg im (congrFun e i), funext fun i => by simp [block_mem_lie_algebra_iff, mul_comm I]⟩

def is_analytic_over_of_involution_preserving (r : Fin D.n → upper_half_plane_relation g ℚ) : complex_coordinate_condition D.n ℂ →ₗ[ℂ] upper_half_plane_relation g ℂ := Fintype.linearCombination ℂ fun k => com_124 (r k)
def real_linear_combination (r : Fin D.n → upper_half_plane_relation g ℚ) : complex_coordinate_condition D.n ℝ →ₗ[ℝ] upper_half_plane_relation g ℝ := Fintype.linearCombination ℝ fun k => toR (r k)
theorem coordinate_map_eq_sum (x : complex_coordinate_condition D.n ℝ) : commute_or_bounded_common_multiple D r x = real_linear_combination r x := rfl
theorem complexify_linear_combination (x : complex_coordinate_condition D.n ℝ) : exists_nonzero_twisted_power_sum (real_linear_combination r x) = is_analytic_over_of_involution_preserving r (block_mem_lie_algebra_iff x) := by
  ext i j
  simp [real_linear_combination, is_analytic_over_of_involution_preserving, Fintype.linearCombination_apply, SiegelGeometry.number_field_prime_condition_16.matrix_entry_apply, Matrix.sum_apply, toR, com_124, block_mem_lie_algebra_iff]
theorem transform_two_smul (M : upper_half_plane_relation g ℝ) : exists_nonzero_twisted_power_sum ((2 : ℝ) • M) = (2 : ℂ) • exists_nonzero_twisted_power_sum M := by rw [two_smul, two_smul, map_add]
abbrev exists_equivariant_coordinate_algebra (l : transform_compatible D.n ℚ) : transform_compatible D.n ℂ := (bifiltration_and_deriv_compatibility_of_over l).map ofReal

variable (h : IterateGrowthBounds D l r τ B q)
include h
theorem exists_graded_family_model : A.Is D.L D.L (bifiltration_and_deriv_compatibility_of_over l) (bifiltration_and_deriv_compatibility_of_over l) := ⟨(matrix_transform_mul_1 l l).symm.trans ((congrArg exists_positive_trace_ratio h.inv.2.1).trans trace_ratio_one), hom_intertwines_ad h.inv.1.2.2⟩
theorem prime_ideal_chart_criterion (a : bifiltration_and_deriv_compatibility_of_over l *ᵥ x = x) (b : bifiltration_and_deriv_compatibility_of_over l *ᵥ v = v) : bifiltration_and_deriv_compatibility_of_over l *ᵥ ad D.L ℝ x *ᵥ v = ad D.L ℝ x *ᵥ v := by
  rw [SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (exists_graded_family_model h).h, a, b]
theorem homogeneous_gradient_estimate (hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (x : complex_coordinate_condition D.n ℝ) : D.co y (bifiltration_and_deriv_compatibility_of_over l *ᵥ x) = exists_equivariant_coordinate_algebra l *ᵥ D.co y x := by
  have := (exists_graded_family_model h).co (m := D.mem) (m' := D.mem) y x
  rwa [hy.2] at this
theorem projection_sum_smul_eq_self (hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (hx : x ∈ D.X) (e : exists_equivariant_coordinate_algebra l *ᵥ D.co y x = D.co y x) : x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) :=
  ⟨hx, coordinates_injective hy.1 (h.inv.1.2.2.2 x hx) hx ((homogeneous_gradient_estimate h hy x).trans e)⟩
theorem exists_combined_theta_data (hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) : τ y ∈ exi_130 g := let ⟨_, _, _, _, k⟩ := h.exists_common_valuation_denominator; (k y hy).1
theorem fixed_vector_theta_identity (hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (b : bifiltration_and_deriv_compatibility_of_over l *ᵥ v = v) :
    complex_of_rooted_direction_system (τ y) * real_linear_combination r v - real_linear_combination r v * complex_of_rooted_direction_system (τ y) = (2 : ℝ) • real_linear_combination r (ad D.L ℝ y *ᵥ v) := by
  obtain ⟨ζ, Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, k⟩ := h.exists_common_valuation_denominator
  have c : ζ * real_linear_combination r v = real_linear_combination r v * ζ := (Commute.span_left (by rintro _ ⟨A, a, rfl⟩; exact (determinant_product_equations_of_fintype A a).2.2.2 v b) ζ map_zeta_ratio_inv_action).eq
  rw [(k y hy).2, ← coordinate_map_eq_sum (_ *ᵥ _), ← (h.lie y v hy.2 b).2, add_mul, mul_add, c, smul_mul_assoc, mul_smul_comm, smul_sub, coordinate_map_eq_sum v]
  abel
theorem abs_val_form_le (hx : x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) : complex_of_rooted_direction_system (τ x) - complex_of_rooted_direction_system (τ y) = (2 : ℝ) • real_linear_combination r (x - y) := by
  obtain ⟨ζ, Z, -, -, k⟩ := h.exists_common_valuation_denominator
  rw [(k y hy).2, (k x hx).2, add_sub_add_right_eq_sub, map_sub, smul_sub, coordinate_map_eq_sum, coordinate_map_eq_sum]
theorem linear_forms_matrix_sq_zero (hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (b : exists_equivariant_coordinate_algebra l *ᵥ ξ = ξ) {s : ℂ} (s0 : s ≠ 0) (e : D.complex_structure_intertwine y *ᵥ ξ = s • ξ) :
    exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (τ y)) * is_analytic_over_of_involution_preserving r ξ = s • is_analytic_over_of_involution_preserving r ξ ∧ is_analytic_over_of_involution_preserving r ξ * is_analytic_over_of_involution_preserving r ξ = 0 := by
  refine wt (isolate_weight_component (exists_combined_theta_data h hy)).1 s0 ?_
  rw [← map_smul, ← e]
  obtain ⟨u, v, a, b', rfl⟩ := weighted_monomial_mem b
  have k : ∀ v, bifiltration_and_deriv_compatibility_of_over l *ᵥ v = v → exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (τ y)) * is_analytic_over_of_involution_preserving r (block_mem_lie_algebra_iff v) - is_analytic_over_of_involution_preserving r (block_mem_lie_algebra_iff v) * exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (τ y)) = (2 : ℂ) • is_analytic_over_of_involution_preserving r (D.complex_structure_intertwine y *ᵥ block_mem_lie_algebra_iff v) :=
    fun v b => by rw [complex_structure_intertwines_adjoint, ← complexify_linear_combination, ← complexify_linear_combination, ← map_mul, ← map_mul, ← map_sub, fixed_vector_theta_identity h hy b, transform_two_smul]
  simp only [mulVec_add, mulVec_smul, map_add, map_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add]
  linear_combination (norm := module) k u a + I • k v b'
theorem low (hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (b : exists_equivariant_coordinate_algebra l *ᵥ ξ = ξ) (p : D.pm y *ᵥ ξ = ξ) :
    derivation_to_triples (disjoint_average_norm_dist_bounds (τ y)) * is_analytic_over_of_involution_preserving r ξ = 0 ∧ (1 - is_analytic_over_of_involution_preserving r ξ) * (1 + is_analytic_over_of_involution_preserving r ξ) = 1 := by
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := linear_forms_matrix_sq_zero h hy b (neg_ne_zero.2 I_ne_zero) ((RationalBoxApproximation.coordinate_transform_identity (mem_homogeneous_system_1 hy.1)).1.1 ⟨ξ, p⟩)
  exact ⟨map_coefficients_of_algebra_compatibility (neg_ne_zero.2 I_ne_zero) (by rw [neg_neg]; exact (isolate_weight_component (exists_combined_theta_data h hy)).2.2.2) shifted_commutator_sandwich_eq_zero, by
    linear_combination (norm := noncomm_ring) -mul_106⟩
theorem exists_bounded_coeffs_of_mem_span (hx : x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) : exists_equivariant_coordinate_algebra l *ᵥ D.co y x = D.co y x ∧ D.pm y *ᵥ D.co y x = D.co y x :=
  ⟨(homogeneous_gradient_estimate h hy x).symm.trans (congrArg _ hx.2), (((hypersurface_analytic_matrix_condition D).1 y hy.1).2 x hx.1).1⟩
theorem period_matrix_relation (hx : x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) : derivation_to_triples (τ x) * ((1 + is_analytic_over_of_involution_preserving r (D.co y x)) * stacked_period_matrix (τ y)) = 0 := by
  obtain ⟨b, p⟩ := exists_bounded_coeffs_of_mem_span h hx hy
  have t := (((hypersurface_analytic_matrix_condition D).1 y hy.1).2 x hx.1).2.1.2
  rw [negated_matrix_parameter_bound ((RationalBoxApproximation.coordinate_transform_identity (mem_homogeneous_system_1 hy.1)).1.1 ⟨_, p⟩)] at t
  have k := map_coefficients_of_algebra_compatibility I_ne_zero (isolate_weight_component (exists_combined_theta_data h hx)).2.2.1 (linear_forms_matrix_sq_zero h hx (ξ := block_mem_lie_algebra_iff x - (block_mem_lie_algebra_iff y + I • D.co y x)) (by
    rw [mulVec_sub, mulVec_add, mulVec_smul, b, ← complexify_mul_vec_1, ← complexify_mul_vec_1, hx.2, hy.2]) I_ne_zero (by
      rw [← t, mulVec_mulVec, analytic_on_complex_ball.P.complex_structure_mul_projection_1 hx.1, smul_mulVec])).1
  have d := congrArg (fun M => derivation_to_triples (τ x) * exists_nonzero_twisted_power_sum M * stacked_period_matrix (τ y)) (abs_val_form_le h hx hy)
  rw [← sub_sub, map_sub, map_smul, Matrix.mul_sub, sub_eq_zero] at k
  simp only [map_sub exists_nonzero_twisted_power_sum, transform_two_smul, complexify_linear_combination, block_coordinates_eq_real, map_sub (complexify_coordinates _), Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    (isolate_weight_component (exists_combined_theta_data h hx)).2.2.1, Matrix.mul_assoc _ (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (τ y))), (isolate_weight_component (exists_combined_theta_data h hy)).2.1] at d k
  rw [k, Matrix.smul_mul] at d
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, ← Matrix.mul_assoc]
  refine (smul_eq_zero.1 ?_).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)
  linear_combination (norm := module) -d
theorem eventually_analytic_orbit_relation (hx : x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) : ∃ W : WittCoordinateLift g, (1 + is_analytic_over_of_involution_preserving r (D.co y x)) * stacked_period_matrix (τ y) = stacked_period_matrix (τ x) * W ∧
    (τ x - disjoint_average_norm_dist_bounds (τ y)) * W = τ y - disjoint_average_norm_dist_bounds (τ y) := by
  refine ⟨_, kernel_eq_period_graph (period_matrix_relation h hx hy), ?_⟩
  rw [← derivation_mul_period_eq_zero, Matrix.mul_assoc, ← kernel_eq_period_graph (period_matrix_relation h hx hy), ← Matrix.mul_assoc, Matrix.mul_add, (low h hy (exists_bounded_coeffs_of_mem_span h hx hy).1 (exists_bounded_coeffs_of_mem_span h hx hy).2).1,
    add_zero, Matrix.mul_one, derivation_mul_period_eq_zero]
theorem det_period_sub_conj_ne_zero (hx : x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) : (τ x - disjoint_average_norm_dist_bounds (τ y)).det ≠ 0 :=
  let ⟨_, _, e⟩ := eventually_analytic_orbit_relation h hx hy; left_ne_zero_of_mul (by rw [← det_mul, e]; exact det_sub_conj_ne_zero (exists_combined_theta_data h hy))
theorem integral_of_derivation_valuation_bounds (k : zilber_pink_height_conjecture) (i j : Fin g) : ∃ f, D.DifferentiablePointGerm f ∧ ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), τ y i j = f y := by
  obtain e | ⟨y, hy⟩ := (ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)).eq_empty_or_nonempty
  · exact ⟨0, zero_mem (RationalBoxApproximation.integral_of_derivation_valuation_bounds D), by simp [e]⟩
  let W : complex_coordinate_condition D.n ℂ → WittCoordinateLift g := fun ξ => ((1 + is_analytic_over_of_involution_preserving r ((2 : ℂ)⁻¹ • (ξ + exists_equivariant_coordinate_algebra l *ᵥ ξ))) * stacked_period_matrix (τ y)).toRows₂
  have det_scaled_evaluation_matrix : ∀ a b, Differentiable ℂ fun ξ => W ξ a b := fun a b => by
    simp only [W, toRows₂_apply, mul_apply, Matrix.add_apply, is_analytic_over_of_involution_preserving, Fintype.linearCombination_apply, Matrix.sum_apply,
      Matrix.smul_apply, Pi.smul_apply, Pi.add_apply, mulVec, dotProduct, smul_eq_mul]
    fun_prop
  have shifted_commutator_sandwich_eq_zero : ∀ ξ, ∀ x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), D.co y x = (2 : ℂ)⁻¹ • (ξ + exists_equivariant_coordinate_algebra l *ᵥ ξ) → (τ x - disjoint_average_norm_dist_bounds (τ y)) * W ξ = τ y - disjoint_average_norm_dist_bounds (τ y) :=
    fun ξ x hx e => by
      obtain ⟨V, v1, v2⟩ := eventually_analytic_orbit_relation h hx hy
      simp only [W, ← e, v1]
      rwa [stacked_period_matrix, fromRows_mul, toRows₂_fromRows, Matrix.one_mul]
  have mul_106 : ∀ x ∈ D.X, (W (D.co y x)).det ≠ 0 := fun x hx => by
    obtain ⟨z, hz, e⟩ := maps_ball_of_dense_sphere hy.1 ⟨x, hx, rfl⟩ ⟨_, h.inv.1.2.2.2 x hx, homogeneous_gradient_estimate h hy x⟩ (a := 2⁻¹) (b := 2⁻¹) (by norm_num) (by norm_num)
      (by norm_num)
    replace e : D.co y z = (2 : ℂ)⁻¹ • (D.co y x + exists_equivariant_coordinate_algebra l *ᵥ D.co y x) := e.trans (funext fun i => by simp [mul_add])
    refine right_ne_zero_of_mul (a := (τ z - disjoint_average_norm_dist_bounds (τ y)).det) ?_
    rw [← det_mul, shifted_commutator_sandwich_eq_zero _ z (projection_sum_smul_eq_self h hy hz (by rw [e, mulVec_smul, mulVec_add, mulVec_mulVec, (exists_graded_family_model h).aeval_tower_eq_eval_map, one_mulVec, add_comm])) e]
    exact det_sub_conj_ne_zero (exists_combined_theta_data h hy)
  refine ⟨_, ((k D y hy.1).1 _).2 ⟨fun ξ => disjoint_average_norm_dist_bounds (τ y) i j + ((τ y - disjoint_average_norm_dist_bounds (τ y)) * (W ξ).adjugate) i j * (W ξ).det⁻¹,
    (DifferentiableOn.mul (Differentiable.differentiableOn ?_) ((differentiable_det det_scaled_evaluation_matrix).differentiableOn.inv
      (Set.forall_mem_image (p := fun ξ => (W ξ).det ≠ 0).2 mul_106))).const_add _,
      fun _ _ => rfl⟩, fun x hx => ?_⟩
  · simp only [mul_apply, adjugate_apply]
    refine Differentiable.fun_sum fun a _ => Differentiable.const_mul (differentiable_det fun b c => ?_) _
    simp only [updateRow_apply]
    split_ifs
    exacts [differentiable_const _, det_scaled_evaluation_matrix _ _]
  · have := congrArg (· * (W (D.co y x)).adjugate) (shifted_commutator_sandwich_eq_zero (D.co y x) x hx (by rw [(exists_bounded_coeffs_of_mem_span h hx hy).1]; module))
    simp only [mul_assoc, mul_adjugate] at this
    simp only [← this]
    rw [mul_smul_comm, mul_one, Matrix.smul_apply, smul_eq_mul, mul_comm (det _), mul_inv_cancel_right₀ (mul_106 x hx.1),
      Matrix.sub_apply, add_sub_cancel]
theorem algebraic_relation_of_cofinite_specializations (k : zilber_pink_height_conjecture) (hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) {f f' : complex_coordinate_condition D.n ℝ → ℂ} (a : D.DifferentiablePointGerm f) (a' : D.DifferentiablePointGerm f')
    (b : ∀ x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), f' x ≠ 0 ∧ ‖f x / f' x‖ ≤ ‖f y / f' y‖) (hx : x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) : f x / f' x = f y / f' y := by
  obtain ⟨φ, p1, p2⟩ := ((k D y hy.1).1 f).1 a
  obtain ⟨φ', bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := ((k D y hy.1).1 f').1 a'
  obtain ⟨c1, c2⟩ := exists_bounded_coeffs_of_mem_span h hx hy
  have m : ∀ t : ℂ, t • D.co y x ∈ D.co y '' D.X → ∃ z ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), φ (t • D.co y x) = f z ∧ φ' (t • D.co y x) = f' z :=
    fun t ⟨z, hz, e⟩ => ⟨z, projection_sum_smul_eq_self h hy hz (by rw [e, mulVec_smul, c1]), e ▸ (p2 z hz).symm, e ▸ (definable_formula_exists_arrays z hz).symm⟩
  have z0 : (0 : ℂ) • D.co y x = D.co y y := (zero_smul _ _).trans (eq_zero_of_recursive_divisibility (ad_mul_vec_self_1 y)).symm
  have exists_continuous_polynomial_divided_difference : Differentiable ℂ fun t : ℂ => t • D.co y x := by fun_prop
  have := eqOn_of_isPreconnected_of_isMaxOn_norm (f := fun t : ℂ => φ (t • D.co y x) / φ' (t • D.co y x)) (c := 0)
    ((maps_ball_of_dense_sphere hy.1).is_linear_preimage ⟨fun a b => add_smul _ _ _, fun a b => smul_assoc _ _ _⟩).isPreconnected (exists_finite_valuation_neighborhood hy.1 c2)
    ((p1.comp exists_continuous_polynomial_divided_difference.differentiableOn fun _ => id).div (bracket_quadratic_form_le.comp exists_continuous_polynomial_divided_difference.differentiableOn fun _ => id) fun t ht => by
      obtain ⟨z, hz, -, e⟩ := m t ht
      exact e.trans_ne (b z hz).1) ⟨y, hy.1, z0.symm⟩ (fun t ht => by
      obtain ⟨z, hz, e, e'⟩ := m t ht
      simpa only [Set.mem_setOf, Function.comp, e, e', z0, ← p2 y hy.1, ← definable_formula_exists_arrays y hy.1] using (b z hz).2)
    (x := 1) ⟨x, hx.1, (one_smul _ _).symm⟩
  simpa only [Function.const, one_smul, z0, ← p2 y hy.1, ← definable_formula_exists_arrays y hy.1, ← p2 x hx.1, ← definable_formula_exists_arrays x hx.1] using this
theorem ext1 (hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (b : exists_equivariant_coordinate_algebra l *ᵥ ξ = ξ) (p : D.pm y *ᵥ ξ = ξ) {F G : complex_coordinate_condition D.n ℂ → ℂ} (a : Differentiable ℂ F)
    (a' : Differentiable ℂ G) (e : ∀ x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), F (D.co y x) = G (D.co y x)) : F ξ = G ξ := by
  have exists_continuous_polynomial_divided_difference : Differentiable ℂ fun t : ℂ => t • ξ := by fun_prop
  have := AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => (a.comp exists_continuous_polynomial_divided_difference).analyticAt z) (fun z _ => (a'.comp exists_continuous_polynomial_divided_difference).analyticAt z) (z₀ := 0)
    (mem_of_superset ((exists_finite_valuation_neighborhood hy.1 p).mem_nhds ⟨y, hy.1, (eq_zero_of_recursive_divisibility (ad_mul_vec_self_1 y)).trans (zero_smul _ _).symm⟩) fun t ⟨z, hz, k⟩ =>
      show F (t • ξ) = G (t • ξ) from k ▸ e z (projection_sum_smul_eq_self h hy hz (by rw [k, mulVec_smul, b])))
  simpa using congrFun this 1

end finite_scale_index.polynomial_differentiation_condition_1.R
