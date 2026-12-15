import P.DifferentiableAtDetOfEntries_M58639
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M23218
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.R
open Matrix Complex finite_scale_index.L
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system derivation_to_triples stacked_period_matrix toR exists_derivation_over_algebraic_extension real_matrix_of_int PlaceSpecialization disjoint_average_norm_dist_bounds coefficient_norm_estimate nondegenerate_matrix_conditions_hold)
open SiegelGeometry.number_field_prime_condition_16 (exists_nonzero_twisted_power_sum)
open W (BoundedAlgebraicInteger bounded_complex_family ThetaLevelHypotheses bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation WronskianValuationBounds valuative_differential_condition rational_matrix_bound_2)
open analytic_on_complex_ball (sum_100 exists_bounded_integer_kernel_generators local_parameter)
open analytic_on_complex_ball.P (norm_leading_coeff_mul_le rebase_carrier local_bound_matrix_image inner_product_bound_pos_1 exists_bounded_polynomial_coefficients gram_det_reassociate coefficient_bound_of_algebraic_independence E exists_nonzero_eval_factor exists_computable_bound)
variable {D : IsHypersurfacePresentation} {g B : ℕ} {q : ℚ} {l : transform_compatible D.n ℚ} {r : Fin D.n → upper_half_plane_relation g ℚ} {τ : complex_coordinate_condition D.n ℝ → WittCoordinateLift g} {x x' y v : complex_coordinate_condition D.n ℝ} {ξ : complex_coordinate_condition D.n ℂ}
variable (h : IterateGrowthBounds D l r τ B q)
include h
omit h in
theorem polynomial_of_height_conjecture (k : zilber_pink_height_conjecture) : exists_germ_norm_sq_det_identity := fun n g q => by
  refine ⟨max (2 * q.num).toNat 1, q.den, by omega, q.den_pos, fun D l r τ B _ _ h => ?_⟩
  obtain e | ⟨y, hy⟩ := (ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)).eq_empty_or_nonempty
  · exact ⟨0, zero_mem (RationalBoxApproximation.integral_of_derivation_valuation_bounds D), by simp [e]⟩
  have e : (2 * q : ℝ) * q.den = (max (2 * q.num).toNat 1 : ℕ) := by
    have := Rat.num_pos.2 h.inv.2.2.2.2
    rw [show ((max (2 * q.num).toNat 1 : ℕ) : ℝ) = ((2 * q.num : ℤ) : ℝ) from mod_cast (by omega), mul_assoc]
    have := congrArg (Rat.cast : ℚ → ℝ) (Rat.mul_den_eq_num q)
    push_cast at this ⊢
    rw [this]
  generalize max (2 * q.num).toNat 1 = p, q.den = b at e
  obtain ⟨f, f1, f2⟩ := exists_det_difference_representation h k (disjoint_average_norm_dist_bounds (τ y))
  have com_109 := fun x hx => ((k D y hy.1).2.2.1 x hx).2.1
  refine ⟨fun x => (√(sum_100 D y ^ p / (4 ^ g * ((τ y).map im).det) ^ b) : ℝ) * f x ^ b / D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) x ^ p,
    analytic_on_complex_ball.P.differentiable_germ_div_pow ((RationalBoxApproximation.integral_of_derivation_valuation_bounds D).mul_mem ⟨_, differentiableOn_const _, fun _ _ => rfl⟩ ((RationalBoxApproximation.integral_of_derivation_valuation_bounds D).pow_mem f1 b)) (differentiable_matrix_germ _) com_109 p, fun x hx => ?_⟩
  obtain ⟨ρ, family_projection_1, -, n1, power_growth_estimate_of_le_pow⟩ := exists_period_det_norm_identity h hx hy
  have frame_residual := (exists_combined_theta_data h hy).2.det_pos
  have symmetric_shear_conjugation := exists_generic_point_of_prime hy.1
  have shifted_commutator_sandwich_eq_zero := norm_pos_iff.2 (com_109 x hx.1)
  replace power_growth_estimate_of_le_pow := congrArg (· ^ b) power_growth_estimate_of_le_pow
  replace n1 := congrArg (· ^ p) n1
  simp only [mul_pow, ← Real.rpow_mul_natCast family_projection_1.le, e, Real.rpow_natCast] at n1 power_growth_estimate_of_le_pow
  rw [norm_div, norm_mul, norm_pow, norm_pow, ← f2 x hx, norm_real, div_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), mul_pow]
  field_simp
  linear_combination (‖D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) x‖ ^ 2) ^ p * power_growth_estimate_of_le_pow - (‖(τ x - disjoint_average_norm_dist_bounds (τ y)).det‖ ^ 2) ^ b * n1
variable (k : zilber_pink_height_conjecture) {𝒥 : complex_coordinate_condition D.n ℝ → ℂ} {C : ℝ} {p b : ℕ} (a : D.DifferentiablePointGerm 𝒥) (C0 : 0 < C)
  (e : ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), ‖𝒥 y‖ ^ 2 * sum_100 D y ^ p = C * ((τ y).map im).det ^ b)
include C0 e
include k a
end finite_scale_index.polynomial_differentiation_condition_1.R
