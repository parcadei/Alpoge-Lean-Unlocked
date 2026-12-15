import P.AnalyticPolynomialConditionOfSpecialLi_M52653
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ExistsUniqueAlgebraicCoordinateData_M58312
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.Q
open Matrix hiding inv_zpow
open finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.K Filter
open MvPolynomial hiding funext
open multivariate_polynomial_analytic_hypothesis (Pad_200 Eqv pairing_condition_of_abs_det_le CommonFormallyEtaleHypersurfaceChart sum_sq_norm_inner_matrix_mul_vec_eq valuation_neighborhood_condition)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open analytic_on_complex_ball.P (intertwining_condition)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p d M k κ j : ℕ} {α β : transform_compatible D.n ℚ} {f : complex_coordinate_condition D.n ℝ → ℂ} {x : complex_coordinate_condition D.n ℝ}
theorem prime_ideal_of_continuity (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (sl : fib_100.SL) : prime_ideal_condition_45 := fun galois_valuation_estimate cs D C _ _ => ⟨1, one_pos, fun p _ e _ _ j => by
  generalize e.v = v
  obtain ⟨k, w⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨T, t⟩ := (cs D (p ^ j) 3 three_pos).1
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 v.hp.1.one_lt
  obtain ⟨a, h⟩ := ((eventually_all_finset T).2 fun β _ => (eventually_imp_distrib_left (p := WeightedPullbackData D D (p ^ j) β)).2 fun b =>
    eventually_all.2 fun i => (show ∀ᶠ a : ℕ in atTop, ∀ y ∈ D.X, v.ν (sq_le_sum_norm_pow_sq k β (C.θ 3 · i) y) ≤ p ^ a * sum_sq_norm_inner_matrix_mul_vec_eq C v y by
      obtain ⟨M, m, s⟩ := (sl D _ (ordered_family_iso_of_weighted_pullback b)).1 3 three_pos
      obtain ⟨c, c0, h⟩ := ((galois_valuation_estimate D C p v k (M * 3) w (by omega) (dvd_mul_left _ _)).1 1 (sq_le_sum_norm_pow_sq k β (C.θ 3 · i))).2
        (by rw [mul_one]; exact orthogonal_decomposition_of_dvd (s k _ (differential_height_coordinate w i)) (dvd_mul_right _ _))
      refine ((tendsto_pow_atTop_atTop_of_one_lt p1).eventually_ge_atTop (v.ν c)⁻¹).mono fun a q y z => le_trans ?_
        (mul_le_mul_of_nonneg_right q (coordinate_bound_pos_and_attained v z).1.le)
      rw [le_inv_mul_iff₀ (v.ν.pos c0), ← map_mul, ← pow_one (sum_sq_norm_inner_matrix_mul_vec_eq C v y)]
      exact h.2.1 y z)).exists
  have u : ∀ α, WeightedPullbackData D D (p ^ j) α → ∀ y ∈ D.X, sum_sq_norm_inner_matrix_mul_vec_eq C v (trdeg_of_independent_coordinate_polynomials α y) ≤ p ^ a * sum_sq_norm_inner_matrix_mul_vec_eq C v y * v.ν (D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) y) ^ k := fun α b y z => by
    obtain ⟨β, c, γ, g, e⟩ := t α b
    have b' : WeightedPullbackData D D (p ^ j) β := by
      have := weighted_pullback_comp (exists_intertwining_congruence_element (inv_mem g)) b
      rwa [e, ← mul_assoc, show inv_height_bound_iff_mul_mem γ⁻¹ * inv_height_bound_iff_mul_mem γ = 1 from (L.lift_mul_inv_and_inv_mul γ).2, one_mul, one_mul] at this
    obtain ⟨-, i, q⟩ := coordinate_bound_pos_and_attained (C := C) v (x := trdeg_of_independent_coordinate_polynomials α y) (b.2.1.2 y z)
    have := h β c b' i y z
    rwa [← weighted_pullback_invariant cn (differential_height_coordinate w i) g b' z, ← e, sq_le_sum_norm_pow_sq, map_div₀, map_pow, div_le_iff₀ (pow_pos (v.ν.pos (automorphy_factor_of_weighted_pullback cn b z).1) k),
      ← q] at this
  refine ⟨a + a, k, differential_height_coordinate w, fun α b y z y' z' => ?_⟩
  have mem_subfield_of_algebraic_sequence := u _ (exists_left_inverse_pullback b) (trdeg_of_independent_coordinate_polynomials α y') (b.2.1.2 y' z')
  have c := congrArg (v.ν · ^ k) ((automorphy_factor_of_weighted_pullback cn b z').2 α⁻¹)
  simp only [inv_mul_of_weighted_pullback b, transform_single_one, analytic_on_complex_ball.P.automorphy_factor_one cn z', map_one, one_pow, map_mul, mul_pow] at c
  rw [← action_iff_mul_action, inv_mul_of_weighted_pullback b, trace_one_ne_zero_of_finite_extension] at mem_subfield_of_algebraic_sequence
  have n1 := (coordinate_bound_pos_and_attained (C := C) v z).1
  have power_growth_estimate_of_le_pow := (coordinate_bound_pos_and_attained (C := C) v z').1
  refine (mul_le_mul (u α b y z) (mul_le_mul_of_nonneg_left mem_subfield_of_algebraic_sequence (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  linear_combination (-(p : ℝ) ^ (a + a) * (sum_sq_norm_inner_matrix_mul_vec_eq C v (trdeg_of_independent_coordinate_polynomials α y') * (v.ν (D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) y) ^ k * sum_sq_norm_inner_matrix_mul_vec_eq C v y))) * c⟩
end finite_scale_index.PadicLieComparison.Q
