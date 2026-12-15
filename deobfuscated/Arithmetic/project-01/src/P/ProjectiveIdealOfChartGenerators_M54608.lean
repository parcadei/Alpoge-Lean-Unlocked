import Mathlib
import P.ValuativeRankOneBounds_M62595
import P.ExistsExtremaOfBoundedZpow_M54936
import P.DerivEqSubBaseValue_M40863
import P.DetDenNeZero_M11879
import P.MinimalPolynomialOfIntegralCoordinates_M81040
import P.GaloisCoordinateIntegrality_M68300

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.Z.IntegralExtensions_1

theorem mobius_imaginary_identity (a b c d x y u v : ℝ) (twisted_real_part_cosine_bound : a * x + b = c * (u * x - v * y) + d * u)
    (has_fderiv_at_im_of_has_deriv_at : a * y = c * (u * y + v * x) + d * v) :
    v * ((c * x + d) ^ 2 + (c * y) ^ 2) = (a * d - b * c) * y := by
  linear_combination (-(c * x + d)) * has_fderiv_at_im_of_has_deriv_at + (c * y) * twisted_real_part_cosine_bound

theorem one_le_abs_nonzero_integer {c : ℝ} (h : ∃ m : ℤ, c = m) (hc : c ≠ 0) : 1 ≤ |c| := by
  obtain ⟨m, rfl⟩ := h
  have hm : m ≠ 0 := by exact_mod_cast hc
  have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast h1
  simpa [Int.cast_abs] using h2

theorem integral_modular_transform_bound (a b c d x y u v : ℝ) (ha : ∃ m : ℤ, a = m) (hb : ∃ m : ℤ, b = m)
    (hc : ∃ m : ℤ, c = m) (hd : ∃ m : ℤ, d = m) (hN : 0 < a * d - b * c)
    (hx : |x| ≤ 1 / 2) (hu : |u| ≤ 1 / 2) (hy : 4 / 5 ≤ y) (wed_100 : 4 / 5 ≤ v)
    (twisted_real_part_cosine_bound : a * x + b = c * (u * x - v * y) + d * u)
    (has_fderiv_at_im_of_has_deriv_at : a * y = c * (u * y + v * x) + d * v) :
    |a| ≤ 10 * (a * d - b * c) ^ 2 ∧ |b| ≤ 10 * (a * d - b * c) ^ 2 ∧
      |c| ≤ 10 * (a * d - b * c) ^ 2 ∧ |d| ≤ 10 * (a * d - b * c) ^ 2 := by
  have hN1 : 1 ≤ a * d - b * c := by
    obtain ⟨map_tensor_action_1, rfl⟩ := ha
    obtain ⟨combine_algebra_blocks, rfl⟩ := hb
    obtain ⟨com_124, rfl⟩ := hc
    obtain ⟨dyadic_quadratic_valuation_bound, rfl⟩ := hd
    have e : (map_tensor_action_1 : ℝ) * dyadic_quadratic_valuation_bound - combine_algebra_blocks * com_124 = ((map_tensor_action_1 * dyadic_quadratic_valuation_bound - combine_algebra_blocks * com_124 : ℤ) : ℝ) := by push_cast; ring
    rw [e] at hN ⊢
    have h0 : (0 : ℤ) < map_tensor_action_1 * dyadic_quadratic_valuation_bound - combine_algebra_blocks * com_124 := by exact_mod_cast hN
    have h1 : (1 : ℤ) ≤ map_tensor_action_1 * dyadic_quadratic_valuation_bound - combine_algebra_blocks * com_124 := h0
    exact_mod_cast h1
  have hy0 : 0 < y := by linarith
  have height_cons_one_le_sum : 0 < v := by linarith
  have K1 := mobius_imaginary_identity a b c d x y u v twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at
  have K2 := mobius_imaginary_identity d (-b) (-c) a u v x y (by linear_combination -twisted_real_part_cosine_bound) (by linear_combination -has_fderiv_at_im_of_has_deriv_at)
  generalize h_loc_22791 : a * d - b * c = N at *
  have hNN : N ≤ N ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hN1 hN.le
    rw [mul_one] at h; rw [sq]; exact h
  have analytic_field_condition_1 : y * ((a - c * u) ^ 2 + (c * v) ^ 2) = N * v := by
    have e : d * a - -b * -c = N := by rw [← h_loc_22791]; ring
    rw [← e, ← K2]; ring
  by_cases hc0 : c = 0
  · subst hc0
    have hN' : N = a * d := by rw [← h_loc_22791]; ring
    have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at hN'; linarith
    have has_matrix_derivative_at_ratio : d ≠ 0 := by intro h; rw [h, mul_zero] at hN'; linarith
    have harnack_imaginary_part := one_le_abs_nonzero_integer ha ha0
    have exists_normalized_moment_derivative := one_le_abs_nonzero_integer hd has_matrix_derivative_at_ratio
    have h_loc_15310 : |a| * |d| = N := by rw [← abs_mul, ← hN']; exact abs_of_pos hN
    have haN : |a| ≤ N := by
      have := le_mul_of_one_le_right (abs_nonneg a) exists_normalized_moment_derivative; linarith only [this, h_loc_15310]
    have h_le_4383 : |d| ≤ N := by
      have := le_mul_of_one_le_left (abs_nonneg d) harnack_imaginary_part; linarith only [this, h_loc_15310]
    have hb' : b = d * u - a * x := by linarith
    have h_le_3292 : |b| ≤ N := by
      rw [hb']
      calc |d * u - a * x| ≤ |d * u| + |a * x| := abs_sub _ _
        _ = |d| * |u| + |a| * |x| := by rw [abs_mul, abs_mul]
        _ ≤ |d| * (1 / 2) + |a| * (1 / 2) := by gcongr
        _ ≤ N := by linarith only [haN, h_le_4383]
    refine ⟨by linarith only [haN, hNN, hN1], by linarith only [h_le_3292, hNN, hN1], ?_,
      by linarith only [h_le_4383, hNN, hN1]⟩
    simp only [abs_zero]; positivity
  · have hc1 := one_le_abs_nonzero_integer hc hc0
    have nor_101 : 1 ≤ c ^ 2 := by
      rw [← sq_abs, sq]; exact one_le_mul_of_one_le_of_one_le hc1 hc1
    have hcc : |c| ≤ c ^ 2 := by
      rw [← sq_abs, sq]; exact le_mul_of_one_le_left (abs_nonneg c) hc1
    have A1 : v * c ^ 2 * y * y ≤ N * y := by
      have e : v * c ^ 2 * y * y = N * y - v * (c * x + d) ^ 2 := by rw [← K1]; ring
      have := mul_nonneg height_cons_one_le_sum.le (sq_nonneg (c * x + d))
      linarith only [e, this]
    have A2 : v * c ^ 2 * y ≤ N := le_of_mul_le_mul_right A1 hy0
    have hyv : y * v ≤ N := by
      have h := mul_le_mul_of_nonneg_left nor_101 (mul_pos hy0 height_cons_one_le_sum).le
      have e : y * v * c ^ 2 = v * c ^ 2 * y := by ring
      linarith only [h, e, A2]
    have h_le_925 : 16 / 25 ≤ y * v := by
      have h := mul_le_mul hy wed_100 (by norm_num) hy0.le
      linarith only [h]
    have h_le_1866 : c ^ 2 ≤ 2 * N := by
      have h1 := mul_le_mul_of_nonneg_left h_le_925 (sq_nonneg c)
      have e : c ^ 2 * (y * v) = v * c ^ 2 * y := by ring
      linarith
    have h_le_7275 : 0 ≤ N := by linarith
    have h_le_2894 : y ≤ 5 / 4 * N := by
      have h1 := mul_le_mul_of_nonneg_left wed_100 hy0.le
      linarith
    have h_le_8635 : v ≤ 5 / 4 * N := by
      have h1 := mul_le_mul_of_nonneg_left hy height_cons_one_le_sum.le
      linarith
    have finite_prime_condition_of_max_valuation_diff : (2 * N) ^ 2 = 4 * N ^ 2 := by ring
    have scaled_corrections_mem_valuation_subring : (c * x + d) ^ 2 ≤ (2 * N) ^ 2 := by
      have h0 : v * (c * x + d) ^ 2 ≤ N * y := by
        have e : v * (c * x + d) ^ 2 = N * y - v * (c * y) ^ 2 := by rw [← K1]; ring
        have := mul_nonneg height_cons_one_le_sum.le (sq_nonneg (c * y))
        linarith
      have h1 := mul_le_mul_of_nonneg_right wed_100 (sq_nonneg (c * x + d))
      have h2 := mul_le_mul_of_nonneg_left h_le_2894 h_le_7275
      have e : N * (5 / 4 * N) = 5 / 4 * N ^ 2 := by ring
      rw [finite_prime_condition_of_max_valuation_diff]; have := sq_nonneg N; linarith
    have BinaryPolynomial_1 : (a - c * u) ^ 2 ≤ (2 * N) ^ 2 := by
      have h0 : y * (a - c * u) ^ 2 ≤ N * v := by
        have e : y * (a - c * u) ^ 2 = N * v - y * (c * v) ^ 2 := by rw [← analytic_field_condition_1]; ring
        have := mul_nonneg hy0.le (sq_nonneg (c * v))
        linarith
      have h1 := mul_le_mul_of_nonneg_right hy (sq_nonneg (a - c * u))
      have h2 := mul_le_mul_of_nonneg_left h_le_8635 h_le_7275
      have e : N * (5 / 4 * N) = 5 / 4 * N ^ 2 := by ring
      rw [finite_prime_condition_of_max_valuation_diff]; have := sq_nonneg N; linarith
    have lie_103 : 0 ≤ 2 * N := by linarith
    have has_maximal_galois_displacement : |c * x + d| ≤ 2 * N := by
      have := sq_le_sq.mp scaled_corrections_mem_valuation_subring; rwa [abs_of_nonneg lie_103] at this
    have weighted_value_condition : |a - c * u| ≤ 2 * N := by
      have := sq_le_sq.mp BinaryPolynomial_1; rwa [abs_of_nonneg lie_103] at this
    have h_le_4383 : |d| ≤ 3 * N := by
      have e : d = (c * x + d) - c * x := by ring
      calc |d| = |(c * x + d) - c * x| := by rw [← e]
        _ ≤ |c * x + d| + |c * x| := abs_sub _ _
        _ = |c * x + d| + |c| * |x| := by rw [abs_mul]
        _ ≤ 2 * N + |c| * (1 / 2) := by gcongr
        _ ≤ 3 * N := by linarith only [hcc, h_le_1866]
    have haN : |a| ≤ 3 * N := by
      have e : a = (a - c * u) + c * u := by ring
      calc |a| = |(a - c * u) + c * u| := by rw [← e]
        _ ≤ |a - c * u| + |c * u| := abs_add_le _ _
        _ = |a - c * u| + |c| * |u| := by rw [abs_mul]
        _ ≤ 2 * N + |c| * (1 / 2) := by gcongr
        _ ≤ 3 * N := by linarith only [hcc, h_le_1866]
    have h_le_3292 : |b| ≤ 10 * N ^ 2 := by
      have e : b * c = a * d - N := by rw [← h_loc_22791]; ring
      have h1 : |b| ≤ |b| * |c| := le_mul_of_one_le_right (abs_nonneg b) hc1
      have h2 : |b| * |c| = |a * d - N| := by rw [← abs_mul, e]
      have h3 : |a * d - N| ≤ |a| * |d| + N := by
        calc |a * d - N| ≤ |a * d| + |N| := abs_sub _ _
          _ = |a| * |d| + N := by rw [abs_mul, abs_of_pos hN]
      have h4 : |a| * |d| ≤ 3 * N * (3 * N) := by
        apply mul_le_mul haN h_le_4383 (abs_nonneg _); linarith only [hN1]
      have field_condition_of_matrix_valuation : 3 * N * (3 * N) = 9 * N ^ 2 := by ring
      linarith only [h1, h2, h3, h4, field_condition_of_matrix_valuation, hNN]
    refine ⟨by linarith only [haN, hNN, hN1], h_le_3292, by linarith only [hcc, h_le_1866, hNN, hN1],
      by linarith only [h_le_4383, hNN, hN1]⟩

theorem fundamental_domain_comparison (g : Matrix (Fin 2) (Fin 2) ℝ) (z w : ℂ) (hint : ∀ r s : Fin 2, ∃ m : ℤ, g r s = m)
    (dif_105 : 0 < g.det) (hzr : |z.re| ≤ 1 / 2) (hzi : Real.sqrt 3 / 2 ≤ z.im) (hwr : |w.re| ≤ 1 / 2)
    (hwi : Real.sqrt 3 / 2 ≤ w.im)
    (heq : ((g 0 0 : ℝ) : ℂ) * z + ((g 0 1 : ℝ) : ℂ) = w * (((g 1 0 : ℝ) : ℂ) * z + ((g 1 1 : ℝ) : ℂ)))
    (r s : Fin 2) : |g r s| ≤ 10 * g.det ^ 2 := by
  have h_loc_11678 : (8 / 5 : ℝ) ≤ Real.sqrt 3 := by
    rw [show (8 / 5 : ℝ) = Real.sqrt ((8 / 5) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hy : 4 / 5 ≤ z.im := by linarith
  have wed_100 : 4 / 5 ≤ w.im := by linarith
  have twisted_real_part_cosine_bound : g 0 0 * z.re + g 0 1 = g 1 0 * (w.re * z.re - w.im * z.im) + g 1 1 * w.re := by
    have := congrArg Complex.re heq
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im] at this
    linear_combination this
  have has_fderiv_at_im_of_has_deriv_at : g 0 0 * z.im = g 1 0 * (w.re * z.im + w.im * z.re) + g 1 1 * w.im := by
    have := congrArg Complex.im heq
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im] at this
    linear_combination this
  have hdet' : g.det = g 0 0 * g 1 1 - g 0 1 * g 1 0 := Matrix.det_fin_two g
  rw [hdet'] at dif_105 ⊢
  obtain ⟨h1, h2, h3, h4⟩ := integral_modular_transform_bound (g 0 0) (g 0 1) (g 1 0) (g 1 1) z.re z.im w.re w.im
    (hint 0 0) (hint 0 1) (hint 1 0) (hint 1 1) dif_105 hzr hwr hy wed_100 twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at
  fin_cases r <;> fin_cases s
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem analytic_extension_polynomial_condition : AnalyticFieldExtensions_1.Z.multivariate_polynomial_condition_29 :=
  ⟨10, fun g z w hint dif_105 hzr hzi hwr hwi heq r s => fundamental_domain_comparison g z w hint dif_105 hzr hzi hwr hwi heq r s⟩

end AnalyticFieldExtensions_1.Z.IntegralExtensions_1

namespace AnalyticFieldExtensions_1.Z.IntegralExtensions_1

open Filter

theorem eventually_exists_finite_choice {β : Type} [Finite β] (P : ℕ → β → Prop) (h : ∀ᶠ m in hyp, ∃ b, P m b) :
    ∃ b, ∀ᶠ m in hyp, P m b := by
  have h' : ∀ᶠ m in ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
      ∃ b ∈ (Set.univ : Set β), P m b := by
    filter_upwards [h] with m hm
    obtain ⟨b, hb⟩ := hm
    exact ⟨b, Set.mem_univ _, hb⟩
  obtain ⟨b, -, hb⟩ := (Ultrafilter.eventually_exists_mem_iff (f := Filter.hyperfilter ℕ)
    (P := fun b m => P m b) Set.finite_univ).1 h'
  exact ⟨b, hb⟩

theorem modular_function_self_relation (y : ℂ) : EllipticFunctionArithmetic.complex_polynomial_relation 1 y y := by
  obtain ⟨τ, rfl⟩ := EllipticFunctionArithmetic.J.mutual_dependence_and_separation y
  exact ⟨τ, τ, by simp, rfl, rfl⟩

theorem differential_factor_eq_modular_function (τ : UpperHalfPlane) : AnalyticFieldExtensions_1.complex_differential_factor (τ : ℂ) = EllipticFunctionArithmetic.modular_function τ := by
  have h : 0 < (τ : ℂ).im := τ.im_pos
  unfold AnalyticFieldExtensions_1.complex_differential_factor
  rw [dif_pos h]

theorem complex_factor_eq_eisenstein_quotient {z : ℂ} (hz : 0 < z.im) : AnalyticFieldExtensions_1.complex_differential_factor z = EllipticFunctionArithmetic.complex_differential_factor z := by
  have e : z = ((UpperHalfPlane.mk z hz : UpperHalfPlane) : ℂ) := rfl
  rw [e, differential_factor_eq_modular_function, EllipticFunctionArithmetic.complex_restrict_upper_half_plane]

theorem exists_fundamental_domain_preimage (y : ℂ) :
    ∃ z : ℂ, 0 < z.im ∧ |z.re| ≤ 1 / 2 ∧ 1 ≤ ‖z‖ ∧ AnalyticFieldExtensions_1.complex_differential_factor z = y := by
  obtain ⟨τ, rfl⟩ := EllipticFunctionArithmetic.J.mutual_dependence_and_separation y
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd τ
  refine ⟨((γ • τ : UpperHalfPlane) : ℂ), (γ • τ).im_pos, hγ.2, ?_, ?_⟩
  · have h1 : 1 ≤ Complex.normSq ((γ • τ : UpperHalfPlane) : ℂ) := hγ.1
    have h2 := Complex.sq_norm ((γ • τ : UpperHalfPlane) : ℂ)
    by_contra hlt
    rw [not_le] at hlt
    have h3 := norm_nonneg ((γ • τ : UpperHalfPlane) : ℂ)
    nlinarith
  · rw [differential_factor_eq_modular_function]
    exact (EllipticFunctionArithmetic.J.elliptic_complex_sequence_estimate.2.1 γ τ).1

theorem sqrt_three_div_two_le_im {z : ℂ} (hz : 0 < z.im) (hr : |z.re| ≤ 1 / 2) (hn : 1 ≤ ‖z‖) :
    Real.sqrt 3 / 2 ≤ z.im := by
  have h1 : 1 ≤ z.re ^ 2 + z.im ^ 2 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg z]
  have h2 : z.re ^ 2 ≤ 1 / 4 := by
    have h := sq_abs z.re
    nlinarith [abs_nonneg z.re]
  have h3 : (3 : ℝ) ≤ (2 * z.im) ^ 2 := by nlinarith
  have h4 : Real.sqrt 3 ≤ 2 * z.im := by
    calc Real.sqrt 3 ≤ Real.sqrt ((2 * z.im) ^ 2) := Real.sqrt_le_sqrt h3
      _ = 2 * z.im := Real.sqrt_sq (by linarith)
  linarith

theorem mobius_fixed_lower_left_ne_zero (g : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ) (hz : 0 < z.im) (hp : EllipticFunctionArithmetic.J.satisfies_hypersurface_equations g)
    (hm : EllipticFunctionArithmetic.mobius_relation g z z) (h2 : 2 ≤ g.det) : g 1 0 ≠ 0 := by
  intro h0
  obtain ⟨-, heq⟩ := hm
  rw [h0] at heq
  have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im heq
  have twisted_real_part_cosine_bound := congrArg Complex.re heq
  simp only [Int.cast_zero, zero_mul, zero_add, Complex.add_im, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, Complex.add_re, Complex.mul_re] at has_fderiv_at_im_of_has_deriv_at twisted_real_part_cosine_bound
  have eventually_det_norm_controls_sum : ((g 0 0 : ℤ) : ℝ) = ((g 1 1 : ℤ) : ℝ) := by
    have h : (((g 0 0 : ℤ) : ℝ) - ((g 1 1 : ℤ) : ℝ)) * z.im = 0 := by linarith
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact absurd h hz.ne'
  have h_loc_10086 : g 0 0 = g 1 1 := by exact_mod_cast eventually_det_norm_controls_sum
  have hb : g 0 1 = 0 := by
    have h : ((g 0 1 : ℤ) : ℝ) = 0 := by rw [eventually_det_norm_controls_sum] at twisted_real_part_cosine_bound; linarith
    exact_mod_cast h
  have dif_105 : g.det = g 0 0 * g 0 0 := by rw [Matrix.det_fin_two, h0, hb, ← h_loc_10086]; ring
  have hu := hp (g 0 0) (fun i j => by
    fin_cases i <;> fin_cases j <;> simp [h0, hb, h_loc_10086])
  rcases Int.isUnit_iff.1 hu with h | h <;> rw [dif_105, h] at h2 <;> norm_num at h2

end AnalyticFieldExtensions_1.Z.IntegralExtensions_1

namespace AnalyticFieldExtensions_1.Z.IntegralExtensions_1

noncomputable section

def arithmetic_growth_condition_13 (c κ : ℝ) : Prop :=
  ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t → ∀ m : ℕ,
    (∀ (x y : ℂ) (N : ℕ), IsAlgebraic (EllipticFunctionArithmetic.C.NoetherianSetSystem t) x → IsAlgebraic (EllipticFunctionArithmetic.C.NoetherianSetSystem t) y →
        (minpoly (EllipticFunctionArithmetic.C.NoetherianSetSystem t) x).natDegree ≤ m → (minpoly (EllipticFunctionArithmetic.C.NoetherianSetSystem t) y).natDegree ≤ m →
          ¬ EllipticFunctionArithmetic.IsCM_1 x → EllipticFunctionArithmetic.complex_polynomial_relation N x y → (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ)) ∧
      ∀ x : ℂ, IsAlgebraic (EllipticFunctionArithmetic.C.NoetherianSetSystem t) x → (minpoly (EllipticFunctionArithmetic.C.NoetherianSetSystem t) x).natDegree ≤ m →
        EllipticFunctionArithmetic.IsCM_1 x → ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ EllipticFunctionArithmetic.complex_polynomial_relation N x x

theorem finite_minimal_polynomial_set (c κ : ℝ) (hb : analytic_field_bound_1 c κ) (m : ℕ) : (EllipticFunctionArithmetic.C.complex_parameter_set m).Finite := by
  obtain ⟨hκ, hc, hF⟩ := hb
  refine (Set.Finite.biUnion (Set.finite_Icc 2 ⌊c * (m : ℝ) ^ κ⌋₊)
    fun N hN => EllipticFunctionArithmetic.C.intermediate_field_polynomial_result N hN.1).subset ?_
  rintro x ⟨commute_adjoin_of_commute_pow, hq, exists_weighted_homogeneous_monic_relation⟩
  have hint : IsIntegral ℚ x := (mem_algebraicClosure_iff.1 hq).isIntegral
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {x}) :=
    IntermediateField.adjoin.finiteDimensional hint
  obtain ⟨N, hN2, h_le_6503, hrel⟩ := (hF (IntermediateField.adjoin ℚ {x}) inferInstance).2 x
    (IntermediateField.mem_adjoin_simple_self ℚ x) commute_adjoin_of_commute_pow
  rw [IntermediateField.adjoin.finrank hint] at h_le_6503
  have hle : (N : ℝ) ≤ c * (m : ℝ) ^ κ := h_le_6503.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast exists_weighted_homogeneous_monic_relation)
      (by linarith)) (by linarith))
  exact Set.mem_biUnion ⟨hN2, Nat.le_floor hle⟩ hrel

open Polynomial IntermediateField in
theorem minimal_polynomial_bound_of_growth (c κ : ℝ) (hb : analytic_field_bound_1 c κ) : arithmetic_growth_condition_13 c κ := by
  have hne_106 := EllipticFunctionArithmetic.C.elliptic_period_function_space_1
  have h_loc_8091 := EllipticFunctionArithmetic.G.intermediate_field_linear_bound
  have h_loc_9880 := EllipticFunctionArithmetic.J.polynomial_matrix_of_modular_independence
  have matrix_geometry_identity := EllipticFunctionArithmetic.C.vanishing_of_many_curve_points
  have submodule_geometry_eq := EllipticFunctionArithmetic.C.exists_small_kernel_vector
  have h_loc_20100 := EllipticFunctionArithmetic.C.elliptic_function_field_property
  obtain ⟨hκ, hc, hF⟩ := hb
  intro r t ht m
  refine ⟨?_, ?_⟩
  · intro x y N hxa hya hdx hdy h_loc_16230 orbit_height
    classical
    have hfin := finite_minimal_polynomial_set c κ ⟨hκ, hc, hF⟩ m
    let b : Polynomial ℚ := ∏ c' ∈ hfin.toFinset, minpoly ℚ c'
    have hbx : aeval x b ≠ 0 := by
      simp only [b, map_prod]
      rw [Finset.prod_ne_zero_iff]
      intro c' hc' h0
      rw [Set.Finite.mem_toFinset] at hc'
      exact h_loc_16230 (EllipticFunctionArithmetic.C.IntegralAdjunction.cm_of_minpoly_root hne_106 h_loc_8091 h_loc_9880 c' x hc'.1
        (EllipticFunctionArithmetic.C.IntegralAdjunction.integral_of_mem_algebraic_closure c' hc'.2.1) h0)
    have hN : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0
        exact absurd orbit_height (EllipticFunctionArithmetic.not_complex_relation_zero _ _)
      · exact h0
    obtain ⟨q, Ψ, hΨ⟩ := matrix_geometry_identity N hN
    have hxy := (hΨ x y).1 orbit_height
    obtain ⟨a, x', y', h_loc_9997, h_mem_663, h_mem_548, hP⟩ := submodule_geometry_eq r t ht m x y hxa hya hdx hdy b hbx
    have h_loc_19431 : EllipticFunctionArithmetic.complex_polynomial_relation N (x' : ℂ) (y' : ℂ) := by
      refine (hΨ (x' : ℂ) (y' : ℂ)).2 fun j => ?_
      have h1 := hP (EllipticFunctionArithmetic.C.IntegralAdjunction.lift_bivariate_polynomial_1 (Ψ j)) (by
        rw [EllipticFunctionArithmetic.C.IntegralAdjunction.eval_complexified_bivariate_polynomial]
        simpa using hxy j)
      rw [EllipticFunctionArithmetic.C.IntegralAdjunction.eval_complexified_bivariate_polynomial] at h1
      simpa using h1
    have h_loc_10350 : ¬ EllipticFunctionArithmetic.IsCM_1 (x' : ℂ) := by
      intro commute_adjoin_of_commute_pow
      apply h_loc_9997
      simp only [b, map_prod]
      refine Finset.prod_eq_zero (i := (x' : ℂ)) ?_ (minpoly.aeval ℚ (x' : ℂ))
      rw [Set.Finite.mem_toFinset]
      exact ⟨commute_adjoin_of_commute_pow, x'.2, h_mem_663⟩
    have hix := EllipticFunctionArithmetic.C.IntegralAdjunction.integral_of_mem_algebraic_closure (x' : ℂ) x'.2
    have h_lt_331 := EllipticFunctionArithmetic.C.IntegralAdjunction.integral_of_mem_algebraic_closure (y' : ℂ) y'.2
    have : FiniteDimensional ℚ ℚ⟮(x' : ℂ)⟯ := adjoin.finiteDimensional hix
    have : FiniteDimensional ℚ ℚ⟮(y' : ℂ)⟯ := adjoin.finiteDimensional h_lt_331
    have hfd : FiniteDimensional ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := inferInstance
    have hbound := (hF (ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) hfd).1 (x' : ℂ) (y' : ℂ) N
      ((le_sup_left : ℚ⟮(x' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (x' : ℂ)))
      ((le_sup_right : ℚ⟮(y' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (y' : ℂ))) h_loc_10350 h_loc_19431
    have hfr : Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) ≤ m * m := by
      refine (finrank_sup_le _ _).trans ?_
      rw [adjoin.finrank hix, adjoin.finrank h_lt_331]
      exact Nat.mul_le_mul h_mem_663 h_mem_548
    have hpos : 0 < Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := Module.finrank_pos
    refine hbound.trans ?_
    rw [← EllipticFunctionArithmetic.C.IntegralAdjunction.square_rpow_eq_rpow_twice]
    refine EllipticFunctionArithmetic.C.IntegralAdjunction.mul_rpow_mono hc hκ (by exact_mod_cast hpos) ?_
    have : ((Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) : ℕ) : ℝ) ≤ ((m * m : ℕ) : ℝ) :=
      by exact_mod_cast hfr
    simpa [sq] using this
  · intro x hxa hdx commute_adjoin_of_commute_pow
    obtain ⟨is_compatible_lie_extension, lie_103, hm0⟩ := (h_loc_9880 x).1 commute_adjoin_of_commute_pow
    have h_mem_2485 : x ∈ algebraicClosure ℚ ℂ := h_loc_20100 is_compatible_lie_extension lie_103 x hm0
    have hdi_100 := EllipticFunctionArithmetic.C.minpoly_condition_of_small_kernel submodule_geometry_eq r t ht m x h_mem_2485 hdx
    have hix := EllipticFunctionArithmetic.C.IntegralAdjunction.integral_of_mem_algebraic_closure x h_mem_2485
    have hfd : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hix
    obtain ⟨N, hN2, h_le_2509, hmN⟩ := (hF ℚ⟮x⟯ hfd).2 x (mem_adjoin_simple_self ℚ x) commute_adjoin_of_commute_pow
    refine ⟨N, hN2, h_le_2509.trans ?_, hmN⟩
    rw [adjoin.finrank hix]
    have exists_normalized_moment_derivative : 1 ≤ (minpoly ℚ x).natDegree := minpoly.natDegree_pos hix
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast exists_normalized_moment_derivative.trans hdi_100
    refine (EllipticFunctionArithmetic.C.IntegralAdjunction.mul_rpow_mono (M := (m : ℝ)) hc hκ (by exact_mod_cast exists_normalized_moment_derivative)
      (by exact_mod_cast hdi_100)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith))
      (by linarith)

end

end AnalyticFieldExtensions_1.Z.IntegralExtensions_1

namespace AnalyticFieldExtensions_1.Z.IntegralExtensions_1

noncomputable section

theorem exists_algebraic_generating_set (S : Finset ℂ) : ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧
    (∀ i, t i ∈ S) ∧ ∀ s ∈ S, IsAlgebraic (EllipticFunctionArithmetic.C.NoetherianSetSystem t) s := by
  obtain ⟨u, -, hu⟩ := exists_maximal_algebraicIndependent (R := ℚ) (∅ : Set ℂ) (S : Set ℂ)
    (Set.empty_subset _) (by
      unfold AlgebraicIndepOn
      exact (algebraicIndependent_empty_iff ℚ ℂ).2 (algebraMap ℚ ℂ).injective)
  have h_subset_95 : u ⊆ S := hu.prop.2
  have hui : AlgebraicIndepOn ℚ id u := hu.prop.1
  have hfin : u.Finite := (S.finite_toSet).subset h_subset_95
  obtain ⟨r, ⟨e⟩⟩ : ∃ r : ℕ, Nonempty (u ≃ Fin r) := by
    have := hfin.fintype
    exact ⟨_, ⟨Fintype.equivFin u⟩⟩
  let t : Fin r → ℂ := fun i => (e.symm i : ℂ)
  have hr : Set.range t = u := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · intro hy
      exact ⟨e ⟨y, hy⟩, by simp [t]⟩
  have hti : AlgebraicIndependent ℚ t := by
    have h1 : AlgebraicIndependent ℚ (fun i : u => (i : ℂ)) := hui
    exact h1.comp e.symm e.symm.injective
  refine ⟨r, t, hti, fun i => h_subset_95 (e.symm i).2, fun s hs => ?_⟩
  have h_loc_18107 : EllipticFunctionArithmetic.C.NoetherianSetSystem t = IntermediateField.adjoin ℚ u := by
    unfold EllipticFunctionArithmetic.C.NoetherianSetSystem
    rw [hr]
  by_cases finite_family_of_valuation_bound : s ∈ u
  · have hmem : s ∈ EllipticFunctionArithmetic.C.NoetherianSetSystem t := by
      rw [h_loc_18107]
      exact IntermediateField.subset_adjoin ℚ u finite_family_of_valuation_bound
    exact isAlgebraic_algebraMap (⟨s, hmem⟩ : EllipticFunctionArithmetic.C.NoetherianSetSystem t)
  · by_contra hna
    have trace_bound_of_entry_bounds : Transcendental (Algebra.adjoin ℚ (id '' u)) (id s) := by
      rw [Set.image_id]
      intro halg
      apply hna
      rw [h_loc_18107]
      exact (IntermediateField.isAlgebraic_adjoin_iff).2 halg
    have h_mem_1598 := hui.insert trace_bound_of_entry_bounds
    have hle := hu.2 ⟨h_mem_1598, Set.insert_subset (Finset.mem_coe.2 hs) h_subset_95⟩ (Set.subset_insert s u)
    exact finite_family_of_valuation_bound (hle (Set.mem_insert s u))

theorem algebraic_of_finite_dimensional_extension (K0 : IntermediateField ℚ ℂ) (hK0 : K0.FG) :
    ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧ ∃ e : ℕ, 1 ≤ e ∧
      ∀ (L : IntermediateField K0 ℂ), FiniteDimensional K0 L → ∀ y ∈ L,
        IsAlgebraic (EllipticFunctionArithmetic.C.NoetherianSetSystem t) y ∧
          (minpoly (EllipticFunctionArithmetic.C.NoetherianSetSystem t) y).natDegree ≤ e * Module.finrank K0 L := by
  obtain ⟨S, hS⟩ := hK0
  obtain ⟨r, t, ht, htS, halg⟩ := exists_algebraic_generating_set S
  subst hS
  refine ⟨r, t, ht, ?_⟩
  have h_monic_23 : EllipticFunctionArithmetic.C.NoetherianSetSystem t ≤ IntermediateField.adjoin ℚ (S : Set ℂ) := by
    unfold EllipticFunctionArithmetic.C.NoetherianSetSystem
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin ℚ _ (htS i)
  have h_finite_52 : FiniteDimensional (EllipticFunctionArithmetic.C.NoetherianSetSystem t) (IntermediateField.extendScalars h_monic_23) := by
    rw [IntermediateField.extendScalars_adjoin h_monic_23]
    exact IntermediateField.finiteDimensional_adjoin (fun s hs => (halg s hs).isIntegral)
  set K0 := IntermediateField.adjoin ℚ (S : Set ℂ) with h_arg_14166
  refine ⟨IntermediateField.relfinrank (EllipticFunctionArithmetic.C.NoetherianSetSystem t) K0, ?_, ?_⟩
  · rw [IntermediateField.relfinrank_eq_finrank_of_le h_monic_23]
    exact Module.finrank_pos
  intro L hL y hy
  let L' : IntermediateField ℚ ℂ := L.restrictScalars ℚ
  have hKL : K0 ≤ L' := fun k hk => L.algebraMap_mem (⟨k, hk⟩ : K0)
  have ring_hom_ext_of_surjective_mod : IntermediateField.extendScalars hKL = L := by
    ext z; exact Iff.rfl
  have h_loc_20518 : IntermediateField.relfinrank K0 L' = Module.finrank K0 L := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le hKL, ring_hom_ext_of_surjective_mod]
  have hmul := IntermediateField.relfinrank_mul_relfinrank h_monic_23 hKL
  rw [h_loc_20518] at hmul
  have local_measure_eq : EllipticFunctionArithmetic.C.NoetherianSetSystem t ≤ L' := h_monic_23.trans hKL
  set B := IntermediateField.extendScalars local_measure_eq with h_arg_4920
  have hB : Module.finrank (EllipticFunctionArithmetic.C.NoetherianSetSystem t) B =
      IntermediateField.relfinrank (EllipticFunctionArithmetic.C.NoetherianSetSystem t) K0 * Module.finrank K0 L := by
    rw [hmul, IntermediateField.relfinrank_eq_finrank_of_le local_measure_eq]
  have h_lt_1342 : 0 < IntermediateField.relfinrank (EllipticFunctionArithmetic.C.NoetherianSetSystem t) K0 := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le h_monic_23]
    exact Module.finrank_pos
  have hpos : 0 < Module.finrank (EllipticFunctionArithmetic.C.NoetherianSetSystem t) B := by
    rw [hB]; exact Nat.mul_pos h_lt_1342 Module.finrank_pos
  have h_finite_61 : FiniteDimensional (EllipticFunctionArithmetic.C.NoetherianSetSystem t) B := Module.finite_of_finrank_pos hpos
  have h_mem_824 : y ∈ B := hy
  let shifted_entries_eq_blocks : B := ⟨y, h_mem_824⟩
  have hint : IsIntegral (EllipticFunctionArithmetic.C.NoetherianSetSystem t) shifted_entries_eq_blocks := IsIntegral.of_finite _ _
  have stable_subspace_of_commuting_span : minpoly (EllipticFunctionArithmetic.C.NoetherianSetSystem t) y = minpoly (EllipticFunctionArithmetic.C.NoetherianSetSystem t) shifted_entries_eq_blocks :=
    minpoly.algebraMap_eq (algebraMap B ℂ).injective shifted_entries_eq_blocks
  refine ⟨?_, ?_⟩
  · have h2 : IsIntegral (EllipticFunctionArithmetic.C.NoetherianSetSystem t) (algebraMap B ℂ shifted_entries_eq_blocks) := hint.algebraMap
    exact h2.isAlgebraic
  · haveI : Module.Free (EllipticFunctionArithmetic.C.NoetherianSetSystem t) B := Module.Free.of_divisionRing _ _
    rw [stable_subspace_of_commuting_span, ← hB]
    exact minpoly.natDegree_le shifted_entries_eq_blocks

end

end AnalyticFieldExtensions_1.Z.IntegralExtensions_1

namespace AnalyticFieldExtensions_1.Z.IntegralExtensions_1

noncomputable section

theorem analytic_rank_invariant_under_image {K E E' : Type} [Field K] [Field E] [Field E'] [Algebra K E] [Algebra K E']
    (f : E →ₐ[K] E') (s : Set E) : AnalyticFieldExtensions_1.exi_111 K (f '' s) = AnalyticFieldExtensions_1.exi_111 K s := by
  have hinj : Function.Injective f := f.toRingHom.injective
  apply le_antisymm
  · unfold AnalyticFieldExtensions_1.exi_111
    obtain ⟨I', h_arg_9447, hI', h_arg_4267⟩ :=
      Matroid.le_eRk_iff.1 (le_refl ((AlgebraicIndependent.matroid K E').eRk (f '' s)))
    have heq : f '' (f ⁻¹' I' ∩ s) = I' := by
      apply le_antisymm
      · rintro _ ⟨x, ⟨hx, -⟩, rfl⟩; exact hx
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := h_arg_9447 hy
        exact ⟨x, ⟨hy, hx⟩, rfl⟩
    refine Matroid.le_eRk_iff.2 ⟨f ⁻¹' I' ∩ s, Set.inter_subset_right, ?_, ?_⟩
    · rw [AlgebraicIndependent.matroid_indep_iff] at hI' ⊢
      rw [← heq] at hI'
      have h1 := (algebraicIndependent_image hinj.injOn).2 hI'
      exact AlgebraicIndependent.of_comp f h1
    · rw [← h_arg_4267]
      calc (f ⁻¹' I' ∩ s).encard = (f '' (f ⁻¹' I' ∩ s)).encard := (hinj.encard_image _).symm
        _ = I'.encard := by rw [heq]
  · unfold AnalyticFieldExtensions_1.exi_111
    obtain ⟨I, hIs, hI, hIc⟩ :=
      Matroid.le_eRk_iff.1 (le_refl ((AlgebraicIndependent.matroid K E).eRk s))
    refine Matroid.le_eRk_iff.2 ⟨f '' I, Set.image_mono hIs, ?_, by rw [hinj.encard_image, hIc]⟩
    rw [AlgebraicIndependent.matroid_indep_iff] at hI ⊢
    have h1 : AlgebraicIndependent K (fun x : I => f (x : E)) := hI.map' hinj
    exact (algebraicIndependent_image hinj.injOn).1 h1

def directional_valuation_map_1 (σ : ℕ → ℂ →+* ℂ) : DirectionalValuationData ℂ →+* DirectionalValuationData ℂ where
  toFun := Filter.Germ.map' (fun f m => σ m (f m)) (by
    intro f g h
    filter_upwards [h] with m hm
    simp [hm])
  map_one' := congrArg Filter.Germ.ofFun (funext fun m => (σ m).map_one)
  map_mul' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => (σ m).map_mul (u m) (v m))
  map_zero' := congrArg Filter.Germ.ofFun (funext fun m => (σ m).map_zero)
  map_add' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => (σ m).map_add (u m) (v m))

theorem map_germ_eq_germ_of_pointwise_map (σ : ℕ → ℂ →+* ℂ) (f : ℕ → ℂ) :
    directional_valuation_map_1 σ (Filter.Germ.ofFun f : DirectionalValuationData ℂ) = Filter.Germ.ofFun (fun m => σ m (f m)) := rfl

theorem filtered_rank_invariant_under_image (K0 : IntermediateField ℚ ℂ) (σ : ℕ → ℂ →ₐ[K0] ℂ) (s : Set (DirectionalValuationData ℂ)) :
    directional_dimension K0 (directional_valuation_map_1 (fun m => (σ m).toRingHom) '' s) = directional_dimension K0 s := by
  letI : Algebra K0 (DirectionalValuationData ℂ) := (complex_constant_hom.comp (algebraMap K0 ℂ)).toAlgebra
  have hcomm : ∀ k : K0, directional_valuation_map_1 (fun m => (σ m).toRingHom) (algebraMap K0 (DirectionalValuationData ℂ) k) =
      algebraMap K0 (DirectionalValuationData ℂ) k := by
    intro k
    show directional_valuation_map_1 (fun m => (σ m).toRingHom) (Filter.Germ.ofFun (fun _ => algebraMap K0 ℂ k)) =
      Filter.Germ.ofFun (fun _ => algebraMap K0 ℂ k)
    rw [map_germ_eq_germ_of_pointwise_map]
    exact congrArg Filter.Germ.ofFun (funext fun m => (σ m).commutes k)
  let Ψ : DirectionalValuationData ℂ →ₐ[K0] DirectionalValuationData ℂ := { directional_valuation_map_1 (fun m => (σ m).toRingHom) with commutes' := hcomm }
  exact analytic_rank_invariant_under_image Ψ s

theorem map_coordinate_sequence_range {n : ℕ} (K0 : IntermediateField ℚ ℂ) (σ : ℕ → ℂ →ₐ[K0] ℂ)
    (x : ℕ → Fin n → ℂ) :
    Set.range (coordinate_sequences (fun m i => σ m (x m i))) =
      directional_valuation_map_1 (fun m => (σ m).toRingHom) '' Set.range (coordinate_sequences x) := by
  rw [← Set.range_comp]
  rfl

theorem coordinate_rank_invariant_under_embeddings {n : ℕ} (K0 : IntermediateField ℚ ℂ) (σ : ℕ → ℂ →ₐ[K0] ℂ)
    (x : ℕ → Fin n → ℂ) :
    directional_dimension K0 (Set.range (coordinate_sequences (fun m i => σ m (x m i)))) = directional_dimension K0 (Set.range (coordinate_sequences x)) := by
  rw [map_coordinate_sequence_range, filtered_rank_invariant_under_image]

end

end AnalyticFieldExtensions_1.Z.IntegralExtensions_1

namespace AnalyticFieldExtensions_1.Z.IntegralExtensions_1

noncomputable section

theorem exists_bounded_rank_data {n : ℕ} (y : Fin n → ℂ) (r : ℕ) (h : complex_tuple_rank_condition y r) :
    ∃ p : Finset (Fin n) × Finset (Fin n) × (Fin n → Fin n),
      p.1.card ≤ r ∧ ValuativeRankOneBounds p.1 p.2.1 p.2.2 y := by
  classical
  unfold complex_tuple_rank_condition AnalyticFieldExtensions_1.complex_dimension_condition at h
  obtain ⟨T, hT, hi⟩ := h
  let FilteredCoefficientConditions : Finset (Fin n) := Finset.univ.filter (fun i => EllipticFunctionArithmetic.IsCM_1 (y i))
  have mem_of_coeff_mem : ∀ i, i ∈ FilteredCoefficientConditions ↔ EllipticFunctionArithmetic.IsCM_1 (y i) := fun i => by simp [FilteredCoefficientConditions]
  have hex : ∀ i, ∃ j, ((i ∈ FilteredCoefficientConditions ∨ i ∈ T) → j = i) ∧
      (i ∉ FilteredCoefficientConditions → j ∈ T ∧ j ∉ FilteredCoefficientConditions ∧ ∃ N : ℕ, EllipticFunctionArithmetic.complex_polynomial_relation N (y j) (y i)) := by
    intro i
    by_cases hc : i ∈ FilteredCoefficientConditions
    · exact ⟨i, fun _ => rfl, fun h => absurd hc h⟩
    by_cases h_mem_2404 : i ∈ T
    · exact ⟨i, fun _ => rfl, fun _ => ⟨h_mem_2404, hc, 1, modular_function_self_relation _⟩⟩
    rcases hi i with ⟨c, commute_adjoin_of_commute_pow, h_le_1258⟩ | ⟨j, hj, N, hN⟩
    · exact absurd ((mem_of_coeff_mem i).2 (by rw [h_le_1258 y (Set.mem_singleton y)]; exact commute_adjoin_of_commute_pow)) hc
    · refine ⟨j, fun h => ?_, fun _ => ⟨hj, fun hjc => hc ((mem_of_coeff_mem i).2 ?_), N,
        hN y (Set.mem_singleton y)⟩⟩
      · rcases h with h | h
        · exact absurd h hc
        · exact absurd h h_mem_2404
      · exact (EllipticFunctionArithmetic.J.polynomial_matrix_result N _ _ (hN y (Set.mem_singleton y))).1 ((mem_of_coeff_mem j).1 hjc)
  choose a ha using hex
  exact ⟨⟨T, FilteredCoefficientConditions, a⟩, hT, mem_of_coeff_mem, fun i hi => (ha i).1 (Or.inl hi), fun i hi => (ha i).1 (Or.inr hi),
    fun i hi => (ha i).2 hi⟩

theorem filtered_coefficients_reflect_membership {n : ℕ} {T FilteredCoefficientConditions : Finset (Fin n)} {a : Fin n → Fin n} {y : Fin n → ℂ}
    (h : ValuativeRankOneBounds T FilteredCoefficientConditions a y) : (∀ i, a (a i) = a i) ∧ (∀ i, a i ∈ FilteredCoefficientConditions → i ∈ FilteredCoefficientConditions) := by
  obtain ⟨-, mem_of_coeff_mem, hT, hoff⟩ := h
  refine ⟨fun i => ?_, fun i hai => ?_⟩
  · by_cases hi : i ∈ FilteredCoefficientConditions
    · rw [mem_of_coeff_mem i hi, mem_of_coeff_mem i hi]
    · exact hT _ (hoff i hi).1
  · by_contra hi
    exact (hoff i hi).2.1 hai

theorem rank_one_bounds_map {n : ℕ} {T FilteredCoefficientConditions : Finset (Fin n)} {a : Fin n → Fin n} {y : Fin n → ℂ}
    (σ : ℂ →+* ℂ) (h : ValuativeRankOneBounds T FilteredCoefficientConditions a y) : ValuativeRankOneBounds T FilteredCoefficientConditions a (fun i => σ (y i)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun i => (h1 i).trans ((AnalyticFieldExtensions_1.Z.IntermediateFieldPolynomials_2.analytic_field_extension_bound_1 σ).2 (y i)).symm, h2, h3, fun i hi => ?_⟩
  obtain ⟨ha, hac, N, hN⟩ := h4 i hi
  exact ⟨ha, hac, N, ((AnalyticFieldExtensions_1.Z.IntermediateFieldPolynomials_2.analytic_field_extension_bound_1 σ).1 N _ _).2 hN⟩

def eventual_vanishing_ideal {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) :
    Ideal (MvPolynomial (Fin n) K0) where
  carrier := eventual_vanishing_ideal_set K0 x
  add_mem' := fun {F G} hF hG => by
    have hF' : ∀ᶠ m in hyp, MvPolynomial.aeval (x m) F = 0 := hF
    have hG' : ∀ᶠ m in hyp, MvPolynomial.aeval (x m) G = 0 := hG
    show ∀ᶠ m in hyp, MvPolynomial.aeval (x m) (F + G) = 0
    filter_upwards [hF', hG'] with m h1 h2
    rw [map_add, h1, h2, add_zero]
  zero_mem' := Filter.Eventually.of_forall fun m => map_zero _
  smul_mem' := fun c {F} hF => by
    have hF' : ∀ᶠ m in hyp, MvPolynomial.aeval (x m) F = 0 := hF
    show ∀ᶠ m in hyp, MvPolynomial.aeval (x m) (c * F) = 0
    filter_upwards [hF'] with m h
    rw [map_mul, h, mul_zero]

theorem projective_ideal_of_chart_generators {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) :
    ∃ IndependentResidueFamily : Finset (MvPolynomial (Fin n) K0),
      ∀ F, F ∈ eventual_vanishing_ideal_set K0 x ↔ F ∈ Ideal.span (IndependentResidueFamily : Set (MvPolynomial (Fin n) K0)) := by
  obtain ⟨IndependentResidueFamily, h_le_3485⟩ := IsNoetherian.noetherian (eventual_vanishing_ideal K0 x)
  refine ⟨IndependentResidueFamily, fun F => ?_⟩
  rw [show Ideal.span (IndependentResidueFamily : Set (MvPolynomial (Fin n) K0)) = eventual_vanishing_ideal K0 x from h_le_3485]
  exact Iff.rfl

theorem complexified_polynomial_relation {n : ℕ} {K0 : IntermediateField ℚ ℂ}
    (IndependentResidueFamily : Finset (MvPolynomial (Fin n) K0)) (y : Fin n → ℂ)
    (h : ∀ F ∈ IndependentResidueFamily, MvPolynomial.aeval y F = 0) : y ∈ AnalyticFieldExtensions_1.complex_polynomial_locus (complexify_polynomials IndependentResidueFamily) := by
  intro F hF
  unfold complexify_polynomials at hF
  obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hF
  rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
  exact h G hG

theorem aeval_alg_hom {n : ℕ} {K0 : IntermediateField ℚ ℂ} (σ : ℂ →ₐ[K0] ℂ) (y : Fin n → ℂ)
    (F : MvPolynomial (Fin n) K0) :
    MvPolynomial.aeval (fun i => σ (y i)) F = σ (MvPolynomial.aeval y F) :=
  (MvPolynomial.comp_aeval_apply y σ F).symm

theorem eventually_mul_sqrt_lt_self (A : ℝ) : ∃ D : ℝ, ∀ d : ℝ, D < d → A * Real.sqrt d < d := by
  refine ⟨A ^ 2 + 1, fun d hd => ?_⟩
  have has_matrix_derivative_at_ratio : 0 < d := by nlinarith [sq_nonneg A]
  have hs : |A| < Real.sqrt d := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg A) (by linarith)
  have hs0 : 0 < Real.sqrt d := Real.sqrt_pos.2 has_matrix_derivative_at_ratio
  calc A * Real.sqrt d ≤ |A| * Real.sqrt d := mul_le_mul_of_nonneg_right (le_abs_self A) hs0.le
    _ < Real.sqrt d * Real.sqrt d := mul_lt_mul_of_pos_right hs hs0
    _ = d := Real.mul_self_sqrt has_matrix_derivative_at_ratio.le

theorem growth_power_eq_const_mul_sqrt (c κ e d : ℝ) (_hc : 0 ≤ c) (hκ : 0 < κ) (he : 0 ≤ e) (hd : 0 ≤ d) :
    (10 * (c * (e * d) ^ (2 * κ)) ^ 2) ^ (1 / (8 * κ)) =
      ((10 * c ^ 2) ^ (1 / (8 * κ)) * Real.sqrt e) * Real.sqrt d := by
  have hM : 0 ≤ e * d := mul_nonneg he hd
  have h1 : (c * (e * d) ^ (2 * κ)) ^ 2 = c ^ 2 * (e * d) ^ (4 * κ) := by
    rw [mul_pow, ← Real.rpow_natCast ((e * d) ^ (2 * κ)) 2, ← Real.rpow_mul hM,
      show (2 * κ * ((2 : ℕ) : ℝ)) = 4 * κ by push_cast; ring]
  rw [h1, ← mul_assoc, Real.mul_rpow (by positivity) (Real.rpow_nonneg hM _), ← Real.rpow_mul hM,
    show 4 * κ * (1 / (8 * κ)) = 1 / 2 by field_simp; ring, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul he]
  ring

theorem exists_threshold_of_power_growth {c κ e : ℝ} (hc : 1 ≤ c) (hκ : 0 < κ) (he : 1 ≤ e) (D : ℝ) :
    ∃ B : ℕ, ∀ d : ℝ, 0 ≤ d → (B : ℝ) < c * (e * d) ^ (2 * κ) → D < d := by
  refine ⟨⌈c * (e * max D 0) ^ (2 * κ)⌉₊, fun d hd h => ?_⟩
  have h1 : c * (e * max D 0) ^ (2 * κ) < c * (e * d) ^ (2 * κ) := lt_of_le_of_lt (Nat.le_ceil _) h
  have h2 : (e * max D 0) ^ (2 * κ) < (e * d) ^ (2 * κ) := lt_of_mul_lt_mul_left h1 (by linarith)
  have h3 : e * max D 0 < e * d :=
    (Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by linarith)).1 h2
  have h4 : max D 0 < d := lt_of_mul_lt_mul_left h3 (by linarith)
  exact lt_of_le_of_lt (le_max_left _ _) h4

end

end AnalyticFieldExtensions_1.Z.IntegralExtensions_1

namespace AnalyticFieldExtensions_1.Z.IntegralExtensions_1

noncomputable section

theorem uniform_coordinate_approximation_bound {n : ℕ} (K0 : IntermediateField ℚ ℂ) (IndependentResidueFamily : Finset (MvPolynomial (Fin n) K0))
    (T FilteredCoefficientConditions : Finset (Fin n)) (a : Fin n → Fin n) (ε h_arg_986 : ℝ)
    (h_arg_3 : ∀ T' : ℝ, 1 ≤ T' → ∀ (N : Fin n → ℕ) (Adj_101 : Finset (Fin n → ℂ)),
      (∀ z ∈ Adj_101, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T') ∧
          (∀ i, (g i).det = N i) ∧ AnalyticFieldExtensions_1.mobius_family_condition (complexify_polynomials IndependentResidueFamily) a FilteredCoefficientConditions g z) →
      h_arg_986 * T' ^ ε < (Adj_101.card : ℝ) →
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          matrix_orbit_condition (complexify_polynomials IndependentResidueFamily) a FilteredCoefficientConditions g z ∧ z 0 ∈ Adj_101)
    (frame_residual : Fin n → ℂ) (hfd : FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range frame_residual)))
    (h_loc_20222 : ValuativeRankOneBounds T FilteredCoefficientConditions a frame_residual) (h_le_3485 : ∀ F ∈ IndependentResidueFamily, MvPolynomial.aeval frame_residual F = 0)
    (padic_matrix_condition : Fin n → ℕ) (X : ℝ) (hX : 1 ≤ X)
    (hrel : ∀ i, EllipticFunctionArithmetic.complex_polynomial_relation (padic_matrix_condition i) (frame_residual (a i)) (frame_residual i)) (h_loc_5255 : ∀ i ∈ FilteredCoefficientConditions, 2 ≤ padic_matrix_condition i)
    (hNX : ∀ i, (padic_matrix_condition i : ℝ) ≤ X)
    (hineq : h_arg_986 * (10 * X ^ 2) ^ ε <
      (Module.finrank K0 (IntermediateField.adjoin K0 (Set.range frame_residual)) : ℝ)) :
    ∃ y : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y = fun i => σ (frame_residual i)) ∧
      ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
        matrix_orbit_condition (complexify_polynomials IndependentResidueFamily) a FilteredCoefficientConditions g z ∧ AnalyticFieldExtensions_1.complex_coordinate_transform_1 (z 0) = y := by
  classical
  set L := IntermediateField.adjoin K0 (Set.range frame_residual) with h_loc_21268
  have h_mem_2201 : ∀ i, frame_residual i ∈ L := fun i => IntermediateField.subset_adjoin K0 _ ⟨i, rfl⟩
  let flatten_coordinates : (L →ₐ[K0] ℂ) → Fin n → ℂ := fun ι i => ι ⟨frame_residual i, h_mem_2201 i⟩
  have ring_hom_ext_of_surjective_mod : ∀ ι : L →ₐ[K0] ℂ, ∃ σ : ℂ →ₐ[K0] ℂ, flatten_coordinates ι = fun i => σ (frame_residual i) := by
    intro ι
    have : Algebra.IsAlgebraic K0 L := Algebra.IsAlgebraic.of_finite K0 L
    obtain ⟨σ, hσ⟩ := EllipticFunctionArithmetic.C.elliptic_period_function_space_1.1 K0 L (L.val) ι
    exact ⟨σ, funext fun i => (congrArg (fun f : L →ₐ[K0] ℂ => f ⟨frame_residual i, h_mem_2201 i⟩) hσ).symm⟩
  have hlift := fun (w : ℂ) => exists_fundamental_domain_preimage w
  choose homogeneous_frobenius_lift h_arg_10822 h_arg_14287 h_arg_7333 h_arg_6633 using hlift
  let shifted_cyclic_ratio : (Fin n → ℂ) → (Fin n → ℂ) := fun y i => homogeneous_frobenius_lift (y i)
  have h_loc_6635 : ∀ y, AnalyticFieldExtensions_1.complex_coordinate_transform_1 (shifted_cyclic_ratio y) = y := fun y => funext fun i => h_arg_6633 (y i)
  let Adj_101 : Finset (Fin n → ℂ) := Finset.univ.image (fun ι => shifted_cyclic_ratio (flatten_coordinates ι))
  have hinj : Function.Injective (fun ι : L →ₐ[K0] ℂ => shifted_cyclic_ratio (flatten_coordinates ι)) := by
    intro ι ι' h
    have h1 : flatten_coordinates ι = flatten_coordinates ι' := by
      have h2 := congrArg AnalyticFieldExtensions_1.complex_coordinate_transform_1 h
      simp only [h_loc_6635] at h2
      exact h2
    refine IntermediateField.algHom_ext_of_eq_adjoin (↥K0) h_loc_21268 ?_
    rintro _ ⟨i, rfl⟩
    exact congrFun h1 i
  have hcard : (Adj_101.card : ℝ) = Module.finrank K0 L := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, AlgHom.card]
  have h_exists_91 : ∀ z ∈ Adj_101, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ 10 * X ^ 2) ∧
        (∀ i, (g i).det = padic_matrix_condition i) ∧ AnalyticFieldExtensions_1.mobius_family_condition (complexify_polynomials IndependentResidueFamily) a FilteredCoefficientConditions g z := by
    intro z hz
    obtain ⟨ι, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨σ, hσ⟩ := ring_hom_ext_of_surjective_mod ι
    have h_loc_13962 : ∀ i, EllipticFunctionArithmetic.complex_polynomial_relation (padic_matrix_condition i) (flatten_coordinates ι (a i)) (flatten_coordinates ι i) := by
      intro i
      rw [hσ]
      exact ((AnalyticFieldExtensions_1.Z.IntermediateFieldPolynomials_2.analytic_field_extension_bound_1 σ.toRingHom).1 _ _ _).2 (hrel i)
    have hg : ∀ i, ∃ g : Matrix (Fin 2) (Fin 2) ℤ, EllipticFunctionArithmetic.J.satisfies_hypersurface_equations g ∧ g.det = (padic_matrix_condition i : ℤ) ∧
        EllipticFunctionArithmetic.mobius_relation g (shifted_cyclic_ratio (flatten_coordinates ι) (a i)) (shifted_cyclic_ratio (flatten_coordinates ι) i) := by
      intro i
      have h1 : EllipticFunctionArithmetic.complex_polynomial_relation (padic_matrix_condition i) (EllipticFunctionArithmetic.complex_differential_factor (shifted_cyclic_ratio (flatten_coordinates ι) (a i))) (EllipticFunctionArithmetic.complex_differential_factor (shifted_cyclic_ratio (flatten_coordinates ι) i)) := by
        rw [← complex_factor_eq_eisenstein_quotient (h_arg_10822 _), ← complex_factor_eq_eisenstein_quotient (h_arg_10822 _)]
        show EllipticFunctionArithmetic.complex_polynomial_relation (padic_matrix_condition i) (AnalyticFieldExtensions_1.complex_differential_factor (homogeneous_frobenius_lift (flatten_coordinates ι (a i)))) (AnalyticFieldExtensions_1.complex_differential_factor (homogeneous_frobenius_lift (flatten_coordinates ι i)))
        rw [h_arg_6633, h_arg_6633]
        exact h_loc_13962 i
      exact EllipticFunctionArithmetic.J.residue_linear_independence_criterion (padic_matrix_condition i) _ _ (h_arg_10822 _) (h_arg_10822 _) h1
    choose h_loc_384 h_loc_5630 h_mem_12 h_le_8841 using hg
    have h_loc_7508 : ∀ i, ((h_loc_384 i).map (Int.cast : ℤ → ℝ)).det = (padic_matrix_condition i : ℝ) := by
      intro i
      have h := h_mem_12 i
      rw [Matrix.det_fin_two] at h ⊢
      simp only [Matrix.map_apply]
      have h' : (((h_loc_384 i 0 0 * h_loc_384 i 1 1 - h_loc_384 i 0 1 * h_loc_384 i 1 0 : ℤ)) : ℝ) = ((padic_matrix_condition i : ℤ) : ℝ) := by
        rw [h]
      push_cast at h'
      exact h'
    have heqR : ∀ i, ((((h_loc_384 i).map (Int.cast : ℤ → ℝ)) 0 0 : ℝ) : ℂ) * shifted_cyclic_ratio (flatten_coordinates ι) (a i) +
        ((((h_loc_384 i).map (Int.cast : ℤ → ℝ)) 0 1 : ℝ) : ℂ) =
        shifted_cyclic_ratio (flatten_coordinates ι) i * (((((h_loc_384 i).map (Int.cast : ℤ → ℝ)) 1 0 : ℝ) : ℂ) * shifted_cyclic_ratio (flatten_coordinates ι) (a i) +
          ((((h_loc_384 i).map (Int.cast : ℤ → ℝ)) 1 1 : ℝ) : ℂ)) := by
      intro i
      have h := (h_le_8841 i).2
      simp only [Matrix.map_apply, Complex.ofReal_intCast]
      exact h
    refine ⟨fun i => (h_loc_384 i).map (Int.cast : ℤ → ℝ), fun i r s => ⟨⟨h_loc_384 i r s, rfl⟩, ?_⟩,
      h_loc_7508, ?_, fun i => ⟨h_arg_14287 _, h_arg_7333 _, h_arg_10822 _, ?_, heqR i, fun hi => ⟨h_loc_20222.2.1 i hi, ?_⟩⟩⟩
    · have hb := fundamental_domain_comparison ((h_loc_384 i).map (Int.cast : ℤ → ℝ)) (shifted_cyclic_ratio (flatten_coordinates ι) (a i)) (shifted_cyclic_ratio (flatten_coordinates ι) i)
        (fun r s => ⟨h_loc_384 i r s, rfl⟩) (by rw [h_loc_7508]; exact_mod_cast (by
          have := (h_le_8841 i).1; rw [h_mem_12 i] at this; exact_mod_cast this))
        (h_arg_14287 _) (sqrt_three_div_two_le_im (h_arg_10822 _) (h_arg_14287 _) (h_arg_7333 _)) (h_arg_14287 _)
        (sqrt_three_div_two_le_im (h_arg_10822 _) (h_arg_14287 _) (h_arg_7333 _)) (heqR i) r s
      rw [h_loc_7508] at hb
      have lie_103 : (0 : ℝ) ≤ padic_matrix_condition i := Nat.cast_nonneg _
      have hsq : (padic_matrix_condition i : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ lie_103 (hNX i) 2
      linarith
    · exact complexified_polynomial_relation IndependentResidueFamily _ (by
        rw [h_loc_6635, hσ]
        intro F hF
        rw [aeval_alg_hom, h_le_3485 F hF, map_zero])
    · rw [h_loc_7508]
      have := (h_le_8841 i).1
      rw [h_mem_12 i] at this
      exact_mod_cast this
    · have hai := h_loc_20222.2.1 i hi
      have hM := h_le_8841 i
      rw [hai] at hM
      have h2 : (2 : ℤ) ≤ (h_loc_384 i).det := by rw [h_mem_12 i]; exact_mod_cast h_loc_5255 i hi
      have := mobius_fixed_lower_left_ne_zero (h_loc_384 i) (shifted_cyclic_ratio (flatten_coordinates ι) i) (h_arg_10822 _) (h_loc_5630 i) hM h2
      simp only [Matrix.map_apply]
      exact_mod_cast this
  have pol_110 : (1 : ℝ) ≤ 10 * X ^ 2 := by nlinarith
  have hlt : h_arg_986 * (10 * X ^ 2) ^ ε < (Adj_101.card : ℝ) := by rw [hcard]; exact hineq
  obtain ⟨g, z, h_exists_154, h_loc_8439⟩ := h_arg_3 _ pol_110 padic_matrix_condition Adj_101 h_exists_91 hlt
  obtain ⟨ι, -, hι⟩ := Finset.mem_image.1 h_loc_8439
  obtain ⟨σ, hσ⟩ := ring_hom_ext_of_surjective_mod ι
  refine ⟨flatten_coordinates ι, ⟨σ, hσ⟩, g, z, h_exists_154, ?_⟩
  rw [← hι, h_loc_6635]

end

end AnalyticFieldExtensions_1.Z.IntegralExtensions_1

namespace AnalyticFieldExtensions_1.Z.IntegralExtensions_1

noncomputable section

theorem analytic_extension_polynomial_condition_1 : AnalyticFieldExtensions_1.Z.analytic_field_condition_1 := by
  intro c κ hb h_loc_19122 n K0 hK0 x r hrn h_loc_9143 halg
  classical
  have hκ : 1 ≤ κ := hb.1
  have hc : 1 ≤ c := hb.2.1
  have hL := minimal_polynomial_bound_of_growth c κ hb
  obtain ⟨definable_coordinate_bounds, t, ht, e, he1, exists_weighted_homogeneous_monic_relation⟩ := algebraic_of_finite_dimensional_extension K0 hK0
  obtain ⟨IndependentResidueFamily, h_le_3485⟩ := projective_ideal_of_chart_generators K0 x
  have h_mem_1931 : ∀ᶠ m in hyp, ∀ F ∈ IndependentResidueFamily, MvPolynomial.aeval (x m) F = 0 :=
    (Filter.eventually_all_finset IndependentResidueFamily).2 fun F hF => (h_le_3485 F).2 (Ideal.subset_span hF)
  have h_ne_zero_710 : ∀ᶠ m in hyp, ∃ p : Finset (Fin n) × Finset (Fin n) × (Fin n → Fin n),
      p.1.card ≤ r ∧ ValuativeRankOneBounds p.1 p.2.1 p.2.2 (x m) := by
    filter_upwards [h_loc_9143.1] with m hm
    exact exists_bounded_rank_data (x m) r hm.1
  obtain ⟨⟨T, FilteredCoefficientConditions, a⟩, h_arg_2867⟩ := eventually_exists_finite_choice _ h_ne_zero_710
  obtain ⟨m0, hm0⟩ := h_arg_2867.exists
  have h_loc_8922 : T.card ≤ r := hm0.1
  obtain ⟨idempotent_1, h_arg_11213⟩ := filtered_coefficients_reflect_membership hm0.2
  let mollify_support_and_fderiv : ℕ → ℕ := fun m => Module.finrank K0 (IntermediateField.adjoin K0 (Set.range (x m)))
  let entrywise_intertwining_condition : ℕ → ℕ := fun m => e * mollify_support_and_fderiv m
  have h_loc_3162 : ∀ᶠ m in hyp,
      FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range (x m))) := by
    filter_upwards [halg] with m hm
    refine IntermediateField.finiteDimensional_adjoin (fun y hy => ?_)
    obtain ⟨i, rfl⟩ := hy
    exact (hm i).isIntegral
  have h_loc_388 : ∀ᶠ m in hyp, ∀ i, ∃ N : ℕ, EllipticFunctionArithmetic.complex_polynomial_relation N (x m (a i)) (x m i) ∧
      (i ∈ FilteredCoefficientConditions → 2 ≤ N) ∧ (N : ℝ) ≤ c * (entrywise_intertwining_condition m : ℝ) ^ (2 * κ) := by
    filter_upwards [h_loc_3162, h_arg_2867] with m hfd h_loc_20222
    obtain ⟨-, h_arg_2903, h_arg_4698, -, hoff⟩ := h_loc_20222
    intro i
    have hd := fun j => exists_weighted_homogeneous_monic_relation _ hfd (x m j) (IntermediateField.subset_adjoin K0 _ ⟨j, rfl⟩)
    by_cases hi : i ∈ FilteredCoefficientConditions
    · have hai : a i = i := h_arg_4698 i hi
      obtain ⟨N, hN2, h_le_2509, h_loc_4948⟩ :=
        (hL definable_coordinate_bounds t ht (entrywise_intertwining_condition m)).2 (x m i) (hd i).1 (hd i).2 ((h_arg_2903 i).1 hi)
      exact ⟨N, by rw [hai]; exact h_loc_4948, fun _ => hN2, h_le_2509⟩
    · obtain ⟨-, hac, N, hN⟩ := hoff i hi
      have h_loc_16230 : ¬ EllipticFunctionArithmetic.IsCM_1 (x m (a i)) := fun h => hac ((h_arg_2903 (a i)).2 h)
      exact ⟨N, hN, fun h => absurd h hi,
        (hL definable_coordinate_bounds t ht (entrywise_intertwining_condition m)).1 _ _ N (hd (a i)).1 (hd i).1 (hd (a i)).2 (hd i).2 h_loc_16230 hN⟩
  obtain ⟨i0, -, mul_vec_mem_kernel⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)), i ∉ T :=
    Finset.exists_mem_notMem_of_card_lt_card (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have h_loc_9306 : ∀ B : ℕ, ∀ᶠ m in hyp, (B : ℝ) < c * (entrywise_intertwining_condition m : ℝ) ^ (2 * κ) := by
    intro B
    by_contra hB
    have hB' : ∀ᶠ m in hyp, c * (entrywise_intertwining_condition m : ℝ) ^ (2 * κ) ≤ B := by
      have h1 := (Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ)).2 hB
      filter_upwards [h1] with m hm
      exact not_lt.1 hm
    have hfix : ∀ᶠ m in hyp, ∃ N : Fin (B + 1),
        EllipticFunctionArithmetic.complex_polynomial_relation (N : ℕ) (x m (a i0)) (x m i0) ∧ (i0 ∈ FilteredCoefficientConditions → 2 ≤ (N : ℕ)) := by
      filter_upwards [h_loc_388, hB'] with m hN hb'
      obtain ⟨N, h1, h2, h3⟩ := hN i0
      have h4 : (N : ℝ) ≤ B := h3.trans hb'
      have h5 : N ≤ B := by exact_mod_cast h4
      exact ⟨⟨N, by omega⟩, h1, h2⟩
    obtain ⟨N, hN⟩ := eventually_exists_finite_choice _ hfix
    have h_mem_2233 : a i0 ≠ i0 ∨ 2 ≤ (N : ℕ) := by
      by_cases hi : i0 ∈ FilteredCoefficientConditions
      · obtain ⟨m1, hm1⟩ := hN.exists
        exact Or.inr (hm1.2 hi)
      · left
        intro h
        have h1 : a i0 ∈ T := (hm0.2.2.2.2 i0 hi).1
        rw [h] at h1
        exact mul_vec_mem_kernel h1
    have hno := h_loc_9143.2 (N : ℕ) (a i0) i0 h_mem_2233
    obtain ⟨m1, hm1, par_101⟩ := (hN.and hno).exists
    exact par_101 hm1.1
  have h_loc_8506 : 0 < κ := by linarith
  obtain ⟨h_arg_986, h_arg_11104⟩ := h_loc_19122 n (complexify_polynomials IndependentResidueFamily) a FilteredCoefficientConditions idempotent_1 h_arg_11213 (1 / (8 * κ)) (by positivity)
  obtain ⟨D, hD⟩ := eventually_mul_sqrt_lt_self (h_arg_986 * ((10 * c ^ 2) ^ (1 / (8 * κ)) * Real.sqrt e))
  obtain ⟨B, hB⟩ := exists_threshold_of_power_growth hc h_loc_8506 (show (1 : ℝ) ≤ e by exact_mod_cast he1) D
  have h_loc_2403 : ∀ᶠ m in hyp,
      h_arg_986 * (10 * (c * (entrywise_intertwining_condition m : ℝ) ^ (2 * κ)) ^ 2) ^ (1 / (8 * κ)) < (mollify_support_and_fderiv m : ℝ) := by
    filter_upwards [h_loc_9306 B] with m hm
    have h_monic_27 : (entrywise_intertwining_condition m : ℝ) = (e : ℝ) * (mollify_support_and_fderiv m : ℝ) := by
      show ((e * mollify_support_and_fderiv m : ℕ) : ℝ) = _
      push_cast
      ring
    rw [h_monic_27] at hm ⊢
    have h_le_2598 := hB (mollify_support_and_fderiv m) (Nat.cast_nonneg _) hm
    rw [growth_power_eq_const_mul_sqrt c κ e (mollify_support_and_fderiv m) (by linarith) h_loc_8506 (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← mul_assoc]
    exact hD _ h_le_2598
  have hP : ∀ᶠ m in hyp, ∃ y : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y = fun i => σ (x m i)) ∧
      ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
        matrix_orbit_condition (complexify_polynomials IndependentResidueFamily) a FilteredCoefficientConditions g z ∧ AnalyticFieldExtensions_1.complex_coordinate_transform_1 (z 0) = y := by
    filter_upwards [h_loc_3162, h_arg_2867, h_mem_1931, h_loc_388, h_loc_2403] with m hfd h_loc_20222 hgs hN combine_arithmetic_bounds
    choose padic_matrix_condition h_arg_11739 h_arg_13194 h_arg_7011 using hN
    have hX : (1 : ℝ) ≤ c * (entrywise_intertwining_condition m : ℝ) ^ (2 * κ) := by
      have exists_normalized_moment_derivative : 0 < mollify_support_and_fderiv m := Module.finrank_pos
      have h_loc_21332 : 0 < entrywise_intertwining_condition m := Nat.mul_pos (by omega) exists_normalized_moment_derivative
      have hM1 : (1 : ℝ) ≤ (entrywise_intertwining_condition m : ℝ) := by exact_mod_cast h_loc_21332
      have h1 := Real.one_le_rpow hM1 (by linarith : (0 : ℝ) ≤ 2 * κ)
      nlinarith
    exact uniform_coordinate_approximation_bound K0 IndependentResidueFamily T FilteredCoefficientConditions a (1 / (8 * κ)) h_arg_986 h_arg_11104 (x m) hfd h_loc_20222.2 hgs padic_matrix_condition _ hX h_arg_11739
      (fun i hi => h_arg_13194 i hi) h_arg_7011 combine_arithmetic_bounds
  have hex : ∀ m, ∃ y : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y = fun i => σ (x m i)) ∧
      ((∃ y' : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y' = fun i => σ (x m i)) ∧
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          matrix_orbit_condition (complexify_polynomials IndependentResidueFamily) a FilteredCoefficientConditions g z ∧ AnalyticFieldExtensions_1.complex_coordinate_transform_1 (z 0) = y') →
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          matrix_orbit_condition (complexify_polynomials IndependentResidueFamily) a FilteredCoefficientConditions g z ∧ AnalyticFieldExtensions_1.complex_coordinate_transform_1 (z 0) = y) := by
    intro m
    by_cases h : ∃ y' : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y' = fun i => σ (x m i)) ∧
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          matrix_orbit_condition (complexify_polynomials IndependentResidueFamily) a FilteredCoefficientConditions g z ∧ AnalyticFieldExtensions_1.complex_coordinate_transform_1 (z 0) = y'
    · obtain ⟨y', h_arg_9922, hy'⟩ := h
      exact ⟨y', h_arg_9922, fun _ => hy'⟩
    · exact ⟨x m, ⟨AlgHom.id K0 ℂ, rfl⟩, fun h' => absurd h' h⟩
  choose x' h_arg_11008 h_arg_14115 using hex
  choose σ hσ using h_arg_11008
  have h_loc_954 : x' = fun m i => σ m (x m i) := funext fun m => hσ m
  refine ⟨x', T, FilteredCoefficientConditions, a, IndependentResidueFamily, fun m => ⟨σ m, hσ m⟩, ?_, ?_, h_loc_8922, ?_, ?_⟩
  · rw [h_loc_954]
    exact (AnalyticFieldExtensions_1.Z.IntermediateFieldPolynomials_2.analytic_field_condition_holds n K0 x r 0 σ).1 h_loc_9143
  · rw [h_loc_954]
    exact coordinate_rank_invariant_under_embeddings K0 σ x
  · intro F
    rw [h_loc_954, (AnalyticFieldExtensions_1.Z.IntermediateFieldPolynomials_2.analytic_field_condition_holds n K0 x r 0 σ).2]
    exact h_le_3485 F
  · filter_upwards [hP, h_arg_2867] with m hg h_loc_20222
    obtain ⟨g, z, h_exists_154, hz⟩ := h_arg_14115 m hg
    refine ⟨?_, g, z, h_exists_154, hz⟩
    rw [hσ m]
    exact rank_one_bounds_map (σ m).toRingHom h_loc_20222.2

theorem zilber_pink_height_bound_holds_1 : AnalyticFieldExtensions_1.Z.projective_image_homogenization_principle := AnalyticFieldExtensions_1.Z.analytic_intermediate_field_condition_5 EllipticFunctionArithmetic.G.galois_coordinate_integrality analytic_extension_polynomial_condition_1

end

end AnalyticFieldExtensions_1.Z.IntegralExtensions_1
