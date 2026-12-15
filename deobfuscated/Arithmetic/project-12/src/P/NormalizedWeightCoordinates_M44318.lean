import P.SymmetricShearConjugation_M57971

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

section
variable {B : Type} [CommRing B]
theorem quartic_difference_factorization (m u a d t : B) (h : 2 = m ^ 4 * u) : ∃ r, ((t + m * (a + d)) ^ 4 + 1 - t ^ 4 - (1 + m * a) ^ 4) *
    ((1 + m * a) ^ 4 - 1) + ((t + m * (a + d)) ^ 4 - t ^ 4) * t ^ 4 - ((1 + m * a) ^ 4 - 1) =
    m ^ 4 * (a * (1 + t) + d * (t + m * a)) ^ 4 + 2 * m ^ 2 * r :=
  ⟨-11*a^2 + m*(-26*a^3 + m*(-35*a^4 + m*(a*(a*(a*(a*(-26*a + 6*d) + 12*d^2) + 8*d^3) + 2*d^4) +
    m*(a^2*(a*(a*(a*(-11*a + 12*d) + 15*d^2) + 12*d^3) + 3*d^4) + m*(a^5*m*(a*(2*a*d + 3*d^2) + 2*d^3) +
    a^3*t*(a^2*(a*(2*a + 6*d) + 6*d^2) - 2*d^4) + a^3*(a*(a*(a*(-2*a + 8*d) + 12*d^2) + 6*d^3) +
    2*d^4)) + t*(a^3*(a*(a*(8*a + 24*d) + 18*d^2) + 2*d^3) + a^2*t*(a*(a^2*(3*a + 6*d) - 6*d^3) - 3*d^4))) +
    t*(a^2*(a*(a*(12*a + 30*d) + 30*d^2) + 12*d^3) + t*(a^2*(a^2*(12*a + 18*d) - 6*d^3) + a*t*(a*(a*(2*a^2 - 6*d^2) - 6*d^3) - 2*d^4)))) +
    t*(a*(a*(a*(6*a + 22*d) + 24*d^2) + 8*d^3) + t*(a^2*(a*(15*a + 30*d) + 15*d^2) + a*t*(a*(a*(6*a +
    2*d) - 6*d^2) - 2*d^3)))) + t^2*(a*(a*(12*a + 24*d) + 12*d^2) + t*(a^2*(12*a + 12*d) + t^2*(a*(a*(2*a +
    6*d) + 6*d^2) + 2*d^3)))) + t^3*(a*(8*a + 8*d) + t^3*(a*(3*a + 6*d) + 3*d^2)) +
    m ^ 3 * u * (a*t^7 - a + d*t^7), by linear_combination 2 * m * (a*t^7 - a + d*t^7) * h⟩
theorem quartic_sum_identity (m u a d t : B) (h : 2 = m ^ 4 * u) : ∃ r, (t + m * (a + d)) ^ 4 + 1 - t ^ 4 - (1 + m * a) ^ 4 =
    m ^ 4 * d ^ 4 + 2 * m ^ 2 * r :=
  ⟨-3*a^2 + m*(-2*a^3 + a*m*(a*(2*a*d + 3*d^2) + 2*d^3) + t*(a*(a*(2*a + 6*d) + 6*d^2) + 2*d^3)) +
    t^2*(a*(3*a + 6*d) + 3*d^2) +
    m ^ 3 * u * (a*t^3 - a + d*t^3), by linear_combination 2 * m * (a*t^3 - a + d*t^3) * h⟩
theorem eighth_power_expansion (m u a : B) (h : 2 = m ^ 4 * u) : ∃ r, (1 + m * a) ^ 8 - 1 = m ^ 8 * (a ^ 8 + u * a ^ 4 + u ^ 2 * m ^ 2 * r) :=
  ⟨7*a^2 + m*(14*a^3 + m*(17*a^4 + m*(14*a^5 + m*(2*a^7*m + 7*a^6)))) + m ^ 3 * u * a, by
    linear_combination (4 * m * a + m ^ 4 * a ^ 4 + (2 + m ^ 4 * u) * m ^ 2 *
      (7*a^2 + m*(14*a^3 + m*(17*a^4 + m*(14*a^5 + m*(2*a^7*m + 7*a^6)))) + m ^ 3 * u * a)) * h⟩
theorem add_pow_eight_mod_two_mul (x y : B) : ∃ r, (x + y) ^ 8 = x ^ 8 + y ^ 8 + 2 * y * r := ⟨4*x^7 + 14*x^6*y + 28*x^5*y^2 + 35*x^4*y^3 + 28*x^3*y^4 + 14*x^2*y^5 + 4*x*y^6, by ring⟩
theorem add_pow_eight_mod_four (x y : B) : ∃ r, (x + y) ^ 8 = x ^ 8 + y ^ 8 + 2 * x ^ 4 * y ^ 4 + 4 * r := ⟨2*x^7*y + 7*x^6*y^2 + 14*x^5*y^3 + 17*x^4*y^4 + 14*x^3*y^5 + 7*x^2*y^6 + 2*x*y^7, by ring⟩
end

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [AttainedValuationBound K t]
local notation "A" => complex_function_subalgebra K t
local notation "T" => hom_200 K t

structure NormalizedWeightCoordinates (C : BlockMatrixModel K t) (μ φ a δ : A) : Prop where
  period_growth : PeriodGrowthBounds μ
  period_growth_bounds : PeriodGrowthBounds φ
  ga : configuration_permutation_subgroup 1 a
  unit_configuration_condition : configuration_permutation_subgroup 1 δ
  hz : C.z = 1 + μ * a
  hx : C.x = T + μ * (a + φ * δ)
  two : 2 = μ ^ 4 * φ ^ 8

variable {C : BlockMatrixModel K t} {μ φ a δ : complex_function_subalgebra K t}
theorem BlockMatrixModel.exists_uniform_relation_witnesses (C : BlockMatrixModel K t) {u d : A} (h : 2 = μ ^ 4 * u) (hz : C.z = 1 + μ * a) (hx : C.x = T + μ * (a + d)) :
    ∃ r, d ^ 8 = u * (u * μ ^ 2 * r - (a * (1 + T) + d * (T + μ * a)) ^ 4) := by
  obtain ⟨r, hr⟩ := quartic_difference_factorization μ u a d T h
  obtain ⟨r', hr'⟩ := quartic_sum_identity μ u a d T h
  rw [← hz, ← hx] at hr hr'
  have m0 : μ ≠ 0 := by rintro rfl; exact C.double_imaginary_cube_add_ne_zero (by simpa using h)
  refine ⟨-r - μ ^ 4 * d ^ 4 * r' - μ ^ 2 * r' ^ 2, mul_left_cancel₀ (pow_ne_zero 8 m0) ?_⟩
  generalize a * (1 + T) + d * (T + μ * a) = q at hr ⊢
  linear_combination C.eq - 2 * hr - (C.x ^ 4 + 1 - T ^ 4 - C.z ^ 4 + μ ^ 4 * d ^ 4 + 2 * μ ^ 2 * r') * hr' -
    (μ ^ 4 * q ^ 4 + (2 + μ ^ 4 * u) * μ ^ 2 * (r + μ ^ 4 * d ^ 4 * r' + μ ^ 2 * r' ^ 2)) * h
theorem BlockMatrixModel.sum_sq_norm_inner_matrix_mul_vec_eq [IsAlgClosed K] (C : BlockMatrixModel K t) (period_growth : PeriodGrowthBounds μ) (h : o153732 (2 : A) ≤ o153732 (μ ^ 4)) (hz : o153732 (C.z - 1) ≤ o153732 μ)
    (hx : o153732 (C.x - T) ≤ o153732 μ) : ∃ φ a δ, NormalizedWeightCoordinates C μ φ a δ := by
  have exists_uniform_factorial_threshold := C.exists_uniform_factorial_threshold
  have exists_factorial_unit_threshold_of_std := C.exists_factorial_unit_threshold_of_std
  obtain ⟨u, hu, eventually_one_le_weighted_norm_sq, -⟩ := (period_growth.pow 4).galois_prime_set_estimate h
  obtain ⟨φ, period_growth_bounds, rfl⟩ := (eventually_one_le_weighted_norm_sq (PeriodGrowthBounds.linear_differential_operator_identity 2)).coordinate_derivative_of_simple_root (n := 8) (by norm_num)
  obtain ⟨a, ha, -, ga⟩ := period_growth.galois_prime_set_estimate hz
  obtain ⟨d, hd, -, g_of_lefschetz_and_symmetric_operators⟩ := period_growth.galois_prime_set_estimate (sub_le_of_le hx hz)
  have e1 : C.z = 1 + μ * a := by linear_combination ha
  have e2 : C.x = T + μ * (a + d) := by linear_combination ha + hd
  obtain ⟨r, hr⟩ := C.exists_uniform_relation_witnesses hu e1 e2
  obtain ⟨δ, rfl, -, unit_configuration_condition⟩ := period_growth_bounds.galois_prime_set_estimate (g := d) (le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (exists_finite_order_perturbation _) (by
    rw [← sum_compl_coordinates_pow_nonneg_1, ← sum_compl_coordinates_pow_nonneg_1, hr]; exact mul_le_left_1 _ _))
  exact ⟨φ, a, δ, period_growth, period_growth_bounds, ga 1 (by gg), unit_configuration_condition 1 (g_of_lefschetz_and_symmetric_operators 1 (by gg)), e1, e2, hu⟩
namespace NormalizedWeightCoordinates
variable (N : NormalizedWeightCoordinates C μ φ a δ)
include N
theorem mu_ne_zero : μ ≠ 0 := by rintro rfl; exact C.double_imaginary_cube_add_ne_zero (by simpa using N.two)
theorem base_change_morphism : φ ≠ 0 := by rintro rfl; exact C.double_imaginary_cube_add_ne_zero (by simpa using N.two)
theorem exists_hermitian_quadratic_potential : ∃ r, (δ ^ 2 - (a * (1 + T) + φ * δ * (T + μ * a))) ^ 4 = φ ^ 8 * μ ^ 2 * r := by
  obtain ⟨r, hr⟩ := C.exists_uniform_relation_witnesses N.two N.hz N.hx
  generalize a * (1 + T) + φ * δ * (T + μ * a) = q at hr ⊢
  rw [mul_pow] at hr
  have := mul_left_cancel₀ (pow_ne_zero 8 N.base_change_morphism) hr
  exact ⟨r + μ ^ 2 * (-2 * δ ^ 6 * q + 3 * δ ^ 4 * q ^ 2 - 2 * δ ^ 2 * q ^ 3), by
    linear_combination this + (-2 * δ ^ 6 * q + 3 * δ ^ 4 * q ^ 2 - 2 * δ ^ 2 * q ^ 3) * N.two⟩
theorem up (n : ℕ) {f g : A} (h : o153732 f < o153732 g) : o153732 (μ ^ n * f) < o153732 (μ ^ n * g) := by
  rw [(N.period_growth.pow n).sum_compl_coordinates_mul_nonneg_1, (N.period_growth.pow n).sum_compl_coordinates_mul_nonneg_1]
  exact mul_lt_mul_of_pos_left h (norm_pos_of_ne_zero_1 (pow_ne_zero n N.mu_ne_zero))
theorem configuration_relation_of_permutations (L : List (ℕ × A)) {π s y₀ y₁ : A} (hL : L.Forall fun q => configuration_permutation_subgroup q.1 q.2) (period_growth_1 : PeriodGrowthBounds π)
    (h1 : o153732 (φ ^ 8 * μ ^ 2) < o153732 π) (g₀ : configuration_permutation_subgroup 3 y₀) (g₁ : configuration_permutation_subgroup 3 y₁)
    (h : o153732 ((a * (1 + T) + φ * δ * (T + μ * a)) ^ 4 * C.p - π * s - T ^ 7 * y₀ - y₁) < o153732 π) :
    ∃ R : CompatibleValuationFamily K t, R.BaseChangeCompatibility L ∧ ∃ y y', R.Num_100 3 y ∧ R.Num_100 3 y' ∧ ∀ v, R.ρ v s = R.T v ^ 7 * y v + y' v := by
  have period_growth := N.period_growth
  obtain ⟨r, hr⟩ := quartic_difference_factorization μ _ a (φ * δ) T N.two
  rw [← N.hz, ← N.hx] at hr
  have e : 2 * μ ^ 2 = μ ^ 4 * (φ ^ 8 * μ ^ 2) := by linear_combination μ ^ 2 * N.two
  refine C.exists_group_factorization L μ (μ ^ 4 * π) s (μ ^ 4 * y₀) (μ ^ 4 * y₁) hL (by cn) ((congrArg o153732 N.two).le.trans (mul_le_left_1 _ _))
    (by rw [N.hz, add_sub_cancel_left]; exact mul_le_left_1 _ _) (by rw [N.hx, add_sub_cancel_left]; exact mul_le_left_1 _ _)
    ((congrArg o153732 e).trans_lt (N.up 4 h1)) (by gg) (by gg) ?_
  exact (congrArg o153732 (by rw [symmetric_shear_conjugation, hr, e]; ring)).trans_lt (N.up 4 (size_add_lt_of_lt h ((mul_le_left_1 _ (r * C.p)).trans_lt h1)))
theorem exists_approximation_of_norm_lt {π s y y' : A} (period_growth_1 : PeriodGrowthBounds π) (h1 : o153732 (φ ^ 16 * μ ^ 2) < o153732 π) (hy : configuration_permutation_subgroup 3 y) (hy' : configuration_permutation_subgroup 3 y')
    (h : o153732 ((a ^ 8 + φ ^ 8 * a ^ 4) * C.p - π * s - T ^ 7 * y - y') < o153732 π) :
    ∃ u u', configuration_permutation_subgroup 3 u ∧ configuration_permutation_subgroup 3 u' ∧ ∀ (R : CompatibleValuationFamily K t) v, R.ρ v s = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have period_growth := N.period_growth
  obtain ⟨r, hr⟩ := eighth_power_expansion μ _ a N.two
  rw [← N.hz] at hr
  refine C.exists_approximation_of_norm_lt (π := μ ^ 8 * π) (y := μ ^ 8 * y) (y' := μ ^ 8 * y') (by cn) (by gg) (by gg) ?_
  exact (congrArg o153732 (by rw [hr]; ring)).trans_lt (N.up 8 (size_add_lt_of_lt h ((mul_le_left_1 _ (r * C.p)).trans_lt h1)))
end NormalizedWeightCoordinates

end w_arith.ValueGroupArithmetic
