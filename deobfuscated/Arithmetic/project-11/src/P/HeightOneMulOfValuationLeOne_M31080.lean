import P.PolynomialRelationStep_M21349

noncomputable section
namespace ExplicitBounds_1.Curves_1
open Polynomial

section
variable {K : Type} [Field K]

private theorem coeff_derivation_coeff (u : K[X][X]) (n : ℕ) :
    (differentiate_coefficients u).coeff n = derivative (u.coeff n) := by
  classical
  simp only [differentiate_coefficients, Polynomial.sum_def, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq',
    mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> simp [h]

private theorem bivariate_transform_sub (u v : K[X][X]) : differentiate_coefficients (u - v) = differentiate_coefficients u - differentiate_coefficients v :=
  Polynomial.ext fun n => by simp only [coeff_derivation_coeff, coeff_sub, derivative_sub]

private theorem coeff_derivation_mul (u v : K[X][X]) : differentiate_coefficients (u * v) = differentiate_coefficients u * v + u * differentiate_coefficients v :=
  Polynomial.ext fun n => by
    simp only [coeff_add, coeff_derivation_coeff, coeff_mul, derivative_sum, derivative_mul,
      Finset.sum_add_distrib]

private theorem polynomial_relation_step_sub (G u v : K[X][X]) :
    polynomial_relation_step G (u - v) = polynomial_relation_step G u - polynomial_relation_step G v := by
  simp only [polynomial_relation_step, bivariate_transform_sub, derivative_sub]; ring

private theorem relation_step_mul (G u v : K[X][X]) :
    polynomial_relation_step G (u * v) = polynomial_relation_step G u * v + u * polynomial_relation_step G v := by
  simp only [polynomial_relation_step, coeff_derivation_mul, derivative_mul]; ring

private theorem relation_step_self (G : K[X][X]) : polynomial_relation_step G G = 0 := by
  simp only [polynomial_relation_step]; ring

private theorem polynomial_relation_step_pow (G u : K[X][X]) (n : ℕ) :
    polynomial_relation_step G (u ^ n) = n * u ^ (n - 1) * polynomial_relation_step G u := by
  induction n with
  | zero =>
    have h : differentiate_coefficients (1 : K[X][X]) = 0 := Polynomial.ext fun n => by
      rw [coeff_derivation_coeff, coeff_one]; split_ifs <;> simp
    simp [polynomial_relation_step, h]
  | succ n ih =>
    rw [pow_succ, relation_step_mul, ih]
    cases n <;> simp [pow_succ]
    ring

private theorem polynomial_step_frobenius_zero (p : ℕ) [CharP K p] (G u : K[X][X]) :
    polynomial_relation_step G (u ^ p) = 0 := by
  rw [polynomial_relation_step_pow, CharP.cast_eq_zero, zero_mul, zero_mul]

private theorem dvd_polynomial_relation_step {G x : K[X][X]} (h : G ∣ x) : G ∣ polynomial_relation_step G x := by
  obtain ⟨y, rfl⟩ := h
  rw [relation_step_mul, relation_step_self, zero_mul, zero_add]
  exact dvd_mul_right G _

theorem prime_cutoff_bound.polynomial_relation_step {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (hA : MonicDegreeHypotheses p a N G b c Δ) {q qs definable_chart_fiber_condition R R' : K[X][X]}
    (h : prime_cutoff_bound p G b c Δ q qs definable_chart_fiber_condition R R') :
    prime_cutoff_bound p G b c Δ
      (polynomial_relation_step G q - derivative G * iterated_polynomial p * definable_chart_fiber_condition + differentiate_coefficients G * X ^ (p - 1) * qs)
      (polynomial_relation_step G qs) (polynomial_relation_step G definable_chart_fiber_condition)
      (polynomial_relation_step G R - derivative G * iterated_polynomial p * R') (polynomial_relation_step G R') := by
  obtain ⟨h₁, h₂⟩ := h
  have hΔ : Curves_1.polynomial_relation_step G (C (Δ ^ p)) = 0 := by
    rw [map_pow]; exact polynomial_step_frobenius_zero p G _
  have hb := polynomial_step_frobenius_zero p G b
  have h_loc_2815 := polynomial_step_frobenius_zero p G (differentiate_coefficients G)
  have hc : Curves_1.polynomial_relation_step G c =
      derivative G * differentiate_coefficients G ^ p * iterated_polynomial p - differentiate_coefficients G * derivative G ^ p * X ^ (p - 1) := by
    simp only [Curves_1.polynomial_relation_step, hA.derivative_eq_frobenius_sub, hA.coeff_derivative_eq_frobenius_sub]; ring
  have hF : G ∣ C (Δ ^ p) - b ^ p * derivative G ^ p := by
    rw [map_pow, ← mul_pow, ← sub_pow_char]
    exact dvd_pow hA.dvd_const_sub_mul_derivative (Fact.out : p.Prime).ne_zero
  constructor
  · have key : C (Δ ^ p) * (Curves_1.polynomial_relation_step G q - derivative G * iterated_polynomial p * definable_chart_fiber_condition +
          differentiate_coefficients G * X ^ (p - 1) * qs) - b ^ p * c * Curves_1.polynomial_relation_step G qs -
          (Curves_1.polynomial_relation_step G R - derivative G * iterated_polynomial p * R') =
        Curves_1.polynomial_relation_step G (C (Δ ^ p) * q - b ^ p * c * qs - R) -
          derivative G * iterated_polynomial p * (C (Δ ^ p) * definable_chart_fiber_condition - b ^ p * differentiate_coefficients G ^ p * qs - R') +
          differentiate_coefficients G * X ^ (p - 1) * qs * (C (Δ ^ p) - b ^ p * derivative G ^ p) := by
      simp only [polynomial_relation_step_sub, relation_step_mul, hΔ, hb, hc]; ring
    rw [key]
    exact dvd_add (dvd_sub (dvd_polynomial_relation_step h₁) (dvd_mul_of_dvd_right h₂ _))
      (dvd_mul_of_dvd_right hF _)
  · convert dvd_polynomial_relation_step h₂ using 1
    simp only [polynomial_relation_step_sub, relation_step_mul, hΔ, hb, h_loc_2815]; ring

theorem prime_cutoff_bound.height_one_mul_of_valuation_le_one {K : Type} [Field K] {p : ℕ} {G b c : K[X][X]} {Δ : K[X]}
    {q qs definable_chart_fiber_condition R R' : K[X][X]} (w : K[X][X]) (h : prime_cutoff_bound p G b c Δ q qs definable_chart_fiber_condition R R') :
    prime_cutoff_bound p G b c Δ (w * q) (w * qs) (w * definable_chart_fiber_condition) (w * R) (w * R') := by
  constructor
  · convert dvd_mul_of_dvd_right h.1 w using 1; ring
  · convert dvd_mul_of_dvd_right h.2 w using 1; ring

theorem prime_cutoff_bound.add {K : Type} [Field K] {p : ℕ} {G b c : K[X][X]} {Δ : K[X]}
    {q qs definable_chart_fiber_condition R R' q₂ h_arg_11113 h_arg_8232 R₂ R₂' : K[X][X]} (h : prime_cutoff_bound p G b c Δ q qs definable_chart_fiber_condition R R')
    (h₂ : prime_cutoff_bound p G b c Δ q₂ h_arg_11113 h_arg_8232 R₂ R₂') :
    prime_cutoff_bound p G b c Δ (q + q₂) (qs + h_arg_11113) (definable_chart_fiber_condition + h_arg_8232) (R + R₂) (R' + R₂') := by
  constructor
  · convert dvd_add h.1 h₂.1 using 1; ring
  · convert dvd_add h.2 h₂.2 using 1; ring

theorem prime_cutoff_constant {K : Type} [Field K] {p : ℕ} {G b c : K[X][X]} {Δ : K[X]} :
    prime_cutoff_bound p G b c Δ 1 0 0 (C (Δ ^ p)) 0 := by
  constructor <;> simp

end

end ExplicitBounds_1.Curves_1
