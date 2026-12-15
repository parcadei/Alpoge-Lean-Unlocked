import P.ArithmeticFunctionFamily_M02216
import P.RiemannThetaAddition_M01083

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.CompatibleRealComplexCoordinates
open Matrix Complex SiegelGeometry.weighted_degree_sequence_condition SiegelGeometry.number_field_prime_condition_16

theorem sum_theta_coeff_mul {g h : ℕ} (h0 : 0 < h) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) (a b c d y : IntegralLieBracketBasis g)
    (e : a + b + c + d + (2 : ℤ) • y = 0) : 2 ^ g * (theta_coefficient_1 h τ a * theta_coefficient_1 h τ b * theta_coefficient_1 h τ c * theta_coefficient_1 h τ d) =
    ∑ m : power_series_order_ideal g → Fin 2, not_mem_of_residue_relations h (4 * h ^ 2 * 0 + 2 * h * map_aeval_eq_zero_of_ker_le y (weighted_product_bound m)) * (theta_coefficient_1 h τ (a + y + (h : ℤ) • weighted_product_bound m) *
      theta_coefficient_1 h τ (b + y + (h : ℤ) • weighted_product_bound m) * theta_coefficient_1 h τ (c + y + (h : ℤ) • weighted_product_bound m) * theta_coefficient_1 h τ (d + y + (h : ℤ) • weighted_product_bound m)) := by
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have u : ∀ a, theta_coefficient_1 h τ a = period_point_functional τ ((2 * h : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) := fun a => (transform_div_nat τ a _).trans (by push_cast; rfl)
  have v : ∀ a m : IntegralLieBracketBasis g, (2 * h : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a + (h : ℤ) • m) = (2 * h : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a + (2 : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m := fun a m => by
    rw [map_add, complex_map_nsmul, smul_add, smul_smul]; congr 2; push_cast; field_simp
  · simp only [u, v]
    simp only [map_add, smul_add]
    rw [riemann_theta_addition hτ (y := (2 * h : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero y) (by
      simp only [← smul_add, ← map_add]; rw [add_assoc _ y, ← two_smul ℤ y, e, map_zero, smul_zero])]
    refine Finset.sum_congr rfl fun m _ => congrArg (· * _) ?_
    rw [separator_smul_left, adjoint_separator_eq_linearized_chart, not_mem_of_residue_relations]; congr 1; push_cast; field_simp; ring

theorem residue_factor_eq_pow {h : ℕ} (h0 : 0 < h) (n : ℤ) : ∃ k : ℕ, not_mem_of_residue_relations h n = dou_100 (2 * h) ^ k := by
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg n (show (8 * h ^ 2 : ℤ) ≠ 0 by positivity))
  refine ⟨k, ?_⟩
  rw [← Int.emod_add_mul_ediv n (8 * h ^ 2), hk, not_mem_of_residue_relations, dou_100, ex, ex, ← exp_nat_mul, exp_eq_exp_iff_exists_int]
  refine ⟨n / (8 * h ^ 2), ?_⟩
  generalize n / (8 * h ^ 2) = q
  push_cast
  field_simp
  ring

end SiegelGeometry.CompatibleRealComplexCoordinates

namespace PolynomialMatrix_4.U.intermediate_field_valuation_bound_6
open SiegelGeometry SiegelGeometry.weighted_degree_sequence_condition SiegelGeometry.CompatibleRealComplexCoordinates

theorem statement_proved_2 : intermediate_field_valuation_bound_6 := by
  rintro g _ _ h0 ⟨f, rfl⟩ ⟨t, rfl⟩
  have t0 := Nat.pos_of_mul_pos_left h0
  have pair_eq_code_of_equality : 0 < f := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right h0)
  refine ⟨fun c => ⟨fun i => ⟨c i * t, Nat.mul_lt_mul_of_pos_right (c i).2 t0⟩, fun τ => congrArg (exists_rational_intertwiner_of_weight_vanishing τ)
    (funext fun i => by push_cast; field_simp)⟩, ?_⟩
  rw [mul_assoc]
  have h0 := Nat.mul_pos pair_eq_code_of_equality t0
  generalize f * t = h at h0
  intro x
  have p : (0 : ℤ) < 2 * h := by positivity
  have nu : ∀ τ (c : FiniteRelationWitnesses g (2 * h)), number_field_evaluation_estimate (2 * h) τ c = theta_coefficient_1 h τ fun i => (c i : ℕ) := fun τ c =>
    congrArg (exists_rational_intertwiner_of_weight_vanishing τ) (funext fun i => by push_cast; rfl)
  have dec : ∀ w : IntegralLieBracketBasis g, ∃ (r : FiniteRelationWitnesses g (2 * h)) (n : IntegralLieBracketBasis g), w = (fun i => ((r i : ℕ) : ℤ)) + (2 * h : ℤ) • n := fun w =>
    ⟨fun i => ⟨(w i % (2 * h)).toNat, by have := Int.emod_lt_of_pos (w i) p; omega⟩, fun i => w i / (2 * h),
      funext fun i => by simp [Int.emod_nonneg _ p.ne', Int.emod_add_mul_ediv]⟩
  let a : IntegralLieBracketBasis g := fun i => (x i : ℕ)
  choose r n e using fun m => dec (a + a + (h : ℤ) • weighted_product_bound m)
  choose k hk using residue_factor_eq_pow h0
  refine ⟨fun m => k (4 * h ^ 2 * 0 + 2 * h * map_aeval_eq_zero_of_ker_le a (weighted_product_bound m)) + k (4 * h ^ 2 * exists_combined_theta_data (n m) + 2 * h * map_aeval_eq_zero_of_ker_le (n m) fun i =>
    (r m i : ℕ)), r, fun m i => ⟨m i * f, Nat.mul_lt_mul_of_pos_right (m i).2 pair_eq_code_of_equality⟩, fun τ hτ => ?_⟩
  have S := (valuative_matrix_condition_1 g h h0 τ hτ).1
  have := sum_theta_coeff_mul h0 hτ a (-a) (-a) (-a) a (by rw [two_smul]; abel)
  rw [S.even] at this
  refine (congrArg _ (by rw [nu]; ring)).trans (this.trans (Finset.sum_congr rfl fun m _ => ?_))
  rw [e, S.eve_101, neg_add_cancel, zero_add, pow_add, ← hk, ← hk, nu, show theta_coefficient_1 h τ ((h : ℤ) • weighted_product_bound m) = number_field_evaluation_estimate (2 * f) τ
    fun i => ⟨m i * f, Nat.mul_lt_mul_of_pos_right (m i).2 pair_eq_code_of_equality⟩ from congrArg (exists_rational_intertwiner_of_weight_vanishing τ) (funext fun i => by
      simp only [weighted_product_bound, Pi.smul_apply, smul_eq_mul]; push_cast; field_simp)]
  ring

end PolynomialMatrix_4.U.intermediate_field_valuation_bound_6
