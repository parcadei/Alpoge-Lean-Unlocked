import P.ValuationBoundOfFourTermRelation_M65069

noncomputable section
namespace w_arith.IntegralPoints_1
open w_arith.D hiding MonicPlanePolynomialData WeightedIrreducibilityBounds shifted_commutator_sandwich_eq_zero canonical_transform commutator_polynomial_prime_condition prime_polynomial_reduction_1 root_translation_condition section_polynomial_ideal_condition polynomial_ideal_condition polynomial_ideal_condition_3
open Polynomial

section
variable {K : Type} [Field K]

private theorem coeff_coefficient_derivative (u : K[X][X]) (n : ℕ) : (det_eq_vandermonde_sum u).coeff n = derivative (u.coeff n) := by
  classical
  simp only [det_eq_vandermonde_sum, Polynomial.sum_def, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [mem_support_iff, not_not] at h
    rw [h, derivative_zero]

private theorem vandermonde_sum_additive (u v : K[X][X]) : det_eq_vandermonde_sum (u + v) = det_eq_vandermonde_sum u + det_eq_vandermonde_sum v :=
  Polynomial.ext fun n => by simp only [coeff_coefficient_derivative, coeff_add, derivative_add]

private theorem vandermonde_transform_sub (u v : K[X][X]) : det_eq_vandermonde_sum (u - v) = det_eq_vandermonde_sum u - det_eq_vandermonde_sum v :=
  Polynomial.ext fun n => by simp only [coeff_coefficient_derivative, coeff_sub, derivative_sub]

private theorem vandermonde_derivation_product_rule (u v : K[X][X]) : det_eq_vandermonde_sum (u * v) = det_eq_vandermonde_sum u * v + u * det_eq_vandermonde_sum v :=
  Polynomial.ext fun n => by
    simp only [coeff_add, coeff_coefficient_derivative, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

private theorem coordinate_reduction_add (G u v : K[X][X]) : adjoin_right_coordinate_eq_one G (u + v) = adjoin_right_coordinate_eq_one G u + adjoin_right_coordinate_eq_one G v := by
  simp only [adjoin_right_coordinate_eq_one, vandermonde_sum_additive, derivative_add]; ring

private theorem projection_mul_transpose_eq_submatrix (G u v : K[X][X]) : adjoin_right_coordinate_eq_one G (u - v) = adjoin_right_coordinate_eq_one G u - adjoin_right_coordinate_eq_one G v := by
  simp only [adjoin_right_coordinate_eq_one, vandermonde_transform_sub, derivative_sub]; ring

private theorem coordinate_derivation_mul (G u v : K[X][X]) : adjoin_right_coordinate_eq_one G (u * v) = adjoin_right_coordinate_eq_one G u * v + u * adjoin_right_coordinate_eq_one G v := by
  simp only [adjoin_right_coordinate_eq_one, vandermonde_derivation_product_rule, derivative_mul]; ring

private theorem coordinate_reduction_self (G : K[X][X]) : adjoin_right_coordinate_eq_one G G = 0 := by
  simp only [adjoin_right_coordinate_eq_one]; ring

private theorem coordinate_derivation_successor_power (G u : K[X][X]) (n : ℕ) :
    adjoin_right_coordinate_eq_one G (u ^ (n + 1)) = ((n : K[X][X]) + 1) * u ^ n * adjoin_right_coordinate_eq_one G u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, coordinate_derivation_mul, ih]; push_cast; ring

private theorem right_derivative_prime_power_zero (p : ℕ) [Fact p.Prime] [CharP K p] (G u : K[X][X]) : adjoin_right_coordinate_eq_one G (u ^ p) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm⟩
  have hp : ((p : ℕ) : K[X][X]) = 0 := CharP.cast_eq_zero _ p
  rw [hn] at hp
  push_cast at hp
  rw [hn, coordinate_derivation_successor_power, hp, zero_mul, zero_mul]

private theorem dvd_coordinate_transform {G x : K[X][X]} (h : G ∣ x) : G ∣ adjoin_right_coordinate_eq_one G x := by
  obtain ⟨y, rfl⟩ := h
  rw [coordinate_derivation_mul, coordinate_reduction_self, zero_mul, zero_add]
  exact dvd_mul_right G _

theorem prime_field_polynomial_property : commutator_polynomial_prime_condition := by
  intro K _ p _ _ a N G b c Δ h
  have h_loc_5678 : adjoin_right_coordinate_eq_one G (C (Δ ^ p)) = 0 := by rw [map_pow]; exact right_derivative_prime_power_zero p G _
  have polynomial_estimate_of_embedding_weights : adjoin_right_coordinate_eq_one G (b ^ p) = 0 := right_derivative_prime_power_zero p G b
  have hgp : adjoin_right_coordinate_eq_one G (det_eq_vandermonde_sum G ^ p) = 0 := right_derivative_prime_power_zero p G (det_eq_vandermonde_sum G)
  have hc : adjoin_right_coordinate_eq_one G c = derivative G * det_eq_vandermonde_sum G ^ p * sum_vanishes_iff_on_uniqueness_sets p - det_eq_vandermonde_sum G * derivative G ^ p * X ^ (p - 1) := by
    simp only [adjoin_right_coordinate_eq_one, h.cs, h.matrix_reduction_of_auxiliary_bounds]; ring
  have hF : G ∣ C (Δ ^ p) - b ^ p * derivative G ^ p := by
    have e : C (Δ ^ p) - b ^ p * derivative G ^ p = (C Δ - b * derivative G) ^ p := by
      rw [sub_pow_char, mul_pow, map_pow]
    rw [e]
    exact dvd_pow h.hb (Fact.out : p.Prime).ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro q qs definable_chart_fiber_condition R R' ⟨hA, hB⟩
    constructor
    · have h1 := dvd_coordinate_transform hA
      have e1 : adjoin_right_coordinate_eq_one G (C (Δ ^ p) * q - b ^ p * c * qs - R) =
          C (Δ ^ p) * adjoin_right_coordinate_eq_one G q - b ^ p * (adjoin_right_coordinate_eq_one G c * qs + c * adjoin_right_coordinate_eq_one G qs) - adjoin_right_coordinate_eq_one G R := by
        simp only [projection_mul_transpose_eq_submatrix, coordinate_derivation_mul, h_loc_5678, polynomial_estimate_of_embedding_weights]; ring
      have key : C (Δ ^ p) * (adjoin_right_coordinate_eq_one G q - derivative G * sum_vanishes_iff_on_uniqueness_sets p * definable_chart_fiber_condition + det_eq_vandermonde_sum G * X ^ (p - 1) * qs) -
          b ^ p * c * adjoin_right_coordinate_eq_one G qs - (adjoin_right_coordinate_eq_one G R - derivative G * sum_vanishes_iff_on_uniqueness_sets p * R') =
          adjoin_right_coordinate_eq_one G (C (Δ ^ p) * q - b ^ p * c * qs - R) -
            derivative G * sum_vanishes_iff_on_uniqueness_sets p * (C (Δ ^ p) * definable_chart_fiber_condition - b ^ p * det_eq_vandermonde_sum G ^ p * qs - R') +
            det_eq_vandermonde_sum G * X ^ (p - 1) * qs * (C (Δ ^ p) - b ^ p * derivative G ^ p) := by
        rw [e1, hc]; ring
      rw [key]
      exact dvd_add (dvd_sub h1 (dvd_mul_of_dvd_right hB _)) (dvd_mul_of_dvd_right hF _)
    · have h2 := dvd_coordinate_transform hB
      have e2 : adjoin_right_coordinate_eq_one G (C (Δ ^ p) * definable_chart_fiber_condition - b ^ p * det_eq_vandermonde_sum G ^ p * qs - R') =
          C (Δ ^ p) * adjoin_right_coordinate_eq_one G definable_chart_fiber_condition - b ^ p * det_eq_vandermonde_sum G ^ p * adjoin_right_coordinate_eq_one G qs - adjoin_right_coordinate_eq_one G R' := by
        simp only [projection_mul_transpose_eq_submatrix, coordinate_derivation_mul, h_loc_5678, polynomial_estimate_of_embedding_weights, hgp]; ring
      rwa [e2] at h2
  · rintro w q qs definable_chart_fiber_condition R R' ⟨hA, hB⟩
    constructor
    · convert dvd_mul_of_dvd_right hA w using 1; ring
    · convert dvd_mul_of_dvd_right hB w using 1; ring
  · rintro q qs definable_chart_fiber_condition R R' q₂ h_arg_11113 h_arg_8232 R₂ R₂' ⟨hA, hB⟩ ⟨hA₂, hB₂⟩
    constructor
    · convert dvd_add hA hA₂ using 1; ring
    · convert dvd_add hB hB₂ using 1; ring
  · constructor <;> simp

end

end w_arith.IntegralPoints_1
