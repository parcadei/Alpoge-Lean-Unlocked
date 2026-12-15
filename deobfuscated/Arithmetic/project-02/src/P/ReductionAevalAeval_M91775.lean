module
public import P.Value_M75674
public import P.ExistsValuationAdaptedCoordinates_M06728
public import P.ScalarExtensionTernaryMap_M53012

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1
open Polynomial prime_poly_ring
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (prime_poly_ring p k) A] [CharP K p] {M : LocalReductionData p k K A} {x y : A} {G : (prime_poly_ring p k)[X][Y]}

theorem reduction_aeval_aeval (hG : aevalAeval x y G = 0) {φ : M.Lift} (hφ : φ.compare_local_measure_profiles x = 0)
    (Q : (prime_poly_ring p k)[X][Y]) :
    aevalAeval (M.red x) (M.red y) (derivative (polynomial_condition_of_prime_lift G)) ^ p * φ.compare_local_measure_profiles (aevalAeval x y Q) =
      aevalAeval (M.red x) (M.red y) (prime_polynomial_transform G Q) := by
  have hx : φ.hom x = witt_weight_bound_teichmuller (M.red x) := by
    rw [eq_teichmuller_of_residue_zero hφ, φ.reduce_hom]
  have key : ∀ P : (prime_poly_ring p k)[X][Y], φ.compare_local_measure_profiles (aevalAeval x y P) =
      aevalAeval (M.red x) (M.red y) (reduce_bivariate P) +
        aevalAeval (M.red x) (M.red y) (derivative (polynomial_condition_of_prime_lift P)) ^ p * φ.compare_local_measure_profiles y := by
    intro P
    rw [WittPolynomialWitness_2.compare_local_measure_profiles, φ.witt_hom_aeval_aeval, hx, residue_polynomial_eval_1, φ.reduce_hom]
    rfl
  have h0 := key G
  rw [hG, WittPolynomialWitness_2.compare_local_measure_profiles, map_zero, residue_value_zero] at h0
  rw [key Q, prime_polynomial_transform, map_sub, map_mul, map_mul, map_pow, map_pow]
  linear_combination -(aevalAeval (M.red x) (M.red y) (derivative (polynomial_condition_of_prime_lift Q))) ^ p * h0

theorem lift_rational_evaluation_compatibility {d : Derivation k K K} (hd : d M.exists_valuation_adapted_coordinates = 1) (hx : d (M.red x) ≠ 0)
    (hG : aevalAeval x y G = 0)
    {x' : A} {num den : (prime_poly_ring p k)[X][Y]} (h : x' * aevalAeval x y den = aevalAeval x y num) {ψ : M.Lift}
    (hψ : ψ.compare_local_measure_profiles x' = 0) :
    ψ.compare_local_measure_profiles x * aevalAeval (M.red x) (M.red y) (scalar_extension_ternary (polynomial_condition_of_prime_lift G) (polynomial_condition_of_prime_lift den) (polynomial_condition_of_prime_lift num)) ^ p =
      -aevalAeval (M.red x) (M.red y) (rational_substitution_poly G num den) := by
  obtain ⟨φ, hφ⟩ := M.exists_lift_vanishing hx
  have h_mem_2016 : aevalAeval (M.red x) (M.red y) (polynomial_condition_of_prime_lift G) = 0 := by
    rw [← M.red_aeval_aeval, hG, map_zero]
  have e1 := reduction_aeval_aeval hG hφ num
  have e2 := reduction_aeval_aeval hG hφ den
  have spe_100 := φ.triangular_witt_pullback x' (aevalAeval x y den)
  rw [h, M.red_aeval_aeval] at spe_100
  have finite_prime_condition_of_max_valuation_diff : M.red x' * aevalAeval (M.red x) (M.red y) (polynomial_condition_of_prime_lift den) =
      aevalAeval (M.red x) (M.red y) (polynomial_condition_of_prime_lift num) := by
    rw [← M.red_aeval_aeval, ← M.red_aeval_aeval, ← map_mul, h]
  have integral_polynomial_hypothesis_of_aux_conditions := M.lift_comparison_sub_formula hd φ ψ x
  have eval_zero_combination_eq_sq := M.lift_comparison_sub_formula hd φ ψ x'
  rw [hφ, sub_zero] at integral_polynomial_hypothesis_of_aux_conditions
  rw [hψ] at eval_zero_combination_eq_sq
  set g := aevalAeval (M.red x) (M.red y) (derivative (polynomial_condition_of_prime_lift G))
  set polynomial_ideal_point_set_condition := aevalAeval (M.red x) (M.red y) (polynomial_condition_of_prime_lift den)
  set NormalizedWeightCoordinates := aevalAeval (M.red x) (M.red y) (polynomial_condition_of_prime_lift num)
  set ξ := M.red x'
  have hl : d NormalizedWeightCoordinates = ξ * d polynomial_ideal_point_set_condition + polynomial_ideal_point_set_condition * d ξ := by
    rw [← finite_prime_condition_of_max_valuation_diff, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hn := implicit_polynomial_derivative_identity d h_mem_2016 (polynomial_condition_of_prime_lift num)
  have hd' := implicit_polynomial_derivative_identity d h_mem_2016 (polynomial_condition_of_prime_lift den)
  have h_loc_14860 : aevalAeval (M.red x) (M.red y) (scalar_extension_ternary (polynomial_condition_of_prime_lift G) (polynomial_condition_of_prime_lift den) (polynomial_condition_of_prime_lift num)) *
      d (M.red x) = g * polynomial_ideal_point_set_condition ^ 2 * d ξ := by
    simp only [scalar_extension_ternary, map_sub, map_mul]
    linear_combination polynomial_ideal_point_set_condition * hn - NormalizedWeightCoordinates * hd' + g * polynomial_ideal_point_set_condition * hl + g * d polynomial_ideal_point_set_condition * finite_prime_condition_of_max_valuation_diff
  have h_loc_13365 := congrArg (· ^ p) h_loc_14860
  have h_loc_2393 := congrArg (· ^ p) finite_prime_condition_of_max_valuation_diff
  rw [rational_substitution_poly, map_sub, map_mul, map_mul, map_pow, map_pow]
  linear_combination
    (aevalAeval (M.red x) (M.red y) (scalar_extension_ternary (polynomial_condition_of_prime_lift G) (polynomial_condition_of_prime_lift den) (polynomial_condition_of_prime_lift num))) ^ p * integral_polynomial_hypothesis_of_aux_conditions
      + (ψ.compare_local_measure_profiles M.coord - φ.compare_local_measure_profiles M.coord) * h_loc_13365 - g ^ p * polynomial_ideal_point_set_condition ^ p * polynomial_ideal_point_set_condition ^ p * eval_zero_combination_eq_sq - polynomial_ideal_point_set_condition ^ p * e1
      + NormalizedWeightCoordinates ^ p * e2 + g ^ p * polynomial_ideal_point_set_condition ^ p * spe_100 + g ^ p * φ.compare_local_measure_profiles (aevalAeval x y den) * h_loc_2393

end w_arith.scalar_extension_condition_1
