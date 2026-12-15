module

public import P.GeneratedSublatticeOfWeightParity_M54562
public import P.ExistsBoundAfterMatrixMap_M09890
import P.MatrixNormScalingSmul_M79814
import P.RatioMultiplierMono_M87874

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102
namespace PrimeMatrixEstimates
open DenseRationalPlaceSystem weighted_atlas_transform

theorem log_bound_of_le_sq {n H m : ℕ} (hn : n ≤ 4 * m ^ 2) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    scaled_observable_preserves_invariant_tensors n ≤ 12 * m ^ 2 * Real.log (2 * H * m) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : Real.log (2 * (4 * m ^ 2 : ℕ)) ≤ Real.log ((2 * m) ^ 3) :=
    Real.log_le_log (by positivity) (by push_cast; nlinarith)
  have h2 : Real.log (2 * m) ≤ Real.log (2 * H * m) :=
    Real.log_le_log (by positivity) (by nlinarith [(by exact_mod_cast hH : (1 : ℝ) ≤ H)])
  rw [Real.log_pow] at h1
  refine (integral_bound_mono_1 hn).trans ?_
  unfold scaled_observable_preserves_invariant_tensors
  push_cast at h1 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (m : ℝ)),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg (m : ℝ))]
theorem ht_nonneg_of_number_field (p : ℤ × ℤ) : 0 ≤ ht p := by
  exact Real.log_natCast_nonneg _
theorem local_log_height_sum_bound {j R H : ℕ} (hj : j < 2 * R) (hH : 1 ≤ H) (p : ℤ × ℤ) :
    local_log_height ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1)) (j + 1 + 2 * R) 1 +
        local_log_height (j + 1 + (j + 1 + 2 * R)) (j + 1 + 2 * R) ((2 * H) ^ (2 * R)) +
        local_log_height (j + 1 + (j + 1 + 2 * R)) (j + 1) 1 +
        local_log_height (j + 1) 1 ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) ≤
      104 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) + 2 * (R + 1) * ht p := by
  have key := fun n (hn : n ≤ 4 * (R + 1) ^ 2) => log_bound_of_le_sq hn (by omega) hH
  have e1 := key ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1) + (j + 1 + 2 * R))
    (by rw [Nat.add_sub_cancel_left]; nlinarith)
  have e2 := key (j + 1 + (j + 1 + 2 * R) + (j + 1 + 2 * R)) (by nlinarith)
  have spe_100 := key (j + 1 + (j + 1 + 2 * R) + (j + 1)) (by nlinarith)
  have finite_prime_condition_of_max_valuation_diff := key (j + 1 + 1) (by nlinarith)
  have h_loc_19600 := ht_nonneg_of_number_field p
  have h_le_7456 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hlo_200 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have level_ne_one : Real.log (2 * H) ≤ Real.log (2 * H * ((R : ℝ) + 1)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hc : ((j + 1 + 2 * R : ℕ) : ℝ) * (2 * R) ≤ 8 * ((R : ℝ) + 1) ^ 2 := by
    exact_mod_cast (by nlinarith : (j + 1 + 2 * R) * (2 * R) ≤ 8 * (R + 1) ^ 2)
  have t2 := mul_le_mul hc level_ne_one hlo_200 (by positivity)
  have integral_base_of_positive_level := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j ≤ 2 * (R + 1)) :
    (j : ℝ) ≤ 2 * ((R : ℝ) + 1)) h_loc_19600
  simp only [local_log_height, Real.log_one, mul_zero, zero_add, Nat.cast_pow, Real.log_pow, Nat.cast_one,
    one_mul]
  unfold ht at h_loc_19600 integral_base_of_positive_level ⊢
  push_cast at e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff hc t2 integral_base_of_positive_level h_loc_19600 ⊢
  nlinarith
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {k : ℕ} (E : IntegralUnimodularTuple A k)

abbrev CompatibleValuationFamily (P : Nat.Primes) : Type := {E' : Data_1 (A.res P).M k // E.IsValuationRingSpecialization P E'}

def exists_valuation_adapted_coordinates (C : ℝ) : ℝ := ∑ v, d.D (E.z v) + C * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)

theorem valuation_coordinate_approximation {C : ℝ} (hC : d.degree_and_prime_error_bounds C) {e : ℕ} (he : e ≤ 2 * E.arithmetic_compatibility_of_three_comparisons + 1) (hR : 1 ≤ E.arithmetic_compatibility_of_three_comparisons) :
    ∃ ε, PrimeDegreeBounds d (E.map_111 e) (fun P (E' : CompatibleValuationFamily E P) => E'.1.map_111 e) ε (2 * exists_valuation_adapted_coordinates d E C) := by
  obtain ⟨exists_weighted_homogeneous_monic_relation, δ, prime_bound_le, h_mem_15, hδ⟩ := hC E e he hR
  refine ⟨δ, generated_sublattice_of_weight_parity E.toData_1 E.fin e, prime_bound_le, fun s => ?_, fun P E' => ?_⟩
  · have := h_mem_15 s
    rw [Finset.sum_neg_distrib] at exists_weighted_homogeneous_monic_relation
    unfold exists_valuation_adapted_coordinates
    linarith
  · have le := reduction_filtration_le E P E'.1 E'.2 e
    simp only [Con_101.is_term_conditional_prod, Fin_101.val_eq_ratio_multiplier, sup_eq_right.2 le, inf_eq_left.2 le, A.eventually_exists_bounded_ratio_multiplier_1]
    linarith [hδ P E'.1 E'.2, prime_bound_le P]
theorem eventually_ne_zero_mod_prime (K : Type) [Field K] {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    ((p.1 : K), (p.2 : K)) ≠ 0 := by
  intro h
  simp only [Prod.mk_eq_zero] at h
  obtain ⟨a, b, hab⟩ := hp
  simpa [h] using congrArg (Int.cast : ℤ → K) hab
theorem compatible_valuation_bound {P : Nat.Primes} (E' : CompatibleValuationFamily E P) : E'.1.arithmetic_compatibility_of_three_comparisons = E.arithmetic_compatibility_of_three_comparisons := by
  simp only [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, E'.2.2.2]
def hom_congruence_of_trace_nondegenerate (C : ℝ) (p : ℤ × ℤ) : ℝ := (2 * E.arithmetic_compatibility_of_three_comparisons + 1) * (2 * exists_valuation_adapted_coordinates d E C) +
  (104 * (E.arithmetic_compatibility_of_three_comparisons + 1) ^ 2 * Real.log (2 * E.H * (E.arithmetic_compatibility_of_three_comparisons + 1)) + 2 * (E.arithmetic_compatibility_of_three_comparisons + 1) * ht p)

theorem coprime_pair_bound {C : ℝ} (hC : d.degree_and_prime_error_bounds C) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) {j : ℕ}
    (hj : j < 2 * E.arithmetic_compatibility_of_three_comparisons) :
    ∃ ε, PrimeDegreeBounds d ((E.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j))
      (fun P (E' : CompatibleValuationFamily E P) => (E'.1.exi_107.exi_113 (p.1, p.2)).step (E.arithmetic_compatibility_of_three_comparisons - j)) ε (hom_congruence_of_trace_nondegenerate d E C p) := by
  have hR : 1 ≤ E.arithmetic_compatibility_of_three_comparisons := by omega
  have hH := PrimeMatrixMethods.one_le_height_3 E hR
  have hM : (1 : ℝ) ≤ ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j :=
    one_le_pow₀ (Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h => by
      simp_all [not_isCoprime_zero_zero]))
  obtain ⟨ε, h0⟩ := valuation_coordinate_approximation d E hC (e := j + 1) (by omega) hR
  obtain ⟨ε', h2⟩ := ((h0.weighted_product_bound_2 _).prime_degree_bounds_map_cast_int_matrix (matrix_norm_scaling_smul (j + 1) (j + 1 + 2 * E.arithmetic_compatibility_of_three_comparisons)) le_rfl
    (cast_scaled_matrix_height_bound _ _)).exi_108 (rectangular_polynomial_matrix (matrix_product_polynomial_1 E.exists_factorial_unit_threshold_of_std E.R) (j + 1) (j + 1 + 2 * E.arithmetic_compatibility_of_three_comparisons))
    (one_le_pow₀ (by norm_cast; omega)) (paired_evaluation_power_bound E _ _)
  have L := local_log_height_sum_bound hj hH p
  rw [show eventually_bounded_family_relation_of_mem_adjoin p = ((p.1 : ℚ), (p.2 : ℚ)) from rfl,
    weighted_product_submodule_estimate E.toData_1 E.cast (PrimeMatrixEstimates.eventually_ne_zero_mod_prime ℚ hp) hj]
  refine ⟨_, ((h2.prime_degree_bounds_map_cast_int_matrix (binary_monomial_row p (j + 1)) hM (binary_monomial_row_height p j)).mono ?_).congr fun P E' => ?_⟩
  · simp only [hom_congruence_of_trace_nondegenerate, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
      Nat.add_sub_cancel_left] at L ⊢
    push_cast at L ⊢
    linarith
  · have h_loc_4634 := compatible_valuation_bound E E'
    have := weighted_product_submodule_estimate E'.1 E'.2.1 (PrimeMatrixEstimates.eventually_ne_zero_mod_prime _ hp) (h_loc_4634 ▸ hj)
    rw [E'.2.2.2, h_loc_4634] at this
    exact this
end PrimeMatrixEstimates
end Ari_102
