module

public import P.OneLeHeight_M51952
public import P.RationalBoundOfScaledAdjointPair_M40518
public import P.PrimeMeasureHypothesisOfTwoHundredLe_M55829

@[expose] public section

noncomputable section
namespace com_125.EquivariantRadialContraction
open Ari_102 Ari_102.DenseRationalPlaceSystem MetricCone

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A)

theorem log_two_mul_nat_nonneg (n : ℕ) : 0 ≤ Real.log (2 * (n : ℝ)) := by
  have h : (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem ht_nonneg_of_number_field (p : ℤ × ℤ) : 0 ≤ ht p := Real.log_natCast_nonneg _

theorem log_double_product_le {H m : ℝ} (hH : 1 ≤ H) (hm : 1 ≤ m) :
    Real.log (2 * H * (2 * m)) ≤ 2 * Real.log (2 * H * m) := by
  have h2 : 2 ≤ 2 * H * m := by nlinarith
  rw [← Real.log_rpow (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  nlinarith

theorem log_two_le_log_product {H m : ℝ} (hH : 1 ≤ H) (hm : 1 ≤ m) : Real.log (2 * m) ≤ Real.log (2 * H * m) := by
  apply Real.log_le_log (by positivity)
  nlinarith

theorem filtered_product_weight_bound {k : ℕ} (E : IntegralUnimodularTuple A k) (ν : LocalDivisorSpaces A) :
    ∑ v, -d.local_divisor_weight ν (E.z v) - 360 * E.arithmetic_compatibility_of_three_comparisons ^ 2 * (2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)) ≤
      d.local_divisor_weight_1 ν (E.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) := by
  have h := PrimeMatrixMethods.local_divisor_weight_lower_bound E d ν (le_refl (2 * E.arithmetic_compatibility_of_three_comparisons))
  rcases Nat.eq_zero_or_pos E.arithmetic_compatibility_of_three_comparisons with h0 | hR
  · simp only [h0, Nat.cast_zero, mul_zero] at h ⊢
    simpa using h
  · have hR1 : (1 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := by exact_mod_cast hR
    have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast PrimeMatrixMethods.one_le_height_3 E hR
    have hl := log_double_product_le hH hR1
    push_cast at h
    nlinarith

theorem log_bound_of_prime_sum {C : ℝ} (hC : 920 ≤ C) : d.unimodular_tuple_bound_of_coprime_pair C := by
  intro k E p hc hp
  have hpe := (prime_measure_hypothesis_of_two_hundred_le d (le_refl 200) E p (LocalDivisorSpaces.triv A) (fun _ => ∅) hc hp
    (fun _ _ _ => Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)).1
  simp only [finite_prime_weight_1, Finset.sum_empty, mul_zero, Finset.sum_const_zero, add_zero, zero_sub,
    d.trivial_divisor_degree, d.log_triv_eq_degree] at hpe
  have hg := filtered_product_weight_bound d E (LocalDivisorSpaces.triv A)
  simp only [d.trivial_divisor_degree, d.log_triv_eq_degree, Finset.sum_neg_distrib] at hg
  have h_loc_19600 := ht_nonneg_of_number_field p
  have hn : 0 ≤ ht p * isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) ^ 2 := mul_nonneg h_loc_19600 (sq_nonneg _)
  rcases Nat.eq_zero_or_pos E.arithmetic_compatibility_of_three_comparisons with h0 | hR
  · simp only [h0, Nat.cast_zero] at hpe hg ⊢
    nlinarith
  · have hR1 : (1 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := by exact_mod_cast hR
    have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast PrimeMatrixMethods.one_le_height_3 E hR
    have hl := log_two_le_log_product hH hR1
    have hlo_200 : 0 ≤ Real.log (2 * E.H  * E.arithmetic_compatibility_of_three_comparisons) := Real.log_nonneg (by nlinarith)
    have hsq : (1 : ℝ) ≤ (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 := by nlinarith
    have h1 : 200 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.arithmetic_compatibility_of_three_comparisons) ≤ 200 * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) := by
      have := mul_le_mul_of_nonneg_left   hl (by positivity : (0 : ℝ) ≤ 200 * E.arithmetic_compatibility_of_three_comparisons ^ 2)
      linarith
    have h2 : 920 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)) ≤ C * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)) :=
      mul_le_mul_of_nonneg_right hC (by   positivity)
    nlinarith

end com_125.EquivariantRadialContraction
