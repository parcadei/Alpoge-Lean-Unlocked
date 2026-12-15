import P.PrimeLipschitzCriteria_M12104
import P.HypersurfaceStabilizerCondition_M88585
import P.MatrixActionMemOfMapsLe_M07785
import P.RationalBoundOfScaledAdjointPair_M40518

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.PrimeCounting_1
open Ari_102 Ari_102.DenseRationalPlaceSystem MetricCone

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {k : ℕ}

private theorem sum_shifted_steps_eq_sum_integer_steps (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), d.deg (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.deg (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range, Finset.mem_Ioc] at he ⊢
    omega
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Ioc] at hi ⊢
    omega
  · intro e _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro e _
    push_cast
    rfl

private theorem prime_subspace_sum_le_degree_sum (E : IntegralUnimodularTuple A k) (h₀ : E.uniform_polynomial_criterion (0, 1)) (s : Finset Nat.Primes)
    (e : ℕ) :
    ∑ ℓ ∈ s, A.prime_subspace_weight ℓ (PolynomialMatrixMethods.ev 0 (e + 1)) (E.map_111 (e + 1)) * Real.log ℓ ≤
      d.deg (E.map_111 e) - d.deg (E.map_111 (e + 1)) + d.deg ((E.exi_113 (0, 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - e)) +
        4 * scaled_observable_preserves_invariant_tensors (2 * e + 2) := by
  have word := generated_sublattice_of_weight_parity E.toData_1 E.fin
  have part : ∑ ℓ ∈ s, A.prime_subspace_weight ℓ (PolynomialMatrixMethods.ev 0 (e + 1)) (E.map_111 (e + 1)) * Real.log ℓ ≤
      A.local_component_lifting (PolynomialMatrixMethods.ev 0 (e + 1)) (E.map_111 (e + 1)) := by
    simp only [mul_comm _ (Real.log _)]
    exact (summable_log_prime_matrix_measure (d.summable _ _ (word (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hq : eventually_bounded_family_relation_of_mem_adjoin (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [eventually_bounded_family_relation_of_mem_adjoin]
  have im : prime_degree_bounds_map_cast_int_matrix (PolynomialMatrixMethods.ev 0 (e + 1)) (E.map_111 (e + 1)) =
      (E.exi_113 (0, 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - e) := by
    simpa [hq] using PrimeMatrixConstructions.filtration_step_of_comparison (p := (0, 1)) E (by rw [hq]; exact h₀) e
  have ev := PolynomialMatrixMethods.chart_eval_bound d (word (e + 1))
  have mul := PolynomialMatrixMethods.degree_transform_le d (word e)
  have h₁ : scaled_observable_preserves_invariant_tensors (e + 1 + 1) ≤ scaled_observable_preserves_invariant_tensors (2 * e + 2) := integral_bound_mono_1 (by omega)
  have h₂ : scaled_observable_preserves_invariant_tensors (2 * e + 1) ≤ scaled_observable_preserves_invariant_tensors (2 * e + 2) := integral_bound_mono_1 (by omega)
  rw [SubspaceDegree.compact_chart_density_gluing, PolynomialMatrixMethods.local_image_succ E h₀, im] at ev
  linarith

theorem sum_stabilizer_log_le (E : IntegralUnimodularTuple A k) (h₀ : E.uniform_polynomial_criterion (0, 1))
    (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, PolynomialMatrixMethods.hypersurface_stabilizer_condition E ℓ * Real.log ℓ ≤ unimodular_tuple_height d E := by
  have word := generated_sublattice_of_weight_parity E.toData_1 E.fin
  have hq : eventually_bounded_family_relation_of_mem_adjoin (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [eventually_bounded_family_relation_of_mem_adjoin]
  have scaled_pair_sum : weighted_atlas_transform.is_bounded_integral_filtration (E.exi_113 (0, 1)) E.arithmetic_compatibility_of_three_comparisons := by
    simpa [hq] using PrimeMatrixConstructions.integral_filtration_at_infty (p := (0, 1)) E (by rw [hq]; exact h₀)
  have hD := d.divisor_weight_eq_neg_sum (LocalDivisorSpaces.triv A) (weight_parity_transform E.toData_1 E.fin (0, 1)) scaled_pair_sum
  simp only [d.log_triv_eq_degree, d.trivial_divisor_degree] at hD
  have lhs : ∑ ℓ ∈ s, PolynomialMatrixMethods.hypersurface_stabilizer_condition E ℓ * Real.log ℓ = ∑ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons),
      ∑ ℓ ∈ s, A.prime_subspace_weight ℓ (PolynomialMatrixMethods.ev 0 (e + 1)) (E.map_111 (e + 1)) * Real.log ℓ := by
    simp only [PolynomialMatrixMethods.hypersurface_stabilizer_condition, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.degree_nonneg_of_rank_zero (E.fin v)
  rw [unimodular_tuple_height, lhs]
  rcases Nat.eq_zero_or_pos E.arithmetic_compatibility_of_three_comparisons with hR | hR
  · have hlo_133 : d.D (E.exi_113 (0, 1)) = 0 := by simp [hD, hR]
    simp only [hlo_133, hR, mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  have one : ∀ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons),
      ∑ ℓ ∈ s, A.prime_subspace_weight ℓ (PolynomialMatrixMethods.ev 0 (e + 1)) (E.map_111 (e + 1)) * Real.log ℓ ≤
        (d.deg (E.map_111 e) - d.deg (E.map_111 (e + 1))) +
          d.deg ((E.exi_113 (0, 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - e)) + 4 * scaled_observable_preserves_invariant_tensors (4 * E.arithmetic_compatibility_of_three_comparisons) := fun e he => by
    have step := prime_subspace_sum_le_degree_sum d E h₀ s e
    have scaled_span_pow_mul_mem : scaled_observable_preserves_invariant_tensors (2 * e + 2) ≤ scaled_observable_preserves_invariant_tensors (4 * E.arithmetic_compatibility_of_three_comparisons) := integral_bound_mono_1 (by have := Finset.mem_range.1 he; omega)
    linarith
  have steps : ∑ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), d.deg ((E.exi_113 (0, 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - e)) =
      -d.D (E.exi_113 (0, 1)) := by
    rw [sum_shifted_steps_eq_sum_integer_steps, hD, neg_neg]
  have sum := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_range_sub', steps,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
  push_cast at sum
  have recursive_weight_bound := PrimeMatrixMethods.prime_weight_logarithmic_estimate E d hR (e := 2 * E.arithmetic_compatibility_of_three_comparisons) (by omega) ∅
  simp only [Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at recursive_weight_bound
  have top := d.nonpos _ (word 0)
  have height_margin_inequality := PolynomialMatrixMethods.sum_log_bounds_le hR (PolynomialMatrixMethods.one_le_height_3 E hR)
  linarith

end ExplicitBounds_1.PrimeCounting_1
